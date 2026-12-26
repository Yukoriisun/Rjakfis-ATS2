#include "share/atspre_define.hats"
#include "share/atspre_staload.hats"
%{^
#include "shim.cats"
%}

typedef i64 = llint

extern fun w_add (i64, i64): i64 = "mac#"
extern fun w_sub (i64, i64): i64 = "mac#"
extern fun w_mul (i64, i64): i64 = "mac#"
extern fun w_neg (i64): i64 = "mac#"
extern fun s_div (i64, i64): i64 = "mac#"
extern fun s_mod (i64, i64): i64 = "mac#"
extern fun b_and (i64, i64): i64 = "mac#"
extern fun b_or (i64, i64): i64 = "mac#"
extern fun b_xor (i64, i64): i64 = "mac#"
extern fun b_not (i64): i64 = "mac#"
extern fun b_shl (i64, int): i64 = "mac#"
extern fun u2ll (uint): i64 = "mac#"
extern fun ll2u (i64): uint = "mac#"
extern fun i_of (i64): int = "mac#"
extern fun ll_of (int): i64 = "mac#"
(* the indices are checked by the compiler, not by hope *)
extern fun local64 (i64): [i:nat | i < 64] int i = "mac#"
extern fun page64 (i64): i64 = "mac#"
extern fun hashpg {n:pos} (i64, i64, int n): [i:nat | i < n] int i = "mac#"
extern fun rng_seed (): void = "mac#"
extern fun rng4 (): int = "mac#"
extern fun out_num (i64): void = "mac#"
extern fun out_chr (i64): void = "mac#"
extern fun flush_out (): void = "mac#"
extern fun in_chr (): int = "mac#"
extern fun in_int (): int = "mac#"
extern fun in_get (): i64 = "mac#"
extern fun err_at (string, i64, i64): void = "mac#"
extern fun err_msg (string): void = "mac#"
extern fun err_io (string, string, string): void = "mac#"
extern fun run_shell (ptr): int = "mac#"
extern fun mono_us (): i64 = "mac#"
extern fun date_val (int): i64 = "mac#"
extern fun cstr_get (ptr, int): int = "mac#"
extern fun cstr_len (ptr): int = "mac#"
extern fun env_at (int): ptr = "mac#"
extern fun argv_at (ptr, int): ptr = "mac#"
extern fun is_null (ptr): bool = "mac#"
extern fun buf_new (int): ptr = "mac#"
extern fun buf_set (ptr, int, int): void = "mac#"
extern fun buf_free (ptr): void = "mac#"
extern fun slurp (ptr): ptr = "mac#"
extern fun slurp_len (): int = "mac#"
extern fun f_wopen (ptr): ptr = "mac#"
extern fun f_put (ptr, int): int = "mac#"
extern fun f_close (ptr): int = "mac#"
extern fun self_open (ptr): int = "mac#"
extern fun ro_open (ptr): int = "mac#"
extern fun fd_close (int): void = "mac#"
extern fun fd_size (int): i64 = "mac#"
extern fun fd_read_at (int, i64, ptr, int): int = "mac#"
extern fun fd_write (int, ptr, int): int = "mac#"
extern fun tmp_open (ptr): int = "mac#"
extern fun tmp_commit (int, int, ptr): int = "mac#"
extern fun tmp_abort (int): void = "mac#"

(* ---------- funge space: open-addressed table of 64x64 pages ---------- *)
typedef page = '{ px= i64, py= i64, live= ref(int), cells= arrayref(i64, 4096) }
datatype slot = Empty of () | Full of page
typedef table = [n:pos] '(arrayref(slot, n), int n)
typedef space = @{
  tab= table, count= int, has= bool, dirty= bool,
  mnx= i64, mxx= i64, mny= i64, mxy= i64 }
typedef spaceref = ref(space)

fun mktab {n:pos} (n: int n): table = '(arrayref_make_elt<slot>(i2sz(n), Empty()), n)

fun space_new (): spaceref =
  ref<space>(@{ tab= mktab(64), count= 0, has= false, dirty= false,
                mnx= 0LL, mxx= 0LL, mny= 0LL, mxy= 0LL })

(* returns the slot holding (px,py), or the empty one where it belongs *)
fun probe (t: table, px: i64, py: i64): [n:nat] '(arrayref(slot, n), natLt(n)) = let
  val '(a, n) = t
  fun loop {n:pos} (a: arrayref(slot, n), n: int n, i: natLt(n)): natLt(n) =
    case+ a[i] of
    | Empty() => i
    | Full(p) =>
        if (p.px = px) * (p.py = py) then i
        else let val j = i + 1 in
          if j < n then loop(a, n, j) else loop(a, n, 0)
        end
in
  '(a, loop(a, n, hashpg(px, py, n)))
end

fun find_page (s: spaceref, px: i64, py: i64): slot = let
  val '(a, i) = probe(!s.tab, px, py) in a[i] end

fun grow (s: spaceref): void = let
  val '(a, n) = !s.tab
  val nt = mktab(n * 2)
  fun loop {n:pos} (a: arrayref(slot, n), n: int n, i: natLte(n)):<cloref1> void =
    if i < n then let
      val () = case+ a[i] of
        | Empty() => ()
        | Full(p) => let val '(b, j) = probe(nt, p.px, p.py) in b[j] := a[i] end
    in loop(a, n, i + 1) end
  val () = loop(a, n, 0)
in !s.tab := nt end

fun get_or_create (s: spaceref, px: i64, py: i64): page = let
  val '(_, n) = !s.tab
  val () = if (!s.count + 1) * 10 >= n * 7 then grow(s)
  val '(a, i) = probe(!s.tab, px, py)
in
  case+ a[i] of
  | Full(p) => p
  | Empty() => let
      val p = '{ px= px, py= py, live= ref<int>(0),
                 cells= arrayref_make_elt<i64>(i2sz(4096), 32LL) } : page
      val () = a[i] := Full(p)
      val () = !s.count := !s.count + 1
    in p end
end

fn cell (p: page, i: natLt(4096)): i64 = let val a = p.cells in a[i] end
fn setcell (p: page, i: natLt(4096), v: i64): void = let val a = p.cells in a[i] := v end

fun off (x: i64, y: i64): natLt(4096) = local64(y) * 64 + local64(x)

fun space_get (s: spaceref, x: i64, y: i64): i64 =
  case+ find_page(s, page64(x), page64(y)) of
  | Empty() => 32LL
  | Full(p) => cell(p, off(x, y))

fun space_put (s: spaceref, x: i64, y: i64, v: i64): void =
  if v = 32LL then (
    case+ find_page(s, page64(x), page64(y)) of
    | Empty() => ()
    | Full(p) => let val o = off(x, y) in
        if cell(p, o) != 32LL then let
          val () = setcell(p, o, 32LL)
          val () = !(p.live) := !(p.live) - 1
        in
          if !s.has then
            if (x = !s.mnx) + (x = !s.mxx) + (y = !s.mny) + (y = !s.mxy)
            then !s.dirty := true
        end
      end
  ) else let
    val p = get_or_create(s, page64(x), page64(y))
    val o = off(x, y)
    val () = if cell(p, o) = 32LL then !(p.live) := !(p.live) + 1
    val () = setcell(p, o, v)
  in
    if !s.has then (
      if x < !s.mnx then !s.mnx := x;
      if x > !s.mxx then !s.mxx := x;
      if y < !s.mny then !s.mny := y;
      if y > !s.mxy then !s.mxy := y
    ) else (
      !s.has := true; !s.dirty := false;
      !s.mnx := x; !s.mxx := x; !s.mny := y; !s.mxy := y
    )
  end

fun update_bounds (s: spaceref): void =
  if !s.dirty then let
    val '(a, n) = !s.tab
    val found = ref<bool>(false)
    val () = !s.mnx := 0LL
    val () = !s.mxx := 0LL
    val () = !s.mny := 0LL
    val () = !s.mxy := 0LL
    fn see (x: i64, y: i64):<cloref1> void =
      if !found then (
        if x < !s.mnx then !s.mnx := x;
        if x > !s.mxx then !s.mxx := x;
        if y < !s.mny then !s.mny := y;
        if y > !s.mxy then !s.mxy := y
      ) else (
        !found := true;
        !s.mnx := x; !s.mxx := x; !s.mny := y; !s.mxy := y
      )
    fun cells (p: page, i: natLte(4096)):<cloref1> void =
      if i < 4096 then let
        val () =
          if cell(p, i) != 32LL then
            see(p.px * 64LL + ll_of(i - (i/64)*64), p.py * 64LL + ll_of(i/64))
      in cells(p, i + 1) end
    fun pages {n:pos} (a: arrayref(slot, n), n: int n, i: natLte(n)):<cloref1> void =
      if i < n then let
        val () = case+ a[i] of
          | Full(p) => if !(p.live) > 0 then cells(p, 0)
          | Empty() => ()
      in pages(a, n, i + 1) end
    val () = pages(a, n, 0)
    val () = !s.has := !found
  in !s.dirty := false end

(* ---------- IPs: persistent lists, so clone = copy the record ---------- *)
typedef stack = @{ xs= List0(i64), n= int }
typedef ip = @{
  id= i64, x= i64, y= i64, dx= i64, dy= i64, ox= i64, oy= i64,
  str= bool, spc= bool,
  toss= stack, under= List0(stack),
  fps= List0(@(char, uint)) }  (* newest binding first *)
typedef ipref = ref(ip)

val nil_stack = @{ xs= list_nil(), n= 0 } : stack

fn st_push (s: stack, v: i64): stack = @{ xs= list_cons(v, s.xs), n= s.n + 1 }
fn st_top (s: stack): i64 = case+ s.xs of list_cons(v, _) => v | list_nil() => 0LL
fn st_drop1 (s: stack): stack =
  case+ s.xs of list_cons(_, r) => @{ xs= r, n= s.n - 1 } | list_nil() => s
fun st_drop (s: stack, k: i64): stack =
  if (k > 0LL) * (s.n > 0) then st_drop(st_drop1(s), k - 1LL) else s

fn push (p: ipref, v: i64): void = !p.toss := st_push(!p.toss, v)
fn pop (p: ipref): i64 = let
  val v = st_top(!p.toss)
  val () = !p.toss := st_drop1(!p.toss)
in v end
fn reflect (p: ipref): void = (!p.dx := w_neg(!p.dx); !p.dy := w_neg(!p.dy))
fn dir (p: ipref, dx: i64, dy: i64): void = (!p.dx := dx; !p.dy := dy)
fn turn_left (p: ipref): void = dir(p, !p.dy, w_neg(!p.dx))
fn turn_right (p: ipref): void = dir(p, w_neg(!p.dy), !p.dx)

fn floor_div (a: i64, b: i64): i64 = if s_mod(a, b) < 0LL then a/b - 1LL else a/b
fn ceil_div (a: i64, b: i64): i64 = if s_mod(a, b) > 0LL then a/b + 1LL else a/b
fn modpos (a: i64, m: i64): i64 = let val r = s_mod(a, m) in if r < 0LL then r + m else r end

typedef range = @(bool, i64, i64)

fn wrap (s: spaceref, p: ipref): void =
  if !s.has then let
    val () = update_bounds(s)
    val x = !p.x and y = !p.y and dx = !p.dx and dy = !p.dy
    val mnx = !s.mnx and mxx = !s.mxx and mny = !s.mny and mxy = !s.mxy
  in
    if !s.has then
    if ~((x >= mnx) * (x <= mxx) * (y >= mny) * (y <= mxy)) then
    if ~((dx = 0LL) * (dy = 0LL)) then let
      val rx = (
        if dx > 0LL then @(true, ceil_div(x - mxx, dx), floor_div(x - mnx, dx))
        else if dx < 0LL then @(true, ceil_div(mnx - x, ~dx), floor_div(mxx - x, ~dx))
        else let
          val () = if (x < mnx) + (x > mxx) then !p.x := mnx + modpos(x - mnx, mxx - mnx + 1LL)
        in @(false, 0LL, 0LL) end): range
      fn merge (lo: i64, hi: i64):<cloref1> range =
        if rx.0 then @(true, (if lo > rx.1 then lo else rx.1): i64,
                             (if hi < rx.2 then hi else rx.2): i64)
        else @(true, lo, hi)
      val r = (
        if dy > 0LL then merge(ceil_div(y - mxy, dy), floor_div(y - mny, dy))
        else if dy < 0LL then merge(ceil_div(mny - y, ~dy), floor_div(mxy - y, ~dy))
        else let
          val () = if (y < mny) + (y > mxy) then !p.y := mny + modpos(y - mny, mxy - mny + 1LL)
        in rx end): range
    in
      if r.0 then
        if r.2 >= r.1 then (!p.x := !p.x - r.2 * dx; !p.y := !p.y - r.2 * dy)
        else (!p.x := mnx + modpos(!p.x - mnx, mxx - mnx + 1LL);
              !p.y := mny + modpos(!p.y - mny, mxy - mny + 1LL))
    end
  end

fn step (s: spaceref, p: ipref): void =
  (!p.x := !p.x + !p.dx; !p.y := !p.y + !p.dy; wrap(s, p))

fn jump (s: spaceref, p: ipref, n: i64): void =
  if n != 0LL then
    if ~(!s.has) then (!p.x := !p.x + n * !p.dx; !p.y := !p.y + n * !p.dy)
    else let
      val () = update_bounds(s)
    in
      if !s.has then let
        val dx = !p.dx and dy = !p.dy
      in
        if (dx != 0LL) * (dy = 0LL) then let
          val w = !s.mxx - !s.mnx + 1LL
          val () = !p.x := !p.x + s_mod(n, w) * dx
        in
          if ((dx = 1LL) + (dx = ~1LL)) * ((!p.x < !s.mnx) + (!p.x > !s.mxx))
          then !p.x := !s.mnx + modpos(!p.x - !s.mnx, w)
          else wrap(s, p)
        end else if (dy != 0LL) * (dx = 0LL) then let
          val h = !s.mxy - !s.mny + 1LL
          val () = !p.y := !p.y + s_mod(n, h) * dy
        in
          if ((dy = 1LL) + (dy = ~1LL)) * ((!p.y < !s.mny) + (!p.y > !s.mxy))
          then !p.y := !s.mny + modpos(!p.y - !s.mny, h)
          else wrap(s, p)
        end else (!p.x := !p.x + n * dx; !p.y := !p.y + n * dy; wrap(s, p))
      end
    end

#define GUARD 10000000

(* false = hopeless loop, message already printed *)
fun skip (s: spaceref, p: ipref): bool =
  if !p.str then true else let
    val sx = !p.x and sy = !p.y
    fn die (m: string, x: i64, y: i64): bool = (err_at(m, x, y); false)
    fun outer (g: int):<cloref1> bool = let
      val c = space_get(s, !p.x, !p.y)
    in
      if c = 32LL then let
        val () = step(s, p)
      in
        if ((!p.x = sx) * (!p.y = sy)) + (g >= GUARD)
        then die("infinite whitespace/comment loop", sx, sy)
        else outer(g + 1)
      end else if c = 59LL then comment(!p.x, !p.y, g)
      else true
    end
    and comment (cx: i64, cy: i64, g: int):<cloref1> bool = let
      val () = step(s, p)
    in
      if (!p.x = cx) * (!p.y = cy) then die("unclosed ';' comment", cx, cy)
      else if space_get(s, !p.x, !p.y) = 59LL then let
        val () = step(s, p)
      in
        if ((!p.x = sx) * (!p.y = sy)) + (g >= GUARD)
        then die("infinite whitespace/comment loop", sx, sy)
        else outer(g + 1)
      end
      else if g >= GUARD then die("unclosed ';' comment", cx, cy)
      else comment(cx, cy, g + 1)
    end
  in outer(0) end

(* ---------- VM ---------- *)
typedef vm = @{
  s= spaceref, nextid= i64, halted= bool, code= int, sandbox= bool,
  argc= int, argv= ptr,
  hrti= List0(@(i64, i64)),
  refs= List0(@(i64, i64)), nrefs= int }
typedef vmref = ref(vm)

datatype res = Next | Die | Fatal | Fork of List0(ipref) (* children, in order *)

fun hrti_find (l: List0(@(i64, i64)), id: i64): @(bool, i64) =
  case+ l of
  | list_nil() => @(false, 0LL)
  | list_cons(e, r) => if e.0 = id then @(true, e.1) else hrti_find(r, id)

fun hrti_del (l: List0(@(i64, i64)), id: i64): List0(@(i64, i64)) =
  case+ l of
  | list_nil() => list_nil()
  | list_cons(e, r) => if e.0 = id then r else list_cons(e, hrti_del(r, id))

fun ref_at (l: List0(@(i64, i64)), k: int): @(i64, i64) =
  case+ l of
  | list_nil() => @(0LL, 0LL)
  | list_cons(e, r) => if k <= 0 then e else ref_at(r, k - 1)

(* ---------- fingerprints: dispatch by (id, letter), no function pointers ---------- *)
#define NULL_ 0x4E554C4Cu
#define ROMA 0x524F4D41u
#define MODU 0x4D4F4455u
#define BOOL_ 0x424F4F4Cu
#define REFC 0x52454643u
#define HRTI 0x48525449u

fn letters (id: uint): string =
  if id = NULL_ then "ABCDEFGHIJKLMNOPQRSTUVWXYZ"
  else if id = ROMA then "CDILMVX"
  else if id = MODU then "MRU"
  else if id = BOOL_ then "ANOX"
  else if id = REFC then "DR"
  else if id = HRTI then "EGMST"
  else ""

typedef binds = List0(@(char, uint))

fun fp_find (l: binds, c: char): @(bool, uint) =
  case+ l of
  | list_nil() => @(false, 0u)
  | list_cons(b, r) => if b.0 = c then @(true, b.1) else fp_find(r, c)

fun fp_del (l: binds, c: char, id: uint): binds =
  case+ l of
  | list_nil() => list_nil()
  | list_cons(b, r) =>
      if (b.0 = c) * (b.1 = id) then r else list_cons(b, fp_del(r, c, id))

fn fp_exec (v: vmref, p: ipref, id: uint, c: char): void =
  if id = NULL_ then reflect(p)
  else if id = ROMA then
    push(p, (case+ c of
      | 'C' => 100LL | 'D' => 500LL | 'I' => 1LL | 'L' => 50LL
      | 'M' => 1000LL | 'V' => 5LL | _ => 10LL): i64)
  else if id = MODU then let
    val b = pop(p)
    val a = pop(p)
    val r = s_mod(a, b)
  in
    case+ c of
    | 'M' => push(p, (if (r != 0LL) * ((r < 0LL) != (b < 0LL)) then r + b else r): i64)
    | 'U' => push(p, (if r < 0LL then ~r else r): i64)
    | _ => push(p, r)
  end
  else if id = BOOL_ then
    (case+ c of
     | 'N' => push(p, b_not(pop(p)))
     | _ => let
         val b = pop(p)
         val a = pop(p)
       in
         push(p, (case+ c of 'A' => b_and(a, b) | 'O' => b_or(a, b) | _ => b_xor(a, b)): i64)
       end)
  else if id = REFC then
    (case+ c of
     | 'R' => let
         val y = pop(p)
         val x = pop(p)
         val () = !v.refs := list_cons(@(x, y), !v.refs)
         val () = !v.nrefs := !v.nrefs + 1
       in push(p, ll_of(!v.nrefs)) end
     | _ => let
         val k = pop(p)
       in
         if (k <= 0LL) + (k > ll_of(!v.nrefs)) then reflect(p)
         else let
           val e = ref_at(!v.refs, !v.nrefs - i_of(k))
         in push(p, e.0); push(p, e.1) end
       end)
  else (* HRTI *)
    (case+ c of
     | 'G' => push(p, 1LL)
     | 'M' => let
         val t = mono_us()
       in
         if t < 0LL then reflect(p)
         else !v.hrti := list_cons(@(!p.id, t), hrti_del(!v.hrti, !p.id))
       end
     | 'T' => let
         val m = hrti_find(!v.hrti, !p.id)
         val t = mono_us()
       in
         if (~(m.0)) + (t < 0LL) then reflect(p) else push(p, t - m.1)
       end
     | 'E' => !v.hrti := hrti_del(!v.hrti, !p.id)
     | _ => let
         val t = mono_us()
       in if t < 0LL then reflect(p) else push(p, s_mod(t, 1000000LL)) end)

(* ---------- y ---------- *)
(* acc is built reversed: head = last cell *)
fun add_chars (acc: List0(i64), s: ptr, i: int): List0(i64) = let
  val c = cstr_get(s, i)
in
  if c = 0 then list_cons(0LL, acc) else add_chars(list_cons(ll_of(c), acc), s, i + 1)
end

fun add_argv (acc: List0(i64), v: vmref, i: int): List0(i64) =
  if i < !v.argc then add_argv(add_chars(acc, argv_at(!v.argv, i), 0), v, i + 1) else acc

fun add_env (acc: List0(i64), i: int): List0(i64) = let
  val e = env_at(i)
in
  if is_null(e) then acc else add_env(add_chars(acc, e, 0), i + 1)
end

fun add_all (acc: List0(i64), l: List0(i64)): List0(i64) =
  case+ l of list_nil() => acc | list_cons(x, r) => add_all(list_cons(x, acc), r)

fun add_sizes (acc: List0(i64), l: List0(stack)): List0(i64) =
  case+ l of
  | list_nil() => acc
  | list_cons(s, r) => add_sizes(list_cons(ll_of(s.n), acc), r)

fun nth (l: List0(i64), k: i64): @(bool, i64) =
  case+ l of
  | list_nil() => @(false, k)
  | list_cons(x, r) => if k <= 0LL then @(true, x) else nth(r, k - 1LL)

fun push_all (p: ipref, l: List0(i64)): void =
  case+ l of list_nil() => () | list_cons(x, r) => (push(p, x); push_all(p, r))

fn sysinfo (v: vmref, p: ipref): void = let
  val arg = pop(p)
  val s = !v.s
  val () = update_bounds(s)
  val has = !s.has
  val head =
    $list{i64}(
      (if !v.sandbox then 0x11LL else 0x1FLL): i64,
      8LL, 0x524A4B46LL, 100LL, 1LL, 47LL, 2LL, !p.id, 0LL,
      !p.x, !p.y, !p.dx, !p.dy, !p.ox, !p.oy,
      (if has then !s.mnx else 0LL): i64,
      (if has then !s.mny else 0LL): i64,
      (if has then !s.mxx - !s.mnx else 0LL): i64,
      (if has then !s.mxy - !s.mny else 0LL): i64,
      date_val(1), date_val(0),
      ll_of(list_length(!p.under) + 1), ll_of((!p.toss).n))
  val acc = add_all(list_nil(), head)
  val acc = add_sizes(acc, !p.under)
  val acc = list_cons(0LL, add_argv(acc, v, 0))
  val acc = list_cons(0LL, add_env(acc, 0))
in
  if arg <= 0LL then push_all(p, acc)
  else let
    val cells = add_all(list_nil(), acc) (* forward order *)
    val r = nth(cells, arg - 1LL)
  in
    if r.0 then push(p, r.1)
    else let
      (* r.1 = how far past the info block, zero based *)
      val q = nth((!p.toss).xs, r.1)
    in push(p, (if q.0 then q.1 else 0LL): i64) end
  end
end

(* ---------- stack stack ---------- *)
#define HUGE 16777216LL
fun take_rev (l: List0(i64), n: i64, acc: List0(i64), got: i64): @(List0(i64), i64) =
  if n <= 0LL then @(acc, got) else
  case+ l of
  | list_nil() => @(acc, got)
  | list_cons(x, r) => take_rev(r, n - 1LL, list_cons(x, acc), got + 1LL)

fun zeros (s: stack, k: i64): stack =
  if k > 0LL then zeros(st_push(s, 0LL), k - 1LL) else s

fun push_rev (s: stack, l: List0(i64)): stack =
  case+ l of list_nil() => s | list_cons(x, r) => push_rev(st_push(s, x), r)

(* copy the top n of src onto dst, order kept, missing cells are zeros *)
fn move_top (src: stack, dst: stack, n: i64): stack = let
  val t = take_rev(src.xs, n, list_nil(), 0LL)
in push_rev(zeros(dst, n - t.1), t.0) end

fn oom (): res = (err_msg("out of memory"); Fatal())

fn begin_block (v: vmref, p: ipref): res = let
  val n = pop(p)
in
  if (n > HUGE) + (n < ~HUGE) then oom() else let
    var old: stack = !p.toss
    var neu: stack = nil_stack
    val () =
      if n > 0LL then (neu := move_top(old, neu, n); old := st_drop(old, n))
      else old := zeros(old, ~n)
    val old2 = st_push(st_push(old, !p.ox), !p.oy)
    val () = !p.under := list_cons(old2, !p.under)
    val () = !p.toss := neu
    val x = !p.x and y = !p.y
    val () = step(!v.s, p)
    val () = (!p.ox := !p.x; !p.oy := !p.y; !p.x := x; !p.y := y)
  in Next() end
end

fn end_block (p: ipref): res =
  case+ !p.under of
  | list_nil() => (reflect(p); Next())
  | list_cons(soss0, rest) => let
      val n = pop(p)
    in
      if (n > HUGE) + (n < ~HUGE) then oom() else let
        var soss: stack = soss0
        val () = !p.oy := st_top(soss)
        val () = soss := st_drop1(soss)
        val () = !p.ox := st_top(soss)
        val () = soss := st_drop1(soss)
        val () =
          if n > 0LL then soss := move_top(!p.toss, soss, n)
          else soss := st_drop(soss, ~n)
        val () = !p.toss := soss
        val () = !p.under := rest
      in Next() end
    end

fn under_u (p: ipref): res =
  case+ !p.under of
  | list_nil() => (reflect(p); Next())
  | list_cons(soss0, rest) => let
      val n = pop(p)
    in
      if (n > HUGE) + (n < ~HUGE) then oom() else let
        fun xfer (a: stack, b: stack, k: i64): @(stack, stack) = (* a -> b *)
          if k > 0LL then xfer(st_drop1(a), st_push(b, st_top(a)), k - 1LL) else @(a, b)
        val () =
          if n > 0LL then let
            val r = xfer(soss0, !p.toss, n)
          in !p.under := list_cons(r.0, rest); !p.toss := r.1 end
          else let
            val r = xfer(!p.toss, soss0, ~n)
          in !p.toss := r.0; !p.under := list_cons(r.1, rest) end
      in Next() end
    end

(* ---------- strings, files ---------- *)
fn pop_gnirts (p: ipref): ptr = let
  fun collect (acc: List0(int), n: int): @(List0(int), int) = let
    val c = pop(p)
  in
    if c = 0LL then @(acc, n) else collect(list_cons(i_of(b_and(c, 255LL)), acc), n + 1)
  end
  val r = collect(list_nil(), 0)
  val b = buf_new(r.1)
  fun fill (l: List0(int), i: int): void =
    case+ l of list_nil() => () | list_cons(c, t) => (buf_set(b, i, c); fill(t, i - 1))
  val () = fill(r.0, r.1 - 1)
in b end

fn byte_at (s: spaceref, x: i64, y: i64): int = i_of(b_and(space_get(s, x, y), 255LL))

fn write_rect (s: spaceref, name: ptr, vx: i64, vy: i64, sx: i64, sy: i64, flags: i64): bool =
  if (sx < 0LL) + (sy < 0LL) then false else let
    val f = f_wopen(name)
  in
    if is_null(f) then false else let
      val ok = ref<bool>(true)
      fn put (c: int):<cloref1> void = if f_put(f, c) < 0 then !ok := false
      fun row (y: i64, c: i64, len: i64):<cloref1> void =
        if c < len then (put(byte_at(s, vx + c, y)); row(y, c + 1LL, len))
      fun trimmed (y: i64, len: i64):<cloref1> i64 =
        if len <= 0LL then 0LL
        else if byte_at(s, vx + len - 1LL, y) = 32 then trimmed(y, len - 1LL)
        else len
      fun nls (k: i64):<cloref1> void = if k > 0LL then (put(10); nls(k - 1LL))
      fun text (r: i64, pending: i64):<cloref1> void =
        if r < sy then let
          val len = trimmed(vy + r, sx)
        in
          if len > 0LL then (nls(pending); row(vy + r, 0LL, len); put(10); text(r + 1LL, 0LL))
          else text(r + 1LL, pending + 1LL)
        end
      fun bin (r: i64):<cloref1> void =
        if (r < sy) * !ok then let
          val () = row(vy + r, 0LL, sx)
          val () = if r + 1LL < sy then put(10)
        in bin(r + 1LL) end
      val () = if b_and(flags, 1LL) != 0LL then text(0LL, 0LL) else bin(0LL)
      val closed = f_close(f) = 0
    in !ok * closed end
  end

fn input_file (v: vmref, p: ipref): void = let
  val name = pop_gnirts(p)
  val flags = pop(p)
  val vy = pop(p) + !p.oy
  val vx = pop(p) + !p.ox
  val data = (if !v.sandbox then the_null_ptr else slurp(name)): ptr
  val () = buf_free(name)
in
  if is_null(data) then reflect(p) else let
    val s = !v.s
    val len = slurp_len()
    fun raw (k: int):<cloref1> void =
      if k < len then (space_put(s, vx + ll_of(k), vy, ll_of(cstr_get(data, k))); raw(k + 1))
    fun txt (k: int, px: i64, py: i64, mx: i64):<cloref1> @(i64, i64) =
      if k < len then let
        val b = cstr_get(data, k)
      in
        if b = 10 then txt(k + 1, vx, py + 1LL, mx)
        else if b = 13 then txt(k + 1, px, py, mx)
        else (space_put(s, px, py, ll_of(b));
              txt(k + 1, px + 1LL, py, (if px + 1LL > mx then px + 1LL else mx): i64))
      end else @((mx - vx): i64, (py - vy + (if px > vx then 1LL else 0LL)): i64)
    val sz =
      (if b_and(flags, 1LL) != 0LL then
         (raw(0); @(ll_of(len), (if len > 0 then 1LL else 0LL): i64))
       else txt(0, vx, vy, vx)): @(i64, i64)
    val () = buf_free(data)
  in
    push(p, sz.0); push(p, sz.1); push(p, vx - !p.ox); push(p, vy - !p.oy)
  end
end

(* ---------- opcodes ---------- *)
fn clone (v: vmref, p: ipref): ipref = let
  val c = ref<ip>(!p)  (* immutable stacks: copying the record IS the deep copy *)
  val () = !c.id := !v.nextid
  val () = !v.nextid := !v.nextid + 1LL
  val () = reflect(c)
  val () = step(!v.s, c)
in c end

fun exec (v: vmref, p: ipref, o: i64, depth: int): res = let
  val s = !v.s
  fn push2 (a: i64, b: i64):<cloref1> res = (push(p, a); push(p, b); Next())
  fn bin (f: (i64, i64) -<cloref1> i64):<cloref1> res = let
    val b = pop(p)
    val a = pop(p)
  in push(p, f(a, b)); Next() end
  val c = (if (o >= 0LL) * (o < 128LL) then int2char0(i_of(o)) else '\000'): char
in
  case+ c of
  | ' ' => Next()
  | 'z' => Next()
  | '0' => (push(p, 0LL); Next()) | '1' => (push(p, 1LL); Next())
  | '2' => (push(p, 2LL); Next()) | '3' => (push(p, 3LL); Next())
  | '4' => (push(p, 4LL); Next()) | '5' => (push(p, 5LL); Next())
  | '6' => (push(p, 6LL); Next()) | '7' => (push(p, 7LL); Next())
  | '8' => (push(p, 8LL); Next()) | '9' => (push(p, 9LL); Next())
  | 'a' => (push(p, 10LL); Next()) | 'b' => (push(p, 11LL); Next())
  | 'c' => (push(p, 12LL); Next()) | 'd' => (push(p, 13LL); Next())
  | 'e' => (push(p, 14LL); Next()) | 'f' => (push(p, 15LL); Next())
  | '+' => bin(lam (a, b) => w_add(a, b))
  | '-' => bin(lam (a, b) => w_sub(a, b))
  | '*' => bin(lam (a, b) => w_mul(a, b))
  | '/' => bin(lam (a, b) => s_div(a, b))
  | '%' => bin(lam (a, b) => s_mod(a, b))
  | '`' => bin(lam (a, b) => if a > b then 1LL else 0LL)
  | '!' => (push(p, (if pop(p) = 0LL then 1LL else 0LL): i64); Next())
  | '>' => (dir(p, 1LL, 0LL); Next())
  | '<' => (dir(p, ~1LL, 0LL); Next())
  | '^' => (dir(p, 0LL, ~1LL); Next())
  | 'v' => (dir(p, 0LL, 1LL); Next())
  | '?' => let
      val r = rng4()
      val () = if r = 0 then dir(p, 1LL, 0LL) else if r = 1 then dir(p, ~1LL, 0LL)
               else if r = 2 then dir(p, 0LL, 1LL) else dir(p, 0LL, ~1LL)
    in Next() end
  | '_' => (if pop(p) = 0LL then dir(p, 1LL, 0LL) else dir(p, ~1LL, 0LL); Next())
  | '|' => (if pop(p) = 0LL then dir(p, 0LL, 1LL) else dir(p, 0LL, ~1LL); Next())
  | 'r' => (reflect(p); Next())
  | '\[' => (turn_left(p); Next())
  | ']' => (turn_right(p); Next())
  | 'w' => let
      val b = pop(p)
      val a = pop(p)
      val () = if a < b then turn_left(p) else if a > b then turn_right(p)
    in Next() end
  | 'x' => let
      val dy = pop(p)
      val dx = pop(p)
    in dir(p, dx, dy); Next() end
  | '"' => (!p.str := true; !p.spc := false; Next())
  | '\'' => (step(s, p); push(p, space_get(s, !p.x, !p.y)); Next())
  | 's' => let
      val x = pop(p)
    in step(s, p); space_put(s, !p.x, !p.y, x); Next() end
  | ':' => let val x = pop(p) in push2(x, x) end
  | '\\' => let
      val b = pop(p)
      val a = pop(p)
    in push2(b, a) end
  | '$' => let val _ = pop(p) in Next() end
  | 'n' => (!p.toss := nil_stack; Next())
  | '.' => (out_num(pop(p)); Next())
  | ',' => (out_chr(pop(p)); Next())
  | '#' => (step(s, p); Next())
  | 'j' => (jump(s, p, pop(p)); Next())
  | ';' => let
      val cx = !p.x and cy = !p.y
      fun loop (g: int):<cloref1> res = let
        val () = step(s, p)
      in
        if (!p.x = cx) * (!p.y = cy) then (err_at("unclosed ';' comment", cx, cy); Fatal())
        else if space_get(s, !p.x, !p.y) = 59LL then Next()
        else if g >= GUARD then (err_at("unclosed ';' comment", cx, cy); Fatal())
        else loop(g + 1)
      end
    in loop(0) end
  | 'g' => let
      val y = pop(p) + !p.oy
      val x = pop(p) + !p.ox
    in push(p, space_get(s, x, y)); Next() end
  | 'p' => let
      val y = pop(p) + !p.oy
      val x = pop(p) + !p.ox
      val z = pop(p)
    in space_put(s, x, y, z); Next() end
  | '\{' => begin_block(v, p)
  | '}' => end_block(p)
  | 'u' => under_u(p)
  | 'k' => iterate(v, p, depth)
  | 't' => let
      val kid = clone(v, p)
      val () = step(s, p)
    in Fork(list_sing(kid)) end
  | '\(' => let
      val id = pop_id(p)
      val ls = g1ofg0(letters(id))
      val n = sz2i(string1_length(ls))
    in
      if n = 0 then (reflect(p); Next()) else let
        fun add (i: int):<cloref1> void =
          if i < n then
            (!p.fps := list_cons(@(int2char0(cstr_get(string2ptr(ls), i)), id), !p.fps); add(i + 1))
        val () = add(0)
      in push2(u2ll(id), 1LL) end
    end
  | ')' => let
      val id = pop_id(p)
      val ls = letters(id)
      val n = cstr_len(string2ptr(ls))
    in
      if n = 0 then (reflect(p); Next()) else let
        fun del (i: int):<cloref1> void =
          if i < n then
            (!p.fps := fp_del(!p.fps, int2char0(cstr_get(string2ptr(ls), i)), id); del(i + 1))
      in del(0); Next() end
    end
  | 'y' => (sysinfo(v, p); Next())
  | '~' => let
      val ch = in_chr()
    in (if ch >= 0 then push(p, ll_of(ch)) else reflect(p)); Next() end
  | '&' => (if in_int() > 0 then push(p, in_get()) else reflect(p); Next())
  | '=' => let
      val cmd = pop_gnirts(p)
      val rc = (if !v.sandbox then ~1 else run_shell(cmd)): int
    in buf_free(cmd); push(p, ll_of(rc)); Next() end
  | 'i' => (input_file(v, p); Next())
  | 'o' => let
      val name = pop_gnirts(p)
      val flags = pop(p)
      val vy = pop(p) + !p.oy
      val vx = pop(p) + !p.ox
      val sy = pop(p)
      val sx = pop(p)
      val ok = (if !v.sandbox then false else write_rect(s, name, vx, vy, sx, sy, flags)): bool
    in buf_free(name); if ~ok then reflect(p); Next() end
  | '@' => Die()
  | 'q' => (!v.code := i_of(pop(p)); !v.halted := true; Next())
  | _ =>> let
      val f = fp_find(!p.fps, c)
    in
      if (c >= 'A') * (c <= 'Z') * f.0 then fp_exec(v, p, f.1, c) else reflect(p);
      Next()
    end
end

and iterate (v: vmref, p: ipref, depth: int): res =
  if depth >= 64 then (err_msg("max 'k' recursion depth exceeded"); Fatal()) else let
    val s = !v.s
    val n = pop(p)
  in
    if n < 0LL then (reflect(p); Next()) else let
      val ox = !p.x and oy = !p.y
      val () = step(s, p)
    in
      if ~skip(s, p) then Fatal() else let
        val nx = !p.x and ny = !p.y
        val oc = space_get(s, nx, ny)
      in
        if n = 0LL then Next() else let
          val () = (!p.x := ox; !p.y := oy)
        in
          if oc = 116LL (* t *) then
            if n > 100000LL then oom() else let
              fun spawn (i: i64, acc: List0(ipref)):<cloref1> List0(ipref) =
                if i < n then spawn(i + 1LL, list_cons(clone(v, p), acc))
                else list_vt2t(list_reverse(acc))
              val kids = spawn(0LL, list_nil())
              val () = (!p.x := nx; !p.y := ny; step(s, p))
            in Fork(kids) end
          else let
            fun rep (i: i64):<cloref1> res =
              if i < n then let
                val r = exec(v, p, oc, depth + 1)
              in
                case+ r of
                | Next() => if !v.halted then Next() else rep(i + 1LL)
                | _ =>> r
              end else let
                val () = if (!p.x = ox) * (!p.y = oy) then (!p.x := nx; !p.y := ny)
              in Next() end
          in rep(0LL) end
        end
      end
    end
  end

and pop_id (p: ipref): uint = let
  val count = pop(p)
  fun loop (i: i64, id: i64): uint =
    if i < count then
      loop(i + 1LL, b_and(b_or(b_shl(id, 8), b_and(pop(p), 255LL)), 4294967295LL))
    else ll2u(id)
in loop(0LL, 0LL) end

(* one tick: `done` is reversed, finished IPs; `todo` waits its turn *)
fun tick (v: vmref, todo: List0(ipref), done: List0(ipref)): @(bool, List0(ipref)) =
  case+ todo of
  | list_nil() => @(true, list_vt2t(list_reverse(done)))
  | list_cons(p, rest) => let
      val s = !v.s
    in
      if ~skip(s, p) then @(false, list_nil()) else let
        val c = space_get(s, !p.x, !p.y)
      in
        if !p.str then let
          val () =
            if c = 34LL then !p.str := false
            else if c = 32LL then (if ~(!p.spc) then (push(p, 32LL); !p.spc := true))
            else (push(p, c); !p.spc := false)
          val () = step(s, p)
        in tick(v, rest, list_cons(p, done)) end
        else let
          val r = exec(v, p, c, 0)
        in
          if !v.halted then @(true, list_nil()) else
          case+ r of
          | Fatal() => @(false, list_nil())
          | Die() => tick(v, rest, done)
          | Fork(kids) => let
              fun add (k: List0(ipref), d: List0(ipref)): List0(ipref) =
                case+ k of list_nil() => d | list_cons(x, t) => add(t, list_cons(x, d))
            in tick(v, rest, list_cons(p, add(kids, done))) end
          | Next() => (step(s, p); tick(v, rest, list_cons(p, done)))
        end
      end
    end

fun run (sandbox: bool, argc: int, argv: ptr, prog: ptr, len: int): int = let
  val s = space_new()
  fun load (i: int, x: i64, y: i64):<cloref1> void =
    if i < len then let
      val b = cstr_get(prog, i)
    in
      if b = 10 then load(i + 1, 0LL, y + 1LL)
      else if (b = 13) + (b = 12) then load(i + 1, x, y)
      else (space_put(s, x, y, ll_of(b)); load(i + 1, x + 1LL, y))
    end
  val () = load(0, 0LL, 0LL)
  val () = buf_free(prog)
  val v = ref<vm>(@{ s= s, nextid= 1LL, halted= false, code= 0, sandbox= sandbox,
                     argc= argc, argv= argv, hrti= list_nil(), refs= list_nil(), nrefs= 0 })
  val first = ref<ip>(@{ id= 0LL, x= 0LL, y= 0LL, dx= 1LL, dy= 0LL, ox= 0LL, oy= 0LL,
                         str= false, spc= false, toss= nil_stack, under= list_nil(),
                         fps= list_nil() })
  fun loop (ips: List0(ipref)):<cloref1> int =
    case+ ips of
    | list_nil() => !v.code
    | list_cons _ => let
        val r = tick(v, ips, list_nil())
      in
        if ~(r.0) then 2 else if !v.halted then !v.code else loop(r.1)
      end
  val rc = (if !s.has then loop(list_sing(first)) else 0): int
  val () = flush_out()
in rc end

(* ---------- bundler ---------- *)
typedef trailer = @{ has= bool, stub= i64, len= i64, flags= i64, total= i64 }

fn le64 (b: ptr, off: int): i64 = let
  fun loop (i: int, v: i64): i64 =
    if i >= 0 then loop(i - 1, b_or(b_shl(v, 8), ll_of(cstr_get(b, off + i)))) else v
in loop(7, 0LL) end

fn put_le64 (b: ptr, off: int, v: i64): void = let
  fun loop (i: int, v: i64): void =
    if i < 8 then (buf_set(b, off + i, i_of(b_and(v, 255LL))); loop(i + 1, v / 256LL))
in loop(0, v) end

fn magic (i: int): int = cstr_get(string2ptr("RJAKFIS1"), i)

(* (ok, info) *)
fn inspect (fd: int): @(bool, trailer) = let
  val size = fd_size(fd)
  val none = @{ has= false, stub= 0LL, len= 0LL, flags= 0LL, total= size } : trailer
in
  if size < 0LL then @(false, none)
  else if size < 24LL then @(true, none)
  else let
    val b = buf_new(24)
    val got = fd_read_at(fd, size - 24LL, b, 24)
    fun same (i: int): bool =
      if i >= 8 then true else if cstr_get(b, 16 + i) != magic(i) then false else same(i + 1)
    val res = (
      if got != 0 then @(false, none)
      else if ~same(0) then @(true, none)
      else let
        val len = le64(b, 0)
      in
        if (len < 0LL) + (len >= size - 24LL) then @(true, none)
        else @(true, @{ has= true, stub= size - 24LL - len, len= len,
                        flags= le64(b, 8), total= size })
      end): @(bool, trailer)
    val () = buf_free(b)
  in res end
end

fun copy (src: int, dst: int, off: i64, rem: i64, b: ptr): bool =
  if rem <= 0LL then true else let
    val n = (if rem > 65536LL then 65536 else i_of(rem)): int
  in
    if fd_read_at(src, off, b, n) != 0 then false
    else if fd_write(dst, b, n) != 0 then false
    else copy(src, dst, off + ll_of(n), rem - ll_of(n), b)
  end

fn S (p: ptr): string = $UNSAFE.cast{string}(p)

fn cmd_info (path: ptr): int = let
  val fd = ro_open(path)
in
  if fd < 0 then (err_io("info", "cannot open", S(path)); 2) else let
    val r = inspect(fd)
    val () = fd_close(fd)
    val t = r.1
  in
    if ~(r.0) then (err_io("info", "cannot inspect", S(path)); 2)
    else if ~(t.has) then
      (println!(S(path), ": clean rjakfis stub / no embedded payload (", t.total, " bytes)"); 0)
    else (
      println!(S(path), ": bundled Funge-98 binary\n  stub:    ", t.stub,
        " bytes\n  payload: ", t.len, " bytes\n  trailer: 24 bytes\n  total:   ",
        t.total, " bytes\n  sandbox: ", (if b_and(t.flags, 1LL) != 0LL then "yes" else "no"): string);
      0)
  end
end

fn cmd_extract (bin: ptr, out: ptr): int = let
  val fd = ro_open(bin)
in
  if fd < 0 then (err_io("extract", "cannot open", S(bin)); 2) else let
    val r = inspect(fd)
    val t = r.1
  in
    if ~(r.0 * t.has) then
      (fd_close(fd); err_msg("extract: no embedded payload"); 2)
    else let
      val o = tmp_open(out)
    in
      if o < 0 then (err_io("extract", "cannot create", S(out)); fd_close(fd); 2) else let
        val b = buf_new(65536)
        val ok = copy(fd, o, t.stub, t.len, b)
        val () = (buf_free(b); fd_close(fd))
      in
        if ~ok then (err_io("extract", "I/O error", S(out)); tmp_abort(o); 2)
        else if tmp_commit(o, 420, out) != 0 then (err_io("extract", "I/O error", S(out)); 2)
        else 0
      end
    end
  end
end

fn cmd_build (argv0: ptr, prog_path: ptr, out: ptr, sandbox: bool): int = let
  val prog = slurp(prog_path)
in
  if is_null(prog) then (err_io("build", "cannot read", S(prog_path)); 2) else let
    val len = slurp_len()
    val self = self_open(argv0)
  in
    if self < 0 then (err_io("build", "cannot open stub", S(argv0)); buf_free(prog); 2) else let
      val r = inspect(self)
      val t = r.1
      val stub = (if t.has then t.stub else t.total): i64
      val o = (if r.0 then tmp_open(out) else ~1): int
    in
      if o < 0 then
        (err_io("build", "cannot create", S(out)); fd_close(self); buf_free(prog); 2)
      else let
        val b = buf_new(65536)
        val tr = buf_new(24)
        val () = put_le64(tr, 0, ll_of(len))
        val () = put_le64(tr, 8, (if sandbox then 1LL else 0LL): i64)
        fun m (i: int): void = if i < 8 then (buf_set(tr, 16 + i, magic(i)); m(i + 1))
        val () = m(0)
        val ok: bool =
          if copy(self, o, 0LL, stub, b) then
            (if fd_write(o, prog, len) = 0 then fd_write(o, tr, 24) = 0 else false)
          else false
        val () = (buf_free(b); buf_free(tr); buf_free(prog); fd_close(self))
      in
        if (if ok then false else true) then (err_io("build", "write error", S(out)); tmp_abort(o); 2)
        else if tmp_commit(o, 493, out) != 0 then (err_io("build", "finalize failed", S(out)); 2)
        else (
          prerrln!("rjakfis: built '", S(out), "' (stub=", stub, " B, payload=", len,
            " B, total=", stub + ll_of(len) + 24LL, " B",
            (if sandbox then ", sandboxed" else ""): string, ")");
          0)
      end
    end
  end
end

(* ---------- CLI ---------- *)
fn usage (a: string): int = (
  prerrln!("rjakfis - Funge-98 interpreter & single-file bundler\nUsage:\n  ",
    a, " run [-s] [--] <prog.b98> [args...]\n  ",
    a, " build [-s] <prog.b98> -o <output_binary>\n  ",
    a, " info <binary>\n  ",
    a, " extract <bundled_binary> -o <out.b98>\n  ",
    a, " [-s] <prog.b98> [args...]\nOptions:\n  -s   sandbox mode (disables '=', 'i', 'o')\nBuilt-in fingerprints: NULL, ROMA, MODU, BOOL, REFC, HRTI");
  2)

extern fun exit_with (int): void = "mac#exit"

fn cli (argc: int, av: ptr): int = let
  fn arg (i: int):<cloref1> ptr = argv_at(av, i)
  fn is (i: int, w: string):<cloref1> bool = S(arg(i)) = w
  val a0 = S(arg(0))
  (* parses "<a> [-o] <b>" plus optional -s for build/extract *)
  fun two (i: int, a: ptr, b: ptr, sb: bool, s_ok: bool):<cloref1> @(bool, ptr, ptr, bool) =
    if i >= argc then @(if is_null(a) then false else ~(is_null(b)), a, b, sb)
    else if s_ok * is(i, "-s") then two(i + 1, a, b, true, s_ok)
    else if is(i, "-o") * (i + 1 < argc) then two(i + 2, a, arg(i + 1), sb, s_ok)
    else if is_null(a) then two(i + 1, arg(i), b, sb, s_ok)
    else if is_null(b) then two(i + 1, a, arg(i), sb, s_ok)
    else @(false, a, b, sb)
  fun opts (i: int, sb: bool):<cloref1> @(int, bool) =
    if i >= argc then @(i, sb)
    else if is(i, "-s") then opts(i + 1, true)
    else if is(i, "--") then @(i + 1, sb)
    else @(i, sb)
in
  if argc < 2 then usage(a0)
  else if is(1, "-h") + is(1, "--help") + is(1, "help") then (let val _ = usage(a0) in 0 end)
  else if is(1, "info") then (if argc = 3 then cmd_info(arg(2)) else usage(a0))
  else if is(1, "extract") then let
    val r = two(2, the_null_ptr, the_null_ptr, false, false)
  in if r.0 then cmd_extract(r.1, r.2) else usage(a0) end
  else if is(1, "build") then let
    val r = two(2, the_null_ptr, the_null_ptr, false, true)
  in if r.0 then cmd_build(arg(0), r.1, r.2, r.3) else usage(a0) end
  else let
    val o = opts((if is(1, "run") then 2 else 1): int, false)
    val i = o.0
  in
    if i >= argc then usage(a0) else let
      val prog = slurp(arg(i))
    in
      if is_null(prog) then (err_io("run", "cannot read", S(arg(i))); 2)
      else run(o.1, argc - i, ptr_add<ptr>(av, i), prog, slurp_len())
    end
  end
end

implement main0 (argc, argv) = let
  val () = rng_seed()
  val av = $UNSAFE.castvwtp1{ptr}(argv)
  val self = self_open(argv_at(av, 0))
  val bundled = (
    if self < 0 then ~1 else let
      val r = inspect(self)
      val t = r.1
    in
      if r.0 * t.has then
        if t.len > 67108864LL then (err_msg("invalid embedded payload"); 2)
        else let
          val n = i_of(t.len)
          val b = buf_new(n)
        in
          if fd_read_at(self, t.stub, b, n) != 0
          then (err_msg("failed to read embedded payload"); 2)
          else (fd_close(self);
                run(b_and(t.flags, 1LL) != 0LL, argc, av, b, n))
        end
      else (fd_close(self); ~1)
    end): int
in
  exit_with(if bundled >= 0 then bundled else cli(argc, av))
end
