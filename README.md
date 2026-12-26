# rjakfis

Single-file Funge-98 interpreter and self-bundling executable builder written in **ATS2** with zero external libraries.

## Features
- Sparse signed 2D Funge-space (`64x64` pages in an open-addressing hash map) with Lahey-space bounding-box wrapping
- 64-bit signed cells (`int64_t`), stack-of-stacks (`{`, `}`, `u`), concurrent IPs (`t`), `k` iteration (max depth `64`), `j` jumps, `;` comments, and `y` sysinfo
- Built-in fingerprints: `NULL`, `ROMA`, `MODU`, `BOOL`, `REFC`, `HRTI` (handprint `"RJKF"` / `0x524A4B46`, version `100`)
- File/payload size limit of `64 MiB` (`MAX_SPACE_IO_BYTES`)
- Self-bundling standalone executables (`build`) that append the raw `.b98` payload and a 24-byte trailer (`[uint64_t payload_len LE][uint64_t flags LE]["RJAKFIS1"]`) to the stub — no sidecar files or C compiler needed
- Inspection and extraction of bundled binaries (`info`, `extract`)
- Sandbox mode (`-s`) that disables `=`, `i`, and `o`; persisted in bundled binaries

## Dependencies
To build:
- `ats2-lang`
- `libgc-dev`

At runtime:
- None for core execution or bundled binaries (uses `/proc/self/exe` with fallback to `argv[0]`)
- Shell via C `system()` only when executing `=` outside sandbox mode (`-s`)

## Build and Run
```sh
make
```

Usage:
```sh
./rjakfis run [-s] [--] <prog.b98> [args...]
./rjakfis build [-s] <prog.b98> -o <output_binary>
./rjakfis info <binary>
./rjakfis extract <bundled_binary> -o <out.b98>
./rjakfis [-s] <prog.b98> [args...]
```

Do not run `strip` on a bundled binary — it removes the appended trailer.
