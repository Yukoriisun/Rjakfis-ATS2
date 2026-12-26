#define _POSIX_C_SOURCE 200809L
#include <ctype.h>
#include <errno.h>
#include <fcntl.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/stat.h>
#include <sys/wait.h>
#include <time.h>
#include <unistd.h>
extern char **environ;
typedef long long ll;
typedef unsigned long long ull;
static inline ll w_add(ll a, ll b){return (ll)((ull)a+(ull)b);}
static inline ll w_sub(ll a, ll b){return (ll)((ull)a-(ull)b);}
static inline ll w_mul(ll a, ll b){return (ll)((ull)a*(ull)b);}
static inline ll w_neg(ll a){return (ll)(0-(ull)a);}
static inline ll s_div(ll a, ll b){return b==0?0:b==-1?w_neg(a):a/b;}
static inline ll s_mod(ll a, ll b){return (b==0||b==-1)?0:a%b;}
static inline ll b_and(ll a, ll b){return a&b;}
static inline ll b_or(ll a, ll b){return a|b;}
static inline ll b_xor(ll a, ll b){return a^b;}
static inline ll b_not(ll a){return ~a;}
static inline ll b_shl(ll a, int n){return (ll)((ull)a<<n);}
static inline ll u2ll(unsigned a){return a;}
static inline unsigned ll2u(ll a){return (unsigned)a;}
static inline int i_of(ll a){return (int)a;}
static inline ll ll_of(int a){return a;}
static inline int local64(ll v){int r=(int)(v%64);return r<0?r+64:r;}
static inline ll page64(ll v){return v>=0?v/64:(v+1)/64-1;}
static inline int hashpg(ll px, ll py, int cap){
  uint64_t h=(uint64_t)px*UINT64_C(0x9E3779B97F4A7C15)^(uint64_t)py*UINT64_C(0xBF58476D1CE4E5B9);
  h^=h>>30; h*=UINT64_C(0x94D049BB133111EB); h^=h>>31; return (int)(h&(uint64_t)(cap-1));}

static uint64_t rs = UINT64_C(0x9E3779B97F4A7C15);
static void rng_seed(void){struct timespec t={0,0};clock_gettime(CLOCK_MONOTONIC,&t);
  rs^=((uint64_t)time(NULL)<<17)^((uint64_t)getpid()*UINT64_C(0xD6E8FEB86659FD93))^(uint64_t)t.tv_nsec^((uint64_t)t.tv_sec<<20);
  if(!rs)rs=UINT64_C(0xA5A5A5A5A5A5A5A5);}
static int rng4(void){uint64_t x=rs;x^=x>>12;x^=x<<25;x^=x>>27;rs=x;return (int)((x*UINT64_C(0x2545F4914F6CDD1D))&3);}

static void out_num(ll v){printf("%lld ",v);}
static void out_chr(ll v){putchar((unsigned char)(v&0xFF));}
static void flush_out(void){fflush(stdout);}
static int in_chr(void){fflush(stdout);return getchar();}
static ll in_val;
static int in_int(void){
  int ch,neg=0;fflush(stdout);
  for(;;){ch=getchar();if(ch==EOF)return 0;
    if(ch=='-'){int n=getchar();if(n!=EOF&&isdigit(n)){neg=1;ch=n;break;}if(n!=EOF)ungetc(n,stdin);continue;}
    if(isdigit(ch))break;}
  uint64_t v=(uint64_t)(ch-'0');
  for(;;){ch=getchar();if(ch==EOF)break;if(!isdigit(ch)){ungetc(ch,stdin);break;}v=v*10+(uint64_t)(ch-'0');}
  in_val=neg?(ll)(0-v):(ll)v;return 1;}
static ll in_get(void){return in_val;}

static void err_at(const char*w, ll x, ll y){fprintf(stderr,"rjakfis: %s at (%lld, %lld)\n",w,x,y);}
static void err_msg(const char*m){fprintf(stderr,"rjakfis: %s\n",m);}
static void err_io(const char*cmd,const char*what,const char*p){fprintf(stderr,"rjakfis %s: %s '%s': %s\n",cmd,what,p,strerror(errno));}

static int run_shell(const char*c){fflush(stdout);fflush(stderr);if(!c[0])return 0;
  int st=system(c);if(st==-1)return -1;if(WIFEXITED(st))return WEXITSTATUS(st);
  if(WIFSIGNALED(st))return 128+WTERMSIG(st);return 1;}

static ll mono_us(void){struct timespec t;if(clock_gettime(CLOCK_MONOTONIC,&t))return -1;return (ll)t.tv_sec*1000000+t.tv_nsec/1000;}
static ll date_val(int isdate){time_t n=time(NULL);struct tm*t=localtime(&n);if(!t)return 0;
  return isdate?((ll)t->tm_year<<16)|((ll)(t->tm_mon+1)<<8)|t->tm_mday:((ll)t->tm_hour<<16)|((ll)t->tm_min<<8)|t->tm_sec;}

static int cstr_get(void*s,int i){return ((unsigned char*)s)[i];}
static int cstr_len(void*s){return (int)strlen((char*)s);}
static void *env_at(int i){return environ?environ[i]:NULL;}
static void *argv_at(void*v,int i){return ((char**)v)[i];}
static int is_null(void*p){return p==NULL;}

/* byte buffers */
static void *buf_new(int n){void*p=calloc((size_t)n+1,1);if(!p){err_msg("out of memory");exit(2);}return p;}
static void buf_set(void*b,int i,int c){((unsigned char*)b)[i]=(unsigned char)c;}
static void buf_free(void*b){free(b);}

#define MAXIO (64*1024*1024)
static int g_len;
static void *slurp(void*path){
  FILE*f=fopen(path,"rb");if(!f)return NULL;struct stat st;
  if(!fstat(fileno(f),&st)&&S_ISDIR(st.st_mode)){fclose(f);errno=EISDIR;return NULL;}
  size_t cap=4096,len=0;unsigned char*b=buf_new((int)cap);
  for(;;){if(len==cap){if(cap>=MAXIO){free(b);fclose(f);errno=EFBIG;return NULL;}
      cap=cap<=MAXIO/2?cap*2:MAXIO;b=realloc(b,cap+1);if(!b){err_msg("out of memory");exit(2);}}
    size_t n=fread(b+len,1,cap-len,f);len+=n;
    if(!n){if(ferror(f)){free(b);fclose(f);return NULL;}break;}}
  fclose(f);g_len=(int)len;return b;}
static int slurp_len(void){return g_len;}

static void *f_wopen(void*p){return fopen(p,"wb");}
static int f_put(void*f,int c){return fputc(c,f)==EOF?-1:0;}
static int f_close(void*f){return fclose(f)?-1:0;}

static int self_open(void*argv0){int fd=open("/proc/self/exe",O_RDONLY);return fd>=0?fd:open(argv0,O_RDONLY);}
static int ro_open(void*p){return open(p,O_RDONLY);}
static void fd_close(int fd){close(fd);}
static ll fd_size(int fd){struct stat st;if(fstat(fd,&st)||!S_ISREG(st.st_mode))return -1;return st.st_size;}
static int fd_read_at(int fd,ll off,void*b,int n){
  if(lseek(fd,(off_t)off,SEEK_SET)<0)return -1;int g=0;
  while(g<n){ssize_t r=read(fd,(char*)b+g,n-g);if(r<0&&errno==EINTR)continue;if(r<=0)return -1;g+=(int)r;}return 0;}
static int fd_write(int fd,void*b,int n){int p=0;
  while(p<n){ssize_t w=write(fd,(char*)b+p,n-p);if(w<0){if(errno==EINTR)continue;return -1;}p+=(int)w;}return 0;}
static char g_tmp[8192];
static int tmp_open(void*out){
  if(snprintf(g_tmp,sizeof g_tmp,"%s.tmp.XXXXXX",(char*)out)>=(int)sizeof g_tmp){errno=ENAMETOOLONG;return -1;}
  return mkstemp(g_tmp);}
static int tmp_commit(int fd,int mode,void*out){
  int bad=fchmod(fd,(mode_t)mode)!=0;bad|=close(fd)!=0;if(!bad)bad=rename(g_tmp,out)!=0;
  if(bad)unlink(g_tmp);return bad?-1:0;}
static void tmp_abort(int fd){close(fd);unlink(g_tmp);}
