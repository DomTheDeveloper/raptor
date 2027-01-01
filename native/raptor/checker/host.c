/* Build once from bundled compiler sources. Only compiler-owned bytecode is loaded.
 * The program under test is supplied to the checker exclusively as a string. */
#include <quickjs.h>
#include <zstd.h>
#include <time.h>
static int overBudget(JSRuntime *rt,void *opaque){
 struct timespec t;
 if(clock_gettime(CLOCK_MONOTONIC,&t))return 1;
 return t.tv_sec>=*(time_t*)opaque;
}
#include <sys/mman.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <limits.h>
#include <unistd.h>
static void bad(const char *msg){fprintf(stderr,"raptorc: %s\n",msg);exit(1);}
static unsigned char *readall(const char *path,size_t *n){
 FILE *f=fopen(path,"rb"); if(!f||fseek(f,0,SEEK_END))bad("cannot read file");
 long k=ftell(f);if(k<0||k>16*1024*1024)bad("file size limit");
 rewind(f);unsigned char *data=malloc(k+1);
 if(!data||fread(data,1,k,f)!=(size_t)k)bad("file read failed");
 data[k]=0;*n=k;fclose(f);return data;
}
static void exception(JSContext *ctx){
 JSValue v=JS_GetException(ctx);const char *s=JS_ToCString(ctx,v);
 if(s)fprintf(stderr,"%s\n",s);
 JSValue st=JS_GetPropertyStr(ctx,v,"stack");s=JS_ToCString(ctx,st);
 if(s)fprintf(stderr,"%.750s\n",s);bad("validation failed");
}
int main(int argc,char **argv){
 int pack=0;
#ifdef PACK
 pack=argc==4&&!strcmp(argv[1],"--pack");
 if(!pack)bad("expected --pack JS BIN");
#endif
 int pipeline=argc==4&&!strcmp(argv[2],"--pipeline");
 int kernel=pipeline||(argc==4&&!strcmp(argv[2],"--kernel"));
 int run=argc>=3&&!strcmp(argv[1],"run");
 int layout=argc==3&&!strcmp(argv[1],"layout");
 int explain=layout||(argc==3&&!strcmp(argv[1],"check"));
 int eval=(argc==3||argc==4)&&!strcmp(argv[1],"eval");
 if(!kernel&&!pack&&!run&&!eval&&!explain&&!(argc==2||(argc==3&&!strcmp(argv[2],"--emit-c"))||(argc==4&&!strcmp(argv[2],"-o"))))
   bad("usage: raptorc SOURCE [-o FILE | --emit-c | --kernel OBJ | --pipeline EXE] or raptorc layout SOURCE or raptorc check SOURCE or raptorc eval SOURCE [JSON_ARRAY]");
 char path[PATH_MAX+64];ssize_t m=readlink("/proc/self/exe",path,PATH_MAX);
 if(m<1||m==PATH_MAX)bad("cannot find compiler");
 path[m]=0;char *base=strrchr(path,'/')+1;if(!pack && argc==2 && !strcmp(argv[1],"session")){
   strcpy(base,"session.py");
   execlp("python3","python3","-I",path,(char*)0);
   bad("could not start incremental compiler");
 }
 if(kernel){
   strcpy(base,"../verified/kernel");
   execl(path,path,argv[1],argv[3],pipeline?"--pipeline":(char*)0,(char*)0);bad("kernel backend unavailable");
 }
 if(run){
   strcpy(base,"../verified/run-source");
   argv[0]=path;
   execv(path,argv);bad("cannot launch source runner");
 }
 strcpy(base,"validate.bin");
 size_t n;unsigned char *data=readall(pack?argv[2]:path,&n);
 JSRuntime *rt=JS_NewRuntime();if(!rt)bad("no JS runtime");
 JS_SetMaxStackSize(rt,4*1024*1024);JS_SetMemoryLimit(rt,384*1024*1024);
 JSContext *c=JS_NewContext(rt);if(!c)bad("no JS context");
 if(pack){
  JS_SetStripInfo(rt,JS_STRIP_DEBUG);
  JSValue prog=JS_Eval(c,(char*)data,n,"compact.js",JS_EVAL_TYPE_GLOBAL|JS_EVAL_FLAG_COMPILE_ONLY);
  if(JS_IsException(prog))exception(c);size_t len;
  unsigned char *b=JS_WriteObject(c,&len,prog,JS_WRITE_OBJ_BYTECODE);
  if(!b)exception(c);
  // Only compiler-owned bytecode is compressed. User sources are never cached.
  size_t cap=ZSTD_compressBound(len);
  void *packed=malloc(cap);
  if(!packed)bad("out of memory");
  size_t written=ZSTD_compress(packed,cap,b,len,18);
  if(ZSTD_isError(written))bad("cannot compress compiler data");
  FILE *out=fopen(argv[3],"wb");
  if(!out||fwrite(packed,1,written,out)!=written||fclose(out))bad("failed to write compiler");
  free(packed);
  js_free(c,b);JS_FreeValue(c,prog);JS_FreeContext(c);JS_FreeRuntime(rt);free(data);return 0;
 }
 unsigned long long bytesExpected=ZSTD_getFrameContentSize(data,n);
 if(!bytesExpected||bytesExpected>16*1024*1024)bad("invalid checker package");
 unsigned char *decoded=malloc((size_t)bytesExpected);
 if(!decoded)bad("out of memory");
 size_t actual=ZSTD_decompress(decoded,bytesExpected,data,n);
 if(actual!=bytesExpected)bad("invalid checker package");
 free(data);
 JSValue prog=JS_ReadObject(c,decoded,actual,JS_READ_OBJ_BYTECODE);
 if(JS_IsException(prog))exception(c);
 free(decoded);
 JSValue fn=JS_EvalFunction(c,prog);if(JS_IsException(fn))exception(c);
 unsigned char *src=readall(argv[(explain||eval)?2:1],&n);
 JSValue str=JS_NewStringLen(c,(char*)src,n);
 size_t length;const char *bytes=JS_ToCStringLen(c,&length,str);
 if(!bytes||length!=n||memcmp(bytes,src,n)||memchr(src,0,n))bad("invalid source encoding");
 JS_FreeCString(c,bytes);
 if(JS_IsException(str))exception(c);
 time_t stop=0;
 if(eval){
   struct timespec now;
   if(clock_gettime(CLOCK_MONOTONIC,&now))bad("clock unavailable");
   stop=now.tv_sec+31;
   JS_SetInterruptHandler(rt,overBudget,&stop);
 }
 const char *mode=getenv("RAPTOR_PACK");
 if(!mode)mode="auto";
 JSValue args[]={str,JS_NewInt32(c,layout?3:explain?1:eval?2:0),JS_NewString(c,eval?(argc==4?argv[3]:"[]"):mode)};
 if(JS_IsException(args[2]))exception(c);
 JSValue ans=JS_Call(c,fn,JS_UNDEFINED,3,args);
 JS_FreeValue(c,args[2]);
 if(JS_IsException(ans))exception(c);
 if(!JS_IsString(ans))bad("invalid validation response");
 const char *result=JS_ToCString(c,ans);
 if(!result)bad("validation failed");
 int lowered=0;
 if(explain||eval){
    if(*result!='=')bad(result);
    if(fputs(result+1,stdout)==EOF||fflush(stdout)==EOF)bad("output failed");
 }else if(*result=='='){
    size_t len=strlen(result+1);
    if(!len||len>16*1024*1024)bad("bad lowered length");
    unsigned char *body=(unsigned char*)strdup(result+1);
    if(!body)bad("allocation failed");
    free(src);src=body;n=len;lowered=1;
 }else if(*result)bad(result);
 JS_FreeCString(c,result);JS_FreeValue(c,ans);JS_FreeValue(c,str);JS_FreeValue(c,fn);
 JS_FreeContext(c);JS_FreeRuntime(rt);
 if(argc==2||explain||eval){free(src);return 0;}
 int fd=memfd_create("checked-source",0);
 if(fd<0||write(fd,src,n)!=(ssize_t)n||lseek(fd,0,SEEK_SET)<0)bad("cannot stage checked input");
 free(src);char source[64];snprintf(source,sizeof source,"/proc/self/fd/%d",fd);
 strcpy(base,"../verified/raptorc");
 if(lowered)execl(path,path,"--layout-body","--guard-words","--verified-lowering",source,argv[2],argv[3],(char*)0);
 else execl(path,path,"--guard-words","--verified-lowering",source,argv[2],argv[3],(char*)0);
 bad("could not launch the native backend");
}
