// Independent 1-D Same Game solver (grammar S -> e | SS | cSc | cScSc, Biedl et al. Thm 2).
// R[i] bitset: bit j set iff w[i..j] wins. D(w) = min k with w = u0 c1 u1 ... ck uk, ui winning.
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>
#define MAXN 1600
#define WORDS ((MAXN+2+63)/64)
typedef uint64_t u64;
static u64 R[MAXN+2][WORDS];   // R[i] (with bit i-1 = empty) "E" version stored separately
static u64 E[MAXN+2][WORDS];
static u64 CM[3][WORDS];
static int n, nw;
static int w[MAXN+2];
static inline void setb(u64*b,int j){b[j>>6]|=1ULL<<(j&63);}
static inline int getb(const u64*b,int j){return (b[j>>6]>>(j&63))&1;}
// dst |= (src << 1) & mask  (bit j of dst from bit j-1 of src)
static inline void orshift(u64*dst,const u64*src,const u64*mask){
  u64 carry=0; for(int k=0;k<nw;k++){u64 v=src[k]; u64 s=(v<<1)|carry; carry=v>>63; dst[k]|=s&mask[k];}
}
static void solve(void){
  nw=(n+2+63)/64;
  for(int c=0;c<3;c++){memset(CM[c],0,sizeof(u64)*nw);}
  for(int j=0;j<n;j++) setb(CM[w[j]],j);
  // index shift: positions 0..n-1; E[i] includes bit i-1 meaning empty word; use offset +1 to avoid -1
  // store bits at position j+1.
  static u64 cm1[3][WORDS];
  for(int c=0;c<3;c++){memset(cm1[c],0,sizeof(u64)*nw); for(int j=0;j<n;j++) if(w[j]==c) setb(cm1[c],j+1);}
  memset(E[n],0,sizeof(u64)*nw); setb(E[n],n); // empty word starting at n: bit (n-1)+1 = n
  memset(R[n],0,sizeof(u64)*nw);
  static u64 B[WORDS],A[WORDS];
  for(int i=n-1;i>=0;i--){
    int c=w[i];
    memset(B,0,sizeof(u64)*nw);
    // B: j with w_j=c, win(i+1..j-1): bit (j-1)+1=j in E[i+1] -> j+1 position: shift by 1
    orshift(B,E[i+1],cm1[c]);
    memcpy(A,B,sizeof(u64)*nw);
    for(int k=i+1;k<n;k++) if(getb(B,k+1)) orshift(A,E[k+1],cm1[c]);
    memcpy(R[i],A,sizeof(u64)*nw);
    for(int k=i+1;k<n;k++) if(getb(A,k+1)) for(int t=0;t<nw;t++) R[i][t]|=R[k+1][t];
    memcpy(E[i],R[i],sizeof(u64)*nw); setb(E[i],i); // empty: end = i-1 -> bit i
  }
}
static int wins_all(void){return getb(R[0],n);} // end n-1 -> bit n
static int Dmin(void){
  static int f[MAXN+2]; f[0]=0;
  for(int j=1;j<=n;j++){ int best=f[j-1]+1;
    for(int i=0;i<j;i++) if(f[i]<best && getb(R[i],j)) best=f[i];
    f[j]=best;}
  return f[n];
}
static u64 rs=88172645463325252ULL;
static inline u64 xr(void){rs^=rs<<13;rs^=rs>>7;rs^=rs<<17;return rs;}
int main(int argc,char**argv){
  const char*mode=argv[1];
  if(!strcmp(mode,"exact")){ // exact W_n and T_n for n given
    n=atoi(argv[2]); long long tot=1; for(int i=0;i<n;i++) tot*=3;
    long long W=0,T=0;
    for(long long x=0;x<tot;x++){long long y=x; for(int i=0;i<n;i++){w[i]=y%3;y/=3;} solve(); int d=Dmin(); if(d==0)W++; T+=d;}
    printf("n=%d W=%lld T=%lld\n",n,W,T); return 0;}
  if(!strcmp(mode,"mc")){ n=atoi(argv[2]); long S=atol(argv[3]); rs^=atol(argv[4])*0x9E3779B97F4A7C15ULL;
    long win=0; double sd=0,sd2=0; long hist[64]={0}; long g32=0,g64=0,g280=0; int mx=0; double sdl=0;
    for(long s=0;s<S;s++){for(int i=0;i<n;i++) w[i]=xr()%3; solve(); int d=Dmin(); if(!d)win++; sd+=d; sd2+=(double)d*d; hist[d<63?d:63]++; if(d>32)g32++; if(d>64)g64++; if(d>280)g280++; if(d>mx)mx=d;}
    double p=(double)win/S, m=sd/S; printf("n=%d S=%ld p=%.6f se=%.6f meanD=%.5f sdD=%.4f hist:",n,S,p,sqrt(p*(1-p)/S),m,sqrt(sd2/S-m*m));
    for(int k=0;k<12;k++) printf(" %ld",hist[k]); printf(" | D>32:%ld D>64:%ld D>280:%ld maxD:%d\n",g32,g64,g280,mx); return 0;}
  if(!strcmp(mode,"minor")){ n=atoi(argv[2]); int k=atoi(argv[3]); long S=atol(argv[4]); rs^=atol(argv[5])*0x9E3779B97F4A7C15ULL; long lose=0;
    for(long s=0;s<S;s++){ for(int i=0;i<n;i++) w[i]=xr()&1; int placed=0; while(placed<k){int p=xr()%n; if(w[p]!=2){w[p]=2;placed++;}}
      solve(); if(!wins_all()) lose++; }
    double q=(double)lose/S; printf("n=%d k=%d S=%ld loss=%.6f se=%.6f loss*n=%.3f loss*n^2=%.1f\n",n,k,S,q,sqrt(q*(1-q)/S),q*n,q*n*(double)n); return 0;}
  if(!strcmp(mode,"surv")){ n=atoi(argv[2]); long S=atol(argv[3]); rs^=atol(argv[4])*0x9E3779B97F4A7C15ULL; static long h[MAXN+2];
    for(long s=0;s<S;s++){for(int i=0;i<n;i++) w[i]=xr()%3; solve(); h[Dmin()]++;}
    for(int d=0;d<=n;d++) if(h[d]) printf("%d %ld\n",d,h[d]); return 0;}
  return 1;
}
