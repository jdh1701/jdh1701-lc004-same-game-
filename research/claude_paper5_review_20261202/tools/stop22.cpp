// Independent replay of the relaxed optimal-stopping calculation (review p.5).
// State: set S of reachable fusion stacks. Cost c(S)=min(4, min height). V_0=c, V_{r+1}(S)=min(3^{r+1}c(S), sum_a V_r(S_a)).
// Stacks with height >= 4+r (r letters left) are dropped. Colour-permutation canonicalisation for memo.
#include <bits/stdc++.h>
using namespace std;
typedef unsigned long long u64;
static const int HS=52;
static inline int H(u64 s){return s>>HS;}
static inline int top(u64 s){return s&3;}
static inline u64 push(u64 s,int x){return ((u64)(H(s)+1)<<HS)|(((s&((1ULL<<HS)-1))<<2)|x);}
static inline u64 pop(u64 s){return ((u64)(H(s)-1)<<HS)|((s&((1ULL<<HS)-1))>>2);}
u64 P3[40];
int perms[6][3]={{0,1,2},{0,2,1},{1,0,2},{1,2,0},{2,0,1},{2,1,0}};
static u64 permute(u64 s,const int*p){int h=H(s);u64 c=0;for(int i=h-1;i>=0;i--){c=(c<<2)|p[(s>>(2*i))&3];}return ((u64)h<<HS)|c;}
struct VH{size_t operator()(const vector<u64>&v)const{u64 h=1469598103934665603ULL;for(u64 x:v){h^=x;h*=1099511628211ULL;h^=h>>29;}return h;}};
vector<unordered_map<vector<u64>,u64,VH>> memo(40);
static vector<u64> canon(const vector<u64>&S){
  vector<u64> best; bool first=true;
  for(int k=0;k<6;k++){vector<u64> T;T.reserve(S.size());for(u64 s:S)T.push_back(permute(s,perms[k]));sort(T.begin(),T.end());if(first||T<best){best=T;first=false;}}
  return best;}
static int cost(const vector<u64>&S){int m=4;for(u64 s:S)m=min(m,H(s));return m;}
u64 V(const vector<u64>&S,int r){
  int c=cost(S); if(c==0) return 0; if(r==0) return c;
  auto it=memo[r].find(S); if(it!=memo[r].end()) return it->second;
  u64 sum=0;
  for(int a=0;a<3;a++){
    vector<u64> T; T.reserve(2*S.size());
    for(u64 s:S){ if(H(s)>0&&top(s)==a){T.push_back(s);T.push_back(pop(s));} else T.push_back(push(s,a)); }
    vector<u64> U; for(u64 t:T) if(H(t)<4+(r-1)) U.push_back(t);
    sort(U.begin(),U.end()); U.erase(unique(U.begin(),U.end()),U.end());
    sum+=V(canon(U),r-1);
  }
  u64 v=min(P3[r]*(u64)c,sum); memo[r][S]=v; return v;
}
int main(int argc,char**argv){
  int R=atoi(argv[1]); P3[0]=1; for(int i=1;i<40;i++)P3[i]=P3[i-1]*3;
  vector<u64> S0={push(0,0)};
  u64 opt=V(canon(S0),R);
  u64 forced=0;
  for(int a=0;a<3;a++){ vector<u64> T; u64 s=S0[0]; if(top(s)==a){T.push_back(s);T.push_back(pop(s));} else T.push_back(push(s,a));
    vector<u64> U; for(u64 t:T) if(H(t)<4+(R-1)) U.push_back(t); sort(U.begin(),U.end()); forced+=V(canon(U),R-1);}
  size_t st=0; for(auto&m:memo) st+=m.size();
  printf("R=%d optional=%llu forced=%llu denom=%llu ratio=%.10f states=%zu\n",R,opt,forced,P3[R],(double)forced/P3[R],st);
}
