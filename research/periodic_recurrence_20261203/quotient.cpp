// Cross-check on 27 active counts. Direct quotient coordinates for degree 21,
// unrestricted degree 20. Literal finite differences for every lift.
// Compile with -O3 -std=c++17 -fopenmp. Never disable assertions.
#include <omp.h>
#include <iostream>
#include <vector>
#include <array>
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <cstdlib>
using namespace std;
using i64=int64_t;
template<int K> struct Check {
static constexpr int D=K==21?19:20;
using V=array<int,D>;using C=array<int,K>;using R=array<int,D+1>;
i64 H[28]={};int s,t;
int mod(i64 v,int m=5){int u=v%m;return u<0?u+m:u;}
C coeff(const V& b,int m){
 C c{};if constexpr(K==20){return b;} else {c[0]=s;c[1]=-t;
 for(int j=0;j<D;j++){c[j]+=b[j];c[j+1]-=s*b[j];c[j+2]+=t*b[j];}
 for(int& v:c)v=mod(v,m);
 return c;}
}
// Return particular point and homogeneous directions in the free quotient coordinates.
vector<V> solve(vector<R> a){
 vector<int> piv;bool seen[D]={};int i=0;
 for(int j=0;j<D;j++){
    int k=i;while(k<int(a.size())&&!a[k][j])++k;
    if(k==int(a.size()))continue;
    swap(a[i],a[k]);int inv=1;while((inv*a[i][j])%5!=1)++inv;
    for(auto& z:a[i])z=z*inv%5;
    for(int u=0;u<int(a.size());u++)if(i!=u&&a[u][j]){
       int f=a[u][j];for(int x=0;x<=D;x++)a[u][x]=mod(a[u][x]-f*a[i][x]);
    }
    piv.push_back(j);seen[j]=true;++i;
 }
 for(int k=i;k<int(a.size());k++)if(a[k][D])return {};
 vector<V> out(1,V{});for(int k=0;k<i;k++)out[0][piv[k]]=a[k][D];
 for(int j=0;j<D;j++)if(!seen[j]){
    V w{}; w[j]=1;for(int k=0;k<i;k++)w[piv[k]]=mod(-a[k][j]);out.push_back(w);
 }
 return out;
}
template<typename F> void each(const vector<V>& aff,F f){
 if(aff.empty())return;
 auto rec=[&](auto& self,int k,V x)->void{
    if(k==int(aff.size())){f(x);return;}
    for(int v=0;v<5;v++){self(self,k+1,x);for(int j=0;j<D;j++)x[j]=(x[j]+aff[k][j])%5;}
 };rec(rec,1,aff[0]);
}
bool pass(const V& b){
 auto c=coeff(b,5);int w[106];
 for(int n=1;n<=27;n++)w[n]=H[n]%5;
 for(int n=28;n<=5*K;n++){
    int z=0;for(int j=0;j<K;j++)z+=c[j]*w[n-j-1];w[n]=z%5;
    if(n%5==0 && w[n]!=w[n/5])return false;
 }return true;
}
vector<int> defects(const V& b,int m){
 auto c=coeff(b,m);vector<int> y((K+3)*m+1),z;
 for(int n=1;n<=K;n++)y[n]=H[n]%m;
 for(int n=K+1;n<=(K+3)*m;n++){
    i64 v=0;for(int j=0;j<K;j++)v+=i64(c[j])*y[n-1-j];y[n]=v%m;
    if(n<=27)z.push_back(mod(y[n]-H[n],m));
    if(n%m==0)z.push_back(mod(y[n]-y[n/5],m));
 }return z;
}
bool bounded(const V& b,int m){
 auto c=coeff(b,m);
 i64 power[K+1]={};i64 bound=K;
 for(int k=1;k<=K;++k){
    bound*=3;if(bound*2>m)break;
    i64 w=i64(k)*c[k-1];
    for(int j=1;j<k;++j)w+=c[j-1]*power[k-j];
    power[k]=mod(w,m);
    if(min(power[k],m-power[k])>=bound)return false;
 }
 return true;
}
void run(){
 vector<R> a;auto g=[&](int n){if constexpr(K==20)return H[n];else return H[n]-s*H[n-1]+t*H[n-2];};
 for(int n=K+1;n<=27;n++){
    R r{};for(int i=0;i<D;i++)r[i]=mod(g(n-i-1));r[D]=mod(g(n));a.push_back(r);
 }
 auto v=solve(a);vector<V> base;long long tries=0;
 assert(v.size()==14);
 auto t0=v.back();v.pop_back();auto t1=v.back();v.pop_back();
 auto origin=v.front();
 #pragma omp parallel for schedule(dynamic,1) reduction(+:tries)
 for(int i=0;i<25;++i){
   auto a=v;
   for(int j=0;j<D;++j)a[0][j]=(origin[j]+(i/5)*t0[j]+(i%5)*t1[j])%5;
   each(a,[&](V b){++tries;if(pass(b)){
     #pragma omp critical
     base.push_back(b);
   }});
 }
 cout<<"r "<<K<<" s "<<s<<" t "<<t<<" tried "<<tries<<" mod5 "<<base.size()<<flush;
 for(int m=25;m<=15625&&!base.empty();m*=5){
    int p=m/5;vector<V> next;
    #pragma omp parallel for schedule(dynamic,1)
    for(int ii=0;ii<int(base.size());++ii){
       auto b=base[ii];
       auto z=defects(b,m);vector<R> rows(z.size());bool ok=true;
       for(int k=0;k<int(z.size());k++){if(z[k]%p)ok=false;rows[k][D]=mod(-z[k]/p);}
       if(!ok)continue;
       for(int j=0;j<D;j++){
          V x=b;x[j]+=p;auto u=defects(x,m);
          for(int k=0;k<int(u.size());k++){assert((u[k]-z[k])%p==0);rows[k][j]=mod((u[k]-z[k])/p);}
       }
       each(solve(rows),[&](V d){
          V x=b;for(int j=0;j<D;j++)x[j]+=p*d[j];
          if(bounded(x,m)){for(int e:defects(x,m))assert(!e); 
           #pragma omp critical
           next.push_back(x);}
       });
    }
    swap(base,next);cout<<" mod"<<m<<" "<<base.size()<<flush;
 }
 cout<<endl;assert(base.empty());
}
void go(){
 i64 power=1;for(int i=1;i<=27;i++){int n;i64 f;cin>>n>>f;power*=3;assert(cin&&n==i&&(power-f)%6==0);H[i]=(power-f)/6;if(i%5==0)assert((H[i]-H[i/5])%5==0);}
 if constexpr(K==20){s=t=0;run();return;}
 for(auto z:vector<pair<int,int>>{{0,-8},{0,-7},{1,-5},{2,-2},{3,1}}){s=z.first;t=z.second;run();}
}

};
// Standard input must be a seekable file.
int main(){Check<20> a;Check<21> b;a.go();cin.clear();cin.seekg(0);b.go();}
