// Independent degree-19 test. Parametrize the quotient first. Use finite differences
// at each lift instead of the derivative recurrence in the supplied program.
// g++ -O3 -std=c++17 factored_sieve.cpp -o factored && ./factored <active25.log
#include <iostream>
#include <vector>
#include <array>
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <cstdlib>
using namespace std;
using i64=int64_t;
using V=array<int,17>;using C=array<int,19>;using R=array<int,18>;
i64 H[26]={};int s,t;
int mod(i64 v,int m=5){int u=v%m;return u<0?u+m:u;}
C coeff(const V& b,int m){
 C c{};c[0]=s;c[1]=-t;
 for(int j=0;j<17;j++){c[j]+=b[j];c[j+1]-=s*b[j];c[j+2]+=t*b[j];}
 for(int& v:c)v=mod(v,m);
 return c;
}
// Return particular point and homogeneous directions in the 17 quotient coordinates.
vector<V> solve(vector<R> a){
 vector<int> piv;bool seen[17]={};int i=0;
 for(int j=0;j<17;j++){
    int k=i;while(k<int(a.size())&&!a[k][j])++k;
    if(k==int(a.size()))continue;
    swap(a[i],a[k]);int inv=1;while((inv*a[i][j])%5!=1)++inv;
    for(auto& z:a[i])z=z*inv%5;
    for(int u=0;u<int(a.size());u++)if(i!=u&&a[u][j]){
       int f=a[u][j];for(int x=0;x<=17;x++)a[u][x]=mod(a[u][x]-f*a[i][x]);
    }
    piv.push_back(j);seen[j]=true;++i;
 }
 for(int k=i;k<int(a.size());k++)if(a[k][17])return {};
 vector<V> out(1,V{});for(int k=0;k<i;k++)out[0][piv[k]]=a[k][17];
 for(int j=0;j<17;j++)if(!seen[j]){
    V w{}; w[j]=1;for(int k=0;k<i;k++)w[piv[k]]=mod(-a[k][j]);out.push_back(w);
 }
 return out;
}
template<typename F> void each(const vector<V>& aff,F f){
 if(aff.empty())return;
 auto rec=[&](auto& self,int k,V x)->void{
    if(k==int(aff.size())){f(x);return;}
    for(int v=0;v<5;v++){self(self,k+1,x);for(int j=0;j<17;j++)x[j]=(x[j]+aff[k][j])%5;}
 };rec(rec,1,aff[0]);
}
bool pass(const V& b){
 auto c=coeff(b,5);int w[96];
 for(int n=1;n<=25;n++)w[n]=H[n]%5;
 for(int n=26;n<=95;n++){
    int z=0;for(int j=0;j<19;j++)z+=c[j]*w[n-j-1];w[n]=z%5;
    if(n%5==0 && w[n]!=w[n/5])return false;
 }return true;
}
vector<int> defects(const V& b,int m){
 auto c=coeff(b,m);vector<int> y(22*m+1),z;
 for(int n=1;n<=19;n++)y[n]=H[n]%m;
 for(int n=20;n<=22*m;n++){
    i64 v=0;for(int j=0;j<19;j++)v+=i64(c[j])*y[n-1-j];y[n]=v%m;
    if(n<=25)z.push_back(mod(y[n]-H[n],m));
    if(n%m==0)z.push_back(mod(y[n]-y[n/5],m));
 }return z;
}
bool bounded(const V& b,int m){
 auto c=coeff(b,m);i64 a=c[0],d=c[1],e=c[2];
 auto ok=[&](i64 z,int bnd){return abs(mod(z+m/2,m)-m/2)<bnd;};
 return ok(a,57)&&ok(a*a+2*d,171)&&ok(a*a*a+3*a*d+3*e,513);
}
void run(){
 vector<R> a;auto g=[](int n){return H[n]-s*H[n-1]+t*H[n-2];};
 for(int n=20;n<=25;n++){
    R r{};for(int i=0;i<17;i++)r[i]=mod(g(n-i-1));r[17]=mod(g(n));a.push_back(r);
 }
 auto v=solve(a);vector<V> base;long long tries=0;
 each(v,[&](V b){++tries;if(pass(b))base.push_back(b);});
 cout<<"s "<<s<<" t "<<t<<" tried "<<tries<<" mod5 "<<base.size()<<flush;
 for(int m=25;m<=15625&&!base.empty();m*=5){
    int p=m/5;vector<V> next;
    for(auto b:base){
       auto z=defects(b,m);vector<R> rows(z.size());bool ok=true;
       for(int k=0;k<int(z.size());k++){if(z[k]%p)ok=false;rows[k][17]=mod(-z[k]/p);}
       if(!ok)continue;
       for(int j=0;j<17;j++){
          V x=b;x[j]+=p;auto u=defects(x,m);
          for(int k=0;k<int(u.size());k++){assert((u[k]-z[k])%p==0);rows[k][j]=mod((u[k]-z[k])/p);}
       }
       each(solve(rows),[&](V d){
          V x=b;for(int j=0;j<17;j++)x[j]+=p*d[j];
          if(bounded(x,m)){for(int e:defects(x,m))assert(!e);next.push_back(x);}
       });
    }
    swap(base,next);cout<<" mod"<<m<<" "<<base.size()<<flush;
 }
 cout<<endl;assert(base.empty());
}
int main(){
 i64 power=1;for(int i=1;i<=25;i++){int n;i64 f;cin>>n>>f;power*=3;assert(cin&&n==i&&(power-f)%6==0);H[i]=(power-f)/6;if(i%5==0)assert((H[i]-H[i/5])%5==0);}
 for(auto z:vector<pair<int,int>>{{0,-8},{0,-7},{1,-5},{2,-2},{3,1}}){s=z.first;t=z.second;run();}
}
