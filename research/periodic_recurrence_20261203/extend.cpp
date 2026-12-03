// Exhaustive integer recurrence exclusion using the active census.
// Build with g++ -O3 -std=c++17 -march=native -fopenmp extend.cpp -o extend
// Each row c denotes x^R - c1*x^(R-1) - ... - cR. Standalone.
#include <vector>
#include <array>
#include <algorithm>
#include <iostream>
#include <cassert>
#include <cstdint>
#include <cmath>
#include <omp.h>
using namespace std;
using Z=int64_t;
Z H[32]; int N;
template<int R,int P> struct Test {
 using V=array<int,R>; using Row=array<int,R+1>;
 int S,T;bool fixed;
 static int red(Z a,int m=P){int x=a%m;return x<0?x+m:x;}
 static vector<V> solve(vector<Row> a){
    int i=0;vector<int> piv;bool used[R]={};
    for(int j=0;j<R;j++){
        int k=i;while(k<int(a.size())&&!a[k][j])++k;
        if(k==int(a.size()))continue;
        swap(a[i],a[k]);int inv=1;while((inv*a[i][j])%P!=1)++inv;
        for(int& z:a[i])z=z*inv%P;
        for(int u=0;u<int(a.size());++u)if(u!=i&&a[u][j]){
            int e=a[u][j];for(int y=j;y<=R;++y)a[u][y]=red(a[u][y]-e*a[i][y]);
        }
        used[j]=true;piv.push_back(j);++i;
    }
    for(int k=i;k<int(a.size());k++)if(a[k][R])return {};
    vector<V> v(1,V{});for(int k=0;k<i;k++)v[0][piv[k]]=a[k][R];
    for(int j=0;j<R;j++)if(!used[j]){
        V b{};b[j]=1;for(int k=0;k<i;k++)b[piv[k]]=red(-a[k][j]);v.push_back(b);
    }
    return v;
 }
 // Reduced coefficient pair modulo the proposed monic quadratic.
 array<int,2> rem(const V& c,int m)const{
    int a=0,b=1;
    for(int v:c){int x=red(S*a+b,m);b=red(-T*a-v,m);a=x;}
    return {a,b};
 }
 void factor(vector<Row>& a,const V& c,int m)const{
    if(!fixed)return;
    int prev=m/P;auto z=rem(c,m);
    for(int k=0;k<2;k++){
        Row e{};assert(z[k]%prev==0);e[R]=red(-z[k]/prev);
        for(int j=0;j<R;j++){auto b=c;b[j]+=prev;e[j]=red((rem(b,m)[k]-z[k])/prev);}
        a.push_back(e);
    }
 }
 static Z pwr(int n){Z x=1;while(n--)x*=P;return x;}
 static V point(const vector<V>& basis,Z id,int i,int j,bool withOrigin){
    V v{};if(withOrigin)v=basis[0];
    for(int k=i;k<j;k++){int t=id%P;id/=P;for(int x=0;x<R;x++)v[x]+=t*basis[k][x];}
    for(int&z:v)z%=P;
    return v;
 }
 // At p=7 we may guess h27 and require the known h28 = h4 mod 7.
 // At p=5 use the original equations. The two lists span complementary
 // sets of free coordinates, not approximate or sampled searches.
 vector<V> start(int guess,Z& work)const{
    int D=N;int w[256]={};for(int n=1;n<=N;n++)w[n]=H[n]%P;
    if(P==7&&N==27){w[28]=w[4];D=28;}
    if(guess>=0){assert(N==26&&P==7);w[27]=guess;w[28]=w[4];D=28;}
    vector<Row> a;
    for(int n=R+1;n<=D;++n){
        Row z{};for(int j=0;j<R;j++)z[j]=w[n-j-1];z[R]=w[n];a.push_back(z);
    }
    factor(a,V{},P);auto aff=solve(a);if(aff.empty())return {};
    int d=int(aff.size())-1,cut=d/2;
    work+=pwr(d);vector<V> out;
    struct Half{V c,contrib;};
    auto make=[&](int l,int u,bool origin){
      vector<Half> X(pwr(u-l));
      for(Z id=0;id<(Z)X.size();++id){
        auto& t=X[id];t.c=point(aff,id,l,u,origin);
        for(int k=0;k<R;k++){
          int z=0;for(int j=k;j<R;++j)z+=t.c[j]*w[D+k-j];t.contrib[k]=z%P;
        }
      }return X;
    };
    auto A=make(1,cut+1,true),B=make(cut+1,d+1,false);
    #pragma omp parallel for schedule(dynamic,16)
    for(int i=0;i<int(A.size());++i){
        for(const auto& b:B){
            const auto& a0=A[i];int y[256];bool ok=true;
            for(int n=D+1;n<=P*R;++n){
                int k=n-D-1,z=k<R?a0.contrib[k]+b.contrib[k]:0;
                for(int j=0;j<min(k,R);++j)z+=(a0.c[j]+b.c[j])*y[n-j-1];
                y[n]=z%P;
                if(n%P==0&&y[n]!=w[n/P]){ok=false;break;}
            }
            if(ok){
                V c{};for(int j=0;j<R;j++)c[j]=(a0.c[j]+b.c[j])%P;
                #pragma omp critical
                out.push_back(c);
            }
        }
    }
    return out;
 }
 // Logarithmic derivative of the monic polynomial gives the power sums.
 static bool trace(const V& c,int m){
    Z bound=R;Z power[R+1]={};
    for(int k=1;k<=R;k++){
        bound*=3;if(2*bound>m)break;
        Z v=Z(k)*c[k-1];for(int j=1;j<k;j++)v+=c[j-1]*power[k-j];
        power[k]=red(v+m/2,m)-m/2;if(abs(power[k])>=bound)return false;
    }
    return true;
 }
 vector<V> lift(const V& c,int m)const{
    int prev=m/P,U=m*(R+3);vector<int> y(U+1),inv(U+1),first(U+1);
    inv[0]=1;
    for(int n=1;n<=R;++n)y[n]=H[n]%m;
    // inv is the reciprocal series of 1-sum c_j x^j over F_p.
    // first is the derivative of the predicted sequence by c_1.
    for(int n=1;n<=U;++n){
        Z z=0;int f=0,g=0;
        for(int j=0;j<min(n,R);++j){
            z+=Z(c[j])*y[n-1-j];f+=(c[j]%P)*inv[n-1-j];g+=(c[j]%P)*first[n-1-j];
        }
        inv[n]=f%P;
        if(n>R){y[n]=z%m;first[n]=(g+y[n-1])%P;}
    }
    auto der=[&](int n,int j){
        if(n<=R)return 0;
        int v=first[n-j];
        for(int t=0;t<j&&n-t>R;++t)v+=inv[n-t-R-1]*(H[R-j+t]%P);
        return v%P;
    };
    vector<Row> a;
    for(int n=R+1;n<=U;n++)if(n<=N||n%m==0){
        int diff=y[n]-(n<=N?H[n]%m:y[n/P]);
        if(diff%prev)return {};
        Row row{};for(int j=0;j<R;j++)row[j]=red(der(n,j)-(n<=N?0:der(n/P,j)));
        row[R]=red(-diff/prev);a.push_back(row);
    }
    factor(a,c,m);auto b=solve(a);if(b.empty())return {};
    vector<V> out;
    for(Z id=0;id<pwr(int(b.size())-1);++id){
        V x=point(b,id,1,b.size(),true);for(int j=0;j<R;++j)x[j]=c[j]+prev*x[j];
        if(trace(x,m))out.push_back(x);
    }
    return out;
 }
 void run()const{
    cout<<"r="<<R<<" p="<<P<<" n="<<N<<" factor="<<fixed<<" s="<<S<<" t="<<T<<flush;
    vector<V> base;Z hits=0;
    if(P==7&&N==26){for(int j=0;j<7;j++){auto v=start(j,hits);base.insert(base.end(),v.begin(),v.end());}}
    else base=start(-1,hits);
    cout<<" assignments="<<hits<<" mod"<<P<<"="<<base.size()<<flush;
    for(int m=P*P;m<=120000&&!base.empty();m*=P){
        if(base.size()>20000){cout<<" resource-stop";break;}
        vector<V> next;
        #pragma omp parallel for schedule(dynamic,1)
        for(int i=0;i<(int)base.size();++i){
            auto l=lift(base[i],m);
            #pragma omp critical
            next.insert(next.end(),l.begin(),l.end());
        }
        base.swap(next);cout<<" mod"<<m<<"="<<base.size()<<flush;
    }
    cout<<(base.empty()?" excluded":" unresolved")<<endl;
 }
};
int main(int argc,char** argv){
    if(argc!=2)return 2;
    int n;Z v,pow3=1;
    while(cin>>n>>v){assert(n==N+1&&n<=28);N=n;pow3*=3;assert((pow3-v)%6==0);H[n]=(pow3-v)/6;
       for(int p:{5,7}){int t=n;Z m=1;while(t%p==0){t/=p;m*=p;}if(m>1)assert((H[n]-H[n/p])%m==0);}
    }
    int opt=atoi(argv[1]);
    if(opt==1)Test<19,5>{0,0,false}.run();
    if(opt==2)Test<19,7>{0,0,false}.run();
    if(opt==3||opt==4)for(auto [s,t]:vector<pair<int,int>>{{0,-8},{0,-7},{1,-5},{2,-2},{3,1}}){
        if(opt==3)Test<20,5>{s,t,true}.run();
        else Test<19,5>{s,t,true}.run();
    }
    if(opt==5)Test<18,7>{0,0,false}.run();
    if(opt==6)Test<20,7>{0,0,false}.run();
    if(opt==7)Test<20,5>{0,0,false}.run();
    if(opt==8)for(auto [s,t]:vector<pair<int,int>>{{0,-8},{0,-7},{1,-5},{2,-2},{3,1}})
        Test<21,5>{s,t,true}.run();
}
