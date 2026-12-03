// Exact search among nearby words. Positions are zero-based.
// g++ -O3 -march=native exception_search.cpp -o search && ./search
#include <cstdint>
#include <iostream>
#include <vector>
#include <string>
#include <cassert>
using namespace std;
using U=__uint128_t;
bool win(const string &w){
 const int n=w.size();assert(n<125);
 U E[126],Q[126],M[3]={};E[n]=U(1)<<n;
 for(int i=n-1;i>=0;--i){
    U s=0;
    for(U b=E[i+1]&M[w[i]-'0'];b;b&=b-1){
       int k=uint64_t(b)?__builtin_ctzll(uint64_t(b)):64+__builtin_ctzll(uint64_t(b>>64));
       s|=Q[k];
    }
    E[i]=(U(1)<<i)|s; Q[i]=E[i+1]|s; M[w[i]-'0']|=U(1)<<i;
 }
 return (E[0]>>n)&1;
}
bool easy(const string& s){
 if(win(s))return true;
 for(size_t i=0;i<s.size();i++)if(win(s.substr(0,i)+s.substr(i+1)))return true;
 return false;
}
long long cnt=0;bool seen[4]={};
void check(const string& s){
 ++cnt;if(easy(s))return;
 int a=win(s+s),b=win(s+s+s);int m=a+2*b;
 if(m&&!seen[m]){cout<<"new "<<s<<" n "<<s.size()<<" square "<<a<<" cube "<<b<<" #"<<cnt<<endl;seen[m]=true;}
}
void sub(string& w,int start,int d){
 if(!d){check(w);return;}
 for(int i=start;i<int(w.size());i++){
 char c=w[i];for(char x='0';x<='2';x++)if(c!=x){w[i]=x;sub(w,i+1,d-1);}w[i]=c;
 }
}
int main(){
 int r,f,h; string a;
 while(cin>>r>>f>>h>>a){
  string w=a+a;
  for(int i=0;i<30;++i){
   string v=w.substr(0,i)+w.substr(i+1);sub(v,0,1);
   for(char x='0';x<='2';x++){v=w.substr(0,i)+x+w.substr(i);sub(v,0,1);}
  }
  for(int i=1;i<=3;i++)sub(w,0,i);
 }
 cout<<"tested with multiplicity "<<cnt<<endl;
}
