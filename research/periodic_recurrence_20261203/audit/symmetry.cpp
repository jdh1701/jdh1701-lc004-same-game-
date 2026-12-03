// g++ -O3 -std=c++17 symmetry.cpp -o symmetry && ./symmetry
// Rotation x colour permutation test, independently coded interval recognition.
// Q(a,b): ends of [a,b) belong to the same nonsingleton block.
// E(a,b): [a,b) can be partitioned into nonsingleton blocks.
#include <array>
#include <algorithm>
#include <iostream>
#include <cassert>
#include <cstdint>
using namespace std;
using U=uint64_t;
using P=array<int,3>;
bool win(const int *w,int n){
 U E[40]={},Q[40]={}; // E[b] indexes starts, Q[a] indexes ends (including trivial end a+1)
 E[0]=1;
 for(int j=0;j<n;j++){
  Q[j]=1ULL<<(j+1); U s=1ULL<<(j+1);
  for(int i=j-1;i>=0;i--){
   if(w[i]==w[j] && (Q[i]&E[j]))Q[i]|=1ULL<<(j+1);
   if((Q[i]&s)>>(i+2))s|=1ULL<<i;
  }
  E[j+1]=s;
 }
 return E[n]&1;
}
U fix(int n,int d,P perm){
 int w[40]={};U count=0;
 auto go=[&](auto &self,int i)->void{
  if(i==d){
   for(int a=d;a<n;a++)w[a]=perm[w[a-d]];
   count+=win(w,n); return;
  }
  for(int c=0;c<3;c++){w[i]=c;self(self,i+1);}
 };go(go,0);return count;
}
int main(){
 P id={0,1,2}, t={1,0,2}, c={1,2,0};
 U squares,perT; // import half-turn values directly from the replay
 if(!(cin>>squares>>perT))return 1;
 U half=squares+3*perT-3;
 U b=fix(36,12,id),bc=fix(36,12,c),third=b+2*bc;
 U e=fix(36,6,id),et=fix(36,6,t),ec=fix(36,6,c),sixth=e+3*et+2*ec-3;
 U total=half+third-sixth;
 cout<<"half "<<squares<<" "<<perT<<" union "<<half<<"\nthird "<<b<<" "<<bc<<" union "<<third<<"\nsixth "<<e<<" "<<et<<" "<<ec<<" union "<<sixth<<"\ncombined "<<total<<" residue mod 216 "<<total%216<<" claimed residue "<<30570907777860201ULL%216<<"\n";
 assert(total%216==30570907777860201ULL%216);
}
