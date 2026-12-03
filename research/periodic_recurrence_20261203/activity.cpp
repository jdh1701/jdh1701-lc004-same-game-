// A new orbit census for active ternary periods. Two bits per run site.
// The four transforms on oriented necklaces are reversal and sign negation.
// Build with g++ -O3 -std=c++17 -march=native -fopenmp activity.cpp -o activity
#include <array>
#include <iostream>
#include <cstdint>
#include <cassert>
#include <vector>
#include <cstdlib>
using namespace std;
using Word=uint64_t;
using Mask=uint32_t;
constexpr int capMax=28;
using Tab=array<array<Word,capMax+1>,capMax+1>;
struct Job { Word key;int len,per,doubles,turns; };
struct Engine {
    int cap;
    Tab mass{};
    Word tests=0,visits=0;
    // W[i] is the set of end phases of clearable intervals starting at i.
    // Q[i] accepts either a single exposed i followed by a clearable word,
    // or an additional matching attachment. Phase equality is tested only
    // on a newly constructed nonempty interval.
    static bool live(Word x,int r,int n){
        Mask color[3]={},W[capMax+1],Q[capMax+1]={};int id[capMax];
        int pos=0,c=0;
        for(int i=r-1;i>=0;--i){
            int a=(x>>(2*i))&3;
            for(int k=0;k<=a/2;++k){
                id[pos]=c;W[pos]=Mask(1)<<pos;color[c]|=W[pos];++pos;
            }
            c+=(a&1)?1:2;if(c>=3)c-=3;
        }
        assert(c==0&&pos==n);
        for(;;){
            Mask change=0;
            W[n]=W[0];
            for(int i=n-1;i>=0;--i){
                Mask extra=0;
                for(Mask m=W[i+1]&color[id[i]];m;m&=m-1)extra|=Q[__builtin_ctz(m)];
                if(extra&(Mask(1)<<i))return true;
                Mask q=W[i+1]|extra;
                change|=(extra&~W[i])|(q&~Q[i]);
                W[i]|=extra;Q[i]|=q;
            }
            if(!change)return false;
        }
    }
    void orbit(Word x,int r,int p,int f){
        ++visits;
        Word mask=(Word(1)<<(2*p))-1,flip=mask/3,base=x&mask;
        Word rev=0;
        for(int i=0;i<p;++i){
            int prev=(i==0?p-1:i-1);
            rev=(rev<<2)|((base>>(2*prev))&2)|((base>>(2*i))&1);
        }
        int stabilizer=1;
        for(Word z:{base^flip,rev,rev^flip}){
            for(int j=0;j<p;++j){
                if(z<base)return;
                if(z==base){++stabilizer;break;}
                z=((z<<2)&mask)|(z>>(2*p-2));
            }
        }
        assert(4%stabilizer==0);
        ++tests;
        if(live(x,r,r+f))mass[r][f]+=3*p*(4/stabilizer);
    }
    // Generate precisely the lexicographically minimal rotations, allowing
    // repeats of the shorter primitive period. Length cost is one or two.
    void rec(Job u,vector<Job>* tasks){
        auto [x,r,p,f,b]=u;
        if(tasks && r==8){tasks->push_back(u);return;}
        if(r>=2&&f&&r%p==0&&b%3==0)orbit(x,r,p,f);
        if(r+f>=cap)return;
        int start=r?((x>>(2*(p-1)))&3):0;
        for(int z=start;z<4&&r+f+1+z/2<=cap;++z)
            rec({(x<<2)|Word(z),r+1,z==start?p:r+1,f+z/2,b+((z&1)?1:-1)},tasks);
    }
    void output()const{
        Tab bin{};
        for(int n=0;n<=cap;++n){
            bin[n][0]=bin[n][n]=1;
            for(int j=1;j<n;++j)bin[n][j]=bin[n-1][j-1]+bin[n-1][j];
        }
        for(int n=1;n<=cap;++n){
            Word v=3;
            for(int r=2;r<n;++r){
                Word sum=0;
                for(int f=1;f<=n-r;++f)sum+=bin[n-r-1][f-1]*mass[r][f];
                assert((sum*n)%r==0);v+=sum*n/r;
            }
            cout<<n<<" "<<v<<"\n";
        }
        cerr<<"oriented necklaces "<<visits<<" reduced probes "<<tests<<"\n";
    }
};
int main(int argc,char**argv){
    if(argc!=2)return 2;
    int n=atoi(argv[1]);if(n<2||n>capMax)return 2;
    Engine all{n};vector<Job> q;all.rec({0,0,1,0,0},&q);
    #pragma omp parallel
    {
      Engine e{n};
      #pragma omp for schedule(dynamic,1)
      for(int i=0;i<(int)q.size();++i)e.rec(q[i],nullptr);
      #pragma omp critical
      {
        for(int r=0;r<=n;r++)for(int f=0;f<=n;f++)all.mass[r][f]+=e.mass[r][f];
        all.visits+=e.visits;all.tests+=e.tests;
      }
    }
    all.output();
}
