"""Partition the handoff's serial necklace tree into disjoint prefix subtrees.
Usage: python audit/parallel_active.py nested/research tmp
"""
import sys,pathlib
root,tmp=map(pathlib.Path,sys.argv[1:]);tmp.mkdir(exist_ok=True)
s=(root/'active_necklace.cpp').read_text()
s=s.replace('struct Necklaces {','#include <vector>\n#include <omp.h>\nstruct Necklaces {')
s=s.replace('    void report(){','''    void split(int size,int period,int f,int sum,std::vector<Necklaces>& tasks,std::vector<std::array<int,4>>& args){
        if(size==7){
            tasks.push_back(*this);
            for(auto& row:tasks.back().weighted)row.fill(0);
            args.push_back({size,period,f,sum});
            return;
        }
        if(size>=2 && f && size%period==0 && sum%3==0)emit(size,period,f);
        if(size+f>=cap)return;
        int index=size+1;
        int min=token[index-period];
        for(int value=min;value<4;++value){
            int next=f+flag(value);
            if(index+next>cap)continue;
            token[index]=value;
            split(index,value==min?period:index,next,sum+sign(value),tasks,args);
        }
    }
    void report(){''')
s=s.replace('    v.generate(0,1,0,0);','''    std::vector<Necklaces> tasks;
    std::vector<std::array<int,4>> args;
    v.split(0,1,0,0,tasks,args);
    #pragma omp parallel for schedule(dynamic,1)
    for(int i=0;i<int(tasks.size());++i){
        auto a=args[i];tasks[i].generate(a[0],a[1],a[2],a[3]);
    }
    for(auto& t:tasks)for(int r=0;r<=n;++r)for(int f=0;f<=n;++f)v.weighted[r][f]+=t.weighted[r][f];''')
assert 'v.split(' in s and 'void split' in s
(tmp/'parallel.cpp').write_text(s)
