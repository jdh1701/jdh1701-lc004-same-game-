"""Run with no arguments for the six-seed bound. Supply delayed20.tmp to extend the census."""
from itertools import groupby,permutations
from math import comb
from pathlib import Path
from collections import Counter
from powers import defect
import csv,sys
here=Path(__file__).resolve().parent
copies=set()
for line in (here/'delayed15.txt').read_text().splitlines():
    r,f,h,w=line.split()
    assert (r,f,h)==('12','3','1') and len(w)==15 and w[0]!=w[-1]
    assert [defect(w*i) for i in range(1,9)]==[2,1,1,0,1,0,0,0]
    for p in permutations('012'):
        x=w.translate(str.maketrans('012',''.join(p)))
        for i in range(len(w)):
            z=x[i:]+x[:i];assert z not in copies;copies.add(z)
assert len(copies)==540
print('six seed orbits yield',len(copies),'distinct words')
for n in [15,16,17,18,19,20,30,36,100]:
    print('guaranteed exceptions at',n,36*n*comb(n-13,2))
if len(sys.argv)==1:raise SystemExit
mass=Counter();tally=Counter()
for line in Path(sys.argv[1]).read_text().splitlines():
    r,f,h,w=line.split();r,f,h=map(int,(r,f,h))
    assert r+f==len(w) and w[0]!=w[-1] and len(list(groupby(w)))==r
    d=defect(w);e=defect(w*2)
    assert d>=2 and e>0
    tally[r,f,h,d,e]+=1
    for n in range(len(w),21):
        t=6*n*comb(n-r-1,f-1)
        assert t%h==0
        mass[n,e]+=t//h
with (here/'power-classes.csv').open('w',newline='') as out:
    a=csv.writer(out);a.writerow(['runs','long','stabilizer','delta','delta_square','classes'])
    for key,num in sorted(tally.items()):a.writerow([*key,num])
with (here/'orbit-corrections.csv').open('w',newline='') as out:
    a=csv.writer(out);a.writerow(['primitive_length','square_length','all_active_exceptions','imprimitive_delta_one','short_orbits','excess_nN_minus_D'])
    for n,expected in enumerate([540,4224,25806,129492,582996,2431680],15):
        allbad=sum(mass[t] for t in mass if t[0]==n)
        assert allbad==expected and mass[n,1]%n==0
        row=[n,2*n,allbad,mass[n,1],mass[n,1]//n,mass[n,1]];print(row);a.writerow(row)
