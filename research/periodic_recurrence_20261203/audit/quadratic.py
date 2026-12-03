"""Filter degree-19 inactive recurrences via the forced quadratic factor.
Use input rows c_1,...,c_19, recurrence h[n]=sum c_i h[n-i]."""
import sys
from pathlib import Path
from itertools import product
import numpy as np
sys.path.insert(0,sys.argv[1])
from gauss_lift import test
here=Path(__file__).resolve().parent
h=[(3**int(n)-int(f))//6 for n,f in map(str.split,(here/'active25.log').read_text().splitlines())]
def divisible(c,s,t,m):
    a,b=0,1
    for x in c:a,b=(s*a+b)%m,(-t*a-int(x))%m
    return not (a or b)
def bounded(c,m):
    # Power sums for exponents 1, 2 and 3, bounded by r times 3^j.
    return abs((int(c[0])+m//2)%m-m//2)<57 and abs((int(c[0])**2+2*int(c[1])+m//2)%m-m//2)<171 and abs((int(c[0])**3+3*int(c[0])*int(c[1])+3*int(c[2])+m//2)%m-m//2)<513
allrows=[list(map(int,line.split())) for line in Path(sys.argv[2]).read_text().splitlines() if line and line[0].isdigit()]
p=int(sys.argv[3])
for s,t in [(0,-8),(0,-7),(1,-5),(2,-2),(3,1)]:
    vectors=[c for c in allrows if divisible(c,s,t,p)]
    print((s,t),'mod',p,len(vectors),flush=True)
    for level in range(2,7):
        if not vectors:break
        found=[];m=p**level
        for row in vectors:
            a=test(row,h,p,6,level,22)
            if a is None:continue
            v,B=a
            for x in product(range(p),repeat=len(B)):
                d=sum((i*b for i,b in zip(x,B)),start=v)%p
                c=np.array(row)+(m//p)*d
                if divisible(c,s,t,m) and bounded(c,m):found.append(c.tolist())
        vectors=found
        print(' mod',m,'survive',len(vectors),flush=True)
        if len(vectors)>500:break
