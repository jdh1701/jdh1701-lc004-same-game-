"""Small exact adversarial tests of the entropy and repair arguments.
The physical solver never invokes the noncrossing grammar.
"""
from itertools import product
from powers import literal
from math import log
from fractions import Fraction
import csv,sys
writer=csv.writer(sys.stdout,lineterminator='\n')
writer.writerow(['q','n','W','L','D','crossing_edges','edge_upper','boundary_RHS','boundary_LHS'])
for q,N in [(2,15),(3,10),(4,8),(5,7),(6,6)]:
    alphabet='abcdef'[:q]; prev=0;fib=[0,1]
    for _ in range(N):fib.append(sum(fib[-2:]))
    for n in range(1,N+1):
        W=D=E=0
        for t in product(alphabet,repeat=n):
            w=''.join(t)
            if literal(w) is not None:
                W+=1
                for i,v in enumerate(w):
                    E+=sum(literal(w[:i]+c+w[i+1:]) is None for c in alphabet if c!=v)
            else:
                D+=any(literal(w[:i]+w[i+1:]) is not None for i in range(n))
        L=q**n-W
        if q==2 and n>=2:assert L==2*n*fib[n-2]+1+(-1)**n
        cost=n*((q-1)*D+(q*q//4)*prev)
        lower=max(m*log(q**n/m,q)/n for m in [W,L] if m)
        assert E<=cost and (q-1)*n*lower <= E+1e-7
        writer.writerow([q,n,W,L,D,E,cost,round(lower,7),str(Fraction(cost,n*(q-1)))])
        prev=D
    literal.cache_clear()
