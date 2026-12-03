"""Check the corrected primitive-root formula using a minimum-length phase chart.
Positive labels are fixed. No color or reflection quotient is used here.
The final table comparisons are holdouts and are never used to build spectra.
"""
from pathlib import Path
from math import inf
from collections import Counter
import csv,sys
from return_chain import signing,reduce
assert __debug__
root=Path(__file__).resolve().parent

def primitive(n):
    # Strictly primitive ternary Lyndon representatives.
    a=[0]*(n+1)
    def gen(t,p):
        if t>n:
            if p==n:yield ''.join(map(str,a[1:]))
            return
        a[t]=a[t-p]
        yield from gen(t+1,p)
        for x in range(a[t-p]+1,3):
            a[t]=x
            yield from gen(t+1,t)
    yield from gen(1,1)

def least(u):
    # E is empty or solvable. T starts a distinguished, possibly single block.
    # Min-plus distances remember physical, rather than just modular, length.
    n=len(u); E=[{i:0} for i in range(n)];T=[{} for _ in u];best=inf
    change=True
    while change:
        change=False
        for i in range(n):
            j=(i+1)%n
            for k,x in list(E[j].items()):
                if 1+x<T[i].get(k,inf):
                    T[i][k]=1+x;change=True
                if u[k]!=u[i]:continue
                for b,y in list(T[k].items()):
                    z=1+x+y
                    if i==b:best=min(best,z)
                    if z<E[i].get(b,inf):E[i][b]=z;change=True
                    if z<T[i].get(b,inf):T[i][b]=z;change=True
    if best==inf:return 0
    assert best%n==0
    return best//n

def minima(u,m):
    n=len(u);a=signing(u*m);assert a is not None and not reduce(a)
    out=[0]
    for j in range(1,m):
        h=len(reduce(a[:j*n]))
        win=next(k for k in range(j,j+m*h+1,m) if signing(u*k) is not None)
        out.append(win)
    return out
def census(cap):
    W=Counter();F=Counter()
    for d in range(1,cap+1):
        hist=Counter()
        for w in primitive(d):
            m=least(w);hist[m]+=1
            if not m:continue
            v=minima(w,m)
            for k in range(1,cap//d+1):
                F[d*k]+=d
                if k>=v[k%m]:W[d*k]+=d
        print(d,W[d],F[d],sorted(hist.items()),flush=True)
    fw=dict(tuple(map(int,t.split())) for t in (root/'active27.txt').read_text().splitlines())
    ww={1:0,2:3,3:3}
    with (root/'audit/cyclic-counts.csv').open() as file:
        for r in csv.DictReader(file):ww[int(r['n'])]=int(r['W'])
    for n in range(1,cap+1):
        assert W[n]==ww[n] and F[n]==fw[n]
    print('both scalar columns agree through',cap)
if __name__=='__main__':
    for t in (root/'audit/delayed15.txt').read_text().splitlines():
        u=t.split()[-1];m=least(u)
        print(u,'least power',m,'minima',minima(u,m))
    u='2021210010010120121000120121000200222'
    m=least(u);print(u,'least power',m,'minima',minima(u,m))
    print('length W F histogram of least winning powers for primitive necklaces (0 = inactive)')
    census(int(sys.argv[1]) if len(sys.argv)>1 else 12)
