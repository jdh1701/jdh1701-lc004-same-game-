"""Independent exact tests, using physical deletions and a min-cost noncrossing recurrence."""
from functools import lru_cache
from itertools import groupby
from pathlib import Path
@lru_cache(None)
def literal(w):
    if not w: return ()
    i=0
    for c,grp in groupby(w):
        j=i+len(list(grp))
        if j-i>=2:
            q=literal(w[:i]+w[j:])
            if q is not None: return ((i,j,c),)+q
        i=j
    return None

def defect(w):
    # D(i,j) minimum singleton count on w[i:j]. P(i,j) minimum with endpoints joined.
    n=len(w)
    D=[[0]*(n+1) for _ in range(n+1)]
    P=[[n+1]*n for _ in range(n)]
    for i in range(n-1,-1,-1):
        for j in range(i,n):
            if j>i and w[i]==w[j]:
                P[i][j]=min([D[i+1][j]]+[P[i][k]+D[k+1][j] for k in range(i+1,j) if w[k]==w[i]])
            D[i][j+1]=min([1+D[i+1][j+1]]+[P[i][k]+D[k+1][j+1] for k in range(i+1,j+1) if w[k]==w[i]])
    return D[0][-1]
def trace(w):
    out=literal(w)
    if out is None: return 'loss'
    v=w
    for i,j,c in out:
        assert v[i:j]==c*(j-i) and j-i>=2 and (i==0 or v[i-1]!=c) and (j==len(v) or v[j]!=c)
        v=v[:i]+v[j:]
    assert not v
    return ' '.join(f'{i}-{j}{c}' for i,j,c in out)
if __name__=='__main__':
    for line in Path(__file__).with_name('delayed15.txt').read_text().splitlines():
        w=line.split()[-1].translate(str.maketrans('012','abc'))
        print(w,[defect(w*k) for k in range(1,9)],flush=True)
    w='010112102011022'.translate(str.maketrans('012','abc'))
    print('zero-based half-open, current word',w)
    for k in [1,2,3,4]:
        print(k,trace(w*k), literal.cache_info(),flush=True)
    print('single deletions winning',sum(literal(w[:i]+w[i+1:]) is not None for i in range(len(w))))
    import sys
    if '--fifth' in sys.argv:
        literal.cache_clear()
        assert literal(w*5) is None
        print('power 5 loses, literal',literal.cache_info())
