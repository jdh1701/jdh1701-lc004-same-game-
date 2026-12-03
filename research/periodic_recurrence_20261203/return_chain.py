"""Direct signed-word construction for return chains. No third-party input."""
from functools import lru_cache
from itertools import product
from collections import Counter
import sys
assert __debug__
sys.setrecursionlimit(6000)
def signing(w):
    # Pair/triple grammar. Return one signing reducing to identity, or None.
    @lru_cache(None)
    def solve(i,end):
        if i==end:return ()
        x=int(w[i])+1
        for j in range(i+1,end):
            if w[j]!=w[i]:continue
            b=solve(i+1,j)
            if b is None:continue
            z=solve(j+1,end)
            if z is not None:return (x,)+b+(-x,)+z
            for k in range(j+1,end):
                if w[k]!=w[i]:continue
                c=solve(j+1,k)
                if c is not None:
                    d=solve(k+1,end)
                    if d is not None:return (x,)+b+(x,)+c+(x,)+d
    ret=solve(0,len(w));solve.cache_clear()
    return ret
def reduce(w):
    # Group adjacent syllables in the free product of copies of C3.
    stack=[]
    for i,a in enumerate(w):
        if not stack or abs(stack[-1][0])!=abs(a):
            stack.append((a,[i]))
        else:
            b,ix=stack.pop()
            if a==b:stack.append((-a,ix+[i]))
    return stack
def construct(word,cut):
    prefix=word[:cut];suffix=word[cut:]
    groups=reduce(prefix);h=len(groups)
    assert h<=min(cut,len(suffix))
    def variant(flip):
        a=list(prefix)
        for j in flip:
            for i in groups[j][1]:a[i]=-a[i]
        return tuple(a)
    if not h:result=prefix
    else:
        result=variant([0])+suffix
        for i in range(1,h):result+=variant([i-1,i])+suffix
        result+=variant([h-1])
    assert tuple(map(abs,result))==tuple(map(abs,word*h+prefix))
    assert not reduce(result)
    return h
def test(u,m):
    n=len(u);a=signing(u*m)
    if a is None:return None
    assert not reduce(a)
    heights=[]
    for j in range(1,m):
        h=construct(a,n*j)
        assert h<=n*min(j,m-j)
        heights.append(h)
    old=2*m*n*(m-1)
    bound=(m*n-1)*(m//2)+1
    concrete=max([1]+[m*h+j-m+1 for j,h in enumerate(heights,1)])
    assert concrete<=bound
    return heights,old,bound,concrete
if __name__=='__main__':
    count=Counter()
    for n in range(1,7):
        for u in map(''.join,product('012',repeat=n)):
            for m in range(1,6):
                r=test(u,m)
                if r is not None:
                    count['winning_blocks']+=1
                    count['nonzero_residues']+=m-1
                    count['empty_reduced_prefixes']+=r[0].count(0)
    print('All ternary roots of lengths 1..6, m=1..5:',dict(count))
    for u,m in [('010112102011022',4),('2021210010010120121000120121000200222',8)]:
        print('root',u,'m',m,'heights, prior, new universal, witness-specific:',test(u,m))
        a=signing(u*m)
        total=0
        for start in range(len(u)):
            b=a[start:]+a[:start]
            assert not reduce(b)
            for cut in range(1,len(a)):
                construct(b,cut);total+=1
        print('all physical phases and nonzero cut lengths checked:',total)
