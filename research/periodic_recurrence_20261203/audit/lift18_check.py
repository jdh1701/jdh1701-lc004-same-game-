"""Independent finite-difference lift of the sole survivor mod seven.
Run with Python 3.9+ without -O. Uses the 25 counts and the degree-18 sieve output.
"""
from pathlib import Path
root=Path(__file__).resolve().parent
h=[0]
for line in (root/'active25.log').read_text().splitlines():
    n,f=map(int,line.split());assert n==len(h) and (3**n-f)%6==0
    h.append((3**n-f)//6)
rows=(root/'sieve.log').read_text().splitlines()
assert len(rows)==2 and 'tested 1977326743 survivors 1' in rows[1]
c=list(map(int,rows[0].split()));assert len(c)==18
def err(c,m,extra):
    seq=[0]+[x%m for x in h[1:19]]
    for n in range(19,m*extra+1):seq.append(sum(x*y for x,y in zip(c,reversed(seq[-18:])))%m)
    return [(seq[n]-h[n])%m for n in range(19,26)]+[(seq[j*m]-seq[j*(m//7)])%m for j in range(1,extra+1)]
assert not any(err(c,7,18))
for m in [49,343]:
    p=m//7
    base=err(c,m,21);assert not any(x%p for x in base)
    a=[[] for _ in base]
    for j in range(18):
        u=c[:];u[j]+=p
        for row,v,b in zip(a,err(u,m,21),base):
            assert (v-b)%p==0
            row.append(((v-b)//p)%7)
    for row,b in zip(a,base):row.append((-b//p)%7)
    for j in range(18):
        pivot=next(i for i in range(j,len(a)) if a[i][j])
        a[pivot],a[j]=a[j],a[pivot]
        a[j]=[x*pow(a[j][j],-1,7)%7 for x in a[j]]
        for i in range(len(a)):
            if i!=j:a[i]=[(x-a[i][j]*y)%7 for x,y in zip(a[i],a[j])]
    assert all(not any(row) for row in a[18:])
    c=[x+p*row[-1] for x,row in zip(c,a)]
    assert not any(err(c,m,21))
    print('mod',m,'rank',18,'trace',c[0],'vector',c)
assert c[0]==82 and min(c[0],343-c[0])>=54
print('degree 18 excluded given the base sieve and census')
