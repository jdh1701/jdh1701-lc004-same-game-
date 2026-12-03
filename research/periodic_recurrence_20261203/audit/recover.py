"""Usage: python recover.py ../samegame-handoff. Source directory from original ZIP."""
from pathlib import Path
from fractions import Fraction as F
from math import comb
import sys,csv,re
root=Path(sys.argv[1]).resolve()
here=Path(__file__).resolve().parent
code=root/'code'
W=list(map(int,re.findall('[0-9]+',(root/'README_START_HERE.md').read_text().split('Exact data: W_0..W_36 =')[1].split('(W_33')[0])))
assert len(W)==37
A={};log=[]
for p in sorted([*(code/'part1').rglob('ck4_*.txt'),*(code/'part4').glob('ck3*_20.txt'),*here.glob('fresh*.ck')]):
    records=[list(map(int,s.split()[1:])) for s in p.read_text().splitlines() if s.startswith('batch ')]
    n,a,split,batches=records[0][:4]
    assert all(t[:4]==[n,a,split,batches] and len(t)==6+a//2+(n-a)//2+3 for t in records),p
    assert sorted(t[4] for t in records)==list(range(batches)),p
    assert sum(t[5] for t in records)==3**(a-1),p
    s=list(map(sum,zip(*(t[6:] for t in records))))
    assert s[:2]==[0,0] and not any(s[n//2+1:]),p
    row=[0,3]
    for j in range(2,n//2+1):
        assert n*s[j]%j==0
        row.append(n*s[j]//j)
    assert sum(row)==W[n],(p,row)
    if n in A: assert A[n]==row,p
    A[n]=row
    log.append([n,a,n-a,batches,sum(row),str(p.relative_to(root)) if p.is_relative_to(root) else p.name])
assert set(A)==set(range(4,37)),set(range(4,37))-set(A)
print('validated batches, mass, pointed divisibility, W and repeated rows',len(log),'files',sum(t[3] for t in log),'batches')
def table(name,head,rows):
    with (here/name).open('w',newline='') as f:
        c=csv.writer(f); c.writerow(head);c.writerows(rows)
table('census-checks.csv',['n','left','right','batches','W','file'],sorted(log))
table('cyclic-counts.csv',['n','W']+[f'j{j}' for j in range(1,19)],([n,W[n],*A[n][1:],*([0]*(19-len(A[n])))] for n in sorted(A)))
G={}
for j in range(2,19):
    for k in range(j,37-j):
        n=k+j
        val=k*sum((-1)**i*comb(j,i)*F(A[n-i][j],3*(n-i)) for i in range(min(j,n-2*j)+1))
        assert val.denominator==1 and 0<=val<=comb(k,j)*(2**k+2*(-1)**k)//3,(k,j,val)
        G[k,j]=int(val)
        assert 3*n*sum(F(G[h,j],h)*comb(n-h-1,j-1) for h in range(j,k+1))==A[n][j]
table('mask-counts.csv',['k','j','G','source_length'],([k,j,v,k+j] for (k,j),v in G.items()))
print('inverted and re-lifted',len(G),'entries')
for j in range(5,10):
    raw=(code/'part7'/f'A{j}_values.txt').read_text()
    for s in [raw.split('G(k,')[1].split(':',1)[1].strip().splitlines()[0],raw.split(f'A{j}_n')[1].split(':',1)[1].strip().splitlines()[0]]:
        vals=list(map(int,re.findall(r'\d+',s)))
        seq=[G[k,j] for k in range(j,37-j)] if vals[0]==G[j,j] else [A[n][j] for n in range(2*j,37)]
        m=min(len(seq),len(vals))
        assert seq[:m]==vals[:m],(j,seq,vals)
        print('j',j,'first',vals[0],m,'matches;',len(seq)-m,'extra;',len(vals)-m,'beyond replay')
print('n36',A[36])
psi={}
for i in range(1,40):psi[i]=2**i-sum(v for d,v in psi.items() if i%d==0)
for k in range(4,33):
    K=k//2
    if k%2:
        j=(k-3)//2
        h=F(2**j*comb(j+2,3)*(j+7),2)
    else:
        h=F(2**K,8)*(2*(K-1)**2+comb(K+1,3)+4*(comb(K+3,4)-K*(K+1)+1)+2*comb(K+1,4))
        h-=sum(F(psi[d]*comb(K-N+3,3)*2**(K-N),2) for N in range(3,K+1) for d in range(1,N//3+1) if N%d==0)
    assert h*k==G[k,4],(k,h,G[k,4])
print('four-cyclic-run formula verified at all k=4..32')
for line in (here/'wstat19.txt').read_text().splitlines():
    if line.startswith('n='):n=int(line.split()[0][2:])
    if line.startswith(' cyc:') and n>=4: assert list(map(int,line.split()[1:]))==A[n]
print('all cyclic columns match wstat at n=4..19')
