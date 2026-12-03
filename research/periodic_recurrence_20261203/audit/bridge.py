"""Independent formal-series reversion, no CAS. Coefficients are integers throughout."""
from pathlib import Path
import csv,re,sys
root=Path(sys.argv[1])
W=list(map(int,re.findall('[0-9]+',(root/'README_START_HERE.md').read_text().split('Exact data: W_0..W_36 =')[1].split('(W_33')[0])))
here=Path(__file__).resolve().parent
fib=[0,1]
for _ in range(36):fib.append(sum(fib[-2:]))
def cumul(m):
    # K_n= -[z^n]M(z)^(1-n)/(n-1) for n>1 by Lagrange inversion.
    ans=[0,0]
    for n in range(2,len(m)):
        a=1-n; v=[1]
        for j in range(1,n+1):
            s=sum(((a+1)*i-j)*m[i]*v[j-i] for i in range(1,j+1))
            assert s%j==0;v.append(s//j)
        assert v[n]%a==0;ans.append(v[n]//a)
    return ans
K=cumul([1,0]+[1]*35)
B=cumul([1,0]+[2**n-2*n*fib[n-2]-1-(-1)**n for n in range(2,37)])
T=cumul(W)
b=[(y-2*x)//2 for x,y in zip(K,B)]
g=[(z-3*x-6*y)//6 for z,x,y in zip(T,K,b)]
assert all(T[j]==3*K[j]+6*b[j]+6*g[j] and B[j]==2*K[j]+2*b[j] for j in range(37))
print('gamma 15..21',g[15:22])
with (here/'cumulants.csv').open('w',newline='') as f:
 c=csv.writer(f);c.writerow(['n','one','two_falling','three_falling','ternary_cumulant','ternary_W']);c.writerows(zip(range(1,37),K[1:],b[1:],g[1:],T[1:],W[1:]))
def moments(q):
    k=[K[i]*q+b[i]*q*(q-1)+g[i]*q*(q-1)*(q-2)+{20:-415,21:-5607}.get(i,0)*q*(q-1)*(q-2)*(q-3) for i in range(22)]
    # powers of M, updating each column only after its moment is obtained
    m=[1];powers=[[1]+[0]*21 for _ in range(22)]
    for n in range(1,22):
        m.append(sum(k[i]*powers[i][n-i] for i in range(1,n+1)))
        for i in range(1,22):powers[i][n]=sum(m[j]*powers[i-1][n-j] for j in range(n+1))
    return m
assert moments(3)==W[:22]
vals=[moments(q)[21] for q in range(14)]
print('W21(0..13)',vals);assert vals[4]==70840767772
d=vals;fac=1;u=[]
for i in range(11):
    if i:fac*=i
    assert d[0]%fac==0;u.append(d[0]//fac)
    d=[b-a for a,b in zip(d,d[1:])]
assert not any(d)
print('W21 falling basis 0..10',u)
for q in range(14):
 t=1;s=0
 for j,v in enumerate(u):s+=v*t;t*=q-j
 assert s==vals[q]
