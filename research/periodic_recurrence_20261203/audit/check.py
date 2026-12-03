"""Fast proof-package checks. A digest check alone cannot certify an enumeration."""
from pathlib import Path
from hashlib import sha256
from math import comb
from fractions import Fraction
from collections import Counter
import csv,sys,subprocess
root=Path(__file__).resolve().parent
def read(p):return (root/p).read_text()
def csvrows(p):return list(csv.DictReader(read(p).splitlines()))
assert __debug__,'Run without -O'
for line in read('SHA256SUMS').splitlines():
    digest,p=line.split('  ',1)
    assert sha256((root/p).read_bytes()).hexdigest()==digest,p
print('manifest OK')
assert Counter(r['level'] for r in csvrows('inventory.csv'))=={'outer':582,'inner':122}
assert len(csvrows('github-branches.csv'))==79
assert sum(int(r['ahead_of_main'])>0 for r in csvrows('github-branches.csv'))==5
A={int(r['n']):[int(r['j'+str(i)]) for i in range(1,19)] for r in csvrows('cyclic-counts.csv')}
W={int(r['n']):int(r['W']) for r in csvrows('cyclic-counts.csv')}
assert list(A)==list(range(4,37)) and all(sum(A[n])==W[n] for n in A)
assert W[36]==30570907777860201 and W[36]%216==105
assert len(csvrows('census-checks.csv'))==38 and sum(int(r['batches']) for r in csvrows('census-checks.csv'))==2132
G={(int(r['k']),int(r['j'])):int(r['G']) for r in csvrows('mask-counts.csv')}
assert len(G)==289
for k,j in G:
    n=k+j
    assert 3*n*sum(Fraction(G[t,j],t)*comb(n-t-1,j-1) for t in range(j,k+1))==A[n][j-1]
for ck in root.glob('fresh*.ck'):
    v=[list(map(int,line.split()[1:])) for line in ck.read_text().splitlines()]
    n,a,s,b=v[0][:4]
    assert all(x[:4]==[n,a,s,b] for x in v) and sorted(x[4] for x in v)==list(range(b))
    assert sum(x[5] for x in v)==3**(a-1)
    for j in range(2,n//2+1):assert n*sum(x[j+6] for x in v)==j*A[n][j-1]
print('11 rerun checkpoints, all length totals and 289 forward transforms OK')
assert read('active25.log').startswith(read('active22.log'))
assert len(read('active25.log').splitlines())==25
assert 'tested 1220703125 survivors 128' in read('sieve19.log')
assert len(read('sieve19.log').splitlines())==129
assert len(read('nested_checks.log').splitlines())==10 and read('nested_checks.log').count('log_identical True')==10
assert len(csvrows('boundary.csv'))==46
assert len(read('factored.log').splitlines())==5
a=[]
for line in read('quadratic.log').splitlines():
    if line.startswith('('):a.append([])
    a[-1].append(int(line.split()[-1]))
assert len(a)==5
for i,line in enumerate(read('factored.log').splitlines()):
    v=line.split();assert int(v[5])==5**11 and list(map(int,v[7::2]))==a[i] and a[i][-1]==0
print('the two degree-19 filters agree at every recorded precision')
for script,output in [('powers.py','powers.txt'),('lift18_check.py','lift18_check.log')]:
    assert subprocess.check_output([sys.executable,'-B',str(root/script)]).decode().splitlines()==read(output).splitlines()
print('physical witness, power defects and rank-18 lifts OK')
