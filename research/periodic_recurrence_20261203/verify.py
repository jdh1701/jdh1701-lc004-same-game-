"""Verify the post-review receipts. This does not repeat the large enumerations."""
from pathlib import Path
import re,subprocess,sys
from itertools import permutations
from math import comb
root=Path(__file__).resolve().parent
assert __debug__, "Use Python without -O"
def lines(name):return (root/name).read_text().splitlines()
def table(name):return [tuple(map(int,x.split())) for x in lines(name)]
a=table('active27.txt')
assert [n for n,f in a]==list(range(1,28))
assert a==table('active27-second.txt')
assert lines('root-formula.log')[-1]=='both scalar columns agree through 12'
assert lines('root-formula.log')[:6] and all(x.endswith('least power 4 minima [0, 9, 6, 7]') for x in lines('root-formula.log')[:6])
assert a[:25]==table('audit/active25.log')
assert a[:26]==table('active26.txt')==table('active26-second.txt')
assert a[-2:]==[(26,1632988624257),(27,4927734943185)]
h={}
for n,f in a:
    assert 3<=f<=3**n and (3**n-f)%6==0
    h[n]=(3**n-f)//6
    for p in (5,7,11,13,17,19,23):
        b=1
        while n%(p*b)==0:b*=p
        if b>1:assert (h[n]-h[n//p])%b==0
print('Active census prefix, color orbit divisibility and rotation checks passed')
keys=[(20,0,0),(21,0,-8),(21,0,-7),(21,1,-5),(21,2,-2),(21,3,1)]
x=lines('degree20-all-five.log')+lines('degree21-five.log')
y=lines('quotient.log')
assert len(x)==len(y)==len(keys)
for k,u,v in zip(keys,x,y):
    assert u.endswith(' excluded') and 'stop' not in u
    row=dict(z.split('=') for z in u.split() if '=' in z)
    assert [int(row[z]) for z in ('r','s','t')]==list(k)
    assert [int(row[z]) for z in ('p','n','factor')]==[5,27,int(k[0]==21)]
    assert int(row['assignments'])==5**13
    v=v.split()
    assert tuple(map(int,v[1:6:2]))==k and int(v[7])==5**13
    survivors=[(int(m),int(n)) for m,n in re.findall(r'mod(\d+)=(\d+)',u)]
    assert [m for m,n in survivors]==[5**(i+1) for i in range(len(survivors))]
    assert survivors[-1][1]==0 and all(n>0 for _,n in survivors[:-1])
    assert survivors==[(int(m[3:]),int(n)) for m,n in zip(v[8::2],v[9::2])]
    print(k, [n for m,n in survivors])
for fn in ('degree19-replay.log','degree20-five.log','degree19-seven.log'):
    assert len(lines(fn))==(1 if 'seven' in fn else 5)
    assert all(x.endswith('=0 excluded') for x in lines(fn))
assert 'resource-stop unresolved' in lines('degree20-short-unresolved.log')[0]
assert all([int(y) for _,y in re.findall(r'mod(\d+)=(\d+)',s)]==list(map(int,t.split()[7::2]))
           for s,t in zip(lines('degree19-replay.log'),lines('audit/factored.log')))
print('All six elimination rows agree. The shorter unresolved test remains separate.')
seen=set()
for line in lines('audit/delayed15.txt'):
    w=line.split()[-1]
    assert len(w)==15 and w[0]!=w[-1]
    for perm in permutations('012'):
        v=w.translate(str.maketrans('012',''.join(perm)))
        for i in range(15):
            z=v[i:]+v[:i]
            assert z not in seen
            seen.add(z)
assert len(seen)==540
print('Six orbits give exactly 540 distinct labeled rotations')
subprocess.run([sys.executable,'-B',str(root/'audit/check.py')],check=True)
