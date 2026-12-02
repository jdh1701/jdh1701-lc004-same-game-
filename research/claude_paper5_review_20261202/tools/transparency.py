"""Check: if u wins from the empty stack then sigma is reachable after reading u from sigma, for proper stacks sigma."""
import itertools, random, sys
sys.setrecursionlimit(10000)
def step(cur, ch):
    nxt=set()
    for st in cur:
        if st and st[-1]==ch: nxt.add(st); nxt.add(st[:-1])
        else: nxt.add(st+(ch,))
    return nxt
def support(start, u):
    cur={start}
    for ch in u: cur=step(cur,ch)
    return cur
bad=0; tested=0
for n in range(2,11):
    for u in itertools.product(range(3),repeat=n):
        if () not in support((),u): continue
        for h in range(0,4):
            for sig in itertools.product(range(3),repeat=h):
                if any(sig[i]==sig[i+1] for i in range(h-1)): continue
                tested+=1
                if sig not in support(sig,u): bad+=1; print('counterexample',u,sig)
print('tested',tested,'counterexamples',bad)
