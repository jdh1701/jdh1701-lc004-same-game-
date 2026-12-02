"""Physical-rule brute force: delete any maximal run of length >= 2. Also stack-model D.
Used to cross-validate sg.c on small n."""
import itertools, sys
from functools import lru_cache

@lru_cache(maxsize=None)
def wins(s):
    if not s: return True
    i = 0; n = len(s)
    while i < n:
        j = i
        while j < n and s[j] == s[i]: j += 1
        if j - i >= 2 and wins(s[:i] + s[j:]): return True
        i = j
    return False

def D_stack(s):
    # fusion stack: adjacent cells distinct; equal letter -> pop or stay, else push
    cur = {()}
    for ch in s:
        nxt = set()
        for st in cur:
            if st and st[-1] == ch:
                nxt.add(st); nxt.add(st[:-1])
            else:
                nxt.add(st + (ch,))
        cur = nxt
    return min(len(t) for t in cur)

for n in range(1, int(sys.argv[1]) + 1):
    W = T = bad = 0
    for t in itertools.product('abc', repeat=n):
        s = ''.join(t); d = D_stack(s); w = wins(s)
        if (d == 0) != w: bad += 1
        W += w; T += d
    print(n, W, T, 'mismatch' if bad else 'ok')
