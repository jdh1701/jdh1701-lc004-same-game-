"""Build a second census from the handoff without reflection quotienting.
Original source files remain separate. Reverse the fair iteration order in
the monotone phase closure to propagate information sooner. Retain all tests.
"""
from pathlib import Path
import sys,subprocess
root,dest=map(Path,sys.argv[1:3]);dest.mkdir(exist_ok=True,parents=True)
subprocess.run([sys.executable,str(Path(__file__).resolve().parent/'audit/parallel_active.py'),str(root),str(dest)],check=True)
orig=(root/'active_orbits.cpp').read_text()
assert orig.count('LIMIT=25;')==1
src=orig.replace('LIMIT=25;','LIMIT=27;')
v='for(int i=0;i<n;++i) {\n            int j=(i+1)%n;'
assert src.count(v)==1
src=src.replace(v,'for(int i=n-1;i>=0;--i) {\n            int j=(i+1)%n;')
(dest/'active_orbits.cpp').write_text(src)
