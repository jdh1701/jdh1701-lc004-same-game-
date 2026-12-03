"""Re-run selected nested programs and compare with the shipped transcripts."""
from pathlib import Path
import subprocess,sys,hashlib
root=Path(sys.argv[1]).resolve()
for spec in ['audit_items','period_escape','period_profile','midpoint_boolean 7','endpoint_memory 12','single_bad_gap 12','one_loss_transfer --binary 15 --literal 13 --count 33','solitary_marker --count 24 --literal 13','joint_gaps --count 20 --literal 12','bad_pairs 16']:
    prog,*args=spec.split()
    run=subprocess.run([sys.executable,'-B',prog+'.py',*args],cwd=root,capture_output=True)
    exact=run.stdout==(root/(prog+'.log')).read_bytes()
    print(spec,run.returncode,'log_identical',exact,hashlib.sha256(run.stdout).hexdigest(),flush=True)
    if run.returncode or not exact:print(run.stderr.decode()[:450],run.stdout.decode()[:800],flush=True)
