from pathlib import Path
from zipfile import ZipFile
import hashlib,io,ast,re,csv,sys,collections
base=Path(__file__).resolve().parent
out=[]
def inspect(data,level):
    with ZipFile(io.BytesIO(data)) as z:
        assert z.testzip() is None
        assert len(z.namelist())==len(set(z.namelist()))
        for t in z.infolist():
            if t.is_dir():continue
            a=z.read(t);p=Path(t.filename);ext=p.suffix or '(none)';status='';text=''
            if ext in ['.zip','.pdf']:status='container' if ext=='.zip' else 'PDF'
            else:
                try:text=a.decode();status='UTF-8'
                except UnicodeDecodeError:status='other'
            if ext=='.py':
                try:ast.parse(text);status='AST ok'
                except SyntaxError as e:status='AST error line '+str(e.lineno)
            out.append([level,str(p),len(a),hashlib.sha256(a).hexdigest(),status,len(text.splitlines()),text.count('/home/claude/'),text.count('/mnt/data/'),ext])
            if ext=='.zip':inspect(a,'inner')
inspect(Path(sys.argv[1]).read_bytes(),'outer')
with (base/'inventory.csv').open('w',newline='') as f:
    c=csv.writer(f);c.writerow(['level','path','size','sha256','read_test','lines','claude_paths','mnt_data_paths','extension']);c.writerows(out)
for l in ['outer','inner']:
    a=[t for t in out if t[0]==l]
    print(l,len(a),sum(t[2] for t in a),'bytes',collections.Counter(t[-1] for t in a),'unique',len(set(t[3] for t in a)))
    print('python with user-specific paths',sum(t[-1]=='.py' and bool(t[-2]+t[-3]) for t in a),'AST errors',[(t[1],t[4]) for t in a if 'error' in t[4]])
