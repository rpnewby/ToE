"""Build the original import environment for Step8CorrectedRealSource and replay A2RealSource in it.
Compiles from source, in dependency order, every module that has no admitted native olean, using the
sources in r2-source-application-20261112 and the DEEP Step 8 directory. Nothing is edited."""
import os, re, subprocess as s, hashlib, sys, json
B='/mnt/d/GRA/toe/WORK/native-d3-o22-20261102/execution/r2-source-application-20261112/'
DEEP='/mnt/d/GRA/toe/WORK/native-d3-o22-20261102/execution/DEEP/step8-native-chart-numer~771d/'
O='/home/robn/.cache/native-replay/olean/'
V='/home/robn/.cache/toe-verify-20261218'
OUT='/home/robn/.cache/native-replay/orig-env/'
os.makedirs(OUT, exist_ok=True)
lean='/home/robn/.elan/toolchains/leanprover--lean4---v4.34.1/bin/lean'
lp=s.run(['/home/robn/.elan/bin/lake','env','printenv','LEAN_PATH'],cwd=V,capture_output=True,text=True).stdout.strip()
env=dict(os.environ, LEAN_PATH=OUT+':'+O+':'+lp)
def src(n):
    for d in (DEEP, B):
        if os.path.exists(d+n+'.lean'): return d+n+'.lean'
def imports(path):
    return re.findall(r'^import\s+(\S+)', open(path).read(), re.M)
def have(n):
    if n.startswith(('Mathlib','Batteries','Aesop','Qq','Lean','Init','Std','ProofWidgets','Plausible')): return True
    return os.path.exists(OUT+n+'.olean') or os.path.exists(O+n+'.olean')
log={}
def build(n, depth=0):
    if have(n): return True
    p=src(n)
    if not p: log[n]='NO SOURCE'; return False
    for m in imports(p):
        if not build(m, depth+1): log[n]='MISSING DEP '+m; return False
    r=s.run([lean, p, '-o', OUT+n+'.olean'], env=env, capture_output=True, text=True, cwd=os.path.dirname(p))
    log[n]={'rc':r.returncode,'src_sha256':hashlib.sha256(open(p,'rb').read()).hexdigest(),'tail':(r.stdout+r.stderr)[-1500:]}
    return r.returncode==0
ok=build('Step8CorrectedRealSource')
for k,v in log.items():
    print('==',k, v if isinstance(v,str) else (v['rc'], v['src_sha256']))
    if not isinstance(v,str) and v['rc']!=0: print(v['tail'])
print('STEP8 BUILT', ok)
if ok:
    rp=sys.argv[1]
    r=s.run([lean, rp], env=env, capture_output=True, text=True, cwd=OUT)
    print('REPLAY<<<'); print(r.stdout[-5000:]); print(r.stderr[-1500:]); print('>>>', r.returncode)
    print('step8 olean', hashlib.sha256(open(OUT+'Step8CorrectedRealSource.olean','rb').read()).hexdigest())
