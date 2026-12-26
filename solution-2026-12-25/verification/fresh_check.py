import os,re,subprocess,pathlib,time,sys,json
r=pathlib.Path(__file__).resolve().parent;s=r/'source'; lib=r/'mathlib'; bin=r/'lean-4.33.0-linux'/'bin'
for _ in range(180):
    if (r/'replay-result.json').exists(): break
    if 'FAIL ' in (r/'replay.log').read_text(errors='replace'): sys.exit('Source replay failed; no checker replay performed')
    time.sleep(10)
else: sys.exit('Source replay still pending after 30 minutes')
files={p.stem:p for p in s.glob('*.lean')};used=set()
for name,p in files.items():
    used |= set(re.findall(r'^import\s+(\S+)',p.read_text(),re.M)) & files.keys()
roots=sorted(set(files)-used)
assert roots
# New import-only module, no changed declarations or proofs.
audit=r/'audit';audit.mkdir(exist_ok=True);(audit/'AuditAll.lean').write_text('\n'.join('import '+m for m in roots)+'\n')
env=os.environ.copy(); env['PATH']=str(bin)+os.pathsep+env['PATH'];env['LEAN_PATH']=os.pathsep.join(map(str,[audit,s,lib/'.lake/build/lib/lean']+sorted(p/'.lake/build/lib/lean' for p in (lib/'.lake/packages').iterdir() if p.is_dir())))
print('Aggregate transitive roots:',roots,flush=True)
with open(r/'audit-all-build.log','w') as f:
    subprocess.run([str(bin/'lean'),'-t0','-o','AuditAll.olean','AuditAll.lean'],cwd=audit,env=env,stdout=f,stderr=subprocess.STDOUT,check=True)
print('Source-only aggregate compiled; starting built-in fresh kernel replay.',flush=True)
with open(r/'fresh-kernel.log','w') as f:
    result=subprocess.run([str(bin/'leanchecker'),'--verbose','--fresh','AuditAll'],cwd=audit,env=env,stdout=f,stderr=subprocess.STDOUT)
print('Fresh kernel exit code:',result.returncode,flush=True)
(r/'fresh-kernel-result.json').write_text(json.dumps({'roots':roots,'exit_code':result.returncode,'passed':result.returncode==0},indent=2));sys.exit(result.returncode)
