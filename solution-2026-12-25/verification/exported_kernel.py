import os,subprocess,pathlib,time,sys,json,hashlib
r=pathlib.Path(__file__).resolve().parent; lib=r/'mathlib'; bin=r/'lean-4.33.0-linux'/'bin'; exe=r/'lean4lean/.lake/build/bin/lean4lean'; exp=r/'lean4lean/.lake/packages/lean4export/.lake/build/bin/lean4export'; audit=r/'audit'; names=(r/'export-targets.txt').read_text().splitlines(); assert len(names)==439
p=r/'o35-proof-closure.ndjson'; env=os.environ.copy(); env['PATH']=str(bin)+os.pathsep+env['PATH']; env['LEAN_PATH']=os.pathsep.join(map(str,[audit,r/'source',lib/'.lake/build/lib/lean']+sorted(q/'.lake/build/lib/lean' for q in (lib/'.lake/packages').iterdir() if q.is_dir())))
print('Exporting exact transitive declaration closure of all 439 verified O35 declarations.',flush=True)
with p.open('wb') as out,(r/'export.log').open('wb') as err:
  ret=subprocess.run([str(exp),'AuditAll','--',*names],cwd=audit,env=env,stdout=out,stderr=err).returncode
if ret: sys.exit(f'export failed: {ret}')
with p.open('rb') as f: sha=hashlib.file_digest(f,'sha256').hexdigest()
print('Export bytes',p.stat().st_size,'SHA256',sha,flush=True)
with (r/'exported-kernel.log').open('wb') as out:
  ret=subprocess.run([str(exe),'--import','--verbose',str(p)],cwd=audit,env=env,stdout=out,stderr=subprocess.STDOUT).returncode
print('alternate exported-kernel exit',ret,flush=True)
(r/'exported-kernel-result.json').write_text(json.dumps({'targets':len(names),'export_bytes':p.stat().st_size,'sha256':sha,'exit_code':ret,'passed':ret==0},indent=2));sys.exit(ret)
