import os, re, subprocess, pathlib, sys, json, time
root=pathlib.Path(__file__).resolve().parent
src=root/'source'; ml=root/'mathlib'; bin=root/'lean-4.33.0-linux'/'bin'
readme=next(src.glob('README*')).read_text()
order=[x.strip().rstrip(".") for x in re.search(r'in this order:\s*\n\s*([^\n]+)',readme).group(1).strip().split(',')]
assert len(order)==95 and set(order)=={p.stem for p in src.glob('*.lean')}
env=os.environ.copy(); env['PATH']=str(bin)+os.pathsep+env['PATH']
env['LEAN_PATH']=os.pathsep.join(map(str,[src,ml/'.lake/build/lib/lean']+sorted(p/'.lake/build/lib/lean' for p in (ml/'.lake/packages').iterdir() if p.is_dir())))
logs=root/'logs';logs.mkdir(exist_ok=True)
allowed={'propext','Classical.choice','Quot.sound'};total=0
expected_names=set((root/'export-targets.txt').read_text().splitlines());assert len(expected_names)==439
seen_names=set()
for ix,m in enumerate(order,1):
    start=time.monotonic(); p=src/(m+'.lean'); lines=p.read_text(); expected=len(re.findall(r'^#print axioms\b',lines,re.M));
    if re.search(r'\b(sorry|admit|native_decide)\b|^\s*axiom\s',lines,re.M):
        raise SystemExit(f'Unexpected proof-hole or axiom token in {m}; inspect source before proceeding.')
    f=logs/(m+'.log'); result=subprocess.run([str(bin/'lean'),'-t0','-o',m+'.olean',m+'.lean'],cwd=src,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True);f.write_text(result.stdout)
    found=re.findall(r'depends on axioms:\s*\[([^\]]*)\]',result.stdout,re.S); no=re.findall(r'does not depend on any axioms',result.stdout)
    bad=[v.strip() for a in found for v in a.split(',') if v.strip() and v.strip() not in allowed];
    names=re.findall(r"^'(.+)' (?:depends on axioms:|does not depend on any axioms)",result.stdout,re.M)
    if result.returncode or bad or len(found)+len(no)!=expected or len(names)!=expected or len(set(names))!=expected or not set(names)<=expected_names or seen_names.intersection(names):
        print(f'FAIL {m} exit={result.returncode} axiom_checks={len(found)+len(no)}/{expected} bad={bad}\n{result.stdout[-3500:]}',flush=True);sys.exit(1)
    seen_names.update(names)
    total+=expected
    print(f'{ix:02d}/95 {m}: {expected} checks, {time.monotonic()-start:.2f}s',flush=True)
assert total==439 and seen_names==expected_names
print('PASS all 95 modules, 439 checks, standard-axiom whitelist',flush=True)
(root/'replay-result.json').write_text(json.dumps({'modules':len(order),'axiom_checks':total,'passed':True},indent=2))
