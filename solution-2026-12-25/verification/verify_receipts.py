from pathlib import Path
import json,re
r=Path(__file__).resolve().parent
assert json.loads((r/'replay-result.json').read_text())=={'modules':95,'axiom_checks':439,'passed':True}
fresh=json.loads((r/'fresh-kernel-result.json').read_text());assert fresh['passed'] is True and fresh['exit_code']==0
fresh_wrap=(r/'fresh-check.log').read_text()
assert re.findall(r'^Fresh kernel exit code: (\d+)$',fresh_wrap,re.M)==[str(fresh['exit_code'])]
assert re.findall(r'^Aggregate transitive roots: (.+)$',fresh_wrap,re.M)==[str(fresh['roots'])]

p=json.loads((r/'exported-kernel-result.json').read_text());assert p['passed'] and p['targets']==439 and p['exit_code']==0
export_wrap=(r/'exported-check.log').read_text()
assert re.findall(r'^alternate exported-kernel exit (\d+)$',export_wrap,re.M)==[str(p['exit_code'])]
assert re.findall(r'^Export bytes (\d+) SHA256 ([0-9a-f]+)$',export_wrap,re.M)==[(str(p['export_bytes']),p['sha256'])]

names=set((r/'export-targets.txt').read_text().splitlines());assert len(names)==439
logs=[p.read_text() for p in sorted((r/'logs').glob('*.log'))];assert len(logs)==95
printed=re.findall(r"^'(.+)' (?:depends on axioms:|does not depend on any axioms)",'\n'.join(logs),re.M)
assert len(printed)==439 and set(printed)==names
allowed={'propext','Quot.sound','Classical.choice'}
for entry in re.findall(r'depends on axioms:\s*\[([^\]]*)\]','\n'.join(logs),re.S):assert set(x.strip() for x in entry.split(','))<=allowed
assert p['sha256']=='d5eb6a251258d7cf843f84b065ed442e1bda3ce7e3bb053161774093dfa882f9' and p['export_bytes']==261819678
log=(r/'exported-kernel.log').read_text();added=set(re.findall(r'^adding \S+ (.+)$',log,re.M));assert names<=added
axioms=set(re.findall(r'^adding axiomDecl (.+)$',log,re.M)); assert axioms=={'propext','Quot.sound','Classical.choice'}
assert re.search(r'^checked 38527 declarations$',log,re.M)
print('Archived receipt consistency only; does not rebuild or replay an absent export.')
print(f'PASS: {len(names)} target declarations, 38,527 checked, three standard axioms only.')
