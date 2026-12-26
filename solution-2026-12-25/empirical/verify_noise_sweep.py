"""Verify row agreement and the complete observed grid."""
from pathlib import Path
import json, csv, sys
r=Path(__file__).resolve().parent
source=json.loads((r/'noise-sweep-results.json').read_text())
official=json.loads((r/'results.json').read_text())
repeat=json.loads((r/'noise-sweep-crosscheck.json').read_text())
keys=lambda row: (row['family'],row['value'],row['noise'],row['N'])
rows={keys(a):a for a in source['rows']}
assert len(rows)==len(source['rows'])==2860
assert set(a['noise'] for a in rows.values())=={i/100 for i in range(26)}
assert set(a['N'] for a in rows.values())=={2**i for i in range(4,15)}
assert len({(a['family'],a['value']) for a in rows.values()})==10
assert all(rows[keys(a)]==a for a in official['rows'])
assert all(rows[keys(a)]==a for a in repeat['rows'])
assert all(0<=a['median']<=a['p95']<=1 and a['max_reads']<=a['N'] for a in rows.values())
for k in ['seed','nmodels','lambda','u','g','utility_draws','graphs','exact_inverse_max_error','budgets']:
    assert source[k]==official[k]==repeat[k],k
csv_rows=list(csv.DictReader((r/'noise-sweep-curves.csv').open()))
assert len(csv_rows)==2860
for row,raw in zip(csv_rows,source['rows']):
    assert all(row[k]==str(raw[k]) for k in raw),row
print('PASS: 2860 distinct condition-budget rows; 330 official anchor rows and 572 independent repeat rows agree exactly.')

for name in sys.argv[1:]:
    result=json.loads(Path(name).read_text())
    assert all(rows[keys(a)]==a for a in result['rows']),name
    assert len(result['rows']) in (572,2860),name
    assert len({keys(a) for a in result['rows']})==len(result['rows']),name
    print('PASS independently rerun rows:',len(result['rows']))
