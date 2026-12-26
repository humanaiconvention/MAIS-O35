"""Reproduce and compare all ten families of the supplementary noise sweep.

Run from any directory using Python 3 and Node.js, no external packages.
Optional --workers controls concurrent family runs. Node version is reported;
exact row and fit comparison is required, per-family raw SHA is informational
if a different Node runtime serializes JSON differently.
"""
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import argparse, hashlib, json, subprocess

root = Path(__file__).resolve().parent
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('--workers', type=int, default=2, choices=range(1, 11))
args = parser.parse_args()
source = root / 'noise-sweep-results.json'
original = json.loads(source.read_bytes())
receipt = json.loads((root / 'noise-sweep-full-replay-receipt.json').read_text())
assert hashlib.sha256(source.read_bytes()).hexdigest() == receipt['source_sha256']
print(subprocess.check_output(['node','--version'], text=True).strip(), flush=True)

def replay(i):
    raw = subprocess.check_output(['node', str(root / 'noise-sweep.cjs'), str(i)])
    result = json.loads(raw)
    for k in original:
        if k not in ('purpose','rows','fits'):
            assert result[k] == original[k], (i,k)
    assert len(result['rows']) == 286
    assert len(result['fits']) == 52
    digest = hashlib.sha256(raw).hexdigest()
    print(f'Family {i}: {len(result["rows"])} rows; raw SHA256 {digest}', flush=True)
    return result

with ThreadPoolExecutor(max_workers=args.workers) as pool:
    results = list(pool.map(replay, range(10)))
assert [row for r in results for row in r['rows']] == original['rows']
assert [fit for r in results for fit in r['fits']] == original['fits']
print('PASS: all 2,860 condition-budget rows and 520 fit records reproduced exactly.')
