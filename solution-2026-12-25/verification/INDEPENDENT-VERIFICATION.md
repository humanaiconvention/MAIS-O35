# MAIS-O35 — independent machine verification

**Status (25 December 2026): passed.** This checks the exact sealed version 7 Lean source archive of the O35 candidate. It is not independent human peer review or a determination that MAIS has accepted the proposed crossover characterization.

## Results

| Check | Result |
| --- | --- |
| Source archive SHA-256 | `a932d58ece367c6c145f8e54c8080476539fc47546d9606ef3676efbd0771a22` (identical to the sealed archive) |
| Clean Linux compilation | 95/95 source modules, exit 0; 439/439 axiom dependency checks |
| Fresh original Lean kernel | `leanchecker --verbose --fresh AuditAll`, exit 0; all declarations of the aggregate and its imports replayed from a fresh environment |
| Alternate Lean4Lean kernel | `lean4lean --import --verbose o35-proof-closure.ndjson`, exit 0; 38,527 declarations checked |
| Exported proof targets | 439 distinct O35 declarations; all 439 observed in the alternate kernel's log |
| Axioms in exported closure | Exactly `propext`, `Quot.sound`, `Classical.choice` |

The aggregate `AuditAll.lean` contains only imports of `NoiselessOuter` and `SequenceGrid`, the two maximal roots in the 95-module source dependency graph. No proof declaration was changed. The alternate check used the dependencies of the 439 named declarations rather than unrelated Mathlib material. Lean4Lean is a separate reimplementation derived from Lean's C++ kernel; this check increases confidence but does not establish complete implementation independence.

## Pinned versions

- Lean 4.33.0, `d8b18978322de05a8f3dba51ef03cf5461676c17` (Linux x86_64).
- Mathlib, `db584cd6d46c92f209a44c0f1c829460d327499d`.
- Lean4Lean, `f38a4509971938efcad3474120b64c9b54dcde88`, branch `arena-v4.33.0`.
- lean4export, `15f6055e299ad5b89345e533cc2192f4cc00f659`, exporter and NDJSON format 3.1.0.
- Exported proof closure: 261,819,678 bytes, 4,882,739 NDJSON lines; SHA-256 `d5eb6a251258d7cf843f84b065ed442e1bda3ce7e3bb053161774093dfa882f9`. The large regenerated export is not included in this compact evidence archive.

## Reproduce

From the repository root, verify `sha256sum -c SHA256SUMS`. Run `python3 verification/verify_receipts.py` to validate the archived receipts (this is not a kernel replay). Use the source-only archive in `archives/` to create a fresh replay directory: 

```sh
python3 verification/prepare_replay.py /path/to/new-o35-replay
cd /path/to/new-o35-replay
```

The helper checks the original archive hash, extracts the sealed sources, and copies the replay scripts without copying any previous success receipts. Install the pinned Lean binary distribution as `lean-4.33.0-linux/` and check out the pinned Mathlib source as `mathlib/`. With Lean on `PATH`, retrieve the Mathlib caches for the actual source imports (`lake exe cache get` on those module names). Independently check out the pinned Lean4Lean repository as `lean4lean/`, and build its `lean4lean` and `lean4export` targets; verify the exporter's dependency commit matches the pin above. These are public source dependencies; no research proof modifications are required.

From that fresh replay directory, run:

```sh
set -o pipefail
python3 replay.py | tee replay.log
python3 fresh_check.py | tee fresh-check.log
python3 exported_kernel.py | tee exported-check.log
python3 verify_receipts.py
```

The first script rebuilds the 95 modules in documented order; the second builds the import-only aggregate and replays it using Lean's kernel; the third exports and checks the transitive closure of the 439 named declarations using Lean4Lean. The published verification receipts are kept separately in this repository. Check return codes and the axiom whitelist; use `python verify_receipts.py` to verify the recorded result and all 439 named targets against the alternate checker's log. The scripts expect the directory layout above and do not contact people, publish, or require any paid service. The strengthened replay also checks exact printed declaration names against the 439-name target list and rejects proof-hole tokens. The archived receipt consistency checker verifies the names, whitelist and recorded exit codes; it does not hash the absent proof export or rerun a kernel.

See `REVIEW-CHECKLIST.md` for the separate mathematical and specification review. The machine checks establish proof acceptance for the stated definitions, not whether those definitions and the variational result satisfy the intended original mathematical question.

### Dependency setup reference

The replay scripts expect a Linux x86_64 installation of [Lean 4.33.0](https://github.com/leanprover/lean4/releases/tag/v4.33.0) extracted as `lean-4.33.0-linux/`. The other dependencies are [Mathlib](https://github.com/leanprover-community/mathlib4) and [Lean4Lean](https://github.com/digama0/lean4lean), checked out at the revisions listed above. Use the matching Lean/Lake executable throughout. Obtain the required Mathlib cache modules (the external imports in `source/*.lean`), then build the alternate checker and exporter with Lake. Confirm the pinned commits before replay. No private files or paid services are needed.
