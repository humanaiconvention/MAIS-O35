"""Prepare a fresh replay directory, verifying the exact audited source archive."""
import hashlib
import pathlib
import shutil
import sys
import zipfile

if len(sys.argv) != 2:
    raise SystemExit("usage: python3 verification/prepare_replay.py NEW_DIRECTORY")
here = pathlib.Path(__file__).resolve().parent
archive = here.parent / "archives" / "MAIS-O35-native-Lean-verification-v7.zip"
expected = "a932d58ece367c6c145f8e54c8080476539fc47546d9606ef3676efbd0771a22"
if hashlib.sha256(archive.read_bytes()).hexdigest() != expected:
    raise SystemExit("sealed source archive digest mismatch")
destination = pathlib.Path(sys.argv[1]).resolve()
destination.mkdir(parents=True, exist_ok=False)
with zipfile.ZipFile(archive) as z:
    names = z.namelist()
    if len(names) != 96 or len(set(names)) != 96:
        raise SystemExit("unexpected source archive contents")
    for name in names:
        if pathlib.PurePosixPath(name).name != name:
            raise SystemExit("unexpected archive path")
    z.extractall(destination / "source")
for name in ("replay.py", "fresh_check.py", "exported_kernel.py",
             "verify_receipts.py", "export-targets.txt"):
    shutil.copyfile(here / name, destination / name)
print("Prepared 95 Lean sources and replay scripts; install pinned dependencies before running.")
