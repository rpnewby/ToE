"""Verify the immutable upstream source snapshots under vendor/.

Each vendor/<snapshot>/ holds a SNAPSHOT.json and a src/ tree. The set of
snapshot directories must equal EXPECTED. Every file under src/ must be listed, and its bytes must match the recorded sha256 (and, where
recorded, the upstream manifest hash). Nothing in a snapshot may be edited; a
snapshot is changed only by replacing it wholesale from a new pinned archive.
Python 3, standard library only. Exit status 1 on any mismatch.
"""
import hashlib
import json
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
# The snapshots this repository requires; a missing or unexpected one fails.
EXPECTED = {"gm-core-v1.0-20261026", "gm-strategy-completion-20261027"}
errors = []
count = 0
found = {p.name for p in (ROOT / "vendor").iterdir() if p.is_dir()}
for name in sorted(EXPECTED - found):
    errors.append(f"{name}: expected snapshot missing")
for name in sorted(found - EXPECTED):
    errors.append(f"{name}: unexpected snapshot directory")
for snap in sorted((ROOT / "vendor").iterdir()):
    if not snap.is_dir() or snap.name not in EXPECTED:
        continue
    meta = json.loads((snap / "SNAPSHOT.json").read_text(encoding="utf-8"))
    if meta.get("immutable") is not True:
        errors.append(f"{snap.name}: not marked immutable")
    listed = {}
    for row in meta["files"]:
        listed[row["path"]] = row
        if "manifest_sha256" in row and row["manifest_sha256"] != row["sha256"]:
            errors.append(f"{snap.name}/{row['path']}: differs from upstream manifest")
    present = {p.relative_to(snap).as_posix() for p in (snap / "src").rglob("*") if p.is_file()}
    for extra in sorted(present - set(listed)):
        errors.append(f"{snap.name}/{extra}: not listed in SNAPSHOT.json")
    for path, row in listed.items():
        f = snap / path
        if not f.is_file():
            errors.append(f"{snap.name}/{path}: missing")
            continue
        count += 1
        if hashlib.sha256(f.read_bytes()).hexdigest() != row["sha256"]:
            errors.append(f"{snap.name}/{path}: hash mismatch")
for e in errors:
    print("SNAPSHOT ERROR:", e)
if errors:
    sys.exit(1)
print(f"Snapshots verified: {count} files match their pinned hashes.")
