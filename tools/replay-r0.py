"""Rebuild the preserved R0 snapshot without any live IC object on Lean's path."""

import json
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

repo = Path(__file__).resolve().parent.parent
paper = repo / "Papers/Formalizations/R0"
snapshot = paper / "Snapshot"
library = json.loads((repo / "lake-manifest.json").read_text(encoding="utf-8"))
# The snapshot imports only Lean and Mathlib (plus Mathlib's own dependencies).
packages = repo / library["packagesDir"]
dependencies = [
    packages / entry["name"] / ".lake/build/lib/lean"
    for entry in library["packages"]
    if entry["type"] == "git" and entry["name"] != "YesMetaZFC"
]
assert (packages / "mathlib/.lake/build/lib/lean/Mathlib/Basic/Denumerable.olean").is_file(), (
    "Build pinned Mathlib before the R0 replay."
)

with TemporaryDirectory(prefix="ic-r0-snapshot-") as temporary:
    out = Path(temporary)
    env = os.environ | {"LEAN_PATH": os.pathsep.join(map(str, [out, *dependencies]))}
    modules = [
        (snapshot, "R0/Basic"),
        (snapshot, "R0/LowerBound"),
        (snapshot, "R0/SplittingNumber"),
        (snapshot, "R0/Transport"),
        (repo / "Papers", "Formalizations/R0/SnapshotTreeConstruction"),
        (snapshot, "R0/TreeConstruction"),
        (repo / "Papers", "Formalizations/R0/SnapshotMain"),
        (snapshot, "R0/Main"),
        (snapshot, "R0"),
    ]
    for root, module in modules:
        artifact = out / (module + ".olean")
        artifact.parent.mkdir(parents=True, exist_ok=True)
        subprocess.run(
            ["lean", "--root=" + str(root), "-o", str(artifact), str(root / (module + ".lean"))],
            cwd=repo,
            env=env,
            check=True,
        )
    subprocess.run(["lean", str(paper / "CheckR0.lean")], cwd=repo, env=env, check=True)
    print("Independent frozen R0 replay passed (9 modules and expanded statements).", flush=True)
