"""Run the public examples and the existing kernel audit on one opt-in import."""
from pathlib import Path
import argparse
import json
import re
import subprocess

BRIDGES = {
    "constructible": ("CheckConstructible.lean", ("Constructible", "Jensen")),
    "inner-model": ("CheckInnerModel.lean", ("InnerModel", "DoddJensen")),
    "boolean": ("CheckBoolean.lean", ("Forcing.Boolean",)),
}


def scoped_audit(scope):
    # All checks use the same declaration list and the same collectAxioms loop.
    # Restrict the required names to this bridge, but scan the entire import closure.
    _, names = BRIDGES[scope]
    module = "InfinitaryCombinatorics." + names[0]
    text = Path("Audit.lean").read_text(encoding="utf8")
    imports = re.findall(r"^import ([\w.]+)$", text, re.M)
    loop = "  for name in required do"
    if module not in imports or text.count(loop) != 1:
        raise ValueError("Audit layout changed")
    text = re.sub(r"^import [\w.]+\n", "", text, flags=re.M)
    belongs = " || ".join(f"(`InfinitaryCombinatorics.{n}).isPrefixOf name" for n in names)
    filtered = f"""  let selected := required.filter fun name => {belongs}
  if selected.isEmpty then throwError "No required bridge names"
  for name in selected do"""
    return f"import {module}\nimport Checks.Names\nimport Lean\n" + text.replace(loop, filtered)


def main(scope):
    check, _ = BRIDGES[scope]
    imports = re.findall(r"^import ([\w.]+)$", Path(check).read_text(encoding="utf8"), re.M)
    if not imports:
        raise ValueError(f"No module imports in {check}")
    subprocess.run(["lake", "build", "+Checks.Names:olean", *("+" + m for m in imports)], check=True)
    lock = json.loads(Path("lake-manifest.json").read_text(encoding="utf8"))
    for package in lock["packages"]:
        if package["name"] in {"mathlib", "YesMetaZFC"}:
            path = Path(lock["packagesDir"]) / package["name"]
            actual = subprocess.check_output(["git", "-C", path, "rev-parse", "HEAD"], text=True)
            if actual.strip() != package["rev"]:
                raise ValueError(f"Resolved revision mismatch for {path}")
    subprocess.run(["lake", "env", "lean", check], check=True)
    subprocess.run(["lake", "env", "lean", "--stdin"], input=scoped_audit(scope),
                   encoding="utf8", check=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("scope", choices=BRIDGES)
    scope = parser.parse_args().scope
    main(scope)
    # The graph-universe presentations import Constructible.NativeStatement
    # and Constructible.MorassInL. Test their consumer after upstream edits.
    if scope == "constructible":
        main("inner-model")
