"""Select PR checks from the merge result. Ambiguous input uses every check."""
from pathlib import Path
import os
import re
import subprocess
import tomllib

FULL = ("all", True, True, True)
PROJECTS = ("Jensen", "Forcing/CountableSupport", "Principles/Suslin")


def git(*args):
    return subprocess.check_output(["git", *args])


def local_config(path, base):
    """Allow target registration, never changes to package or dependency settings."""
    old = git("show", f"{base}:{path}").decode("utf-8-sig")
    new = Path(path).read_text(encoding="utf-8-sig")
    if path == "Jensen/verify.ps1":
        def normalize(s):
            return re.sub(r"Checked \d+ Jensen theorems", "Checked N Jensen theorems", s)
        return normalize(old) == normalize(new)

    def settings(s):
        data = tomllib.loads(s)
        data.pop("defaultTargets", None)
        for library in data.pop("lean_lib", []):
            if set(library) - {"name", "roots"}:
                raise ValueError("Nonstandard library settings")
        return data
    return settings(old) == settings(new)


def select(paths, base):
    if not paths:
        return FULL
    roots = set()
    objects = set()
    for path in paths:
        if path.endswith(".md"):
            continue
        project, _, name = path.rpartition("/")
        if project in PROJECTS:
            if name == "lakefile.toml" or path == "Jensen/verify.ps1":
                if not local_config(path, base):
                    return FULL
            elif not name.endswith(".lean"):
                return FULL
            objects.add(project)
            if project == "Jensen":
                roots.add("constructible")
                # Suslin 只导入 Jensen.lean 的钻石证明。
                if name == "Jensen.lean":
                    objects.add("Principles/Suslin")
            if project == "Forcing/CountableSupport":
                roots.add("boolean")
        elif path == "CheckConstructible.lean" or re.fullmatch(
            r"InfinitaryCombinatorics/Constructible(?:/[^/]+)*\.lean", path
        ):
            roots.add("constructible")
        elif path == "CheckInnerModel.lean" or re.fullmatch(
            r"InfinitaryCombinatorics/InnerModel(?:/[^/]+)*\.lean", path
        ):
            roots.add("inner-model")
        elif path == "CheckBoolean.lean" or re.fullmatch(
            r"InfinitaryCombinatorics/Forcing/Boolean(?:/[^/]+)*\.lean", path
        ):
            roots.add("boolean")
        elif path.endswith(".lean") and (
            path.startswith(("InfinitaryCombinatorics/", "Papers/", "Formalizations/", "Checks/"))
            or "/" not in path
        ):
            roots.add("all")
        else:
            return FULL
    root = "all" if len(roots) > 1 else next(iter(roots), "sources")
    return (root, *(p in objects for p in PROJECTS))


def plan():
    if os.environ.get("GITHUB_EVENT_NAME") != "pull_request":
        return FULL
    try:
        parents = git("rev-list", "--parents", "-1", "HEAD").decode().split()[1:]
        if len(parents) != 2 or parents[0] != os.environ.get("PR_BASE"):
            return FULL
        # Disable rename detection so moves between projects test both sides.
        names = git("diff", "--no-renames", "--name-only", "-z", parents[0], "HEAD")
        return select([p.decode() for p in names.split(b"\0") if p], parents[0])
    except (OSError, ValueError, subprocess.CalledProcessError) as error:
        print(f"Using all checks ({type(error).__name__})")
        return FULL


if __name__ == "__main__":
    values = plan()
    with open(os.environ["GITHUB_OUTPUT"], "a", encoding="utf8") as out:
        for key, value in zip(("root", "jensen", "countable", "suslin"), values):
            line = f"{key}={str(value).lower()}"
            print(line)
            print(line, file=out)
