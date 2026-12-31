#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
upstream=${YESMETA_ROOT:-.lake/packages/YesMetaZFC}
if [[ ! -d "$upstream" ]]; then
  if [[ -n "${YESMETA_ROOT:-}" ]]; then echo "Missing $upstream" >&2; exit 1; fi
  lake update
fi
pin=$(awk -F'"' '/^rev = / {print $2}' lakefile.toml)
[[ $(git -C "$upstream" rev-parse HEAD) == "$pin" ]] || { echo "Unexpected YesMetaZFC revision" >&2; exit 1; }
lib="$(realpath "$upstream")/.lake/build/lib/lean"
if [[ ! -f "$lib/YesMetaZFC/SetTheory/Pmax/Prep/MAPrepRel.olean" ]]; then
  (cd "$upstream" && python3 scripts/lean_cache.py get --repo lanxinge/YesMetaZFC)
fi
out=$(mktemp -d)
trap 'rm -f "$out"/*.olean "$out"/*.olean.* "$out"/*.ir; rmdir "$out"' EXIT
export LEAN_PATH="$lib:$out"
# 与 Lake 使用同一份钻石证明。手工编译时也只引入 Jensen 入口。
(cd ../../Jensen && lean -o "$out/Jensen.olean" Jensen.lean)
for module in Tree Cone Branch Extension Martin Diamond Sequences Levels Rows Construction Sealing Countermodel Independence \
    Line Intervals Gaps Marks GapTree GapOrder LineToTree MaxChain RegularOpen Cuts \
    ChainLine LineCCC Nonseparable Decisions TreeToLine Equivalence Suslin; do
  lean -o "$out/$module.olean" "$module.lean"
done
lean Audit.lean
