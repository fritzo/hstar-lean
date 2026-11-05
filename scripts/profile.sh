#!/usr/bin/env bash
# Report slow declarations (elaboration and kernel) in the given modules.
# Imports must already be built (run `lake build Hstar.Module` first).
#
# Usage: scripts/profile.sh [-t threshold_ms] Hstar.Module [Hstar.Other ...]
set -euo pipefail
cd "$(dirname "$0")/.."
threshold=1000
if [[ "${1:-}" == "-t" ]]; then threshold=$2; shift 2; fi
for mod in "$@"; do
  file="${mod//.//}.lean"
  start=$(date +%s)
  out=$(lake env lean -Dtrace.profiler=true -Dtrace.profiler.threshold="$threshold" \
    -Dprofiler=true -Dprofiler.threshold=1000000000 "$file" 2>&1 || true)
  echo "== $mod ($(( $(date +%s) - start ))s wall)"
  grep -E '^\s*(type checking|tactic execution|elaboration) [0-9]' <<<"$out" | sed 's/^\s*/  total /' || true
  grep -E '^\s*\[(Kernel|Elab\.command|Elab\.definition|Elab\.async)\]' <<<"$out" \
    | grep -v 'addDeclCore' \
    | awk '{ match($0, /\] \[[0-9.]+\]/); t = substr($0, RSTART + 3, RLENGTH - 4); print t "\t" $0 }' \
    | sort -rn | cut -f2- | sed -E 's/^\s*/  /' | head -20 || true
  grep -E 'error' <<<"$out" | head -5 || true
done
