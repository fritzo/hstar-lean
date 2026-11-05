#!/usr/bin/env bash
# Build the library, save the full log, and list the slowest modules.
# Lake reports each rebuilt module's time; up-to-date modules are omitted.
#
# Usage: scripts/build_times.sh [log_file] [lake build args...]
set -euo pipefail
cd "$(dirname "$0")/.."
log=${1:-.lake/build_times.log}
shift || true
start=$(date +%s)
lake build "$@" 2>&1 | tee "$log" | grep -E 'error|warning|Build completed' || true
echo "wall: $(( $(date +%s) - start ))s  (log: $log)"
grep -E 'Built [^ ]+ \(' "$log" \
  | sed -E 's/.*Built ([^ ]+) \(([0-9.]+)(m?s)\).*/\2 \3 \1/' \
  | awk '{ s = ($2 == "ms") ? $1 / 1000 : $1; printf "%8.1fs  %s\n", s, $3 }' \
  | sort -rn | head -"${TOP:-20}"
