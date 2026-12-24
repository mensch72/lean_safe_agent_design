#!/usr/bin/env bash
# Check one Lean file in a Lean slot, with the options of lakefile.toml (as scripts/check.sh);
# the imports of the file must have been built before. The full output goes to a log and only
# a summary is printed: the numbers of errors and warnings and the first lines of each error.
# Usage: scripts/leancheck.sh <file.lean> [log]
set -u
root="$(cd "$(dirname "$0")/.." && pwd)"
f="$1"; log="${2:-/tmp/leancheck-$(echo "$f" | tr '/' '_').log}"
cd "$root" || exit 2
start=$(date +%s)
"$root/scripts/leanslot.sh" lake env lean -Dpp.unicode.fun=true -DautoImplicit=false \
  -DrelaxedAutoImplicit=false -DmaxSynthPendingDepth=3 "$f" > "$log" 2>&1
rc=$?
e=$(grep -c ': error' "$log"); w=$(grep -c ': warning' "$log")
echo "leancheck $f: rc=$rc errors=$e warnings=$w seconds=$(( $(date +%s) - start )) log=$log"
grep -n -A6 ': error' "$log" | head -"${LEANCHECK_LINES:-40}"
exit $rc
