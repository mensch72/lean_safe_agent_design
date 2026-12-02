#!/usr/bin/env bash
# Check single Lean files without building anything downstream (plan Section 8.2, rule 9).
# Usage: scripts/check.sh SafeAgents/Core/Dist.lean [more files]
# The imports of each file must have been built before (run `lake build` once per batch).
set -euo pipefail
export PATH="$HOME/.elan/bin:$PATH"
cd "$(dirname "$0")/.."
status=0
for f in "$@"; do
  echo "== $f"
  lake env lean "$f" || status=1
done
exit $status
