#!/usr/bin/env bash
# Audit of the main build (plan Section 9.1): no `sorry`, no `admit`, no `native_decide`, no added
# axioms in `SafeAgents/`. `Trial/` is exempt (unfinished proofs are allowed there).
# This is a textual check; it complements, and does not replace, `#print axioms` on main theorems.
set -euo pipefail
cd "$(dirname "$0")/.."
pattern='(^|[^[:alnum:]_.])(sorry|admit|native_decide)([^[:alnum:]_]|$)|^[[:space:]]*(private |protected )?axiom[[:space:]]'
if grep -rnE --include='*.lean' "$pattern" SafeAgents SafeAgents.lean; then
  echo "audit: FAILED (see the lines above)" >&2
  exit 1
fi
echo "audit: ok"
