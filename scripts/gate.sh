#!/usr/bin/env bash
# Commit gate: full build, `lake build Trial Audit`, textual audit; fails on any error or on an
# axiom outside propext, Classical.choice, Quot.sound. Run before every commit that touches Lean.
set -euo pipefail
cd "$(dirname "$0")/.."
export PATH="$HOME/.elan/bin:$PATH"
log=$(mktemp -d)
LEAN_NUM_THREADS=2 lake build > "$log/build.log" 2>&1 || { grep -A8 "error" "$log/build.log" | head -30; exit 1; }
# Trial modules whose check needs much memory (about 6 GB above the imports) are built alone
# first, since Lake builds independent modules in parallel; nothing is done when they are built.
for m in Trial.Levels.Hierarchy; do
  LEAN_NUM_THREADS=2 lake build "$m" > "$log/heavy.log" 2>&1 || { grep -A8 "error" "$log/heavy.log" | head -30; exit 1; }
done
LEAN_NUM_THREADS=2 lake build Trial Audit > "$log/audit.log" 2>&1 || { grep -A8 "error" "$log/audit.log" | head -30; exit 1; }
grep "audit:" "$log/audit.log"
grep "audit: .* in SafeAgents\.\*" "$log/audit.log" | grep -q "axioms reached: \[Quot.sound, Classical.choice, propext\]" || { echo "audit: unexpected axioms" >&2; exit 1; }
scripts/audit.sh
echo GATE-OK
