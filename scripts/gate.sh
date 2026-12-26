#!/usr/bin/env bash
# Commit gate: full build, `lake build Trial Audit`, textual audit; fails on any error or on an
# axiom outside propext, Classical.choice, Quot.sound. Run before every commit that touches Lean.
set -euo pipefail
cd "$(dirname "$0")/.."
export PATH="$HOME/.elan/bin:$PATH"
python3 tools/map/map.py --topics   # every module of Trial/ has exactly one topic
log=$(mktemp -d)
LEAN_NUM_THREADS=2 lake build > "$log/build.log" 2>&1 || { grep -A8 "error" "$log/build.log" | head -30; exit 1; }
LEAN_NUM_THREADS=2 lake build Trial Audit > "$log/audit.log" 2>&1 || { grep -A8 "error" "$log/audit.log" | head -30; exit 1; }
grep "audit:" "$log/audit.log"
grep "audit: .* in SafeAgents\.\*" "$log/audit.log" | grep -q "axioms reached: \[Quot.sound, Classical.choice, propext\]" || { echo "audit: unexpected axioms" >&2; exit 1; }
scripts/audit.sh
echo GATE-OK
