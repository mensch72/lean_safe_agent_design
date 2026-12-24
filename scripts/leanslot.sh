#!/usr/bin/env bash
# Run one Lean or lake command in a free Lean slot (for sessions with several agents).
# Usage: scripts/leanslot.sh <command...>
# Slots are the lock files /tmp/lean-slot-N.lock (N = 1..LEAN_SLOTS, default 4). The command
# starts only when a slot is free and LEAN_MINFREE_MB (default 3500) of memory are available;
# until then this script waits. A session that runs the gate while agents work lets the gate
# hold one slot: flock /tmp/lean-slot-4.lock scripts/gate.sh
SLOTS=${LEAN_SLOTS:-4}
MINFREE_MB=${LEAN_MINFREE_MB:-3500}
export PATH="$HOME/.elan/bin:$PATH"
export LEAN_NUM_THREADS=${LEAN_NUM_THREADS:-2}
if [ $# -eq 0 ]; then echo "usage: leanslot.sh <command...>" >&2; exit 2; fi
while true; do
  avail=$(awk '/MemAvailable/ {print int($2/1024)}' /proc/meminfo)
  if [ "$avail" -ge "$MINFREE_MB" ]; then
    for i in $(seq 1 "$SLOTS"); do
      exec 9>"/tmp/lean-slot-$i.lock"
      if flock -n 9; then
        "$@" 9>&-
        exit $?
      fi
      exec 9>&-
    done
  fi
  sleep $((2 + RANDOM % 4))
done
