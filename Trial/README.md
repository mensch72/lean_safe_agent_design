# Trial definitions

Definitions and theorem statements written only to test whether the core can express an intended
use (plan Section 7.4, Stage 2). Unfinished proofs (`sorry`) are allowed here and nowhere else.

- The main library never imports anything from this folder.
- The default `lake build` does not build this folder; use `lake build Trial`.
- Check one file with `scripts/check.sh Trial/<file>.lean`.

| File | Content | Plan task |
|---|---|---|
| `CoreSketch/Views.lean` | the tree view, against a structural copy of the responsibility library's tree type; the set-valued staged operator | 2.3, 2.8 (to come) |
| `GameTheoryBridge.lean` | a real event game form compiled into GameTheory's `FOSG.Game`; it imports GameTheory, so `lake build Trial` compiles the modules of GameTheory that it needs (23 modules, about 30 s) | 2.14 |
