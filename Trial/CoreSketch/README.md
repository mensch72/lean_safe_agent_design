# The compiled sketch of the finite core (Stage 0, task 0.5)

These nine files are the round-2 design of the finite core, compiled with Lean and Mathlib
`v4.36.0`: about 3,170 lines, 1,108 declarations, no `sorry`, `admit` or `native_decide`; the axiom
audit (`lake build Audit`, file `Audit/Sketch.lean`) finds only `propext`, `Classical.choice` and
`Quot.sound`. They record the representation choices L1 to L7 and L10 to L16 of plan Section 6.2
and are the starting point of Stage 1, which moves them into `SafeAgents/Core/` (plan Section 7.4).

| File | Content |
|---|---|
| `Meas` | reference layer: `Meas K α := α →₀ K`, kernels, `expect`, `bind`, laws |
| `Dist` | data layer: weighted lists `FinDist K α`, the denotation `toFinsupp`, agreement lemmas, `Enum` |
| `Linear` | recursion on the rank, the linear solver `linSolve`, lumping, elimination |
| `Eval` | the table evaluator `tableValue` and its agreement lemma |
| `Game` | `GameSig`, `EventGameForm`, `WF`, profiles, the path law, the staged recursion |
| `Metric` | goal meanings, goal-attainment capability `gac`, waypoint-sequence capability `seqCap` |
| `Toy` | a small model with all features, evaluated in the kernel |
| `Views` | the tree view (against a copy of the responsibility library's tree type), bridge data |
| `Bridges` | maps to Mathlib's `StdSimplex` and `PMF` |

Build with `lake build Trial.CoreSketch.Toy` (or any module; the folder is outside the default
build). Comments cite the constraints of the Stage 0 design brief as `F1` to `F13` and `C1` to
`C37`; the brief is a working document and not part of this repository. The choices themselves,
with reasons and the tests that could refute them, are in plan Section 6.2 and `DECISIONS.md`.
