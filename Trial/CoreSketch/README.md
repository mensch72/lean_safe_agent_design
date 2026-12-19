# The tree view of the Stage 0 core sketch

The compiled sketch of the finite core (Stage 0, task 0.5) moved into the main library at the start
of Stage 1, unchanged in content: `SafeAgents/Core/Dist` (from `Meas` and `Dist`), `Core/Linear`,
`Core/Eval`, `Core/Fin` (from `Game`), `Metrics/Goals` (from `Metric`; since task 2.18
`Models/Goals` and `Power/Metrics`), `Examples/Toy` and `Bridges/Mathlib` (from `Bridges`); see plan
Appendix A.

Only `Views.lean` stays here: the tree view, compiled against a structural copy of the
responsibility library's tree type, and the set-valued staged operator of extension point B
(definition and locality). The tree view moves to `Models/EFG` with the trial of task 2.3, against
the library's real types; the set-valued operator goes to `Core/Sets`. The data of the GameTheory
bridge, which also stood in `Views.lean`, are in `Trial/GameTheoryBridge.lean` since task 2.14.

Build with `lake build Trial`; the axiom audit of this folder is `Audit/Sketch.lean`. Comments cite
the constraints of the Stage 0 design brief as `F1` to `F13` and `C1` to `C37`; the brief is a
working document and not part of this repository.
