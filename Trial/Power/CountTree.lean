import SafeAgents.Power.Axioms.CountTreeIndep
import SafeAgents.Power.Axioms.CountTreeFirst
import SafeAgents.Power.Axioms.CountTreeExamples
import SafeAgents.Power.Axioms.CountTreeCompat
import SafeAgents.Power.Axioms.CountTreeCompatTheta

/-!
# Trial: the bridge G0 on the domain of trees with singleton goals (step (g) of plan task 3.8)

The claims of `notes/phase-a-g-semimarkov.md`, Sections 4.3 to 4.6, on `singletonTreeDomain`
(`SafeAgents/Power/Axioms/CountTree.lean`). Every claim stated here so far is proved and lives
in the library, moved verbatim:

* `FirstTheoremCountTree`, `FirstTheoremCountTreeN2` (4.3):
  `SafeAgents/Power/Axioms/CountTreeFirst.lean`.
* `CountCompatRound` (4.4) with `countOfIP`: `SafeAgents/Power/Axioms/CountTreeCompat.lean`; its
  consequences (a) and (b), `CountCompatCN5` and `CountCompatTheta`:
  `SafeAgents/Power/Axioms/CountTreeCompatTheta.lean`.
* `CountSquareIndep`, `CountMixIndep` (4.5), `CountProdShort` (4.6), the note's claim on
  `mixCount` in the readings of the library, `CountMixIndepNote` (disproved), and the example
  with the reading of (CN2) on the children of one model, `CountMixIndepCut` (proved):
  `SafeAgents/Power/Axioms/CountTreeExamples.lean`.

The file is kept for the imports of the audit; it holds no claim and no `sorry`.

**Status**: no open claim.
-/

namespace SafeAgents

end SafeAgents
