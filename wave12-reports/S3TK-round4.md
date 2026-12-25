# S3TK, round 4: every named hypothesis is a theorem
Branch `wave12-a`. The agent stopped at a usage limit during part (a); the session lead finished
(a) and did (b). `Classical.lean`: headers and docstrings only; no statement changed (rule 8a).
## (a) Q2 for factors moved to the library
- moved, statement verbatim: `def InvariantGeneratorScale`, now beside its proof in
  `SafeAgents/Axiomatics/ClassicalProofsScale.lean`; the trial copy in
  `Trial/Power/Axioms/FirstTheorems.lean` is deleted; the importers were rebuilt.
- proved `not_firstTheoremIP''` (Q1 only) and, after (b), `not_firstTheoremIP_uncond :
  ¬ FirstTheoremIP` with no hypothesis (`Trial/Power/Axioms/FirstIPVerdictUncond.lean`).
## (b) Q1: two hypotheses, both proved
- **proved** `quasiArithRepLottery_holds : QuasiArithRepLottery` (expected utility on finite
  lotteries; `ClassicalProofsLottery.lean`): calibration of each lottery on `[a, b]` against the
  mixtures of `δ_a` and `δ_b`; the normalised scales of two intervals agree.
- **proved** `quasiArithRepSeq_holds : QuasiArithRepSeq` (Debreu's additive representation, one
  interval, `n ≥ 3`; `ClassicalProofsSeq.lean`), elementary, no group theory:
  1. `ClassicalProofsSeqCount.lean`: covering and packing numbers of a step size (`StepPair`);
  2. `ClassicalProofsSeqStep.lean`: steps of different coordinates are comparable; a third
     coordinate gives transitivity (`stepLe_trans`) and the trade of units (`trade`);
     `lt_of_counts`: fewer units up than down lowers `Φ`;
  3. `ClassicalProofsSeqLimit.lean`: covering numbers for a unit that tends to zero, divided by
     that of a fixed interval, converge along an ultrafilter to an additive length
     (`exists_measure`), as in the construction of Haar measure;
  4. `ClassicalProofsSeq.lean`: the functions, the order (`order_iff`), their continuity.
- `ClassicalProofsOuter.lean`: `exists_outer_of_le_iff` (two functions that order a set alike,
  with intervals as images, differ by a continuous increasing function), used by both.
- No lemma was missing. Not used in the proofs: the continuity of `f` in Q2; that `S` is an
  interval enters Q1 for lotteries only for the continuity of `f`.
## Corollaries without any named hypothesis (`SafeAgents/Power/Axioms/UncondQ1.lean`)
`firstTheoremGAC_uncond`, `smFirstTheoremGACEnd_uncond` (level C), `firstTheoremIPRound_uncond`
(I), `smFirstTheoremPSum_uncond` (P), `smFirstTheoremTEv_uncond` (T), `smFirstTheoremLEv_uncond`
(L). The original theorems keep their arguments.
## What still takes a named hypothesis
By a script over the statements: 63 library theorems outside the `Uncond*` files (25 Q1-Seq only,
6 Q1-Lottery only, 2 Q2 only, 4 Q3 only, 26 several), and the closed claims that contain them as
premises. All can be discharged by application; none needs a new proof.
## Checks
- `leancheck` of every new file: 0 errors, 0 warnings; built: all `ClassicalProofs*`, `UncondQ1`
  to `UncondQ3`, `LevelCSelectionForms`, and in the trial `FirstIPVerdictUncond`, `Findings`,
  `FirstIP34E`, `Parallel`. `Classical.lean` changed (text), so the gate rebuilds its dependents.
- `#print axioms` of `quasiArithRepSeq_holds`, `quasiArithRepLottery_holds` and the six
  corollaries: `[propext, Classical.choice, Quot.sound]`.
- Arguments without an entry (`build.py --modules`, `check_argdocs.py`): 0 in all
  `ClassicalProofs*` files. Names were grepped for clashes: none.
## To merge
- `SafeAgents.lean`: `import SafeAgents.Axiomatics.` + `ClassicalProofsOuter`,
  `ClassicalProofsLottery`, `ClassicalProofsSeqCount`, `ClassicalProofsSeqStep`,
  `ClassicalProofsSeqLimit`, `ClassicalProofsSeq`; `SafeAgents/Power.lean`:
  `import SafeAgents.Power.Axioms.UncondQ1`. No trial copy to remove.
- `NAMES.md`: rows for `quasiArithRepSeq_holds`, `quasiArithRepLottery_holds`.
- Texts to update by their owners: `plan.md` rule 8a, `notes/normative-parameters.md`,
  `notes/phase-a-gac-ip.md` where they call Q1 to Q3 assumed.
## Points for the user's review
1. Rule 8a keeps the named arguments. Since all are theorems, they could now be removed
   everywhere (a mechanical change); this is the user's decision.
2. New definitions, devices of the proof only: `StepPair`, `covN`, `packN`, `covNum`, `SepData`,
   `StepLe`, `IsRuler`, `SmallR`, `BigR`.
