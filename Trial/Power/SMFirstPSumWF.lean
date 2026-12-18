import SafeAgents.Power.Axioms.SMSuffPMean
import Trial.Power.SMLevels

/-!
# Trial: the log-sum form with (P4a) on well-formed models (wave 11)

The variant of `SMFirstTheoremPSum` (`Trial/Power/SMLevels.lean`) with the reading (P4a) with the
laws of the models (`AxiomP4aSMWF`, `SafeAgents/Power/Axioms/SMLevelsWF.lean`) in place of
`AxiomP4aSM`, beside it (ruling 112), as `SMFirstTheoremPWeightedScaleWF`
(`Trial/Power/SMCounterWF.lean`) beside the weighted claim. The variant asks less of the
aggregate, so it gives the claim (`smFirstTheoremPSum_of_WF`); its hypotheses are met together
(`exists_axiomsPSumWF`, `SafeAgents/Power/Axioms/SMSuffPMean.lean`), while whether any aggregate
meets `AxiomP4aSM` is open.
-/

namespace SafeAgents

/-- **The log-sum form of the aggregate, with (P4a) on well-formed models** (ruling 112, a
variant of `SMFirstTheoremPSum`). **Status**: [open]; its hypotheses are met
(`exists_axiomsPSumWF`). A proof needs, besides the realisations of several humans by static race
products (`SMMulti.multiPair`), profiles realised by the situations `M.sit πr πh` of models of the
SemiMarkov domain (`SemiMarkovModel`), with a bystander added by `SemiMarkovModel.addHuman`:
(P4a) speaks of those only, and the gadgets of the library are timed situations of another form.

The claim has no parameters. Inside it, the named hypotheses Q1 for sequences and for lotteries
and Q3 are arguments (rule 8a); for every capability object `C`, individual power object `I` and
aggregate `P` over ℝ, the hypotheses are those of `SMFirstTheoremPSum` with `AxiomP4aSMWF` in
place of `AxiomP4aSM`.

The result is that proposition: under them, `P` has `SMPPLogSumForm`. -/
def SMFirstTheoremPSumWF : Prop :=
  QuasiArithRepSeq → QuasiArithRepLottery → AdditiveOuter →
  ∀ (C : GACObject ℝ) (I : IPObject ℝ) (P : PPObject ℝ),
    AxiomC1cSM C → AxiomC2aSM C → AxiomC3tSM C → AxiomC4tSMEnd C → AxiomC5aSMEnd C →
    AxiomI1aSM C I → AxiomI2aSM C I → AxiomI3aSM C I → AxiomI4bSM C I → AxiomI7SSM I →
    AxiomP1aSM I P → AxiomP2aSM I P → AxiomP8SSM P → AxiomP3aSM I P → AxiomP4aSMWF I P →
    AxiomP5SCSM P →
    SMPPLogSumForm I P

/-- **The variant gives the claim** [proved]: (P4a) gives (P4a) with the laws of the models
(`axiomP4aSMWF_of_axiomP4aSM`).

* `h`: `SMFirstTheoremPSumWF`

The result is `SMFirstTheoremPSum`. -/
theorem smFirstTheoremPSum_of_WF (h : SMFirstTheoremPSumWF) : SMFirstTheoremPSum := by
  intro hQ1 hQL hAO C I P c1 c2 c3 c4 c5 i1 i2 i3 i4 i7 p1 p2 p8 p3 p4 p5
  exact h hQ1 hQL hAO C I P c1 c2 c3 c4 c5 i1 i2 i3 i4 i7 p1 p2 p8 p3
    (axiomP4aSMWF_of_axiomP4aSM p4) p5

end SafeAgents
