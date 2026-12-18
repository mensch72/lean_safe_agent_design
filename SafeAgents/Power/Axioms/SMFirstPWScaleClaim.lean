import SafeAgents.Power.Axioms.SMFirstPWScale
import SafeAgents.Power.Axioms.SMFirstIP

/-!
# The claims `SMFirstTheoremPWeightedScale`, `…WF` and `…C01`, proved

The claim `SMFirstTheoremPWeightedScale` of `Trial/Power/SMLevels.lean`, its variant with (P4a)
on the well-formed models `SMFirstTheoremPWeightedScaleWF` of `Trial/Power/SMCounterWF.lean` and
its variant with (C01) `SMFirstTheoremPWeightedScaleC01` of `Trial/Power/SMFirstPC01.lean`
(ruling 112), moved here with their statements unchanged, and their proofs: the weighted log-sum
form (`SMWLat.weightedForm`, `SafeAgents/Power/Axioms/SMFirstPWScale.lean`), which reads (P4a) on
the well-formed models only and does not use (C01). (P4a) implies (P4a) on the well-formed models
(`axiomP4aSMWF_of_axiomP4aSM`), so the first claim follows from the second.
-/

namespace SafeAgents

/-- **The weighted log-sum form with the scaling of the weights** (ruling 112, the repair of
`SMFirstTheoremPWeighted`). **Status**: [proved] (`smFirstTheoremPWeightedScale`, wave 11): every
non-empty weighted profile with positive weights is realised (the gadget of several humans with
other weights, `SMWLat.realise`), so by (Split) a profile with whole weights has the aggregate of
a profile with unit weights, where the log-sum form holds (`smFirstTheoremPSum`); the scaling by a
whole `q` (`AxiomPWScaleSM`) changes the aggregate by `−κ ld q`, which gives the form at rational
weights, and the continuity in a weight at all weights (`SMWLat.good_all`).

The claim has no parameters. Inside it, the named hypotheses Q1 for sequences and for lotteries
and Q3 are arguments (rule 8a); for every capability object `C`, individual power object `I` and
aggregate `P` over ℝ, the hypotheses are those of `SMFirstTheoremPWeighted` and the scaling
(`AxiomPWScaleSM`).

The result is that proposition: under them, `P` has `SMPPWeightedLogSumForm`. -/
def SMFirstTheoremPWeightedScale : Prop :=
  QuasiArithRepSeq → QuasiArithRepLottery → AdditiveOuter →
  ∀ (C : GACObject ℝ) (I : IPObject ℝ) (P : PPObject ℝ),
    AxiomC1cSM C → AxiomC2aSM C → AxiomC3tSM C → AxiomC4tSMEnd C → AxiomC5aSMEnd C →
    AxiomI1aSM C I → AxiomI2aSM C I → AxiomI3aSM C I → AxiomI4bSM C I → AxiomI7SSM I →
    AxiomP1aSM I P → AxiomP2aSM I P → AxiomP8SSM P → AxiomP3aSM I P → AxiomP4aSM I P →
    AxiomP5SCSM P →
    Weighted.AxiomP1a (SMWPPAt I P) → Weighted.AxiomSplit (SMWPPAt I P) → AxiomPWContSM I P →
    AxiomPWScaleSM I P →
    SMPPWeightedLogSumForm I P

/-- **The weighted log-sum form with the scaling of the weights, with (P4a) on well-formed
models** (ruling 112, a variant of `SMFirstTheoremPWeightedScale`). **Status**: [proved]
(`smFirstTheoremPWeightedScaleWF`, wave 11): `SMWLat.weightedForm`.

The claim has no parameters. Inside it, the named hypotheses Q1 for sequences and for lotteries
and Q3 are arguments (rule 8a); for every capability object `C`, individual power object `I` and
aggregate `P` over ℝ, the hypotheses are those of `SMFirstTheoremPWeightedScale` with
`AxiomP4aSMWF` in place of `AxiomP4aSM`.

The result is that proposition: under them, `P` has `SMPPWeightedLogSumForm`. -/
def SMFirstTheoremPWeightedScaleWF : Prop :=
  QuasiArithRepSeq → QuasiArithRepLottery → AdditiveOuter →
  ∀ (C : GACObject ℝ) (I : IPObject ℝ) (P : PPObject ℝ),
    AxiomC1cSM C → AxiomC2aSM C → AxiomC3tSM C → AxiomC4tSMEnd C → AxiomC5aSMEnd C →
    AxiomI1aSM C I → AxiomI2aSM C I → AxiomI3aSM C I → AxiomI4bSM C I → AxiomI7SSM I →
    AxiomP1aSM I P → AxiomP2aSM I P → AxiomP8SSM P → AxiomP3aSM I P → AxiomP4aSMWF I P →
    AxiomP5SCSM P →
    Weighted.AxiomP1a (SMWPPAt I P) → Weighted.AxiomSplit (SMWPPAt I P) → AxiomPWContSM I P →
    AxiomPWScaleSM I P →
    SMPPWeightedLogSumForm I P

/-- **`SMFirstTheoremPWeightedScaleWF` holds** [proved]: `SMWLat.weightedForm`.

It has no parameters; the result is the claim `SMFirstTheoremPWeightedScaleWF`. -/
theorem smFirstTheoremPWeightedScaleWF : SMFirstTheoremPWeightedScaleWF :=
  fun hQ1 hQL hAO _ _ _ h1 h2 h3 h4 h5 hI1 hI2 hI3 hI4 hI7 hP1 hP2 hP8 hP3 hP4 hP5 hW1 hWS hWC
    hWSc =>
    SMWLat.weightedForm hQ1 hQL hAO h1 h2 h3 h4 h5 hI1 hI2 hI3 hI4 hI7 hP1 hP2 hP8 hP3 hP4 hP5
      hW1 hWS hWC hWSc

/-- **`SMFirstTheoremPWeightedScale` holds** [proved]: (P4a) gives (P4a) on the well-formed
models (`axiomP4aSMWF_of_axiomP4aSM`), so `smFirstTheoremPWeightedScaleWF` applies.

It has no parameters; the result is the claim `SMFirstTheoremPWeightedScale`. -/
theorem smFirstTheoremPWeightedScale : SMFirstTheoremPWeightedScale :=
  fun hQ1 hQL hAO C I P h1 h2 h3 h4 h5 hI1 hI2 hI3 hI4 hI7 hP1 hP2 hP8 hP3 hP4 hP5 hW1 hWS hWC
    hWSc =>
    smFirstTheoremPWeightedScaleWF hQ1 hQL hAO C I P h1 h2 h3 h4 h5 hI1 hI2 hI3 hI4 hI7 hP1 hP2
      hP8 hP3 (axiomP4aSMWF_of_axiomP4aSM hP4) hP5 hW1 hWS hWC hWSc

/-- **The weighted log-sum form with the scaling of the weights, with (C01)** (ruling 112, a
variant of `SMFirstTheoremPWeightedScale`). **Status**: [proved]
(`smFirstTheoremPWeightedScaleC01`, wave 11): `smFirstTheoremPWeightedScale`, with (C01) unused.

The claim has no parameters. Inside it, the named hypotheses Q1 for sequences and for lotteries
and Q3 are arguments (rule 8a); for every capability object `C`, individual power object `I` and
aggregate `P` over ℝ, the hypotheses are those of `SMFirstTheoremPWeightedScale` and (C01).

The result is that proposition: under them, `P` has `SMPPWeightedLogSumForm`. -/
def SMFirstTheoremPWeightedScaleC01 : Prop :=
  QuasiArithRepSeq → QuasiArithRepLottery → AdditiveOuter →
  ∀ (C : GACObject ℝ) (I : IPObject ℝ) (P : PPObject ℝ),
    AxiomC1cSM C → AxiomC2aSM C → AxiomC3tSM C → AxiomC4tSMEnd C → AxiomC5aSMEnd C →
    AxiomC01SM C →
    AxiomI1aSM C I → AxiomI2aSM C I → AxiomI3aSM C I → AxiomI4bSM C I → AxiomI7SSM I →
    AxiomP1aSM I P → AxiomP2aSM I P → AxiomP8SSM P → AxiomP3aSM I P → AxiomP4aSM I P →
    AxiomP5SCSM P →
    Weighted.AxiomP1a (SMWPPAt I P) → Weighted.AxiomSplit (SMWPPAt I P) → AxiomPWContSM I P →
    AxiomPWScaleSM I P →
    SMPPWeightedLogSumForm I P

/-- **`SMFirstTheoremPWeightedScaleC01` holds** [proved]: `smFirstTheoremPWeightedScale`, with
(C01) unused.

It has no parameters; the result is the claim `SMFirstTheoremPWeightedScaleC01`. -/
theorem smFirstTheoremPWeightedScaleC01 : SMFirstTheoremPWeightedScaleC01 :=
  fun hQ1 hQL hAO C I P h1 h2 h3 h4 h5 _ hI1 hI2 hI3 hI4 hI7 hP1 hP2 hP8 hP3 hP4 hP5 hW1 hWS hWC
    hWSc =>
    smFirstTheoremPWeightedScale hQ1 hQL hAO C I P h1 h2 h3 h4 h5 hI1 hI2 hI3 hI4 hI7 hP1 hP2 hP8
      hP3 hP4 hP5 hW1 hWS hWC hWSc

end SafeAgents
