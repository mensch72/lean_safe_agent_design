import SafeAgents.Power.Axioms.SMSuffP4
import Trial.Power.SMCounter

/-!
# Trial: the weighted log-sum form with (P4a) on well-formed models (wave 11)

The variants of `SMFirstTheoremPWeighted` and `SMFirstTheoremPWeightedScale`
(`Trial/Power/SMLevels.lean`) with the reading (P4a) with the laws of the models
(`AxiomP4aSMWF`, `SafeAgents/Power/Axioms/SMLevelsWF.lean`) in place of `AxiomP4aSM`. The variant
asks less of the aggregate, so each variant of a claim gives the claim
(`smFirstTheoremPWeighted_of_WF`, `smFirstTheoremPWeightedScale_of_WF`).

`SMFirstTheoremPWeightedWF` is refuted outright, given the named hypotheses Q1 and Q3
(`not_smFirstTheoremPWeightedWF`): the objects `levelCEndGAC 1`, `smLdSumIP (levelCEndGAC 1) 1`
and `smWLogSumPP (smLdSumIP (levelCEndGAC 1) 1) 1 1` meet every hypothesis, (P4a) with the laws
of the models included (`smWLogSumPP_axiomP4aSMWF`), and so does the aggregate perturbed by
`sin (π W)` (`axiomP4aSMWF_sinWeight`).

The trial imports `SafeAgents.Power.Axioms.SMSuffP4` and `Trial.Power.SMCounter` (with it
`Trial.Power.SMLevels`, for the claims); it has no `sorry`.
-/

namespace SafeAgents

/-- **The weighted log-sum form on the SemiMarkov domain, with (P4a) on well-formed models**
(ruling 112, a variant of `SMFirstTheoremPWeighted`). **Status**: [proved false] given Q1 and Q3
(`not_smFirstTheoremPWeightedWF`), by the counter-model of `SMFirstTheoremPWeighted`.

The claim has no parameters. Inside it, the named hypotheses Q1 for sequences and for lotteries
and Q3 are arguments (rule 8a); for every capability object `C`, individual power object `I` and
aggregate `P` over ℝ, the hypotheses are those of `SMFirstTheoremPWeighted` with
`AxiomP4aSMWF` in place of `AxiomP4aSM`.

The result is that proposition: under them, `P` has `SMPPWeightedLogSumForm`. -/
def SMFirstTheoremPWeightedWF : Prop :=
  QuasiArithRepSeq → QuasiArithRepLottery → AdditiveOuter →
  ∀ (C : GACObject ℝ) (I : IPObject ℝ) (P : PPObject ℝ),
    AxiomC1cSM C → AxiomC2aSM C → AxiomC3tSM C → AxiomC4tSMEnd C → AxiomC5aSMEnd C →
    AxiomI1aSM C I → AxiomI2aSM C I → AxiomI3aSM C I → AxiomI4bSM C I → AxiomI7SSM I →
    AxiomP1aSM I P → AxiomP2aSM I P → AxiomP8SSM P → AxiomP3aSM I P → AxiomP4aSMWF I P →
    AxiomP5SCSM P →
    Weighted.AxiomP1a (SMWPPAt I P) → Weighted.AxiomSplit (SMWPPAt I P) → AxiomPWContSM I P →
    SMPPWeightedLogSumForm I P

/-- **The variant gives the claim** [proved]: (P4a) gives (P4a) with the laws of the models
(`axiomP4aSMWF_of_axiomP4aSM`).

* `h`: `SMFirstTheoremPWeightedWF`

The result is `SMFirstTheoremPWeighted`. -/
theorem smFirstTheoremPWeighted_of_WF (h : SMFirstTheoremPWeightedWF) :
    SMFirstTheoremPWeighted := by
  intro hQ1 hQL hAO C I P c1 c2 c3 c4 c5 i1 i2 i3 i4 i7 p1 p2 p8 p3 p4 p5 w1 ws wc
  exact h hQ1 hQL hAO C I P c1 c2 c3 c4 c5 i1 i2 i3 i4 i7 p1 p2 p8 p3
    (axiomP4aSMWF_of_axiomP4aSM p4) p5 w1 ws wc

/-- **`SMFirstTheoremPWeightedWF` fails wherever its hypotheses are met with a witness** [proved]:
as `not_smFirstTheoremPWeighted_of_witness`, with the transfer `axiomP4aSMWF_sinWeight`.

* `hQ1`: the named hypothesis Q1 for sequences (`QuasiArithRepSeq`)
* `hQL`: the named hypothesis Q1 for lotteries (`QuasiArithRepLottery`)
* `hAO`: the named hypothesis Q3 (`AdditiveOuter`)
* `C`: the capability object (level C) over ℝ
* `I`: the individual power object (level I) over ℝ
* `P`: the aggregate object (level P) over ℝ
* `c1`, `c2`, `c3`, `c4`, `c5`: (C1c), (C2a), (C3-t), and (C4-t) and (C5a) read at the end of the
  event, for `C`
* `i1`, `i2`, `i3`, `i4`, `i7`: (I1a), (I2a), (I3a), (I4b) and (I7-S) for `C`, `I`
* `p1`, `p2`, `p8`, `p3`, `p5`: (P1a), (P2a), (P8-S), (P3a) and (P5-SC) for `I`, `P`
* `p4`: (P4a) with the laws of the models for `I`, `P`
* `w1`, `ws`: (P1a) and (Split) for weighted players, for `I`, `P`
* `wc`: the continuity in a weight, for `I`, `P`
* `x₀`: the power of the human
* `v₁`, `v₂`, `v₃`: the aggregates of `P` at the three profiles (implicit)
* `h₁`, `h₂`, `h₃`: the profiles `{(1, x₀)}`, `{(2, x₀)}` and `{(1/2, x₀)}` are realised with the
  aggregates `v₁`, `v₂` and `v₃`

The result is `¬ SMFirstTheoremPWeightedWF`. -/
theorem not_smFirstTheoremPWeightedWF_of_witness (hQ1 : QuasiArithRepSeq)
    (hQL : QuasiArithRepLottery) (hAO : AdditiveOuter) (C : GACObject ℝ) (I : IPObject ℝ)
    (P : PPObject ℝ) (c1 : AxiomC1cSM C) (c2 : AxiomC2aSM C) (c3 : AxiomC3tSM C)
    (c4 : AxiomC4tSMEnd C) (c5 : AxiomC5aSMEnd C) (i1 : AxiomI1aSM C I) (i2 : AxiomI2aSM C I)
    (i3 : AxiomI3aSM C I) (i4 : AxiomI4bSM C I) (i7 : AxiomI7SSM I) (p1 : AxiomP1aSM I P)
    (p2 : AxiomP2aSM I P) (p8 : AxiomP8SSM P) (p3 : AxiomP3aSM I P) (p4 : AxiomP4aSMWF I P)
    (p5 : AxiomP5SCSM P) (w1 : Weighted.AxiomP1a (SMWPPAt I P))
    (ws : Weighted.AxiomSplit (SMWPPAt I P)) (wc : AxiomPWContSM I P) (x₀ : ℝ) {v₁ v₂ v₃ : ℝ}
    (h₁ : SMWPPAt I P {((1 : ℝ), x₀)} v₁) (h₂ : SMWPPAt I P {((2 : ℝ), x₀)} v₂)
    (h₃ : SMWPPAt I P {((1 / 2 : ℝ), x₀)} v₃) : ¬ SMFirstTheoremPWeightedWF := by
  intro hF
  exact not_both_weightedLogSumForm_sinWeight I P
    (hF hQ1 hQL hAO C I P c1 c2 c3 c4 c5 i1 i2 i3 i4 i7 p1 p2 p8 p3 p4 p5 w1 ws wc)
    (hF hQ1 hQL hAO C I P.sinWeight c1 c2 c3 c4 c5 i1 i2 i3 i4 i7
      (axiomP1aSM_sinWeight I P p1) (axiomP2aSM_sinWeight I P p2) (axiomP8SSM_sinWeight P p8)
      (axiomP3aSM_sinWeight I P p3) (axiomP4aSMWF_sinWeight I P p4) (axiomP5SCSM_sinWeight P p5)
      (weightedP1a_sinWeight I P w1) (weightedSplit_sinWeight I P ws)
      (axiomPWContSM_sinWeight I P wc))
    x₀ h₁ h₂ h₃

/-- **`SMFirstTheoremPWeightedWF` is false**, given the named hypotheses Q1 and Q3 [proved]: the
objects `levelCEndGAC 1`, `smLdSumIP (levelCEndGAC 1) 1` and
`smWLogSumPP (smLdSumIP (levelCEndGAC 1) 1) 1 1` meet every hypothesis, (P4a) with the laws of the
models by `smWLogSumPP_axiomP4aSMWF`, and one counted human of the power 1 is realised with the
weights 1, 2 and 1/2 (`smWPPAt_witness`).

* `hQ1`: the named hypothesis Q1 for sequences (`QuasiArithRepSeq`)
* `hQL`: the named hypothesis Q1 for lotteries (`QuasiArithRepLottery`)
* `hAO`: the named hypothesis Q3 (`AdditiveOuter`)

The result is `¬ SMFirstTheoremPWeightedWF`. -/
theorem not_smFirstTheoremPWeightedWF (hQ1 : QuasiArithRepSeq) (hQL : QuasiArithRepLottery)
    (hAO : AdditiveOuter) : ¬ SMFirstTheoremPWeightedWF := by
  obtain ⟨i1, i2, i3, i4, -⟩ := smLdSumIP_axiomsI (ω := 1) (lam := 1) zero_le_one one_pos
  have i7 := smLdSumIP_axiomI7S (ω := 1) (lam := 1) zero_le_one
  obtain ⟨p1, p2, p3, -⟩ :=
    smWLogSumPP_axiomsP (I := smLdSumIP (levelCEndGAC 1) 1) (κ := 1) (ξ := 1) one_pos one_pos
  obtain ⟨w1, ws, wc, -⟩ :=
    smWLogSumPP_axiomsW (I := smLdSumIP (levelCEndGAC 1) 1) (κ := 1) (ξ := 1) one_pos one_pos
  exact not_smFirstTheoremPWeightedWF_of_witness hQ1 hQL hAO (levelCEndGAC 1) _ _
    (levelCEndGAC_axiomC1cSM 1) (levelCEndGAC_axiomC2aSM zero_le_one)
    (levelCEndGAC_axiomC3tSM one_pos) (levelCEndGAC_axiomC4tSMEnd zero_le_one)
    (levelCEndGAC_axiomC5aSMEnd zero_le_one) i1 i2 i3 i4 i7 p1 p2 (smWLogSumPP_axiomP8S i7) p3
    (smWLogSumPP_axiomP4aSMWF one_pos) (smWLogSumPP_axiomP5SC zero_le_one) w1 ws wc 1
    (smWPPAt_witness 1 1 _ one_pos) (smWPPAt_witness 1 1 _ two_pos)
    (smWPPAt_witness 1 1 _ (by norm_num))

/-- **The weighted log-sum form with the scaling of the weights, with (P4a) on well-formed
models** (ruling 112, a variant of `SMFirstTheoremPWeightedScale`). **Status**: [open]; expected
to hold [a sketch], as `SMFirstTheoremPWeightedScale`, whose proof sketch does not read (P4a).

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

/-- **The variant gives the claim** [proved]: (P4a) gives (P4a) with the laws of the models
(`axiomP4aSMWF_of_axiomP4aSM`).

* `h`: `SMFirstTheoremPWeightedScaleWF`

The result is `SMFirstTheoremPWeightedScale`. -/
theorem smFirstTheoremPWeightedScale_of_WF (h : SMFirstTheoremPWeightedScaleWF) :
    SMFirstTheoremPWeightedScale := by
  intro hQ1 hQL hAO C I P c1 c2 c3 c4 c5 i1 i2 i3 i4 i7 p1 p2 p8 p3 p4 p5 w1 ws wc sc
  exact h hQ1 hQL hAO C I P c1 c2 c3 c4 c5 i1 i2 i3 i4 i7 p1 p2 p8 p3
    (axiomP4aSMWF_of_axiomP4aSM p4) p5 w1 ws wc sc

end SafeAgents
