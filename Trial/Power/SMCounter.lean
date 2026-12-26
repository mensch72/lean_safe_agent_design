import SafeAgents.Power.Axioms.SMSuffP
import SafeAgents.Power.Axioms.SMSuffPW
import Trial.Power.SMLevels

/-!
# Trial: On models with durations a claim on weighted present power fails: the counterexample

`SMFirstTheoremPWeighted` (`notes/phase-a-g-semimarkov.md`, Section 3.4) is refuted by every
capability, individual power and aggregate that meet its hypotheses and realise one counted human
of one power with the weights 1, 2 and 1/2 (`not_smFirstTheoremPWeighted_of_witness`): the
aggregate perturbed by `sin (π W)` (`PPObject.sinWeight`, `SafeAgents/Power/Axioms/SMSuffPW.lean`)
meets every hypothesis that the aggregate meets, and the two do not both have the weighted log-sum
form (`not_both_weightedLogSumForm_sinWeight`). With the objects of
`SafeAgents/Power/Axioms/SMSuffI.lean` and `SafeAgents/Power/Axioms/SMSuffP.lean`
(`levelCEndGAC 1`, `smLdSumIP (levelCEndGAC 1) 1`, `smWLogSumPP (smLdSumIP (levelCEndGAC 1) 1) 1 1`)
and the weighted witnesses `smWPPAt_witness`, every hypothesis but (P4a) is proved: the claim
fails unless (P4a) fails for that aggregate (`not_smFirstTheoremPWeighted_of_P4a`). (P4a) holds
for it (`smWLogSumPP_axiomP4aSM`, `SafeAgents/Power/Axioms/SMSuffP4Plain.lean`, wave 11), so the
claim is false (`not_smFirstTheoremPWeighted`, `Trial/Power/SMCounterP4.lean`).

The trial imports `SafeAgents.Power.Axioms.SMSuffP`, `SafeAgents.Power.Axioms.SMSuffPW` and
`Trial.Power.SMLevels` (for the claims); it has no `sorry`.
-/

namespace SafeAgents

/-! ### `SMFirstTheoremPWeighted` -/

/-- **`SMFirstTheoremPWeighted` fails wherever its hypotheses are met with a witness** [proved]:
let `C`, `I` and `P` meet the hypotheses of the claim, and let one counted human of the power
`x₀` be realised with the weights 1, 2 and 1/2; then the claim gives the weighted log-sum form to
`P` and to `P.sinWeight`, which meets the same hypotheses, and the two forms do not agree.

* `hQ1`: the named hypothesis Q1 for sequences (`QuasiArithRepSeq`)
* `hQL`: the named hypothesis Q1 for lotteries (`QuasiArithRepLottery`)
* `hAO`: the named hypothesis Q3 (`AdditiveOuter`)
* `C`: the capability object (level C) over ℝ
* `I`: the individual power object (level I) over ℝ
* `P`: the aggregate object (level P) over ℝ
* `c1`, `c2`, `c3`, `c4`, `c5`: (C1c), (C2a), (C3-t), and (C4-t) and (C5a) read at the end of the
  event, for `C`
* `i1`, `i2`, `i3`, `i4`, `i7`: (I1a), (I2a), (I3a), (I4b) and (I7-S) for `C`, `I`
* `p1`, `p2`, `p8`, `p3`, `p4`, `p5`: (P1a), (P2a), (P8-S), (P3a), (P4a) and (P5-SC) for `I`, `P`
* `w1`, `ws`: (P1a) and (Split) for weighted players, for `I`, `P`
* `wc`: the continuity in a weight, for `I`, `P`
* `x₀`: the power of the human
* `v₁`, `v₂`, `v₃`: the aggregates of `P` at the three profiles (implicit)
* `h₁`, `h₂`, `h₃`: the profiles `{(1, x₀)}`, `{(2, x₀)}` and `{(1/2, x₀)}` are realised with the
  aggregates `v₁`, `v₂` and `v₃`

The result is `¬ SMFirstTheoremPWeighted`. -/
theorem not_smFirstTheoremPWeighted_of_witness (hQ1 : QuasiArithRepSeq)
    (hQL : QuasiArithRepLottery) (hAO : AdditiveOuter) (C : GACObject ℝ) (I : IPObject ℝ)
    (P : PPObject ℝ) (c1 : AxiomC1cSM C) (c2 : AxiomC2aSM C) (c3 : AxiomC3tSM C)
    (c4 : AxiomC4tSMEnd C) (c5 : AxiomC5aSMEnd C) (i1 : AxiomI1aSM C I) (i2 : AxiomI2aSM C I)
    (i3 : AxiomI3aSM C I) (i4 : AxiomI4bSM C I) (i7 : AxiomI7SSM I) (p1 : AxiomP1aSM I P)
    (p2 : AxiomP2aSM I P) (p8 : AxiomP8SSM P) (p3 : AxiomP3aSM I P) (p4 : AxiomP4aSM I P)
    (p5 : AxiomP5SCSM P) (w1 : Weighted.AxiomP1a (SMWPPAt I P))
    (ws : Weighted.AxiomSplit (SMWPPAt I P)) (wc : AxiomPWContSM I P) (x₀ : ℝ) {v₁ v₂ v₃ : ℝ}
    (h₁ : SMWPPAt I P {((1 : ℝ), x₀)} v₁) (h₂ : SMWPPAt I P {((2 : ℝ), x₀)} v₂)
    (h₃ : SMWPPAt I P {((1 / 2 : ℝ), x₀)} v₃) : ¬ SMFirstTheoremPWeighted := by
  intro hF
  exact not_both_weightedLogSumForm_sinWeight I P
    (hF hQ1 hQL hAO C I P c1 c2 c3 c4 c5 i1 i2 i3 i4 i7 p1 p2 p8 p3 p4 p5 w1 ws wc)
    (hF hQ1 hQL hAO C I P.sinWeight c1 c2 c3 c4 c5 i1 i2 i3 i4 i7
      (axiomP1aSM_sinWeight I P p1) (axiomP2aSM_sinWeight I P p2) (axiomP8SSM_sinWeight P p8)
      (axiomP3aSM_sinWeight I P p3) (axiomP4aSM_sinWeight I P p4) (axiomP5SCSM_sinWeight P p5)
      (weightedP1a_sinWeight I P w1) (weightedSplit_sinWeight I P ws)
      (axiomPWContSM_sinWeight I P wc))
    x₀ h₁ h₂ h₃

/-- **`SMFirstTheoremPWeighted` fails unless (P4a) fails for the weighted log-sum aggregate**
[proved]: the capability `levelCEndGAC 1`, the power `smLdSumIP (levelCEndGAC 1) 1` and the
aggregate `smWLogSumPP (smLdSumIP (levelCEndGAC 1) 1) 1 1` meet every other hypothesis of the claim
(`smLdSumIP_axiomsI`, `smLdSumIP_axiomI7S`, `smWLogSumPP_axiomsP`, `smWLogSumPP_axiomP8S`,
`smWLogSumPP_axiomP5SC`, `smWLogSumPP_axiomsW`), and one counted human of the power 1 is realised
with the weights 1, 2 and 1/2 (`smWPPAt_witness`); `not_smFirstTheoremPWeighted_of_witness` applies.

* `hQ1`: the named hypothesis Q1 for sequences (`QuasiArithRepSeq`)
* `hQL`: the named hypothesis Q1 for lotteries (`QuasiArithRepLottery`)
* `hAO`: the named hypothesis Q3 (`AdditiveOuter`)
* `p4`: (P4a) for the power and the aggregate above

The result is `¬ SMFirstTheoremPWeighted`. -/
theorem not_smFirstTheoremPWeighted_of_P4a (hQ1 : QuasiArithRepSeq)
    (hQL : QuasiArithRepLottery) (hAO : AdditiveOuter)
    (p4 : AxiomP4aSM (smLdSumIP (levelCEndGAC 1) 1)
      (smWLogSumPP (smLdSumIP (levelCEndGAC 1) 1) 1 1)) :
    ¬ SMFirstTheoremPWeighted := by
  obtain ⟨i1, i2, i3, i4, -⟩ := smLdSumIP_axiomsI (ω := 1) (lam := 1) zero_le_one one_pos
  have i7 := smLdSumIP_axiomI7S (ω := 1) (lam := 1) zero_le_one
  obtain ⟨p1, p2, p3, -⟩ :=
    smWLogSumPP_axiomsP (I := smLdSumIP (levelCEndGAC 1) 1) (κ := 1) (ξ := 1) one_pos one_pos
  obtain ⟨w1, ws, wc, -⟩ :=
    smWLogSumPP_axiomsW (I := smLdSumIP (levelCEndGAC 1) 1) (κ := 1) (ξ := 1) one_pos one_pos
  exact not_smFirstTheoremPWeighted_of_witness hQ1 hQL hAO (levelCEndGAC 1) _ _
    (levelCEndGAC_axiomC1cSM 1) (levelCEndGAC_axiomC2aSM zero_le_one)
    (levelCEndGAC_axiomC3tSM one_pos) (levelCEndGAC_axiomC4tSMEnd zero_le_one)
    (levelCEndGAC_axiomC5aSMEnd zero_le_one) i1 i2 i3 i4 i7 p1 p2 (smWLogSumPP_axiomP8S i7) p3 p4
    (smWLogSumPP_axiomP5SC zero_le_one) w1 ws wc 1 (smWPPAt_witness 1 1 _ one_pos)
    (smWPPAt_witness 1 1 _ two_pos) (smWPPAt_witness 1 1 _ (by norm_num))

end SafeAgents
