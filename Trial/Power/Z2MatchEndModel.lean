import SafeAgents.Axiomatics.ClassicalProofsLottery
import SafeAgents.Power.Axioms.I6VerdictsClaim
import Trial.Power.Z2MatchEnd

/-!
# Trial: The axioms of the claims in Z2MatchEnd can be met together

A model that meets all hypotheses of the claims of `Trial/Power/Z2MatchEnd.lean`, for all `λ > 0`
and `ζ > 1`: the capability `levelCEndGAC 1`, `E e^(−τ)` at the start states of the timed part, the
individual power `I = λ ld ∑ C^ζ` (`powIP`), and at the level P the aggregate `P = ∑ I`
(`sumOfIP`).  The capability meets (CD-t), (CF-t) and (CD-tr) together, so that one model serves the
claims with each of the three.

* `endMatch_smZ2_hypotheses`: `SMZ2CDtEndMatch` and `SMZ2CFtEndMatch`;
* `endMatch_smP8Z_hypotheses`: `SMP8ZCDtEndMatch` and `SMP8ZCFtEndMatch`, with an aggregate that is
  not zero;
* `endMatch_tickZ2_hypotheses`: `TickZ2CDtrEndMatch` and `TickZ2CDtEndMatch`;
* `endMatch_tickP8Z_hypotheses`: `TickP8ZCDtrEndMatch` and `TickP8ZCDtEndMatch`, with an aggregate
  that is not zero.

The hypotheses on `I` and `P` are those of `z2MatchNonneg_hypotheses` and `p8ZMatch_hypotheses`
(`Trial/Power/Z2MatchModel.lean`); the two named classical hypotheses are theorems.
-/

namespace SafeAgents

open Set Z2Gadget

/-- **The hypotheses of `SMZ2CDtEndMatch` and of `SMZ2CFtEndMatch` hold together** [proved]: for all
`λ > 0` and `ζ > 1` by the capability `levelCEndGAC 1`, the power `λ ld ∑ C^ζ`, `f x = x^ζ` and
`F S = λ ld S`.

* `lam`, `ζ`: the factor and the exponent (implicit)
* `hlam`, `hζ`: `0 < lam` and `1 < ζ`

The result is three conjunctions: the two named hypotheses; the axioms of the level C, (CD-t) and
(CF-t) at the end; the hypotheses on the individual power in the order of the claims. -/
theorem endMatch_smZ2_hypotheses {lam ζ : ℝ} (hlam : 0 < lam) (hζ : 1 < ζ) :
    let C := levelCEndGAC 1
    let I := powIP C lam ζ
    let f : ℝ → ℝ := fun x => x ^ ζ
    let F : ℝ → ℝ := fun S => lam * Real.logb 2 S
    (QuasiArithRepLottery ∧ AdditiveOuter) ∧
    (AxiomC1cSM C ∧ AxiomC2aSM C ∧ AxiomC3tSM C ∧ AxiomC4tSMEnd C ∧ AxiomC5aSMEnd C ∧
      AxiomCDtSM C ∧ AxiomCFtSM C) ∧
    (SMIPSumForm C I f F ∧ (∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ f x) ∧ SMIPSumFormPar C I f F ∧
      AxiomI7ZSMMatch I ∧ AxiomI5aSM C I) :=
  ⟨⟨quasiArithRepLottery_holds, additiveOuter_holds⟩,
    ⟨levelCEndGAC_axiomC1cSM 1, levelCEndGAC_axiomC2aSM zero_le_one,
      levelCEndGAC_axiomC3tSM one_pos, levelCEndGAC_axiomC4tSMEnd zero_le_one,
      levelCEndGAC_axiomC5aSMEnd zero_le_one, levelCEndGAC_axiomCDtSM, levelCEndGAC_axiomCFtSM⟩,
    (z2MatchNonneg_hypotheses hlam hζ).1.2.2⟩

/-- **The hypotheses of `TickZ2CDtrEndMatch` and of `TickZ2CDtEndMatch` hold together** [proved]:
for all `λ > 0` and `ζ > 1` by the capability `levelCEndGAC 1`, the power `λ ld ∑ C^ζ`, `f x = x^ζ`
and `F S = λ ld S`.  In this model the conclusion of `TickZ2CDtEndMatch` holds too, by its form; the
model against that claim has another capability (`Trial/Power/Z2MatchEndNot.lean`).

* `lam`, `ζ`: the factor and the exponent (implicit)
* `hlam`, `hζ`: `0 < lam` and `1 < ζ`

The result is three conjunctions: the two named hypotheses; the axioms of the level C, (CD-t) and
(CD-tr) at the end; the hypotheses on the individual power in the order of the claims. -/
theorem endMatch_tickZ2_hypotheses {lam ζ : ℝ} (hlam : 0 < lam) (hζ : 1 < ζ) :
    let C := levelCEndGAC 1
    let I := powIP C lam ζ
    let f : ℝ → ℝ := fun x => x ^ ζ
    let F : ℝ → ℝ := fun S => lam * Real.logb 2 S
    (QuasiArithRepLottery ∧ AdditiveOuter) ∧
    (AxiomC1cTick C ∧ AxiomC2aTick C ∧ AxiomC3t C ∧ AxiomC4tEnd C ∧ AxiomC5aTickEnd C ∧
      AxiomCDtTick C ∧ AxiomCDtrTick C) ∧
    (TickIPSumForm C I f F ∧ (∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ f x) ∧ TickIPSumFormPar C I f F ∧
      AxiomI7ZMatch I ∧ AxiomI5aTick C I) :=
  ⟨⟨quasiArithRepLottery_holds, additiveOuter_holds⟩,
    ⟨levelCEndGAC_axiomC1cTick 1, levelCEndGAC_axiomC2aTick zero_le_one,
      levelCEndGAC_axiomC3t one_pos, levelCEndGAC_axiomC4tEnd zero_le_one,
      levelCEndGAC_axiomC5aTickEnd zero_le_one, levelCEndGAC_axiomCDtTick,
      levelCEndGAC_axiomCDtrTick⟩,
    (z2MatchNonneg_hypotheses hlam hζ).2.2.2⟩

/-- **The hypotheses of `SMP8ZCDtEndMatch` and of `SMP8ZCFtEndMatch` hold together, with an
aggregate that is not zero** [proved]: for all `λ > 0` and `ζ > 1` by the capability
`levelCEndGAC 1`, the power `I = λ ld ∑ C^ζ`, the aggregate `P = ∑ I` and `Ψ y = y`.

* `lam`, `ζ`: the factor and the exponent (implicit)
* `hlam`, `hζ`: `0 < lam` and `1 < ζ`

The result is four parts: the two named hypotheses; the axioms of the level C, (CD-t) and (CF-t) at
the end; the hypotheses on `I`, `P` and `Ψ` in the order of the claims; a start state of an
admissible situation with unit weights and one counted human at which the aggregate is not 0. -/
theorem endMatch_smP8Z_hypotheses {lam ζ : ℝ} (hlam : 0 < lam) (hζ : 1 < ζ) :
    let C := levelCEndGAC 1
    let I := powIP C lam ζ
    let P := sumOfIP I
    (QuasiArithRepLottery ∧ AdditiveOuter) ∧
    (AxiomC1cSM C ∧ AxiomC2aSM C ∧ AxiomC3tSM C ∧ AxiomC4tSMEnd C ∧ AxiomC5aSMEnd C ∧
      AxiomCDtSM C ∧ AxiomCFtSM C) ∧
    (SMIPPaperForm C I ∧
      (∀ (σ : SemiMarkovSit ℝ) (h : σ.S.M) (x : σ.X), σ.Adm → σ.Unit → σ.humans = [h] →
        σ.start x = true → σ.ppv P x = id (σ.ipv I h x)) ∧ SMPPOfIPPar I P id ∧
      AxiomI7ZSMMatch I ∧ AxiomP8ZSMMatch P ∧ ContinuousOn (id : ℝ → ℝ) univ) ∧
    ∃ (σ : SemiMarkovSit ℝ) (h : σ.S.M) (x : σ.X), σ.Adm ∧ σ.Unit ∧ σ.humans = [h] ∧
      σ.start x = true ∧ σ.ppv P x ≠ 0 := by
  obtain ⟨⟨-, hSM⟩, -, σ, h, x, hA, hh, hx, hne⟩ := p8ZMatch_hypotheses hlam hζ
  obtain ⟨h1, h2, -⟩ := endMatch_smZ2_hypotheses hlam hζ
  exact ⟨h1, h2, hSM, (levelCTimedOf σ).toSemiMarkovSit, h, x, (levelCTimedOf_adm hA).1,
    hA.1.unitWeights, hh, hx, hne⟩

/-- **The hypotheses of `TickP8ZCDtrEndMatch` and of `TickP8ZCDtEndMatch` hold together, with an
aggregate that is not zero** [proved]: for all `λ > 0` and `ζ > 1` by the capability
`levelCEndGAC 1`, the power `I = λ ld ∑ C^ζ`, the aggregate `P = ∑ I` and `Ψ y = y`.

* `lam`, `ζ`: the factor and the exponent (implicit)
* `hlam`, `hζ`: `0 < lam` and `1 < ζ`

The result is four parts: the two named hypotheses; the axioms of the level C, (CD-t) and (CD-tr) at
the end; the hypotheses on `I`, `P` and `Ψ` in the order of the claims; a start state of an
admissible situation with one counted human at which the aggregate is not 0. -/
theorem endMatch_tickP8Z_hypotheses {lam ζ : ℝ} (hlam : 0 < lam) (hζ : 1 < ζ) :
    let C := levelCEndGAC 1
    let I := powIP C lam ζ
    let P := sumOfIP I
    (QuasiArithRepLottery ∧ AdditiveOuter) ∧
    (AxiomC1cTick C ∧ AxiomC2aTick C ∧ AxiomC3t C ∧ AxiomC4tEnd C ∧ AxiomC5aTickEnd C ∧
      AxiomCDtTick C ∧ AxiomCDtrTick C) ∧
    (TickIPPaperForm C I ∧
      (∀ (σ : TickSit ℝ) (h : σ.S.M) (x : σ.X), σ.Adm → σ.humans = [h] → σ.start x = true →
        σ.ppv P x = id (σ.ipv I h x)) ∧ TickPPOfIPPar I P id ∧
      AxiomI7ZMatch I ∧ AxiomP8ZMatch P ∧ ContinuousOn (id : ℝ → ℝ) univ) ∧
    ∃ (σ : TickSit ℝ) (h : σ.S.M) (x : σ.X), σ.Adm ∧ σ.humans = [h] ∧ σ.start x = true ∧
      σ.ppv P x ≠ 0 := by
  obtain ⟨-, ⟨-, hT⟩, hne⟩ := p8ZMatch_hypotheses hlam hζ
  obtain ⟨h1, h2, -⟩ := endMatch_tickZ2_hypotheses hlam hζ
  exact ⟨h1, h2, hT, hne⟩

end SafeAgents
