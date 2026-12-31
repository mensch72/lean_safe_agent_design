import Trial.Power.BirthsCountedMean
import Trial.Power.BirthsCountedTimeDivisor

/-!
# The mean list with a situation-dependent divisor

`power` is the aggregate power whose powerlessness is the present lack used by
`OpenHier.countedLow`.  The total-weight divisor recovers `Counted.mean` and
therefore satisfies `MeanAxioms`.  An arbitrary positive divisor need not: the
four-situation fork divisor changes the power while leaving the effective
profile unchanged, contradicting the common-profile part of `MeanAxioms`.
-/

namespace SafeAgents
namespace Counted

open WholeAgg WholeLow Births CountedTime

variable {S : Type}

/-- A divisor may read the player type, the effective weights, and both
situations. -/
def SituationDivisor (S : Type) :=
  ∀ (H : Type) [Fintype H], (S → H → S → ℝ) → S → S → ℝ

/-- The divisor given by the total effective weight. -/
def totalWeightDivisor (S : Type) : SituationDivisor S :=
  fun _ _ w s u => ∑ h, w s h u

/-- A divisor independent of the player type and effective weights. -/
def fixedDivisor (n : S → S → ℝ) : SituationDivisor S :=
  fun _ _ _ => n

/-- The aggregate power whose powerlessness is the counted present lack. -/
noncomputable def power (ξ : ℝ) (n : SituationDivisor S) : Agg S :=
  fun H _ w I s u => levelL ξ (countedSum ξ w (n H w) I s u)

/-- Taking powerlessness of `power` returns exactly the counted present lack. -/
theorem lowOf_power_eq_present (ξ η : ℝ) (n : SituationDivisor S)
    {H : Type} [Fintype H] (w : S → H → S → ℝ) (I : H → S → ℝ) (s u : S)
    (hpos : 0 < countedSum ξ w (n H w) I s u) :
    lowOf η (power ξ n H w I s u) = present ξ η w (n H w) I s u := by
  exact Lives.lowOf_levelL_rpow η ξ hpos

/-- With the total-weight divisor, `power` is definitionally the explicit
weighted-mean formula, up to the profile sum lemmas. -/
theorem power_totalWeightDivisor_eq_mean (ξ : ℝ) {H : Type} [Fintype H]
    (w : S → H → S → ℝ) (I : H → S → ℝ) (s u : S) :
    power ξ (totalWeightDivisor S) H w I s u = mean ξ H w I s u := by
  rw [mean_eq_levelL]
  rfl

/-- **The mean list holds for the total-weight divisor.** -/
theorem meanAxioms_power_totalWeightDivisor (ξ : ℝ) (hξ : 0 < ξ) :
    MeanAxioms (power ξ (totalWeightDivisor S)) := by
  rw [meanAxioms_iff]
  refine ⟨ξ, hξ, fun H _ _ w I s u _ _ => ?_⟩
  exact power_totalWeightDivisor_eq_mean ξ w I s u

/-- **A positive varying divisor can refute the mean list.**  At `left`, the
before and now evaluations have the same one-player effective profile, but
`forkDivisor` is respectively one and four.  `MeanAxioms` would make the two
powers equal because their mean formulas are equal; taking `lowOf` shows that
this would imply `1 = 1 / 4`. -/
theorem not_meanAxioms_power_fixed_forkDivisor :
    ¬ MeanAxioms (power 1 (fixedDivisor forkDivisor)) := by
  rw [meanAxioms_iff]
  rintro ⟨ξ, hξ, e⟩
  have hw (s : Four) : ∀ h : Unit, 0 < unitWeight s h .left := by
    intro h
    norm_num [unitWeight]
  have hI : ∀ h : Unit, 0 ≤ forkPower h .left := by
    intro h
    norm_num [forkPower]
  have e₀ := e Unit unitWeight forkPower .before .left (hw .before) hI
  have e₁ := e Unit unitWeight forkPower .now .left (hw .now) hI
  have hm : mean ξ Unit unitWeight forkPower .before .left =
      mean ξ Unit unitWeight forkPower .now .left := by
    rfl
  have hp := e₀.trans (hm.trans e₁.symm)
  change levelL 1 (countedSum 1 unitWeight forkDivisor forkPower .before .left) =
    levelL 1 (countedSum 1 unitWeight forkDivisor forkPower .now .left) at hp
  have hsum₀ : countedSum 1 unitWeight forkDivisor forkPower .before .left = 1 := by
    norm_num [countedSum, unitWeight, forkDivisor, forkPower, lowOf]
  have hsum₁ : countedSum 1 unitWeight forkDivisor forkPower .now .left = 1 / 4 := by
    norm_num [countedSum, unitWeight, forkDivisor, forkPower, lowOf]
  rw [hsum₀, hsum₁] at hp
  have hp' := congrArg (lowOf 1) hp
  rw [lowOf_levelL (η := 1) (y := 1) (by norm_num) (by norm_num),
    lowOf_levelL (η := 1) (y := 1 / 4) (by norm_num) (by norm_num)] at hp'
  norm_num at hp'

end Counted
end SafeAgents
