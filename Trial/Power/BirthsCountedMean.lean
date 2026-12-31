import Trial.Power.WeightedLivesOrder
import Trial.Power.BirthsCountedAgg

/-!
# The mean list for situation-dependent effective weights

This file proves the missing mean characterisation for `SafeAgents.Counted`.
The axiom list is exactly `Births.mean_iff`, lifted through the common effective
profile: (P1), (P3), (P4), (P2) for equal total weights, and the requirement
that a group of equals has their common power. The resulting aggregate is the
weighted sum divided by the total effective weight, with one exponent for all
evaluations and situations. The last theorem identifies the corresponding
`OpenHier.countedLow`, with divisor `∑ h, w s h u`, as the powerlessness of
that mean power.
-/

namespace SafeAgents
namespace Counted

open WholeAgg WholeLow Births Lives

variable {S : Type}

/-- The weighted sum divided by the total effective weight. -/
noncomputable def mean (ξ : ℝ) : Agg S :=
  divided ξ (fun N => N)

/-- On a positive effective profile with nonnegative powers, the divided sum is
`Births.meanOf`; in particular this is the formula in `Births.mean_iff`. -/
theorem mean_eq_meanOf (ξ : ℝ) (hξ : ξ ≠ 0) {H : Type} [Fintype H] [Nonempty H]
    (w : S → H → S → ℝ) (I : H → S → ℝ) (s u : S)
    (hw : ∀ h, 0 < w s h u) (hI : ∀ h, 0 ≤ I h u) :
    mean ξ H w I s u = meanOf ξ (profile w I s u) := by
  have hm : IsProfile (profile w I s u) := isProfile_profile hw hI
  unfold mean divided
  exact dividedBy_size hξ hm.ne_zero hm.allPos

/-- **The mean characterisation for situation-dependent effective weights.**
`MeanAxioms` is the lift of `Births.mean_iff`: the common profile function meets
(P1), (P3), (P4), (P2) for equal numbers, and `AxiomEquals`. These hold exactly
for one positive exponent and the sum divided by the total effective weight at
each evaluation and situation. -/
theorem meanAxioms_iff (P : Agg S) :
    MeanAxioms P ↔ ∃ ξ : ℝ, 0 < ξ ∧
      ∀ (H : Type) [Fintype H] [Nonempty H] (w : S → H → S → ℝ) (I : H → S → ℝ)
        (s u : S), (∀ h, 0 < w s h u) → (∀ h, 0 ≤ I h u) →
        P H w I s u = mean ξ H w I s u := by
  constructor
  · rintro ⟨Φ, hΦ, hA⟩
    obtain ⟨ξ, hξ, e⟩ := (mean_iff Φ).1 hA
    refine ⟨ξ, hξ, fun H _ _ w I s u hw hI => ?_⟩
    rw [hΦ H w I s u hw hI, e _ (isProfile_profile hw hI)]
    exact (mean_eq_meanOf ξ hξ.ne' w I s u hw hI).symm
  · rintro ⟨ξ, hξ, e⟩
    refine ⟨meanOf ξ, ?_, (mean_iff _).2 ⟨ξ, hξ, fun _ _ => rfl⟩⟩
    intro H _ _ w I s u hw hI
    rw [e H w I s u hw hI]
    exact mean_eq_meanOf ξ hξ.ne' w I s u hw hI

/-- The total effective weight is the `Births.size` of the effective profile. -/
theorem size_profile {H : Type} [Fintype H]
    (w : S → H → S → ℝ) (I : H → S → ℝ) (s u : S) :
    Births.size (profile w I s u) = ∑ h, w s h u := by
  rw [Births.size, profile, Multiset.map_map]
  rfl

/-- The powerlessness sum of the effective profile is the finite sum over players. -/
theorem aggLow_profile (ξ : ℝ) {H : Type} [Fintype H]
    (w : S → H → S → ℝ) (I : H → S → ℝ) (s u : S) :
    aggLow ξ (profile w I s u) = ∑ h, w s h u * lowOf ξ (I h u) := by
  rw [aggLow, profile, Multiset.map_map]
  rfl

/-- The explicit divided-sum formula for `mean`, with one exponent `ξ`. -/
theorem mean_eq_levelL (ξ : ℝ) {H : Type} [Fintype H]
    (w : S → H → S → ℝ) (I : H → S → ℝ) (s u : S) :
    mean ξ H w I s u =
      levelL ξ ((∑ h, w s h u * lowOf ξ (I h u)) / ∑ h, w s h u) := by
  unfold mean divided dividedBy
  rw [aggLow_profile, size_profile]

/-! ### Bridge to `OpenHier.countedLow` with the mean divisor -/

variable {H A Ar ι : Type} {St : ι → Type}

/-- The mean effective-profile power of the counts `V_h(u)` in a hierarchy. -/
noncomputable def openHierMean [Fintype H] (N : OpenHier H A Ar ι St)
    (w : Sit ι St → H → Sit ι St → ℝ) (p : Sit ι St → Ar → ℝ)
    (s u : Sit ι St) : ℝ :=
  mean N.par.ξ (H := H) w (fun h u => levelI N.par.ζ (N.V p h u)) s u

/-- For nonzero `ξ`, `openHierMean` is `Births.meanOf` of the profile formed
from the effective weights and the powers computed from the counts `V_h(u)`. -/
theorem openHierMean_eq_meanOf [Fintype H] [Nonempty H]
    (N : OpenHier H A Ar ι St) (w : Sit ι St → H → Sit ι St → ℝ)
    (p : Sit ι St → Ar → ℝ) (s u : Sit ι St) (hξ : N.par.ξ ≠ 0)
    (hw : ∀ h, 0 < w s h u)
    (hI : ∀ h, 0 ≤ levelI N.par.ζ (N.V p h u)) :
    openHierMean N w p s u =
      meanOf N.par.ξ (profile w (fun h u => levelI N.par.ζ (N.V p h u)) s u) := by
  exact mean_eq_meanOf N.par.ξ hξ w _ s u hw hI

/-- **The counted mean powerlessness.** With positive effective weights and
nonnegative powers, dividing `countedLow` by the total effective weight gives
exactly `2 ^ (-η P)`, where `P` is the common-exponent mean power above. -/
theorem countedLow_eq_lowOf_openHierMean [Fintype H] [Nonempty H]
    (N : OpenHier H A Ar ι St) (w : Sit ι St → H → Sit ι St → ℝ)
    (p : Sit ι St → Ar → ℝ) (s u : Sit ι St)
    (hw : ∀ h, 0 < w s h u)
    (hI : ∀ h, 0 ≤ levelI N.par.ζ (N.V p h u)) :
    N.countedLow w (fun s u => ∑ h, w s h u) p s u =
      lowOf N.par.η (openHierMean N w p s u) := by
  have hm : IsProfile (profile w (fun h u => levelI N.par.ζ (N.V p h u)) s u) :=
    isProfile_profile hw hI
  have hdiv : 0 < aggLow N.par.ξ
      (profile w (fun h u => levelI N.par.ζ (N.V p h u)) s u) /
      Births.size (profile w (fun h u => levelI N.par.ζ (N.V p h u)) s u) :=
    div_pos (aggLow_pos _ hm.ne_zero hm.weight_pos) (size_pos' hm.ne_zero hm.allPos)
  unfold OpenHier.countedLow openHierMean mean divided
  rw [dividedBy, lowOf_levelL_rpow _ _ hdiv, aggLow_profile, size_profile]
  rfl

end Counted
end SafeAgents
