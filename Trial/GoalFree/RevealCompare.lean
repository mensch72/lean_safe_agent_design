import Trial.GoalFree.RevealingPower
import SafeAgents.GoalFree.ProspectsRounds

/-!
# Comparing optimized RevealingGoals power with prospect and journey counts

The algebraic part of `exists_indPower_eq` does not need the goals to be disjoint.  Disjointness
is used there to prove `Prospect.Ok`, but each individual discounted chance is at most one even
for overlapping goals.  This file proves best-policy attainment without that hypothesis and uses
it to reduce comparisons with a path count to comparisons of prospect values.
-/

noncomputable section

namespace SafeAgents

open MeasureTheory Set
open scoped ENNReal Classical
open RevealingGoals (FinProb Policy roll rollW certified discCert)

namespace GoalFree

variable {S Ah 𝒢 : Type} [Fintype S] [Fintype Ah] [Fintype 𝒢] {T : ℕ}

/-- The discounted chance of one goal is at most one, without any disjointness assumption on the
goals. -/
theorem meanDisc_goalOutlook_le_one [Nonempty Ah] (κ : S → Ah → FinProb S) (s₀ : S)
    (sat : 𝒢 → Finset (Fin (T + 1) → S)) {r : ℝ} (hr : 0 ≤ r)
    (q : Policy S Ah T) (g : 𝒢) :
    meanDisc r ((goalOutlook κ s₀ sat).law q g) ≤ 1 := by
  rw [meanDisc_goalOutlook, ENNReal.ofReal_le_one]
  calc
    ∑ ξ, (courseUnder κ s₀ q).p ξ * discCert (Real.exp (-r)) (sat g) ξ
        ≤ ∑ ξ, (courseUnder κ s₀ q).p ξ * (if ξ ∈ sat g then 1 else 0) := by
      refine Finset.sum_le_sum fun ξ _ => mul_le_mul_of_nonneg_left ?_
        ((courseUnder κ s₀ q).nonneg ξ)
      exact RevealingGoals.discCert_le (Real.exp_nonneg _)
        (Real.exp_le_one_iff.2 (neg_nonpos.mpr hr)) _ _
    _ ≤ ∑ ξ, (courseUnder κ s₀ q).p ξ := by
      refine Finset.sum_le_sum fun ξ _ => ?_
      by_cases hξ : ξ ∈ sat g <;> simp [hξ, (courseUnder κ s₀ q).nonneg ξ]
    _ = 1 := (courseUnder κ s₀ q).sum_one

/-- A capability is at most the best discounted chance of its goal, for arbitrary goals. -/
theorem capability_le_best_unrestricted [Nonempty Ah]
    (sat : 𝒢 → Finset (Fin (T + 1) → S)) (G : RevealingGoals.Game S Ah 𝒢 T)
    {r : ℝ} (hr : 0 ≤ r) (g : 𝒢) :
    G.capability sat (Real.exp (-r)) g ≤ (goalOutlook G.κ G.s₀ sat).best r g := by
  rw [capability_eq_meanDisc]
  refine ENNReal.toReal_mono ?_ (le_iSup (fun q => meanDisc r ((goalOutlook G.κ G.s₀ sat).law q g))
    (G.πh g))
  exact ((iSup_le fun q => meanDisc_goalOutlook_le_one G.κ G.s₀ sat hr q g).trans_lt
    ENNReal.one_lt_top).ne

/-- For every finite play and every family of goals, including overlapping goals, one policy per
goal attains all the best discounted chances simultaneously. -/
theorem exists_capability_eq_best_unrestricted [Nonempty Ah] (κ : S → Ah → FinProb S) (s₀ : S)
    (sat : 𝒢 → Finset (Fin (T + 1) → S)) {r : ℝ} (hr : 0 ≤ r) :
    ∃ πh : 𝒢 → Policy S Ah T, ∀ prior : FinProb 𝒢, ∀ g : 𝒢,
      (⟨κ, s₀, prior, πh⟩ : RevealingGoals.Game S Ah 𝒢 T).capability sat (Real.exp (-r)) g =
        (goalOutlook κ s₀ sat).best r g := by
  choose πh hπ using fun g : 𝒢 => exists_bestPolicy κ s₀ (discCert (Real.exp (-r)) (sat g))
  refine ⟨πh, fun prior g => le_antisymm
    (capability_le_best_unrestricted sat ⟨κ, s₀, prior, πh⟩ hr g) ?_⟩
  rw [capability_eq_meanDisc]
  refine ENNReal.toReal_mono ?_ (iSup_le fun q => ?_)
  · rw [meanDisc_goalOutlook]
    exact ENNReal.ofReal_ne_top
  · exact (meanDisc_goalOutlook κ s₀ sat r q g).le.trans ((ENNReal.ofReal_le_ofReal
      (hπ g q)).trans (meanDisc_goalOutlook κ s₀ sat r (πh g) g).ge)

/-- The optimized individual power equals `ζ` times the prospect power for arbitrary goals. -/
theorem exists_indPower_eq_unrestricted [Nonempty Ah] (κ : S → Ah → FinProb S) (s₀ : S)
    (sat : 𝒢 → Finset (Fin (T + 1) → S)) {r : ℝ} (hr : 0 ≤ r) :
    ∃ πh : 𝒢 → Policy S Ah T, ∀ prior : FinProb 𝒢,
      (∀ g, (⟨κ, s₀, prior, πh⟩ : RevealingGoals.Game S Ah 𝒢 T).capability sat
        (Real.exp (-r)) g = (goalOutlook κ s₀ sat).best r g) ∧
      ∀ ζ : ℝ, 0 < ζ → RevealingGoals.indPower ζ
        ((⟨κ, s₀, prior, πh⟩ : RevealingGoals.Game S Ah 𝒢 T).capability sat (Real.exp (-r)))
          = ζ * prospectPower ζ r (goalOutlook κ s₀ sat) := by
  obtain ⟨πh, hπ⟩ := exists_capability_eq_best_unrestricted κ s₀ sat hr
  refine ⟨πh, fun prior => ⟨hπ prior, fun ζ hζ => ?_⟩⟩
  unfold prospectPower
  rw [← mul_assoc, mul_one_div_cancel hζ.ne', one_mul, prospectValue_goalOutlook]
  exact congrArg (Real.logb 2) (Finset.sum_congr rfl fun g _ => by rw [hπ prior g])

/-- If each capability is best, the individual power is the logarithm of the prospect value. -/
theorem indPower_eq_logb_prospectValue_of_eq_best [Nonempty Ah]
    (sat : 𝒢 → Finset (Fin (T + 1) → S)) (G : RevealingGoals.Game S Ah 𝒢 T)
    (ζ r : ℝ)
    (hcap : ∀ g, G.capability sat (Real.exp (-r)) g = (goalOutlook G.κ G.s₀ sat).best r g) :
    RevealingGoals.indPower ζ (G.capability sat (Real.exp (-r))) =
      Real.logb 2 (prospectValue ζ r (goalOutlook G.κ G.s₀ sat)) := by
  unfold RevealingGoals.indPower
  rw [prospectValue_goalOutlook]
  congr 1
  exact Finset.sum_congr rfl fun g _ => by rw [hcap g]

/-- Optimized individual power is the logarithm of the prospect value, for arbitrary goals. -/
theorem exists_indPower_eq_logb_prospectValue [Nonempty Ah] (κ : S → Ah → FinProb S) (s₀ : S)
    (sat : 𝒢 → Finset (Fin (T + 1) → S)) {r : ℝ} (hr : 0 ≤ r) :
    ∃ πh : 𝒢 → Policy S Ah T, ∀ (prior : FinProb 𝒢) (ζ : ℝ),
      RevealingGoals.indPower ζ
        ((⟨κ, s₀, prior, πh⟩ : RevealingGoals.Game S Ah 𝒢 T).capability sat (Real.exp (-r))) =
        Real.logb 2 (prospectValue ζ r (goalOutlook κ s₀ sat)) := by
  obtain ⟨πh, hπ⟩ := exists_capability_eq_best_unrestricted κ s₀ sat hr
  exact ⟨πh, fun prior ζ => indPower_eq_logb_prospectValue_of_eq_best sat
    ⟨κ, s₀, prior, πh⟩ ζ r (hπ prior)⟩

end GoalFree

end SafeAgents
