import Trial.GoalFree.RevealCompare
import Trial.Power.TrajCountReal

/-!
# Variational comparison of RevealingGoals power with a trajectory count

The optimizer is the simultaneous best-policy family from `RevealCompare`.  The
comparison hypotheses are stated directly for capability power sums, so no
unproved translation between a `HumanModel` and a RevealingGoals game is hidden
in the statements.
-/

noncomputable section

namespace SafeAgents

namespace GoalFree

open RevealingGoals (FinProb Policy)
open scoped Classical

variable {S Ah 𝒢 : Type} [Fintype S] [Fintype Ah] [Fintype 𝒢] {T : ℕ}

/-- A RevealingGoals game with the uniform goal prior and a chosen policy for each goal. -/
def uniformGame [Nonempty 𝒢] (κ : S → Ah → FinProb S) (s₀ : S)
    (πh : 𝒢 → Policy S Ah T) : RevealingGoals.Game S Ah 𝒢 T :=
  ⟨κ, s₀, RevealingGoals.uniform 𝒢, πh⟩

/-- The sum of the `ζ`-th powers of the capabilities of a uniform-prior game. -/
def capabilitySum [Nonempty 𝒢] (κ : S → Ah → FinProb S) (s₀ : S)
    (sat : 𝒢 → Finset (Fin (T + 1) → S)) (γ ζ : ℝ) (πh : 𝒢 → Policy S Ah T) : ℝ :=
  ∑ g, (uniformGame κ s₀ πh).capability sat γ g ^ ζ

/-- Capability power sums are monotone under a pointwise capability bound. -/
theorem capabilitySum_mono [Nonempty 𝒢] (κ : S → Ah → FinProb S) (s₀ : S)
    (sat : 𝒢 → Finset (Fin (T + 1) → S)) {γ ζ : ℝ} (hζ : 0 ≤ ζ)
    {π₁ π₂ : 𝒢 → Policy S Ah T}
    (h0 : ∀ g, 0 ≤ (uniformGame κ s₀ π₁).capability sat γ g)
    (hle : ∀ g, (uniformGame κ s₀ π₁).capability sat γ g ≤
      (uniformGame κ s₀ π₂).capability sat γ g) :
    capabilitySum κ s₀ sat γ ζ π₁ ≤ capabilitySum κ s₀ sat γ ζ π₂ := by
  exact Finset.sum_le_sum fun g _ => Real.rpow_le_rpow (h0 g) (hle g) hζ

/-- If `V` bounds every capability power sum and is attained by one policy family,
the simultaneous best-policy family has power sum exactly `V`, and hence individual
power exactly `log₂ V`. -/
theorem exists_indPower_eq_logb_of_upper_bounded_of_attained [Nonempty Ah] [Nonempty 𝒢]
    (κ : S → Ah → FinProb S) (s₀ : S) (sat : 𝒢 → Finset (Fin (T + 1) → S))
    {r ζ V : ℝ} (hr : 0 ≤ r) (hζ : 0 ≤ ζ)
    (hupper : ∀ πh, capabilitySum κ s₀ sat (Real.exp (-r)) ζ πh ≤ V)
    (hattain : ∃ πh, V ≤ capabilitySum κ s₀ sat (Real.exp (-r)) ζ πh) :
    ∃ πh : 𝒢 → Policy S Ah T,
      (∀ g, (uniformGame κ s₀ πh).capability sat (Real.exp (-r)) g =
        (goalOutlook κ s₀ sat).best r g) ∧
      capabilitySum κ s₀ sat (Real.exp (-r)) ζ πh = V ∧
      RevealingGoals.indPower ζ ((uniformGame κ s₀ πh).capability sat (Real.exp (-r))) =
        Real.logb 2 V := by
  obtain ⟨πh, hπ⟩ := exists_capability_eq_best_unrestricted κ s₀ sat hr
  obtain ⟨π₀, h₀⟩ := hattain
  have hbest (g : 𝒢) : (uniformGame κ s₀ πh).capability sat (Real.exp (-r)) g =
      (goalOutlook κ s₀ sat).best r g := by
    simpa [uniformGame] using hπ (RevealingGoals.uniform 𝒢) g
  have hcaple (g : 𝒢) : (uniformGame κ s₀ π₀).capability sat (Real.exp (-r)) g ≤
      (uniformGame κ s₀ πh).capability sat (Real.exp (-r)) g := by
    rw [hbest]
    exact capability_le_best_unrestricted sat (uniformGame κ s₀ π₀) hr g
  have hcap0 (g : 𝒢) : 0 ≤ (uniformGame κ s₀ π₀).capability sat (Real.exp (-r)) g :=
    (RevealingGoals.Game.capability_bounds (uniformGame κ s₀ π₀) sat
      (Real.exp_nonneg _) (Real.exp_le_one_iff.2 (neg_nonpos.mpr hr)) g).1
  have hsumle : capabilitySum κ s₀ sat (Real.exp (-r)) ζ π₀ ≤
      capabilitySum κ s₀ sat (Real.exp (-r)) ζ πh :=
    capabilitySum_mono κ s₀ sat hζ hcap0 hcaple
  have hsum : capabilitySum κ s₀ sat (Real.exp (-r)) ζ πh = V :=
    le_antisymm (hupper πh) (h₀.trans hsumle)
  refine ⟨πh, hbest, hsum, ?_⟩
  unfold RevealingGoals.indPower
  change Real.logb 2 (capabilitySum κ s₀ sat (Real.exp (-r)) ζ πh) = Real.logb 2 V
  rw [hsum]

/-- If `V` bounds every capability power sum and some policy family has positive
power sum, the simultaneous best-policy family has positive power sum and individual
power at most `log₂ V`. -/
theorem exists_indPower_le_logb_of_upper_bounded [Nonempty Ah] [Nonempty 𝒢]
    (κ : S → Ah → FinProb S) (s₀ : S) (sat : 𝒢 → Finset (Fin (T + 1) → S))
    {r ζ V : ℝ} (hr : 0 ≤ r) (hζ : 0 ≤ ζ)
    (hupper : ∀ πh, capabilitySum κ s₀ sat (Real.exp (-r)) ζ πh ≤ V)
    (hpos : ∃ πh, 0 < capabilitySum κ s₀ sat (Real.exp (-r)) ζ πh) :
    ∃ πh : 𝒢 → Policy S Ah T,
      (∀ g, (uniformGame κ s₀ πh).capability sat (Real.exp (-r)) g =
        (goalOutlook κ s₀ sat).best r g) ∧
      0 < capabilitySum κ s₀ sat (Real.exp (-r)) ζ πh ∧
      RevealingGoals.indPower ζ ((uniformGame κ s₀ πh).capability sat (Real.exp (-r))) ≤
        Real.logb 2 V := by
  obtain ⟨πh, hπ⟩ := exists_capability_eq_best_unrestricted κ s₀ sat hr
  obtain ⟨π₀, h₀⟩ := hpos
  have hbest (g : 𝒢) : (uniformGame κ s₀ πh).capability sat (Real.exp (-r)) g =
      (goalOutlook κ s₀ sat).best r g := by
    simpa [uniformGame] using hπ (RevealingGoals.uniform 𝒢) g
  have hcaple (g : 𝒢) : (uniformGame κ s₀ π₀).capability sat (Real.exp (-r)) g ≤
      (uniformGame κ s₀ πh).capability sat (Real.exp (-r)) g := by
    rw [hbest]
    exact capability_le_best_unrestricted sat (uniformGame κ s₀ π₀) hr g
  have hcap0 (g : 𝒢) : 0 ≤ (uniformGame κ s₀ π₀).capability sat (Real.exp (-r)) g :=
    (RevealingGoals.Game.capability_bounds (uniformGame κ s₀ π₀) sat
      (Real.exp_nonneg _) (Real.exp_le_one_iff.2 (neg_nonpos.mpr hr)) g).1
  have hsumle : capabilitySum κ s₀ sat (Real.exp (-r)) ζ π₀ ≤
      capabilitySum κ s₀ sat (Real.exp (-r)) ζ πh :=
    capabilitySum_mono κ s₀ sat hζ hcap0 hcaple
  have hposopt : 0 < capabilitySum κ s₀ sat (Real.exp (-r)) ζ πh := h₀.trans_le hsumle
  refine ⟨πh, hbest, hposopt, ?_⟩
  unfold RevealingGoals.indPower
  change Real.logb 2 (capabilitySum κ s₀ sat (Real.exp (-r)) ζ πh) ≤ Real.logb 2 V
  exact Real.logb_le_logb_of_le one_lt_two hposopt (hupper πh)

end GoalFree

end SafeAgents
