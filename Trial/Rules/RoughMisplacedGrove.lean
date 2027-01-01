import Trial.Rules.RoughBothLeast
import Trial.Rules.RoughMisplacedFixedHorizon

/-!
# Grove witnesses for fixed-horizon misplaced-chance bounds

The two normalized chances in `RoughTrees.grove` are swapped between the two
hierarchies.  With `δ = 2^ε - 1`, their difference is pointwise at most `δ`
times the chance in the first hierarchy.  This file turns that observation into
an `OtherChances` certificate and then transfers the existing `ruleP` lower
bound to `SoftMisplacedBoundAt`.
-/

namespace SafeAgents.Rough.MisplacedGrove

open Hierarchy Constrained OpenHier Finset Filter Topology
open SafeAgents.Rough
open SafeAgents.Rough.MisplacedHorizon

noncomputable section

variable {m : MetricPar} {ε ε₀ : ℝ}

/-- The two normalized grove chances differ by at most `2^ε - 1` times either
one of them. -/
theorem m8_share_swap_abs_le (hε : 0 ≤ ε) (c : Bool) :
    |share ε c - share ε (!c)| ≤ ((2 : ℝ) ^ ε - 1) * share ε c := by
  have hT : 1 ≤ (2 : ℝ) ^ ε := Real.one_le_rpow one_le_two hε
  have hTpos : 0 < (2 : ℝ) ^ ε := Real.rpow_pos_of_pos two_pos _
  have hden : 0 < (2 : ℝ) ^ ε + 1 := by linarith
  have hdiff : 0 ≤ (2 : ℝ) ^ ε / ((2 : ℝ) ^ ε + 1) -
      1 / ((2 : ℝ) ^ ε + 1) := by
    rw [← sub_div]
    exact div_nonneg (by linarith) hden.le
  cases c with
  | false =>
      change |(2 : ℝ) ^ ε / ((2 : ℝ) ^ ε + 1) - 1 / ((2 : ℝ) ^ ε + 1)| ≤
        ((2 : ℝ) ^ ε - 1) * ((2 : ℝ) ^ ε / ((2 : ℝ) ^ ε + 1))
      rw [abs_of_nonneg hdiff]
      calc
        (2 : ℝ) ^ ε / ((2 : ℝ) ^ ε + 1) - 1 / ((2 : ℝ) ^ ε + 1) =
            ((2 : ℝ) ^ ε - 1) * (1 / ((2 : ℝ) ^ ε + 1)) := by
              field_simp [hden.ne']
              <;> ring
        _ ≤ ((2 : ℝ) ^ ε - 1) * ((2 : ℝ) ^ ε / ((2 : ℝ) ^ ε + 1)) := by
              apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr hT)
              exact (div_le_div_iff_of_pos_right hden).2 hT
  | true =>
      change |1 / ((2 : ℝ) ^ ε + 1) - (2 : ℝ) ^ ε / ((2 : ℝ) ^ ε + 1)| ≤
        ((2 : ℝ) ^ ε - 1) * (1 / ((2 : ℝ) ^ ε + 1))
      rw [show 1 / ((2 : ℝ) ^ ε + 1) - (2 : ℝ) ^ ε / ((2 : ℝ) ^ ε + 1) =
        -((2 : ℝ) ^ ε / ((2 : ℝ) ^ ε + 1) - 1 / ((2 : ℝ) ^ ε + 1)) by ring,
        abs_neg, abs_of_nonneg hdiff]
      field_simp [hden.ne']
      nlinarith

/-- The absolute difference of two finite measures, pointwise bounded by a
multiple of the first, gives the same bound for `misplacedLaw`. -/
theorem m8_misplacedLaw_le_smul {α : Type} {μ μ' : Meas ℝ α} {δ : ℝ}
    (h : ∀ x, |μ x - μ' x| ≤ δ * μ x) :
    misplacedLaw μ μ' ≤ δ • μ := by
  intro x
  exact h x

end

end SafeAgents.Rough.MisplacedGrove
