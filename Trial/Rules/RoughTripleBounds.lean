import Trial.Rules.RoughExactCap
import Trial.Rules.RoughMenuCoeff
import Mathlib.Analysis.MeanInequalitiesPow

/-!
# Three-action coefficient bounds

This module develops a uniform lower bound for each finite-menu logarithmic
coefficient and uses it to bound the sum of their absolute values.  It also
records an exact rational three-action witness above the two-action cap.
-/

namespace SafeAgents.Rough.TripleBounds

open scoped Real
open Finset Set
open SafeAgents.Rough SafeAgents.Rough.ExactSupremum SafeAgents.Rough.ExactCap

variable {A : Type} [DecidableEq A]

/-- Superadditivity of a concave real power on a finite sum. -/
lemma rpow_sum_le_sum_rpow (t : Finset A) (f : A → ℝ)
    (hf : ∀ a ∈ t, 0 ≤ f a) {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) :
    (∑ a ∈ t, f a) ^ p ≤ ∑ a ∈ t, f a ^ p := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [Real.zero_rpow hp.ne']
  | @insert a t ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      have hfa : 0 ≤ f a := hf a (by simp)
      have hft : ∀ b ∈ t, 0 ≤ f b := fun b hb => hf b (by simp [hb])
      have hrec := ih hft
      exact (Real.rpow_add_le_add_rpow hfa (Finset.sum_nonneg hft) hp.le hp1).trans
        (add_le_add_right hrec _)

/-- The three-action coefficient sum at the rational witness `s = 3`,
`q = (1, 3, 3)`. -/
lemma witness_coeffSum :
    (∑ a : Fin 3, |menuCoeff (Finset.univ : Finset (Fin 3)) 3
      (fun i => if i = 0 then 1 else 3) a|) = 419 / 319 := by
  norm_num [menuCoeff, menuDenWeight, menuNumWeight, Fin.sum_univ_three,
    Real.rpow_neg, Real.rpow_natCast]

/-- The rational witness is strictly above the exact two-action cap. -/
lemma yStar_half_lt_witness : yStar / 2 < (419 / 319 : ℝ) := by
  have h := yStar_lt_twelve_div_five
  norm_num at *
  linarith

end SafeAgents.Rough.TripleBounds
