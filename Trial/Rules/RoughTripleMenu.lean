import Trial.Rules.RoughExactCap
import Trial.Rules.RoughPacedEven

/-!
# A three-action menu beyond the exact two-action cap

The explicit menu in this file has three actions and input error one bit.  Its
tilted-mean error is larger than the sharp two-action constant `yStar / 2`.
-/

namespace SafeAgents.Rough.TripleMenu

open SafeAgents.Rough SafeAgents.Rough.ExactSupremum
open scoped Real

/-- The numerical bound needed to compare the explicit three-action ratio with
the sharp two-action cap. -/
lemma two_rpow_six_div_five_lt : (2 : ℝ) ^ (6 / 5 : ℝ) < 43 / 18 := by
  have h : (2 : ℝ) ^ (6 / 5 : ℝ) = ((2 : ℝ) ^ 6) ^ (5⁻¹ : ℝ) := by
    rw [← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 2) 6 (5⁻¹ : ℝ)]
    congr 1
  rw [h, Real.rpow_inv_lt_iff_of_pos (by positivity) (by norm_num) (by norm_num : (0 : ℝ) < 5)]
  norm_num [Real.rpow_natCast]

/-- The first explicit three-action input vector. -/
def tripleQ : Fin 3 → ℝ
  | 0 => 1
  | _ => 4

/-- The second explicit three-action input vector. -/
noncomputable def tripleQ' : Fin 3 → ℝ
  | 0 => 1 / 2
  | _ => 8

lemma tripleQ_pos (i : Fin 3) : 0 < tripleQ i := by
  fin_cases i <;> norm_num [tripleQ]

lemma tripleQ'_pos (i : Fin 3) : 0 < tripleQ' i := by
  fin_cases i <;> norm_num [tripleQ']

lemma triple_input_upto (i : Fin 3) : Upto 1 (tripleQ i) (tripleQ' i) := by
  fin_cases i <;> norm_num [Upto, tripleQ, tripleQ']

lemma tripleMean_eq : tiltedMean (Finset.univ : Finset (Fin 3)) 2 tripleQ = 4 / 3 := by
  norm_num [tiltedMean, Fin.sum_univ_three, tripleQ, Real.rpow_neg, Real.rpow_natCast]

lemma tripleMean'_eq : tiltedMean (Finset.univ : Finset (Fin 3)) 2 tripleQ' = 24 / 43 := by
  norm_num [tiltedMean, Fin.sum_univ_three, tripleQ', Real.rpow_neg, Real.rpow_natCast]

/-- The exact two-action scalar cap is not a uniform three-action menu bound. -/
theorem not_menuMeanBound_three_exactCap :
    ¬ MenuMeanBound (Fin 3) 3 2 (yStar / 2) := by
  intro h
  have hout := h (t := (Finset.univ : Finset (Fin 3))) (by exact ⟨0, by simp⟩)
    (by simp) (b := 1) (q := tripleQ) (q' := tripleQ')
    (fun i _ => tripleQ_pos i) (fun i _ => tripleQ'_pos i) (fun i _ => triple_input_upto i)
  rw [tripleMean_eq, tripleMean'_eq] at hout
  have hfrac : (43 / 18 : ℝ) ≤ (2 : ℝ) ^ (yStar / 2) := by
    rw [show (43 / 18 : ℝ) = (4 / 3) / (24 / 43) by norm_num]
    apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 24 / 43)).2
    simpa using hout.1
  have hcap : (2 : ℝ) ^ (yStar / 2) < 43 / 18 := by
    have h₁ : (2 : ℝ) ^ (yStar / 2) < (2 : ℝ) ^ (6 / 5 : ℝ) :=
      Real.rpow_lt_rpow_of_exponent_lt one_lt_two (by linarith [yStar_lt_twelve_div_five])
    exact h₁.trans two_rpow_six_div_five_lt
  linarith

end SafeAgents.Rough.TripleMenu
