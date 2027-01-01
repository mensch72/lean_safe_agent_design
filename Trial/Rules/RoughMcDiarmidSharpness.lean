import Trial.Rules.RoughSharpVariance
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-!
# Sharpness of the one-coordinate McDiarmid constant `1 / 8`

For one fair Boolean coordinate with values `-1 / 2` and `1 / 2`, the centred
exponential moment is `cosh (lam / 2)`.  We prove that no bound
`E exp (lam * X) <= exp (K * lam ^ 2)` can hold for all `lam` with `K < 1 / 8`.
Thus the range-`1` Hoeffding/McDiarmid constant `1 / 8` cannot be improved.
-/

namespace SafeAgents.Events.McDiarmidSharpness

open SafeAgents SafeAgents.Constrained Finset
open SafeAgents.Events.BoundedDifferencesSharpness

/-- A lower second-order bound for `Real.cosh`. -/
theorem cosh_ge_one_add_sq_div_two (x : ℝ) :
    1 + x ^ 2 / 2 ≤ Real.cosh x := by
  rw [Real.cosh_eq_tsum]
  have hsum := (Real.hasSum_cosh x).summable
  have hterm : ∀ n : ℕ, 0 ≤ x ^ (2 * n) / ((Nat.factorial (2 * n) : ℕ) : ℝ) := by
    intro n
    apply div_nonneg
    · rw [pow_mul]
      positivity
    · positivity
  have h := hsum.sum_le_tsum (Finset.range 2) (fun n _ => hterm n)
  simpa [Finset.sum_range_succ, Nat.factorial] using h

/-- The moment generating function of one fair sign is `cosh (lam / 2)`. -/
theorem drawMean_exp_fairSign (lam : ℝ) :
    drawMean (fairSupport Unit) (fairWeight Unit)
        (fun θ : Unit → Bool => Real.exp (lam * fairSign (θ ()))) =
      Real.cosh (lam / 2) := by
  rw [drawMean_unit_fair]
  rw [Real.cosh_eq]
  simp [fairSign]
  ring_nf

/-- **The McDiarmid constant `1 / 8` is sharp for one fair sign.**
For every `K < 1 / 8` there is a positive `lam` for which the fair-sign
exponential moment exceeds `exp (K * lam ^ 2)`. -/
theorem one_eighth_sharp :
    ∀ K : ℝ, K < 1 / 8 → ∃ lam : ℝ, 0 < lam ∧
      Real.exp (K * lam ^ 2) <
        drawMean (fairSupport Unit) (fairWeight Unit)
          (fun θ : Unit → Bool => Real.exp (lam * fairSign (θ ()))) := by
  intro K hK
  by_cases hKpos : 0 < K
  · let t : ℝ := (1 - 8 * K) / (16 * K)
    have ht : 0 < t := by
      dsimp [t]
      apply div_pos
      · linarith
      · positivity
    let lam : ℝ := Real.sqrt t
    have hlam_pos : 0 < lam := Real.sqrt_pos.2 ht
    have hlam_sq : lam ^ 2 = t := Real.sq_sqrt ht.le
    have hq_nonneg : 0 ≤ K * lam ^ 2 := by rw [hlam_sq]; positivity
    have hq_lt_one : K * lam ^ 2 < 1 := by
      rw [hlam_sq]
      dsimp [t]
      field_simp [ne_of_gt hKpos]
      nlinarith
    have hKt : K * (1 + t / 8) < 1 / 8 := by
      dsimp [t]
      field_simp [ne_of_gt hKpos]
      nlinarith
    have hprod : 1 < (1 + t / 8) * (1 - K * t) := by
      have h := mul_lt_mul_of_pos_left hKt ht
      nlinarith
    have hden : 0 < 1 - K * t := by linarith
    have hrecip : 1 / (1 - K * t) < 1 + t / 8 := by
      rw [div_lt_iff₀ hden]
      exact hprod
    have hExpUpper : Real.exp (K * lam ^ 2) ≤ 1 / (1 - K * lam ^ 2) :=
      Real.exp_bound_div_one_sub_of_interval hq_nonneg hq_lt_one
    have hrecip_lam : 1 / (1 - K * lam ^ 2) < 1 + lam ^ 2 / 8 := by
      simpa only [hlam_sq] using hrecip
    have hExpLt : Real.exp (K * lam ^ 2) < 1 + lam ^ 2 / 8 :=
      lt_of_le_of_lt hExpUpper hrecip_lam
    have hCoshLower : 1 + lam ^ 2 / 8 ≤ Real.cosh (lam / 2) := by
      have h := cosh_ge_one_add_sq_div_two (lam / 2)
      have hpow : (lam / 2) ^ 2 / 2 = lam ^ 2 / 8 := by ring
      linarith
    refine ⟨lam, hlam_pos, ?_⟩
    rw [drawMean_exp_fairSign]
    exact lt_of_lt_of_le hExpLt hCoshLower
  · have hKnonpos : K ≤ 0 := le_of_not_gt hKpos
    refine ⟨1, by norm_num, ?_⟩
    rw [drawMean_exp_fairSign]
    have hExpLe : Real.exp (K * 1 ^ 2) ≤ 1 := by
      rw [show K * 1 ^ 2 = K by ring]
      exact Real.exp_le_one_iff.mpr hKnonpos
    have hCoshGt : 1 < Real.cosh ((1 : ℝ) / 2) := by
      have h := cosh_ge_one_add_sq_div_two ((1 : ℝ) / 2)
      norm_num at h ⊢
    exact lt_of_le_of_lt hExpLe hCoshGt

end SafeAgents.Events.McDiarmidSharpness
