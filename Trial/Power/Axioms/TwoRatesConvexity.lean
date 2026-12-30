import Mathlib.Analysis.Convex.Deriv
import Trial.Power.Axioms.TwoRatesBanPlan

/-!
# Convexity and uniqueness for the two-rates round stock

The round loss is a positive weighted sum of the strictly convex functions
`x ↦ x ^ (-θ)` on the positive count vectors.  The feasibility constraints are
linear, so two least-loss plans agree at every date that enters the problem.
Values after the terminal date are irrelevant and are therefore not identified.
-/

namespace SafeAgents
namespace TwoRates

open Finset Filter

/-- For `θ > 0`, `x ↦ x ^ (-θ)` is strictly convex on the positive reals. -/
theorem rpow_neg_strictConvexOn {θ : ℝ} (hθ : 0 < θ) :
    StrictConvexOn ℝ (Set.Ioi 0) (fun x : ℝ => x ^ (-θ)) := by
  let f : ℝ → ℝ := fun x => x ^ (-θ)
  let f' : ℝ → ℝ := fun x => -θ * x ^ (-(θ + 1))
  have hderiv : Set.EqOn (deriv f) f' (Set.Ioi 0) := by
    intro x hx
    have h := (Real.hasDerivAt_rpow_const (x := x) (p := -θ) (Or.inl hx.ne')).deriv
    rw [show -θ - 1 = -(θ + 1) by ring] at h
    exact h
  have hmono : StrictMonoOn f' (Set.Ioi 0) := by
    intro x hx y hy hxy
    have hpow : y ^ (-(θ + 1)) < x ^ (-(θ + 1)) :=
      Real.rpow_lt_rpow_of_neg hx hxy (by linarith)
    exact mul_lt_mul_of_neg_left hpow (neg_lt_zero.mpr hθ)
  have hmono' : StrictMonoOn (deriv f) (interior (Set.Ioi 0)) := by
    rw [interior_Ioi]
    exact hmono.congr fun x hx => (hderiv hx).symm
  exact StrictMonoOn.strictConvexOn_of_deriv (convex_Ioi 0)
    (ContinuousOn.rpow_const continuousOn_id fun x hx => Or.inl hx.ne') hmono'

/-- Strict convexity of one discounted loss term, written with two explicit weights. -/
theorem rpow_neg_mix_lt {θ x y l μ : ℝ} (hθ : 0 < θ) (hx : 0 < x) (hy : 0 < y)
    (hxy : x ≠ y) (hl : 0 < l) (hμ : 0 < μ) (hlμ : l + μ = 1) :
    (l * x + μ * y) ^ (-θ) < l * x ^ (-θ) + μ * y ^ (-θ) := by
  have h := (rpow_neg_strictConvexOn hθ).2 hx hy hxy hl hμ hlμ
  simpa only [smul_eq_mul] using h

/-- Convexity of one discounted loss term, written with two explicit weights. -/
theorem rpow_neg_mix_le {θ x y l μ : ℝ} (hθ : 0 < θ) (hx : 0 < x) (hy : 0 < y)
    (hl : 0 ≤ l) (hμ : 0 ≤ μ) (hlμ : l + μ = 1) :
    (l * x + μ * y) ^ (-θ) ≤ l * x ^ (-θ) + μ * y ^ (-θ) := by
  have h := (rpow_neg_strictConvexOn hθ).convexOn.2 hx hy hl hμ hlμ
  simpa only [smul_eq_mul] using h

/-- A convex combination of two count profiles, with explicit weights `l` and `μ`. -/
noncomputable def roundMix (l μ : ℝ) (V W : ℕ → ℝ) : ℕ → ℝ :=
  fun t => l * V t + μ * W t

@[simp] theorem roundMix_apply (l μ : ℝ) (V W : ℕ → ℝ) (t : ℕ) :
    roundMix l μ V W t = l * V t + μ * W t := rfl

/-- Total use is linear in the count profile. -/
theorem roundTotalUse_roundMix (a l μ : ℝ) (K : ℕ) (V W : ℕ → ℝ) :
    roundTotalUse a K (roundMix l μ V W) =
      l * roundTotalUse a K V + μ * roundTotalUse a K W := by
  unfold roundTotalUse
  calc
    (∑ t ∈ range K, (roundMix l μ V W t - a * roundMix l μ V W (t + 1))) =
        ∑ t ∈ range K, (l * (V t - a * V (t + 1)) +
          μ * (W t - a * W (t + 1))) := by
      apply sum_congr rfl
      intro t ht
      simp only [roundMix_apply]
      ring
    _ = l * (∑ t ∈ range K, (V t - a * V (t + 1))) +
          μ * (∑ t ∈ range K, (W t - a * W (t + 1))) := by
      rw [sum_add_distrib, ← mul_sum, ← mul_sum]

/-- The feasible round plans are closed under convex combinations. -/
theorem roundPlan_roundMix {K : ℕ} {a R l μ : ℝ} {V W : ℕ → ℝ}
    (hl : 0 ≤ l) (hμ : 0 ≤ μ) (hlμ : l + μ = 1)
    (hV : RoundPlan K a R V) (hW : RoundPlan K a R W) :
    RoundPlan K a R (roundMix l μ V W) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [roundMix_apply, hV.1, hW.1, mul_zero, add_zero]
  · intro t ht
    have hVt : 0 < V t := hV.2.1 t ht
    have hWt : 0 < W t := hW.2.1 t ht
    by_cases hl0 : l = 0
    · have hμ1 : μ = 1 := by linarith
      subst l
      subst μ
      simpa using hWt
    by_cases hμ0 : μ = 0
    · have hl1 : l = 1 := by linarith
      subst l
      subst μ
      simpa using hVt
    have hlpos : 0 < l := lt_of_le_of_ne hl (Ne.symm hl0)
    have hμpos : 0 < μ := lt_of_le_of_ne hμ (Ne.symm hμ0)
    exact add_pos (mul_pos hlpos hVt) (mul_pos hμpos hWt)
  · intro t ht
    have hVt := hV.2.2.1 t ht
    have hWt := hW.2.2.1 t ht
    have h₁ := mul_le_mul_of_nonneg_left hVt hl
    have h₂ := mul_le_mul_of_nonneg_left hWt hμ
    simp only [roundMix_apply]
    nlinarith
  · change roundTotalUse a K (roundMix l μ V W) ≤ R
    rw [roundTotalUse_roundMix]
    have hVuse : roundTotalUse a K V ≤ R := hV.2.2.2
    have hWuse : roundTotalUse a K W ≤ R := hW.2.2.2
    have h₁ := mul_le_mul_of_nonneg_left hVuse hl
    have h₂ := mul_le_mul_of_nonneg_left hWuse hμ
    have hR : l * R + μ * R = R := by rw [← add_mul, hlμ, one_mul]
    linarith

/-- Convexity of the round loss in the count vector. -/
theorem roundLoss_roundMix_le {g θ l μ : ℝ} {K : ℕ} {V W : ℕ → ℝ}
    (hθ : 0 < θ) (hg : 0 ≤ g) (hl : 0 ≤ l) (hμ : 0 ≤ μ) (hlμ : l + μ = 1)
    (hV : ∀ t < K, 0 < V t) (hW : ∀ t < K, 0 < W t) :
    roundLoss g θ K (roundMix l μ V W) ≤
      l * roundLoss g θ K V + μ * roundLoss g θ K W := by
  unfold roundLoss
  calc
    (∑ t ∈ range K, g ^ t * roundMix l μ V W t ^ (-θ)) ≤
        ∑ t ∈ range K, (l * (g ^ t * V t ^ (-θ)) +
          μ * (g ^ t * W t ^ (-θ))) := by
      apply sum_le_sum
      intro t ht
      have htK : t < K := mem_range.mp ht
      have hterm := rpow_neg_mix_le hθ (hV t htK) (hW t htK) hl hμ hlμ
      have hweight := mul_le_mul_of_nonneg_left hterm (pow_nonneg hg t)
      simp only [roundMix_apply]
      convert hweight using 1 <;> ring
    _ = l * (∑ t ∈ range K, g ^ t * V t ^ (-θ)) +
          μ * (∑ t ∈ range K, g ^ t * W t ^ (-θ)) := by
      rw [sum_add_distrib, ← mul_sum, ← mul_sum]

/-- Strict convexity of the round loss whenever two positive count profiles differ
at a date in the horizon. -/
theorem roundLoss_roundMix_lt {g θ l μ : ℝ} {K : ℕ} {V W : ℕ → ℝ}
    (hθ : 0 < θ) (hg : 0 < g) (hl : 0 < l) (hμ : 0 < μ) (hlμ : l + μ = 1)
    (hV : ∀ t < K, 0 < V t) (hW : ∀ t < K, 0 < W t)
    (hne : ∃ t < K, V t ≠ W t) :
    roundLoss g θ K (roundMix l μ V W) <
      l * roundLoss g θ K V + μ * roundLoss g θ K W := by
  obtain ⟨t₀, ht₀K, ht₀ne⟩ := hne
  unfold roundLoss
  calc
    (∑ t ∈ range K, g ^ t * roundMix l μ V W t ^ (-θ)) <
        ∑ t ∈ range K, (l * (g ^ t * V t ^ (-θ)) +
          μ * (g ^ t * W t ^ (-θ))) := by
      apply sum_lt_sum
      · intro t ht
        have htK : t < K := mem_range.mp ht
        by_cases hteq : V t = W t
        · have hterm := rpow_neg_mix_le hθ (hV t htK) (hW t htK) hl.le hμ.le hlμ
          have hweight := mul_le_mul_of_nonneg_left hterm (pow_nonneg hg.le t)
          simp only [roundMix_apply]
          convert hweight using 1 <;> ring
        · have hterm := rpow_neg_mix_lt hθ (hV t htK) (hW t htK) hteq hl hμ hlμ
          have hweight := mul_lt_mul_of_pos_left hterm (pow_pos hg t)
          simp only [roundMix_apply]
          convert hweight.le using 1 <;> ring
      · refine ⟨t₀, mem_range.mpr ht₀K, ?_⟩
        have hterm := rpow_neg_mix_lt hθ (hV t₀ ht₀K) (hW t₀ ht₀K) ht₀ne hl hμ hlμ
        have hweight := mul_lt_mul_of_pos_left hterm (pow_pos hg t₀)
        simp only [roundMix_apply]
        convert hweight using 1 <;> ring
    _ = l * (∑ t ∈ range K, g ^ t * V t ^ (-θ)) +
          μ * (∑ t ∈ range K, g ^ t * W t ^ (-θ)) := by
      rw [sum_add_distrib, ← mul_sum, ← mul_sum]

end TwoRates
end SafeAgents
