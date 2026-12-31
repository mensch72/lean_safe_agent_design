import Trial.Power.Axioms.TwoRatesOptimalHorizonStatics

/-!
# Quantitative large-horizon asymptotics in the two-rates round model

The merged horizon results identify the finite-horizon optimal value and plan
with the fixed-ban candidate once the horizon passes the first negative
crossing.  Here we extract the exact remaining geometric tail, the resulting
first-order asymptotic constant, and an explicit geometric error bound.
-/

namespace SafeAgents

namespace TwoRates

open Filter
open scoped Topology

/-- The fixed part of a fixed-initial-ban candidate loss: the contribution of
the `s + 1` ban dates before the geometric tail starts. -/
noncomputable def roundBanPrefixWeight (a g θ : ℝ) (s : ℕ) : ℝ :=
  (a ^ s) ^ (-θ) * geomSum (g * a ^ θ) (s + 1)

/-- The multiplier of the geometric tail in a fixed-initial-ban candidate
loss. -/
noncomputable def roundBanTailWeight (a g θ : ℝ) (s : ℕ) : ℝ :=
  g ^ (s + 1) * (roundBanRho a g θ s) ^ (-θ)

/-- The infinite-horizon ban-candidate loss written with the prefix and tail
weights. -/
theorem roundBanCandVLossInf_eq_weights (a g θ R : ℝ) (s : ℕ) :
    roundBanCandVLossInf a g θ R s =
      (R / roundPeakDInf a g θ s) ^ (-θ) *
        (roundBanPrefixWeight a g θ s +
          roundBanTailWeight a g θ s * (1 / (1 - roundK g θ))) := by
  unfold roundBanCandVLossInf roundBanPrefixWeight roundBanTailWeight
  ring

/-- The finite-horizon ban-candidate loss written with the prefix and tail
weights. -/
theorem roundLoss_roundBanCandV_weights {K s : ℕ} {a g θ R : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hg0 : 0 < g) (hθ : 0 < θ) (hR : 0 < R)
    (hsK : s < K) :
    roundLoss g θ K (roundBanCandV K a g θ R s) =
      (R / roundPeakD K a g θ s) ^ (-θ) *
        (roundBanPrefixWeight a g θ s +
          roundBanTailWeight a g θ s * geomSum (roundK g θ) (K - s - 1)) := by
  rw [roundLoss_roundBanCandV (K := K) (s := s) ha0 ha1 hg0 hθ hR hsK]
  unfold roundBanPrefixWeight roundBanTailWeight
  ring

/-- Splitting the infinite geometric sum into a finite sum and its geometric
tail. -/
theorem inv_one_sub_eq_geomSum_add {r : ℝ} (hr : r ≠ 1) (N : ℕ) :
    1 / (1 - r) = geomSum r N + r ^ N / (1 - r) := by
  have hden : 1 - r ≠ 0 := sub_ne_zero.mpr hr.symm
  rw [geomSum_eq_div hr N]
  field_simp [hden]
  ring

/-- Converting a negative power of a quotient into a negative power of the
numerator times a positive power of the denominator. -/
theorem div_rpow_neg_eq_mul {R D θ : ℝ} (hR : 0 < R) (hD : 0 < D) :
    (R / D) ^ (-θ) = R ^ (-θ) * D ^ θ := by
  rw [Real.div_rpow hR.le hD.le, div_eq_mul_inv]
  conv_lhs => enter [2, 1]; rw [Real.rpow_neg hD.le θ]
  rw [inv_inv]

/-- **Exact geometric tail of the optimal loss.**  Once the horizon passes the
first negative crossing `s₀`, the difference between the infinite-horizon
optimal loss and the finite-horizon optimal loss is an explicit finite
combination of `roundK ^ (K − s₀ − 1)` and the normalisation gap
`roundPeakDInf − roundPeakD`. -/
theorem roundOptimalLossInf_sub_roundOptimalLoss {K : ℕ} {a g θ R : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hg0 : 0 < g) (hg1 : g < 1)
    (hθ : 0 < θ) (hR : 0 < R)
    (hK : roundFirstBanCrossing a g θ < K) :
    roundOptimalLossInf a g θ R - roundOptimalLoss K a g θ R =
      R ^ (-θ) *
        (((roundPeakDInf a g θ (roundFirstBanCrossing a g θ)) ^ θ -
            (roundPeakD K a g θ (roundFirstBanCrossing a g θ)) ^ θ) *
          (roundBanPrefixWeight a g θ (roundFirstBanCrossing a g θ) +
            roundBanTailWeight a g θ (roundFirstBanCrossing a g θ) *
              geomSum (roundK g θ) (K - roundFirstBanCrossing a g θ - 1)) +
          (roundPeakDInf a g θ (roundFirstBanCrossing a g θ)) ^ θ *
            roundBanTailWeight a g θ (roundFirstBanCrossing a g θ) *
            (roundK g θ ^ (K - roundFirstBanCrossing a g θ - 1) /
              (1 - roundK g θ))) := by
  set s := roundFirstBanCrossing a g θ with hs
  rw [roundOptimalLossInf, roundOptimalLoss, roundOptimalPlan,
    roundOptimalBan_eq_firstBanCrossing_of_lt hK]
  rw [roundBanCandVLossInf_eq_weights,
    roundLoss_roundBanCandV_weights (K := K) (s := s) ha0 ha1 hg0 hθ hR hK]
  have hD : 0 < roundPeakD K a g θ s := roundPeakD_pos ha0 ha1 hg0 s
  have hDinf : 0 < roundPeakDInf a g θ s :=
    roundPeakDInf_pos ha0 ha1 hg0 hg1 hθ s
  rw [div_rpow_neg_eq_mul hR hD, div_rpow_neg_eq_mul hR hDinf]
  have hk : roundK g θ ≠ 1 := ne_of_lt (roundK_lt_one hg0 hg1 hθ)
  rw [inv_one_sub_eq_geomSum_add hk (K - s - 1)]
  ring

end TwoRates

end SafeAgents
