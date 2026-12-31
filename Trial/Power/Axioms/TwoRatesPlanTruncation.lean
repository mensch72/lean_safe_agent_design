import Trial.Power.Axioms.TwoRatesOptimalHorizonTruncation

/-!
# Geometric truncation bounds for optimal plan coordinates

The finite and infinite fixed-ban profiles have the same coordinate weight and
differ only through their stock normalisations.  The exact geometric tail of
the normalisation therefore gives an explicit geometric error bound for every
coordinate inside the finite horizon, and hence for the canonical optimal plan.
-/

namespace SafeAgents.TwoRates

open Filter
open scoped Topology

/-- A coordinate-wise reciprocal-normalisation estimate.  Both denominators are
at least one, so the denominator in the exact difference formula can be
discarded without changing the geometric rate. -/
theorem dist_mul_div_le_normalisation_gap {A R D E : ℝ}
    (hA : 0 ≤ A) (hR : 0 ≤ R) (hD : 1 ≤ D) (hDE : D ≤ E) :
    dist (A * (R / D)) (A * (R / E)) ≤ A * R * (E - D) := by
  have hDpos : 0 < D := zero_lt_one.trans_le hD
  have hEone : 1 ≤ E := hD.trans hDE
  have hEpos : 0 < E := zero_lt_one.trans_le hEone
  have hdiv : R / E ≤ R / D := by
    rw [div_le_div_iff₀ hEpos hDpos]
    exact mul_le_mul_of_nonneg_left hDE hR
  have hcoord : A * (R / E) ≤ A * (R / D) :=
    mul_le_mul_of_nonneg_left hdiv hA
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hcoord)]
  have hden : 1 ≤ D * E := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hD) (sub_nonneg.mpr hEone)]
  have hX : 0 ≤ A * R * (E - D) :=
    mul_nonneg (mul_nonneg hA hR) (sub_nonneg.mpr hDE)
  have heq : A * (R / D) - A * (R / E) =
      (A * R * (E - D)) / (D * E) := by
    field_simp [hDpos.ne', hEpos.ne']
  rw [heq]
  apply (div_le_iff₀ (mul_pos hDpos hEpos)).2
  have hmul := mul_le_mul_of_nonneg_left hden hX
  simpa only [mul_one] using hmul

/-- The common coordinate weight of a finite and infinite fixed-ban profile. -/
noncomputable def roundBanPlanWeight (a g θ : ℝ) (s t : ℕ) : ℝ :=
  if t ≤ s then a ^ (s - t)
  else roundBanRho a g θ s * roundK g θ ^ (t - s - 1)

/-- An explicit constant for the geometric coordinate-error bound. -/
noncomputable def roundBanPlanTruncationConst (a g θ R : ℝ) (s t : ℕ) : ℝ :=
  R * roundBanPlanWeight a g θ s t * roundBanTailNormCoeff a g θ s

theorem roundBanPlanWeight_pos {a g θ : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hg0 : 0 < g) (s t : ℕ) :
    0 < roundBanPlanWeight a g θ s t := by
  unfold roundBanPlanWeight
  by_cases hts : t ≤ s
  · rw [ite_eq_left hts]
    exact pow_pos ha0 _
  · rw [ite_eq_right hts]
    exact mul_pos (roundBanRho_pos ha0 ha1 hg0 s) (pow_pos (roundK_pos hg0) _)

theorem roundBanPlanTruncationConst_pos {a g θ R : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hg0 : 0 < g) (hg1 : g < 1)
    (hθ : 0 < θ) (hR : 0 < R) (s t : ℕ) :
    0 < roundBanPlanTruncationConst a g θ R s t := by
  unfold roundBanPlanTruncationConst
  exact mul_pos
    (mul_pos hR (roundBanPlanWeight_pos ha0 ha1 hg0 s t))
    (roundBanTailNormCoeff_pos ha1 ha0 hg0 hg1 hθ s)

/-- On the shifted horizon `N + s + 1`, every coordinate inside the horizon
has geometric error at most `roundBanPlanTruncationConst * roundK ^ N`. -/
theorem dist_roundBanCandV_add_ban_le {N s t : ℕ} {a g θ R : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hg0 : 0 < g) (hg1 : g < 1)
    (hθ : 0 < θ) (hR : 0 < R) (ht : t < N + s + 1) :
    dist (roundBanCandV (N + s + 1) a g θ R s t)
        (roundBanCandVInf a g θ R s t) ≤
      roundBanPlanTruncationConst a g θ R s t * roundK g θ ^ N := by
  have hk0 : 0 < roundK g θ := roundK_pos hg0
  have hk1 : roundK g θ < 1 := roundK_lt_one hg0 hg1 hθ
  have hρ : 0 < roundBanRho a g θ s := roundBanRho_pos ha0 ha1 hg0 s
  have hDone : 1 ≤ roundPeakD (N + s + 1) a g θ s := by
    rw [roundPeakD_add_ban_eq_one_add_mul_geomSum]
    exact le_add_of_nonneg_right
      (mul_nonneg (mul_nonneg (sub_nonneg.mpr ha1.le) hρ.le)
        (geomSum_nonneg hk0.le N))
  have hgap := roundPeakDInf_sub_roundPeakD_add_ban
    (a := a) (g := g) (θ := θ) hg0 hg1 hθ N s
  have hgapnonneg : 0 ≤ roundPeakDInf a g θ s -
      roundPeakD (N + s + 1) a g θ s := by
    rw [hgap]
    exact mul_nonneg (mul_nonneg (sub_nonneg.mpr ha1.le) hρ.le)
      (div_nonneg (pow_nonneg hk0.le N) (sub_nonneg.mpr hk1.le))
  have hDle : roundPeakD (N + s + 1) a g θ s ≤ roundPeakDInf a g θ s := by
    linarith
  have hfin : roundBanCandV (N + s + 1) a g θ R s t =
      roundBanPlanWeight a g θ s t *
        (R / roundPeakD (N + s + 1) a g θ s) := by
    unfold roundBanPlanWeight
    by_cases hts : t ≤ s
    · rw [ite_eq_left hts, roundBanCandV_of_ban a g θ R s ht hts]
    · have hst : s < t := by omega
      rw [ite_eq_right hts, roundBanCandV_of_tail a g θ R s ht hst]
      ring
  have hinf : roundBanCandVInf a g θ R s t =
      roundBanPlanWeight a g θ s t * (R / roundPeakDInf a g θ s) := by
    unfold roundBanPlanWeight
    by_cases hts : t ≤ s
    · rw [ite_eq_left hts]
      simp only [roundBanCandVInf, ite_eq_left hts]
    · have hst : s < t := by omega
      rw [ite_eq_right hts]
      simp only [roundBanCandVInf, ite_eq_right hts]
      ring
  rw [hfin, hinf]
  have h := dist_mul_div_le_normalisation_gap
    (A := roundBanPlanWeight a g θ s t) (R := R)
    (D := roundPeakD (N + s + 1) a g θ s) (E := roundPeakDInf a g θ s)
    (roundBanPlanWeight_pos (θ := θ) ha0 ha1 hg0 s t).le hR.le hDone hDle
  refine h.trans_eq ?_
  rw [hgap]
  unfold roundBanPlanTruncationConst roundBanTailNormCoeff
  ring

/-- The fixed-ban coordinate bound on an arbitrary horizon beyond the ban. -/
theorem dist_roundBanCandV_le {K s t : ℕ} {a g θ R : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hg0 : 0 < g) (hg1 : g < 1)
    (hθ : 0 < θ) (hR : 0 < R) (hsK : s < K) (htK : t < K) :
    dist (roundBanCandV K a g θ R s t) (roundBanCandVInf a g θ R s t) ≤
      roundBanPlanTruncationConst a g θ R s t * roundK g θ ^ (K - s - 1) := by
  have h := dist_roundBanCandV_add_ban_le (N := K - s - 1) (s := s) (t := t)
    (a := a) (g := g) (θ := θ) (R := R) ha0 ha1 hg0 hg1 hθ hR (by omega)
  have hK : K - s - 1 + s + 1 = K := by omega
  rwa [hK] at h

/-- **Explicit geometric truncation of the canonical optimal plan.**  Once the
horizon exceeds the first negative crossing, every in-horizon coordinate is
within an explicit constant times `roundK ^ (K - s₀ - 1)` of its infinite-
horizon value. -/
theorem dist_roundOptimalPlan_le {K t : ℕ} {a g θ R : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hg0 : 0 < g) (hg1 : g < 1)
    (hθ : 0 < θ) (hR : 0 < R)
    (hK : roundFirstBanCrossing a g θ < K) (htK : t < K) :
    dist (roundOptimalPlan K a g θ R t) (roundOptimalPlanInf a g θ R t) ≤
      roundBanPlanTruncationConst a g θ R (roundFirstBanCrossing a g θ) t *
        roundK g θ ^ (K - roundFirstBanCrossing a g θ - 1) := by
  unfold roundOptimalPlan roundOptimalPlanInf
  rw [roundOptimalBan_eq_firstBanCrossing_of_lt hK]
  exact dist_roundBanCandV_le ha0 ha1 hg0 hg1 hθ hR hK htK

end SafeAgents.TwoRates
