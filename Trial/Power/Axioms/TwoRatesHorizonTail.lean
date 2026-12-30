import Trial.Power.Axioms.TwoRatesHoldFirstFeasibility

/-!
# Unbounded-horizon limits of the two-rates round closed forms

The finite-horizon formulae contain truncated natural subtraction.  We therefore
use the shifted horizons `N + 1` for the no-ban candidate and `N + s + 1` for a
candidate with fixed initial ban length `s`; their geometric tail lengths are
exactly `N`.  Besides the limits, the exact geometric tail identities give
quantitative normalization errors and strict monotonicity.
-/

namespace SafeAgents

namespace TwoRates

open Finset Filter
open scoped Topology

/-- The normalisation of the infinite-horizon no-ban geometric candidate. -/
noncomputable def roundDInf (a g θ : ℝ) : ℝ :=
  1 + (1 - a) * roundC0 a g θ * (1 / (1 - roundK g θ))

/-- The normalisation of the infinite-horizon candidate with fixed ban length `s`. -/
noncomputable def roundPeakDInf (a g θ : ℝ) (s : ℕ) : ℝ :=
  1 + (1 - a) * roundBanRho a g θ s * (1 / (1 - roundK g θ))

/-- A constant times a finite geometric sum converges to the corresponding
infinite geometric sum when `0 ≤ r < 1`. -/
theorem tendsto_one_add_mul_geomSum {A r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Tendsto (fun N : ℕ => 1 + A * geomSum r N) atTop
      (nhds (1 + A * (1 / (1 - r)))) :=
  ((geomSum_tendsto_inv hr0 hr1).const_mul A).const_add 1

/-- The exact tail of a geometric sum, including its constant multiplier. -/
theorem one_add_mul_geomSum_inf_sub {A r : ℝ} (hr : r ≠ 1) (N : ℕ) :
    (1 + A * (1 / (1 - r))) - (1 + A * geomSum r N) =
      A * (r ^ N / (1 - r)) := by
  rw [geomSum_eq_div hr]
  have hden : 1 - r ≠ 0 := sub_ne_zero.mpr hr.symm
  field_simp [hden] <;> ring

/-- With positive multiplier and ratio, the finite geometric normalisations are
strictly increasing in their tail length. -/
theorem strictMono_one_add_mul_geomSum {A r : ℝ} (hA : 0 < A) (hr0 : 0 < r) :
    StrictMono (fun N : ℕ => 1 + A * geomSum r N) := by
  apply strictMono_nat_of_lt_succ
  intro N
  simp only [geomSum_succ]
  nlinarith [mul_pos hA (pow_pos hr0 N)]

/-- With nonnegative multiplier and ratio, the finite geometric normalisations
are monotone in their tail length. -/
theorem monotone_one_add_mul_geomSum {A r : ℝ} (hA : 0 ≤ A) (hr0 : 0 ≤ r) :
    Monotone (fun N : ℕ => 1 + A * geomSum r N) := by
  apply monotone_nat_of_le_succ
  intro N
  simp only [geomSum_succ]
  nlinarith [mul_nonneg hA (pow_nonneg hr0 N)]

/-- At horizon `N + 1`, the no-ban normalisation has geometric tail length `N`. -/
theorem roundD_succ_eq_one_add_mul_geomSum (N : ℕ) (a g θ : ℝ) :
    roundD (N + 1) a g θ =
      1 + (1 - a) * roundC0 a g θ * geomSum (roundK g θ) N := by
  unfold roundD
  simp only [Nat.add_sub_cancel]

/-- At horizon `N + s + 1`, the fixed-ban normalisation has tail length `N`. -/
theorem roundPeakD_add_ban_eq_one_add_mul_geomSum (N s : ℕ) (a g θ : ℝ) :
    roundPeakD (N + s + 1) a g θ s =
      1 + (1 - a) * roundBanRho a g θ s * geomSum (roundK g θ) N := by
  unfold roundPeakD
  rw [show N + s + 1 - s - 1 = N by omega]

/-- The no-ban normalisation converges along horizons `N + 1`. -/
theorem tendsto_roundD_succ {a g θ : ℝ} (hg0 : 0 < g) (hg1 : g < 1) (hθ : 0 < θ) :
    Tendsto (fun N : ℕ => roundD (N + 1) a g θ) atTop (nhds (roundDInf a g θ)) := by
  simpa only [roundDInf, roundD_succ_eq_one_add_mul_geomSum] using
    (tendsto_one_add_mul_geomSum (A := (1 - a) * roundC0 a g θ)
      (r := roundK g θ) (roundK_pos hg0).le (roundK_lt_one hg0 hg1 hθ))

/-- The fixed-ban normalisation converges along horizons `N + s + 1`. -/
theorem tendsto_roundPeakD_add_ban {a g θ : ℝ} (hg0 : 0 < g) (hg1 : g < 1)
    (hθ : 0 < θ) (s : ℕ) :
    Tendsto (fun N : ℕ => roundPeakD (N + s + 1) a g θ s) atTop
      (nhds (roundPeakDInf a g θ s)) := by
  simpa only [roundPeakDInf, roundPeakD_add_ban_eq_one_add_mul_geomSum] using
    (tendsto_one_add_mul_geomSum (A := (1 - a) * roundBanRho a g θ s)
      (r := roundK g θ) (roundK_pos hg0).le (roundK_lt_one hg0 hg1 hθ))

/-- Any fixed translate of the no-ban horizon sequence has the same limit. -/
theorem tendsto_roundD_add {a g θ : ℝ} (hg0 : 0 < g) (hg1 : g < 1) (hθ : 0 < θ)
    (t : ℕ) :
    Tendsto (fun N : ℕ => roundD (N + t + 1) a g θ) atTop (nhds (roundDInf a g θ)) := by
  simpa only [Function.comp_def] using
    (tendsto_roundD_succ (a := a) (g := g) (θ := θ) hg0 hg1 hθ).comp
      (tendsto_add_atTop_nat t)

/-- Any fixed translate of the fixed-ban horizon sequence has the same limit. -/
theorem tendsto_roundPeakD_add_add {a g θ : ℝ} (hg0 : 0 < g) (hg1 : g < 1)
    (hθ : 0 < θ) (s t : ℕ) :
    Tendsto (fun N : ℕ => roundPeakD (N + s + t + 1) a g θ s) atTop
      (nhds (roundPeakDInf a g θ s)) := by
  have h := (tendsto_roundPeakD_add_ban (a := a) (g := g) (θ := θ) hg0 hg1 hθ s).comp
    (tendsto_add_atTop_nat t)
  apply h.congr
  intro N
  change roundPeakD (N + t + s + 1) a g θ s =
    roundPeakD (N + s + t + 1) a g θ s
  rw [show N + t + s + 1 = N + s + t + 1 by omega]

/-- Exact infinite-horizon tail of the no-ban normalisation. -/
theorem roundDInf_sub_roundD_succ {a g θ : ℝ} (hg0 : 0 < g) (hg1 : g < 1)
    (hθ : 0 < θ) (N : ℕ) :
    roundDInf a g θ - roundD (N + 1) a g θ =
      (1 - a) * roundC0 a g θ * (roundK g θ ^ N / (1 - roundK g θ)) := by
  simpa only [roundDInf, roundD_succ_eq_one_add_mul_geomSum] using
    (one_add_mul_geomSum_inf_sub (A := (1 - a) * roundC0 a g θ)
      (r := roundK g θ) (ne_of_lt (roundK_lt_one hg0 hg1 hθ)) N)

/-- Exact infinite-horizon tail of the fixed-ban normalisation. -/
theorem roundPeakDInf_sub_roundPeakD_add_ban {a g θ : ℝ} (hg0 : 0 < g) (hg1 : g < 1)
    (hθ : 0 < θ) (N s : ℕ) :
    roundPeakDInf a g θ s - roundPeakD (N + s + 1) a g θ s =
      (1 - a) * roundBanRho a g θ s * (roundK g θ ^ N / (1 - roundK g θ)) := by
  simpa only [roundPeakDInf, roundPeakD_add_ban_eq_one_add_mul_geomSum] using
    (one_add_mul_geomSum_inf_sub (A := (1 - a) * roundBanRho a g θ s)
      (r := roundK g θ) (ne_of_lt (roundK_lt_one hg0 hg1 hθ)) N)

/-- The no-ban normalisation is strictly increasing along horizons `N + 1`. -/
theorem strictMono_roundD_succ {a g θ : ℝ} (ha1 : a < 1) (hg0 : 0 < g) :
    StrictMono (fun N : ℕ => roundD (N + 1) a g θ) := by
  have hA : 0 < (1 - a) * roundC0 a g θ :=
    mul_pos (sub_pos.mpr ha1) (roundC0_pos ha1 hg0)
  simpa only [roundD_succ_eq_one_add_mul_geomSum] using
    (strictMono_one_add_mul_geomSum hA (roundK_pos hg0))

/-- The fixed-ban normalisation is strictly increasing along horizons `N + s + 1`. -/
theorem strictMono_roundPeakD_add_ban {a g θ : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hg0 : 0 < g) (s : ℕ) :
    StrictMono (fun N : ℕ => roundPeakD (N + s + 1) a g θ s) := by
  have hA : 0 < (1 - a) * roundBanRho a g θ s :=
    mul_pos (sub_pos.mpr ha1) (roundBanRho_pos ha0 ha1 hg0 s)
  simpa only [roundPeakD_add_ban_eq_one_add_mul_geomSum] using
    (strictMono_one_add_mul_geomSum hA (roundK_pos hg0))

/-- The distance from the finite no-ban normalisation to its limit is exactly
its geometric tail. -/
theorem dist_roundD_succ_eq_tail {a g θ : ℝ} (ha1 : a < 1) (hg0 : 0 < g)
    (hg1 : g < 1) (hθ : 0 < θ) (N : ℕ) :
    dist (roundD (N + 1) a g θ) (roundDInf a g θ) =
      (1 - a) * roundC0 a g θ * (roundK g θ ^ N / (1 - roundK g θ)) := by
  have htail := roundDInf_sub_roundD_succ (a := a) (g := g) (θ := θ) hg0 hg1 hθ N
  have hA : 0 ≤ (1 - a) * roundC0 a g θ :=
    (mul_pos (sub_pos.mpr ha1) (roundC0_pos ha1 hg0)).le
  have hden : 0 < 1 - roundK g θ := sub_pos.mpr (roundK_lt_one hg0 hg1 hθ)
  have hnon : 0 ≤ (1 - a) * roundC0 a g θ *
      (roundK g θ ^ N / (1 - roundK g θ)) :=
    mul_nonneg hA (div_nonneg (pow_nonneg (roundK_pos hg0).le N) hden.le)
  rw [Real.dist_eq, abs_of_nonpos (show roundD (N + 1) a g θ - roundDInf a g θ ≤ 0 by
    linarith)]
  linarith

/-- The distance from the finite fixed-ban normalisation to its limit is exactly
its geometric tail. -/
theorem dist_roundPeakD_add_ban_eq_tail {a g θ : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hg0 : 0 < g) (hg1 : g < 1) (hθ : 0 < θ) (N s : ℕ) :
    dist (roundPeakD (N + s + 1) a g θ s) (roundPeakDInf a g θ s) =
      (1 - a) * roundBanRho a g θ s * (roundK g θ ^ N / (1 - roundK g θ)) := by
  have htail := roundPeakDInf_sub_roundPeakD_add_ban (a := a) (g := g) (θ := θ)
    hg0 hg1 hθ N s
  have hA : 0 ≤ (1 - a) * roundBanRho a g θ s :=
    (mul_pos (sub_pos.mpr ha1) (roundBanRho_pos ha0 ha1 hg0 s)).le
  have hden : 0 < 1 - roundK g θ := sub_pos.mpr (roundK_lt_one hg0 hg1 hθ)
  have hnon : 0 ≤ (1 - a) * roundBanRho a g θ s *
      (roundK g θ ^ N / (1 - roundK g θ)) :=
    mul_nonneg hA (div_nonneg (pow_nonneg (roundK_pos hg0).le N) hden.le)
  rw [Real.dist_eq, abs_of_nonpos (show
    roundPeakD (N + s + 1) a g θ s - roundPeakDInf a g θ s ≤ 0 by linarith)]
  linarith

/-- `roundK` is independent of the horizon. -/
theorem tendsto_roundK_horizon (g θ : ℝ) :
    Tendsto (fun _ : ℕ => roundK g θ) atTop (nhds (roundK g θ)) :=
  tendsto_const_nhds

/-- `roundBanRho` is independent of the horizon. -/
theorem tendsto_roundBanRho_horizon (a g θ : ℝ) (s : ℕ) :
    Tendsto (fun _ : ℕ => roundBanRho a g θ s) atTop
      (nhds (roundBanRho a g θ s)) :=
  tendsto_const_nhds

/-! ### Infinite profiles and positivity of the limiting normalisations -/

/-- The pointwise infinite-horizon no-ban geometric profile. -/
noncomputable def roundCandVInf (a g θ R : ℝ) (t : ℕ) : ℝ :=
  if t = 0 then R / roundDInf a g θ
  else roundC0 a g θ * (R / roundDInf a g θ) * roundK g θ ^ (t - 1)

/-- The pointwise infinite-horizon profile with fixed initial ban length `s`. -/
noncomputable def roundBanCandVInf (a g θ R : ℝ) (s t : ℕ) : ℝ :=
  if t ≤ s then a ^ (s - t) * (R / roundPeakDInf a g θ s)
  else roundBanRho a g θ s * (R / roundPeakDInf a g θ s) *
    roundK g θ ^ (t - s - 1)

theorem roundDInf_pos {a g θ : ℝ} (ha1 : a < 1) (hg0 : 0 < g) (hg1 : g < 1)
    (hθ : 0 < θ) : 0 < roundDInf a g θ := by
  unfold roundDInf
  have hA : 0 ≤ (1 - a) * roundC0 a g θ :=
    (mul_pos (sub_pos.mpr ha1) (roundC0_pos ha1 hg0)).le
  have hinv : 0 ≤ 1 / (1 - roundK g θ) :=
    (one_div_pos.mpr (sub_pos.mpr (roundK_lt_one hg0 hg1 hθ))).le
  exact add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hA hinv)

theorem one_le_roundDInf {a g θ : ℝ} (ha1 : a < 1) (hg0 : 0 < g) (hg1 : g < 1)
    (hθ : 0 < θ) : 1 ≤ roundDInf a g θ := by
  unfold roundDInf
  have hA : 0 ≤ (1 - a) * roundC0 a g θ :=
    (mul_pos (sub_pos.mpr ha1) (roundC0_pos ha1 hg0)).le
  have hinv : 0 ≤ 1 / (1 - roundK g θ) :=
    (one_div_pos.mpr (sub_pos.mpr (roundK_lt_one hg0 hg1 hθ))).le
  exact le_add_of_nonneg_right (mul_nonneg hA hinv)

theorem roundPeakDInf_pos {a g θ : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hg0 : 0 < g)
    (hg1 : g < 1) (hθ : 0 < θ) (s : ℕ) : 0 < roundPeakDInf a g θ s := by
  unfold roundPeakDInf
  have hA : 0 ≤ (1 - a) * roundBanRho a g θ s :=
    (mul_pos (sub_pos.mpr ha1) (roundBanRho_pos ha0 ha1 hg0 s)).le
  have hinv : 0 ≤ 1 / (1 - roundK g θ) :=
    (one_div_pos.mpr (sub_pos.mpr (roundK_lt_one hg0 hg1 hθ))).le
  exact add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hA hinv)

theorem one_le_roundPeakDInf {a g θ : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hg0 : 0 < g)
    (hg1 : g < 1) (hθ : 0 < θ) (s : ℕ) : 1 ≤ roundPeakDInf a g θ s := by
  unfold roundPeakDInf
  have hA : 0 ≤ (1 - a) * roundBanRho a g θ s :=
    (mul_pos (sub_pos.mpr ha1) (roundBanRho_pos ha0 ha1 hg0 s)).le
  have hinv : 0 ≤ 1 / (1 - roundK g θ) :=
    (one_div_pos.mpr (sub_pos.mpr (roundK_lt_one hg0 hg1 hθ))).le
  exact le_add_of_nonneg_right (mul_nonneg hA hinv)

/-- Every fixed date of the no-ban candidate converges to the infinite profile. -/
theorem tendsto_roundCandV_date {a g θ R : ℝ} (ha1 : a < 1) (hg0 : 0 < g)
    (hg1 : g < 1) (hθ : 0 < θ) (t : ℕ) :
    Tendsto (fun N : ℕ => roundCandV (N + t + 1) a g θ R t) atTop
      (nhds (roundCandVInf a g θ R t)) := by
  have hD := tendsto_roundD_add (a := a) (g := g) (θ := θ) hg0 hg1 hθ t
  have hC : Tendsto (fun N : ℕ => R / roundD (N + t + 1) a g θ) atTop
      (nhds (R / roundDInf a g θ)) :=
    tendsto_const_nhds.div hD (roundDInf_pos ha1 hg0 hg1 hθ).ne'
  unfold roundCandVInf
  by_cases ht : t = 0
  · subst t
    simp only [Nat.add_zero, if_pos rfl]
    apply hC.congr
    intro N
    exact (roundCandV_zero_date (K := N + 1) a g θ R (by omega)).symm
  · rw [if_neg ht]
    have htail := (hC.const_mul (roundC0 a g θ)).mul_const (roundK g θ ^ (t - 1))
    apply htail.congr
    intro N
    exact (roundCandV_of_pos (K := N + t + 1) a g θ R (by omega) ht).symm

/-- Every fixed date of the fixed-ban candidate converges to the infinite profile. -/
theorem tendsto_roundBanCandV_date {a g θ R : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hg0 : 0 < g) (hg1 : g < 1) (hθ : 0 < θ) (s t : ℕ) :
    Tendsto (fun N : ℕ => roundBanCandV (N + s + t + 1) a g θ R s t) atTop
      (nhds (roundBanCandVInf a g θ R s t)) := by
  have hD := tendsto_roundPeakD_add_add (a := a) (g := g) (θ := θ) hg0 hg1 hθ s t
  have hC : Tendsto (fun N : ℕ => R / roundPeakD (N + s + t + 1) a g θ s) atTop
      (nhds (R / roundPeakDInf a g θ s)) :=
    tendsto_const_nhds.div hD (roundPeakDInf_pos ha0 ha1 hg0 hg1 hθ s).ne'
  unfold roundBanCandVInf
  by_cases hts : t ≤ s
  · rw [if_pos hts]
    have hpre : Tendsto
        (fun N : ℕ => a ^ (s - t) * (R / roundPeakD (N + s + t + 1) a g θ s)) atTop
        (nhds (a ^ (s - t) * (R / roundPeakDInf a g θ s))) :=
      tendsto_const_nhds.mul hC
    apply hpre.congr
    intro N
    exact (roundBanCandV_of_ban (K := N + s + t + 1) a g θ R s (by omega) hts).symm
  · rw [if_neg hts]
    have htail := (hC.const_mul (roundBanRho a g θ s)).mul_const
      (roundK g θ ^ (t - s - 1))
    apply htail.congr
    intro N
    exact (roundBanCandV_of_tail (K := N + s + t + 1) a g θ R s (by omega)
      (by omega)).symm

/-! ### Limits of loss and long-term power -/

/-- The limiting no-ban candidate loss, in the same form as
`roundLoss_roundCandV`. -/
noncomputable def roundCandVLossInf (a g θ R : ℝ) : ℝ :=
  (R / roundDInf a g θ) ^ (-θ) * roundDInf a g θ

/-- The limiting loss after one initial dormant date. -/
noncomputable def roundHoldCandVLossInf (a g θ R : ℝ) : ℝ :=
  (a * (R / roundDInf a g θ)) ^ (-θ) + g * roundCandVLossInf a g θ R

/-- The limiting loss with fixed initial ban length `s`. -/
noncomputable def roundBanCandVLossInf (a g θ R : ℝ) (s : ℕ) : ℝ :=
  (R / roundPeakDInf a g θ s) ^ (-θ) *
    ((a ^ s) ^ (-θ) * geomSum (g * a ^ θ) (s + 1) +
      g ^ (s + 1) * (roundBanRho a g θ s) ^ (-θ) * (1 / (1 - roundK g θ)))

theorem roundCandVLossInf_pos {a g θ R : ℝ} (ha1 : a < 1) (hg0 : 0 < g)
    (hg1 : g < 1) (hθ : 0 < θ) (hR : 0 < R) : 0 < roundCandVLossInf a g θ R := by
  unfold roundCandVLossInf
  have hD := roundDInf_pos (a := a) (g := g) (θ := θ) ha1 hg0 hg1 hθ
  exact mul_pos (Real.rpow_pos_of_pos (div_pos hR hD) _) hD

theorem roundHoldCandVLossInf_pos {a g θ R : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hg0 : 0 < g) (hg1 : g < 1) (hθ : 0 < θ) (hR : 0 < R) :
    0 < roundHoldCandVLossInf a g θ R := by
  unfold roundHoldCandVLossInf
  have hD := roundDInf_pos (a := a) (g := g) (θ := θ) ha1 hg0 hg1 hθ
  exact add_pos (Real.rpow_pos_of_pos (mul_pos ha0 (div_pos hR hD)) _)
    (mul_pos hg0 (roundCandVLossInf_pos ha1 hg0 hg1 hθ hR))

/-- A positive-ratio geometric sum with positive length is positive. -/
theorem geomSum_pos_of_pos {r : ℝ} (hr : 0 < r) {N : ℕ} (hN : 0 < N) :
    0 < geomSum r N := by
  obtain ⟨M, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hN)
  rw [geomSum_succ_eq]
  have hnon : 0 ≤ r * geomSum r M := mul_nonneg hr.le (geomSum_nonneg hr.le M)
  linarith

theorem roundBanCandVLossInf_pos {a g θ R : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hg0 : 0 < g) (hg1 : g < 1) (hθ : 0 < θ) (hR : 0 < R) (s : ℕ) :
    0 < roundBanCandVLossInf a g θ R s := by
  unfold roundBanCandVLossInf
  have hD := roundPeakDInf_pos (a := a) (g := g) (θ := θ) ha0 ha1 hg0 hg1 hθ s
  apply mul_pos (Real.rpow_pos_of_pos (div_pos hR hD) _)
  apply add_pos
  · exact mul_pos (Real.rpow_pos_of_pos (pow_pos ha0 s) _)
      (geomSum_pos_of_pos (mul_pos hg0 (Real.rpow_pos_of_pos ha0 θ)) (Nat.succ_pos s))
  · have hρ := roundBanRho_pos (a := a) (g := g) (θ := θ) ha0 ha1 hg0 s
    have hinv : 0 < 1 / (1 - roundK g θ) :=
      one_div_pos.mpr (sub_pos.mpr (roundK_lt_one hg0 hg1 hθ))
    exact mul_pos (mul_pos (pow_pos hg0 (s + 1)) (Real.rpow_pos_of_pos hρ _)) hinv

/-- The no-ban candidate loss converges to its explicit infinite-horizon value. -/
theorem tendsto_roundLoss_roundCandV_succ {a g θ R : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hg0 : 0 < g) (hg1 : g < 1) (hθ : 0 < θ) (hR : 0 < R) :
    Tendsto (fun N : ℕ => roundLoss g θ (N + 1) (roundCandV (N + 1) a g θ R)) atTop
      (nhds (roundCandVLossInf a g θ R)) := by
  have hD := tendsto_roundD_succ (a := a) (g := g) (θ := θ) hg0 hg1 hθ
  have hDinf := roundDInf_pos (a := a) (g := g) (θ := θ) ha1 hg0 hg1 hθ
  have hC : Tendsto (fun N : ℕ => R / roundD (N + 1) a g θ) atTop
      (nhds (R / roundDInf a g θ)) := tendsto_const_nhds.div hD hDinf.ne'
  have hCinf : R / roundDInf a g θ ≠ 0 := div_ne_zero hR.ne' hDinf.ne'
  have hpow : Tendsto (fun N : ℕ => (R / roundD (N + 1) a g θ) ^ (-θ)) atTop
      (nhds ((R / roundDInf a g θ) ^ (-θ))) := hC.rpow_const (Or.inl hCinf)
  unfold roundCandVLossInf
  apply (hpow.mul hD).congr
  intro N
  exact (roundLoss_roundCandV (K := N + 1) ha0 ha1 hg0 hθ hR (by omega)).symm

/-- The no-ban long-term power converges to the explicit logarithmic limit. -/
theorem tendsto_roundL_roundCandV_succ {a g θ R : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hg0 : 0 < g) (hg1 : g < 1) (hθ : 0 < θ) (hR : 0 < R) :
    Tendsto (fun N : ℕ => roundL g θ (N + 1) (roundCandV (N + 1) a g θ R)) atTop
      (nhds (θ * Real.logb 2 R - (θ + 1) * Real.logb 2 (roundDInf a g θ))) := by
  have hlog : Tendsto (fun N : ℕ => Real.logb 2 (roundD (N + 1) a g θ)) atTop
      (nhds (Real.logb 2 (roundDInf a g θ))) :=
    (tendsto_roundD_succ (a := a) (g := g) (θ := θ) hg0 hg1 hθ).logb
      (roundDInf_pos ha1 hg0 hg1 hθ).ne'
  have hconst : Tendsto (fun _ : ℕ => θ * Real.logb 2 R) atTop
      (nhds (θ * Real.logb 2 R)) := tendsto_const_nhds
  apply (hconst.sub (hlog.const_mul (θ + 1))).congr
  intro N
  exact (roundL_roundCandV (K := N + 1) ha0 ha1 hg0 hθ hR (by omega)).symm

/-- The same no-ban power limit written as minus the log of the limiting loss. -/
theorem tendsto_roundL_roundCandV_succ_neg_logb {a g θ R : ℝ} (ha0 : 0 < a)
    (ha1 : a < 1) (hg0 : 0 < g) (hg1 : g < 1) (hθ : 0 < θ) (hR : 0 < R) :
    Tendsto (fun N : ℕ => roundL g θ (N + 1) (roundCandV (N + 1) a g θ R)) atTop
      (nhds (-Real.logb 2 (roundCandVLossInf a g θ R))) := by
  have hlog := (tendsto_roundLoss_roundCandV_succ (a := a) (g := g) (θ := θ) (R := R)
    ha0 ha1 hg0 hg1 hθ hR).logb (b := 2) (roundCandVLossInf_pos ha1 hg0 hg1 hθ hR).ne'
  apply hlog.neg.congr
  intro N
  rfl

/-- The hold-first loss converges, with one dormant date followed by the
no-ban infinite-horizon loss. -/
theorem tendsto_roundLoss_roundHoldCandV_succ {a g θ R : ℝ} (ha0 : 0 < a)
    (ha1 : a < 1) (hg0 : 0 < g) (hg1 : g < 1) (hθ : 0 < θ) (hR : 0 < R) :
    Tendsto (fun N : ℕ => roundLoss g θ (N + 2) (roundHoldCandV (N + 2) a g θ R)) atTop
      (nhds (roundHoldCandVLossInf a g θ R)) := by
  have hD := tendsto_roundD_succ (a := a) (g := g) (θ := θ) hg0 hg1 hθ
  have hDinf := roundDInf_pos (a := a) (g := g) (θ := θ) ha1 hg0 hg1 hθ
  have hC : Tendsto (fun N : ℕ => R / roundD (N + 1) a g θ) atTop
      (nhds (R / roundDInf a g θ)) := tendsto_const_nhds.div hD hDinf.ne'
  have haCinf : a * (R / roundDInf a g θ) ≠ 0 :=
    mul_ne_zero ha0.ne' (div_ne_zero hR.ne' hDinf.ne')
  have hpow : Tendsto (fun N : ℕ => (a * (R / roundD (N + 1) a g θ)) ^ (-θ)) atTop
      (nhds ((a * (R / roundDInf a g θ)) ^ (-θ))) :=
    (hC.const_mul a).rpow_const (Or.inl haCinf)
  have hloss := tendsto_roundLoss_roundCandV_succ (a := a) (g := g) (θ := θ) (R := R)
    ha0 ha1 hg0 hg1 hθ hR
  unfold roundHoldCandVLossInf
  apply (hpow.add (hloss.const_mul g)).congr
  intro N
  symm
  rw [show N + 2 = (N + 1) + 1 by omega, roundLoss_roundHoldCandV_succ,
    roundCandV_zero_date a g θ R (by omega)]

/-- The hold-first long-term power converges to minus the log of its limiting loss. -/
theorem tendsto_roundL_roundHoldCandV_succ {a g θ R : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hg0 : 0 < g) (hg1 : g < 1) (hθ : 0 < θ) (hR : 0 < R) :
    Tendsto (fun N : ℕ => roundL g θ (N + 2) (roundHoldCandV (N + 2) a g θ R)) atTop
      (nhds (-Real.logb 2 (roundHoldCandVLossInf a g θ R))) := by
  have hlog := (tendsto_roundLoss_roundHoldCandV_succ (a := a) (g := g) (θ := θ) (R := R)
    ha0 ha1 hg0 hg1 hθ hR).logb (b := 2)
    (roundHoldCandVLossInf_pos ha0 ha1 hg0 hg1 hθ hR).ne'
  apply hlog.neg.congr
  intro N
  rfl

/-- The fixed-ban candidate loss converges; the prefix sum is fixed and only
the tail geometric sum grows with the horizon. -/
theorem tendsto_roundLoss_roundBanCandV_add_ban {a g θ R : ℝ} (ha0 : 0 < a)
    (ha1 : a < 1) (hg0 : 0 < g) (hg1 : g < 1) (hθ : 0 < θ) (hR : 0 < R) (s : ℕ) :
    Tendsto (fun N : ℕ =>
      roundLoss g θ (N + s + 1) (roundBanCandV (N + s + 1) a g θ R s)) atTop
      (nhds (roundBanCandVLossInf a g θ R s)) := by
  have hD := tendsto_roundPeakD_add_ban (a := a) (g := g) (θ := θ) hg0 hg1 hθ s
  have hDinf := roundPeakDInf_pos (a := a) (g := g) (θ := θ) ha0 ha1 hg0 hg1 hθ s
  have hC : Tendsto (fun N : ℕ => R / roundPeakD (N + s + 1) a g θ s) atTop
      (nhds (R / roundPeakDInf a g θ s)) := tendsto_const_nhds.div hD hDinf.ne'
  have hCinf : R / roundPeakDInf a g θ s ≠ 0 := div_ne_zero hR.ne' hDinf.ne'
  have hpow : Tendsto (fun N : ℕ => (R / roundPeakD (N + s + 1) a g θ s) ^ (-θ)) atTop
      (nhds ((R / roundPeakDInf a g θ s) ^ (-θ))) := hC.rpow_const (Or.inl hCinf)
  have hgeom := geomSum_tendsto_inv (r := roundK g θ) (roundK_pos hg0).le
    (roundK_lt_one hg0 hg1 hθ)
  have htail := hgeom.const_mul (g ^ (s + 1) * (roundBanRho a g θ s) ^ (-θ))
  have hpre : Tendsto (fun _ : ℕ => (a ^ s) ^ (-θ) * geomSum (g * a ^ θ) (s + 1)) atTop
      (nhds ((a ^ s) ^ (-θ) * geomSum (g * a ^ θ) (s + 1))) := tendsto_const_nhds
  unfold roundBanCandVLossInf
  apply (hpow.mul (hpre.add htail)).congr
  intro N
  symm
  rw [roundLoss_roundBanCandV (K := N + s + 1) (s := s) ha0 ha1 hg0 hθ hR (by omega)]
  rw [show N + s + 1 - s - 1 = N by omega]

/-- The fixed-ban long-term power converges to minus the log of its limiting loss. -/
theorem tendsto_roundL_roundBanCandV_add_ban {a g θ R : ℝ} (ha0 : 0 < a)
    (ha1 : a < 1) (hg0 : 0 < g) (hg1 : g < 1) (hθ : 0 < θ) (hR : 0 < R) (s : ℕ) :
    Tendsto (fun N : ℕ =>
      roundL g θ (N + s + 1) (roundBanCandV (N + s + 1) a g θ R s)) atTop
      (nhds (-Real.logb 2 (roundBanCandVLossInf a g θ R s))) := by
  have hlog := (tendsto_roundLoss_roundBanCandV_add_ban (a := a) (g := g) (θ := θ)
    (R := R) ha0 ha1 hg0 hg1 hθ hR s).logb (b := 2)
      (roundBanCandVLossInf_pos ha0 ha1 hg0 hg1 hθ hR s).ne'
  apply hlog.neg.congr
  intro N
  rfl

end TwoRates

end SafeAgents
