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

end TwoRates

end SafeAgents
