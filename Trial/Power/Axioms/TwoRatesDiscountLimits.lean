import Trial.Power.Axioms.TwoRatesBanPlan

/-!
# Boundary limits of the two-rates round discount parameter

The geometric ratio is `roundK g θ = g ^ (1 / (θ + 1))`.  We first prove the
one-sided limits in the existing discount parameter `g`; the final section
restates them in the ratio parameter `k`, using `g = k ^ (θ + 1)`.
-/

namespace SafeAgents

namespace TwoRates

open Finset Filter Set
open scoped Topology

/-- The exponent used by all the round ratios is positive. -/
theorem roundDiscount_exponent_pos {θ : ℝ} (hθ : 0 < θ) : 0 < 1 / (θ + 1) := by
  positivity

/-- The identity tends to zero along the positive right neighbourhood. -/
theorem tendsto_id_zero_right :
    Tendsto (fun x : ℝ => x) (nhdsWithin 0 (Ioi 0)) (nhds 0) :=
  continuousAt_id.tendsto.mono_left nhdsWithin_le_nhds

/-- The identity tends to one along the left neighbourhood. -/
theorem tendsto_id_one_left :
    Tendsto (fun x : ℝ => x) (nhdsWithin 1 (Iio 1)) (nhds 1) :=
  continuousAt_id.tendsto.mono_left nhdsWithin_le_nhds

/-- A fixed finite geometric sum is continuous in its ratio. -/
theorem continuousAt_geomSum (x : ℝ) (N : ℕ) :
    ContinuousAt (fun r : ℝ => geomSum r N) x := by
  unfold geomSum
  fun_prop

/-- The value of a finite geometric sum at ratio zero. -/
theorem geomSum_at_zero (N : ℕ) : geomSum 0 N = if N = 0 then 0 else 1 := by
  cases N with
  | zero => simp [geomSum]
  | succ N => rw [geomSum_succ_eq]; simp

/-- The value of a finite geometric sum at ratio one. -/
theorem geomSum_at_one (N : ℕ) : geomSum 1 N = N := by
  induction N with
  | zero => simp [geomSum]
  | succ N ih => rw [geomSum_succ, ih]; simp

/-- A fixed finite geometric sum has an explicit right limit at ratio zero. -/
theorem tendsto_geomSum_zero (N : ℕ) :
    Tendsto (fun r : ℝ => geomSum r N) (nhdsWithin 0 (Ioi 0))
      (nhds (if N = 0 then 0 else 1)) := by
  rw [← geomSum_at_zero N]
  exact (continuousAt_geomSum 0 N).tendsto.mono_left nhdsWithin_le_nhds

/-- A fixed finite geometric sum tends to its length at ratio one. -/
theorem tendsto_geomSum_one (N : ℕ) :
    Tendsto (fun r : ℝ => geomSum r N) (nhdsWithin 1 (Iio 1)) (nhds N) := by
  rw [← geomSum_at_one N]
  exact (continuousAt_geomSum 1 N).tendsto.mono_left nhdsWithin_le_nhds

/-- The geometric round ratio tends to zero as the discount tends to zero. -/
theorem tendsto_roundK_zero {θ : ℝ} (hθ : 0 < θ) :
    Tendsto (fun g : ℝ => roundK g θ) (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
  have h := tendsto_id_zero_right.rpow_const_nhds_zero (roundDiscount_exponent_pos hθ)
  simpa only [roundK, Real.zero_rpow (roundDiscount_exponent_pos hθ).ne'] using h

/-- The geometric round ratio tends to one as the discount tends to one. -/
theorem tendsto_roundK_one (θ : ℝ) :
    Tendsto (fun g : ℝ => roundK g θ) (nhdsWithin 1 (Iio 1)) (nhds 1) := by
  have h := tendsto_id_one_left.rpow_const (p := 1 / (θ + 1)) (Or.inl one_ne_zero)
  simpa only [roundK, Real.one_rpow] using h

/-- The first no-ban ratio tends to zero at zero discount. -/
theorem tendsto_roundC0_zero {a θ : ℝ} (hθ : 0 < θ) :
    Tendsto (fun g : ℝ => roundC0 a g θ) (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
  have hbase : Tendsto (fun g : ℝ => g / (1 - a)) (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
    simpa using tendsto_id_zero_right.div_const (1 - a)
  have h := hbase.rpow_const_nhds_zero (roundDiscount_exponent_pos hθ)
  simpa only [roundC0, Real.zero_rpow (roundDiscount_exponent_pos hθ).ne'] using h

/-- The first no-ban ratio is continuous at unit discount. -/
theorem tendsto_roundC0_one (a θ : ℝ) (hθ : 0 < θ) :
    Tendsto (fun g : ℝ => roundC0 a g θ) (nhdsWithin 1 (Iio 1))
      (nhds (roundC0 a 1 θ)) := by
  have hbase : Tendsto (fun g : ℝ => g / (1 - a)) (nhdsWithin 1 (Iio 1))
      (nhds (1 / (1 - a))) := tendsto_id_one_left.div_const (1 - a)
  have h := hbase.rpow_const (p := 1 / (θ + 1))
    (Or.inr (roundDiscount_exponent_pos hθ).le)
  simpa only [roundC0] using h

/-- The ban convolution ratio tends to zero at zero discount. -/
theorem tendsto_roundPeakB_zero (a θ : ℝ) :
    Tendsto (fun g : ℝ => roundPeakB a g θ) (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
  have h := tendsto_id_zero_right.mul_const (a ^ (θ + 1))
  simpa only [roundPeakB, zero_mul] using h

/-- The ban convolution ratio is continuous at unit discount. -/
theorem tendsto_roundPeakB_one (a θ : ℝ) :
    Tendsto (fun g : ℝ => roundPeakB a g θ) (nhdsWithin 1 (Iio 1))
      (nhds (roundPeakB a 1 θ)) := by
  have h := tendsto_id_one_left.mul_const (a ^ (θ + 1))
  simpa only [roundPeakB] using h

/-- A fixed ban convolution is continuous in a linearly varying second argument. -/
theorem continuousAt_roundPeakH_linear (a b x : ℝ) (s : ℕ) :
    ContinuousAt (fun g : ℝ => roundPeakH a (g * b) s) x := by
  unfold roundPeakH
  fun_prop

/-- At zero discount the ban convolution reduces to its first term `a ^ s`. -/
theorem tendsto_roundPeakH_zero {a : ℝ} (θ : ℝ) (s : ℕ) :
    Tendsto (fun g : ℝ => roundPeakH a (roundPeakB a g θ) s)
      (nhdsWithin 0 (Ioi 0)) (nhds (a ^ s)) := by
  have hcont : ContinuousAt (fun g : ℝ => roundPeakH a (roundPeakB a g θ) s) 0 := by
    simpa only [roundPeakB] using continuousAt_roundPeakH_linear a (a ^ (θ + 1)) 0 s
  have h := hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  have hzero : roundPeakH a (roundPeakB a 0 θ) s = a ^ s := by
    simp only [roundPeakB, zero_mul]
    unfold roundPeakH
    rw [Finset.sum_eq_single 0]
    · simp
    · intro j hj hj0
      have hjpos : 0 < j := Nat.pos_of_ne_zero hj0
      simp [Nat.ne_of_gt hjpos]
    · simp
  rwa [hzero] at h

/-- The ban convolution is continuous at unit discount. -/
theorem tendsto_roundPeakH_one (a θ : ℝ) (s : ℕ) :
    Tendsto (fun g : ℝ => roundPeakH a (roundPeakB a g θ) s)
      (nhdsWithin 1 (Iio 1)) (nhds (roundPeakH a (roundPeakB a 1 θ) s)) := by
  have hcont : ContinuousAt (fun g : ℝ => roundPeakH a (roundPeakB a g θ) s) 1 := by
    simpa only [roundPeakB] using continuousAt_roundPeakH_linear a (a ^ (θ + 1)) 1 s
  exact hcont.tendsto.mono_left nhdsWithin_le_nhds

/-- A geometric sum whose ratio is `roundK` has an explicit zero-discount limit. -/
theorem tendsto_geomSum_roundK_zero {θ : ℝ} (hθ : 0 < θ) (N : ℕ) :
    Tendsto (fun g : ℝ => geomSum (roundK g θ) N) (nhdsWithin 0 (Ioi 0))
      (nhds (if N = 0 then 0 else 1)) := by
  have h := (continuousAt_geomSum 0 N).tendsto.comp (tendsto_roundK_zero hθ)
  simpa only [Function.comp_def, geomSum_at_zero] using h

/-- A geometric sum whose ratio is `roundK` tends to its length at unit discount. -/
theorem tendsto_geomSum_roundK_one (θ : ℝ) (N : ℕ) :
    Tendsto (fun g : ℝ => geomSum (roundK g θ) N) (nhdsWithin 1 (Iio 1)) (nhds N) := by
  have h := (continuousAt_geomSum 1 N).tendsto.comp (tendsto_roundK_one θ)
  simpa only [Function.comp_def, geomSum_at_one] using h

/-- The no-ban stock normalisation tends to one at zero discount. -/
theorem tendsto_roundD_zero {a θ : ℝ} (hθ : 0 < θ) (K : ℕ) :
    Tendsto (fun g : ℝ => roundD K a g θ) (nhdsWithin 0 (Ioi 0)) (nhds 1) := by
  have hprod := (tendsto_roundC0_zero (a := a) hθ).mul
    (tendsto_geomSum_roundK_zero hθ (K - 1))
  have h := (hprod.const_mul (1 - a)).const_add 1
  simpa only [roundD, zero_mul, mul_zero, add_zero, mul_assoc] using h

/-- The no-ban stock normalisation has an explicit finite limit at unit discount. -/
theorem tendsto_roundD_one {a θ : ℝ} (hθ : 0 < θ) (K : ℕ) :
    Tendsto (fun g : ℝ => roundD K a g θ) (nhdsWithin 1 (Iio 1))
      (nhds (1 + (1 - a) * roundC0 a 1 θ * ((K - 1 : ℕ) : ℝ))) := by
  have hprod := (tendsto_roundC0_one a θ hθ).mul
    (tendsto_geomSum_roundK_one θ (K - 1))
  have h := (hprod.const_mul (1 - a)).const_add 1
  simpa only [roundD, mul_assoc] using h

/-- The first tail ratio after a fixed initial ban tends to zero at zero discount. -/
theorem tendsto_roundBanRho_zero {a θ : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hθ : 0 < θ) (s : ℕ) :
    Tendsto (fun g : ℝ => roundBanRho a g θ s) (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
  have hB := tendsto_roundPeakB_zero a θ
  have hH := tendsto_roundPeakH_zero (a := a) θ s
  have hnum : Tendsto (fun g : ℝ => g * (roundPeakB a g θ) ^ s)
      (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
    simpa using tendsto_id_zero_right.mul (hB.pow s)
  have hden : Tendsto (fun g : ℝ => (1 - a) * roundPeakH a (roundPeakB a g θ) s)
      (nhdsWithin 0 (Ioi 0)) (nhds ((1 - a) * a ^ s)) :=
    tendsto_const_nhds.mul hH
  have hne : (1 - a) * a ^ s ≠ 0 := by positivity
  have hbase : Tendsto
      (fun g : ℝ => g * (roundPeakB a g θ) ^ s /
        ((1 - a) * roundPeakH a (roundPeakB a g θ) s))
      (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
    have hdiv := hnum.div hden hne
    rw [zero_div] at hdiv
    exact hdiv
  have h := hbase.rpow_const_nhds_zero (roundDiscount_exponent_pos hθ)
  simpa only [roundBanRho, Real.zero_rpow (roundDiscount_exponent_pos hθ).ne'] using h

/-- The first tail ratio after a fixed initial ban is continuous at unit discount. -/
theorem tendsto_roundBanRho_one {a θ : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hθ : 0 < θ) (s : ℕ) :
    Tendsto (fun g : ℝ => roundBanRho a g θ s) (nhdsWithin 1 (Iio 1))
      (nhds (roundBanRho a 1 θ s)) := by
  have hB := tendsto_roundPeakB_one a θ
  have hH := tendsto_roundPeakH_one a θ s
  have hnum : Tendsto (fun g : ℝ => g * (roundPeakB a g θ) ^ s)
      (nhdsWithin 1 (Iio 1)) (nhds (1 * (roundPeakB a 1 θ) ^ s)) :=
    tendsto_id_one_left.mul (hB.pow s)
  have hden : Tendsto (fun g : ℝ => (1 - a) * roundPeakH a (roundPeakB a g θ) s)
      (nhdsWithin 1 (Iio 1))
      (nhds ((1 - a) * roundPeakH a (roundPeakB a 1 θ) s)) :=
    tendsto_const_nhds.mul hH
  have hBpos : 0 < roundPeakB a 1 θ := roundPeakB_pos ha0 zero_lt_one
  have hHpos : 0 < roundPeakH a (roundPeakB a 1 θ) s := roundPeakH_pos ha0 hBpos s
  have hne : (1 - a) * roundPeakH a (roundPeakB a 1 θ) s ≠ 0 :=
    (mul_pos (sub_pos.mpr ha1) hHpos).ne'
  have hbase := hnum.div hden hne
  have h := hbase.rpow_const (p := 1 / (θ + 1))
    (Or.inr (roundDiscount_exponent_pos hθ).le)
  simpa only [roundBanRho, Pi.div_apply] using h

/-- The fixed-ban stock normalisation tends to one at zero discount. -/
theorem tendsto_roundPeakD_zero {a θ : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hθ : 0 < θ) (K s : ℕ) :
    Tendsto (fun g : ℝ => roundPeakD K a g θ s) (nhdsWithin 0 (Ioi 0)) (nhds 1) := by
  have hprod := (tendsto_roundBanRho_zero ha0 ha1 hθ s).mul
    (tendsto_geomSum_roundK_zero hθ (K - s - 1))
  have h := (hprod.const_mul (1 - a)).const_add 1
  simpa only [roundPeakD, zero_mul, mul_zero, add_zero, mul_assoc] using h

/-- The fixed-ban stock normalisation has an explicit finite limit at unit discount. -/
theorem tendsto_roundPeakD_one {a θ : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hθ : 0 < θ) (K s : ℕ) :
    Tendsto (fun g : ℝ => roundPeakD K a g θ s) (nhdsWithin 1 (Iio 1))
      (nhds (1 + (1 - a) * roundBanRho a 1 θ s * ((K - s - 1 : ℕ) : ℝ))) := by
  have hprod := (tendsto_roundBanRho_one ha0 ha1 hθ s).mul
    (tendsto_geomSum_roundK_one θ (K - s - 1))
  have h := (hprod.const_mul (1 - a)).const_add 1
  simpa only [roundPeakD, mul_assoc] using h

end TwoRates

end SafeAgents
