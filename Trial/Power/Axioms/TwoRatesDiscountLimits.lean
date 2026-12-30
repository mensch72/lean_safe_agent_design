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

/-- The geometric round ratio at unit discount. -/
theorem roundK_at_one (θ : ℝ) : roundK 1 θ = 1 := by
  simp [roundK]

/-- The no-ban normalisation at unit discount, with its geometric sum evaluated. -/
theorem roundD_at_one (K : ℕ) (a θ : ℝ) :
    roundD K a 1 θ = 1 + (1 - a) * roundC0 a 1 θ * ((K - 1 : ℕ) : ℝ) := by
  unfold roundD
  rw [roundK_at_one, geomSum_at_one]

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
      (nhds (roundD K a 1 θ)) := by
  rw [roundD_at_one]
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
    convert hnum.div hden hne using 1; simp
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
  unfold roundBanRho
  convert h using 1

/-- The fixed-ban normalisation at unit discount, with its geometric sum evaluated. -/
theorem roundPeakD_at_one (K s : ℕ) (a θ : ℝ) :
    roundPeakD K a 1 θ s =
      1 + (1 - a) * roundBanRho a 1 θ s * ((K - s - 1 : ℕ) : ℝ) := by
  unfold roundPeakD
  rw [roundK_at_one, geomSum_at_one]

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
      (nhds (roundPeakD K a 1 θ s)) := by
  rw [roundPeakD_at_one]
  have hprod := (tendsto_roundBanRho_one ha0 ha1 hθ s).mul
    (tendsto_geomSum_roundK_one θ (K - s - 1))
  have h := (hprod.const_mul (1 - a)).const_add 1
  simpa only [roundPeakD, mul_assoc] using h

/-- The unit-discount no-ban normalisation is positive. -/
theorem roundD_one_pos {a θ : ℝ} (ha1 : a < 1) (hθ : 0 < θ) (K : ℕ) :
    0 < roundD K a 1 θ := by
  rw [roundD_at_one]
  have hc : 0 < roundC0 a 1 θ := roundC0_pos ha1 zero_lt_one
  have hN : 0 ≤ ((K - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  positivity

/-- The unit-discount fixed-ban normalisation is positive. -/
theorem roundPeakD_one_pos {a θ : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hθ : 0 < θ) (K s : ℕ) : 0 < roundPeakD K a 1 θ s := by
  rw [roundPeakD_at_one]
  have hρ : 0 < roundBanRho a 1 θ s := roundBanRho_pos ha0 ha1 zero_lt_one s
  have hN : 0 ≤ ((K - s - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  positivity

/-- At zero discount the no-ban candidate concentrates its date-zero count at `R`
and all its other counts at zero. -/
theorem tendsto_roundCandV_zero {a θ R : ℝ} (hθ : 0 < θ) (K t : ℕ) :
    Tendsto (fun g : ℝ => roundCandV K a g θ R t) (nhdsWithin 0 (Ioi 0))
      (nhds (if t < K ∧ t = 0 then R else 0)) := by
  have hC : Tendsto (fun g : ℝ => R / roundD K a g θ) (nhdsWithin 0 (Ioi 0))
      (nhds (R / 1)) :=
    tendsto_const_nhds.div (tendsto_roundD_zero hθ K) one_ne_zero
  by_cases htK : t < K
  · by_cases ht0 : t = 0
    · subst t
      simpa [roundCandV, htK] using hC
    · have h := ((tendsto_roundC0_zero (a := a) hθ).mul hC).mul
        ((tendsto_roundK_zero hθ).pow (t - 1))
      simpa [roundCandV, htK, ht0] using h
  · simp [roundCandV, htK]

/-- At unit discount the no-ban candidate converges date by date to the profile
obtained by evaluating every ratio and normalisation at `g = 1`. -/
theorem tendsto_roundCandV_one {a θ R : ℝ} (ha1 : a < 1) (hθ : 0 < θ) (K t : ℕ) :
    Tendsto (fun g : ℝ => roundCandV K a g θ R t) (nhdsWithin 1 (Iio 1))
      (nhds (if t < K then
        if t = 0 then R / roundD K a 1 θ
        else roundC0 a 1 θ * (R / roundD K a 1 θ)
      else 0)) := by
  have hC : Tendsto (fun g : ℝ => R / roundD K a g θ) (nhdsWithin 1 (Iio 1))
      (nhds (R / roundD K a 1 θ)) :=
    tendsto_const_nhds.div (tendsto_roundD_one hθ K) (roundD_one_pos ha1 hθ K).ne'
  by_cases htK : t < K
  · by_cases ht0 : t = 0
    · subst t
      simpa [roundCandV, htK] using hC
    · have hpow : Tendsto (fun g : ℝ => roundK g θ ^ (t - 1))
          (nhdsWithin 1 (Iio 1)) (nhds 1) := by
        simpa using (tendsto_roundK_one θ).pow (t - 1)
      have h := ((tendsto_roundC0_one a θ hθ).mul hC).mul hpow
      simpa [roundCandV, htK, ht0] using h
  · simp [roundCandV, htK]

/-- At zero discount the fixed-ban candidate converges on its ban prefix to
`a ^ (s - t) * R`, and to zero on its tail and outside the horizon. -/
theorem tendsto_roundBanCandV_zero {a θ R : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hθ : 0 < θ) (K s t : ℕ) :
    Tendsto (fun g : ℝ => roundBanCandV K a g θ R s t) (nhdsWithin 0 (Ioi 0))
      (nhds (if t < K then if t ≤ s then a ^ (s - t) * R else 0 else 0)) := by
  have hC : Tendsto (fun g : ℝ => R / roundPeakD K a g θ s) (nhdsWithin 0 (Ioi 0))
      (nhds (R / 1)) :=
    tendsto_const_nhds.div (tendsto_roundPeakD_zero ha0 ha1 hθ K s) one_ne_zero
  by_cases htK : t < K
  · by_cases hts : t ≤ s
    · have h := hC.const_mul (a ^ (s - t))
      simpa [roundBanCandV, htK, hts] using h
    · have h := ((tendsto_roundBanRho_zero ha0 ha1 hθ s).mul hC).mul
        ((tendsto_roundK_zero hθ).pow (t - s - 1))
      simpa [roundBanCandV, htK, hts] using h
  · simp [roundBanCandV, htK]

/-- At unit discount the fixed-ban candidate converges date by date to the profile
obtained by evaluating every ratio and normalisation at `g = 1`. -/
theorem tendsto_roundBanCandV_one {a θ R : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hθ : 0 < θ) (K s t : ℕ) :
    Tendsto (fun g : ℝ => roundBanCandV K a g θ R s t) (nhdsWithin 1 (Iio 1))
      (nhds (if t < K then
        if t ≤ s then a ^ (s - t) * (R / roundPeakD K a 1 θ s)
        else roundBanRho a 1 θ s * (R / roundPeakD K a 1 θ s)
      else 0)) := by
  have hC : Tendsto (fun g : ℝ => R / roundPeakD K a g θ s) (nhdsWithin 1 (Iio 1))
      (nhds (R / roundPeakD K a 1 θ s)) :=
    tendsto_const_nhds.div (tendsto_roundPeakD_one ha0 ha1 hθ K s)
      (roundPeakD_one_pos ha0 ha1 hθ K s).ne'
  by_cases htK : t < K
  · by_cases hts : t ≤ s
    · have h := hC.const_mul (a ^ (s - t))
      simpa [roundBanCandV, htK, hts] using h
    · have hpow : Tendsto (fun g : ℝ => roundK g θ ^ (t - s - 1))
          (nhdsWithin 1 (Iio 1)) (nhds 1) := by
        simpa using (tendsto_roundK_one θ).pow (t - s - 1)
      have h := ((tendsto_roundBanRho_one ha0 ha1 hθ s).mul hC).mul hpow
      simpa [roundBanCandV, htK, hts] using h
  · simp [roundBanCandV, htK]

end TwoRates

end SafeAgents
