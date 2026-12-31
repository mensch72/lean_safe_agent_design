import Trial.Power.Axioms.TwoRatesSharpTruncation

/-!
# A uniform truncation bound on a compact strict-ban box

On `a ∈ [3 / 4, 4 / 5]`, with `g = 1 / 2`, `θ = 1` and `R = 1`,
the first negative crossing is always index one.  Thus these parameters
are outside the no-ban regime, but have one common explicit ban length.
-/

namespace SafeAgents.TwoRates.UniformBanBox

/-- The geometric ratio has square `1 / 2` on this slice. -/
theorem roundK_mul_self :
    roundK (1 / 2 : ℝ) 1 * roundK (1 / 2 : ℝ) 1 = 1 / 2 := by
  have h := roundK_pow (g := (1 / 2 : ℝ)) (θ := 1) (by norm_num) (by norm_num)
  norm_num [Real.rpow_two, pow_two] at h ⊢
  exact h

/-- The geometric ratio lies between `1 / 2` and `3 / 4`. -/
theorem roundK_bounds :
    1 / 2 ≤ roundK (1 / 2 : ℝ) 1 ∧ roundK (1 / 2 : ℝ) 1 ≤ 3 / 4 := by
  have hk0 : 0 ≤ roundK (1 / 2 : ℝ) 1 := (roundK_pos (by norm_num)).le
  constructor
  · apply (sq_le_sq₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) hk0).1
    rw [pow_two, pow_two, roundK_mul_self]
    norm_num
  · apply (sq_le_sq₀ hk0 (by norm_num : (0 : ℝ) ≤ 3 / 4)).1
    rw [pow_two, pow_two, roundK_mul_self]
    norm_num

/-- The peak base at `θ = 1`, `g = 1 / 2`. -/
theorem roundPeakB_eq {a : ℝ} :
    roundPeakB a (1 / 2 : ℝ) 1 = a ^ 2 / 2 := by
  unfold roundPeakB
  norm_num [Real.rpow_two, pow_two] <;> ring

/-- The length-one peak convolution at `θ = 1`, `g = 1 / 2`. -/
theorem roundPeakH_one_eq {a : ℝ} :
    roundPeakH a (roundPeakB a (1 / 2 : ℝ) 1) 1 = a + a ^ 2 / 2 := by
  norm_num [roundPeakH, Finset.sum_range_succ, roundPeakB_eq] <;> ring

/-- The square of the first tail ratio after a one-date ban. -/
theorem roundBanRho_one_mul_self {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    roundBanRho a (1 / 2 : ℝ) 1 1 * roundBanRho a (1 / 2 : ℝ) 1 1 =
      a / (2 * (1 - a) * (2 + a)) := by
  have h := roundBanRho_pow (a := a) (g := (1 / 2 : ℝ)) (θ := 1)
    ha0 ha1 (by norm_num) (by norm_num) 1
  rw [roundPeakH_one_eq, roundPeakB_eq] at h
  norm_num [Real.rpow_two, pow_two] at h ⊢
  field_simp [ha0.ne', (sub_pos.mpr ha1).ne'] at h ⊢
  nlinarith

/-- On the explicit box the crossing term at zero is strictly positive. -/
theorem roundBanD_zero_pos {a : ℝ} (ha0 : 3 / 4 ≤ a) (ha1 : a ≤ 4 / 5) :
    0 < roundBanD a (1 / 2 : ℝ) 1 0 := by
  have ha0' : (0 : ℝ) ≤ 3 / 4 := by norm_num
  have hsq : (3 / 4 : ℝ) ^ 2 ≤ a ^ 2 := pow_le_pow_left₀ ha0' ha0 2
  rw [roundBanD_zero]
  norm_num [Real.rpow_two, pow_two]
  nlinarith

/-- On the explicit box the crossing term at one is strictly negative. -/
theorem roundBanD_one_neg {a : ℝ} (ha0 : 3 / 4 ≤ a) (ha1 : a ≤ 4 / 5) :
    roundBanD a (1 / 2 : ℝ) 1 1 < 0 := by
  have ha0' : (0 : ℝ) ≤ a := by linarith
  have hsq : a ^ 2 ≤ (4 / 5 : ℝ) ^ 2 := pow_le_pow_left₀ ha0' ha1 2
  have hcube : a ^ 3 ≤ (4 / 5 : ℝ) ^ 3 := pow_le_pow_left₀ ha0' ha1 3
  rw [roundBanD_succ, roundBanD_zero]
  norm_num [roundBanB, Real.rpow_one, Real.rpow_two, pow_two]
  nlinarith

/-- The first negative crossing is exactly one throughout the strict-ban box. -/
theorem roundFirstBanCrossing_eq_one {a : ℝ} (ha0 : 3 / 4 ≤ a) (ha1 : a ≤ 4 / 5) :
    roundFirstBanCrossing a (1 / 2 : ℝ) 1 = 1 := by
  have hD0 := roundBanD_zero_pos ha0 ha1
  have hD1 := roundBanD_one_neg ha0 ha1
  have hspec := roundFirstBanCrossing_spec (a := a) (g := (1 / 2 : ℝ)) (θ := 1)
    ⟨1, hD1⟩
  have hne : roundFirstBanCrossing a (1 / 2 : ℝ) 1 ≠ 0 := by
    intro h
    rw [h] at hspec
    linarith [hspec.1]
  have hle : roundFirstBanCrossing a (1 / 2 : ℝ) 1 ≤ 1 := by
    by_contra h
    have hnonneg := hspec.2 1 (by omega)
    linarith
  omega

/-- The one-ban tail ratio lies between `1 / 2` and `1` on the box. -/
theorem roundBanRho_one_bounds {a : ℝ} (ha0 : 3 / 4 ≤ a) (ha1 : a ≤ 4 / 5) :
    1 / 2 ≤ roundBanRho a (1 / 2 : ℝ) 1 1 ∧
      roundBanRho a (1 / 2 : ℝ) 1 1 ≤ 1 := by
  have ha0' : 0 < a := by linarith
  have ha1' : a < 1 := by linarith
  have hden : 0 < 2 * (1 - a) * (2 + a) := by
    have : 0 < 1 - a := by linarith
    positivity
  have hsq : a ^ 2 ≤ (4 / 5 : ℝ) ^ 2 :=
    pow_le_pow_left₀ (by linarith : (0 : ℝ) ≤ a) ha1 2
  have hq0 : 1 / 4 ≤ a / (2 * (1 - a) * (2 + a)) := by
    apply (le_div_iff₀ hden).2
    nlinarith [sq_nonneg a]
  have hq1 : a / (2 * (1 - a) * (2 + a)) ≤ 1 := by
    apply (div_le_iff₀ hden).2
    nlinarith
  have hρ0 : 0 ≤ roundBanRho a (1 / 2 : ℝ) 1 1 :=
    (roundBanRho_pos ha0' ha1' (by norm_num) 1).le
  constructor
  · apply (sq_le_sq₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) hρ0).1
    rw [pow_two, pow_two, roundBanRho_one_mul_self ha0' ha1']
    norm_num
    exact hq0
  · apply (sq_le_sq₀ hρ0 (by norm_num : (0 : ℝ) ≤ 1)).1
    rw [pow_two, pow_two, roundBanRho_one_mul_self ha0' ha1']
    simpa using hq1

/-- The prefix loss weight at a one-date ban is `1 / a + 1 / 2`. -/
theorem roundBanPrefixWeight_one_eq {a : ℝ} (ha0 : 0 < a) :
    roundBanPrefixWeight a (1 / 2 : ℝ) 1 1 = 1 / a + 1 / 2 := by
  unfold roundBanPrefixWeight
  norm_num [geomSum, Finset.sum_range_succ, Real.rpow_neg_one, Real.rpow_one]
  field_simp [ha0.ne']

/-- The prefix loss weight is at most two on the box. -/
theorem roundBanPrefixWeight_one_le_two {a : ℝ}
    (ha0 : 3 / 4 ≤ a) (ha1 : a ≤ 4 / 5) :
    roundBanPrefixWeight a (1 / 2 : ℝ) 1 1 ≤ 2 := by
  have ha0' : 0 < a := by linarith
  have hinv : 1 / a ≤ 4 / 3 := by
    apply (div_le_iff₀ ha0').2
    linarith
  rw [roundBanPrefixWeight_one_eq ha0']
  linarith

/-- The tail loss weight at a one-date ban. -/
theorem roundBanTailWeight_one_eq {a : ℝ} :
    roundBanTailWeight a (1 / 2 : ℝ) 1 1 =
      (1 / 4 : ℝ) * (roundBanRho a (1 / 2 : ℝ) 1 1)⁻¹ := by
  unfold roundBanTailWeight
  norm_num [Real.rpow_neg_one]

/-- The tail loss weight is at most one half on the box. -/
theorem roundBanTailWeight_one_le_half {a : ℝ}
    (ha0 : 3 / 4 ≤ a) (ha1 : a ≤ 4 / 5) :
    roundBanTailWeight a (1 / 2 : ℝ) 1 1 ≤ 1 / 2 := by
  have ha0' : 0 < a := by linarith
  have ha1' : a < 1 := by linarith
  have hρ := roundBanRho_one_bounds ha0 ha1
  have hρpos : 0 < roundBanRho a (1 / 2 : ℝ) 1 1 :=
    roundBanRho_pos ha0' ha1' (by norm_num) 1
  have hinv : (roundBanRho a (1 / 2 : ℝ) 1 1)⁻¹ ≤ 2 := by
    have h : 1 / roundBanRho a (1 / 2 : ℝ) 1 1 ≤ 2 := by
      apply (div_le_iff₀ hρpos).2
      linarith [hρ.1]
    simpa [div_eq_mul_inv] using h
  rw [roundBanTailWeight_one_eq]
  calc
    (1 / 4 : ℝ) * (roundBanRho a (1 / 2 : ℝ) 1 1)⁻¹ ≤ (1 / 4 : ℝ) * 2 :=
      mul_le_mul_of_nonneg_left hinv (by norm_num)
    _ = 1 / 2 := by norm_num

/-- The infinite normalisation is at most two on the box. -/
theorem roundPeakDInf_one_le_two {a : ℝ}
    (ha0 : 3 / 4 ≤ a) (ha1 : a ≤ 4 / 5) :
    roundPeakDInf a (1 / 2 : ℝ) 1 1 ≤ 2 := by
  have ha0' : 0 < a := by linarith
  have ha1' : a < 1 := by linarith
  have hk := roundK_bounds
  have hρ := roundBanRho_one_bounds ha0 ha1
  have hden : 0 < 1 - roundK (1 / 2 : ℝ) 1 := by linarith [hk.2]
  have hinv0 : 0 ≤ 1 / (1 - roundK (1 / 2 : ℝ) 1) :=
    (one_div_pos.mpr hden).le
  have hinv : 1 / (1 - roundK (1 / 2 : ℝ) 1) ≤ 4 := by
    apply (div_le_iff₀ hden).2
    linarith [hk.2]
  have hρ0 : 0 ≤ roundBanRho a (1 / 2 : ℝ) 1 1 := by linarith [hρ.1]
  have hfirst : (1 - a) * roundBanRho a (1 / 2 : ℝ) 1 1 ≤ (1 / 4 : ℝ) * 1 := by
    apply mul_le_mul (by linarith : 1 - a ≤ 1 / 4) hρ.2 hρ0
    norm_num
  unfold roundPeakDInf
  calc
    1 + (1 - a) * roundBanRho a (1 / 2 : ℝ) 1 1 *
        (1 / (1 - roundK (1 / 2 : ℝ) 1)) ≤
        1 + ((1 / 4 : ℝ) * 1) * (1 / (1 - roundK (1 / 2 : ℝ) 1)) := by
      gcongr
    _ ≤ 1 + ((1 / 4 : ℝ) * 1) * 4 := by gcongr
    _ = 2 := by norm_num

/-- The infinite prefix-plus-tail weight is at most four on the box. -/
theorem roundBanInfWeight_one_le_four {a : ℝ}
    (ha0 : 3 / 4 ≤ a) (ha1 : a ≤ 4 / 5) :
    roundBanInfWeight a (1 / 2 : ℝ) 1 1 ≤ 4 := by
  have ha0' : 0 < a := by linarith
  have ha1' : a < 1 := by linarith
  have hk := roundK_bounds
  have hP := roundBanPrefixWeight_one_le_two ha0 ha1
  have hT := roundBanTailWeight_one_le_half ha0 ha1
  have hT0 : 0 ≤ roundBanTailWeight a (1 / 2 : ℝ) 1 1 :=
    (roundBanTailWeight_pos ha0' ha1' (by norm_num) 1).le
  have hden : 0 < 1 - roundK (1 / 2 : ℝ) 1 := by linarith [hk.2]
  have hinv0 : 0 ≤ 1 / (1 - roundK (1 / 2 : ℝ) 1) :=
    (one_div_pos.mpr hden).le
  have hinv : 1 / (1 - roundK (1 / 2 : ℝ) 1) ≤ 4 := by
    apply (div_le_iff₀ hden).2
    linarith [hk.2]
  have hprod : roundBanTailWeight a (1 / 2 : ℝ) 1 1 *
      (1 / (1 - roundK (1 / 2 : ℝ) 1)) ≤ (1 / 2 : ℝ) * 4 :=
    mul_le_mul hT hinv hinv0 (by norm_num)
  unfold roundBanInfWeight
  norm_num at hprod
  simp only [one_div] at hprod ⊢
  linarith

/-- The normalisation-tail coefficient is the infinite normalisation minus one. -/
theorem roundBanTailNormCoeff_one_eq {a : ℝ} :
    roundBanTailNormCoeff a (1 / 2 : ℝ) 1 1 =
      roundPeakDInf a (1 / 2 : ℝ) 1 1 - 1 := by
  unfold roundBanTailNormCoeff roundPeakDInf
  ring

/-- The normalisation-tail coefficient is at most one on the box. -/
theorem roundBanTailNormCoeff_one_le_one {a : ℝ}
    (ha0 : 3 / 4 ≤ a) (ha1 : a ≤ 4 / 5) :
    roundBanTailNormCoeff a (1 / 2 : ℝ) 1 1 ≤ 1 := by
  rw [roundBanTailNormCoeff_one_eq]
  have hD := roundPeakDInf_one_le_two ha0 ha1
  linarith

/-- At `θ = 1` the power Lipschitz constant is exactly two. -/
theorem roundBanPowLipConst_one_eq (a : ℝ) :
    roundBanPowLipConst a (1 / 2 : ℝ) 1 1 = 2 := by
  norm_num [roundBanPowLipConst]

/-- One explicit constant bounds the fixed-ban truncation constant on the whole box. -/
theorem roundBanTruncationConst_one_le_twelve {a : ℝ}
    (ha0 : 3 / 4 ≤ a) (ha1 : a ≤ 4 / 5) :
    roundBanTruncationConst a (1 / 2 : ℝ) 1 1 1 ≤ 12 := by
  have ha0' : 0 < a := by linarith
  have ha1' : a < 1 := by linarith
  have hk := roundK_bounds
  have hD0 : 0 ≤ roundPeakDInf a (1 / 2 : ℝ) 1 1 :=
    (roundPeakDInf_pos ha0' ha1' (by norm_num) (by norm_num) (by norm_num) 1).le
  have hDle := roundPeakDInf_one_le_two ha0 ha1
  have hA0 : 0 ≤ roundBanTailNormCoeff a (1 / 2 : ℝ) 1 1 :=
    (roundBanTailNormCoeff_pos ha1' ha0' (by norm_num) (by norm_num)
      (by norm_num) 1).le
  have hAle := roundBanTailNormCoeff_one_le_one ha0 ha1
  have hW0 : 0 ≤ roundBanInfWeight a (1 / 2 : ℝ) 1 1 :=
    (roundBanInfWeight_pos ha0' ha1' (by norm_num) (by norm_num) (by norm_num) 1).le
  have hWle := roundBanInfWeight_one_le_four ha0 ha1
  have hT0 : 0 ≤ roundBanTailWeight a (1 / 2 : ℝ) 1 1 :=
    (roundBanTailWeight_pos ha0' ha1' (by norm_num) 1).le
  have hTle := roundBanTailWeight_one_le_half ha0 ha1
  have hden : 0 < 1 - roundK (1 / 2 : ℝ) 1 := by linarith [hk.2]
  have hinv0 : 0 ≤ 1 / (1 - roundK (1 / 2 : ℝ) 1) :=
    (one_div_pos.mpr hden).le
  have hinv : 1 / (1 - roundK (1 / 2 : ℝ) 1) ≤ 4 := by
    apply (div_le_iff₀ hden).2
    linarith [hk.2]
  have hTail : roundBanTailWeight a (1 / 2 : ℝ) 1 1 *
      (1 / (1 - roundK (1 / 2 : ℝ) 1)) ≤ 2 := by
    have h := mul_le_mul hTle hinv hinv0 (by norm_num : (0 : ℝ) ≤ 1 / 2)
    norm_num at h
    simpa only [one_div] using h
  have hFirst : roundBanPowLipConst a (1 / 2 : ℝ) 1 1 *
      roundBanTailNormCoeff a (1 / 2 : ℝ) 1 1 *
      roundBanInfWeight a (1 / 2 : ℝ) 1 1 ≤ 8 := by
    rw [roundBanPowLipConst_one_eq]
    have hAW : roundBanTailNormCoeff a (1 / 2 : ℝ) 1 1 *
        roundBanInfWeight a (1 / 2 : ℝ) 1 1 ≤ (1 : ℝ) * 4 :=
      mul_le_mul hAle hWle hW0 (by norm_num)
    norm_num at hAW
    nlinarith
  have hSecond : (roundPeakDInf a (1 / 2 : ℝ) 1 1) ^ (1 : ℝ) *
      roundBanTailWeight a (1 / 2 : ℝ) 1 1 /
        (1 - roundK (1 / 2 : ℝ) 1) ≤ 4 := by
    rw [Real.rpow_one]
    calc
      roundPeakDInf a (1 / 2 : ℝ) 1 1 *
          roundBanTailWeight a (1 / 2 : ℝ) 1 1 /
            (1 - roundK (1 / 2 : ℝ) 1) =
          roundPeakDInf a (1 / 2 : ℝ) 1 1 *
            (roundBanTailWeight a (1 / 2 : ℝ) 1 1 *
              (1 / (1 - roundK (1 / 2 : ℝ) 1))) := by ring
      _ ≤ 2 * 2 := mul_le_mul hDle hTail (mul_nonneg hT0 hinv0) (by norm_num)
      _ = 4 := by norm_num
  unfold roundBanTruncationConst
  norm_num only [Real.one_rpow, one_mul]
  simp only [one_div] at hSecond ⊢
  linarith

/-- Every parameter in the box is in the strict initial-ban regime. -/
theorem strictBan_of_mem_box {a : ℝ} (ha0 : 3 / 4 ≤ a) (ha1 : a ≤ 4 / 5) :
    1 < a + (1 / 2 : ℝ) * a ^ (1 + 1 : ℝ) := by
  have h := roundBanD_zero_pos ha0 ha1
  rw [roundBanD_zero] at h
  linarith

/-- The canonical finite-horizon ban is exactly one date on every horizon at least two. -/
theorem roundOptimalBan_eq_one {K : ℕ} {a : ℝ} (hK : 2 ≤ K)
    (ha0 : 3 / 4 ≤ a) (ha1 : a ≤ 4 / 5) :
    roundOptimalBan K a (1 / 2 : ℝ) 1 = 1 := by
  unfold roundOptimalBan
  rw [roundFirstBanCrossing_eq_one ha0 ha1]
  exact min_eq_left (by omega)

/-- **Uniform geometric truncation throughout an explicit strict-ban box.**
The same constant `12` and rate `3 / 4` work for every `a ∈ [3 / 4, 4 / 5]`
on the shifted horizon `N + 2`, after the common one-date ban. -/
theorem roundOptimalLossInf_sub_roundOptimalLoss_le_uniform_strictBan_box
    {a : ℝ} (ha0 : 3 / 4 ≤ a) (ha1 : a ≤ 4 / 5) (N : ℕ) :
    roundOptimalLossInf a (1 / 2 : ℝ) 1 1 -
        roundOptimalLoss (N + 1 + 1) a (1 / 2 : ℝ) 1 1 ≤
      12 * (3 / 4 : ℝ) ^ N := by
  have ha0' : 0 < a := by linarith
  have ha1' : a < 1 := by linarith
  have hcross := roundFirstBanCrossing_eq_one ha0 ha1
  have h := roundOptimalLossInf_sub_roundOptimalLoss_add_firstBanCrossing_le
    (N := N) (a := a) (g := (1 / 2 : ℝ)) (θ := 1) (R := 1)
    ha0' ha1' (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [hcross] at h
  have hC := roundBanTruncationConst_one_le_twelve ha0 ha1
  have hk0 : 0 ≤ roundK (1 / 2 : ℝ) 1 := (roundK_pos (by norm_num)).le
  have hk1 : roundK (1 / 2 : ℝ) 1 ≤ 3 / 4 := roundK_bounds.2
  have hpow : roundK (1 / 2 : ℝ) 1 ^ N ≤ (3 / 4 : ℝ) ^ N :=
    pow_le_pow_left₀ hk0 hk1 N
  calc
    roundOptimalLossInf a (1 / 2 : ℝ) 1 1 -
        roundOptimalLoss (N + 1 + 1) a (1 / 2 : ℝ) 1 1 ≤
        roundBanTruncationConst a (1 / 2 : ℝ) 1 1 1 *
          roundK (1 / 2 : ℝ) 1 ^ N := h
    _ ≤ 12 * roundK (1 / 2 : ℝ) 1 ^ N :=
      mul_le_mul_of_nonneg_right hC (pow_nonneg hk0 N)
    _ ≤ 12 * (3 / 4 : ℝ) ^ N :=
      mul_le_mul_of_nonneg_left hpow (by norm_num)

/-- The uniform strict-ban bound also controls the absolute truncation distance. -/
theorem dist_roundOptimalLoss_le_uniform_strictBan_box
    {a : ℝ} (ha0 : 3 / 4 ≤ a) (ha1 : a ≤ 4 / 5) (N : ℕ) :
    dist (roundOptimalLoss (N + 1 + 1) a (1 / 2 : ℝ) 1 1)
        (roundOptimalLossInf a (1 / 2 : ℝ) 1 1) ≤
      12 * (3 / 4 : ℝ) ^ N := by
  have ha0' : 0 < a := by linarith
  have ha1' : a < 1 := by linarith
  have hfin : roundOptimalLoss (N + 1 + 1) a (1 / 2 : ℝ) 1 1 ≤
      roundOptimalLossInf a (1 / 2 : ℝ) 1 1 :=
    roundOptimalLoss_le_roundOptimalLossInf ha0' ha1' (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by omega)
  rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hfin)]
  simpa only [neg_sub] using
    (roundOptimalLossInf_sub_roundOptimalLoss_le_uniform_strictBan_box ha0 ha1 N)

end SafeAgents.TwoRates.UniformBanBox
