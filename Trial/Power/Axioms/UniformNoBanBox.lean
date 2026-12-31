import Trial.Power.Axioms.TwoRatesSharpTruncation

/-!
# Uniform truncation throughout the small-discount no-ban regime

At `θ = 1` and `R = 1`, the bound `(1 / 4)^N` holds whenever
`0 < a < 1`, `0 < g ≤ 1 / 16`, and `a + g * a^2 < 1`.  The last
hypothesis is exactly the strict no-ban regime.  Unlike the earlier
explicit box, this allows both parameters to vary and imposes no upper
bound on `a` beyond the no-ban inequality itself.
-/

namespace SafeAgents.TwoRates.UniformNoBanBox

/-- At `θ = 1`, the square of the geometric ratio is `g`. -/
theorem roundK_mul_self {g : ℝ} (hg0 : 0 < g) :
    roundK g 1 * roundK g 1 = g := by
  have h := roundK_pow (g := g) (θ := 1) hg0 (by norm_num)
  norm_num [Real.rpow_two, pow_two] at h ⊢
  exact h

/-- The geometric ratio is at most one quarter when `g ≤ 1 / 16`. -/
theorem roundK_le_quarter {g : ℝ} (hg0 : 0 < g) (hg1 : g ≤ 1 / 16) :
    roundK g 1 ≤ 1 / 4 := by
  have hk0 : 0 ≤ roundK g 1 := (roundK_pos hg0).le
  have hsq : roundK g 1 ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := by
    rw [pow_two, pow_two, roundK_mul_self hg0]
    norm_num
    exact hg1
  exact (sq_le_sq₀ hk0 (by norm_num)).1 hsq

/-- At `θ = 1`, the square of the first no-ban ratio is `g / (1 - a)`. -/
theorem roundC0_mul_self {a g : ℝ} (ha1 : a < 1) (hg0 : 0 < g) :
    roundC0 a g 1 * roundC0 a g 1 = g / (1 - a) := by
  have h := roundC0_pow (a := a) (g := g) (θ := 1)
    ha1 hg0 (by norm_num)
  norm_num [Real.rpow_two, pow_two] at h ⊢
  exact h

/-- The tail multiplier `T = (1 - a) * c0` has square `g * (1 - a)`. -/
theorem tailMultiplier_mul_self {a g : ℝ} (ha1 : a < 1) (hg0 : 0 < g) :
    ((1 - a) * roundC0 a g 1) * ((1 - a) * roundC0 a g 1) =
      g * (1 - a) := by
  rw [show ((1 - a) * roundC0 a g 1) * ((1 - a) * roundC0 a g 1) =
    (1 - a) ^ 2 * (roundC0 a g 1 * roundC0 a g 1) by ring,
    roundC0_mul_self ha1 hg0]
  field_simp [sub_ne_zero.mpr ha1.ne]

/-- The tail multiplier is at most one quarter throughout the parameter box. -/
theorem tailMultiplier_le_quarter {a g : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hg0 : 0 < g) (hg1 : g ≤ 1 / 16) :
    (1 - a) * roundC0 a g 1 ≤ 1 / 4 := by
  have hT0 : 0 ≤ (1 - a) * roundC0 a g 1 :=
    mul_nonneg (by linarith) (roundC0_pos ha1 hg0).le
  have hsq : ((1 - a) * roundC0 a g 1) ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := by
    rw [pow_two, pow_two, tailMultiplier_mul_self ha1 hg0]
    have hprod : g * (1 - a) ≤ (1 / 16 : ℝ) * 1 :=
      mul_le_mul hg1 (by linarith) (by linarith) (by norm_num)
    norm_num at hprod ⊢
    exact hprod
  exact (sq_le_sq₀ hT0 (by norm_num)).1 hsq

/-- The strict no-ban inequality already implies `a < 1` when `g > 0`. -/
theorem lt_one_of_strict_noBan {a g : ℝ} (hg0 : 0 < g)
    (hcond : a + g * a ^ 2 < 1) : a < 1 := by
  by_contra h
  have ha1 : 1 ≤ a := le_of_not_gt h
  have hnonneg : 0 ≤ g * a ^ 2 := mul_nonneg hg0.le (sq_nonneg a)
  linarith

/-- The strict no-ban inequality forces the first negative crossing to be zero. -/
theorem roundFirstBanCrossing_eq_zero {a g : ℝ}
    (hcond : a + g * a ^ 2 < 1) :
    roundFirstBanCrossing a g 1 = 0 := by
  apply roundFirstBanCrossing_eq_zero_of_neg_at_zero
  rw [roundBanD_zero]
  norm_num [Real.rpow_two, pow_two] at hcond ⊢
  exact hcond

/-- At zero ban and `θ = 1`, the tail weight is `(1 - a) * c0`. -/
theorem roundBanTailWeight_eq {a g : ℝ} (ha1 : a < 1) (hg0 : 0 < g) :
    roundBanTailWeight a g 1 0 = (1 - a) * roundC0 a g 1 := by
  have hc0 : 0 < roundC0 a g 1 := roundC0_pos ha1 hg0
  have hprod : (1 - a) *
      (roundC0 a g 1 * roundC0 a g 1) = g := by
    rw [roundC0_mul_self ha1 hg0]
    field_simp [sub_ne_zero.mpr ha1.ne]
  unfold roundBanTailWeight
  rw [show 0 + 1 = 1 by omega, pow_one, roundBanRho_zero ha1]
  norm_num only [Real.rpow_neg_one]
  field_simp [hc0.ne']
  nlinarith [hprod]

/-- The prefix weight at zero ban is one. -/
theorem roundBanPrefixWeight_eq_one (a g : ℝ) :
    roundBanPrefixWeight a g 1 0 = 1 := by
  norm_num [roundBanPrefixWeight, geomSum]

/-- The infinite ban normalisation agrees with the no-ban normalisation. -/
theorem roundPeakDInf_eq_roundDInf {a g : ℝ} (ha1 : a < 1) :
    roundPeakDInf a g 1 0 = roundDInf a g 1 := by
  unfold roundPeakDInf roundDInf
  rw [roundBanRho_zero ha1]

/-- The infinite normalisation in terms of the tail multiplier and ratio. -/
theorem roundDInf_eq {a g : ℝ} :
    roundDInf a g 1 = 1 + ((1 - a) * roundC0 a g 1) /
      (1 - roundK g 1) := by
  unfold roundDInf
  ring

/-- The exact gap between the infinite and finite no-ban normalisations. -/
theorem roundDInf_sub_roundD_eq {a g : ℝ} (hg0 : 0 < g) (hg1 : g < 1)
    (N : ℕ) :
    roundDInf a g 1 - roundD (N + 1) a g 1 =
      (roundDInf a g 1 - 1) * (roundK g 1) ^ N := by
  have h := roundDInf_sub_roundD_succ (a := a) (g := g) (θ := 1)
    hg0 hg1 (by norm_num) N
  rw [h, roundDInf_eq]
  ring

/-- In the strict no-ban regime the infinite canonical loss is `DInf^2`. -/
theorem roundOptimalLossInf_eq_sq {a g : ℝ} (ha1 : a < 1) (hg0 : 0 < g)
    (hcond : a + g * a ^ 2 < 1) :
    roundOptimalLossInf a g 1 1 = (roundDInf a g 1) ^ 2 := by
  have hcross : roundFirstBanCrossing a g 1 = 0 :=
    roundFirstBanCrossing_eq_zero hcond
  rw [roundOptimalLossInf, hcross, roundBanCandVLossInf_eq_weights,
    roundPeakDInf_eq_roundDInf ha1, roundBanPrefixWeight_eq_one,
    roundBanTailWeight_eq ha1 hg0]
  have hbracket : 1 + (1 - a) * roundC0 a g 1 *
      (1 / (1 - roundK g 1)) = roundDInf a g 1 := by
    rw [roundDInf_eq]
    ring
  rw [hbracket, Real.rpow_neg_one]
  simp [pow_two]

/-- In the strict no-ban regime the finite canonical loss is `D^2`. -/
theorem roundOptimalLoss_eq_sq {a g : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hg0 : 0 < g) (hcond : a + g * a ^ 2 < 1) (N : ℕ) :
    roundOptimalLoss (N + 1) a g 1 1 = (roundD (N + 1) a g 1) ^ 2 := by
  have hcross : roundFirstBanCrossing a g 1 = 0 :=
    roundFirstBanCrossing_eq_zero hcond
  have hban : roundOptimalBan (N + 1) a g 1 = 0 := by
    unfold roundOptimalBan
    rw [hcross]
    simp
  rw [roundOptimalLoss, roundOptimalPlan, hban,
    roundBanCandV_zero _ _ _ _ _ ha1]
  rw [roundLoss_roundCandV_eq_rpow ha0 ha1 hg0 (by norm_num) (by norm_num)
    (by omega)]
  norm_num [Real.rpow_two, pow_two]

/-- **Uniform sharp-rate truncation throughout the strict no-ban box.**
Both `a` and `g` may vary; the only upper restriction on `a` is the
strict no-ban inequality itself. -/
theorem roundOptimalLossInf_sub_roundOptimalLoss_le_uniform_noBan_box
    {a g : ℝ} (ha0 : 0 < a) (hg0 : 0 < g)
    (hg1 : g ≤ 1 / 16) (hcond : a + g * a ^ 2 < 1) (N : ℕ) :
    roundOptimalLossInf a g 1 1 -
        roundOptimalLoss (N + 1) a g 1 1 ≤ (1 / 4 : ℝ) ^ N := by
  have ha1 : a < 1 := lt_one_of_strict_noBan hg0 hcond
  have hg1' : g < 1 := by linarith
  let k := roundK g 1
  let D := roundDInf a g 1
  let E := roundD (N + 1) a g 1
  let T := (1 - a) * roundC0 a g 1
  have hInf : roundOptimalLossInf a g 1 1 = D ^ 2 := by
    dsimp [D]
    exact roundOptimalLossInf_eq_sq ha1 hg0 hcond
  have hFin : roundOptimalLoss (N + 1) a g 1 1 = E ^ 2 := by
    dsimp [E]
    exact roundOptimalLoss_eq_sq ha0 ha1 hg0 hcond N
  have hgap : D - E = (D - 1) * k ^ N := by
    dsimp [D, E, k]
    exact roundDInf_sub_roundD_eq hg0 hg1' N
  have hDform : D = 1 + T / (1 - k) := by
    dsimp [D, T, k]
    exact roundDInf_eq
  have hk0 : 0 ≤ k := by
    dsimp [k]
    exact (roundK_pos hg0).le
  have hk1 : k ≤ 1 / 4 := by
    dsimp [k]
    exact roundK_le_quarter hg0 hg1
  have hT0 : 0 ≤ T := by
    dsimp [T]
    exact mul_nonneg (by linarith) (roundC0_pos ha1 hg0).le
  have hTle : T ≤ 1 / 4 := by
    dsimp [T]
    exact tailMultiplier_le_quarter ha0 ha1 hg0 hg1
  have hkden : 0 < 1 - k := by linarith
  have hD0 : 1 ≤ D := by
    rw [hDform]
    have hnonneg : 0 ≤ T / (1 - k) := div_nonneg hT0 hkden.le
    linarith
  have hDle : D ≤ 4 / 3 := by
    rw [hDform]
    have hfrac : T / (1 - k) ≤ 1 / 3 := by
      apply (div_le_iff₀ hkden).2
      nlinarith
    linarith
  have hDsub0 : 0 ≤ D - 1 := by linarith
  have hDsub : D - 1 ≤ 1 / 3 := by linarith
  have hEnonneg : 0 ≤ D - E := by
    rw [hgap]
    exact mul_nonneg hDsub0 (pow_nonneg hk0 N)
  have hED : E ≤ D := by linarith
  have hprod : D * (D - 1) ≤ (4 / 3 : ℝ) * (1 / 3) :=
    mul_le_mul hDle hDsub hDsub0 (by norm_num)
  have hcoef : 2 * D * (D - 1) ≤ 1 := by nlinarith
  have hkpow : k ^ N ≤ (1 / 4 : ℝ) ^ N := pow_le_pow_left₀ hk0 hk1 N
  rw [hInf, hFin]
  calc
    D ^ 2 - E ^ 2 = (D - E) * (D + E) := by ring
    _ = (D - 1) * k ^ N * (D + E) := by rw [hgap]
    _ ≤ (D - 1) * k ^ N * (2 * D) := by
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg hDsub0 (pow_nonneg hk0 N))
      linarith
    _ = (2 * D * (D - 1)) * k ^ N := by ring
    _ ≤ 1 * k ^ N := mul_le_mul_of_nonneg_right hcoef (pow_nonneg hk0 N)
    _ = k ^ N := one_mul _
    _ ≤ (1 / 4 : ℝ) ^ N := hkpow

/-- The same uniform bound as `4 * (1 / 4)^K` on every positive horizon. -/
theorem roundOptimalLossInf_sub_roundOptimalLoss_le_uniform_noBan_box_geometric
    {K : ℕ} {a g : ℝ} (ha0 : 0 < a) (hg0 : 0 < g)
    (hg1 : g ≤ 1 / 16) (hcond : a + g * a ^ 2 < 1) (hK : 1 ≤ K) :
    roundOptimalLossInf a g 1 1 -
        roundOptimalLoss K a g 1 1 ≤ 4 * (1 / 4 : ℝ) ^ K := by
  obtain ⟨N, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : K ≠ 0)
  have h := roundOptimalLossInf_sub_roundOptimalLoss_le_uniform_noBan_box
    ha0 hg0 hg1 hcond N
  rw [pow_succ]
  norm_num at h ⊢
  nlinarith

/-- The uniform no-ban box bound also controls the absolute distance. -/
theorem dist_roundOptimalLoss_le_uniform_noBan_box_geometric
    {K : ℕ} {a g : ℝ} (ha0 : 0 < a) (hg0 : 0 < g)
    (hg1 : g ≤ 1 / 16) (hcond : a + g * a ^ 2 < 1) (hK : 1 ≤ K) :
    dist (roundOptimalLoss K a g 1 1)
        (roundOptimalLossInf a g 1 1) ≤ 4 * (1 / 4 : ℝ) ^ K := by
  have ha1 : a < 1 := lt_one_of_strict_noBan hg0 hcond
  have hg1' : g < 1 := by linarith
  have hfin : roundOptimalLoss K a g 1 1 ≤ roundOptimalLossInf a g 1 1 :=
    roundOptimalLoss_le_roundOptimalLossInf ha0 ha1 hg0 hg1'
      (by norm_num) (by norm_num) (by omega)
  rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hfin)]
  simpa only [neg_sub] using
    (roundOptimalLossInf_sub_roundOptimalLoss_le_uniform_noBan_box_geometric
      ha0 hg0 hg1 hcond hK)

end SafeAgents.TwoRates.UniformNoBanBox
