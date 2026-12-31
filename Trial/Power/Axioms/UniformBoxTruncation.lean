import Trial.Power.Axioms.TwoRatesSharpTruncation

/-!
# A uniform truncation bound on an explicit two-rates parameter box

On `1 / 2 ≤ a ≤ 3 / 4`, with `g = 1 / 16`, `θ = 1` and `R = 1`,
the canonical plan is always in the no-ban regime.  Exact normalisation
formulas give one geometric truncation bound for the whole box.
-/

namespace SafeAgents.TwoRates.UniformBox

/-- The geometric ratio is constant on the parameter box. -/
theorem roundK_eq : roundK (1 / 16 : ℝ) 1 = 1 / 4 := by
  unfold roundK
  convert (Real.pow_rpow_inv_natCast (x := (1 / 4 : ℝ)) (n := 2)
    (by norm_num) (by norm_num)) using 1; norm_num

/-- Every parameter in the box has its first negative crossing at zero. -/
theorem roundFirstBanCrossing_eq_zero {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 3 / 4) :
    roundFirstBanCrossing a (1 / 16 : ℝ) 1 = 0 := by
  apply roundFirstBanCrossing_eq_zero_of_neg_at_zero
  rw [roundBanD_zero]
  have haSq : a ^ 2 ≤ (3 / 4 : ℝ) ^ 2 :=
    (sq_le_sq₀ ha0 (by norm_num)).2 ha1
  norm_num [Real.rpow_two]
  nlinarith

/-- The no-ban first ratio is at most one half throughout the box. -/
theorem roundC0_le_half {a : ℝ} (ha1 : a ≤ 3 / 4) :
    roundC0 a (1 / 16 : ℝ) 1 ≤ 1 / 2 := by
  have ha1' : a < 1 := by linarith
  have hc0 : 0 ≤ roundC0 a (1 / 16 : ℝ) 1 :=
    (roundC0_pos ha1' (by norm_num)).le
  rw [← Real.rpow_le_rpow_iff hc0 (by norm_num) (by norm_num : (0 : ℝ) < 2)]
  have hpow : roundC0 a (1 / 16 : ℝ) 1 ^ (2 : ℝ) = (1 / 16 : ℝ) / (1 - a) := by
    convert roundC0_pow (a := a) (g := (1 / 16 : ℝ)) (θ := 1)
      ha1' (by norm_num) (by norm_num) using 1; norm_num
  rw [hpow, show (1 / 2 : ℝ) ^ (2 : ℝ) = 1 / 4 by norm_num [Real.rpow_two]]
  apply (div_le_iff₀ (sub_pos.mpr ha1')).2
  nlinarith

/-- The square of the no-ban first ratio at `θ = 1`. -/
theorem roundC0_mul_self {a : ℝ} (ha1 : a < 1) :
    roundC0 a (1 / 16 : ℝ) 1 * roundC0 a (1 / 16 : ℝ) 1 =
      (1 / 16 : ℝ) / (1 - a) := by
  have h := roundC0_pow (a := a) (g := (1 / 16 : ℝ)) (θ := 1)
    ha1 (by norm_num) (by norm_num)
  norm_num [Real.rpow_two, pow_two] at h ⊢
  exact h

/-- At zero ban and `θ = 1`, the tail weight is `(1 - a) * roundC0`. -/
theorem roundBanTailWeight_eq {a : ℝ} (ha1 : a < 1) :
    roundBanTailWeight a (1 / 16 : ℝ) 1 0 =
      (1 - a) * roundC0 a (1 / 16 : ℝ) 1 := by
  have hc0 : 0 < roundC0 a (1 / 16 : ℝ) 1 := roundC0_pos ha1 (by norm_num)
  have hprod : (1 - a) *
      (roundC0 a (1 / 16 : ℝ) 1 * roundC0 a (1 / 16 : ℝ) 1) = 1 / 16 := by
    rw [roundC0_mul_self ha1]
    field_simp [(sub_pos.mpr ha1).ne']
  unfold roundBanTailWeight
  rw [show 0 + 1 = 1 by omega, pow_one, roundBanRho_zero ha1]
  norm_num only [Real.rpow_neg_one]
  field_simp [hc0.ne']
  nlinarith [hprod]

/-- The prefix weight at zero ban is one. -/
theorem roundBanPrefixWeight_eq_one (a : ℝ) :
    roundBanPrefixWeight a (1 / 16 : ℝ) 1 0 = 1 := by
  norm_num [roundBanPrefixWeight, geomSum]

/-- The infinite ban normalisation agrees with the no-ban normalisation. -/
theorem roundPeakDInf_eq_roundDInf {a : ℝ} (ha1 : a < 1) :
    roundPeakDInf a (1 / 16 : ℝ) 1 0 = roundDInf a (1 / 16 : ℝ) 1 := by
  unfold roundPeakDInf roundDInf
  rw [roundBanRho_zero ha1]

/-- The infinite normalisation is affine in the tail weight on this slice. -/
theorem roundDInf_eq {a : ℝ} :
    roundDInf a (1 / 16 : ℝ) 1 =
      1 + (4 / 3 : ℝ) * ((1 - a) * roundC0 a (1 / 16 : ℝ) 1) := by
  unfold roundDInf
  rw [roundK_eq]
  ring

/-- The exact gap between the infinite and finite no-ban normalisations. -/
theorem roundDInf_sub_roundD_eq {a : ℝ} (N : ℕ) :
    roundDInf a (1 / 16 : ℝ) 1 - roundD (N + 1) a (1 / 16 : ℝ) 1 =
      (roundDInf a (1 / 16 : ℝ) 1 - 1) * (1 / 4 : ℝ) ^ N := by
  have h := roundDInf_sub_roundD_succ (a := a) (g := (1 / 16 : ℝ)) (θ := 1)
    (by norm_num) (by norm_num) (by norm_num) N
  rw [roundK_eq] at h
  rw [h, roundDInf_eq]
  ring

/-- The infinite canonical optimal loss is the square of its normalisation. -/
theorem roundOptimalLossInf_eq_sq {a : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 3 / 4) :
    roundOptimalLossInf a (1 / 16 : ℝ) 1 1 =
      (roundDInf a (1 / 16 : ℝ) 1) ^ 2 := by
  have ha1' : a < 1 := by linarith
  have hcross : roundFirstBanCrossing a (1 / 16 : ℝ) 1 = 0 :=
    roundFirstBanCrossing_eq_zero ha0.le ha1
  rw [roundOptimalLossInf, hcross, roundBanCandVLossInf_eq_weights,
    roundPeakDInf_eq_roundDInf ha1', roundBanPrefixWeight_eq_one,
    roundBanTailWeight_eq ha1', roundK_eq]
  have hbracket : 1 + (1 - a) * roundC0 a (1 / 16 : ℝ) 1 *
      (1 / (1 - (1 / 4 : ℝ))) = roundDInf a (1 / 16 : ℝ) 1 := by
    rw [roundDInf_eq]
    ring
  rw [hbracket, Real.rpow_neg_one]
  simp [pow_two]

/-- The finite canonical optimal loss is the square of its normalisation. -/
theorem roundOptimalLoss_eq_sq {a : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 3 / 4) (N : ℕ) :
    roundOptimalLoss (N + 1) a (1 / 16 : ℝ) 1 1 =
      (roundD (N + 1) a (1 / 16 : ℝ) 1) ^ 2 := by
  have ha1' : a < 1 := by linarith
  have hcross : roundFirstBanCrossing a (1 / 16 : ℝ) 1 = 0 :=
    roundFirstBanCrossing_eq_zero ha0.le ha1
  have hban : roundOptimalBan (N + 1) a (1 / 16 : ℝ) 1 = 0 := by
    unfold roundOptimalBan
    rw [hcross]
    simp
  rw [roundOptimalLoss, roundOptimalPlan, hban,
    roundBanCandV_zero _ _ _ _ _ ha1']
  rw [roundLoss_roundCandV_eq_rpow ha0 ha1' (by norm_num) (by norm_num)
    (by norm_num) (by omega)]
  norm_num [Real.rpow_two, pow_two]

/-- **Uniform sharp-rate truncation on the whole parameter box.**  On horizon
`N + 1`, one bound `(1 / 4) ^ N` works for every `a ∈ [1 / 2, 3 / 4]`. -/
theorem roundOptimalLossInf_sub_roundOptimalLoss_le_uniform_box
    {a : ℝ} (ha0 : 1 / 2 ≤ a) (ha1 : a ≤ 3 / 4) (N : ℕ) :
    roundOptimalLossInf a (1 / 16 : ℝ) 1 1 -
        roundOptimalLoss (N + 1) a (1 / 16 : ℝ) 1 1 ≤ (1 / 4 : ℝ) ^ N := by
  have ha0' : 0 < a := by linarith
  have ha1' : a < 1 := by linarith
  let D := roundDInf a (1 / 16 : ℝ) 1
  let E := roundD (N + 1) a (1 / 16 : ℝ) 1
  let T := (1 - a) * roundC0 a (1 / 16 : ℝ) 1
  have hInf : roundOptimalLossInf a (1 / 16 : ℝ) 1 1 = D ^ 2 := by
    dsimp [D]
    exact roundOptimalLossInf_eq_sq ha0' ha1
  have hFin : roundOptimalLoss (N + 1) a (1 / 16 : ℝ) 1 1 = E ^ 2 := by
    dsimp [E]
    exact roundOptimalLoss_eq_sq ha0' ha1 N
  have hgap : D - E = (D - 1) * (1 / 4 : ℝ) ^ N := by
    dsimp [D, E]
    exact roundDInf_sub_roundD_eq N
  have hDform : D = 1 + (4 / 3 : ℝ) * T := by
    dsimp [D, T]
    exact roundDInf_eq
  have hc0pos : 0 < roundC0 a (1 / 16 : ℝ) 1 := roundC0_pos ha1' (by norm_num)
  have hc0le : roundC0 a (1 / 16 : ℝ) 1 ≤ 1 / 2 := roundC0_le_half ha1
  have hT0 : 0 ≤ T := by
    dsimp [T]
    exact mul_nonneg (by linarith) hc0pos.le
  have hTle : T ≤ 1 / 4 := by
    have h := mul_le_mul (show 1 - a ≤ 1 / 2 by linarith) hc0le
      hc0pos.le (by norm_num : (0 : ℝ) ≤ 1 / 2)
    dsimp [T]
    nlinarith
  have hD0 : 1 ≤ D := by rw [hDform]; nlinarith
  have hDle : D ≤ 4 / 3 := by rw [hDform]; nlinarith
  have hDsub0 : 0 ≤ D - 1 := by linarith
  have hDsub : D - 1 ≤ 1 / 3 := by linarith
  have hEnonneg : 0 ≤ D - E := by
    rw [hgap]
    exact mul_nonneg hDsub0 (by positivity)
  have hED : E ≤ D := by linarith
  have hpow : 0 ≤ (1 / 4 : ℝ) ^ N := by positivity
  have hprod : D * (D - 1) ≤ (4 / 3 : ℝ) * (1 / 3 : ℝ) :=
    mul_le_mul hDle hDsub hDsub0 (by norm_num)
  have hcoef : 2 * D * (D - 1) ≤ 1 := by nlinarith
  rw [hInf, hFin]
  calc
    D ^ 2 - E ^ 2 = (D - E) * (D + E) := by ring
    _ = (D - 1) * (1 / 4 : ℝ) ^ N * (D + E) := by rw [hgap]
    _ ≤ (D - 1) * (1 / 4 : ℝ) ^ N * (2 * D) := by
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg hDsub0 hpow)
      linarith
    _ = (2 * D * (D - 1)) * (1 / 4 : ℝ) ^ N := by ring
    _ ≤ 1 * (1 / 4 : ℝ) ^ N := mul_le_mul_of_nonneg_right hcoef hpow
    _ = (1 / 4 : ℝ) ^ N := one_mul _

/-- The same uniform bound in the form `4 * (1 / 4) ^ K` on every positive
horizon `K`, independently of `a ∈ [1 / 2, 3 / 4]`. -/
theorem roundOptimalLossInf_sub_roundOptimalLoss_le_uniform_box_geometric
    {K : ℕ} {a : ℝ} (ha0 : 1 / 2 ≤ a) (ha1 : a ≤ 3 / 4) (hK : 1 ≤ K) :
    roundOptimalLossInf a (1 / 16 : ℝ) 1 1 -
        roundOptimalLoss K a (1 / 16 : ℝ) 1 1 ≤ 4 * (1 / 4 : ℝ) ^ K := by
  obtain ⟨N, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : K ≠ 0)
  have h := roundOptimalLossInf_sub_roundOptimalLoss_le_uniform_box ha0 ha1 N
  rw [pow_succ]
  norm_num at h ⊢
  nlinarith

/-- The uniform box bound also controls the absolute truncation distance. -/
theorem dist_roundOptimalLoss_le_uniform_box_geometric
    {K : ℕ} {a : ℝ} (ha0 : 1 / 2 ≤ a) (ha1 : a ≤ 3 / 4) (hK : 1 ≤ K) :
    dist (roundOptimalLoss K a (1 / 16 : ℝ) 1 1)
        (roundOptimalLossInf a (1 / 16 : ℝ) 1 1) ≤ 4 * (1 / 4 : ℝ) ^ K := by
  have ha0' : 0 < a := by linarith
  have ha1' : a < 1 := by linarith
  have hfin : roundOptimalLoss K a (1 / 16 : ℝ) 1 1 ≤
      roundOptimalLossInf a (1 / 16 : ℝ) 1 1 :=
    roundOptimalLoss_le_roundOptimalLossInf ha0' ha1' (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) hK
  rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hfin)]
  simpa only [neg_sub] using
    (roundOptimalLossInf_sub_roundOptimalLoss_le_uniform_box_geometric ha0 ha1 hK)

end SafeAgents.TwoRates.UniformBox
