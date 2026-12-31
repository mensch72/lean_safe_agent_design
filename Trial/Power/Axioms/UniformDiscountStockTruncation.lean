import Trial.Power.Axioms.TwoRatesSharpTruncation

/-!
# Uniform no-ban truncation with varying discount and stock

The strict no-ban optimal losses have a closed form for every positive
 exponent `θ`, not only for `θ = 1`.  We use that form to obtain an explicit
geometric truncation bound on a box in which the count discount, gain,
 exponent and stock bound all vary.
-/

namespace SafeAgents.TwoRates.NoBanDiscountStock

/-- At zero ban the prefix weight is one, for every real exponent. -/
theorem roundBanPrefixWeight_zero_eq_one (a g θ : ℝ) :
    roundBanPrefixWeight a g θ 0 = 1 := by
  norm_num [roundBanPrefixWeight, geomSum]

/-- At zero ban the tail weight simplifies using `c₀^(θ + 1) = g / (1 - a)`. -/
theorem roundBanTailWeight_zero_eq {a g θ : ℝ}
    (ha1 : a < 1) (hg0 : 0 < g) (hθ : 0 < θ) :
    roundBanTailWeight a g θ 0 = (1 - a) * roundC0 a g θ := by
  have hc0 : 0 < roundC0 a g θ := roundC0_pos ha1 hg0
  have hpow := roundC0_pow (a := a) (g := g) (θ := θ) ha1 hg0 hθ
  rw [Real.rpow_add_one hc0.ne' θ] at hpow
  unfold roundBanTailWeight
  rw [show 0 + 1 = 1 by omega, pow_one, roundBanRho_zero ha1,
    Real.rpow_neg hc0.le]
  field_simp [hc0.ne', (sub_pos.mpr ha1).ne'] at hpow ⊢
  nlinarith

/-- At zero ban the infinite fixed-ban normalisation is the no-ban one. -/
theorem roundPeakDInf_zero_eq {a g θ : ℝ} (ha1 : a < 1) :
    roundPeakDInf a g θ 0 = roundDInf a g θ := by
  unfold roundPeakDInf roundDInf
  rw [roundBanRho_zero ha1]

/-- The strict no-ban inequality forces the first crossing to be zero. -/
theorem roundFirstBanCrossing_eq_zero_of_strict_noBan {a g θ : ℝ}
    (hcond : a + g * a ^ (θ + 1) < 1) :
    roundFirstBanCrossing a g θ = 0 := by
  apply roundFirstBanCrossing_eq_zero_of_neg_at_zero
  rw [roundBanD_zero]
  linarith

/-- **General strict-no-ban infinite-loss closed form.**  The exponent is
`θ + 1`; the familiar square formula is the special case `θ = 1`. -/
theorem roundOptimalLossInf_eq_rpow_of_strict_noBan {a g θ R : ℝ}
    (_ha0 : 0 < a) (ha1 : a < 1) (hg0 : 0 < g) (hg1 : g < 1)
    (hθ : 0 < θ) (hR : 0 < R) (hcond : a + g * a ^ (θ + 1) < 1) :
    roundOptimalLossInf a g θ R =
      R ^ (-θ) * roundDInf a g θ ^ (θ + 1) := by
  have hcross := roundFirstBanCrossing_eq_zero_of_strict_noBan hcond
  rw [roundOptimalLossInf, hcross, roundBanCandVLossInf_eq_weights,
    roundPeakDInf_zero_eq ha1, roundBanPrefixWeight_zero_eq_one,
    roundBanTailWeight_zero_eq ha1 hg0 hθ]
  have hbracket : 1 + (1 - a) * roundC0 a g θ *
      (1 / (1 - roundK g θ)) = roundDInf a g θ := by
    unfold roundDInf
    ring
  rw [hbracket]
  have hD : 0 < roundDInf a g θ :=
    roundDInf_pos ha1 hg0 hg1 hθ
  have hRpow : 0 < R ^ θ := Real.rpow_pos_of_pos hR θ
  have hDpow : 0 < roundDInf a g θ ^ θ := Real.rpow_pos_of_pos hD θ
  calc
    (R / roundDInf a g θ) ^ (-θ) * roundDInf a g θ =
        (R ^ (-θ) / roundDInf a g θ ^ (-θ)) * roundDInf a g θ := by
      rw [Real.div_rpow hR.le hD.le]
    _ = (R ^ θ)⁻¹ / (roundDInf a g θ ^ θ)⁻¹ * roundDInf a g θ := by
      rw [Real.rpow_neg hR.le, Real.rpow_neg hD.le]
    _ = (R ^ θ)⁻¹ * roundDInf a g θ ^ θ * roundDInf a g θ := by
      field_simp [hRpow.ne', hDpow.ne']
    _ = R ^ (-θ) * (roundDInf a g θ ^ θ * roundDInf a g θ) := by
      rw [Real.rpow_neg hR.le]
      ring
    _ = R ^ (-θ) * roundDInf a g θ ^ (θ + 1) := by
      rw [Real.rpow_add_one hD.ne' θ]

/-- **General strict-no-ban finite-loss closed form.** -/
theorem roundOptimalLoss_eq_rpow_of_strict_noBan {K : ℕ} {a g θ R : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hg0 : 0 < g)
    (hθ : 0 < θ) (hR : 0 < R) (hK : 0 < K)
    (hcond : a + g * a ^ (θ + 1) < 1) :
    roundOptimalLoss K a g θ R =
      R ^ (-θ) * roundD K a g θ ^ (θ + 1) := by
  rw [roundOptimalLoss, roundOptimalPlan,
    roundOptimalBan_eq_zero_of_threshold_lt hcond,
    roundBanCandV_zero _ _ _ _ _ ha1]
  exact roundLoss_roundCandV_eq_rpow ha0 ha1 hg0 hθ hR hK

/-- The exact strict-no-ban truncation gap for arbitrary positive exponent. -/
theorem roundOptimalLossInf_sub_roundOptimalLoss_eq_of_strict_noBan
    {K : ℕ} {a g θ R : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hg0 : 0 < g) (hg1 : g < 1)
    (hθ : 0 < θ) (hR : 0 < R) (hK : 0 < K)
    (hcond : a + g * a ^ (θ + 1) < 1) :
    roundOptimalLossInf a g θ R - roundOptimalLoss K a g θ R =
      R ^ (-θ) * (roundDInf a g θ ^ (θ + 1) -
        roundD K a g θ ^ (θ + 1)) := by
  rw [roundOptimalLossInf_eq_rpow_of_strict_noBan
    ha0 ha1 hg0 hg1 hθ hR hcond,
    roundOptimalLoss_eq_rpow_of_strict_noBan ha0 ha1 hg0 hθ hR hK hcond]
  ring

/-- On `0 < g ≤ 1/16` and `0 < θ ≤ 1`, the geometric ratio is at most `1/4`. -/
theorem roundK_le_quarter_of_discount_mem {g θ : ℝ}
    (hg0 : 0 < g) (hg1 : g ≤ 1 / 16) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) :
    roundK g θ ≤ 1 / 4 := by
  have hθpos : 0 < θ + 1 := by linarith
  have he0 : 0 ≤ 1 / (θ + 1) := by positivity
  have he : 1 / 2 ≤ 1 / (θ + 1) := by
    apply (le_div_iff₀ hθpos).2
    linarith
  have hsqrt : (1 / 16 : ℝ) ^ (1 / 2 : ℝ) = 1 / 4 := by
    convert (Real.pow_rpow_inv_natCast (x := (1 / 4 : ℝ)) (n := 2)
      (by norm_num) (by norm_num)) using 1 <;> norm_num
  unfold roundK
  calc
    g ^ (1 / (θ + 1)) ≤ (1 / 16 : ℝ) ^ (1 / (θ + 1)) :=
      Real.rpow_le_rpow hg0.le hg1 he0
    _ ≤ (1 / 16 : ℝ) ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) he
    _ = 1 / 4 := hsqrt

/-- On the count/gain box the first no-ban ratio is at most one. -/
theorem roundC0_le_one_of_mem_box {a g θ : ℝ}
    (ha1 : a ≤ 3 / 4) (hg0 : 0 < g) (hg1 : g ≤ 1 / 16) (hθ0 : 0 < θ) :
    roundC0 a g θ ≤ 1 := by
  have ha1' : a < 1 := by linarith
  have hden : 0 < 1 - a := sub_pos.mpr ha1'
  have hx0 : 0 < g / (1 - a) := div_pos hg0 hden
  have hga : g ≤ 1 - a := by linarith
  have hx1 : g / (1 - a) ≤ 1 := by
    apply (div_le_iff₀ hden).2
    simpa using hga
  unfold roundC0
  calc
    (g / (1 - a)) ^ (1 / (θ + 1)) ≤ (1 : ℝ) ^ (1 / (θ + 1)) :=
      Real.rpow_le_rpow hx0.le hx1 (by positivity)
    _ = 1 := Real.one_rpow _

/-- The whole count/gain/exponent box lies in the strict no-ban regime. -/
theorem strict_noBan_of_mem_box {a g θ : ℝ}
    (ha0 : 0 < a) (ha1 : a ≤ 3 / 4)
    (hg0 : 0 < g) (hg1 : g ≤ 1 / 16) (hθ0 : 0 < θ) :
    a + g * a ^ (θ + 1) < 1 := by
  have ha1' : a ≤ 1 := by linarith
  have hapow : a ^ (θ + 1) ≤ 1 :=
    Real.rpow_le_one ha0.le ha1' (by linarith)
  have hga : g * a ^ (θ + 1) ≤ 1 / 16 := by
    calc
      g * a ^ (θ + 1) ≤ g * 1 := mul_le_mul_of_nonneg_left hapow hg0.le
      _ = g := mul_one g
      _ ≤ 1 / 16 := hg1
  linarith

/-- The tail multiplier is at most one half throughout the box. -/
theorem tailMultiplier_le_half_of_mem_box {a g θ : ℝ}
    (ha0 : 1 / 2 ≤ a) (ha1 : a ≤ 3 / 4)
    (hg0 : 0 < g) (hg1 : g ≤ 1 / 16) (hθ0 : 0 < θ) :
    (1 - a) * roundC0 a g θ ≤ 1 / 2 := by
  have hc0 := roundC0_le_one_of_mem_box ha1 hg0 hg1 hθ0
  calc
    (1 - a) * roundC0 a g θ ≤ (1 - a) * 1 :=
      mul_le_mul_of_nonneg_left hc0 (by linarith)
    _ ≤ 1 / 2 := by linarith

/-- **Uniform geometric truncation on the varying discount/stock box.**
On horizon `N + 1`, one constant and one geometric ratio work for every
`a ∈ [1/2, 3/4]`, `0 < g ≤ 1/16`, `θ ∈ [1/2, 1]` and `R ∈ [1, 2]`. -/
theorem roundOptimalLossInf_sub_roundOptimalLoss_le_uniform_discountStock_box
    {N : ℕ} {a g θ R : ℝ}
    (ha0 : 1 / 2 ≤ a) (ha1 : a ≤ 3 / 4)
    (hg0 : 0 < g) (hg1 : g ≤ 1 / 16)
    (hθ0 : 1 / 2 ≤ θ) (hθ1 : θ ≤ 1)
    (hR0 : 1 ≤ R) (_hR1 : R ≤ 2) :
    roundOptimalLossInf a g θ R - roundOptimalLoss (N + 1) a g θ R ≤
      6 * (1 / 4 : ℝ) ^ N := by
  have ha0' : 0 < a := by linarith
  have ha1' : a < 1 := by linarith
  have hg1' : g < 1 := by linarith
  have hθ : 0 < θ := by linarith
  have hR : 0 < R := by linarith
  have hcond := strict_noBan_of_mem_box ha0' ha1 hg0 hg1 hθ
  let k := roundK g θ
  let T := (1 - a) * roundC0 a g θ
  let D := roundDInf a g θ
  let E := roundD (N + 1) a g θ
  have hk0 : 0 < k := by
    dsimp [k]
    exact roundK_pos hg0
  have hk1 : k ≤ 1 / 4 := by
    dsimp [k]
    exact roundK_le_quarter_of_discount_mem hg0 hg1 hθ hθ1
  have hT0 : 0 ≤ T := by
    dsimp [T]
    exact mul_nonneg (by linarith) (roundC0_pos ha1' hg0).le
  have hTle : T ≤ 1 / 2 := by
    dsimp [T]
    exact tailMultiplier_le_half_of_mem_box ha0 ha1 hg0 hg1 hθ
  have hkden : 0 < 1 - k := by linarith
  have hDform : D = 1 + T / (1 - k) := by
    dsimp [D, T, k]
    unfold roundDInf
    ring
  have hEform : E = 1 + T * geomSum k N := by
    dsimp [E, T, k]
    exact roundD_succ_eq_one_add_mul_geomSum N a g θ
  have hE1 : 1 ≤ E := by
    rw [hEform]
    have hnonneg : 0 ≤ T * geomSum k N :=
      mul_nonneg hT0 (geomSum_nonneg hk0.le N)
    linarith
  have hD0 : 1 ≤ D := by
    rw [hDform]
    have hnonneg : 0 ≤ T / (1 - k) := div_nonneg hT0 hkden.le
    linarith
  have hTfrac : T / (1 - k) ≤ 1 := by
    apply (div_le_iff₀ hkden).2
    have hTk : T ≤ 1 - k := by linarith
    simpa using hTk
  have hDle : D ≤ 2 := by
    rw [hDform]
    linarith
  have hgap : D - E = T * (k ^ N / (1 - k)) := by
    dsimp [D, E, T, k]
    exact roundDInf_sub_roundD_succ hg0 hg1' hθ N
  have hgap0 : 0 ≤ D - E := by
    rw [hgap]
    exact mul_nonneg hT0 (div_nonneg (pow_nonneg hk0.le N) hkden.le)
  have hED : E ≤ D := by linarith
  have hgaple : D - E ≤ k ^ N := by
    rw [hgap]
    calc
      T * (k ^ N / (1 - k)) = (T / (1 - k)) * k ^ N := by ring
      _ ≤ 1 * k ^ N :=
        mul_le_mul_of_nonneg_right hTfrac (pow_nonneg hk0.le N)
      _ = k ^ N := one_mul _
  have hEpow : E ^ (θ + 1) ≤ D ^ (θ + 1) := by
    apply Real.rpow_le_rpow (zero_le_one.trans hE1) hED
    linarith
  have hdiff0 : 0 ≤ D ^ (θ + 1) - E ^ (θ + 1) := sub_nonneg.mpr hEpow
  have hlip := rpow_sub_le_of_one_le (θ := θ + 1) (x := E) (y := D) (M := 2)
    (by linarith) hE1 hED hDle
  have hlip' : D ^ (θ + 1) - E ^ (θ + 1) ≤
      (θ + 1) * (1 + (2 : ℝ) ^ θ) * (D - E) := by
    simpa only [add_sub_cancel_right] using hlip
  have h2pow : (2 : ℝ) ^ θ ≤ 2 := by
    calc
      (2 : ℝ) ^ θ ≤ (2 : ℝ) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) hθ1
      _ = 2 := Real.rpow_one 2
  have hcoef : (θ + 1) * (1 + (2 : ℝ) ^ θ) ≤ 6 := by
    calc
      (θ + 1) * (1 + (2 : ℝ) ^ θ) ≤ 2 * 3 := by
        apply mul_le_mul (by linarith) (by linarith) (by positivity) (by norm_num)
      _ = 6 := by norm_num
  have hpowdiff : D ^ (θ + 1) - E ^ (θ + 1) ≤ 6 * k ^ N := by
    calc
      D ^ (θ + 1) - E ^ (θ + 1) ≤
          (θ + 1) * (1 + (2 : ℝ) ^ θ) * (D - E) := hlip'
      _ ≤ 6 * (D - E) :=
        mul_le_mul_of_nonneg_right hcoef (sub_nonneg.mpr hED)
      _ ≤ 6 * k ^ N := mul_le_mul_of_nonneg_left hgaple (by norm_num)
  have hRfac : R ^ (-θ) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hR0 (by linarith)
  rw [roundOptimalLossInf_sub_roundOptimalLoss_eq_of_strict_noBan
    ha0' ha1' hg0 hg1' hθ hR (by omega) hcond]
  change R ^ (-θ) * (D ^ (θ + 1) - E ^ (θ + 1)) ≤ 6 * (1 / 4 : ℝ) ^ N
  calc
    R ^ (-θ) * (D ^ (θ + 1) - E ^ (θ + 1)) ≤ 1 * (6 * k ^ N) :=
      mul_le_mul hRfac hpowdiff hdiff0 zero_le_one
    _ = 6 * k ^ N := one_mul _
    _ ≤ 6 * (1 / 4 : ℝ) ^ N :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hk0.le hk1 N) (by norm_num)

end SafeAgents.TwoRates.NoBanDiscountStock
