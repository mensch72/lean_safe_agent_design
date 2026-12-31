import Trial.Power.Axioms.PlanPriceCoordinateAccounting
import Trial.Power.Axioms.PlanHorizonComparison

/-!
# Exchange brackets and optimal price across adjacent horizons

The merged candidate results determine the signs of the prefix exchange
brackets and their vanishing on the active tail.  This file proves their exact
prefix values after normalization by the initial count.  On stable horizons the
same normalization is invariant under a one-step horizon extension.  It also
gives an exact identity between the optimal price and the initial plan
coordinate, valid on every positive horizon.
-/

namespace SafeAgents.TwoRates.PlanHorizonExchangePrice

private theorem rpow_neg_mul_rpow_self {x q : ℝ} (hx : 0 < x) :
    x ^ (-q) * x ^ q = 1 := by
  rw [← Real.rpow_add hx]
  simp

/-- The exact value of a ban-prefix exchange bracket, not merely its sign. -/
theorem roundBracket_roundBanCandV_prefix_eq
    {K : ℕ} {a g θ R : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hg0 : 0 < g) (hθ : 0 < θ) (hR : 0 < R)
    {s : ℕ} (hsK : s < K) {t : ℕ} (hts : t < s) :
    roundBracket a g θ t (roundBanCandV K a g θ R s) =
      (a ^ s * (R / roundPeakD K a g θ s)) ^ (-(θ + 1)) *
        (a ^ t * roundBanD a g θ t) := by
  rw [roundBracket_eq_roundMarginal_sub]
  have h0 := roundMarginal_roundBanCandV_of_ban
    (K := K) (a := a) (g := g) (θ := θ) (R := R)
    ha0 ha1 hg0 hθ hR hsK t (by omega)
  have h1 := roundMarginal_roundBanCandV_of_ban
    (K := K) (a := a) (g := g) (θ := θ) (R := R)
    ha0 ha1 hg0 hθ hR hsK (t + 1) (by omega)
  rw [h1, h0, ← mul_sub, roundBanH_succ_sub ha0 t]

/-- Normalizing a ban-prefix bracket by the initial count to the power
`θ + 1` removes the stock normalization completely. -/
theorem roundBanCandV_prefix_bracket_mul_initial_pow
    {K : ℕ} {a g θ R : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hg0 : 0 < g) (hθ : 0 < θ) (hR : 0 < R)
    {s : ℕ} (hsK : s < K) {t : ℕ} (hts : t < s) :
    roundBracket a g θ t (roundBanCandV K a g θ R s) *
        (roundBanCandV K a g θ R s 0) ^ (θ + 1) =
      a ^ t * roundBanD a g θ t := by
  have hV0 : roundBanCandV K a g θ R s 0 =
      a ^ s * (R / roundPeakD K a g θ s) := by
    rw [roundBanCandV_of_ban (K := K) a g θ R s (by omega) (Nat.zero_le s)]
    simp
  have hC : 0 < a ^ s * (R / roundPeakD K a g θ s) :=
    mul_pos (pow_pos ha0 s)
      (div_pos hR (roundPeakD_pos ha0 ha1 hg0 s))
  rw [roundBracket_roundBanCandV_prefix_eq ha0 ha1 hg0 hθ hR hsK hts, hV0]
  calc
    (a ^ s * (R / roundPeakD K a g θ s)) ^ (-(θ + 1)) *
          (a ^ t * roundBanD a g θ t) *
        (a ^ s * (R / roundPeakD K a g θ s)) ^ (θ + 1) =
      ((a ^ s * (R / roundPeakD K a g θ s)) ^ (-(θ + 1)) *
        (a ^ s * (R / roundPeakD K a g θ s)) ^ (θ + 1)) *
          (a ^ t * roundBanD a g θ t) := by ring
    _ = a ^ t * roundBanD a g θ t := by
      rw [rpow_neg_mul_rpow_self hC, one_mul]

/-- The same exact normalized bracket law for the canonical optimal plan. -/
theorem roundOptimalPlan_prefix_bracket_mul_initial_pow
    {K : ℕ} {a g θ R : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hg0 : 0 < g) (hg1 : g < 1)
    (hθ : 0 < θ) (hR : 0 < R) (hK : 1 ≤ K)
    {t : ℕ} (ht : t < roundOptimalBan K a g θ) :
    roundBracket a g θ t (roundOptimalPlan K a g θ R) *
        (roundOptimalPlan K a g θ R 0) ^ (θ + 1) =
      a ^ t * roundBanD a g θ t := by
  have hsK : roundOptimalBan K a g θ < K :=
    (roundOptimalBan_spec ha0 ha1 hg0 hg1 hθ hK).1
  simpa only [roundOptimalPlan] using
    (roundBanCandV_prefix_bracket_mul_initial_pow
      (K := K) (a := a) (g := g) (θ := θ) (R := R)
      ha0 ha1 hg0 hθ hR hsK ht)

/-- **Optimal price coupled to the initial coordinate.**  On every positive
horizon, the optimal price `loss / R` times the initial count to the power
`θ + 1` is exactly the ban-prefix cumulative weight `roundBanH` at the
canonical ban. -/
theorem roundOptimalLoss_div_stock_mul_initial_coordinate_pow
    {K : ℕ} {a g θ R : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hg0 : 0 < g) (hg1 : g < 1)
    (hθ : 0 < θ) (hR : 0 < R) (hK : 1 ≤ K) :
    (roundOptimalLoss K a g θ R / R) *
        (roundOptimalPlan K a g θ R 0) ^ (θ + 1) =
      roundBanH a g θ (roundOptimalBan K a g θ) := by
  let s := roundOptimalBan K a g θ
  have hsK : s < K := (roundOptimalBan_spec ha0 ha1 hg0 hg1 hθ hK).1
  have hprice : roundMarginal a g θ (roundOptimalPlan K a g θ R) s =
      roundOptimalLoss K a g θ R / R := by
    simp only [s]
    rw [SafeAgents.TwoRates.PlanPriceCoordinateAccounting.roundOptimalLoss_eq_optimalBan_marginal_mul_stock
      ha0 ha1 hg0 hg1 hθ hR hK]
    field_simp [hR.ne']
  have hmarg : roundMarginal a g θ (roundOptimalPlan K a g θ R) s =
      (a ^ s * (R / roundPeakD K a g θ s)) ^ (-(θ + 1)) *
        roundBanH a g θ s := by
    simpa only [roundOptimalPlan, s] using
      (roundMarginal_roundBanCandV_of_ban
        (K := K) (a := a) (g := g) (θ := θ) (R := R)
        ha0 ha1 hg0 hθ hR hsK s le_rfl)
  have hV0 : roundOptimalPlan K a g θ R 0 =
      a ^ s * (R / roundPeakD K a g θ s) := by
    simp only [roundOptimalPlan, s]
    rw [roundBanCandV_of_ban (K := K) a g θ R s (by omega) (Nat.zero_le s)]
    simp [s]
  have hC : 0 < a ^ s * (R / roundPeakD K a g θ s) :=
    mul_pos (pow_pos ha0 s)
      (div_pos hR (roundPeakD_pos ha0 ha1 hg0 s))
  change (roundOptimalLoss K a g θ R / R) *
    (roundOptimalPlan K a g θ R 0) ^ (θ + 1) = roundBanH a g θ s
  rw [← hprice, hmarg, hV0]
  calc
    (a ^ s * (R / roundPeakD K a g θ s)) ^ (-(θ + 1)) *
          roundBanH a g θ s *
        (a ^ s * (R / roundPeakD K a g θ s)) ^ (θ + 1) =
      ((a ^ s * (R / roundPeakD K a g θ s)) ^ (-(θ + 1)) *
        (a ^ s * (R / roundPeakD K a g θ s)) ^ (θ + 1)) *
          roundBanH a g θ s := by ring
    _ = roundBanH a g θ s := by
      rw [rpow_neg_mul_rpow_self hC, one_mul]

/-- On stable horizons, a one-step extension leaves the normalized prefix
bracket unchanged at every date before the common first crossing. -/
theorem roundOptimalPlan_prefix_bracket_mul_initial_pow_succ_eq_of_stable
    {K t : ℕ} {a g θ R : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hg0 : 0 < g) (hg1 : g < 1)
    (hθ : 0 < θ) (hR : 0 < R) (hK : 1 ≤ K)
    (hsK : roundFirstBanCrossing a g θ < K)
    (ht : t < roundFirstBanCrossing a g θ) :
    roundBracket a g θ t (roundOptimalPlan (K + 1) a g θ R) *
        (roundOptimalPlan (K + 1) a g θ R 0) ^ (θ + 1) =
      roundBracket a g θ t (roundOptimalPlan K a g θ R) *
        (roundOptimalPlan K a g θ R 0) ^ (θ + 1) := by
  have hbanK : roundOptimalBan K a g θ = roundFirstBanCrossing a g θ :=
    roundOptimalBan_eq_firstBanCrossing_of_lt hsK
  have hbanSucc : roundOptimalBan (K + 1) a g θ = roundFirstBanCrossing a g θ :=
    roundOptimalBan_eq_firstBanCrossing_of_lt (by omega)
  have htK : t < roundOptimalBan K a g θ := by rwa [hbanK]
  have htSucc : t < roundOptimalBan (K + 1) a g θ := by rwa [hbanSucc]
  rw [roundOptimalPlan_prefix_bracket_mul_initial_pow
      ha0 ha1 hg0 hg1 hθ hR (by omega) htSucc,
    roundOptimalPlan_prefix_bracket_mul_initial_pow
      ha0 ha1 hg0 hg1 hθ hR hK htK]

/-- On stable horizons, a one-step extension also leaves the optimal price
normalized by the initial coordinate unchanged. -/
theorem roundOptimalLoss_div_stock_mul_initial_coordinate_pow_succ_eq_of_stable
    {K : ℕ} {a g θ R : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hg0 : 0 < g) (hg1 : g < 1)
    (hθ : 0 < θ) (hR : 0 < R) (hK : 1 ≤ K)
    (hsK : roundFirstBanCrossing a g θ < K) :
    (roundOptimalLoss (K + 1) a g θ R / R) *
        (roundOptimalPlan (K + 1) a g θ R 0) ^ (θ + 1) =
      (roundOptimalLoss K a g θ R / R) *
        (roundOptimalPlan K a g θ R 0) ^ (θ + 1) := by
  have hbanK : roundOptimalBan K a g θ = roundFirstBanCrossing a g θ :=
    roundOptimalBan_eq_firstBanCrossing_of_lt hsK
  have hbanSucc : roundOptimalBan (K + 1) a g θ = roundFirstBanCrossing a g θ :=
    roundOptimalBan_eq_firstBanCrossing_of_lt (by omega)
  rw [roundOptimalLoss_div_stock_mul_initial_coordinate_pow
      ha0 ha1 hg0 hg1 hθ hR (by omega),
    roundOptimalLoss_div_stock_mul_initial_coordinate_pow
      ha0 ha1 hg0 hg1 hθ hR hK,
    hbanK, hbanSucc]

end SafeAgents.TwoRates.PlanHorizonExchangePrice
