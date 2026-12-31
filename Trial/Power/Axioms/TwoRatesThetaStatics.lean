import Trial.Power.Axioms.TwoRoundMinimumValueAStatics
import Trial.Power.Axioms.TwoRatesRoundSuffixChoice
import Trial.Power.Axioms.TwoRatesFixedStateFeasibility

/-!
# Comparative statics in the loss exponent on small-stock round problems

For `a ≤ 1`, every count of a feasible round plan is bounded by its total use,
and hence by the stock bound.  If the stock is at most one, increasing `θ`
increases every term `V t ^ (-θ)`.  The resulting comparisons are made directly
between feasible plans, so they do not require a ban/no-ban or critical/crossing
regime hypothesis.
-/

namespace SafeAgents.TwoRates

open Finset

/-- The initial count of a feasible plan is at most its total use when `a ≤ 1`. -/
theorem roundPlan_zero_le_totalUse {K : ℕ} {a R : ℝ} {V : ℕ → ℝ}
    (hV : RoundPlan K a R V) (ha : a ≤ 1) :
    V 0 ≤ roundTotalUse a K V := by
  rw [roundTotalUse_eq hV.1]
  have hsum : 0 ≤ ∑ t ∈ range (K - 1), V (t + 1) := by
    apply Finset.sum_nonneg
    intro t ht
    have htK : t + 1 < K := by
      have := Finset.mem_range.mp ht
      omega
    exact (hV.2.1 (t + 1) htK).le
  exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr ha) hsum)

/-- Every count of a feasible plan is at most its total use when `a ≤ 1`.
The proof applies the initial-count bound to the suffix starting at that date. -/
theorem roundPlan_count_le_totalUse {K : ℕ} {a R : ℝ} {V : ℕ → ℝ}
    (hV : RoundPlan K a R V) (ha : a ≤ 1) {t : ℕ} (ht : t ≤ K) :
    V t ≤ roundTotalUse a K V := by
  have hsuffix := roundPlan_roundSuffix hV ht
  have hzero := roundPlan_zero_le_totalUse hsuffix ha
  have hsplit := roundTotalUse_add_roundSuffix a ht V
  have hpre := roundTotalUse_prefix_nonneg hV ht
  simp only [roundSuffix_apply, Nat.add_zero] at hzero
  linarith

/-- Every count of a feasible plan is at most the stock bound when `a ≤ 1`. -/
theorem roundPlan_count_le_stock {K : ℕ} {a R : ℝ} {V : ℕ → ℝ}
    (hV : RoundPlan K a R V) (ha : a ≤ 1) {t : ℕ} (ht : t ≤ K) :
    V t ≤ R :=
  (roundPlan_count_le_totalUse hV ha ht).trans hV.2.2.2

/-- On a stock bounded by one, the initial count is strictly below one in the
two strict small-stock regimes: stock below one, or at least two rounds. -/
theorem roundPlan_zero_lt_one_of_stock_le_one {K : ℕ} {a R : ℝ} {V : ℕ → ℝ}
    (hV : RoundPlan K a R V) (ha : a < 1) (hR : R ≤ 1)
    (hstrict : R < 1 ∨ 2 ≤ K) : V 0 < 1 := by
  by_cases hRlt : R < 1
  · exact (roundPlan_count_le_stock hV ha.le (t := 0) (by omega)).trans_lt hRlt
  · have hReq : R = 1 := le_antisymm hR (le_of_not_gt hRlt)
    have hK : 2 ≤ K := hstrict.resolve_left hRlt
    subst R
    have hfrom : RoundPlanFrom K a 1 (V 0) V := ⟨hV, rfl⟩
    exact (roundPlanFrom_totalUse_gt ha hK hfrom).trans_le hV.2.2.2

/-- If every count is at most one, increasing the loss exponent increases every
summand of a plan's loss. -/
theorem roundLoss_le_of_theta_le_of_stock_le_one {K : ℕ} {a R g θ₁ θ₂ : ℝ}
    {V : ℕ → ℝ} (hV : RoundPlan K a R V) (ha : a ≤ 1) (hR : R ≤ 1)
    (hg : 0 ≤ g) (hθ : θ₁ ≤ θ₂) :
    roundLoss g θ₁ K V ≤ roundLoss g θ₂ K V := by
  unfold roundLoss
  apply Finset.sum_le_sum
  intro t ht
  have htK : t < K := Finset.mem_range.mp ht
  have hVpos : 0 < V t := hV.2.1 t htK
  have hVle : V t ≤ 1 := (roundPlan_count_le_stock hV ha htK.le).trans hR
  have hpow : V t ^ (-θ₁) ≤ V t ^ (-θ₂) :=
    Real.rpow_le_rpow_of_exponent_ge hVpos hVle (neg_le_neg hθ)
  exact mul_le_mul_of_nonneg_left hpow (pow_nonneg hg t)

/-- If every count is at most one and the initial count is strictly below one,
increasing the loss exponent strictly increases a nonempty plan's loss. -/
theorem roundLoss_lt_of_theta_lt_of_stock_le_one {K : ℕ} {a R g θ₁ θ₂ : ℝ}
    {V : ℕ → ℝ} (hV : RoundPlan K a R V) (ha : a ≤ 1) (hR : R ≤ 1)
    (hg : 0 ≤ g) (hK : 0 < K) (hV0 : V 0 < 1) (hθ : θ₁ < θ₂) :
    roundLoss g θ₁ K V < roundLoss g θ₂ K V := by
  unfold roundLoss
  apply Finset.sum_lt_sum
  · intro t ht
    have htK : t < K := Finset.mem_range.mp ht
    have hVpos : 0 < V t := hV.2.1 t htK
    have hVle : V t ≤ 1 := (roundPlan_count_le_stock hV ha htK.le).trans hR
    have hpow : V t ^ (-θ₁) ≤ V t ^ (-θ₂) :=
      Real.rpow_le_rpow_of_exponent_ge hVpos hVle (neg_le_neg hθ.le)
    exact mul_le_mul_of_nonneg_left hpow (pow_nonneg hg t)
  · refine ⟨0, Finset.mem_range.mpr hK, ?_⟩
    simp only [pow_zero, one_mul]
    exact Real.rpow_lt_rpow_of_exponent_gt (hV.2.1 0 hK) hV0 (neg_lt_neg hθ)

/-- A least-loss plan at the smaller exponent beats every plan at the larger
exponent on a stock bounded by one. -/
theorem roundLeastLoss_loss_le_of_theta_le_of_stock_le_one
    {K : ℕ} {a R g θ₁ θ₂ : ℝ} {V W : ℕ → ℝ}
    (hθ : θ₁ ≤ θ₂) (hg : 0 ≤ g) (ha : a ≤ 1) (hR : R ≤ 1)
    (hV : RoundPlan K a R V)
    (hWleast : ∀ U : ℕ → ℝ, RoundPlan K a R U →
      roundLoss g θ₁ K W ≤ roundLoss g θ₁ K U) :
    roundLoss g θ₁ K W ≤ roundLoss g θ₂ K V :=
  (hWleast V hV).trans (roundLoss_le_of_theta_le_of_stock_le_one hV ha hR hg hθ)

/-- Strict small-stock comparison between a least-loss plan at the smaller
exponent and an arbitrary feasible plan at the larger exponent. -/
theorem roundLeastLoss_loss_lt_of_theta_lt_of_stock_le_one
    {K : ℕ} {a R g θ₁ θ₂ : ℝ} {V W : ℕ → ℝ}
    (hθ : θ₁ < θ₂) (hg : 0 ≤ g) (ha : a ≤ 1) (hR : R ≤ 1)
    (hK : 0 < K) (hV : RoundPlan K a R V) (hV0 : V 0 < 1)
    (hWleast : ∀ U : ℕ → ℝ, RoundPlan K a R U →
      roundLoss g θ₁ K W ≤ roundLoss g θ₁ K U) :
    roundLoss g θ₁ K W < roundLoss g θ₂ K V :=
  (hWleast V hV).trans_lt
    (roundLoss_lt_of_theta_lt_of_stock_le_one hV ha hR hg hK hV0 hθ)

/-- The canonical finite-horizon optimal loss is weakly increasing in `θ`
throughout the small-stock regime `R ≤ 1`. -/
theorem roundOptimalLoss_le_of_theta_le_of_stock_le_one
    {K : ℕ} {a g R θ₁ θ₂ : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hg0 : 0 < g) (hg1 : g < 1)
    (hθ0 : 0 < θ₁) (hθ : θ₁ ≤ θ₂) (hR : 0 < R) (hR1 : R ≤ 1)
    (hK : 1 ≤ K) :
    roundOptimalLoss K a g θ₁ R ≤ roundOptimalLoss K a g θ₂ R := by
  have hθ2 : 0 < θ₂ := hθ0.trans_le hθ
  have hopt₁ := roundOptimalPlan_leastLoss (K := K) (a := a) (g := g)
    (θ := θ₁) (R := R) ha0 ha1 hg0 hg1 hθ0 hR hK
  have hopt₂ := roundOptimalPlan_leastLoss (K := K) (a := a) (g := g)
    (θ := θ₂) (R := R) ha0 ha1 hg0 hg1 hθ2 hR hK
  change roundLoss g θ₁ K (roundOptimalPlan K a g θ₁ R) ≤
    roundLoss g θ₂ K (roundOptimalPlan K a g θ₂ R)
  exact roundLeastLoss_loss_le_of_theta_le_of_stock_le_one
    hθ hg0.le ha1.le hR1 hopt₂.1 hopt₁.2

/-- The canonical finite-horizon optimal loss is strictly increasing in `θ`
when `R < 1`, and also when `R = 1` and the horizon has at least two rounds.
No minimiser-regime restriction is needed. -/
theorem roundOptimalLoss_lt_of_theta_lt_of_stock_le_one
    {K : ℕ} {a g R θ₁ θ₂ : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hg0 : 0 < g) (hg1 : g < 1)
    (hθ0 : 0 < θ₁) (hθ : θ₁ < θ₂) (hR : 0 < R) (hR1 : R ≤ 1)
    (hK : 1 ≤ K) (hstrict : R < 1 ∨ 2 ≤ K) :
    roundOptimalLoss K a g θ₁ R < roundOptimalLoss K a g θ₂ R := by
  have hθ2 : 0 < θ₂ := hθ0.trans hθ
  have hopt₁ := roundOptimalPlan_leastLoss (K := K) (a := a) (g := g)
    (θ := θ₁) (R := R) ha0 ha1 hg0 hg1 hθ0 hR hK
  have hopt₂ := roundOptimalPlan_leastLoss (K := K) (a := a) (g := g)
    (θ := θ₂) (R := R) ha0 ha1 hg0 hg1 hθ2 hR hK
  have hV0 : roundOptimalPlan K a g θ₂ R 0 < 1 :=
    roundPlan_zero_lt_one_of_stock_le_one hopt₂.1 ha1 hR1 hstrict
  change roundLoss g θ₁ K (roundOptimalPlan K a g θ₁ R) <
    roundLoss g θ₂ K (roundOptimalPlan K a g θ₂ R)
  exact roundLeastLoss_loss_lt_of_theta_lt_of_stock_le_one
    hθ hg0.le ha1.le hR1 (by omega) hopt₂.1 hV0 hopt₁.2

/-- The explicit two-round minimum value is weakly increasing in `θ` for
`0 < R ≤ 1`, including across a change of minimiser regime. -/
theorem twoRoundMinimumValue_le_of_theta_le_of_stock_le_one
    {a g R θ₁ θ₂ : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hg0 : 0 < g) (hg1 : g < 1)
    (hθ0 : 0 < θ₁) (hθ : θ₁ ≤ θ₂) (hR : 0 < R) (hR1 : R ≤ 1) :
    twoRoundMinimumValue a R g θ₁ ≤ twoRoundMinimumValue a R g θ₂ := by
  have hθ2 : 0 < θ₂ := hθ0.trans_le hθ
  rw [twoRoundMinimumValue_eq_roundOptimalLoss ha0 ha1 hg0 hg1 hθ0 hR,
    twoRoundMinimumValue_eq_roundOptimalLoss ha0 ha1 hg0 hg1 hθ2 hR]
  exact roundOptimalLoss_le_of_theta_le_of_stock_le_one
    ha0 ha1 hg0 hg1 hθ0 hθ hR hR1 (by omega)

/-- The explicit two-round minimum value is strictly increasing in `θ`
throughout `0 < R ≤ 1`, including across the critical/crossing boundary. -/
theorem twoRoundMinimumValue_lt_of_theta_lt_of_stock_le_one
    {a g R θ₁ θ₂ : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hg0 : 0 < g) (hg1 : g < 1)
    (hθ0 : 0 < θ₁) (hθ : θ₁ < θ₂) (hR : 0 < R) (hR1 : R ≤ 1) :
    twoRoundMinimumValue a R g θ₁ < twoRoundMinimumValue a R g θ₂ := by
  have hθ2 : 0 < θ₂ := hθ0.trans hθ
  rw [twoRoundMinimumValue_eq_roundOptimalLoss ha0 ha1 hg0 hg1 hθ0 hR,
    twoRoundMinimumValue_eq_roundOptimalLoss ha0 ha1 hg0 hg1 hθ2 hR]
  exact roundOptimalLoss_lt_of_theta_lt_of_stock_le_one
    ha0 ha1 hg0 hg1 hθ0 hθ hR hR1 (by omega) (Or.inr (by omega))

end SafeAgents.TwoRates
