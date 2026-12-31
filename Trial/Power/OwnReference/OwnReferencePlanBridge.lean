import Trial.Power.OwnReference.TwoRatesBridge
import Trial.Power.Axioms.PlanValueMonotonicity
import Trial.Power.Axioms.TwoRatesRoundClosedForms
import Trial.Power.Axioms.CrossTupleCumulativeUse

/-!
# Bridge from the stock own-reference to the two-rates optimal round plan

The pure `hold` and `use` count profiles of the five-state stock chain are
three-round plans of the two-rates model with count factor `a = γh ^ ζ`.
Their total uses are `4 - a - a^2` and `3 - a`.  Consequently the canonical
least-loss three-round plan has loss no greater than either pure stock loss,
and the own reference at every mixed behaviour `x ∈ [0, 1]` is bounded above
by the canonical optimal long-term power `roundOptimalL`.

The bound is strict at the explicit rational tuples
`(γh, ζ, γr, η) = (15/16, 1, 1/16, 1)` and `(15/16, 1, 1/16, 3)`:
the three-round optimal losses are `4761/8944` and
`24010000/174676879`, both strictly below the corresponding pure stock
losses, so the stock own reference is strictly below their negative binary
logarithms.  Every stock own fixed point lies in `[0, 1]`, so the bridge
also applies to the reference at any own-reference fixed point.
-/

namespace SafeAgents.StockChain.OwnFixedPoint.PlanBridge

open Finset SafeAgents SafeAgents.TwoRates
open SafeAgents.StockChain.OwnFixedPoint.SmallBeta
open SafeAgents.StockChain.OwnFixedPoint.SoftComparison

variable {γh ζ γr η x : ℝ}

/-! ## Total uses of the two pure stock profiles -/

/-- Total use of the pure hold profile with count factor `γh ^ ζ`. -/
theorem roundTotalUse_three_stockChainHoldProfile (γh ζ : ℝ) :
    roundTotalUse (γh ^ ζ) 3 (stockChainHoldProfile γh ζ) =
      4 - γh ^ ζ - (γh ^ ζ) ^ 2 := by
  simp [roundTotalUse, Finset.sum_range_succ, stockChainHoldProfile]
  ring

/-- Total use of the pure use profile with count factor `γh ^ ζ`. -/
theorem roundTotalUse_three_stockChainUseProfile (γh ζ : ℝ) :
    roundTotalUse (γh ^ ζ) 3 (stockChainUseProfile γh ζ) =
      3 - γh ^ ζ := by
  simp [roundTotalUse, Finset.sum_range_succ, stockChainUseProfile]
  ring

/-! ## The stock profiles as three-round plans -/

/-- When `0 < γh < 1` and `0 < ζ`, the pure hold profile is a three-round
two-rates plan with count factor `a = γh ^ ζ` and stock `4 - a - a^2`. -/
theorem stockChainHoldProfile_roundPlan (hγh0 : 0 < γh) (hγh1 : γh < 1)
    (hζ : 0 < ζ) :
    RoundPlan 3 (γh ^ ζ) (4 - γh ^ ζ - (γh ^ ζ) ^ 2)
      (stockChainHoldProfile γh ζ) := by
  have ha0 : 0 < γh ^ ζ := Real.rpow_pos_of_pos hγh0 ζ
  have ha1 : γh ^ ζ < 1 := Real.rpow_lt_one hγh0.le hγh1 hζ
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [stockChainHoldProfile]
  · intro t ht
    interval_cases t <;> simp [stockChainHoldProfile] <;> linarith
  · intro t ht
    interval_cases t
    · simp [stockChainHoldProfile]
      have hprod : 0 < (1 + γh ^ ζ) * (1 - γh ^ ζ) :=
        mul_pos (by linarith) (by linarith)
      nlinarith [hprod]
    · simp [stockChainHoldProfile]
      linarith
    · simp [stockChainHoldProfile]
  · change roundTotalUse (γh ^ ζ) 3 (stockChainHoldProfile γh ζ) ≤
      4 - γh ^ ζ - (γh ^ ζ) ^ 2
    rw [roundTotalUse_three_stockChainHoldProfile]

/-- When `0 < γh < 1` and `0 < ζ`, the pure use profile is a three-round
two-rates plan with count factor `a = γh ^ ζ` and stock `4 - a - a^2`. -/
theorem stockChainUseProfile_roundPlan (hγh0 : 0 < γh) (hγh1 : γh < 1)
    (hζ : 0 < ζ) :
    RoundPlan 3 (γh ^ ζ) (4 - γh ^ ζ - (γh ^ ζ) ^ 2)
      (stockChainUseProfile γh ζ) := by
  have ha0 : 0 < γh ^ ζ := Real.rpow_pos_of_pos hγh0 ζ
  have ha1 : γh ^ ζ < 1 := Real.rpow_lt_one hγh0.le hγh1 hζ
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [stockChainUseProfile]
  · intro t ht
    interval_cases t <;> simp [stockChainUseProfile] <;> linarith
  · intro t ht
    interval_cases t
    · simp [stockChainUseProfile]
    · simp [stockChainUseProfile]
      linarith
    · simp [stockChainUseProfile]
  · change roundTotalUse (γh ^ ζ) 3 (stockChainUseProfile γh ζ) ≤
      4 - γh ^ ζ - (γh ^ ζ) ^ 2
    rw [roundTotalUse_three_stockChainUseProfile]
    have hprod : 0 ≤ (1 - γh ^ ζ) * (1 + γh ^ ζ) :=
      mul_nonneg (by linarith) (by linarith)
    nlinarith [hprod]

/-! ## The canonical optimal loss dominates the pure stock losses -/

/-- The two-rates optimal three-round loss is at most the pure hold loss at
count factor `a = γh ^ ζ` and stock `4 - a - a^2`. -/
theorem roundOptimalLoss_le_stockHoldLoss (hγh0 : 0 < γh) (hγh1 : γh < 1)
    (hζ : 0 < ζ) (hγr0 : 0 < γr) (hγr1 : γr < 1) (hθ : 0 < η / ζ) :
    roundOptimalLoss 3 (γh ^ ζ) γr (η / ζ) (4 - γh ^ ζ - (γh ^ ζ) ^ 2) ≤
      stockHoldLoss γh ζ γr η := by
  have ha0 : 0 < γh ^ ζ := Real.rpow_pos_of_pos hγh0 ζ
  have ha1 : γh ^ ζ < 1 := Real.rpow_lt_one hγh0.le hγh1 hζ
  have hR : 0 < 4 - γh ^ ζ - (γh ^ ζ) ^ 2 := by
    have hsq : (γh ^ ζ) ^ 2 < 1 := by
      nlinarith [mul_pos ha0 (sub_pos.mpr ha1), ha1]
    linarith
  have hopt := (roundOptimalPlan_leastLoss (K := 3) (a := γh ^ ζ) (g := γr)
    (θ := η / ζ) (R := 4 - γh ^ ζ - (γh ^ ζ) ^ 2)
    ha0 ha1 hγr0 hγr1 hθ hR (by norm_num)).2
    (stockChainHoldProfile γh ζ) (stockChainHoldProfile_roundPlan hγh0 hγh1 hζ)
  have hL : roundLoss γr (η / ζ) 3 (stockChainHoldProfile γh ζ) =
      roundLossThrough γr (η / ζ) 2 (stockChainHoldProfile γh ζ) := rfl
  rw [hL, roundLossThrough_stockChainHoldProfile] at hopt
  rw [stockHoldLoss_eq_ownStartHoldLoss]
  exact hopt

/-- The two-rates optimal three-round loss is at most the pure use loss at
count factor `a = γh ^ ζ` and stock `4 - a - a^2`. -/
theorem roundOptimalLoss_le_stockUseLoss (hγh0 : 0 < γh) (hγh1 : γh < 1)
    (hζ : 0 < ζ) (hγr0 : 0 < γr) (hγr1 : γr < 1) (hθ : 0 < η / ζ) :
    roundOptimalLoss 3 (γh ^ ζ) γr (η / ζ) (4 - γh ^ ζ - (γh ^ ζ) ^ 2) ≤
      stockUseLoss γh ζ γr η := by
  have ha0 : 0 < γh ^ ζ := Real.rpow_pos_of_pos hγh0 ζ
  have ha1 : γh ^ ζ < 1 := Real.rpow_lt_one hγh0.le hγh1 hζ
  have hR : 0 < 4 - γh ^ ζ - (γh ^ ζ) ^ 2 := by
    have hsq : (γh ^ ζ) ^ 2 < 1 := by
      nlinarith [mul_pos ha0 (sub_pos.mpr ha1), ha1]
    linarith
  have hopt := (roundOptimalPlan_leastLoss (K := 3) (a := γh ^ ζ) (g := γr)
    (θ := η / ζ) (R := 4 - γh ^ ζ - (γh ^ ζ) ^ 2)
    ha0 ha1 hγr0 hγr1 hθ hR (by norm_num)).2
    (stockChainUseProfile γh ζ) (stockChainUseProfile_roundPlan hγh0 hγh1 hζ)
  have hL : roundLoss γr (η / ζ) 3 (stockChainUseProfile γh ζ) =
      roundLossThrough γr (η / ζ) 2 (stockChainUseProfile γh ζ) := rfl
  rw [hL, roundLossThrough_stockChainUseProfile] at hopt
  rw [stockUseLoss_eq_ownStartUseLoss]
  exact hopt

/-! ## The own reference is bounded by the optimal long-term power -/

/-- General convex-mixture step: a strict lower bound of both endpoints is a
strict lower bound of every mixture with weights `x` and `1 - x`, `x ∈ [0,1]`. -/
private theorem strict_convex_combo_gt {L H U x : ℝ} (hH : L < H) (hU : L < U)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    L < x * H + (1 - x) * U := by
  by_cases hx : x = 0
  · subst x
    norm_num
    exact hU
  · have hxpos : 0 < x := lt_of_le_of_ne hx0 (Ne.symm hx)
    have h1 : 0 < x * (H - L) := mul_pos hxpos (sub_pos.mpr hH)
    have h2 : 0 ≤ (1 - x) * (U - L) :=
      mul_nonneg (by linarith) (sub_pos.mpr hU).le
    nlinarith [h1, h2]

/-- The own-reference loss is at least the canonical optimal three-round
loss for every mixed behaviour `x ∈ [0, 1]`. -/
theorem roundOptimalLoss_le_stockOwnLoss (hγh0 : 0 < γh) (hγh1 : γh < 1)
    (hζ : 0 < ζ) (hγr0 : 0 < γr) (hγr1 : γr < 1) (hθ : 0 < η / ζ)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    roundOptimalLoss 3 (γh ^ ζ) γr (η / ζ) (4 - γh ^ ζ - (γh ^ ζ) ^ 2) ≤
      stockOwnLoss γh ζ γr η x := by
  have hH := roundOptimalLoss_le_stockHoldLoss (γh := γh) (ζ := ζ) (γr := γr)
    (η := η) hγh0 hγh1 hζ hγr0 hγr1 hθ
  have hU := roundOptimalLoss_le_stockUseLoss (γh := γh) (ζ := ζ) (γr := γr)
    (η := η) hγh0 hγh1 hζ hγr0 hγr1 hθ
  have h1 : x * roundOptimalLoss 3 (γh ^ ζ) γr (η / ζ)
      (4 - γh ^ ζ - (γh ^ ζ) ^ 2) ≤ x * stockHoldLoss γh ζ γr η :=
    mul_le_mul_of_nonneg_left hH hx0
  have h2 : (1 - x) * roundOptimalLoss 3 (γh ^ ζ) γr (η / ζ)
      (4 - γh ^ ζ - (γh ^ ζ) ^ 2) ≤ (1 - x) * stockUseLoss γh ζ γr η :=
    mul_le_mul_of_nonneg_left hU (by linarith)
  have hsum : roundOptimalLoss 3 (γh ^ ζ) γr (η / ζ)
      (4 - γh ^ ζ - (γh ^ ζ) ^ 2) =
      x * roundOptimalLoss 3 (γh ^ ζ) γr (η / ζ)
        (4 - γh ^ ζ - (γh ^ ζ) ^ 2) +
      (1 - x) * roundOptimalLoss 3 (γh ^ ζ) γr (η / ζ)
        (4 - γh ^ ζ - (γh ^ ζ) ^ 2) := by ring
  rw [hsum, stockOwnLoss]
  linarith

/-- `roundOptimalL` is minus the binary logarithm of `roundOptimalLoss`. -/
theorem roundOptimalL_eq_neg_logb (K : ℕ) (a g θ R : ℝ) :
    roundOptimalL K a g θ R = -Real.logb 2 (roundOptimalLoss K a g θ R) := rfl

/-- **Bridge theorem**: for `0 < γh < 1`, `0 < ζ`, `0 < η / ζ`, `0 < γr < 1`
and every `x ∈ [0, 1]`, the stock own reference is at most the canonical
three-round optimal long-term power of the two-rates model at count factor
`γh ^ ζ` and stock `4 - γh ^ ζ - (γh ^ ζ)^2`. -/
theorem stockOwnRef_le_roundOptimalL (hγh0 : 0 < γh) (hγh1 : γh < 1)
    (hζ : 0 < ζ) (hγr0 : 0 < γr) (hγr1 : γr < 1) (hθ : 0 < η / ζ)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    stockOwnRef γh ζ γr η x ≤
      roundOptimalL 3 (γh ^ ζ) γr (η / ζ) (4 - γh ^ ζ - (γh ^ ζ) ^ 2) := by
  have ha0 : 0 < γh ^ ζ := Real.rpow_pos_of_pos hγh0 ζ
  have ha1 : γh ^ ζ < 1 := Real.rpow_lt_one hγh0.le hγh1 hζ
  have hR : 0 < 4 - γh ^ ζ - (γh ^ ζ) ^ 2 := by
    have hsq : (γh ^ ζ) ^ 2 < 1 := by
      nlinarith [mul_pos ha0 (sub_pos.mpr ha1), ha1]
    linarith
  have hloss := roundOptimalLoss_le_stockOwnLoss (γh := γh) (ζ := ζ) (γr := γr)
    (η := η) (x := x) hγh0 hγh1 hζ hγr0 hγr1 hθ hx0 hx1
  have hHpos : 0 < stockHoldLoss γh ζ γr η :=
    stockHoldLoss_pos hγh0.le hγr0.le
  have hUpos : 0 < stockUseLoss γh ζ γr η :=
    stockUseLoss_pos hγh0.le hγr0.le
  have hOwnPos : 0 < stockOwnLoss γh ζ γr η x := by
    unfold stockOwnLoss
    have hmin : 0 < min (stockHoldLoss γh ζ γr η) (stockUseLoss γh ζ γr η) :=
      lt_min hHpos hUpos
    have hA : x * min (stockHoldLoss γh ζ γr η) (stockUseLoss γh ζ γr η) ≤
        x * stockHoldLoss γh ζ γr η :=
      mul_le_mul_of_nonneg_left (min_le_left _ _) hx0
    have hB : (1 - x) * min (stockHoldLoss γh ζ γr η) (stockUseLoss γh ζ γr η) ≤
        (1 - x) * stockUseLoss γh ζ γr η :=
      mul_le_mul_of_nonneg_left (min_le_right _ _) (by linarith)
    have hsum : x * min (stockHoldLoss γh ζ γr η) (stockUseLoss γh ζ γr η) +
        (1 - x) * min (stockHoldLoss γh ζ γr η) (stockUseLoss γh ζ γr η) =
        min (stockHoldLoss γh ζ γr η) (stockUseLoss γh ζ γr η) := by ring
    linarith
  have hOptPos : 0 < roundOptimalLoss 3 (γh ^ ζ) γr (η / ζ)
      (4 - γh ^ ζ - (γh ^ ζ) ^ 2) :=
    roundOptimalLoss_pos ha0 ha1 hγr0 hγr1 hθ hR (by norm_num)
  have hlog : Real.logb 2 (roundOptimalLoss 3 (γh ^ ζ) γr (η / ζ)
      (4 - γh ^ ζ - (γh ^ ζ) ^ 2)) ≤
      Real.logb 2 (stockOwnLoss γh ζ γr η x) :=
    (Real.logb_le_logb (by norm_num) hOptPos hOwnPos).2 hloss
  rw [roundOptimalL_eq_neg_logb]
  unfold stockOwnRef
  linarith

/-- Any stock own fixed point lies in `[0, 1]`, so its own reference is
bounded by the canonical three-round optimal long-term power. -/
theorem stockOwnFixedPoint_ref_le_roundOptimalL (hγh0 : 0 < γh) (hγh1 : γh < 1)
    (hζ : 0 < ζ) (hγr0 : 0 < γr) (hγr1 : γr < 1) (hθ : 0 < η / ζ)
    {β : ℝ} {x : ℝ} (hfix : stockOwnFixedPoint γh ζ γr η β x) :
    stockOwnRef γh ζ γr η x ≤
      roundOptimalL 3 (γh ^ ζ) γr (η / ζ) (4 - γh ^ ζ - (γh ^ ζ) ^ 2) := by
  have hx01 : x ∈ Set.Icc (0 : ℝ) 1 := by
    constructor
    · rw [hfix, stockOwnNext_eq_stockLogistic_gap]
      exact (NoDiscount.stockLogistic_pos _).le
    · rw [hfix, stockOwnNext_eq_stockLogistic_gap]
      exact (NoDiscount.stockLogistic_lt_one _).le
  exact stockOwnRef_le_roundOptimalL hγh0 hγh1 hζ hγr0 hγr1 hθ hx01.1 hx01.2

/-! ## Explicit rational slices -/

/-- At `(a, g, θ, R) = (15/16, 1/16, 1, 559/256)` the canonical optimal
three-round loss is `4761 / 8944`. -/
theorem roundOptimalLoss_fifteen :
    roundOptimalLoss 3 (15 / 16 : ℝ) (1 / 16 : ℝ) 1 (559 / 256 : ℝ) =
      4761 / 8944 := by
  have hban : roundOptimalBan 3 (15 / 16 : ℝ) (1 / 16 : ℝ) 1 = 0 :=
    roundOptimalBan_eq_zero_of_threshold_lt
      CrossThetaCumulativeUse.threshold_theta_one
  unfold roundOptimalLoss roundOptimalPlan
  rw [hban]
  rw [roundBanCandV_zero 3 (15 / 16 : ℝ) (1 / 16 : ℝ) 1 (559 / 256 : ℝ) (by norm_num)]
  rw [roundLoss_roundCandV_eq_rpow (K := 3) (a := (15 / 16 : ℝ)) (g := (1 / 16 : ℝ))
    (θ := 1) (R := (559 / 256 : ℝ)) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)]
  rw [CrossThetaCumulativeUse.D_theta_one]
  norm_num [Real.rpow_neg_one, Real.rpow_two]

/-- The pure hold loss at `(15/16, 1, 1/16, 1)` is `8735 / 15872`. -/
theorem stockHoldLoss_fifteen :
    stockHoldLoss (15 / 16 : ℝ) 1 (1 / 16 : ℝ) 1 = 8735 / 15872 := by
  unfold stockHoldLoss stockHoldTailLoss stockStartCount
  norm_num [Real.rpow_neg_one]

/-- The pure use loss at `(15/16, 1, 1/16, 1)` is `4623 / 7936`. -/
theorem stockUseLoss_fifteen :
    stockUseLoss (15 / 16 : ℝ) 1 (1 / 16 : ℝ) 1 = 4623 / 7936 := by
  unfold stockUseLoss stockUseTailLoss stockStartCount
  norm_num [Real.rpow_neg_one]

/-- Exact mixed own loss at `(15/16, 1, 1/16, 1)`. -/
theorem stockOwnLoss_fifteen (x : ℝ) :
    stockOwnLoss (15 / 16 : ℝ) 1 (1 / 16 : ℝ) 1 x =
      x * (8735 / 15872) + (1 - x) * (4623 / 7936) := by
  unfold stockOwnLoss
  rw [stockHoldLoss_fifteen, stockUseLoss_fifteen]

theorem stockHoldLoss_fifteen_gt :
    (4761 : ℝ) / 8944 < stockHoldLoss (15 / 16 : ℝ) 1 (1 / 16 : ℝ) 1 := by
  rw [stockHoldLoss_fifteen]
  norm_num

theorem stockUseLoss_fifteen_gt :
    (4761 : ℝ) / 8944 < stockUseLoss (15 / 16 : ℝ) 1 (1 / 16 : ℝ) 1 := by
  rw [stockUseLoss_fifteen]
  norm_num

/-- **Strict explicit bridge**: at `γh = 15/16, ζ = 1, γr = 1/16, η = 1` and
every `x ∈ [0, 1]`, the stock own reference is strictly below the canonical
optimal three-round long-term power. -/
theorem stockOwnRef_fifteen_lt_roundOptimalL (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    stockOwnRef (15 / 16 : ℝ) 1 (1 / 16 : ℝ) 1 x <
      roundOptimalL 3 (15 / 16 : ℝ) (1 / 16 : ℝ) 1 (559 / 256 : ℝ) := by
  have hStr : (4761 : ℝ) / 8944 <
      stockOwnLoss (15 / 16 : ℝ) 1 (1 / 16 : ℝ) 1 x := by
    rw [stockOwnLoss_fifteen]
    have hH' : (4761 : ℝ) / 8944 < 8735 / 15872 := by norm_num
    have hU' : (4761 : ℝ) / 8944 < 4623 / 7936 := by norm_num
    exact strict_convex_combo_gt hH' hU' hx0 hx1
  have hOwnPos : 0 < stockOwnLoss (15 / 16 : ℝ) 1 (1 / 16 : ℝ) 1 x := by
    rw [stockOwnLoss_fifteen]
    have hHpos : 0 < (8735 : ℝ) / 15872 := by norm_num
    have hUpos : 0 < (4623 : ℝ) / 7936 := by norm_num
    by_cases hx : x = 0
    · subst x; norm_num
    · have hxpos : 0 < x := lt_of_le_of_ne hx0 (Ne.symm hx)
      have h1 : 0 < x * (8735 / 15872) := mul_pos hxpos hHpos
      have h2 : 0 ≤ (1 - x) * (4623 / 7936) :=
        mul_nonneg (by linarith) hUpos.le
      nlinarith [h1, h2]
  have hOptPos : 0 < (4761 : ℝ) / 8944 := by norm_num
  have hlog := (Real.logb_lt_logb_iff (by norm_num : (1 : ℝ) < 2) hOptPos hOwnPos).2 hStr
  rw [roundOptimalL_eq_neg_logb, roundOptimalLoss_fifteen]
  unfold stockOwnRef
  linarith

/-- The same strict bound written directly as a negative binary logarithm. -/
theorem stockOwnRef_fifteen_lt_logb (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    stockOwnRef (15 / 16 : ℝ) 1 (1 / 16 : ℝ) 1 x <
      -Real.logb 2 ((4761 : ℝ) / 8944) := by
  have h := stockOwnRef_fifteen_lt_roundOptimalL x hx0 hx1
  rwa [roundOptimalL_eq_neg_logb, roundOptimalLoss_fifteen] at h

/-- At `(a, g, θ, R) = (15/16, 1/16, 3, 559/256)` the canonical optimal
three-round loss is `24010000 / 174676879`. -/
theorem roundOptimalLoss_fifteen_theta3 :
    roundOptimalLoss 3 (15 / 16 : ℝ) (1 / 16 : ℝ) 3 (559 / 256 : ℝ) =
      24010000 / 174676879 := by
  have hban : roundOptimalBan 3 (15 / 16 : ℝ) (1 / 16 : ℝ) 3 = 0 :=
    roundOptimalBan_eq_zero_of_threshold_lt
      CrossThetaCumulativeUse.threshold_theta_three
  unfold roundOptimalLoss roundOptimalPlan
  rw [hban]
  rw [roundBanCandV_zero 3 (15 / 16 : ℝ) (1 / 16 : ℝ) 3 (559 / 256 : ℝ) (by norm_num)]
  rw [roundLoss_roundCandV_eq_rpow (K := 3) (a := (15 / 16 : ℝ)) (g := (1 / 16 : ℝ))
    (θ := 3) (R := (559 / 256 : ℝ)) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)]
  rw [CrossThetaCumulativeUse.D_theta_three]
  norm_num [Real.rpow_neg_natCast, Real.rpow_natCast]

/-- The pure hold loss at `(15/16, 1, 1/16, 3)` is `8942687 / 61011968`. -/
theorem stockHoldLoss_fifteen_theta3 :
    stockHoldLoss (15 / 16 : ℝ) 1 (1 / 16 : ℝ) 3 = 8942687 / 61011968 := by
  unfold stockHoldLoss stockHoldTailLoss stockStartCount
  norm_num [Real.rpow_neg_natCast, Real.rpow_natCast]

/-- The pure use loss at `(15/16, 1, 1/16, 3)` is `1555023 / 7626496`. -/
theorem stockUseLoss_fifteen_theta3 :
    stockUseLoss (15 / 16 : ℝ) 1 (1 / 16 : ℝ) 3 = 1555023 / 7626496 := by
  unfold stockUseLoss stockUseTailLoss stockStartCount
  norm_num [Real.rpow_neg_natCast, Real.rpow_natCast]

theorem stockHoldLoss_fifteen_theta3_gt :
    (24010000 : ℝ) / 174676879 <
      stockHoldLoss (15 / 16 : ℝ) 1 (1 / 16 : ℝ) 3 := by
  rw [stockHoldLoss_fifteen_theta3]
  norm_num

theorem stockUseLoss_fifteen_theta3_gt :
    (24010000 : ℝ) / 174676879 <
      stockUseLoss (15 / 16 : ℝ) 1 (1 / 16 : ℝ) 3 := by
  rw [stockUseLoss_fifteen_theta3]
  norm_num

/-- **Strict explicit bridge at exponent three**: at
`γh = 15/16, ζ = 1, γr = 1/16, η = 3` and every `x ∈ [0, 1]`, the stock own
reference is strictly below the canonical optimal three-round long-term
power. -/
theorem stockOwnRef_fifteen_theta3_lt_roundOptimalL (x : ℝ) (hx0 : 0 ≤ x)
    (hx1 : x ≤ 1) :
    stockOwnRef (15 / 16 : ℝ) 1 (1 / 16 : ℝ) 3 x <
      roundOptimalL 3 (15 / 16 : ℝ) (1 / 16 : ℝ) 3 (559 / 256 : ℝ) := by
  have hStr : (24010000 : ℝ) / 174676879 <
      stockOwnLoss (15 / 16 : ℝ) 1 (1 / 16 : ℝ) 3 x := by
    unfold stockOwnLoss
    exact strict_convex_combo_gt stockHoldLoss_fifteen_theta3_gt
      stockUseLoss_fifteen_theta3_gt hx0 hx1
  have hOwnPos : 0 < stockOwnLoss (15 / 16 : ℝ) 1 (1 / 16 : ℝ) 3 x := by
    unfold stockOwnLoss
    have hHpos : 0 < stockHoldLoss (15 / 16 : ℝ) 1 (1 / 16 : ℝ) 3 := by
      rw [stockHoldLoss_fifteen_theta3]; norm_num
    have hUpos : 0 < stockUseLoss (15 / 16 : ℝ) 1 (1 / 16 : ℝ) 3 := by
      rw [stockUseLoss_fifteen_theta3]; norm_num
    by_cases hx : x = 0
    · subst x; norm_num; exact hUpos
    · have hxpos : 0 < x := lt_of_le_of_ne hx0 (Ne.symm hx)
      have h1 : 0 < x * stockHoldLoss (15 / 16 : ℝ) 1 (1 / 16 : ℝ) 3 :=
        mul_pos hxpos hHpos
      have h2 : 0 ≤ (1 - x) * stockUseLoss (15 / 16 : ℝ) 1 (1 / 16 : ℝ) 3 :=
        mul_nonneg (by linarith) hUpos.le
      nlinarith [h1, h2]
  have hOptPos : 0 < (24010000 : ℝ) / 174676879 := by norm_num
  have hlog := (Real.logb_lt_logb_iff (by norm_num : (1 : ℝ) < 2) hOptPos hOwnPos).2 hStr
  rw [roundOptimalL_eq_neg_logb, roundOptimalLoss_fifteen_theta3]
  unfold stockOwnRef
  linarith

/-- The exponent-three strict bound written directly as a negative binary
logarithm. -/
theorem stockOwnRef_fifteen_theta3_lt_logb (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    stockOwnRef (15 / 16 : ℝ) 1 (1 / 16 : ℝ) 3 x <
      -Real.logb 2 ((24010000 : ℝ) / 174676879) := by
  have h := stockOwnRef_fifteen_theta3_lt_roundOptimalL x hx0 hx1
  rwa [roundOptimalL_eq_neg_logb, roundOptimalLoss_fifteen_theta3] at h

end SafeAgents.StockChain.OwnFixedPoint.PlanBridge
