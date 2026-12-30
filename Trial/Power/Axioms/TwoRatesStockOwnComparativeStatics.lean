import Trial.Power.Axioms.TwoRatesStockOwnOrder
import Trial.Power.Axioms.TwoRatesStockOwnSoftComparison
import Mathlib.Analysis.MeanInequalitiesPow

/-!
# Comparative statics of the own-reference stock map

The proofs use the expanded own loss
`a * (1 + γr * x) + γr * γr * x * b + γr * (1 + γr) * (1 - x)`,
where `a = (1 + γh ^ ζ) ^ (-(η / ζ))` and `b = 2 ^ (-(η / ζ))`.
On the unit interval all coefficients are nonnegative.  The clipped reference gap is
compared through `stockRefGap_eq_min`.
-/

namespace SafeAgents.StockChain.OwnFixedPoint.ComparativeStatics

open SafeAgents SafeAgents.Constrained SafeAgents.TwoRates SafeAgents.ProposalEval
open SafeAgents.StockChain.OwnFixedPoint.Order
open SafeAgents.StockChain.OwnFixedPoint.SoftComparison
open SafeAgents.StockChain.OwnFixedPoint.NoDiscount

variable {γh ζ γr η β x : ℝ}

/-- The own loss expanded in the two negative powers `a` and `b`. -/
theorem stockOwnLoss_eq_expanded (γh ζ γr η x : ℝ) :
    stockOwnLoss γh ζ γr η x =
      (stockStartCount γh ζ) ^ (-(η / ζ)) * (1 + γr * x) +
        γr * γr * x * (2 : ℝ) ^ (-(η / ζ)) + γr * (1 + γr) * (1 - x) := by
  simp only [stockOwnLoss, stockHoldLoss, stockUseLoss, stockHoldTailLoss,
    stockUseTailLoss]
  ring

/-- The expanded own loss is monotone in its two powers on the unit interval. -/
theorem expanded_stockOwnLoss_le {a₁ a₂ b₁ b₂ γr x : ℝ}
    (hγr : 0 ≤ γr) (hx : x ∈ Set.Icc 0 1) (ha : a₂ ≤ a₁) (hb : b₂ ≤ b₁) :
    a₂ * (1 + γr * x) + γr * γr * x * b₂ + γr * (1 + γr) * (1 - x) ≤
      a₁ * (1 + γr * x) + γr * γr * x * b₁ + γr * (1 + γr) * (1 - x) := by
  have hc₁ : 0 ≤ 1 + γr * x := by
    have := mul_nonneg hγr hx.1
    linarith
  have hc₂ : 0 ≤ γr * γr * x := mul_nonneg (mul_nonneg hγr hγr) hx.1
  exact add_le_add
    (add_le_add (mul_le_mul_of_nonneg_right ha hc₁)
      (mul_le_mul_of_nonneg_left hb hc₂)) le_rfl

/-- A comparison of the two negative powers gives a comparison of own losses. -/
theorem stockOwnLoss_le_of_powers_le {γh₁ γh₂ ζ₁ ζ₂ η₁ η₂ γr x : ℝ}
    (hγr : 0 ≤ γr) (hx : x ∈ Set.Icc 0 1)
    (ha : (stockStartCount γh₂ ζ₂) ^ (-(η₂ / ζ₂)) ≤
      (stockStartCount γh₁ ζ₁) ^ (-(η₁ / ζ₁)))
    (hb : (2 : ℝ) ^ (-(η₂ / ζ₂)) ≤ (2 : ℝ) ^ (-(η₁ / ζ₁))) :
    stockOwnLoss γh₂ ζ₂ γr η₂ x ≤ stockOwnLoss γh₁ ζ₁ γr η₁ x := by
  rw [stockOwnLoss_eq_expanded, stockOwnLoss_eq_expanded]
  exact expanded_stockOwnLoss_le hγr hx ha hb

/-- A comparison of the two negative powers gives a comparison of hold-tail losses. -/
theorem stockHoldTailLoss_le_of_powers_le {γh₁ γh₂ ζ₁ ζ₂ η₁ η₂ γr : ℝ}
    (hγr : 0 ≤ γr)
    (ha : (stockStartCount γh₂ ζ₂) ^ (-(η₂ / ζ₂)) ≤
      (stockStartCount γh₁ ζ₁) ^ (-(η₁ / ζ₁)))
    (hb : (2 : ℝ) ^ (-(η₂ / ζ₂)) ≤ (2 : ℝ) ^ (-(η₁ / ζ₁))) :
    stockHoldTailLoss γh₂ ζ₂ γr η₂ ≤ stockHoldTailLoss γh₁ ζ₁ γr η₁ := by
  unfold stockHoldTailLoss
  exact add_le_add ha (mul_le_mul_of_nonneg_left hb hγr)

/-- Increasing `γh` decreases the first negative power when `ζ ≥ 0` and `η / ζ ≥ 0`. -/
theorem stockStartCount_rpow_neg_div_le_of_gammah_le {γh₁ γh₂ ζ η : ℝ}
    (hγh₁ : 0 ≤ γh₁) (hγh : γh₁ ≤ γh₂) (hζ : 0 ≤ ζ) (hθ : 0 ≤ η / ζ) :
    (stockStartCount γh₂ ζ) ^ (-(η / ζ)) ≤
      (stockStartCount γh₁ ζ) ^ (-(η / ζ)) := by
  have hpow : γh₁ ^ ζ ≤ γh₂ ^ ζ := Real.rpow_le_rpow hγh₁ hγh hζ
  have hA : stockStartCount γh₁ ζ ≤ stockStartCount γh₂ ζ := by
    unfold stockStartCount
    linarith
  exact Real.rpow_le_rpow_of_nonpos (stockStartCount_pos hγh₁) hA (neg_nonpos.mpr hθ)

/-- Increasing `η` decreases both negative powers when `ζ > 0`. -/
theorem stockStartCount_rpow_neg_div_le_of_eta_le {γh ζ η₁ η₂ : ℝ}
    (hγh : 0 ≤ γh) (hζ : 0 < ζ) (hη : η₁ ≤ η₂) :
    (stockStartCount γh ζ) ^ (-(η₂ / ζ)) ≤
      (stockStartCount γh ζ) ^ (-(η₁ / ζ)) := by
  have hθ : η₁ / ζ ≤ η₂ / ζ := by gcongr
  have hA : (1 : ℝ) ≤ stockStartCount γh ζ := by
    unfold stockStartCount
    have := Real.rpow_nonneg hγh ζ
    linarith
  exact Real.rpow_le_rpow_of_exponent_le hA (neg_le_neg hθ)

/-- Increasing `η` decreases the second negative power when `ζ > 0`. -/
theorem two_rpow_neg_div_le_of_eta_le {ζ η₁ η₂ : ℝ}
    (hζ : 0 < ζ) (hη : η₁ ≤ η₂) :
    (2 : ℝ) ^ (-(η₂ / ζ)) ≤ (2 : ℝ) ^ (-(η₁ / ζ)) := by
  have hθ : η₁ / ζ ≤ η₂ / ζ := by gcongr
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (neg_le_neg hθ)

/-- The two-term power-mean inequality gives monotonicity of the first negative
power in `ζ`.  This is the real-exponent form of monotonicity of `ℓ^p` norms. -/
theorem stockStartCount_rpow_neg_div_le_of_zeta_le {γh η ζ₁ ζ₂ : ℝ}
    (hγh : 0 ≤ γh) (hη : 0 ≤ η) (hζ₁ : 0 < ζ₁) (hζ : ζ₁ ≤ ζ₂) :
    (stockStartCount γh ζ₁) ^ (-(η / ζ₁)) ≤
      (stockStartCount γh ζ₂) ^ (-(η / ζ₂)) := by
  have hζ₂ : 0 < ζ₂ := hζ₁.trans_le hζ
  have hA₁ : 0 < stockStartCount γh ζ₁ := stockStartCount_pos hγh
  have hA₂ : 0 < stockStartCount γh ζ₂ := stockStartCount_pos hγh
  have hnorm : (stockStartCount γh ζ₂) ^ (1 / ζ₂) ≤
      (stockStartCount γh ζ₁) ^ (1 / ζ₁) := by
    simpa only [Real.one_rpow, stockStartCount] using
      (Real.rpow_add_rpow_le (a := (1 : ℝ)) (b := γh) (p := ζ₁) (q := ζ₂)
        zero_le_one hγh hζ₁ hζ)
  have h := Real.rpow_le_rpow_of_nonpos
    (Real.rpow_pos_of_pos hA₂ (1 / ζ₂)) hnorm (neg_nonpos.mpr hη)
  rw [← Real.rpow_mul hA₁.le, ← Real.rpow_mul hA₂.le] at h
  convert h using 1 <;> congr 1 <;> ring

/-- Increasing `ζ` increases the second negative power when `η ≥ 0`. -/
theorem two_rpow_neg_div_le_of_zeta_le {η ζ₁ ζ₂ : ℝ}
    (hη : 0 ≤ η) (hζ₁ : 0 < ζ₁) (hζ : ζ₁ ≤ ζ₂) :
    (2 : ℝ) ^ (-(η / ζ₁)) ≤ (2 : ℝ) ^ (-(η / ζ₂)) := by
  have hζ₂ : 0 < ζ₂ := hζ₁.trans_le hζ
  have hθ : η / ζ₂ ≤ η / ζ₁ := div_le_div_of_nonneg_left hη hζ₁ hζ
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (neg_le_neg hθ)

/-- The clipped gap is monotone when the own reference and hold power increase
and the use power is unchanged. -/
theorem stockRefGap_le_of_ref_le_of_hold_le {r₁ r₂ ℓh₁ ℓh₂ ℓu : ℝ}
    (hℓ₁ : ℓu ≤ ℓh₁) (hℓ₂ : ℓu ≤ ℓh₂)
    (hr : r₁ ≤ r₂) (hℓ : ℓh₁ ≤ ℓh₂) :
    stockRefGap r₁ ℓh₁ ℓu ≤ stockRefGap r₂ ℓh₂ ℓu := by
  rw [stockRefGap_eq_min hℓ₁, stockRefGap_eq_min hℓ₂]
  exact min_le_min (max_le_max le_rfl (sub_le_sub_right hr ℓu))
    (sub_le_sub_right hℓ ℓu)

/-- If both the own loss and the hold-tail loss decrease from the first parameter
tuple to the second, then the own-reference map increases pointwise on `[0,1]`.
The use-tail loss, hence `stockUseAfter γr`, is shared by the two tuples. -/
theorem stockOwnNext_le_of_losses_decreasing {γh₁ γh₂ ζ₁ ζ₂ η₁ η₂ γr β x : ℝ}
    (hγh₁ : 0 < γh₁) (hθ₁ : 0 < η₁ / ζ₁)
    (hγh₂ : 0 < γh₂) (hθ₂ : 0 < η₂ / ζ₂)
    (hγr : 0 ≤ γr) (hβ : 0 ≤ β) (hx : x ∈ Set.Icc 0 1)
    (hL : stockOwnLoss γh₂ ζ₂ γr η₂ x ≤ stockOwnLoss γh₁ ζ₁ γr η₁ x)
    (hT : stockHoldTailLoss γh₂ ζ₂ γr η₂ ≤ stockHoldTailLoss γh₁ ζ₁ γr η₁) :
    stockOwnNext γh₁ ζ₁ γr η₁ β x ≤ stockOwnNext γh₂ ζ₂ γr η₂ β x := by
  have hL₁ : 0 < stockOwnLoss γh₁ ζ₁ γr η₁ x :=
    stockOwnLoss_pos_of_mem_Icc hγh₁.le hγr hx
  have hL₂ : 0 < stockOwnLoss γh₂ ζ₂ γr η₂ x :=
    stockOwnLoss_pos_of_mem_Icc hγh₂.le hγr hx
  have hT₁ : 0 < stockHoldTailLoss γh₁ ζ₁ γr η₁ := stockHoldTailLoss_pos hγh₁.le hγr
  have hT₂ : 0 < stockHoldTailLoss γh₂ ζ₂ γr η₂ := stockHoldTailLoss_pos hγh₂.le hγr
  have hr : stockOwnRef γh₁ ζ₁ γr η₁ x ≤ stockOwnRef γh₂ ζ₂ γr η₂ x := by
    unfold stockOwnRef
    have hlog := (Real.logb_le_logb (by norm_num : (1 : ℝ) < 2) hL₂ hL₁).2 hL
    linarith
  have hℓ : stockHoldAfter γh₁ ζ₁ γr η₁ ≤ stockHoldAfter γh₂ ζ₂ γr η₂ := by
    unfold stockHoldAfter
    have hlog := (Real.logb_le_logb (by norm_num : (1 : ℝ) < 2) hT₂ hT₁).2 hT
    linarith
  have huse₁ : stockUseAfter γr ≤ stockHoldAfter γh₁ ζ₁ γr η₁ :=
    (stockHoldAfter_gt_stockUseAfter hγh₁ hθ₁ hγr).le
  have huse₂ : stockUseAfter γr ≤ stockHoldAfter γh₂ ζ₂ γr η₂ :=
    (stockHoldAfter_gt_stockUseAfter hγh₂ hθ₂ hγr).le
  simp only [stockOwnNext_eq_stockLogistic_gap]
  apply stockLogistic_mono
  apply mul_le_mul_of_nonneg_left _ hβ
  exact stockRefGap_le_of_ref_le_of_hold_le huse₁ huse₂ hr hℓ

/-- The own-reference map is pointwise nondecreasing in `γh` on the unit interval. -/
theorem stockOwnNext_le_of_gammah_le {γh₁ γh₂ ζ γr η β x : ℝ}
    (hγh₁ : 0 < γh₁) (hγh : γh₁ ≤ γh₂) (hζ : 0 < ζ) (hθ : 0 < η / ζ)
    (hγr : 0 ≤ γr) (hβ : 0 ≤ β) (hx : x ∈ Set.Icc 0 1) :
    stockOwnNext γh₁ ζ γr η β x ≤ stockOwnNext γh₂ ζ γr η β x := by
  have hγh₂ : 0 < γh₂ := hγh₁.trans_le hγh
  have ha : (stockStartCount γh₂ ζ) ^ (-(η / ζ)) ≤
      (stockStartCount γh₁ ζ) ^ (-(η / ζ)) :=
    stockStartCount_rpow_neg_div_le_of_gammah_le hγh₁.le hγh hζ.le hθ.le
  apply stockOwnNext_le_of_losses_decreasing hγh₁ hθ hγh₂ hθ hγr hβ hx
  · exact stockOwnLoss_le_of_powers_le hγr hx ha le_rfl
  · exact stockHoldTailLoss_le_of_powers_le hγr ha le_rfl

/-- The own-reference map is pointwise nondecreasing in `η` on the unit interval. -/
theorem stockOwnNext_le_of_eta_le {γh ζ γr η₁ η₂ β x : ℝ}
    (hγh : 0 < γh) (hζ : 0 < ζ) (hη₁ : 0 < η₁) (hη : η₁ ≤ η₂)
    (hγr : 0 ≤ γr) (hβ : 0 ≤ β) (hx : x ∈ Set.Icc 0 1) :
    stockOwnNext γh ζ γr η₁ β x ≤ stockOwnNext γh ζ γr η₂ β x := by
  have hη₂ : 0 < η₂ := hη₁.trans_le hη
  have hθ₁ : 0 < η₁ / ζ := div_pos hη₁ hζ
  have hθ₂ : 0 < η₂ / ζ := div_pos hη₂ hζ
  have ha : (stockStartCount γh ζ) ^ (-(η₂ / ζ)) ≤
      (stockStartCount γh ζ) ^ (-(η₁ / ζ)) :=
    stockStartCount_rpow_neg_div_le_of_eta_le hγh.le hζ hη
  have hb : (2 : ℝ) ^ (-(η₂ / ζ)) ≤ (2 : ℝ) ^ (-(η₁ / ζ)) :=
    two_rpow_neg_div_le_of_eta_le hζ hη
  apply stockOwnNext_le_of_losses_decreasing hγh hθ₁ hγh hθ₂ hγr hβ hx
  · exact stockOwnLoss_le_of_powers_le hγr hx ha hb
  · exact stockHoldTailLoss_le_of_powers_le hγr ha hb

/-- The own-reference map is pointwise nonincreasing in `ζ` on the unit interval. -/
theorem stockOwnNext_le_of_zeta_le {γh ζ₁ ζ₂ γr η β x : ℝ}
    (hγh : 0 < γh) (hζ₁ : 0 < ζ₁) (hζ : ζ₁ ≤ ζ₂) (hη : 0 < η)
    (hγr : 0 ≤ γr) (hβ : 0 ≤ β) (hx : x ∈ Set.Icc 0 1) :
    stockOwnNext γh ζ₂ γr η β x ≤ stockOwnNext γh ζ₁ γr η β x := by
  have hζ₂ : 0 < ζ₂ := hζ₁.trans_le hζ
  have hθ₁ : 0 < η / ζ₁ := div_pos hη hζ₁
  have hθ₂ : 0 < η / ζ₂ := div_pos hη hζ₂
  have ha : (stockStartCount γh ζ₁) ^ (-(η / ζ₁)) ≤
      (stockStartCount γh ζ₂) ^ (-(η / ζ₂)) :=
    stockStartCount_rpow_neg_div_le_of_zeta_le hγh.le hη.le hζ₁ hζ
  have hb : (2 : ℝ) ^ (-(η / ζ₁)) ≤ (2 : ℝ) ^ (-(η / ζ₂)) :=
    two_rpow_neg_div_le_of_zeta_le hη.le hζ₁ hζ
  apply stockOwnNext_le_of_losses_decreasing hγh hθ₂ hγh hθ₁ hγr hβ hx
  · exact stockOwnLoss_le_of_powers_le hγr hx ha hb
  · exact stockHoldTailLoss_le_of_powers_le hγr ha hb

/-- Compare half-iterates when the first map is pointwise below the second on `[0,1]`. -/
theorem stockOwnIterHalf_le_of_next_le
    {γh₁ γh₂ ζ₁ ζ₂ γr₁ γr₂ η₁ η₂ β : ℝ}
    (hγh₁ : 0 < γh₁) (hθ₁ : 0 < η₁ / ζ₁) (hγr₁ : 0 ≤ γr₁)
    (hγh₂ : 0 < γh₂) (hθ₂ : 0 < η₂ / ζ₂) (hγr₂ : 0 ≤ γr₂)
    (hβ : 0 ≤ β)
    (hnext : ∀ y ∈ Set.Icc (0 : ℝ) 1,
      stockOwnNext γh₁ ζ₁ γr₁ η₁ β y ≤ stockOwnNext γh₂ ζ₂ γr₂ η₂ β y)
    (n : ℕ) :
    stockOwnIterHalf γh₁ ζ₁ γr₁ η₁ β n ≤ stockOwnIterHalf γh₂ ζ₂ γr₂ η₂ β n := by
  induction n with
  | zero => simp
  | succ n ih =>
      have hm₁ := stockOwnIterHalf_mem hγh₁ hθ₁ hγr₁ hβ n
      have hm₂ := stockOwnIterHalf_mem hγh₂ hθ₂ hγr₂ hβ n
      have hm₁' : stockOwnIterHalf γh₁ ζ₁ γr₁ η₁ β n ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨by linarith [hm₁.1], hm₁.2.le⟩
      have hm₂' : stockOwnIterHalf γh₂ ζ₂ γr₂ η₂ β n ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨by linarith [hm₂.1], hm₂.2.le⟩
      rw [stockOwnIterHalf_succ, stockOwnIterHalf_succ]
      calc
        stockOwnNext γh₁ ζ₁ γr₁ η₁ β (stockOwnIterHalf γh₁ ζ₁ γr₁ η₁ β n)
            ≤ stockOwnNext γh₂ ζ₂ γr₂ η₂ β (stockOwnIterHalf γh₁ ζ₁ γr₁ η₁ β n) :=
          hnext _ hm₁'
        _ ≤ stockOwnNext γh₂ ζ₂ γr₂ η₂ β (stockOwnIterHalf γh₂ ζ₂ γr₂ η₂ β n) :=
          stockOwnNext_monotoneOn_unit hγh₂ hθ₂ hγr₂ hβ hm₁' hm₂' ih

/-- Compare one-iterates when the first map is pointwise below the second on `[0,1]`. -/
theorem stockOwnIterOne_le_of_next_le
    {γh₁ γh₂ ζ₁ ζ₂ γr₁ γr₂ η₁ η₂ β : ℝ}
    (hγh₁ : 0 < γh₁) (hθ₁ : 0 < η₁ / ζ₁) (hγr₁ : 0 ≤ γr₁)
    (hγh₂ : 0 < γh₂) (hθ₂ : 0 < η₂ / ζ₂) (hγr₂ : 0 ≤ γr₂)
    (hβ : 0 ≤ β)
    (hnext : ∀ y ∈ Set.Icc (0 : ℝ) 1,
      stockOwnNext γh₁ ζ₁ γr₁ η₁ β y ≤ stockOwnNext γh₂ ζ₂ γr₂ η₂ β y)
    (n : ℕ) :
    stockOwnIterOne γh₁ ζ₁ γr₁ η₁ β n ≤ stockOwnIterOne γh₂ ζ₂ γr₂ η₂ β n := by
  induction n with
  | zero => simp
  | succ n ih =>
      have hm₁ := stockOwnIterOne_mem hγh₁ hθ₁ hγr₁ hβ n
      have hm₂ := stockOwnIterOne_mem hγh₂ hθ₂ hγr₂ hβ n
      have hm₁' : stockOwnIterOne γh₁ ζ₁ γr₁ η₁ β n ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨by linarith [hm₁.1], hm₁.2⟩
      have hm₂' : stockOwnIterOne γh₂ ζ₂ γr₂ η₂ β n ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨by linarith [hm₂.1], hm₂.2⟩
      rw [stockOwnIterOne_succ, stockOwnIterOne_succ]
      calc
        stockOwnNext γh₁ ζ₁ γr₁ η₁ β (stockOwnIterOne γh₁ ζ₁ γr₁ η₁ β n)
            ≤ stockOwnNext γh₂ ζ₂ γr₂ η₂ β (stockOwnIterOne γh₁ ζ₁ γr₁ η₁ β n) :=
          hnext _ hm₁'
        _ ≤ stockOwnNext γh₂ ζ₂ γr₂ η₂ β (stockOwnIterOne γh₂ ζ₂ γr₂ η₂ β n) :=
          stockOwnNext_monotoneOn_unit hγh₂ hθ₂ hγr₂ hβ hm₁' hm₂' ih

/-- The least fixed point inherits any pointwise comparison of the maps on `[0,1]`. -/
theorem stockOwnLeast_le_of_next_le
    {γh₁ γh₂ ζ₁ ζ₂ γr₁ γr₂ η₁ η₂ β : ℝ}
    (hγh₁ : 0 < γh₁) (hθ₁ : 0 < η₁ / ζ₁) (hγr₁ : 0 ≤ γr₁)
    (hγh₂ : 0 < γh₂) (hθ₂ : 0 < η₂ / ζ₂) (hγr₂ : 0 ≤ γr₂)
    (hβ : 0 ≤ β)
    (hnext : ∀ y ∈ Set.Icc (0 : ℝ) 1,
      stockOwnNext γh₁ ζ₁ γr₁ η₁ β y ≤ stockOwnNext γh₂ ζ₂ γr₂ η₂ β y) :
    stockOwnLeast γh₁ ζ₁ γr₁ η₁ β ≤ stockOwnLeast γh₂ ζ₂ γr₂ η₂ β :=
  ciSup_le (fun n => le_trans
    (stockOwnIterHalf_le_of_next_le hγh₁ hθ₁ hγr₁ hγh₂ hθ₂ hγr₂ hβ hnext n)
    (le_ciSup (stockOwnIterHalf_bddAbove hγh₂ hθ₂ hγr₂ hβ) n))

/-- The greatest fixed point inherits any pointwise comparison of the maps on `[0,1]`. -/
theorem stockOwnGreatest_le_of_next_le
    {γh₁ γh₂ ζ₁ ζ₂ γr₁ γr₂ η₁ η₂ β : ℝ}
    (hγh₁ : 0 < γh₁) (hθ₁ : 0 < η₁ / ζ₁) (hγr₁ : 0 ≤ γr₁)
    (hγh₂ : 0 < γh₂) (hθ₂ : 0 < η₂ / ζ₂) (hγr₂ : 0 ≤ γr₂)
    (hβ : 0 ≤ β)
    (hnext : ∀ y ∈ Set.Icc (0 : ℝ) 1,
      stockOwnNext γh₁ ζ₁ γr₁ η₁ β y ≤ stockOwnNext γh₂ ζ₂ γr₂ η₂ β y) :
    stockOwnGreatest γh₁ ζ₁ γr₁ η₁ β ≤ stockOwnGreatest γh₂ ζ₂ γr₂ η₂ β :=
  le_ciInf (fun n => le_trans
    (ciInf_le (stockOwnIterOne_bddBelow hγh₁ hθ₁ hγr₁ hβ) n)
    (stockOwnIterOne_le_of_next_le hγh₁ hθ₁ hγr₁ hγh₂ hθ₂ hγr₂ hβ hnext n))

/-- The least own-reference fixed point is nondecreasing in `γh`. -/
theorem stockOwnLeast_le_of_gammah_le {γh₁ γh₂ ζ γr η β : ℝ}
    (hγh₁ : 0 < γh₁) (hγh : γh₁ ≤ γh₂) (hζ : 0 < ζ) (hθ : 0 < η / ζ)
    (hγr : 0 ≤ γr) (hβ : 0 ≤ β) :
    stockOwnLeast γh₁ ζ γr η β ≤ stockOwnLeast γh₂ ζ γr η β := by
  have hγh₂ : 0 < γh₂ := hγh₁.trans_le hγh
  exact stockOwnLeast_le_of_next_le hγh₁ hθ hγr hγh₂ hθ hγr hβ
    (fun _ hx => stockOwnNext_le_of_gammah_le hγh₁ hγh hζ hθ hγr hβ hx)

/-- The greatest own-reference fixed point is nondecreasing in `γh`. -/
theorem stockOwnGreatest_le_of_gammah_le {γh₁ γh₂ ζ γr η β : ℝ}
    (hγh₁ : 0 < γh₁) (hγh : γh₁ ≤ γh₂) (hζ : 0 < ζ) (hθ : 0 < η / ζ)
    (hγr : 0 ≤ γr) (hβ : 0 ≤ β) :
    stockOwnGreatest γh₁ ζ γr η β ≤ stockOwnGreatest γh₂ ζ γr η β := by
  have hγh₂ : 0 < γh₂ := hγh₁.trans_le hγh
  exact stockOwnGreatest_le_of_next_le hγh₁ hθ hγr hγh₂ hθ hγr hβ
    (fun _ hx => stockOwnNext_le_of_gammah_le hγh₁ hγh hζ hθ hγr hβ hx)

/-- The least own-reference fixed point is nondecreasing in `η`. -/
theorem stockOwnLeast_le_of_eta_le {γh ζ γr η₁ η₂ β : ℝ}
    (hγh : 0 < γh) (hζ : 0 < ζ) (hη₁ : 0 < η₁) (hη : η₁ ≤ η₂)
    (hγr : 0 ≤ γr) (hβ : 0 ≤ β) :
    stockOwnLeast γh ζ γr η₁ β ≤ stockOwnLeast γh ζ γr η₂ β := by
  have hη₂ : 0 < η₂ := hη₁.trans_le hη
  exact stockOwnLeast_le_of_next_le hγh (div_pos hη₁ hζ) hγr
    hγh (div_pos hη₂ hζ) hγr hβ
    (fun _ hx => stockOwnNext_le_of_eta_le hγh hζ hη₁ hη hγr hβ hx)

/-- The greatest own-reference fixed point is nondecreasing in `η`. -/
theorem stockOwnGreatest_le_of_eta_le {γh ζ γr η₁ η₂ β : ℝ}
    (hγh : 0 < γh) (hζ : 0 < ζ) (hη₁ : 0 < η₁) (hη : η₁ ≤ η₂)
    (hγr : 0 ≤ γr) (hβ : 0 ≤ β) :
    stockOwnGreatest γh ζ γr η₁ β ≤ stockOwnGreatest γh ζ γr η₂ β := by
  have hη₂ : 0 < η₂ := hη₁.trans_le hη
  exact stockOwnGreatest_le_of_next_le hγh (div_pos hη₁ hζ) hγr
    hγh (div_pos hη₂ hζ) hγr hβ
    (fun _ hx => stockOwnNext_le_of_eta_le hγh hζ hη₁ hη hγr hβ hx)

/-- The least own-reference fixed point is nonincreasing in `ζ`. -/
theorem stockOwnLeast_le_of_zeta_le {γh ζ₁ ζ₂ γr η β : ℝ}
    (hγh : 0 < γh) (hζ₁ : 0 < ζ₁) (hζ : ζ₁ ≤ ζ₂) (hη : 0 < η)
    (hγr : 0 ≤ γr) (hβ : 0 ≤ β) :
    stockOwnLeast γh ζ₂ γr η β ≤ stockOwnLeast γh ζ₁ γr η β := by
  have hζ₂ : 0 < ζ₂ := hζ₁.trans_le hζ
  exact stockOwnLeast_le_of_next_le hγh (div_pos hη hζ₂) hγr
    hγh (div_pos hη hζ₁) hγr hβ
    (fun _ hx => stockOwnNext_le_of_zeta_le hγh hζ₁ hζ hη hγr hβ hx)

/-- The greatest own-reference fixed point is nonincreasing in `ζ`. -/
theorem stockOwnGreatest_le_of_zeta_le {γh ζ₁ ζ₂ γr η β : ℝ}
    (hγh : 0 < γh) (hζ₁ : 0 < ζ₁) (hζ : ζ₁ ≤ ζ₂) (hη : 0 < η)
    (hγr : 0 ≤ γr) (hβ : 0 ≤ β) :
    stockOwnGreatest γh ζ₂ γr η β ≤ stockOwnGreatest γh ζ₁ γr η β := by
  have hζ₂ : 0 < ζ₂ := hζ₁.trans_le hζ
  exact stockOwnGreatest_le_of_next_le hγh (div_pos hη hζ₂) hγr
    hγh (div_pos hη hζ₁) hγr hβ
    (fun _ hx => stockOwnNext_le_of_zeta_le hγh hζ₁ hζ hη hγr hβ hx)

/-- The own loss as a quadratic polynomial in `γr`. -/
theorem stockOwnLoss_eq_quadratic (γh ζ γr η x : ℝ) :
    stockOwnLoss γh ζ γr η x =
      (stockStartCount γh ζ) ^ (-(η / ζ)) +
        (1 - x + x * (stockStartCount γh ζ) ^ (-(η / ζ))) * γr +
        (1 - x + x * (2 : ℝ) ^ (-(η / ζ))) * γr ^ 2 := by
  rw [stockOwnLoss_eq_expanded]
  ring

/-- Cross-multiplied monotonicity of `(1 + γr) / ownLoss` in `γr`.
The difference factors with a nonnegative factor; no derivatives are needed. -/
theorem useTail_mul_ownLoss_le_of_gammar_le {a b q₁ q₂ x : ℝ}
    (ha : 0 < a) (ha1 : a ≤ 1) (hb : 0 ≤ b) (hx : x ∈ Set.Icc 0 1)
    (hq₁ : 0 ≤ q₁) (hq : q₁ ≤ q₂) :
    (1 + q₂) * (a + (1 - x + x * a) * q₁ + (1 - x + x * b) * q₁ ^ 2) ≤
      (1 + q₁) * (a + (1 - x + x * a) * q₂ + (1 - x + x * b) * q₂ ^ 2) := by
  have hq₂ : 0 ≤ q₂ := hq₁.trans hq
  have hδ : 0 ≤ q₂ - q₁ := sub_nonneg.mpr hq
  have hd : 0 ≤ 1 - x + x * a :=
    add_nonneg (sub_nonneg.mpr hx.2) (mul_nonneg hx.1 ha.le)
  have hc : 0 ≤ 1 - x + x * b :=
    add_nonneg (sub_nonneg.mpr hx.2) (mul_nonneg hx.1 hb)
  have hda : 0 ≤ (1 - x + x * a) - a := by
    have h := mul_nonneg (sub_nonneg.mpr hx.2) (sub_nonneg.mpr ha1)
    nlinarith
  have h₁ : 0 ≤ (q₂ - q₁) * (1 - x + x * b) * (q₁ + 1) := by positivity
  have h₂ : 0 ≤ (1 - x + x * b) * q₁ ^ 2 +
      2 * (1 - x + x * b) * q₁ + ((1 - x + x * a) - a) := by positivity
  have hfactor :
      (1 + q₁) * (a + (1 - x + x * a) * q₂ + (1 - x + x * b) * q₂ ^ 2) -
        (1 + q₂) * (a + (1 - x + x * a) * q₁ + (1 - x + x * b) * q₁ ^ 2) =
      (q₂ - q₁) * ((q₂ - q₁) * (1 - x + x * b) * (q₁ + 1) +
        ((1 - x + x * b) * q₁ ^ 2 + 2 * (1 - x + x * b) * q₁ +
          ((1 - x + x * a) - a))) := by ring
  have hnonneg : 0 ≤
      (1 + q₁) * (a + (1 - x + x * a) * q₂ + (1 - x + x * b) * q₂ ^ 2) -
        (1 + q₂) * (a + (1 - x + x * a) * q₁ + (1 - x + x * b) * q₁ ^ 2) := by
    rw [hfactor]
    exact mul_nonneg hδ (add_nonneg h₁ h₂)
  linarith

/-- Cross-multiplied monotonicity of `(1 + γr) / holdTail` when `a ≤ b`. -/
theorem useTail_mul_holdTail_le_of_le {a b q₁ q₂ : ℝ}
    (hq : q₁ ≤ q₂) (hab : a ≤ b) :
    (1 + q₂) * (a + q₁ * b) ≤ (1 + q₁) * (a + q₂ * b) := by
  have hδ : 0 ≤ q₂ - q₁ := sub_nonneg.mpr hq
  have hfactor :
      (1 + q₁) * (a + q₂ * b) - (1 + q₂) * (a + q₁ * b) =
        (q₂ - q₁) * (b - a) := by ring
  have hnonneg : 0 ≤
      (1 + q₁) * (a + q₂ * b) - (1 + q₂) * (a + q₁ * b) := by
    rw [hfactor]
    exact mul_nonneg hδ (sub_nonneg.mpr hab)
  linarith

/-- If `b ≤ a ≤ 1` and `0 ≤ b ≤ 1`, the hold-tail loss is below the own loss. -/
theorem holdTail_le_ownLoss_of_second_power_le {a b q x : ℝ}
    (hb : 0 ≤ b) (hb1 : b ≤ 1) (hab : b ≤ a)
    (hq : 0 ≤ q) (hx : x ∈ Set.Icc 0 1) :
    a + q * b ≤ a + (1 - x + x * a) * q + (1 - x + x * b) * q ^ 2 := by
  have hTb : 0 ≤ (a + q * b) - b := by
    rw [show (a + q * b) - b = (a - b) + q * b by ring]
    exact add_nonneg (sub_nonneg.mpr hab) (mul_nonneg hq hb)
  have hVb : 0 ≤ (1 + q) - b := by linarith
  have hMb : 0 ≤ (1 - x + x * a) + q * (1 - x + x * b) - b := by
    rw [show (1 - x + x * a) + q * (1 - x + x * b) - b =
      x * ((a + q * b) - b) + (1 - x) * ((1 + q) - b) by ring]
    exact add_nonneg (mul_nonneg hx.1 hTb) (mul_nonneg (sub_nonneg.mpr hx.2) hVb)
  have hfactor :
      (a + (1 - x + x * a) * q + (1 - x + x * b) * q ^ 2) - (a + q * b) =
        q * ((1 - x + x * a) + q * (1 - x + x * b) - b) := by ring
  have hnonneg : 0 ≤
      (a + (1 - x + x * a) * q + (1 - x + x * b) * q ^ 2) - (a + q * b) := by
    rw [hfactor]
    exact mul_nonneg hq hMb
  linarith

/-- The first negative power lies in `(0,1]` for nonnegative exponent `η / ζ`. -/
theorem stockStartCount_rpow_neg_div_mem {γh ζ η : ℝ}
    (hγh : 0 ≤ γh) (hθ : 0 ≤ η / ζ) :
    0 < (stockStartCount γh ζ) ^ (-(η / ζ)) ∧
      (stockStartCount γh ζ) ^ (-(η / ζ)) ≤ 1 := by
  constructor
  · exact Real.rpow_pos_of_pos (stockStartCount_pos hγh) _
  · apply Real.rpow_le_one_of_one_le_of_nonpos _ (neg_nonpos.mpr hθ)
    unfold stockStartCount
    have := Real.rpow_nonneg hγh ζ
    linarith

/-- The second negative power lies in `(0,1]` for nonnegative exponent `η / ζ`. -/
theorem two_rpow_neg_div_mem {η ζ : ℝ} (hθ : 0 ≤ η / ζ) :
    0 < (2 : ℝ) ^ (-(η / ζ)) ∧ (2 : ℝ) ^ (-(η / ζ)) ≤ 1 := by
  constructor
  · positivity
  · exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (neg_nonpos.mpr hθ)

/-- The own-reference minus use-power difference is nonincreasing in `γr`. -/
theorem stockOwnRef_sub_stockUseAfter_le_of_gammar_le
    {γh ζ q₁ q₂ η x : ℝ}
    (hγh : 0 ≤ γh)
    (ha : 0 < (stockStartCount γh ζ) ^ (-(η / ζ)))
    (ha1 : (stockStartCount γh ζ) ^ (-(η / ζ)) ≤ 1)
    (hb : 0 ≤ (2 : ℝ) ^ (-(η / ζ)))
    (hq₁ : 0 ≤ q₁) (hq : q₁ ≤ q₂) (hx : x ∈ Set.Icc 0 1) :
    stockOwnRef γh ζ q₂ η x - stockUseAfter q₂ ≤
      stockOwnRef γh ζ q₁ η x - stockUseAfter q₁ := by
  have hq₂ : 0 ≤ q₂ := hq₁.trans hq
  have hL₁ : 0 < stockOwnLoss γh ζ q₁ η x :=
    stockOwnLoss_pos_of_mem_Icc hγh hq₁ hx
  have hL₂ : 0 < stockOwnLoss γh ζ q₂ η x :=
    stockOwnLoss_pos_of_mem_Icc hγh hq₂ hx
  have hV₁ : 0 < stockUseTailLoss q₁ := stockUseTailLoss_pos hq₁
  have hV₂ : 0 < stockUseTailLoss q₂ := stockUseTailLoss_pos hq₂
  have hcross : stockUseTailLoss q₂ * stockOwnLoss γh ζ q₁ η x ≤
      stockUseTailLoss q₁ * stockOwnLoss γh ζ q₂ η x := by
    simp only [stockOwnLoss_eq_quadratic, stockUseTailLoss]
    exact useTail_mul_ownLoss_le_of_gammar_le ha ha1 hb hx hq₁ hq
  have hdiv : stockUseTailLoss q₂ / stockOwnLoss γh ζ q₂ η x ≤
      stockUseTailLoss q₁ / stockOwnLoss γh ζ q₁ η x :=
    (div_le_div_iff₀ hL₂ hL₁).2 hcross
  have hlog := (Real.logb_le_logb (by norm_num : (1 : ℝ) < 2)
    (div_pos hV₂ hL₂) (div_pos hV₁ hL₁)).2 hdiv
  rw [Real.logb_div hV₂.ne' hL₂.ne', Real.logb_div hV₁.ne' hL₁.ne'] at hlog
  unfold stockOwnRef stockUseAfter
  linarith

/-- The hold-power minus use-power difference is nonincreasing in `γr`
when the first negative power is at most the second. -/
theorem stockHoldAfter_sub_stockUseAfter_le_of_gammar_le
    {γh ζ q₁ q₂ η : ℝ} (hγh : 0 ≤ γh)
    (hab : (stockStartCount γh ζ) ^ (-(η / ζ)) ≤ (2 : ℝ) ^ (-(η / ζ)))
    (hq₁ : 0 ≤ q₁) (hq : q₁ ≤ q₂) :
    stockHoldAfter γh ζ q₂ η - stockUseAfter q₂ ≤
      stockHoldAfter γh ζ q₁ η - stockUseAfter q₁ := by
  have hq₂ : 0 ≤ q₂ := hq₁.trans hq
  have hT₁ : 0 < stockHoldTailLoss γh ζ q₁ η := stockHoldTailLoss_pos hγh hq₁
  have hT₂ : 0 < stockHoldTailLoss γh ζ q₂ η := stockHoldTailLoss_pos hγh hq₂
  have hV₁ : 0 < stockUseTailLoss q₁ := stockUseTailLoss_pos hq₁
  have hV₂ : 0 < stockUseTailLoss q₂ := stockUseTailLoss_pos hq₂
  have hcross : stockUseTailLoss q₂ * stockHoldTailLoss γh ζ q₁ η ≤
      stockUseTailLoss q₁ * stockHoldTailLoss γh ζ q₂ η := by
    simp only [stockHoldTailLoss, stockUseTailLoss]
    exact useTail_mul_holdTail_le_of_le hq hab
  have hdiv : stockUseTailLoss q₂ / stockHoldTailLoss γh ζ q₂ η ≤
      stockUseTailLoss q₁ / stockHoldTailLoss γh ζ q₁ η :=
    (div_le_div_iff₀ hT₂ hT₁).2 hcross
  have hlog := (Real.logb_le_logb (by norm_num : (1 : ℝ) < 2)
    (div_pos hV₂ hT₂) (div_pos hV₁ hT₁)).2 hdiv
  rw [Real.logb_div hV₂.ne' hT₂.ne', Real.logb_div hV₁.ne' hT₁.ne'] at hlog
  unfold stockHoldAfter stockUseAfter
  linarith

/-- When the hold-tail loss is below the own loss, the upper cap in the
clipped reference gap is inactive. -/
theorem stockRefGap_eq_max_of_holdTail_le_ownLoss {γh ζ γr η x : ℝ}
    (hγh : 0 ≤ γh) (hγr : 0 ≤ γr) (hx : x ∈ Set.Icc 0 1)
    (hℓ : stockUseAfter γr ≤ stockHoldAfter γh ζ γr η)
    (hTL : stockHoldTailLoss γh ζ γr η ≤ stockOwnLoss γh ζ γr η x) :
    stockRefGap (stockOwnRef γh ζ γr η x)
        (stockHoldAfter γh ζ γr η) (stockUseAfter γr) =
      max 0 (stockOwnRef γh ζ γr η x - stockUseAfter γr) := by
  have hT : 0 < stockHoldTailLoss γh ζ γr η := stockHoldTailLoss_pos hγh hγr
  have hL : 0 < stockOwnLoss γh ζ γr η x :=
    stockOwnLoss_pos_of_mem_Icc hγh hγr hx
  have hr : stockOwnRef γh ζ γr η x ≤ stockHoldAfter γh ζ γr η := by
    unfold stockOwnRef stockHoldAfter
    have hlog := (Real.logb_le_logb (by norm_num : (1 : ℝ) < 2) hT hL).2 hTL
    linarith
  rw [stockRefGap_eq_min hℓ]
  apply min_eq_left
  apply max_le
  · exact sub_nonneg.mpr hℓ
  · linarith

/-- The actual hold-tail/own-loss comparison in the `b ≤ a` branch. -/
theorem stockHoldTailLoss_le_stockOwnLoss_of_second_power_le
    {γh ζ γr η x : ℝ}
    (hb : 0 ≤ (2 : ℝ) ^ (-(η / ζ)))
    (hb1 : (2 : ℝ) ^ (-(η / ζ)) ≤ 1)
    (hab : (2 : ℝ) ^ (-(η / ζ)) ≤ (stockStartCount γh ζ) ^ (-(η / ζ)))
    (hγr : 0 ≤ γr) (hx : x ∈ Set.Icc 0 1) :
    stockHoldTailLoss γh ζ γr η ≤ stockOwnLoss γh ζ γr η x := by
  simp only [stockOwnLoss_eq_quadratic, stockHoldTailLoss]
  exact holdTail_le_ownLoss_of_second_power_le hb hb1 hab hγr hx

/-- The own-reference map is pointwise nonincreasing in `γr` on the unit interval. -/
theorem stockOwnNext_le_of_gammar_le {γh ζ q₁ q₂ η β x : ℝ}
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hq₁ : 0 ≤ q₁) (hq : q₁ ≤ q₂)
    (hβ : 0 ≤ β) (hx : x ∈ Set.Icc 0 1) :
    stockOwnNext γh ζ q₂ η β x ≤ stockOwnNext γh ζ q₁ η β x := by
  have hq₂ : 0 ≤ q₂ := hq₁.trans hq
  obtain ⟨ha, ha1⟩ := stockStartCount_rpow_neg_div_mem hγh.le hθ.le
  obtain ⟨hb, hb1⟩ := two_rpow_neg_div_mem hθ.le
  have hA : stockOwnRef γh ζ q₂ η x - stockUseAfter q₂ ≤
      stockOwnRef γh ζ q₁ η x - stockUseAfter q₁ :=
    stockOwnRef_sub_stockUseAfter_le_of_gammar_le hγh.le ha ha1 hb.le hq₁ hq hx
  have hℓ₁ : stockUseAfter q₁ ≤ stockHoldAfter γh ζ q₁ η :=
    (stockHoldAfter_gt_stockUseAfter hγh hθ hq₁).le
  have hℓ₂ : stockUseAfter q₂ ≤ stockHoldAfter γh ζ q₂ η :=
    (stockHoldAfter_gt_stockUseAfter hγh hθ hq₂).le
  have hgap : stockRefGap (stockOwnRef γh ζ q₂ η x)
        (stockHoldAfter γh ζ q₂ η) (stockUseAfter q₂) ≤
      stockRefGap (stockOwnRef γh ζ q₁ η x)
        (stockHoldAfter γh ζ q₁ η) (stockUseAfter q₁) := by
    rcases le_total ((stockStartCount γh ζ) ^ (-(η / ζ)))
      ((2 : ℝ) ^ (-(η / ζ))) with hab | hab
    · have hB : stockHoldAfter γh ζ q₂ η - stockUseAfter q₂ ≤
          stockHoldAfter γh ζ q₁ η - stockUseAfter q₁ :=
        stockHoldAfter_sub_stockUseAfter_le_of_gammar_le hγh.le hab hq₁ hq
      rw [stockRefGap_eq_min hℓ₂, stockRefGap_eq_min hℓ₁]
      exact min_le_min (max_le_max le_rfl hA) hB
    · have hTL₁ : stockHoldTailLoss γh ζ q₁ η ≤ stockOwnLoss γh ζ q₁ η x :=
        stockHoldTailLoss_le_stockOwnLoss_of_second_power_le hb.le hb1 hab hq₁ hx
      have hTL₂ : stockHoldTailLoss γh ζ q₂ η ≤ stockOwnLoss γh ζ q₂ η x :=
        stockHoldTailLoss_le_stockOwnLoss_of_second_power_le hb.le hb1 hab hq₂ hx
      rw [stockRefGap_eq_max_of_holdTail_le_ownLoss hγh.le hq₂ hx hℓ₂ hTL₂,
        stockRefGap_eq_max_of_holdTail_le_ownLoss hγh.le hq₁ hx hℓ₁ hTL₁]
      exact max_le_max le_rfl hA
  simp only [stockOwnNext_eq_stockLogistic_gap]
  apply stockLogistic_mono
  exact mul_le_mul_of_nonneg_left hgap hβ

/-- The least own-reference fixed point is nonincreasing in `γr`. -/
theorem stockOwnLeast_le_of_gammar_le {γh ζ q₁ q₂ η β : ℝ}
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hq₁ : 0 ≤ q₁) (hq : q₁ ≤ q₂)
    (hβ : 0 ≤ β) :
    stockOwnLeast γh ζ q₂ η β ≤ stockOwnLeast γh ζ q₁ η β := by
  have hq₂ : 0 ≤ q₂ := hq₁.trans hq
  exact stockOwnLeast_le_of_next_le hγh hθ hq₂ hγh hθ hq₁ hβ
    (fun _ hx => stockOwnNext_le_of_gammar_le hγh hθ hq₁ hq hβ hx)

/-- The greatest own-reference fixed point is nonincreasing in `γr`. -/
theorem stockOwnGreatest_le_of_gammar_le {γh ζ q₁ q₂ η β : ℝ}
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hq₁ : 0 ≤ q₁) (hq : q₁ ≤ q₂)
    (hβ : 0 ≤ β) :
    stockOwnGreatest γh ζ q₂ η β ≤ stockOwnGreatest γh ζ q₁ η β := by
  have hq₂ : 0 ≤ q₂ := hq₁.trans hq
  exact stockOwnGreatest_le_of_next_le hγh hθ hq₂ hγh hθ hq₁ hβ
    (fun _ hx => stockOwnNext_le_of_gammar_le hγh hθ hq₁ hq hβ hx)

end SafeAgents.StockChain.OwnFixedPoint.ComparativeStatics
