import Trial.Power.Axioms.TwoRatesStockOwnNoDiscount

namespace SafeAgents.StockChain.OwnFixedPoint

open SafeAgents SafeAgents.Constrained SafeAgents.TwoRates SafeAgents.ProposalEval
open SafeAgents.StockChain.OwnFixedPoint.NoDiscount
open scoped Topology

variable {γh ζ γr η β x : ℝ}

/-- The common stock count is positive for nonnegative `γh`. -/
theorem stockStartCount_pos (hγh : 0 ≤ γh) : 0 < stockStartCount γh ζ := by
  unfold stockStartCount
  have h := Real.rpow_nonneg hγh ζ
  linarith

/-- The full loss on the pure hold trajectory is positive. -/
theorem stockHoldLoss_pos (hγh : 0 ≤ γh) (hγr : 0 ≤ γr) :
    0 < stockHoldLoss γh ζ γr η := by
  unfold stockHoldLoss
  exact add_pos_of_pos_of_nonneg
    (Real.rpow_pos_of_pos (stockStartCount_pos hγh) _)
    (mul_nonneg hγr (stockHoldTailLoss_pos hγh hγr).le)

/-- The full loss on the pure use trajectory is positive. -/
theorem stockUseLoss_pos (hγh : 0 ≤ γh) (hγr : 0 ≤ γr) :
    0 < stockUseLoss γh ζ γr η := by
  unfold stockUseLoss
  exact add_pos_of_pos_of_nonneg
    (Real.rpow_pos_of_pos (stockStartCount_pos hγh) _)
    (mul_nonneg hγr (stockUseTailLoss_pos hγr).le)

/-- On the closed unit interval the own-reference loss is a positive convex combination. -/
theorem stockOwnLoss_pos_of_mem_Icc (hγh : 0 ≤ γh) (hγr : 0 ≤ γr)
    {x : ℝ} (hx : x ∈ Set.Icc 0 1) : 0 < stockOwnLoss γh ζ γr η x := by
  unfold stockOwnLoss
  rcases hx.1.eq_or_lt with hx0 | hxpos
  · subst x
    simpa using stockUseLoss_pos (γh := γh) (ζ := ζ) (γr := γr) (η := η) hγh hγr
  · exact add_pos_of_pos_of_nonneg
      (mul_pos hxpos (stockHoldLoss_pos hγh hγr))
      (mul_nonneg (sub_nonneg.mpr hx.2) (stockUseLoss_pos hγh hγr).le)

/-- The full pure hold loss is no larger than the full pure use loss. -/
theorem stockHoldLoss_le_stockUseLoss (hγh : 0 < γh) (hθ : 0 < η / ζ)
    (hγr : 0 ≤ γr) : stockHoldLoss γh ζ γr η ≤ stockUseLoss γh ζ γr η := by
  have htail := (stockHoldTailLoss_lt_useTailLoss hγh hθ hγr).le
  have hmul := mul_le_mul_of_nonneg_left htail hγr
  unfold stockHoldLoss stockUseLoss
  linarith

/-- With positive robot discounting, the full pure hold loss is strictly smaller. -/
theorem stockHoldLoss_lt_stockUseLoss (hγh : 0 < γh) (hθ : 0 < η / ζ)
    (hγr : 0 < γr) : stockHoldLoss γh ζ γr η < stockUseLoss γh ζ γr η := by
  have htail := stockHoldTailLoss_lt_useTailLoss hγh hθ hγr.le
  have hmul := mul_lt_mul_of_pos_left htail hγr
  unfold stockHoldLoss stockUseLoss
  linarith

/-- The own-reference loss is antitone as an affine function of the hold probability. -/
theorem stockOwnLoss_antitone (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 ≤ γr) :
    Antitone (stockOwnLoss γh ζ γr η) := by
  intro a b hab
  have hloss := stockHoldLoss_le_stockUseLoss (γh := γh) (ζ := ζ) (γr := γr) (η := η)
    hγh hθ hγr
  have hprod : 0 ≤ (b - a) * (stockUseLoss γh ζ γr η - stockHoldLoss γh ζ γr η) :=
    mul_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr hloss)
  unfold stockOwnLoss
  nlinarith

/-- With positive robot discounting the own-reference loss is strictly antitone. -/
theorem stockOwnLoss_strictAnti (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 < γr) :
    StrictAnti (stockOwnLoss γh ζ γr η) := by
  intro a b hab
  have hloss := stockHoldLoss_lt_stockUseLoss (γh := γh) (ζ := ζ) (γr := γr) (η := η)
    hγh hθ hγr
  have hprod : 0 < (b - a) * (stockUseLoss γh ζ γr η - stockHoldLoss γh ζ γr η) :=
    mul_pos (sub_pos.mpr hab) (sub_pos.mpr hloss)
  unfold stockOwnLoss
  nlinarith

/-- The own reference is continuous wherever the own loss is nonzero. -/
theorem continuousAt_stockOwnRef (hx : stockOwnLoss γh ζ γr η x ≠ 0) :
    ContinuousAt (stockOwnRef γh ζ γr η) x := by
  unfold stockOwnRef
  apply ContinuousAt.neg
  apply ContinuousAt.logb ?_ hx
  unfold stockOwnLoss
  fun_prop

/-- The own reference is monotone on the closed unit interval. -/
theorem stockOwnRef_monotoneOn_unit (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 ≤ γr) :
    MonotoneOn (stockOwnRef γh ζ γr η) (Set.Icc 0 1) := by
  intro a ha b hb hab
  have hLa : 0 < stockOwnLoss γh ζ γr η a :=
    stockOwnLoss_pos_of_mem_Icc hγh.le hγr ha
  have hLb : 0 < stockOwnLoss γh ζ γr η b :=
    stockOwnLoss_pos_of_mem_Icc hγh.le hγr hb
  have hanti : stockOwnLoss γh ζ γr η b ≤ stockOwnLoss γh ζ γr η a :=
    stockOwnLoss_antitone hγh hθ hγr hab
  have hlog : Real.logb 2 (stockOwnLoss γh ζ γr η b) ≤
      Real.logb 2 (stockOwnLoss γh ζ γr η a) :=
    (Real.logb_le_logb (by norm_num) hLb hLa).2 hanti
  unfold stockOwnRef
  linarith

/-- With positive robot discounting the own reference is strictly monotone on the unit interval. -/
theorem stockOwnRef_strictMonoOn_unit (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 < γr) :
    StrictMonoOn (stockOwnRef γh ζ γr η) (Set.Icc 0 1) := by
  intro a ha b hb hab
  have hLa : 0 < stockOwnLoss γh ζ γr η a :=
    stockOwnLoss_pos_of_mem_Icc hγh.le hγr.le ha
  have hLb : 0 < stockOwnLoss γh ζ γr η b :=
    stockOwnLoss_pos_of_mem_Icc hγh.le hγr.le hb
  have hanti : stockOwnLoss γh ζ γr η b < stockOwnLoss γh ζ γr η a :=
    stockOwnLoss_strictAnti hγh hθ hγr hab
  have hlog : Real.logb 2 (stockOwnLoss γh ζ γr η b) <
      Real.logb 2 (stockOwnLoss γh ζ γr η a) :=
    Real.logb_lt_logb (by norm_num) hLb hanti
  unfold stockOwnRef
  linarith

/-- The own-reference softmax map is continuous wherever the own loss is nonzero. -/
theorem continuousAt_stockOwnNext (hx : stockOwnLoss γh ζ γr η x ≠ 0) :
    ContinuousAt (stockOwnNext γh ζ γr η β) x := by
  have href : ContinuousAt (stockOwnRef γh ζ γr η) x := continuousAt_stockOwnRef hx
  have hs (ℓ : ℝ) : ContinuousAt
      (fun y => stockPowerScore β (stockOwnRef γh ζ γr η y) ℓ) x := by
    unfold stockPowerScore
    have hsub : ContinuousAt (fun y => stockOwnRef γh ζ γr η y - ℓ) x :=
      href.sub continuousAt_const
    have hmax : ContinuousAt (fun y => max 0 (stockOwnRef γh ζ γr η y - ℓ)) x :=
      continuousAt_const.max hsub
    exact continuousAt_const.mul hmax
  have he (ℓ : ℝ) : ContinuousAt
      (fun y => Real.exp (stockPowerScore β (stockOwnRef γh ζ γr η y) ℓ)) x := by
    simpa only [Function.comp_def] using
      Real.continuous_exp.continuousAt.comp (hs ℓ)
  exact (he _).div ((he _).add (he _)) (by positivity)

/-- The own-reference softmax map is continuous on the whole closed unit interval. -/
theorem continuousOn_stockOwnNext_unit (hγh : 0 ≤ γh) (hγr : 0 ≤ γr) (β : ℝ) :
    ContinuousOn (stockOwnNext γh ζ γr η β) (Set.Icc 0 1) := by
  intro a ha
  apply ContinuousAt.continuousWithinAt
  apply continuousAt_stockOwnNext
  exact (stockOwnLoss_pos_of_mem_Icc hγh hγr ha).ne'

/-- For each fixed hold probability, the own-reference softmax map is continuous in `β`. -/
theorem continuous_stockOwnNext_beta (γh ζ γr η x : ℝ) :
    Continuous (fun β : ℝ => stockOwnNext γh ζ γr η β x) := by
  have hs (ℓ : ℝ) : Continuous
      (fun β : ℝ => stockPowerScore β (stockOwnRef γh ζ γr η x) ℓ) := by
    unfold stockPowerScore
    fun_prop
  have he (ℓ : ℝ) : Continuous
      (fun β : ℝ => Real.exp (stockPowerScore β (stockOwnRef γh ζ γr η x) ℓ)) := by
    simpa only [Function.comp_def] using Real.continuous_exp.comp (hs ℓ)
  exact (he _).div ((he _).add (he _)) (fun β => by positivity)

/-- The two-action softmax is the logistic function of the hold-minus-use score gap. -/
theorem stockOwnNext_eq_logistic_score_gap :
    stockOwnNext γh ζ γr η β x = stockLogistic
      (stockPowerScore β (stockOwnRef γh ζ γr η x) (stockHoldAfter γh ζ γr η) -
        stockPowerScore β (stockOwnRef γh ζ γr η x) (stockUseAfter γr)) := by
  unfold stockOwnNext stockLogistic
  set sh := stockPowerScore β (stockOwnRef γh ζ γr η x) (stockHoldAfter γh ζ γr η)
  set su := stockPowerScore β (stockOwnRef γh ζ γr η x) (stockUseAfter γr)
  have hExp : Real.exp (-(sh - su)) = Real.exp su / Real.exp sh := by
    rw [show -(sh - su) = su - sh by ring, sub_eq_add_neg, Real.exp_add, Real.exp_neg]
    simp [div_eq_mul_inv, mul_comm]
  rw [hExp]
  field_simp [Real.exp_ne_zero]

/-- The difference of the two positive-part shortfalls is a clamped linear function. -/
theorem stock_shortfall_gap_eq_min {ℓu ℓh r : ℝ} (hℓ : ℓu ≤ ℓh) :
    max 0 (r - ℓu) - max 0 (r - ℓh) = min (max 0 (r - ℓu)) (ℓh - ℓu) := by
  have hd : 0 ≤ ℓh - ℓu := sub_nonneg.mpr hℓ
  by_cases h0 : 0 ≤ r - ℓu
  · rw [max_eq_right h0]
    by_cases htd : r - ℓu ≤ ℓh - ℓu
    · have hh : r - ℓh ≤ 0 := by linarith
      rw [max_eq_left hh, min_eq_left htd]
      ring
    · have hdt : ℓh - ℓu ≤ r - ℓu := by linarith
      have hh : 0 ≤ r - ℓh := by linarith
      rw [max_eq_right hh, min_eq_right hdt]
      ring
  · have h0' : r - ℓu ≤ 0 := by linarith
    have hh : r - ℓh ≤ 0 := by linarith
    rw [max_eq_left h0', max_eq_left hh, min_eq_left hd]
    ring

/-- The hold-minus-use score gap is `β` times a clamped shortfall. -/
theorem stockPowerScore_gap_eq_min {ℓu ℓh r : ℝ} (hℓ : ℓu ≤ ℓh) (β : ℝ) :
    stockPowerScore β r ℓh - stockPowerScore β r ℓu =
      β * min (max 0 (r - ℓu)) (ℓh - ℓu) := by
  calc
    stockPowerScore β r ℓh - stockPowerScore β r ℓu =
        β * (max 0 (r - ℓu) - max 0 (r - ℓh)) := by
          simp only [stockPowerScore]
          ring
    _ = β * min (max 0 (r - ℓu)) (ℓh - ℓu) := by rw [stock_shortfall_gap_eq_min hℓ]

/-- The clamped shortfall is nonnegative when the hold power is at least the use power. -/
theorem stock_clamped_shortfall_nonneg {ℓu ℓh r : ℝ} (hℓ : ℓu ≤ ℓh) :
    0 ≤ min (max 0 (r - ℓu)) (ℓh - ℓu) :=
  le_min (le_max_left _ _) (sub_nonneg.mpr hℓ)

/-- For nonnegative strength, the score gap is monotone in the own reference. -/
theorem stockPowerScore_gap_monotone {ℓu ℓh : ℝ} (hℓ : ℓu ≤ ℓh) {β : ℝ} (hβ : 0 ≤ β) :
    Monotone (fun r : ℝ => stockPowerScore β r ℓh - stockPowerScore β r ℓu) := by
  intro a b hab
  change stockPowerScore β a ℓh - stockPowerScore β a ℓu ≤
    stockPowerScore β b ℓh - stockPowerScore β b ℓu
  rw [stockPowerScore_gap_eq_min hℓ, stockPowerScore_gap_eq_min hℓ]
  apply mul_le_mul_of_nonneg_left _ hβ
  apply min_le_min _ le_rfl
  exact max_le_max le_rfl (sub_le_sub_right hab _)

/-- On the unit interval the own-reference map is monotone in the hold probability. -/
theorem stockOwnNext_monotoneOn_unit (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 ≤ γr)
    {β : ℝ} (hβ : 0 ≤ β) : MonotoneOn (stockOwnNext γh ζ γr η β) (Set.Icc 0 1) := by
  have hℓ : stockUseAfter γr ≤ stockHoldAfter γh ζ γr η :=
    (stockHoldAfter_gt_stockUseAfter hγh hθ hγr).le
  intro a ha b hb hab
  simp only [stockOwnNext_eq_logistic_score_gap]
  apply stockLogistic_mono
  apply stockPowerScore_gap_monotone hℓ hβ
  exact stockOwnRef_monotoneOn_unit hγh hθ hγr ha hb hab

/-- For fixed `x`, the own-reference map is monotone in the strength `β` (over all real `β`). -/
theorem stockOwnNext_monotone_beta
    (hℓ : stockUseAfter γr ≤ stockHoldAfter γh ζ γr η) (x : ℝ) :
    Monotone (fun β : ℝ => stockOwnNext γh ζ γr η β x) := by
  intro a b hab
  simp only [stockOwnNext_eq_logistic_score_gap]
  apply stockLogistic_mono
  rw [stockPowerScore_gap_eq_min hℓ, stockPowerScore_gap_eq_min hℓ]
  exact mul_le_mul_of_nonneg_right hab (stock_clamped_shortfall_nonneg hℓ)

/-- Specialized to the actual stock powers, the own-reference map is monotone in `β`. -/
theorem stockOwnNext_monotone_beta_stock (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 ≤ γr)
    (x : ℝ) : Monotone (fun β : ℝ => stockOwnNext γh ζ γr η β x) := by
  exact stockOwnNext_monotone_beta (stockHoldAfter_gt_stockUseAfter hγh hθ hγr).le x

end SafeAgents.StockChain.OwnFixedPoint
