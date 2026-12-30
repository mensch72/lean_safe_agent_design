import Trial.Power.Axioms.TwoRatesStockOwnNoDiscount

/-!
# Own-reference fixed points compared with the soft benchmark

The scalar own-reference map is a logistic function of a clipped reference
shortfall.  This file uses that form to characterize when either endpoint of
the already known interval `[1/2, p_soft]` is fixed, and to locate all fixed
points strictly inside the interval when neither endpoint condition holds.
-/

namespace SafeAgents.StockChain.OwnFixedPoint.SoftComparison

open SafeAgents SafeAgents.Constrained SafeAgents.TwoRates SafeAgents.ProposalEval
open SafeAgents.StockChain.OwnFixedPoint.NoDiscount

variable {γh ζ γr η β x : ℝ}

/-- The difference between the `use` and `hold` positive shortfalls.  It is
zero below `ℓu`, equals `r - ℓu` between the two powers, and equals
`ℓh - ℓu` above `ℓh`. -/
noncomputable def stockRefGap (r ℓh ℓu : ℝ) : ℝ :=
  max 0 (r - ℓu) - max 0 (r - ℓh)

/-- The soft-reference hold probability, written as a logistic function. -/
noncomputable def stockSoftBenchmark (β ℓh ℓu : ℝ) : ℝ :=
  stockLogistic (β * (ℓh - ℓu))

/-- A two-action softmax probability is logistic in the score difference. -/
theorem exp_div_exp_add_eq_stockLogistic (a b : ℝ) :
    Real.exp a / (Real.exp a + Real.exp b) = stockLogistic (a - b) := by
  unfold stockLogistic
  rw [div_eq_div_iff (by positivity) (by positivity)]
  have h : Real.exp a * Real.exp (-(a - b)) = Real.exp b := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [mul_add, mul_one, h, one_mul]

/-- The own-reference map is logistic in `β` times the clipped shortfall gap. -/
theorem stockOwnNext_eq_stockLogistic_gap (γh ζ γr η β x : ℝ) :
    stockOwnNext γh ζ γr η β x =
      stockLogistic (β * stockRefGap (stockOwnRef γh ζ γr η x)
        (stockHoldAfter γh ζ γr η) (stockUseAfter γr)) := by
  unfold stockOwnNext
  rw [exp_div_exp_add_eq_stockLogistic]
  congr 1
  unfold stockPowerScore stockRefGap
  ring

/-- The logistic benchmark agrees with the expression used in the original
fixed-point bounds. -/
theorem stockSoftBenchmark_eq (β ℓh ℓu : ℝ) :
    stockSoftBenchmark β ℓh ℓu =
      1 / (1 + Real.exp (-(β * (ℓh - ℓu)))) := by
  rfl

@[simp] theorem stockLogistic_zero : stockLogistic 0 = 1 / 2 := by
  norm_num [stockLogistic]

/-- Below the use power, the clipped gap is zero. -/
theorem stockRefGap_eq_zero_of_le {r ℓh ℓu : ℝ} (hℓ : ℓu ≤ ℓh) (h : r ≤ ℓu) :
    stockRefGap r ℓh ℓu = 0 := by
  have h' : r ≤ ℓh := h.trans hℓ
  simp [stockRefGap, max_eq_left (sub_nonpos.mpr h), max_eq_left (sub_nonpos.mpr h')]

/-- Between the two continuation powers, the clipped gap is `r - ℓu`. -/
theorem stockRefGap_eq_middle {r ℓh ℓu : ℝ} (hlu : ℓu ≤ r) (hrh : r ≤ ℓh) :
    stockRefGap r ℓh ℓu = r - ℓu := by
  rw [stockRefGap, max_eq_right (sub_nonneg.mpr hlu),
    max_eq_left (sub_nonpos.mpr hrh)]
  ring

/-- Above the hold power, the clipped gap is the full power difference. -/
theorem stockRefGap_eq_full_of_le {r ℓh ℓu : ℝ} (hℓ : ℓu ≤ ℓh) (h : ℓh ≤ r) :
    stockRefGap r ℓh ℓu = ℓh - ℓu := by
  have hu : ℓu ≤ r := hℓ.trans h
  rw [stockRefGap, max_eq_right (sub_nonneg.mpr hu),
    max_eq_right (sub_nonneg.mpr h)]
  ring

/-- The clipped gap is nonnegative when `ℓu ≤ ℓh`. -/
theorem stockRefGap_nonneg {r ℓh ℓu : ℝ} (hℓ : ℓu ≤ ℓh) :
    0 ≤ stockRefGap r ℓh ℓu := by
  unfold stockRefGap
  have h := max_le_max_left 0 (show r - ℓh ≤ r - ℓu by linarith)
  linarith

/-- The clipped gap never exceeds the full power difference. -/
theorem stockRefGap_le_full {r ℓh ℓu : ℝ} (hℓ : ℓu ≤ ℓh) :
    stockRefGap r ℓh ℓu ≤ ℓh - ℓu := by
  have hmax : max 0 (r - ℓu) ≤ (ℓh - ℓu) + max 0 (r - ℓh) := by
    rcases le_total r ℓh with hr | hr
    · refine max_le ?_ ?_
      · have h := le_max_left 0 (r - ℓh)
        linarith
      · nlinarith [le_max_left 0 (r - ℓh), hℓ]
    · rw [max_eq_right (by linarith : 0 ≤ r - ℓh),
        max_eq_right (by linarith : 0 ≤ r - ℓu)]
      linarith
  unfold stockRefGap
  linarith

/-- For distinct continuation powers, the gap vanishes exactly below `ℓu`. -/
theorem stockRefGap_eq_zero_iff {r ℓh ℓu : ℝ} (hℓ : ℓu < ℓh) :
    stockRefGap r ℓh ℓu = 0 ↔ r ≤ ℓu := by
  constructor
  · intro hg
    by_contra! hr
    rcases le_total r ℓh with hrh | hrh
    · rw [stockRefGap_eq_middle hr.le hrh] at hg
      linarith
    · rw [stockRefGap_eq_full_of_le hℓ.le hrh] at hg
      linarith
  · exact stockRefGap_eq_zero_of_le hℓ.le

/-- For distinct continuation powers, the gap equals the full difference
exactly above `ℓh`. -/
theorem stockRefGap_eq_full_iff {r ℓh ℓu : ℝ} (hℓ : ℓu < ℓh) :
    stockRefGap r ℓh ℓu = ℓh - ℓu ↔ ℓh ≤ r := by
  constructor
  · intro hg
    by_contra! hr
    rcases le_total r ℓu with hru | hru
    · rw [stockRefGap_eq_zero_of_le hℓ.le hru] at hg
      linarith
    · rw [stockRefGap_eq_middle hru hr.le] at hg
      linarith
  · exact stockRefGap_eq_full_of_le hℓ.le

/-- For positive strength and distinct continuation powers, `1/2` is a fixed
point exactly when its own reference is at most the use power. -/
theorem stockOwnFixedPoint_half_iff (hℓ :
    stockUseAfter γr < stockHoldAfter γh ζ γr η) {β : ℝ} (hβ : 0 < β) :
    stockOwnFixedPoint γh ζ γr η β (1 / 2) ↔
      stockOwnRef γh ζ γr η (1 / 2) ≤ stockUseAfter γr := by
  constructor
  · intro hx
    rw [stockOwnFixedPoint, stockOwnNext_eq_stockLogistic_gap] at hx
    have hlog : stockLogistic (β * stockRefGap (stockOwnRef γh ζ γr η (1 / 2))
        (stockHoldAfter γh ζ γr η) (stockUseAfter γr)) = stockLogistic 0 := by
      rw [stockLogistic_zero]
      exact hx.symm
    have harg := stockLogistic_strictMono.injective hlog
    have hg : stockRefGap (stockOwnRef γh ζ γr η (1 / 2))
        (stockHoldAfter γh ζ γr η) (stockUseAfter γr) = 0 :=
      (mul_eq_zero.mp harg).resolve_left hβ.ne'
    exact (stockRefGap_eq_zero_iff hℓ).mp hg
  · intro h
    rw [stockOwnFixedPoint, stockOwnNext_eq_stockLogistic_gap,
      stockRefGap_eq_zero_of_le hℓ.le h, mul_zero]
    exact stockLogistic_zero.symm

/-- For positive strength and distinct continuation powers, the soft benchmark
is a fixed point exactly when its own reference reaches the hold power. -/
theorem stockOwnFixedPoint_soft_iff (hℓ :
    stockUseAfter γr < stockHoldAfter γh ζ γr η) {β : ℝ} (hβ : 0 < β) :
    stockOwnFixedPoint γh ζ γr η β
        (stockSoftBenchmark β (stockHoldAfter γh ζ γr η) (stockUseAfter γr)) ↔
      stockHoldAfter γh ζ γr η ≤ stockOwnRef γh ζ γr η
        (stockSoftBenchmark β (stockHoldAfter γh ζ γr η) (stockUseAfter γr)) := by
  constructor
  · intro hx
    rw [stockOwnFixedPoint, stockOwnNext_eq_stockLogistic_gap] at hx
    have hlog : stockLogistic (β * stockRefGap (stockOwnRef γh ζ γr η
          (stockSoftBenchmark β (stockHoldAfter γh ζ γr η) (stockUseAfter γr)))
          (stockHoldAfter γh ζ γr η) (stockUseAfter γr)) =
        stockLogistic (β * (stockHoldAfter γh ζ γr η - stockUseAfter γr)) := by
      exact hx.symm
    have harg := stockLogistic_strictMono.injective hlog
    have hg : stockRefGap (stockOwnRef γh ζ γr η
          (stockSoftBenchmark β (stockHoldAfter γh ζ γr η) (stockUseAfter γr)))
          (stockHoldAfter γh ζ γr η) (stockUseAfter γr) =
        stockHoldAfter γh ζ γr η - stockUseAfter γr :=
      mul_left_cancel₀ hβ.ne' harg
    exact (stockRefGap_eq_full_iff hℓ).mp hg
  · intro h
    rw [stockOwnFixedPoint, stockOwnNext_eq_stockLogistic_gap,
      stockRefGap_eq_full_of_le hℓ.le h]
    rfl

/-- If neither endpoint condition holds, every fixed point lies strictly
between `1/2` and the soft benchmark. -/
theorem stockOwnFixedPoint_strict_interior (hℓ :
    stockUseAfter γr < stockHoldAfter γh ζ γr η) {β x : ℝ} (hβ : 0 < β)
    (hlow : stockUseAfter γr < stockOwnRef γh ζ γr η (1 / 2))
    (hhigh : stockOwnRef γh ζ γr η
      (stockSoftBenchmark β (stockHoldAfter γh ζ γr η) (stockUseAfter γr)) <
        stockHoldAfter γh ζ γr η)
    (hx : stockOwnFixedPoint γh ζ γr η β x) :
    1 / 2 < x ∧ x < stockSoftBenchmark β (stockHoldAfter γh ζ γr η) (stockUseAfter γr) := by
  have hhalf : 1 / 2 ≤ x := by
    rw [stockOwnFixedPoint] at hx
    rw [hx]
    exact stockOwnNext_ge_half hβ.le hℓ.le x
  have hsoft : x ≤ stockSoftBenchmark β (stockHoldAfter γh ζ γr η) (stockUseAfter γr) := by
    have h := stockOwnFixedPoint_le hℓ.le hβ.le hx
    simpa only [stockSoftBenchmark, stockLogistic] using h
  constructor
  · rcases hhalf.eq_or_lt with heq | hlt
    · exfalso
      have hfix : stockOwnFixedPoint γh ζ γr η β (1 / 2) := by
        rwa [heq]
      have := (stockOwnFixedPoint_half_iff hℓ hβ).mp hfix
      linarith
    · exact hlt
  · rcases hsoft.eq_or_lt with heq | hlt
    · exfalso
      have hfix : stockOwnFixedPoint γh ζ γr η β
          (stockSoftBenchmark β (stockHoldAfter γh ζ γr η) (stockUseAfter γr)) := by
        rwa [← heq]
      have := (stockOwnFixedPoint_soft_iff hℓ hβ).mp hfix
      linarith
    · exact hlt

/-- The full hold trajectory loss is positive. -/
theorem stockFullHoldLoss_pos (hγh : 0 ≤ γh) (hγr : 0 ≤ γr) :
    0 < stockHoldLoss γh ζ γr η := by
  unfold stockHoldLoss
  apply add_pos_of_pos_of_nonneg
  · apply Real.rpow_pos_of_pos
    unfold stockStartCount
    have := Real.rpow_nonneg hγh ζ
    linarith
  · exact mul_nonneg hγr (stockHoldTailLoss_pos hγh hγr).le

/-- The full use trajectory loss is positive. -/
theorem stockFullUseLoss_pos (hγh : 0 ≤ γh) (hγr : 0 ≤ γr) :
    0 < stockUseLoss γh ζ γr η := by
  unfold stockUseLoss
  apply add_pos_of_pos_of_nonneg
  · apply Real.rpow_pos_of_pos
    unfold stockStartCount
    have := Real.rpow_nonneg hγh ζ
    linarith
  · exact mul_nonneg hγr (stockUseTailLoss_pos hγr).le

/-- With positive discounting, the full hold loss is strictly below the full
use loss. -/
theorem stockFullHoldLoss_lt_fullUseLoss (hγh : 0 < γh) (hθ : 0 < η / ζ)
    (hγr : 0 < γr) : stockHoldLoss γh ζ γr η < stockUseLoss γh ζ γr η := by
  unfold stockHoldLoss stockUseLoss
  have h := stockHoldTailLoss_lt_useTailLoss hγh hθ hγr.le
  nlinarith [mul_lt_mul_of_pos_left h hγr]

/-- The own loss is positive at every probability in `[0,1]`. -/
theorem stockOwnLoss_pos_of_mem_Icc (hγh : 0 ≤ γh) (hγr : 0 ≤ γr)
    {x : ℝ} (hx : x ∈ Set.Icc 0 1) : 0 < stockOwnLoss γh ζ γr η x := by
  rcases hx with ⟨hx0, hx1⟩
  have hH := stockFullHoldLoss_pos (γh := γh) (ζ := ζ) (γr := γr) (η := η) hγh hγr
  have hU := stockFullUseLoss_pos (γh := γh) (ζ := ζ) (γr := γr) (η := η) hγh hγr
  by_cases hxzero : x = 0
  · subst x
    simpa [stockOwnLoss] using hU
  · have hxpos : 0 < x := lt_of_le_of_ne hx0 (Ne.symm hxzero)
    unfold stockOwnLoss
    exact add_pos_of_pos_of_nonneg (mul_pos hxpos hH)
      (mul_nonneg (sub_nonneg.mpr hx1) hU.le)

/-- For positive discounting, the own loss is strictly decreasing on `[0,1]`. -/
theorem stockOwnLoss_strictAntiOn (hγh : 0 < γh) (hθ : 0 < η / ζ)
    (hγr : 0 < γr) : StrictAntiOn (stockOwnLoss γh ζ γr η) (Set.Icc 0 1) := by
  intro x hx y hy hxy
  have hfull := stockFullHoldLoss_lt_fullUseLoss hγh hθ hγr
  have hprod : 0 < (y - x) * (stockUseLoss γh ζ γr η - stockHoldLoss γh ζ γr η) :=
    mul_pos (sub_pos.mpr hxy) (sub_pos.mpr hfull)
  unfold stockOwnLoss
  nlinarith

/-- Consequently the explicit own reference is strictly increasing on `[0,1]`
when `γr > 0`. -/
theorem stockOwnRef_strictMonoOn (hγh : 0 < γh) (hθ : 0 < η / ζ)
    (hγr : 0 < γr) : StrictMonoOn (stockOwnRef γh ζ γr η) (Set.Icc 0 1) := by
  intro x hx y hy hxy
  have hloss : stockOwnLoss γh ζ γr η y < stockOwnLoss γh ζ γr η x :=
    stockOwnLoss_strictAntiOn hγh hθ hγr hx hy hxy
  have hposx := stockOwnLoss_pos_of_mem_Icc (γh := γh) (ζ := ζ) (γr := γr) (η := η)
    hγh.le hγr.le hx
  have hposy := stockOwnLoss_pos_of_mem_Icc (γh := γh) (ζ := ζ) (γr := γr) (η := η)
    hγh.le hγr.le hy
  unfold stockOwnRef
  rw [neg_lt_neg_iff]
  exact (Real.logb_lt_logb_iff (by norm_num) hposy hposx).2 hloss

/-- Non-strict monotonicity of the own reference on probability inputs. -/
theorem stockOwnRef_monoOn (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 < γr) :
    MonotoneOn (stockOwnRef γh ζ γr η) (Set.Icc 0 1) :=
  (stockOwnRef_strictMonoOn hγh hθ hγr).monotoneOn

/-- The soft benchmark is a positive probability. -/
theorem stockSoftBenchmark_pos (β ℓh ℓu : ℝ) : 0 < stockSoftBenchmark β ℓh ℓu :=
  stockLogistic_pos _

/-- The soft benchmark is strictly below one. -/
theorem stockSoftBenchmark_lt_one (β ℓh ℓu : ℝ) : stockSoftBenchmark β ℓh ℓu < 1 :=
  stockLogistic_lt_one _

/-- For nonnegative strength and ordered continuation powers, the soft
benchmark lies above `1/2`. -/
theorem half_le_stockSoftBenchmark {β ℓh ℓu : ℝ} (hβ : 0 ≤ β) (hℓ : ℓu ≤ ℓh) :
    1 / 2 ≤ stockSoftBenchmark β ℓh ℓu := by
  have harg : 0 ≤ β * (ℓh - ℓu) := mul_nonneg hβ (sub_nonneg.mpr hℓ)
  have h := stockLogistic_mono harg
  simpa only [stockSoftBenchmark, stockLogistic_zero] using h

/-- If the own reference at the soft benchmark is still at most the use power,
then `1/2` is the unique own-reference fixed point. -/
theorem stockOwnFixedPoint_half_unique_of_soft_ref_le_use
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 < γr) {β : ℝ} (hβ : 0 ≤ β)
    (h : stockOwnRef γh ζ γr η
      (stockSoftBenchmark β (stockHoldAfter γh ζ γr η) (stockUseAfter γr)) ≤
        stockUseAfter γr) :
    stockOwnFixedPoint γh ζ γr η β (1 / 2) ∧
      ∀ y : ℝ, stockOwnFixedPoint γh ζ γr η β y → y = 1 / 2 := by
  let p := stockSoftBenchmark β (stockHoldAfter γh ζ γr η) (stockUseAfter γr)
  change stockOwnRef γh ζ γr η p ≤ stockUseAfter γr at h
  have hℓ : stockUseAfter γr < stockHoldAfter γh ζ γr η :=
    stockHoldAfter_gt_stockUseAfter hγh hθ hγr.le
  have hp_half : 1 / 2 ≤ p := half_le_stockSoftBenchmark hβ hℓ.le
  have hp_pos : 0 < p := stockSoftBenchmark_pos _ _ _
  have hp_lt_one : p < 1 := stockSoftBenchmark_lt_one _ _ _
  have hpmem : p ∈ Set.Icc (0 : ℝ) 1 := ⟨hp_pos.le, hp_lt_one.le⟩
  have hhalfmem : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by constructor <;> norm_num
  have hhalf_ref : stockOwnRef γh ζ γr η (1 / 2) ≤ stockOwnRef γh ζ γr η p :=
    stockOwnRef_monoOn hγh hθ hγr hhalfmem hpmem hp_half
  have hhalf_fixed : stockOwnFixedPoint γh ζ γr η β (1 / 2) :=
    stockOwnFixedPoint_half hℓ.le (hhalf_ref.trans h)
  refine ⟨hhalf_fixed, ?_⟩
  intro y hy
  have hybounds := stockOwnFixedPoint_bounds hy
  have hymem : y ∈ Set.Icc (0 : ℝ) 1 := ⟨hybounds.1.le, hybounds.2.le⟩
  have hyp : y ≤ p := by
    change y ≤ stockSoftBenchmark β (stockHoldAfter γh ζ γr η) (stockUseAfter γr)
    simpa only [stockSoftBenchmark, stockLogistic] using
      (stockOwnFixedPoint_le hℓ.le hβ hy)
  have hyref : stockOwnRef γh ζ γr η y ≤ stockOwnRef γh ζ γr η p :=
    stockOwnRef_monoOn hγh hθ hγr hymem hpmem hyp
  have hry : stockOwnRef γh ζ γr η y ≤ stockUseAfter γr := hyref.trans h
  have hnext : stockOwnNext γh ζ γr η β y = 1 / 2 := by
    rw [stockOwnNext_eq_stockLogistic_gap, stockRefGap_eq_zero_of_le hℓ.le hry, mul_zero]
    exact stockLogistic_zero
  rw [stockOwnFixedPoint] at hy
  rw [hnext] at hy
  exact hy

/-- If the own reference at `1/2` already reaches the hold power, then the
soft benchmark is the unique own-reference fixed point. -/
theorem stockOwnFixedPoint_soft_unique_of_half_ref_ge_hold
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 < γr) {β : ℝ} (hβ : 0 ≤ β)
    (h : stockHoldAfter γh ζ γr η ≤ stockOwnRef γh ζ γr η (1 / 2)) :
    stockOwnFixedPoint γh ζ γr η β
        (stockSoftBenchmark β (stockHoldAfter γh ζ γr η) (stockUseAfter γr)) ∧
      ∀ y : ℝ, stockOwnFixedPoint γh ζ γr η β y →
        y = stockSoftBenchmark β (stockHoldAfter γh ζ γr η) (stockUseAfter γr) := by
  let p := stockSoftBenchmark β (stockHoldAfter γh ζ γr η) (stockUseAfter γr)
  have hℓ : stockUseAfter γr < stockHoldAfter γh ζ γr η :=
    stockHoldAfter_gt_stockUseAfter hγh hθ hγr.le
  have hp_half : 1 / 2 ≤ p := half_le_stockSoftBenchmark hβ hℓ.le
  have hp_pos : 0 < p := stockSoftBenchmark_pos _ _ _
  have hp_lt_one : p < 1 := stockSoftBenchmark_lt_one _ _ _
  have hpmem : p ∈ Set.Icc (0 : ℝ) 1 := ⟨hp_pos.le, hp_lt_one.le⟩
  have hhalfmem : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by constructor <;> norm_num
  have href_p : stockOwnRef γh ζ γr η (1 / 2) ≤ stockOwnRef γh ζ γr η p :=
    stockOwnRef_monoOn hγh hθ hγr hhalfmem hpmem hp_half
  have hp_fixed : stockOwnFixedPoint γh ζ γr η β p := by
    have hs := stockOwnFixedPoint_soft (γh := γh) (ζ := ζ) (γr := γr) (η := η)
      (β := β) hℓ.le (h.trans href_p)
    simpa only [p, stockSoftBenchmark, stockLogistic] using hs
  refine ⟨hp_fixed, ?_⟩
  intro y hy
  have hybounds := stockOwnFixedPoint_bounds hy
  have hymem : y ∈ Set.Icc (0 : ℝ) 1 := ⟨hybounds.1.le, hybounds.2.le⟩
  have hyhalf : 1 / 2 ≤ y := stockOwnFixedPoint_ge_half hγh hθ hγr.le hβ hy
  have hr : stockOwnRef γh ζ γr η (1 / 2) ≤ stockOwnRef γh ζ γr η y :=
    stockOwnRef_monoOn hγh hθ hγr hhalfmem hymem hyhalf
  have hry : stockHoldAfter γh ζ γr η ≤ stockOwnRef γh ζ γr η y := h.trans hr
  have hnext : stockOwnNext γh ζ γr η β y = p := by
    rw [stockOwnNext_eq_stockLogistic_gap, stockRefGap_eq_full_of_le hℓ.le hry]
    rfl
  rw [stockOwnFixedPoint] at hy
  rw [hnext] at hy
  exact hy

/-- The clipped gap is the use shortfall capped by the full power difference. -/
theorem stockRefGap_eq_min {r ℓh ℓu : ℝ} (hℓ : ℓu ≤ ℓh) :
    stockRefGap r ℓh ℓu = min (max 0 (r - ℓu)) (ℓh - ℓu) := by
  rcases le_total r ℓu with hr | hr
  · rw [stockRefGap_eq_zero_of_le hℓ hr, max_eq_left (sub_nonpos.mpr hr),
      min_eq_left (sub_nonneg.mpr hℓ)]
  · rcases le_total r ℓh with hrh | hrh
    · rw [stockRefGap_eq_middle hr hrh, max_eq_right (sub_nonneg.mpr hr),
        min_eq_left (by linarith : r - ℓu ≤ ℓh - ℓu)]
    · rw [stockRefGap_eq_full_of_le hℓ hrh,
        max_eq_right (by linarith : 0 ≤ r - ℓu),
        min_eq_right (by linarith : ℓh - ℓu ≤ r - ℓu)]

/-- The clipped gap is monotone in the own reference. -/
theorem stockRefGap_mono {ℓh ℓu r s : ℝ} (hℓ : ℓu ≤ ℓh) (hrs : r ≤ s) :
    stockRefGap r ℓh ℓu ≤ stockRefGap s ℓh ℓu := by
  rw [stockRefGap_eq_min hℓ, stockRefGap_eq_min hℓ]
  exact min_le_min (max_le_max (le_refl 0) (sub_le_sub_right hrs ℓu)) (le_refl _)

/-- A quantitative endpoint bracket for every fixed point.  The lower endpoint
is obtained by evaluating the clipped gap at `r(1/2)`, and the upper endpoint
by evaluating it at `r(p_soft)`.  Both are at least as tight as the standard
`[1/2, p_soft]` bracket. -/
theorem stockOwnFixedPoint_endpoint_gap_bracket
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 < γr) {β x : ℝ} (hβ : 0 ≤ β)
    (hx : stockOwnFixedPoint γh ζ γr η β x) :
    stockLogistic (β * stockRefGap (stockOwnRef γh ζ γr η (1 / 2))
        (stockHoldAfter γh ζ γr η) (stockUseAfter γr)) ≤ x ∧
      x ≤ stockLogistic (β * stockRefGap (stockOwnRef γh ζ γr η
        (stockSoftBenchmark β (stockHoldAfter γh ζ γr η) (stockUseAfter γr)))
        (stockHoldAfter γh ζ γr η) (stockUseAfter γr)) := by
  let p := stockSoftBenchmark β (stockHoldAfter γh ζ γr η) (stockUseAfter γr)
  change stockLogistic (β * stockRefGap (stockOwnRef γh ζ γr η (1 / 2))
      (stockHoldAfter γh ζ γr η) (stockUseAfter γr)) ≤ x ∧
    x ≤ stockLogistic (β * stockRefGap (stockOwnRef γh ζ γr η p)
      (stockHoldAfter γh ζ γr η) (stockUseAfter γr))
  have hℓ : stockUseAfter γr < stockHoldAfter γh ζ γr η :=
    stockHoldAfter_gt_stockUseAfter hγh hθ hγr.le
  have hp_half : 1 / 2 ≤ p := half_le_stockSoftBenchmark hβ hℓ.le
  have hp_pos : 0 < p := stockSoftBenchmark_pos _ _ _
  have hp_lt_one : p < 1 := stockSoftBenchmark_lt_one _ _ _
  have hpmem : p ∈ Set.Icc (0 : ℝ) 1 := ⟨hp_pos.le, hp_lt_one.le⟩
  have hhalfmem : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by constructor <;> norm_num
  have hybounds := stockOwnFixedPoint_bounds hx
  have hymem : x ∈ Set.Icc (0 : ℝ) 1 := ⟨hybounds.1.le, hybounds.2.le⟩
  have hyhalf : 1 / 2 ≤ x := stockOwnFixedPoint_ge_half hγh hθ hγr.le hβ hx
  have hyp : x ≤ p := by
    change x ≤ stockSoftBenchmark β (stockHoldAfter γh ζ γr η) (stockUseAfter γr)
    simpa only [stockSoftBenchmark, stockLogistic] using
      (stockOwnFixedPoint_le hℓ.le hβ hx)
  have hr_lower : stockOwnRef γh ζ γr η (1 / 2) ≤ stockOwnRef γh ζ γr η x :=
    stockOwnRef_monoOn hγh hθ hγr hhalfmem hymem hyhalf
  have hr_upper : stockOwnRef γh ζ γr η x ≤ stockOwnRef γh ζ γr η p :=
    stockOwnRef_monoOn hγh hθ hγr hymem hpmem hyp
  have hgap_lower := stockRefGap_mono (r := stockOwnRef γh ζ γr η (1 / 2))
    (s := stockOwnRef γh ζ γr η x) hℓ.le hr_lower
  have hgap_upper := stockRefGap_mono (r := stockOwnRef γh ζ γr η x)
    (s := stockOwnRef γh ζ γr η p) hℓ.le hr_upper
  have hxform : x = stockLogistic (β * stockRefGap (stockOwnRef γh ζ γr η x)
      (stockHoldAfter γh ζ γr η) (stockUseAfter γr)) := by
    rw [stockOwnFixedPoint, stockOwnNext_eq_stockLogistic_gap] at hx
    exact hx
  constructor
  · rw [hxform]
    exact stockLogistic_mono (mul_le_mul_of_nonneg_left hgap_lower hβ)
  · rw [hxform]
    exact stockLogistic_mono (mul_le_mul_of_nonneg_left hgap_upper hβ)

/-- A rational-loss parameter choice used for explicit examples. -/
theorem stockOwnLoss_numeric_example (x : ℝ) :
    stockOwnLoss 1 1 (1 / 2) 1 x = 5 / 4 - (3 / 8) * x := by
  norm_num [stockOwnLoss, stockHoldLoss, stockUseLoss, stockHoldTailLoss,
    stockUseTailLoss, stockStartCount, Real.rpow_neg_one]
  ring

/-- The hold tail loss in the rational-loss example. -/
theorem stockHoldTailLoss_numeric_example :
    stockHoldTailLoss 1 1 (1 / 2) 1 = 3 / 4 := by
  norm_num [stockHoldTailLoss, stockStartCount, Real.rpow_neg_one]

/-- The use tail loss in the rational-loss example. -/
theorem stockUseTailLoss_numeric_example : stockUseTailLoss (1 / 2) = 3 / 2 := by
  norm_num [stockUseTailLoss]

/-- At `γh = ζ = η = β = 1` and `γr = 1/2`, there is a fixed point strictly
between `1/2` and the soft benchmark.  All hypotheses are discharged by exact
rational arithmetic and logarithm monotonicity. -/
theorem explicit_strict_interior_example :
    ∃ x : ℝ, stockOwnFixedPoint 1 1 (1 / 2) 1 1 x ∧ 1 / 2 < x ∧
      x < stockSoftBenchmark 1 (stockHoldAfter 1 1 (1 / 2) 1) (stockUseAfter (1 / 2)) := by
  have hγh : (0 : ℝ) < 1 := by norm_num
  have hθ : (0 : ℝ) < 1 / 1 := by norm_num
  have hγr : (0 : ℝ) < 1 / 2 := by norm_num
  have hℓ : stockUseAfter (1 / 2) < stockHoldAfter 1 1 (1 / 2) 1 :=
    stockHoldAfter_gt_stockUseAfter hγh hθ hγr.le
  have hlow : stockUseAfter (1 / 2) < stockOwnRef 1 1 (1 / 2) 1 (1 / 2) := by
    have hL : 0 < stockOwnLoss 1 1 (1 / 2) 1 (1 / 2) :=
      stockOwnLoss_pos_of_mem_Icc (by norm_num) (by norm_num) (by constructor <;> norm_num)
    have hU : 0 < stockUseTailLoss (1 / 2) := stockUseTailLoss_pos (by norm_num)
    unfold stockUseAfter stockOwnRef
    rw [neg_lt_neg_iff, Real.logb_lt_logb_iff (by norm_num) hL hU]
    rw [stockOwnLoss_numeric_example, stockUseTailLoss_numeric_example]
    norm_num
  let p := stockSoftBenchmark 1 (stockHoldAfter 1 1 (1 / 2) 1) (stockUseAfter (1 / 2))
  have hp_pos : 0 < p := stockSoftBenchmark_pos _ _ _
  have hp_lt_one : p < 1 := stockSoftBenchmark_lt_one _ _ _
  have hhigh : stockOwnRef 1 1 (1 / 2) 1 p < stockHoldAfter 1 1 (1 / 2) 1 := by
    have hL : 0 < stockOwnLoss 1 1 (1 / 2) 1 p :=
      stockOwnLoss_pos_of_mem_Icc (by norm_num) (by norm_num) ⟨hp_pos.le, hp_lt_one.le⟩
    have hH : 0 < stockHoldTailLoss 1 1 (1 / 2) 1 :=
      stockHoldTailLoss_pos (by norm_num) (by norm_num)
    unfold stockOwnRef stockHoldAfter
    rw [neg_lt_neg_iff, Real.logb_lt_logb_iff (by norm_num) hH hL]
    rw [stockOwnLoss_numeric_example, stockHoldTailLoss_numeric_example]
    nlinarith
  obtain ⟨x, hx, hxhalf, hxone⟩ := exists_stockOwnFixedPoint
    (γh := (1 : ℝ)) (ζ := (1 : ℝ)) (γr := (1 / 2 : ℝ)) (η := (1 : ℝ)) (β := (1 : ℝ))
    hγh (by norm_num) hθ hγr.le (by norm_num)
  have hi := stockOwnFixedPoint_strict_interior hℓ (by norm_num : (0 : ℝ) < 1) hlow hhigh hx
  exact ⟨x, hx, hi.1, hi.2⟩

/-- A second rational-loss family, with larger positive discounting. -/
theorem stockOwnLoss_unique_half_numeric_example (x : ℝ) :
    stockOwnLoss 1 1 2 1 x = 13 / 2 - 3 * x := by
  norm_num [stockOwnLoss, stockHoldLoss, stockUseLoss, stockHoldTailLoss,
    stockUseTailLoss, stockStartCount, Real.rpow_neg_one]
  ring

/-- The use tail loss in the unique-half example. -/
theorem stockUseTailLoss_unique_half_numeric_example : stockUseTailLoss 2 = 3 := by
  norm_num [stockUseTailLoss]

/-- At `γh = ζ = η = β = 1` and `γr = 2`, `1/2` is fixed and every other
candidate fixed point equals it. -/
theorem explicit_unique_half_example :
    stockOwnFixedPoint 1 1 2 1 1 (1 / 2) ∧
      ∀ y : ℝ, stockOwnFixedPoint 1 1 2 1 1 y → y = 1 / 2 := by
  have hγh : (0 : ℝ) < 1 := by norm_num
  have hθ : (0 : ℝ) < 1 / 1 := by norm_num
  have hγr : (0 : ℝ) < 2 := by norm_num
  have href_of_three_le {z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) 1)
      (hthree : 3 ≤ stockOwnLoss 1 1 2 1 z) :
      stockOwnRef 1 1 2 1 z ≤ stockUseAfter 2 := by
    have hL : 0 < stockOwnLoss 1 1 2 1 z :=
      stockOwnLoss_pos_of_mem_Icc (by norm_num) (by norm_num) hz
    have hU : 0 < stockUseTailLoss 2 := stockUseTailLoss_pos (by norm_num)
    unfold stockOwnRef stockUseAfter
    rw [neg_le_neg_iff, Real.logb_le_logb (by norm_num) hU hL]
    rw [stockUseTailLoss_unique_half_numeric_example]
    exact hthree
  let p := stockSoftBenchmark 1 (stockHoldAfter 1 1 2 1) (stockUseAfter 2)
  have hp_pos : 0 < p := stockSoftBenchmark_pos _ _ _
  have hp_lt_one : p < 1 := stockSoftBenchmark_lt_one _ _ _
  have hp_condition : stockOwnRef 1 1 2 1 p ≤ stockUseAfter 2 := by
    apply href_of_three_le ⟨hp_pos.le, hp_lt_one.le⟩
    rw [stockOwnLoss_unique_half_numeric_example]
    nlinarith
  exact stockOwnFixedPoint_half_unique_of_soft_ref_le_use
    hγh hθ hγr (by norm_num : (0 : ℝ) ≤ 1) hp_condition

/-- The negative one-half real power of sixteen. -/
theorem rpow_sixteen_neg_half_example : (16 : ℝ) ^ (-(1 / 2 : ℝ)) = 1 / 4 := by
  have h16 : (16 : ℝ) ^ (1 / (2 : ℝ)) = 4 := by
    convert Real.pow_rpow_inv_natCast (x := (4 : ℝ)) (n := 2) (by norm_num) (by norm_num) using 1
    norm_num
  rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 16), h16]
  norm_num

/-- The negative one-half real power of two, written using `√2`. -/
theorem rpow_two_neg_half_example : (2 : ℝ) ^ (-(1 / 2 : ℝ)) = Real.sqrt 2 / 2 := by
  rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), ← Real.sqrt_eq_rpow]
  have hpos : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  field_simp [hpos.ne']
  nlinarith

/-- The own loss in the explicit high-reference example, with
`b = 2^(-1/2) = √2/2`. -/
theorem stockOwnLoss_unique_soft_numeric_example (x : ℝ) :
    stockOwnLoss 15 1 (1 / 16) (1 / 2) x =
      (81 + ((Real.sqrt 2 / 2) - 13) * x) / 256 := by
  simp only [stockOwnLoss, stockHoldLoss, stockUseLoss, stockHoldTailLoss,
    stockUseTailLoss, stockStartCount, Real.rpow_one]
  norm_num
  rw [rpow_two_neg_half_example]
  ring

/-- The hold tail loss in the explicit high-reference example. -/
theorem stockHoldTailLoss_unique_soft_numeric_example :
    stockHoldTailLoss 15 1 (1 / 16) (1 / 2) =
      1 / 4 + (Real.sqrt 2 / 2) / 16 := by
  simp only [stockHoldTailLoss, stockStartCount, Real.rpow_one]
  norm_num
  rw [rpow_two_neg_half_example]
  ring

/-- At `γh = 15`, `ζ = 1`, `η = 1/2`, `γr = 1/16` and `β = 1`,
the soft benchmark is fixed and every fixed point equals it. -/
theorem explicit_unique_soft_example :
    stockOwnFixedPoint 15 1 (1 / 16) (1 / 2) 1
        (stockSoftBenchmark 1 (stockHoldAfter 15 1 (1 / 16) (1 / 2))
          (stockUseAfter (1 / 16))) ∧
      ∀ y : ℝ, stockOwnFixedPoint 15 1 (1 / 16) (1 / 2) 1 y →
        y = stockSoftBenchmark 1 (stockHoldAfter 15 1 (1 / 16) (1 / 2))
          (stockUseAfter (1 / 16)) := by
  have hγh : (0 : ℝ) < 15 := by norm_num
  have hθ : (0 : ℝ) < (1 / 2) / 1 := by norm_num
  have hγr : (0 : ℝ) < 1 / 16 := by norm_num
  have hhalfmem : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by constructor <;> norm_num
  have hL : 0 < stockOwnLoss 15 1 (1 / 16) (1 / 2) (1 / 2) :=
    stockOwnLoss_pos_of_mem_Icc hγh.le hγr.le hhalfmem
  have hH : 0 < stockHoldTailLoss 15 1 (1 / 16) (1 / 2) :=
    stockHoldTailLoss_pos hγh.le hγr.le
  have hcondition : stockHoldAfter 15 1 (1 / 16) (1 / 2) ≤
      stockOwnRef 15 1 (1 / 16) (1 / 2) (1 / 2) := by
    unfold stockHoldAfter stockOwnRef
    rw [neg_le_neg_iff, Real.logb_le_logb (by norm_num) hL hH]
    rw [stockOwnLoss_unique_soft_numeric_example,
      stockHoldTailLoss_unique_soft_numeric_example]
    have hsqrt : (7 / 5 : ℝ) < Real.sqrt 2 :=
      (Real.lt_sqrt (by norm_num : (0 : ℝ) ≤ 7 / 5)).2 (by norm_num)
    nlinarith
  exact stockOwnFixedPoint_soft_unique_of_half_ref_ge_hold
    hγh hθ hγr (by norm_num : (0 : ℝ) ≤ 1) hcondition

end SafeAgents.StockChain.OwnFixedPoint.SoftComparison
