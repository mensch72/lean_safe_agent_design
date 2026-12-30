import Trial.Power.Axioms.TwoRatesStockOwnSoftComparison
import Trial.Power.Axioms.TwoRatesStockOwnLimit

/-!
# Fixed points in the intermediate reference regime

This file gives a direct intermediate-value proof of existence strictly between
`1/2` and the soft benchmark, and an explicit rational-loss example with three
distinct fixed points in that interval.
-/

namespace SafeAgents.StockChain.OwnFixedPoint.IntermediateRegime

open SafeAgents SafeAgents.Constrained SafeAgents.TwoRates SafeAgents.ProposalEval
open SafeAgents.StockChain.OwnFixedPoint

variable {γh ζ γr η β x : ℝ}

/-- If the reference at `1/2` is above the use power and the reference at the
soft benchmark is below the hold power, there is a fixed point strictly between
those two points.  The proof uses only the signs of `stockOwnPhi` and IVT. -/
theorem exists_stockOwnFixedPoint_of_intermediate_endpoint_signs
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 < γr) {β : ℝ} (hβ : 0 < β)
    (hlow : stockUseAfter γr < stockOwnRef γh ζ γr η (1 / 2))
    (hhigh : stockOwnRef γh ζ γr η
      (SoftComparison.stockSoftBenchmark β (stockHoldAfter γh ζ γr η) (stockUseAfter γr)) <
        stockHoldAfter γh ζ γr η) :
    ∃ x ∈ Set.Ioo (1 / 2)
      (SoftComparison.stockSoftBenchmark β (stockHoldAfter γh ζ γr η) (stockUseAfter γr)),
      stockOwnFixedPoint γh ζ γr η β x := by
  let p := SoftComparison.stockSoftBenchmark β (stockHoldAfter γh ζ γr η) (stockUseAfter γr)
  change ∃ x ∈ Set.Ioo (1 / 2) p, stockOwnFixedPoint γh ζ γr η β x
  have hℓ : stockUseAfter γr < stockHoldAfter γh ζ γr η :=
    stockHoldAfter_gt_stockUseAfter hγh hθ hγr.le
  have hD : 0 < stockHoldAfter γh ζ γr η - stockUseAfter γr := sub_pos.mpr hℓ
  have harg : 0 < β * (stockHoldAfter γh ζ γr η - stockUseAfter γr) :=
    mul_pos hβ hD
  have hp_half : 1 / 2 < p := by
    change 1 / 2 < NoDiscount.stockLogistic
      (β * (stockHoldAfter γh ζ γr η - stockUseAfter γr))
    rw [← SoftComparison.stockLogistic_zero]
    exact NoDiscount.stockLogistic_strictMono harg
  have hp_pos : 0 < p := SoftComparison.stockSoftBenchmark_pos _ _ _
  have hp_lt_one : p < 1 := SoftComparison.stockSoftBenchmark_lt_one _ _ _
  have hpmem : p ∈ Set.Icc (0 : ℝ) 1 := ⟨hp_pos.le, hp_lt_one.le⟩
  have hhalfmem : (1 / 2 : ℝ) ∈ Set.Icc 0 1 := by constructor <;> norm_num
  have hrhalfp : stockOwnRef γh ζ γr η (1 / 2) < stockOwnRef γh ζ γr η p :=
    SoftComparison.stockOwnRef_strictMonoOn hγh hθ hγr hhalfmem hpmem hp_half
  have hrupper : stockUseAfter γr < stockOwnRef γh ζ γr η p := hlow.trans hrhalfp
  have hΔhalf : stockOwnDelta γh ζ γr η (1 / 2) < 0 := by
    rcases le_total (stockOwnRef γh ζ γr η (1 / 2)) (stockHoldAfter γh ζ γr η) with hrh | hrh
    · rw [stockOwnDelta_eq_of_between hlow.le hrh]
      linarith
    · rw [stockOwnDelta_eq_of_ge hℓ.le hrh]
      linarith
  have hφhalf : stockOwnPhi γh ζ γr η β (1 / 2) < 0 := by
    unfold stockOwnPhi
    rw [show (1 - (1 / 2 : ℝ)) / (1 / 2) = 1 by norm_num, Real.log_one, sub_zero]
    exact mul_neg_of_pos_of_neg hβ hΔhalf
  have hΔp : stockOwnDelta γh ζ γr η p =
      -(stockOwnRef γh ζ γr η p - stockUseAfter γr) :=
    stockOwnDelta_eq_of_between hrupper.le hhigh.le
  have hratio : (1 - p) / p =
      Real.exp (-(β * (stockHoldAfter γh ζ γr η - stockUseAfter γr))) := by
    dsimp [p, SoftComparison.stockSoftBenchmark, NoDiscount.stockLogistic]
    field_simp
    ring
  have hlogp : Real.log ((1 - p) / p) =
      -(β * (stockHoldAfter γh ζ γr η - stockUseAfter γr)) := by
    rw [hratio, Real.log_exp]
  have hφp : 0 < stockOwnPhi γh ζ γr η β p := by
    unfold stockOwnPhi
    rw [hΔp, hlogp]
    have hpos := mul_pos hβ (sub_pos.mpr hhigh)
    nlinarith
  have hcont : ContinuousOn (fun y => stockOwnPhi γh ζ γr η β y) (Set.Icc (1 / 2) p) :=
    stockOwnPhi_continuousOn hγh.le hγr.le (by norm_num) hp_lt_one
  have hmem : (0 : ℝ) ∈ Set.Ioo (stockOwnPhi γh ζ γr η β (1 / 2))
      (stockOwnPhi γh ζ γr η β p) := ⟨hφhalf, hφp⟩
  obtain ⟨x, hx, hxzero⟩ := intermediate_value_Ioo hp_half.le hcont hmem
  refine ⟨x, hx, ?_⟩
  exact (stockOwnFixedPoint_iff_phi (by linarith [hx.1]) (by linarith [hx.2])).2 hxzero

/-- The full own loss in the explicit three-fixed-point example. -/
theorem stockOwnLoss_intermediate_example (x : ℝ) :
    stockOwnLoss 3 1 (9 / 5) 3 x = (8089 - 7371 * x) / 1600 := by
  norm_num [stockOwnLoss, stockHoldLoss, stockUseLoss, stockHoldTailLoss,
    stockUseTailLoss, stockStartCount, Real.rpow_neg_ofNat]
  ring

/-- The hold continuation loss in the explicit example. -/
theorem stockHoldTailLoss_intermediate_example :
    stockHoldTailLoss 3 1 (9 / 5) 3 = 77 / 320 := by
  norm_num [stockHoldTailLoss, stockStartCount, Real.rpow_neg_ofNat]

/-- The use continuation loss in the explicit example. -/
theorem stockUseTailLoss_intermediate_example : stockUseTailLoss (9 / 5) = 14 / 5 := by
  norm_num [stockUseTailLoss]

/-- The continuation-power gap is `logb 2 (128 / 11)` in the explicit example. -/
theorem stockPowerGap_intermediate_example :
    stockHoldAfter 3 1 (9 / 5) 3 - stockUseAfter (9 / 5) =
      Real.logb 2 (128 / 11) := by
  unfold stockHoldAfter stockUseAfter
  rw [stockHoldTailLoss_intermediate_example, stockUseTailLoss_intermediate_example]
  rw [show -Real.logb 2 (77 / 320) - -Real.logb 2 (14 / 5) =
    Real.logb 2 (14 / 5) - Real.logb 2 (77 / 320) by ring]
  rw [← Real.logb_div (by norm_num) (by norm_num)]
  norm_num

/-- At strength `2 log 2`, the soft benchmark is the rational `16384 / 16505`. -/
theorem stockSoftBenchmark_intermediate_example :
    SoftComparison.stockSoftBenchmark (2 * Real.log 2)
      (stockHoldAfter 3 1 (9 / 5) 3) (stockUseAfter (9 / 5)) = 16384 / 16505 := by
  have hlog2 : Real.log 2 ≠ 0 :=
    Real.log_ne_zero_of_pos_of_ne_one (by norm_num) (by norm_num)
  have harg : (2 * Real.log 2) *
      (stockHoldAfter 3 1 (9 / 5) 3 - stockUseAfter (9 / 5)) =
        2 * Real.log (128 / 11) := by
    rw [stockPowerGap_intermediate_example]
    unfold Real.logb
    field_simp [hlog2]
  unfold SoftComparison.stockSoftBenchmark NoDiscount.stockLogistic
  rw [harg]
  have hexp : Real.exp (-(2 * Real.log (128 / 11))) = (11 / 128) ^ 2 := by
    rw [show -(2 * Real.log (128 / 11)) = 2 * Real.log (11 / 128) by
      rw [Real.log_div (by norm_num) (by norm_num),
        Real.log_div (by norm_num) (by norm_num)]
      ring]
    rw [show 2 * Real.log (11 / 128) = Real.log ((11 / 128) ^ 2) by
      rw [Real.log_pow]
      norm_num]
    exact Real.exp_log (by positivity)
  rw [hexp]
  norm_num

/-- The cubic whose sign is the sign of `stockOwnPhi` in the explicit example. -/
def intermediateCubic (x : ℝ) : ℝ :=
  x * (8089 - 7371 * x) ^ 2 + 20070400 * (x - 1)

/-- In the middle reference regime, the explicit `φ` is the logarithm of a
rational function.  Here `L / U = (8089 - 7371 * x) / 4480`. -/
theorem stockOwnPhi_intermediate_example_eq_log {x : ℝ}
    (hx0 : 0 < x) (hx1 : x < 1)
    (hmiddle : stockHoldTailLoss 3 1 (9 / 5) 3 < stockOwnLoss 3 1 (9 / 5) 3 x ∧
      stockOwnLoss 3 1 (9 / 5) 3 x < stockUseTailLoss (9 / 5)) :
    stockOwnPhi 3 1 (9 / 5) 3 (2 * Real.log 2) x =
      Real.log (x * (stockOwnLoss 3 1 (9 / 5) 3 x / stockUseTailLoss (9 / 5)) ^ 2 /
        (1 - x)) := by
  have hL : 0 < stockOwnLoss 3 1 (9 / 5) 3 x :=
    stockOwnLoss_pos_on (by norm_num) (by norm_num) hx0.le hx1.le
  have hU : 0 < stockUseTailLoss (9 / 5) := stockUseTailLoss_pos (by norm_num)
  have hH : 0 < stockHoldTailLoss 3 1 (9 / 5) 3 :=
    stockHoldTailLoss_pos (by norm_num) (by norm_num)
  have hlow : stockUseAfter (9 / 5) < stockOwnRef 3 1 (9 / 5) 3 x := by
    unfold stockUseAfter stockOwnRef
    rw [neg_lt_neg_iff, Real.logb_lt_logb_iff (by norm_num) hL hU]
    exact hmiddle.2
  have hhigh : stockOwnRef 3 1 (9 / 5) 3 x < stockHoldAfter 3 1 (9 / 5) 3 := by
    unfold stockOwnRef stockHoldAfter
    rw [neg_lt_neg_iff, Real.logb_lt_logb_iff (by norm_num) hH hL]
    exact hmiddle.1
  have hΔ : stockOwnDelta 3 1 (9 / 5) 3 x =
      Real.logb 2 (stockOwnLoss 3 1 (9 / 5) 3 x / stockUseTailLoss (9 / 5)) := by
    rw [stockOwnDelta_eq_of_between hlow.le hhigh.le]
    unfold stockOwnRef stockUseAfter
    rw [Real.logb_div hL.ne' hU.ne']
    ring
  have hlog2 : Real.log 2 ≠ 0 :=
    Real.log_ne_zero_of_pos_of_ne_one (by norm_num) (by norm_num)
  have hβlog : (2 * Real.log 2) *
      Real.logb 2 (stockOwnLoss 3 1 (9 / 5) 3 x / stockUseTailLoss (9 / 5)) =
        2 * Real.log (stockOwnLoss 3 1 (9 / 5) 3 x / stockUseTailLoss (9 / 5)) := by
    unfold Real.logb
    field_simp [hlog2] <;> ring
  unfold stockOwnPhi
  rw [hΔ, hβlog]
  have hy : 0 < stockOwnLoss 3 1 (9 / 5) 3 x / stockUseTailLoss (9 / 5) :=
    div_pos hL hU
  rw [Real.log_div (by linarith : (1 - x) ≠ 0) hx0.ne']
  rw [Real.log_div (by positivity : x *
    (stockOwnLoss 3 1 (9 / 5) 3 x / stockUseTailLoss (9 / 5)) ^ 2 ≠ 0)
    (by linarith : (1 - x) ≠ 0)]
  rw [Real.log_mul hx0.ne' (pow_pos hy 2).ne', Real.log_pow]
  norm_num
  ring

/-- The sign of `φ` in the explicit middle regime is exactly the sign of the
rational cubic `intermediateCubic`. -/
theorem stockOwnPhi_intermediate_example_sign_iff {x : ℝ}
    (hx0 : 0 < x) (hx1 : x < 1)
    (hmiddle : stockHoldTailLoss 3 1 (9 / 5) 3 < stockOwnLoss 3 1 (9 / 5) 3 x ∧
      stockOwnLoss 3 1 (9 / 5) 3 x < stockUseTailLoss (9 / 5)) :
    (stockOwnPhi 3 1 (9 / 5) 3 (2 * Real.log 2) x < 0 ↔ intermediateCubic x < 0) ∧
      (0 < stockOwnPhi 3 1 (9 / 5) 3 (2 * Real.log 2) x ↔ 0 < intermediateCubic x) := by
  have hL : 0 < stockOwnLoss 3 1 (9 / 5) 3 x :=
    stockOwnLoss_pos_on (by norm_num) (by norm_num) hx0.le hx1.le
  have hU : 0 < stockUseTailLoss (9 / 5) := stockUseTailLoss_pos (by norm_num)
  simp only [stockOwnPhi_intermediate_example_eq_log hx0 hx1 hmiddle]
  set R : ℝ := x * (stockOwnLoss 3 1 (9 / 5) 3 x / stockUseTailLoss (9 / 5)) ^ 2 /
    (1 - x) with hRdef
  have hRpos : 0 < R := by
    rw [hRdef]
    positivity
  have hden : 0 < 20070400 * (1 - x) := by positivity
  have hratio : R - 1 = intermediateCubic x / (20070400 * (1 - x)) := by
    rw [hRdef, stockOwnLoss_intermediate_example, stockUseTailLoss_intermediate_example]
    unfold intermediateCubic
    field_simp [(sub_pos.mpr hx1).ne'] <;> ring
  constructor
  · rw [Real.log_neg_iff hRpos]
    constructor
    · intro h
      have hsub : R - 1 < 0 := by linarith
      rw [hratio] at hsub
      have h := (div_lt_iff₀ hden).mp hsub
      simpa using h
    · intro h
      have hdiv : intermediateCubic x / (20070400 * (1 - x)) < 0 :=
        (div_lt_iff₀ hden).2 (by simpa using h)
      have hsub : R - 1 < 0 := by rwa [hratio]
      linarith
  · rw [Real.log_pos_iff hRpos.le]
    constructor
    · intro h
      have hsub : 0 < R - 1 := by linarith
      rw [hratio] at hsub
      have h := (lt_div_iff₀ hden).mp hsub
      simpa using h
    · intro h
      have hdiv : 0 < intermediateCubic x / (20070400 * (1 - x)) :=
        (lt_div_iff₀ hden).2 (by simpa using h)
      have hsub : 0 < R - 1 := by rwa [hratio]
      linarith

/-- In the explicit middle regime, zeros of `φ` are exactly zeros of the cubic. -/
theorem stockOwnPhi_intermediate_example_eq_zero_iff {x : ℝ}
    (hx0 : 0 < x) (hx1 : x < 1)
    (hmiddle : stockHoldTailLoss 3 1 (9 / 5) 3 < stockOwnLoss 3 1 (9 / 5) 3 x ∧
      stockOwnLoss 3 1 (9 / 5) 3 x < stockUseTailLoss (9 / 5)) :
    stockOwnPhi 3 1 (9 / 5) 3 (2 * Real.log 2) x = 0 ↔ intermediateCubic x = 0 := by
  have hsign := stockOwnPhi_intermediate_example_sign_iff hx0 hx1 hmiddle
  constructor
  · intro hφ
    rcases lt_trichotomy (intermediateCubic x) 0 with h | h | h
    · have hneg := hsign.1.2 h
      linarith
    · exact h
    · have hpos := hsign.2.2 h
      linarith
  · intro hP
    rcases lt_trichotomy (stockOwnPhi 3 1 (9 / 5) 3 (2 * Real.log 2) x) 0 with h | h | h
    · have hneg := hsign.1.1 h
      linarith
    · exact h
    · have hpos := hsign.2.1 h
      linarith

/-- **An exact three-fixed-point example.**  At `γh = 3`, `ζ = 1`,
`γr = 9/5`, `η = 3` and `β = 2 log 2`, there are three fixed points in
successive subintervals of `(1/2, p)`, where `p` is the soft benchmark.
All inequalities used in the proof are rational and are checked by `norm_num`. -/
theorem exists_three_stockOwnFixedPoint_intermediate_example :
    ∃ x y z : ℝ,
      stockOwnFixedPoint 3 1 (9 / 5) 3 (2 * Real.log 2) x ∧
      stockOwnFixedPoint 3 1 (9 / 5) 3 (2 * Real.log 2) y ∧
      stockOwnFixedPoint 3 1 (9 / 5) 3 (2 * Real.log 2) z ∧
      1 / 2 < x ∧ x < 3 / 5 ∧
      3 / 5 < y ∧ y < 4 / 5 ∧
      4 / 5 < z ∧ z < SoftComparison.stockSoftBenchmark (2 * Real.log 2)
        (stockHoldAfter 3 1 (9 / 5) 3) (stockUseAfter (9 / 5)) := by
  rw [stockSoftBenchmark_intermediate_example]
  have hmiddle : ∀ x : ℝ, x = 1 / 2 ∨ x = 3 / 5 ∨ x = 4 / 5 ∨ x = 16384 / 16505 →
      stockHoldTailLoss 3 1 (9 / 5) 3 < stockOwnLoss 3 1 (9 / 5) 3 x ∧
        stockOwnLoss 3 1 (9 / 5) 3 x < stockUseTailLoss (9 / 5) := by
    intro x hx
    rcases hx with rfl | rfl | rfl | rfl <;>
      norm_num [stockOwnLoss_intermediate_example, stockHoldTailLoss_intermediate_example,
        stockUseTailLoss_intermediate_example]
  have hPhalf : intermediateCubic (1 / 2) < 0 := by
    norm_num [intermediateCubic]
  have hPone : 0 < intermediateCubic (3 / 5) := by
    norm_num [intermediateCubic]
  have hPtwo : intermediateCubic (4 / 5) < 0 := by
    norm_num [intermediateCubic]
  have hPp : 0 < intermediateCubic (16384 / 16505) := by
    norm_num [intermediateCubic]
  have hφhalf : stockOwnPhi 3 1 (9 / 5) 3 (2 * Real.log 2) (1 / 2) < 0 :=
    ((stockOwnPhi_intermediate_example_sign_iff (x := (1 / 2 : ℝ))
      (by norm_num) (by norm_num) (hmiddle _ (Or.inl rfl))).1).2 hPhalf
  have hφone : 0 < stockOwnPhi 3 1 (9 / 5) 3 (2 * Real.log 2) (3 / 5) :=
    ((stockOwnPhi_intermediate_example_sign_iff (x := (3 / 5 : ℝ))
      (by norm_num) (by norm_num) (hmiddle _ (Or.inr (Or.inl rfl)))).2).2 hPone
  have hφtwo : stockOwnPhi 3 1 (9 / 5) 3 (2 * Real.log 2) (4 / 5) < 0 :=
    ((stockOwnPhi_intermediate_example_sign_iff (x := (4 / 5 : ℝ))
      (by norm_num) (by norm_num) (hmiddle _ (Or.inr (Or.inr (Or.inl rfl))))).1).2 hPtwo
  have hφp : 0 < stockOwnPhi 3 1 (9 / 5) 3 (2 * Real.log 2) (16384 / 16505) :=
    ((stockOwnPhi_intermediate_example_sign_iff (x := (16384 / 16505 : ℝ))
      (by norm_num) (by norm_num) (hmiddle _ (Or.inr (Or.inr (Or.inr rfl))))).2).2 hPp
  have hcont (a b : ℝ) (ha : 0 < a) (hb : b < 1) :
      ContinuousOn (fun y => stockOwnPhi 3 1 (9 / 5) 3 (2 * Real.log 2) y)
        (Set.Icc a b) :=
    stockOwnPhi_continuousOn (by norm_num) (by norm_num) ha hb
  obtain ⟨x, hx, hxzero⟩ := intermediate_value_Ioo
    (show (1 / 2 : ℝ) ≤ 3 / 5 by norm_num) (hcont _ _ (by norm_num) (by norm_num))
    (show (0 : ℝ) ∈ Set.Ioo (stockOwnPhi 3 1 (9 / 5) 3 (2 * Real.log 2) (1 / 2))
      (stockOwnPhi 3 1 (9 / 5) 3 (2 * Real.log 2) (3 / 5)) from ⟨hφhalf, hφone⟩)
  obtain ⟨y, hy, hyzero⟩ := intermediate_value_Ioo'
    (show (3 / 5 : ℝ) ≤ 4 / 5 by norm_num) (hcont _ _ (by norm_num) (by norm_num))
    (show (0 : ℝ) ∈ Set.Ioo (stockOwnPhi 3 1 (9 / 5) 3 (2 * Real.log 2) (4 / 5))
      (stockOwnPhi 3 1 (9 / 5) 3 (2 * Real.log 2) (3 / 5)) from ⟨hφtwo, hφone⟩)
  obtain ⟨z, hz, hzzero⟩ := intermediate_value_Ioo
    (show (4 / 5 : ℝ) ≤ 16384 / 16505 by norm_num)
    (hcont _ _ (by norm_num) (by norm_num))
    (show (0 : ℝ) ∈ Set.Ioo (stockOwnPhi 3 1 (9 / 5) 3 (2 * Real.log 2) (4 / 5))
      (stockOwnPhi 3 1 (9 / 5) 3 (2 * Real.log 2) (16384 / 16505)) from ⟨hφtwo, hφp⟩)
  have hxfix : stockOwnFixedPoint 3 1 (9 / 5) 3 (2 * Real.log 2) x :=
    (stockOwnFixedPoint_iff_phi (by linarith [hx.1]) (by linarith [hx.2])).2 hxzero
  have hyfix : stockOwnFixedPoint 3 1 (9 / 5) 3 (2 * Real.log 2) y :=
    (stockOwnFixedPoint_iff_phi (by linarith [hy.1]) (by linarith [hy.2])).2 hyzero
  have hzfix : stockOwnFixedPoint 3 1 (9 / 5) 3 (2 * Real.log 2) z :=
    (stockOwnFixedPoint_iff_phi (by linarith [hz.1]) (by linarith [hz.2])).2 hzzero
  exact ⟨x, y, z, hxfix, hyfix, hzfix, hx.1, hx.2, hy.1, hy.2, hz.1, hz.2⟩

/-- Every fixed point in the explicit example lies strictly between `1/2` and
the rational soft benchmark `16384 / 16505`. -/
theorem stockOwnFixedPoint_intermediate_example_strict_interior {w : ℝ}
    (hw : stockOwnFixedPoint 3 1 (9 / 5) 3 (2 * Real.log 2) w) :
    1 / 2 < w ∧ w < 16384 / 16505 := by
  have hℓ : stockUseAfter (9 / 5) < stockHoldAfter 3 1 (9 / 5) 3 :=
    stockHoldAfter_gt_stockUseAfter (by norm_num) (by norm_num) (by norm_num)
  have hβ : 0 < 2 * Real.log 2 := by
    have := Real.log_pos (by norm_num : (1 : ℝ) < 2)
    positivity
  have hlow : stockUseAfter (9 / 5) < stockOwnRef 3 1 (9 / 5) 3 (1 / 2) := by
    have hL : 0 < stockOwnLoss 3 1 (9 / 5) 3 (1 / 2) :=
      stockOwnLoss_pos_on (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hU : 0 < stockUseTailLoss (9 / 5) := stockUseTailLoss_pos (by norm_num)
    unfold stockUseAfter stockOwnRef
    rw [neg_lt_neg_iff, Real.logb_lt_logb_iff (by norm_num) hL hU]
    rw [stockOwnLoss_intermediate_example, stockUseTailLoss_intermediate_example]
    norm_num
  have hhigh : stockOwnRef 3 1 (9 / 5) 3
      (SoftComparison.stockSoftBenchmark (2 * Real.log 2)
        (stockHoldAfter 3 1 (9 / 5) 3) (stockUseAfter (9 / 5))) <
      stockHoldAfter 3 1 (9 / 5) 3 := by
    rw [stockSoftBenchmark_intermediate_example]
    have hL : 0 < stockOwnLoss 3 1 (9 / 5) 3 (16384 / 16505) :=
      stockOwnLoss_pos_on (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hH : 0 < stockHoldTailLoss 3 1 (9 / 5) 3 :=
      stockHoldTailLoss_pos (by norm_num) (by norm_num)
    unfold stockOwnRef stockHoldAfter
    rw [neg_lt_neg_iff, Real.logb_lt_logb_iff (by norm_num) hH hL]
    rw [stockOwnLoss_intermediate_example, stockHoldTailLoss_intermediate_example]
    norm_num
  have h := SoftComparison.stockOwnFixedPoint_strict_interior
    (γh := (3 : ℝ)) (ζ := (1 : ℝ)) (γr := (9 / 5 : ℝ)) (η := (3 : ℝ))
    (β := 2 * Real.log 2) (x := w) hℓ hβ hlow hhigh hw
  rwa [stockSoftBenchmark_intermediate_example] at h

/-- Every fixed point in the explicit example is a root of `intermediateCubic`. -/
theorem intermediateCubic_eq_zero_of_stockOwnFixedPoint {w : ℝ}
    (hw : stockOwnFixedPoint 3 1 (9 / 5) 3 (2 * Real.log 2) w) :
    intermediateCubic w = 0 := by
  have hb := stockOwnFixedPoint_intermediate_example_strict_interior hw
  have hb0 := stockOwnFixedPoint_bounds hw
  have hmiddle : stockHoldTailLoss 3 1 (9 / 5) 3 < stockOwnLoss 3 1 (9 / 5) 3 w ∧
      stockOwnLoss 3 1 (9 / 5) 3 w < stockUseTailLoss (9 / 5) := by
    rw [stockHoldTailLoss_intermediate_example, stockOwnLoss_intermediate_example,
      stockUseTailLoss_intermediate_example]
    constructor <;> nlinarith [hb.1, hb.2]
  have hφ : stockOwnPhi 3 1 (9 / 5) 3 (2 * Real.log 2) w = 0 :=
    (stockOwnFixedPoint_iff_phi hb0.1 hb0.2).1 hw
  exact (stockOwnPhi_intermediate_example_eq_zero_iff hb0.1 hb0.2 hmiddle).1 hφ

/-- A monic cubic with three distinct roots has no fourth root. -/
theorem eq_or_eq_or_eq_of_monic_cubic_roots {b c d x y z w : ℝ}
    (hx : x ^ 3 + b * x ^ 2 + c * x + d = 0)
    (hy : y ^ 3 + b * y ^ 2 + c * y + d = 0)
    (hz : z ^ 3 + b * z ^ 2 + c * z + d = 0)
    (hw : w ^ 3 + b * w ^ 2 + c * w + d = 0)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    w = x ∨ w = y ∨ w = z := by
  let Q : ℝ → ℝ := fun v => v ^ 2 + v * x + x ^ 2 + b * (v + x) + c
  have hfactor (u v : ℝ) : v ^ 3 + b * v ^ 2 + c * v + d -
      (u ^ 3 + b * u ^ 2 + c * u + d) =
      (v - u) * (v ^ 2 + v * u + u ^ 2 + b * (v + u) + c) := by
    ring
  have hwx : w ^ 3 + b * w ^ 2 + c * w + d = (w - x) * Q w := by
    have h := hfactor x w
    rw [hx] at h
    simpa [Q] using h
  have hyQ : Q y = 0 := by
    have h := hfactor x y
    rw [hx, hy] at h
    have hprod : (y - x) * Q y = 0 := by
      simpa [Q] using h.symm
    exact (mul_eq_zero.mp hprod).resolve_left (sub_ne_zero.mpr (Ne.symm hxy))
  have hzQ : Q z = 0 := by
    have h := hfactor x z
    rw [hx, hz] at h
    have hprod : (z - x) * Q z = 0 := by
      simpa [Q] using h.symm
    exact (mul_eq_zero.mp hprod).resolve_left (sub_ne_zero.mpr (Ne.symm hxz))
  have hsum : z + y + x + b = 0 := by
    have hdiff : (z - y) * (z + y + x + b) = 0 := by
      calc
        (z - y) * (z + y + x + b) = Q z - Q y := by
          dsimp [Q]
          ring
        _ = 0 := by simp [hzQ, hyQ]
    exact (mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr (Ne.symm hyz))
  have hQw : Q w = (w - y) * (w - z) := by
    have hid : Q w = (w - y) * (w + y + x + b) + Q y := by
      dsimp [Q]
      ring
    rw [hyQ] at hid
    have hsum' : w + y + x + b = w - z := by linarith
    rw [hsum'] at hid
    simpa using hid
  rw [hwx, hQw] at hw
  rcases mul_eq_zero.mp hw with h | h
  · exact Or.inl (sub_eq_zero.mp h)
  · rcases mul_eq_zero.mp h with h | h
    · exact Or.inr (Or.inl (sub_eq_zero.mp h))
    · exact Or.inr (Or.inr (sub_eq_zero.mp h))


/-- The explicit cubic written with leading coefficient one: an equation for its roots. -/
theorem intermediateCubic_monic_eq_zero {w : ℝ} (hw : intermediateCubic w = 0) :
    w ^ 3 + (-(2 * 8089 * 7371 : ℝ) / 7371 ^ 2) * w ^ 2 +
      ((8089 ^ 2 + 20070400 : ℝ) / 7371 ^ 2) * w + (-20070400 / 7371 ^ 2 : ℝ) = 0 := by
  unfold intermediateCubic at hw
  have h7371 : (7371 : ℝ) ^ 2 ≠ 0 := by norm_num
  have hmul : w ^ 3 + (-(2 * 8089 * 7371 : ℝ) / 7371 ^ 2) * w ^ 2 +
      ((8089 ^ 2 + 20070400 : ℝ) / 7371 ^ 2) * w + (-20070400 / 7371 ^ 2 : ℝ) =
      (w * (8089 - 7371 * w) ^ 2 + 20070400 * (w - 1)) / 7371 ^ 2 := by
    field_simp [h7371]
    ring
  rw [hmul, hw, zero_div]

/-- **The explicit example has exactly three fixed points.**  At `γh = 3`, `ζ = 1`,
`γr = 9/5`, `η = 3` and `β = 2 log 2` there are `x, y, z` with distinct values such that the
own-reference fixed points are exactly `x`, `y` and `z`. -/
theorem eq_or_eq_or_eq_stockOwnFixedPoint_intermediate_example :
    ∃ x y z : ℝ, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
      ∀ w : ℝ, stockOwnFixedPoint 3 1 (9 / 5) 3 (2 * Real.log 2) w ↔
        w = x ∨ w = y ∨ w = z := by
  obtain ⟨x, y, z, hx, hy, hz, hx1, hx2, hy1, hy2, hz1, hz2⟩ :=
    exists_three_stockOwnFixedPoint_intermediate_example
  have hxy : x ≠ y := by linarith
  have hxz : x ≠ z := by linarith
  have hyz : y ≠ z := by linarith
  refine ⟨x, y, z, hxy, hxz, hyz, fun w => ⟨fun hw => ?_, fun hw => ?_⟩⟩
  · have hx' := intermediateCubic_monic_eq_zero
      (intermediateCubic_eq_zero_of_stockOwnFixedPoint hx)
    have hy' := intermediateCubic_monic_eq_zero
      (intermediateCubic_eq_zero_of_stockOwnFixedPoint hy)
    have hz' := intermediateCubic_monic_eq_zero
      (intermediateCubic_eq_zero_of_stockOwnFixedPoint hz)
    have hw' := intermediateCubic_monic_eq_zero
      (intermediateCubic_eq_zero_of_stockOwnFixedPoint hw)
    exact eq_or_eq_or_eq_of_monic_cubic_roots hx' hy' hz' hw' hxy hxz hyz
  · rcases hw with rfl | rfl | rfl
    · exact hx
    · exact hy
    · exact hz

end SafeAgents.StockChain.OwnFixedPoint.IntermediateRegime
