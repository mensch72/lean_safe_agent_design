import Trial.Power.OwnReference.StockOwnFoldThresholdBoundaries

/-!
# Joint boundary limits of the explicit own-reference fold thresholds

On the slice `γh = 1`, the two loss constants agree.  Along the positive
paths `γr = k * stockLossC ζ η`, both `γr` and `ζ` tend to zero, but the
normalized losses have different limits for different `k`.  Consequently the
fold thresholds have path-dependent limits at the corner `(γr, ζ) = (0, 0)`.
-/

namespace SafeAgents.StockChain.OwnFixedPoint.FoldThresholdJointBoundaries

open Filter Set
open scoped Topology

open SafeAgents.StockChain.OwnFixedPoint
open SafeAgents.StockChain.OwnFixedPoint.FoldCharacterisation
open SafeAgents.StockChain.OwnFixedPoint.FoldNormalForm
open SafeAgents.StockChain.OwnFixedPoint.GammaRSlice
open SafeAgents.StockChain.OwnFixedPoint.FoldThresholdContinuity
open SafeAgents.StockChain.OwnFixedPoint.FoldThresholdBoundaries
open SafeAgents.StockChain.OwnFixedPoint.ZetaZeroBoundary

variable {ζ η k : ℝ}

/-- On the unit robot-discount slice, the two loss constants coincide. -/
lemma stockLossS_one_gammah (ζ η : ℝ) :
    stockLossS 1 ζ η = stockLossC ζ η := by
  norm_num [stockLossS, stockLossC, stockStartCount]

/-- The hold loss divided by `c` on the path `γr = k*c`. -/
noncomputable def stockOwnFoldJointHoldNorm (k c : ℝ) : ℝ :=
  1 + k * c + k ^ 2 * c ^ 2

/-- The use loss divided by `c` on the path `γr = k*c`. -/
noncomputable def stockOwnFoldJointUseNorm (k c : ℝ) : ℝ :=
  1 + k + k ^ 2 * c

/-- Exact normalized hold loss on the unit-`γh` path. -/
lemma stockHoldLoss_one_gammah_mul_lossC (ζ η k : ℝ) :
    stockHoldLoss 1 ζ (k * stockLossC ζ η) η =
      stockLossC ζ η * stockOwnFoldJointHoldNorm k (stockLossC ζ η) := by
  rw [stockHoldLoss_eq_formula, stockLossS_one_gammah]
  unfold stockOwnFoldJointHoldNorm
  ring

/-- Exact normalized use loss on the unit-`γh` path. -/
lemma stockUseLoss_one_gammah_mul_lossC (ζ η k : ℝ) :
    stockUseLoss 1 ζ (k * stockLossC ζ η) η =
      stockLossC ζ η * stockOwnFoldJointUseNorm k (stockLossC ζ η) := by
  rw [stockUseLoss_eq_formula, stockLossS_one_gammah]
  unfold stockOwnFoldJointUseNorm
  ring

/-- The second loss constant tends to zero at the right zero boundary. -/
lemma tendsto_stockLossC_zero_right (hη : 0 < η) :
    Tendsto (fun z : ℝ => stockLossC z η) (𝓝[>] 0) (𝓝 0) := by
  simpa only [stockLossC] using tendsto_two_rpow_neg_eta_div_zero_right hη

/-- Every fixed multiple of the second loss constant also tends to zero. -/
lemma tendsto_stockLossC_mul_zero_right (hη : 0 < η) (k : ℝ) :
    Tendsto (fun z : ℝ => k * stockLossC z η) (𝓝[>] 0) (𝓝 0) := by
  simpa using (Filter.Tendsto.const_mul k
    (tendsto_stockLossC_zero_right (η := η) hη))

/-- The normalized hold loss tends to one on every fixed `k`-path. -/
lemma tendsto_stockOwnFoldJointHoldNorm (hη : 0 < η) (k : ℝ) :
    Tendsto (fun z : ℝ => stockOwnFoldJointHoldNorm k (stockLossC z η))
      (𝓝[>] 0) (𝓝 1) := by
  have hc := tendsto_stockLossC_zero_right (η := η) hη
  have h₁ := (tendsto_const_nhds (x := k) (f := 𝓝[>] (0 : ℝ))).mul hc
  have h₂ := (tendsto_const_nhds (x := k ^ 2) (f := 𝓝[>] (0 : ℝ))).mul (hc.pow 2)
  have h := (tendsto_const_nhds (x := (1 : ℝ)) (f := 𝓝[>] (0 : ℝ))).add h₁ |>.add h₂
  simpa only [stockOwnFoldJointHoldNorm, mul_zero, add_zero, zero_pow (by norm_num : 2 ≠ 0),
    mul_one] using h

/-- The normalized use loss tends to `1 + k` on every fixed `k`-path. -/
lemma tendsto_stockOwnFoldJointUseNorm (hη : 0 < η) (k : ℝ) :
    Tendsto (fun z : ℝ => stockOwnFoldJointUseNorm k (stockLossC z η))
      (𝓝[>] 0) (𝓝 (1 + k)) := by
  have hc := tendsto_stockLossC_zero_right (η := η) hη
  have h₁ := (tendsto_const_nhds (x := k ^ 2) (f := 𝓝[>] (0 : ℝ))).mul hc
  have h := (tendsto_const_nhds (x := 1 + k) (f := 𝓝[>] (0 : ℝ))).add h₁
  simpa only [stockOwnFoldJointUseNorm, mul_zero, add_zero] using h

/-- Positivity of the normalized hold loss for positive path parameters. -/
lemma stockOwnFoldJointHoldNorm_pos {k c : ℝ} (hk : 0 < k) (hc : 0 < c) :
    0 < stockOwnFoldJointHoldNorm k c := by
  unfold stockOwnFoldJointHoldNorm
  positivity

/-- Positivity of the normalized use loss for positive path parameters. -/
lemma stockOwnFoldJointUseNorm_pos {k c : ℝ} (hk : 0 < k) (hc : 0 < c) :
    0 < stockOwnFoldJointUseNorm k c := by
  unfold stockOwnFoldJointUseNorm
  positivity

/-- The normalized losses are strictly ordered when `0 < c < 1` and `k > 0`. -/
lemma stockOwnFoldJointHoldNorm_lt_useNorm {k c : ℝ} (hk : 0 < k)
    (hc : 0 < c) (hc1 : c < 1) :
    stockOwnFoldJointHoldNorm k c < stockOwnFoldJointUseNorm k c := by
  unfold stockOwnFoldJointHoldNorm stockOwnFoldJointUseNorm
  nlinarith [mul_pos hk (sub_pos.mpr hc1), mul_pos (sq_pos_of_pos hk) hc,
    mul_pos (mul_pos (sq_pos_of_pos hk) hc) (sub_pos.mpr hc1)]

/-- The lower threshold on a `k`-path is the threshold of the normalized losses. -/
lemma stockOwnFoldLowerStrengthThreshold_one_gammah_mul_lossC
    (_hζ : 0 < ζ) (_hη : 0 < η) (hk : 0 < k) :
    stockOwnFoldLowerStrengthThreshold 1 ζ (k * stockLossC ζ η) η =
      Real.log 2 *
        (Real.sqrt (stockOwnFoldJointUseNorm k (stockLossC ζ η)) -
          Real.sqrt (stockOwnFoldJointHoldNorm k (stockLossC ζ η))) /
        (Real.sqrt (stockOwnFoldJointUseNorm k (stockLossC ζ η)) +
          Real.sqrt (stockOwnFoldJointHoldNorm k (stockLossC ζ η))) := by
  have hc : 0 < stockLossC ζ η := stockLossC_pos ζ η
  have hH := stockOwnFoldJointHoldNorm_pos hk hc
  have hU := stockOwnFoldJointUseNorm_pos hk hc
  rw [stockOwnFoldLowerStrengthThreshold, stockHoldLoss_one_gammah_mul_lossC,
    stockUseLoss_one_gammah_mul_lossC, Real.sqrt_mul hc.le, Real.sqrt_mul hc.le]
  have hcs : Real.sqrt (stockLossC ζ η) ≠ 0 := (Real.sqrt_pos.mpr hc).ne'
  have hUs : Real.sqrt (stockOwnFoldJointUseNorm k (stockLossC ζ η)) ≠ 0 :=
    (Real.sqrt_pos.mpr hU).ne'
  have hHs : Real.sqrt (stockOwnFoldJointHoldNorm k (stockLossC ζ η)) ≠ 0 :=
    (Real.sqrt_pos.mpr hH).ne'
  field_simp [hcs, hUs, hHs]

/-- The lower threshold has an explicit finite limit on every positive `k`-path. -/
theorem tendsto_stockOwnFoldLowerStrengthThreshold_one_gammah_mul_lossC
    (hη : 0 < η) (hk : 0 < k) :
    Tendsto (fun z : ℝ =>
      stockOwnFoldLowerStrengthThreshold 1 z (k * stockLossC z η) η) (𝓝[>] 0)
      (𝓝 (Real.log 2 *
        (Real.sqrt (1 + k) - Real.sqrt 1) /
          (Real.sqrt (1 + k) + Real.sqrt 1))) := by
  have hH := tendsto_stockOwnFoldJointHoldNorm (η := η) hη k
  have hU := tendsto_stockOwnFoldJointUseNorm (η := η) hη k
  have hk1 : 0 < 1 + k := by linarith
  have hsum : Real.sqrt (1 + k) + Real.sqrt 1 ≠ 0 := by positivity
  have h := tendsto_foldLowerStrengthThreshold_aux (L := Real.log 2) hH hU hsum
  apply Filter.Tendsto.congr' (f₁ := fun z : ℝ =>
    Real.log 2 *
      (Real.sqrt (stockOwnFoldJointUseNorm k (stockLossC z η)) -
        Real.sqrt (stockOwnFoldJointHoldNorm k (stockLossC z η))) /
      (Real.sqrt (stockOwnFoldJointUseNorm k (stockLossC z η)) +
        Real.sqrt (stockOwnFoldJointHoldNorm k (stockLossC z η)))) ?_ h
  filter_upwards [self_mem_nhdsWithin] with z hz
  exact (stockOwnFoldLowerStrengthThreshold_one_gammah_mul_lossC hz hη hk).symm

/-- On the path `γr = 3*c`, the lower threshold tends to `log 2 / 3`. -/
theorem tendsto_stockOwnFoldLowerStrengthThreshold_path_three (hη : 0 < η) :
    Tendsto (fun z : ℝ =>
      stockOwnFoldLowerStrengthThreshold 1 z (3 * stockLossC z η) η) (𝓝[>] 0)
      (𝓝 (Real.log 2 / 3)) := by
  have h := tendsto_stockOwnFoldLowerStrengthThreshold_one_gammah_mul_lossC
    (η := η) (k := 3) hη (by norm_num)
  norm_num at h ⊢
  exact h

/-- On the path `γr = 8*c`, the lower threshold tends to `log 2 / 2`. -/
theorem tendsto_stockOwnFoldLowerStrengthThreshold_path_eight (hη : 0 < η) :
    Tendsto (fun z : ℝ =>
      stockOwnFoldLowerStrengthThreshold 1 z (8 * stockLossC z η) η) (𝓝[>] 0)
      (𝓝 (Real.log 2 / 2)) := by
  have h := tendsto_stockOwnFoldLowerStrengthThreshold_one_gammah_mul_lossC
    (η := η) (k := 8) hη (by norm_num)
  norm_num at h ⊢
  convert h using 1 <;> ring_nf

/-- The upper threshold on a `k`-path is the threshold of the normalized losses. -/
lemma stockOwnFoldStrengthThreshold_one_gammah_mul_lossC
    (hζ : 0 < ζ) (hη : 0 < η) (hk : 0 < k) :
    stockOwnFoldStrengthThreshold 1 ζ (k * stockLossC ζ η) η =
      Real.log 2 *
        (Real.sqrt (stockOwnFoldJointUseNorm k (stockLossC ζ η)) +
          Real.sqrt (stockOwnFoldJointHoldNorm k (stockLossC ζ η))) /
        (Real.sqrt (stockOwnFoldJointUseNorm k (stockLossC ζ η)) -
          Real.sqrt (stockOwnFoldJointHoldNorm k (stockLossC ζ η))) := by
  have hc : 0 < stockLossC ζ η := stockLossC_pos ζ η
  have hc1 : stockLossC ζ η < 1 := stockLossC_lt_one (div_pos hη hζ)
  have hH := stockOwnFoldJointHoldNorm_pos hk hc
  have hU := stockOwnFoldJointUseNorm_pos hk hc
  have hHU := stockOwnFoldJointHoldNorm_lt_useNorm hk hc hc1
  have hcs : Real.sqrt (stockLossC ζ η) ≠ 0 := (Real.sqrt_pos.mpr hc).ne'
  have hUs : Real.sqrt (stockOwnFoldJointUseNorm k (stockLossC ζ η)) ≠ 0 :=
    (Real.sqrt_pos.mpr hU).ne'
  have hHs : Real.sqrt (stockOwnFoldJointHoldNorm k (stockLossC ζ η)) ≠ 0 :=
    (Real.sqrt_pos.mpr hH).ne'
  have hdiff : Real.sqrt (stockOwnFoldJointUseNorm k (stockLossC ζ η)) -
      Real.sqrt (stockOwnFoldJointHoldNorm k (stockLossC ζ η)) ≠ 0 :=
    (sub_pos.mpr (Real.sqrt_lt_sqrt hH.le hHU)).ne'
  rw [stockOwnFoldStrengthThreshold, stockHoldLoss_one_gammah_mul_lossC,
    stockUseLoss_one_gammah_mul_lossC, Real.sqrt_mul hc.le, Real.sqrt_mul hc.le]
  have hdiff' : Real.sqrt (stockLossC ζ η) *
      Real.sqrt (stockOwnFoldJointUseNorm k (stockLossC ζ η)) -
      Real.sqrt (stockLossC ζ η) *
      Real.sqrt (stockOwnFoldJointHoldNorm k (stockLossC ζ η)) ≠ 0 := by
    rw [← mul_sub]
    exact mul_ne_zero hcs hdiff
  field_simp [hcs, hUs, hHs, hdiff']

/-- The upper threshold has an explicit finite limit on every positive `k`-path. -/
theorem tendsto_stockOwnFoldStrengthThreshold_one_gammah_mul_lossC
    (hη : 0 < η) (hk : 0 < k) :
    Tendsto (fun z : ℝ =>
      stockOwnFoldStrengthThreshold 1 z (k * stockLossC z η) η) (𝓝[>] 0)
      (𝓝 (Real.log 2 *
        (Real.sqrt (1 + k) + Real.sqrt 1) /
          (Real.sqrt (1 + k) - Real.sqrt 1))) := by
  have hH := tendsto_stockOwnFoldJointHoldNorm (η := η) hη k
  have hU := tendsto_stockOwnFoldJointUseNorm (η := η) hη k
  have hs : Real.sqrt 1 < Real.sqrt (1 + k) :=
    Real.sqrt_lt_sqrt (by norm_num) (by linarith)
  have hden : Real.sqrt (1 + k) - Real.sqrt 1 ≠ 0 := (sub_pos.mpr hs).ne'
  have h := tendsto_foldStrengthThreshold_aux (L := Real.log 2) hH hU hden
  apply Filter.Tendsto.congr' (f₁ := fun z : ℝ =>
    Real.log 2 *
      (Real.sqrt (stockOwnFoldJointUseNorm k (stockLossC z η)) +
        Real.sqrt (stockOwnFoldJointHoldNorm k (stockLossC z η))) /
      (Real.sqrt (stockOwnFoldJointUseNorm k (stockLossC z η)) -
        Real.sqrt (stockOwnFoldJointHoldNorm k (stockLossC z η)))) ?_ h
  filter_upwards [self_mem_nhdsWithin] with z hz
  exact (stockOwnFoldStrengthThreshold_one_gammah_mul_lossC hz hη hk).symm

/-- On the path `γr = 3*c`, the upper threshold tends to `3 * log 2`. -/
theorem tendsto_stockOwnFoldStrengthThreshold_path_three (hη : 0 < η) :
    Tendsto (fun z : ℝ =>
      stockOwnFoldStrengthThreshold 1 z (3 * stockLossC z η) η) (𝓝[>] 0)
      (𝓝 (3 * Real.log 2)) := by
  have h := tendsto_stockOwnFoldStrengthThreshold_one_gammah_mul_lossC
    (η := η) (k := 3) hη (by norm_num)
  norm_num at h ⊢
  convert h using 1 <;> ring_nf

/-- On the path `γr = 8*c`, the upper threshold tends to `2 * log 2`. -/
theorem tendsto_stockOwnFoldStrengthThreshold_path_eight (hη : 0 < η) :
    Tendsto (fun z : ℝ =>
      stockOwnFoldStrengthThreshold 1 z (8 * stockLossC z η) η) (𝓝[>] 0)
      (𝓝 (2 * Real.log 2)) := by
  have h := tendsto_stockOwnFoldStrengthThreshold_one_gammah_mul_lossC
    (η := η) (k := 8) hη (by norm_num)
  norm_num at h ⊢
  convert h using 1 <;> ring_nf

/-- The two explicit joint paths have different lower-threshold limits. -/
theorem stockOwnFoldLowerStrengthThreshold_path_limits_differ :
    Real.log 2 / 3 ≠ Real.log 2 / 2 := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  linarith

/-- Every fixed `k`-path approaches the corner `(γr, ζ) = (0, 0)`. -/
lemma tendsto_stockOwnFoldJointPath (hη : 0 < η) (k : ℝ) :
    Tendsto (fun z : ℝ => (k * stockLossC z η, z)) (𝓝[>] 0)
      (𝓝 ((0 : ℝ), (0 : ℝ))) := by
  have hz : Tendsto (fun z : ℝ => z) (𝓝[>] 0) (𝓝 0) :=
    continuousAt_id.tendsto.mono_left nhdsWithin_le_nhds
  exact (tendsto_stockLossC_mul_zero_right hη k).prodMk_nhds hz

/-- There is no single finite limit shared by the two explicit joint paths. -/
theorem stockOwnFoldLowerStrengthThreshold_no_common_joint_limit (hη : 0 < η) :
    ¬ ∃ L : ℝ,
      (Tendsto (fun z : ℝ =>
        stockOwnFoldLowerStrengthThreshold 1 z (3 * stockLossC z η) η) (𝓝[>] 0)
        (𝓝 L)) ∧
      (Tendsto (fun z : ℝ =>
        stockOwnFoldLowerStrengthThreshold 1 z (8 * stockLossC z η) η) (𝓝[>] 0)
        (𝓝 L)) := by
  rintro ⟨L, h₃, h₈⟩
  have h₃' : L = Real.log 2 / 3 :=
    tendsto_nhds_unique h₃ (tendsto_stockOwnFoldLowerStrengthThreshold_path_three hη)
  have h₈' : L = Real.log 2 / 2 :=
    tendsto_nhds_unique h₈ (tendsto_stockOwnFoldLowerStrengthThreshold_path_eight hη)
  apply stockOwnFoldLowerStrengthThreshold_path_limits_differ
  exact h₃'.symm.trans h₈'

/-- The actual inner limit obtained by first letting `γr → 0⁺`. -/
noncomputable def stockOwnFoldLowerGammaRZeroLimit (γh ζ η : ℝ) : ℝ :=
  Filter.limUnder (𝓝[>] (0 : ℝ))
    (fun r : ℝ => stockOwnFoldLowerStrengthThreshold γh ζ r η)

/-- The actual inner limit obtained by first letting `ζ → 0⁺`. -/
noncomputable def stockOwnFoldLowerZetaZeroLimit (γh γr η : ℝ) : ℝ :=
  Filter.limUnder (𝓝[>] (0 : ℝ))
    (fun z : ℝ => stockOwnFoldLowerStrengthThreshold γh z γr η)

/-- The first inner limit is zero whenever `γh > 0`. -/
lemma stockOwnFoldLowerGammaRZeroLimit_eq_zero {γh ζ η : ℝ} (hγh : 0 < γh) :
    stockOwnFoldLowerGammaRZeroLimit γh ζ η = 0 := by
  unfold stockOwnFoldLowerGammaRZeroLimit
  exact (tendsto_stockOwnFoldLowerStrengthThreshold_gammaR_zero_right
    (γh := γh) (ζ := ζ) (η := η) hγh).limUnder_eq

/-- The second inner limit is `log 2` for positive parameters. -/
lemma stockOwnFoldLowerZetaZeroLimit_eq_log_two {γh γr η : ℝ}
    (hγh : 0 < γh) (hη : 0 < η) (hγr : 0 < γr) :
    stockOwnFoldLowerZetaZeroLimit γh γr η = Real.log 2 := by
  unfold stockOwnFoldLowerZetaZeroLimit
  exact (tendsto_stockOwnFoldLowerStrengthThreshold_zeta_zero_right
    (γh := γh) (γr := γr) (η := η) hγh hη hγr).limUnder_eq

/-- Outer `ζ`-limit after the inner `γr`-limit: the result is zero. -/
theorem tendsto_stockOwnFoldLowerGammaRZeroLimit_zeta_zero_right
    {γh η : ℝ} (hγh : 0 < γh) :
    Tendsto (fun z : ℝ => stockOwnFoldLowerGammaRZeroLimit γh z η) (𝓝[>] 0)
      (𝓝 0) := by
  simpa only [stockOwnFoldLowerGammaRZeroLimit_eq_zero hγh] using
    (tendsto_const_nhds (x := (0 : ℝ)) (f := 𝓝[>] (0 : ℝ)))

/-- Outer `γr`-limit after the inner `ζ`-limit: the result is `log 2`. -/
theorem tendsto_stockOwnFoldLowerZetaZeroLimit_gammaR_zero_right
    {γh η : ℝ} (hγh : 0 < γh) (hη : 0 < η) :
    Tendsto (fun r : ℝ => stockOwnFoldLowerZetaZeroLimit γh r η) (𝓝[>] 0)
      (𝓝 (Real.log 2)) := by
  apply Filter.Tendsto.congr' (f₁ := fun _ : ℝ => Real.log 2) ?_
    (tendsto_const_nhds (x := Real.log 2) (f := 𝓝[>] (0 : ℝ)))
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact (stockOwnFoldLowerZetaZeroLimit_eq_log_two hγh hη hr).symm

/-- The two iterated lower-threshold limits exist but do not commute. -/
theorem stockOwnFoldLowerStrengthThreshold_iterated_limits_differ
    {γh η : ℝ} (hγh : 0 < γh) (hη : 0 < η) :
    (Tendsto (fun z : ℝ => stockOwnFoldLowerGammaRZeroLimit γh z η) (𝓝[>] 0)
      (𝓝 0)) ∧
    (Tendsto (fun r : ℝ => stockOwnFoldLowerZetaZeroLimit γh r η) (𝓝[>] 0)
      (𝓝 (Real.log 2))) ∧
    (0 : ℝ) ≠ Real.log 2 := by
  refine ⟨tendsto_stockOwnFoldLowerGammaRZeroLimit_zeta_zero_right hγh,
    tendsto_stockOwnFoldLowerZetaZeroLimit_gammaR_zero_right hγh hη, ?_⟩
  exact ne_of_lt (Real.log_pos (by norm_num))

end SafeAgents.StockChain.OwnFixedPoint.FoldThresholdJointBoundaries
