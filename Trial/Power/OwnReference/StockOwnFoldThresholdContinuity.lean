import Trial.Power.OwnReference.FoldNormalForm
import Trial.Power.OwnReference.StockOwnFoldSensitivity
import Trial.Power.OwnReference.StockOwnEtaInfinity

/-!
# Continuity of the explicit fold thresholds

The square-root thresholds are continuous wherever the two pure losses are
continuous and satisfy `0 < H < U`.  This file isolates that algebraic fact and
then proves continuity of the losses, and hence of both thresholds, in each of
the four positive stock parameters.
-/

namespace SafeAgents.StockChain.OwnFixedPoint.FoldThresholdContinuity

open Filter Function Set
open SafeAgents SafeAgents.Constrained SafeAgents.TwoRates SafeAgents.ProposalEval
open SafeAgents.StockChain.OwnFixedPoint
open SafeAgents.StockChain.OwnFixedPoint.FoldCharacterisation
open SafeAgents.StockChain.OwnFixedPoint.FoldNormalForm
open SafeAgents.StockChain.OwnFixedPoint.GammaRSlice
open SafeAgents.StockChain.OwnFixedPoint.EtaInfinity
open scoped Topology

variable {γh ζ γr η β : ℝ}

/-- Continuity of the upper square-root threshold as a function of two losses. -/
lemma continuousAt_foldStrengthThreshold_aux
    {α : Type*} [TopologicalSpace α] {H U : α → ℝ} {a : α} {L : ℝ}
    (hH : ContinuousAt H a) (hU : ContinuousAt U a)
    (hHpos : 0 < H a) (hHU : H a < U a) :
    ContinuousAt
      (fun x => L * (Real.sqrt (U x) + Real.sqrt (H x)) /
        (Real.sqrt (U x) - Real.sqrt (H x))) a := by
  apply ContinuousAt.div (continuousAt_const.mul (hU.sqrt.add hH.sqrt))
    (hU.sqrt.sub hH.sqrt)
  exact (sub_pos.mpr (Real.sqrt_lt_sqrt hHpos.le hHU)).ne'

/-- Continuity of the lower square-root threshold as a function of two losses. -/
lemma continuousAt_foldLowerStrengthThreshold_aux
    {α : Type*} [TopologicalSpace α] {H U : α → ℝ} {a : α} {L : ℝ}
    (hH : ContinuousAt H a) (hU : ContinuousAt U a)
    (hHpos : 0 < H a) (hHU : H a < U a) :
    ContinuousAt
      (fun x => L * (Real.sqrt (U x) - Real.sqrt (H x)) /
        (Real.sqrt (U x) + Real.sqrt (H x))) a := by
  apply ContinuousAt.div (continuousAt_const.mul (hU.sqrt.sub hH.sqrt))
    (hU.sqrt.add hH.sqrt)
  have hUpos : 0 < U a := hHpos.trans hHU
  exact (add_pos (Real.sqrt_pos.mpr hUpos) (Real.sqrt_pos.mpr hHpos)).ne'

/-- The pure losses are continuous in the robot discount parameter. -/
lemma continuousAt_stockHoldLoss_gammaR (γh ζ η γr₀ : ℝ) :
    ContinuousAt (fun r : ℝ => stockHoldLoss γh ζ r η) γr₀ := by
  unfold stockHoldLoss stockHoldTailLoss
  fun_prop

/-- The pure use loss is continuous in the robot discount parameter. -/
lemma continuousAt_stockUseLoss_gammaR (γh ζ η γr₀ : ℝ) :
    ContinuousAt (fun r : ℝ => stockUseLoss γh ζ r η) γr₀ := by
  unfold stockUseLoss stockUseTailLoss
  fun_prop

/-- The first negative power is continuous in `η`. -/
lemma continuousAt_stockLossS_eta {γh ζ : ℝ} (hγh : 0 ≤ γh) (hζ : ζ ≠ 0)
    (η₀ : ℝ) :
    ContinuousAt (fun e : ℝ => stockLossS γh ζ e) η₀ := by
  have hexponent : ContinuousAt (fun e : ℝ => -(e / ζ)) η₀ := by
    fun_prop
  unfold stockLossS
  exact continuousAt_const.rpow hexponent
    (Or.inl (stockStartCount_pos (ζ := ζ) hγh).ne')

/-- The second negative power is continuous in `η`. -/
lemma continuousAt_stockLossC_eta {ζ : ℝ} (hζ : ζ ≠ 0) (η₀ : ℝ) :
    ContinuousAt (fun e : ℝ => stockLossC ζ e) η₀ := by
  have hexponent : ContinuousAt (fun e : ℝ => -(e / ζ)) η₀ := by
    fun_prop
  unfold stockLossC
  exact continuousAt_const.rpow hexponent (Or.inl (by norm_num : (2 : ℝ) ≠ 0))

/-- The pure losses are continuous in `η` away from `ζ = 0`. -/
lemma continuousAt_stockHoldLoss_eta {γh ζ γr : ℝ}
    (hγh : 0 ≤ γh) (hζ : ζ ≠ 0) (η₀ : ℝ) :
    ContinuousAt (fun e : ℝ => stockHoldLoss γh ζ γr e) η₀ := by
  simp only [stockHoldLoss_eq_formula]
  exact ((continuousAt_stockLossS_eta hγh hζ η₀).mul continuousAt_const).add
    ((continuousAt_stockLossC_eta hζ η₀).mul continuousAt_const)

/-- The pure use loss is continuous in `η` away from `ζ = 0`. -/
lemma continuousAt_stockUseLoss_eta {γh ζ γr : ℝ}
    (hγh : 0 ≤ γh) (hζ : ζ ≠ 0) (η₀ : ℝ) :
    ContinuousAt (fun e : ℝ => stockUseLoss γh ζ γr e) η₀ := by
  simp only [stockUseLoss_eq_formula]
  exact (continuousAt_stockLossS_eta hγh hζ η₀).add continuousAt_const |>.add
    continuousAt_const

/-- The upper fold threshold is continuous in positive `γr`. -/
theorem continuousAt_stockOwnFoldStrengthThreshold_gammaR
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 < γr) :
    ContinuousAt (fun r : ℝ => stockOwnFoldStrengthThreshold γh ζ r η) γr := by
  unfold stockOwnFoldStrengthThreshold
  exact continuousAt_foldStrengthThreshold_aux
    (continuousAt_stockHoldLoss_gammaR γh ζ η γr)
    (continuousAt_stockUseLoss_gammaR γh ζ η γr)
    (stockHoldLoss_pos hγh.le hγr.le)
    (stockHoldLoss_lt_stockUseLoss hγh hθ hγr)

/-- The lower fold threshold is continuous in positive `γr`. -/
theorem continuousAt_stockOwnFoldLowerStrengthThreshold_gammaR
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 < γr) :
    ContinuousAt (fun r : ℝ => stockOwnFoldLowerStrengthThreshold γh ζ r η) γr := by
  unfold stockOwnFoldLowerStrengthThreshold
  exact continuousAt_foldLowerStrengthThreshold_aux
    (continuousAt_stockHoldLoss_gammaR γh ζ η γr)
    (continuousAt_stockUseLoss_gammaR γh ζ η γr)
    (stockHoldLoss_pos hγh.le hγr.le)
    (stockHoldLoss_lt_stockUseLoss hγh hθ hγr)

/-- The upper fold threshold is continuous in positive `η`. -/
theorem continuousAt_stockOwnFoldStrengthThreshold_eta
    (hγh : 0 < γh) (hζ : 0 < ζ) (hγr : 0 < γr) (hη : 0 < η) :
    ContinuousAt (fun e : ℝ => stockOwnFoldStrengthThreshold γh ζ γr e) η := by
  unfold stockOwnFoldStrengthThreshold
  exact continuousAt_foldStrengthThreshold_aux
    (continuousAt_stockHoldLoss_eta hγh.le hζ.ne' η)
    (continuousAt_stockUseLoss_eta hγh.le hζ.ne' η)
    (stockHoldLoss_pos hγh.le hγr.le)
    (stockHoldLoss_lt_stockUseLoss hγh (div_pos hη hζ) hγr)

/-- The lower fold threshold is continuous in positive `η`. -/
theorem continuousAt_stockOwnFoldLowerStrengthThreshold_eta
    (hγh : 0 < γh) (hζ : 0 < ζ) (hγr : 0 < γr) (hη : 0 < η) :
    ContinuousAt (fun e : ℝ => stockOwnFoldLowerStrengthThreshold γh ζ γr e) η := by
  unfold stockOwnFoldLowerStrengthThreshold
  exact continuousAt_foldLowerStrengthThreshold_aux
    (continuousAt_stockHoldLoss_eta hγh.le hζ.ne' η)
    (continuousAt_stockUseLoss_eta hγh.le hζ.ne' η)
    (stockHoldLoss_pos hγh.le hγr.le)
    (stockHoldLoss_lt_stockUseLoss hγh (div_pos hη hζ) hγr)

/-- The varying stock count is continuous in `ζ` for positive `γh`. -/
lemma continuousAt_stockStartCount_zeta {γh : ℝ} (hγh : 0 < γh) (ζ₀ : ℝ) :
    ContinuousAt (fun z : ℝ => stockStartCount γh z) ζ₀ := by
  have hpow : ContinuousAt (fun z : ℝ => γh ^ z) ζ₀ :=
    continuousAt_const.rpow continuousAt_id (Or.inl hγh.ne')
  unfold stockStartCount
  exact continuousAt_const.add hpow

/-- The first negative power is continuous in positive `ζ`. -/
lemma continuousAt_stockLossS_zeta {γh η : ℝ} (hγh : 0 < γh)
    {ζ₀ : ℝ} (hζ₀ : ζ₀ ≠ 0) :
    ContinuousAt (fun z : ℝ => stockLossS γh z η) ζ₀ := by
  have hexponent : ContinuousAt (fun z : ℝ => -(η / z)) ζ₀ := by
    fun_prop
  unfold stockLossS
  exact (continuousAt_stockStartCount_zeta hγh ζ₀).rpow hexponent
    (Or.inl (stockStartCount_pos hγh.le).ne')

/-- The second negative power is continuous in positive `ζ`. -/
lemma continuousAt_stockLossC_zeta {η : ℝ} {ζ₀ : ℝ} (hζ₀ : ζ₀ ≠ 0) :
    ContinuousAt (fun z : ℝ => stockLossC z η) ζ₀ := by
  have hexponent : ContinuousAt (fun z : ℝ => -(η / z)) ζ₀ := by
    fun_prop
  unfold stockLossC
  exact continuousAt_const.rpow hexponent (Or.inl (by norm_num : (2 : ℝ) ≠ 0))

/-- The pure hold loss is continuous in positive `ζ`. -/
lemma continuousAt_stockHoldLoss_zeta {γh γr η : ℝ} (hγh : 0 < γh)
    {ζ₀ : ℝ} (hζ₀ : ζ₀ ≠ 0) :
    ContinuousAt (fun z : ℝ => stockHoldLoss γh z γr η) ζ₀ := by
  simp only [stockHoldLoss_eq_formula]
  exact ((continuousAt_stockLossS_zeta hγh hζ₀).mul continuousAt_const).add
    ((continuousAt_stockLossC_zeta hζ₀).mul continuousAt_const)

/-- The pure use loss is continuous in positive `ζ`. -/
lemma continuousAt_stockUseLoss_zeta {γh γr η : ℝ} (hγh : 0 < γh)
    {ζ₀ : ℝ} (hζ₀ : ζ₀ ≠ 0) :
    ContinuousAt (fun z : ℝ => stockUseLoss γh z γr η) ζ₀ := by
  simp only [stockUseLoss_eq_formula]
  exact (continuousAt_stockLossS_zeta hγh hζ₀).add continuousAt_const |>.add
    continuousAt_const

/-- The upper fold threshold is continuous in positive `ζ`. -/
theorem continuousAt_stockOwnFoldStrengthThreshold_zeta
    (hγh : 0 < γh) (hη : 0 < η) (hγr : 0 < γr) (hζ : 0 < ζ) :
    ContinuousAt (fun z : ℝ => stockOwnFoldStrengthThreshold γh z γr η) ζ := by
  unfold stockOwnFoldStrengthThreshold
  exact continuousAt_foldStrengthThreshold_aux
    (continuousAt_stockHoldLoss_zeta hγh hζ.ne')
    (continuousAt_stockUseLoss_zeta hγh hζ.ne')
    (stockHoldLoss_pos hγh.le hγr.le)
    (stockHoldLoss_lt_stockUseLoss hγh (div_pos hη hζ) hγr)

/-- The lower fold threshold is continuous in positive `ζ`. -/
theorem continuousAt_stockOwnFoldLowerStrengthThreshold_zeta
    (hγh : 0 < γh) (hη : 0 < η) (hγr : 0 < γr) (hζ : 0 < ζ) :
    ContinuousAt (fun z : ℝ => stockOwnFoldLowerStrengthThreshold γh z γr η) ζ := by
  unfold stockOwnFoldLowerStrengthThreshold
  exact continuousAt_foldLowerStrengthThreshold_aux
    (continuousAt_stockHoldLoss_zeta hγh hζ.ne')
    (continuousAt_stockUseLoss_zeta hγh hζ.ne')
    (stockHoldLoss_pos hγh.le hγr.le)
    (stockHoldLoss_lt_stockUseLoss hγh (div_pos hη hζ) hγr)

/-- The first negative power is continuous in positive `γh`. -/
lemma continuousAt_stockLossS_gammah {ζ η : ℝ} {γh₀ : ℝ} (hγh₀ : 0 < γh₀) :
    ContinuousAt (fun g : ℝ => stockLossS g ζ η) γh₀ := by
  have hpow : ContinuousAt (fun g : ℝ => g ^ ζ) γh₀ :=
    continuousAt_id.rpow continuousAt_const (Or.inl hγh₀.ne')
  have hbase : ContinuousAt (fun g : ℝ => stockStartCount g ζ) γh₀ := by
    unfold stockStartCount
    exact continuousAt_const.add hpow
  unfold stockLossS
  exact hbase.rpow continuousAt_const
    (Or.inl (stockStartCount_pos hγh₀.le).ne')

/-- The pure hold loss is continuous in positive `γh`. -/
lemma continuousAt_stockHoldLoss_gammah {ζ γr η : ℝ}
    {γh₀ : ℝ} (hγh₀ : 0 < γh₀) :
    ContinuousAt (fun g : ℝ => stockHoldLoss g ζ γr η) γh₀ := by
  simp only [stockHoldLoss_eq_formula]
  exact ((continuousAt_stockLossS_gammah hγh₀).mul continuousAt_const).add
    (continuousAt_const.mul continuousAt_const)

/-- The pure use loss is continuous in positive `γh`. -/
lemma continuousAt_stockUseLoss_gammah {ζ γr η : ℝ}
    {γh₀ : ℝ} (hγh₀ : 0 < γh₀) :
    ContinuousAt (fun g : ℝ => stockUseLoss g ζ γr η) γh₀ := by
  simp only [stockUseLoss_eq_formula]
  exact (continuousAt_stockLossS_gammah hγh₀).add continuousAt_const |>.add
    continuousAt_const

/-- The upper fold threshold is continuous in positive `γh`. -/
theorem continuousAt_stockOwnFoldStrengthThreshold_gammah
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 < γr) :
    ContinuousAt (fun g : ℝ => stockOwnFoldStrengthThreshold g ζ γr η) γh := by
  unfold stockOwnFoldStrengthThreshold
  exact continuousAt_foldStrengthThreshold_aux
    (continuousAt_stockHoldLoss_gammah hγh)
    (continuousAt_stockUseLoss_gammah hγh)
    (stockHoldLoss_pos hγh.le hγr.le)
    (stockHoldLoss_lt_stockUseLoss hγh hθ hγr)

/-- The lower fold threshold is continuous in positive `γh`. -/
theorem continuousAt_stockOwnFoldLowerStrengthThreshold_gammah
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 < γr) :
    ContinuousAt (fun g : ℝ => stockOwnFoldLowerStrengthThreshold g ζ γr η) γh := by
  unfold stockOwnFoldLowerStrengthThreshold
  exact continuousAt_foldLowerStrengthThreshold_aux
    (continuousAt_stockHoldLoss_gammah hγh)
    (continuousAt_stockUseLoss_gammah hγh)
    (stockHoldLoss_pos hγh.le hγr.le)
    (stockHoldLoss_lt_stockUseLoss hγh hθ hγr)

end SafeAgents.StockChain.OwnFixedPoint.FoldThresholdContinuity
