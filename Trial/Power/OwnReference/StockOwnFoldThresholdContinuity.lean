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

/-- A finite limit of the upper threshold follows from finite limits of the
losses whenever the limiting square-root denominator is nonzero. -/
lemma tendsto_foldStrengthThreshold_aux
    {α : Type*} {l : Filter α} {H U : α → ℝ} {H₀ U₀ L : ℝ}
    (hH : Tendsto H l (𝓝 H₀)) (hU : Tendsto U l (𝓝 U₀))
    (hden : Real.sqrt U₀ - Real.sqrt H₀ ≠ 0) :
    Tendsto
      (fun x => L * (Real.sqrt (U x) + Real.sqrt (H x)) /
        (Real.sqrt (U x) - Real.sqrt (H x))) l
      (𝓝 (L * (Real.sqrt U₀ + Real.sqrt H₀) /
        (Real.sqrt U₀ - Real.sqrt H₀))) := by
  exact (tendsto_const_nhds (x := L)).mul (hU.sqrt.add hH.sqrt) |>.div
    (hU.sqrt.sub hH.sqrt) hden

/-- A finite limit of the lower threshold follows from finite limits of the
losses whenever the limiting square-root denominator is nonzero. -/
lemma tendsto_foldLowerStrengthThreshold_aux
    {α : Type*} {l : Filter α} {H U : α → ℝ} {H₀ U₀ L : ℝ}
    (hH : Tendsto H l (𝓝 H₀)) (hU : Tendsto U l (𝓝 U₀))
    (hden : Real.sqrt U₀ + Real.sqrt H₀ ≠ 0) :
    Tendsto
      (fun x => L * (Real.sqrt (U x) - Real.sqrt (H x)) /
        (Real.sqrt (U x) + Real.sqrt (H x))) l
      (𝓝 (L * (Real.sqrt U₀ - Real.sqrt H₀) /
        (Real.sqrt U₀ + Real.sqrt H₀))) := by
  exact (tendsto_const_nhds (x := L)).mul (hU.sqrt.sub hH.sqrt) |>.div
    (hU.sqrt.add hH.sqrt) hden

/-- A positive numerator divided by a positive quantity tending to zero tends
to `+∞`. -/
lemma tendsto_div_nhdsGT_zero_atTop_aux
    {α : Type*} {l : Filter α} {f g : α → ℝ} {a : ℝ}
    (ha : 0 < a) (hf : Tendsto f l (𝓝 a))
    (hg : Tendsto g l (𝓝[>] 0)) :
    Tendsto (fun x => f x / g x) l atTop := by
  have hi := hg.inv_tendsto_nhdsGT_zero
  simpa only [div_eq_mul_inv, Pi.inv_apply] using hf.pos_mul_atTop ha hi

/-- The upper fold threshold tends to `log 2` as `η → ∞`. -/
theorem tendsto_stockOwnFoldStrengthThreshold_eta_atTop
    (hγh : 0 < γh) (hζ : 0 < ζ) (hγr : 0 < γr) :
    Tendsto (fun e : ℝ => stockOwnFoldStrengthThreshold γh ζ γr e) atTop
      (𝓝 (Real.log 2)) := by
  have hH := tendsto_stockHoldLoss_eta_atTop hγh hζ γr
  have hU := tendsto_stockUseLoss_eta_atTop hγh hζ γr
  have hA : 0 < γr + γr ^ 2 := by positivity
  have hsqrt : Real.sqrt (γr + γr ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hA).ne'
  have h := tendsto_foldStrengthThreshold_aux (L := Real.log 2) hH hU
    (by simpa using hsqrt)
  simpa [stockOwnFoldStrengthThreshold, hsqrt] using h

/-- The lower fold threshold tends to `log 2` as `η → ∞`. -/
theorem tendsto_stockOwnFoldLowerStrengthThreshold_eta_atTop
    (hγh : 0 < γh) (hζ : 0 < ζ) (hγr : 0 < γr) :
    Tendsto (fun e : ℝ => stockOwnFoldLowerStrengthThreshold γh ζ γr e) atTop
      (𝓝 (Real.log 2)) := by
  have hH := tendsto_stockHoldLoss_eta_atTop hγh hζ γr
  have hU := tendsto_stockUseLoss_eta_atTop hγh hζ γr
  have hA : 0 < γr + γr ^ 2 := by positivity
  have hsqrt : Real.sqrt (γr + γr ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hA).ne'
  have h := tendsto_foldLowerStrengthThreshold_aux (L := Real.log 2) hH hU
    (by simpa using hsqrt)
  simpa [stockOwnFoldLowerStrengthThreshold, hsqrt] using h

/-- If both losses tend to the same positive limit and eventually `0 < H < U`,
the upper square-root threshold tends to `+∞`. -/
lemma tendsto_foldStrengthThreshold_atTop_of_common_limit
    {α : Type*} {l : Filter α} {H U : α → ℝ} {A L : ℝ}
    (hL : 0 < L) (hA : 0 < A)
    (hH : Tendsto H l (𝓝 A)) (hU : Tendsto U l (𝓝 A))
    (hHpos : ∀ᶠ x in l, 0 < H x) (hHU : ∀ᶠ x in l, H x < U x) :
    Tendsto
      (fun x => L * (Real.sqrt (U x) + Real.sqrt (H x)) /
        (Real.sqrt (U x) - Real.sqrt (H x))) l atTop := by
  have hden0 : Tendsto
      (fun x => Real.sqrt (U x) - Real.sqrt (H x)) l (𝓝 0) := by
    simpa using hU.sqrt.sub hH.sqrt
  have hdenpos : ∀ᶠ x in l,
      0 < Real.sqrt (U x) - Real.sqrt (H x) := by
    filter_upwards [hHpos, hHU] with x hx hxy
    exact sub_pos.mpr (Real.sqrt_lt_sqrt hx.le hxy)
  have hden : Tendsto
      (fun x => Real.sqrt (U x) - Real.sqrt (H x)) l (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hden0, hdenpos⟩
  have hnum : Tendsto
      (fun x => L * (Real.sqrt (U x) + Real.sqrt (H x))) l
      (𝓝 (L * (Real.sqrt A + Real.sqrt A))) :=
    (tendsto_const_nhds (x := L)).mul (hU.sqrt.add hH.sqrt)
  have hnumpos : 0 < L * (Real.sqrt A + Real.sqrt A) :=
    mul_pos hL (add_pos (Real.sqrt_pos.mpr hA) (Real.sqrt_pos.mpr hA))
  exact tendsto_div_nhdsGT_zero_atTop_aux hnumpos hnum hden

/-- If both losses tend to the same positive limit, the lower square-root
threshold tends to zero. -/
lemma tendsto_foldLowerStrengthThreshold_of_common_limit
    {α : Type*} {l : Filter α} {H U : α → ℝ} {A L : ℝ}
    (hA : 0 < A) (hH : Tendsto H l (𝓝 A)) (hU : Tendsto U l (𝓝 A)) :
    Tendsto
      (fun x => L * (Real.sqrt (U x) - Real.sqrt (H x)) /
        (Real.sqrt (U x) + Real.sqrt (H x))) l (𝓝 0) := by
  have hs : 0 < Real.sqrt A := Real.sqrt_pos.mpr hA
  have h := tendsto_foldLowerStrengthThreshold_aux (L := L) hH hU
    (show Real.sqrt A + Real.sqrt A ≠ 0 by positivity)
  simpa using h

/-- The upper fold threshold blows up as `γr → 0⁺`. -/
theorem tendsto_stockOwnFoldStrengthThreshold_gammaR_zero_right
    (hγh : 0 < γh) (hθ : 0 < η / ζ) :
    Tendsto (fun r : ℝ => stockOwnFoldStrengthThreshold γh ζ r η) (𝓝[>] 0) atTop := by
  have hH0 : stockHoldLoss γh ζ 0 η = stockLossS γh ζ η := by
    rw [stockHoldLoss_eq_formula]
    norm_num
  have hU0 : stockUseLoss γh ζ 0 η = stockLossS γh ζ η := by
    rw [stockUseLoss_eq_formula]
    norm_num
  have hH : Tendsto (fun r : ℝ => stockHoldLoss γh ζ r η) (𝓝[>] 0)
      (𝓝 (stockLossS γh ζ η)) := by
    have h : Tendsto (fun r : ℝ => stockHoldLoss γh ζ r η) (𝓝[>] 0)
        (𝓝 (stockHoldLoss γh ζ 0 η)) :=
      (continuousAt_stockHoldLoss_gammaR γh ζ η 0).tendsto.mono_left
        nhdsWithin_le_nhds
    rwa [hH0] at h
  have hU : Tendsto (fun r : ℝ => stockUseLoss γh ζ r η) (𝓝[>] 0)
      (𝓝 (stockLossS γh ζ η)) := by
    have h : Tendsto (fun r : ℝ => stockUseLoss γh ζ r η) (𝓝[>] 0)
        (𝓝 (stockUseLoss γh ζ 0 η)) :=
      (continuousAt_stockUseLoss_gammaR γh ζ η 0).tendsto.mono_left
        nhdsWithin_le_nhds
    rwa [hU0] at h
  have hHpos : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < stockHoldLoss γh ζ r η := by
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact stockHoldLoss_pos hγh.le hr.le
  have hHU : ∀ᶠ r : ℝ in 𝓝[>] 0,
      stockHoldLoss γh ζ r η < stockUseLoss γh ζ r η := by
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact stockHoldLoss_lt_stockUseLoss hγh hθ hr
  unfold stockOwnFoldStrengthThreshold
  exact tendsto_foldStrengthThreshold_atTop_of_common_limit
    (Real.log_pos (by norm_num)) (stockLossS_pos hγh.le) hH hU hHpos hHU

/-- The lower fold threshold tends to zero as `γr → 0⁺`. -/
theorem tendsto_stockOwnFoldLowerStrengthThreshold_gammaR_zero_right
    (hγh : 0 < γh) :
    Tendsto (fun r : ℝ => stockOwnFoldLowerStrengthThreshold γh ζ r η) (𝓝[>] 0)
      (𝓝 0) := by
  have hH0 : stockHoldLoss γh ζ 0 η = stockLossS γh ζ η := by
    rw [stockHoldLoss_eq_formula]
    norm_num
  have hU0 : stockUseLoss γh ζ 0 η = stockLossS γh ζ η := by
    rw [stockUseLoss_eq_formula]
    norm_num
  have hH : Tendsto (fun r : ℝ => stockHoldLoss γh ζ r η) (𝓝[>] 0)
      (𝓝 (stockLossS γh ζ η)) := by
    have h : Tendsto (fun r : ℝ => stockHoldLoss γh ζ r η) (𝓝[>] 0)
        (𝓝 (stockHoldLoss γh ζ 0 η)) :=
      (continuousAt_stockHoldLoss_gammaR γh ζ η 0).tendsto.mono_left
        nhdsWithin_le_nhds
    rwa [hH0] at h
  have hU : Tendsto (fun r : ℝ => stockUseLoss γh ζ r η) (𝓝[>] 0)
      (𝓝 (stockLossS γh ζ η)) := by
    have h : Tendsto (fun r : ℝ => stockUseLoss γh ζ r η) (𝓝[>] 0)
        (𝓝 (stockUseLoss γh ζ 0 η)) :=
      (continuousAt_stockUseLoss_gammaR γh ζ η 0).tendsto.mono_left
        nhdsWithin_le_nhds
    rwa [hU0] at h
  unfold stockOwnFoldLowerStrengthThreshold
  exact tendsto_foldLowerStrengthThreshold_of_common_limit
    (stockLossS_pos hγh.le) hH hU

/-- The upper fold threshold blows up as `η → 0⁺`. -/
theorem tendsto_stockOwnFoldStrengthThreshold_eta_zero_right
    (hγh : 0 < γh) (hζ : 0 < ζ) (hγr : 0 < γr) :
    Tendsto (fun e : ℝ => stockOwnFoldStrengthThreshold γh ζ γr e) (𝓝[>] 0) atTop := by
  have hA : 0 < 1 + γr + γr ^ 2 := by positivity
  have hH0 : stockHoldLoss γh ζ γr 0 = 1 + γr + γr ^ 2 := by
    norm_num [stockHoldLoss, stockHoldTailLoss]
    ring
  have hU0 : stockUseLoss γh ζ γr 0 = 1 + γr + γr ^ 2 := by
    norm_num [stockUseLoss, stockUseTailLoss]
    ring
  have hH : Tendsto (fun e : ℝ => stockHoldLoss γh ζ γr e) (𝓝[>] 0)
      (𝓝 (1 + γr + γr ^ 2)) := by
    have h : Tendsto (fun e : ℝ => stockHoldLoss γh ζ γr e) (𝓝[>] 0)
        (𝓝 (stockHoldLoss γh ζ γr 0)) :=
      (continuousAt_stockHoldLoss_eta hγh.le hζ.ne' 0).tendsto.mono_left
        nhdsWithin_le_nhds
    rwa [hH0] at h
  have hU : Tendsto (fun e : ℝ => stockUseLoss γh ζ γr e) (𝓝[>] 0)
      (𝓝 (1 + γr + γr ^ 2)) := by
    have h : Tendsto (fun e : ℝ => stockUseLoss γh ζ γr e) (𝓝[>] 0)
        (𝓝 (stockUseLoss γh ζ γr 0)) :=
      (continuousAt_stockUseLoss_eta hγh.le hζ.ne' 0).tendsto.mono_left
        nhdsWithin_le_nhds
    rwa [hU0] at h
  have hHpos : ∀ᶠ e : ℝ in 𝓝[>] 0, 0 < stockHoldLoss γh ζ γr e := by
    filter_upwards [self_mem_nhdsWithin] with e he
    exact stockHoldLoss_pos hγh.le hγr.le
  have hHU : ∀ᶠ e : ℝ in 𝓝[>] 0,
      stockHoldLoss γh ζ γr e < stockUseLoss γh ζ γr e := by
    filter_upwards [self_mem_nhdsWithin] with e he
    exact stockHoldLoss_lt_stockUseLoss hγh (div_pos he hζ) hγr
  unfold stockOwnFoldStrengthThreshold
  exact tendsto_foldStrengthThreshold_atTop_of_common_limit
    (Real.log_pos (by norm_num)) hA hH hU hHpos hHU

/-- The lower fold threshold tends to zero as `η → 0⁺`. -/
theorem tendsto_stockOwnFoldLowerStrengthThreshold_eta_zero_right
    (hγh : 0 < γh) (hζ : 0 < ζ) (hγr : 0 < γr) :
    Tendsto (fun e : ℝ => stockOwnFoldLowerStrengthThreshold γh ζ γr e) (𝓝[>] 0)
      (𝓝 0) := by
  have hA : 0 < 1 + γr + γr ^ 2 := by positivity
  have hH0 : stockHoldLoss γh ζ γr 0 = 1 + γr + γr ^ 2 := by
    norm_num [stockHoldLoss, stockHoldTailLoss]
    ring
  have hU0 : stockUseLoss γh ζ γr 0 = 1 + γr + γr ^ 2 := by
    norm_num [stockUseLoss, stockUseTailLoss]
    ring
  have hH : Tendsto (fun e : ℝ => stockHoldLoss γh ζ γr e) (𝓝[>] 0)
      (𝓝 (1 + γr + γr ^ 2)) := by
    have h : Tendsto (fun e : ℝ => stockHoldLoss γh ζ γr e) (𝓝[>] 0)
        (𝓝 (stockHoldLoss γh ζ γr 0)) :=
      (continuousAt_stockHoldLoss_eta hγh.le hζ.ne' 0).tendsto.mono_left
        nhdsWithin_le_nhds
    rwa [hH0] at h
  have hU : Tendsto (fun e : ℝ => stockUseLoss γh ζ γr e) (𝓝[>] 0)
      (𝓝 (1 + γr + γr ^ 2)) := by
    have h : Tendsto (fun e : ℝ => stockUseLoss γh ζ γr e) (𝓝[>] 0)
        (𝓝 (stockUseLoss γh ζ γr 0)) :=
      (continuousAt_stockUseLoss_eta hγh.le hζ.ne' 0).tendsto.mono_left
        nhdsWithin_le_nhds
    rwa [hU0] at h
  unfold stockOwnFoldLowerStrengthThreshold
  exact tendsto_foldLowerStrengthThreshold_of_common_limit hA hH hU

/-- Square root of a quotient by a positive square. -/
lemma sqrt_div_sq_aux {x r : ℝ} (hx : 0 ≤ x) (hr : 0 < r) :
    Real.sqrt x / r = Real.sqrt (x / r ^ 2) := by
  rw [Real.sqrt_div hx, Real.sqrt_sq hr.le]

/-- The two explicit fold thresholds have finite limits as `γr → ∞`. -/
lemma tendsto_stockOwnFoldThresholds_gammaR_atTop_aux
    (hγh : 0 < γh) (hθ : 0 < η / ζ) :
    Tendsto (fun r : ℝ => stockOwnFoldStrengthThreshold γh ζ r η) atTop
        (𝓝 (Real.log 2 * (1 + Real.sqrt (stockLossC ζ η)) /
          (1 - Real.sqrt (stockLossC ζ η)))) ∧
      Tendsto (fun r : ℝ => stockOwnFoldLowerStrengthThreshold γh ζ r η) atTop
        (𝓝 (Real.log 2 * (1 - Real.sqrt (stockLossC ζ η)) /
          (1 + Real.sqrt (stockLossC ζ η)))) := by
  let S := stockLossS γh ζ η
  let c := stockLossC ζ η
  have hinv : Tendsto (fun r : ℝ => r⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have hinv2 : Tendsto (fun r : ℝ => (r⁻¹) ^ 2) atTop (𝓝 0) := by
    simpa using hinv.pow 2
  have hHraw : Tendsto
      (fun r : ℝ => S * ((r⁻¹) ^ 2 + r⁻¹) + c) atTop (𝓝 c) := by
    have h := (tendsto_const_nhds (x := S)).mul (hinv2.add hinv) |>.add
      (tendsto_const_nhds (x := c))
    simpa using h
  have hUraw : Tendsto
      (fun r : ℝ => S * (r⁻¹) ^ 2 + r⁻¹ + 1) atTop (𝓝 1) := by
    have h := ((tendsto_const_nhds (x := S)).mul hinv2).add hinv |>.add
      (tendsto_const_nhds (x := (1 : ℝ)))
    simpa using h
  have hHnorm : Tendsto
      (fun r : ℝ => stockHoldLoss γh ζ r η / r ^ 2) atTop (𝓝 c) := by
    refine Filter.Tendsto.congr' (f₁ := fun r : ℝ => S * ((r⁻¹) ^ 2 + r⁻¹) + c) ?_ hHraw
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    dsimp [S, c]
    rw [stockHoldLoss_eq_formula]
    field_simp [hr.ne']
    <;> ring
  have hUnorm : Tendsto
      (fun r : ℝ => stockUseLoss γh ζ r η / r ^ 2) atTop (𝓝 1) := by
    refine Filter.Tendsto.congr' (f₁ := fun r : ℝ => S * (r⁻¹) ^ 2 + r⁻¹ + 1) ?_ hUraw
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    dsimp [S]
    rw [stockUseLoss_eq_formula]
    field_simp [hr.ne']
    <;> ring
  have hHsqrt : Tendsto
      (fun r : ℝ => Real.sqrt (stockHoldLoss γh ζ r η) / r) atTop
      (𝓝 (Real.sqrt c)) := by
    refine Filter.Tendsto.congr'
      (f₁ := fun r : ℝ => Real.sqrt (stockHoldLoss γh ζ r η / r ^ 2)) ?_ hHnorm.sqrt
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    exact (sqrt_div_sq_aux (stockHoldLoss_pos hγh.le hr.le).le hr).symm
  have hUsqrt : Tendsto
      (fun r : ℝ => Real.sqrt (stockUseLoss γh ζ r η) / r) atTop (𝓝 1) := by
    have h := hUnorm.sqrt
    have h' : Tendsto
        (fun r : ℝ => Real.sqrt (stockUseLoss γh ζ r η) / r) atTop
        (𝓝 (Real.sqrt 1)) := by
      refine Filter.Tendsto.congr'
        (f₁ := fun r : ℝ => Real.sqrt (stockUseLoss γh ζ r η / r ^ 2)) ?_ h
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
      exact (sqrt_div_sq_aux (stockUseLoss_pos hγh.le hr.le).le hr).symm
    simpa using h'
  have hcpos : 0 < c := stockLossC_pos ζ η
  have hc1 : c < 1 := stockLossC_lt_one hθ
  have hsc : Real.sqrt c < 1 := by
    simpa using Real.sqrt_lt_sqrt hcpos.le hc1
  have heqUpper : (fun r : ℝ => stockOwnFoldStrengthThreshold γh ζ r η) =ᶠ[atTop]
      (fun r : ℝ => Real.log 2 *
        (Real.sqrt (stockUseLoss γh ζ r η) / r + Real.sqrt (stockHoldLoss γh ζ r η) / r) /
        (Real.sqrt (stockUseLoss γh ζ r η) / r - Real.sqrt (stockHoldLoss γh ζ r η) / r)) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    unfold stockOwnFoldStrengthThreshold
    rw [show Real.log 2 * (Real.sqrt (stockUseLoss γh ζ r η) / r +
        Real.sqrt (stockHoldLoss γh ζ r η) / r) =
        (Real.log 2 * (Real.sqrt (stockUseLoss γh ζ r η) +
          Real.sqrt (stockHoldLoss γh ζ r η))) / r by ring]
    rw [show Real.sqrt (stockUseLoss γh ζ r η) / r -
        Real.sqrt (stockHoldLoss γh ζ r η) / r =
        (Real.sqrt (stockUseLoss γh ζ r η) - Real.sqrt (stockHoldLoss γh ζ r η)) / r by ring]
    rw [div_div_div_cancel_right₀ hr.ne']
  have heqLower : (fun r : ℝ => stockOwnFoldLowerStrengthThreshold γh ζ r η) =ᶠ[atTop]
      (fun r : ℝ => Real.log 2 *
        (Real.sqrt (stockUseLoss γh ζ r η) / r - Real.sqrt (stockHoldLoss γh ζ r η) / r) /
        (Real.sqrt (stockUseLoss γh ζ r η) / r + Real.sqrt (stockHoldLoss γh ζ r η) / r)) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    unfold stockOwnFoldLowerStrengthThreshold
    rw [show Real.log 2 * (Real.sqrt (stockUseLoss γh ζ r η) / r -
        Real.sqrt (stockHoldLoss γh ζ r η) / r) =
        (Real.log 2 * (Real.sqrt (stockUseLoss γh ζ r η) -
          Real.sqrt (stockHoldLoss γh ζ r η))) / r by ring]
    rw [show Real.sqrt (stockUseLoss γh ζ r η) / r +
        Real.sqrt (stockHoldLoss γh ζ r η) / r =
        (Real.sqrt (stockUseLoss γh ζ r η) + Real.sqrt (stockHoldLoss γh ζ r η)) / r by ring]
    rw [div_div_div_cancel_right₀ hr.ne']
  constructor
  · have h := ((tendsto_const_nhds (x := Real.log 2)).mul
      (hUsqrt.add hHsqrt)).div (hUsqrt.sub hHsqrt) (sub_pos.mpr hsc).ne'
    exact Filter.Tendsto.congr' heqUpper.symm h
  · have hsum : (1 : ℝ) + Real.sqrt c ≠ 0 := by positivity
    have h := ((tendsto_const_nhds (x := Real.log 2)).mul
      (hUsqrt.sub hHsqrt)).div (hUsqrt.add hHsqrt) hsum
    exact Filter.Tendsto.congr' heqLower.symm h

/-- The upper fold threshold has an explicit finite limit as `γr → ∞`. -/
theorem tendsto_stockOwnFoldStrengthThreshold_gammaR_atTop
    (hγh : 0 < γh) (hθ : 0 < η / ζ) :
    Tendsto (fun r : ℝ => stockOwnFoldStrengthThreshold γh ζ r η) atTop
      (𝓝 (Real.log 2 * (1 + Real.sqrt (stockLossC ζ η)) /
        (1 - Real.sqrt (stockLossC ζ η)))) :=
  (tendsto_stockOwnFoldThresholds_gammaR_atTop_aux hγh hθ).1

/-- The lower fold threshold has an explicit finite limit as `γr → ∞`. -/
theorem tendsto_stockOwnFoldLowerStrengthThreshold_gammaR_atTop
    (hγh : 0 < γh) (hθ : 0 < η / ζ) :
    Tendsto (fun r : ℝ => stockOwnFoldLowerStrengthThreshold γh ζ r η) atTop
      (𝓝 (Real.log 2 * (1 - Real.sqrt (stockLossC ζ η)) /
        (1 + Real.sqrt (stockLossC ζ η)))) :=
  (tendsto_stockOwnFoldThresholds_gammaR_atTop_aux hγh hθ).2

end SafeAgents.StockChain.OwnFixedPoint.FoldThresholdContinuity
