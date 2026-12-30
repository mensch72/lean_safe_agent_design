import Trial.Power.OwnReference.FoldNormalForm
import Trial.Power.OwnReference.StockOwnIterationRates
import Trial.Power.OwnReference.StockOwnCrossing

/-!
# Residual signs at a middle fold and residual-based iteration bounds

The fixed-point residual is affine in the strength parameter.  At a middle fold
its slope is strictly negative, which gives strict signs on the two sides of
the fold, both at the fold point and locally in the state variable.  The
logistic normal form also bounds the one-step displacement by one quarter of
the absolute residual; inserting this into the contraction estimates gives a
geometric bound driven directly by the initial residual.
-/

namespace SafeAgents.StockChain.OwnFixedPoint.FoldResidual

open Filter Function Set
open SafeAgents SafeAgents.Constrained SafeAgents.TwoRates SafeAgents.ProposalEval
open SafeAgents.StockChain.OwnFixedPoint
open SafeAgents.StockChain.OwnFixedPoint.FoldCharacterisation
open SafeAgents.StockChain.OwnFixedPoint.FoldCalculus
open SafeAgents.StockChain.OwnFixedPoint.CrossingAnalysis
open scoped Topology

variable {γh ζ γr η β β' x y : ℝ}

/-- The residual is affine in strength, with slope given by the kink difference. -/
lemma stockOwnPhi_sub_phi_strength (β₁ β₂ : ℝ) (x : ℝ) :
    stockOwnPhi γh ζ γr η β₁ x - stockOwnPhi γh ζ γr η β₂ x =
      (β₁ - β₂) * stockOwnDelta γh ζ γr η x := by
  unfold stockOwnPhi
  ring

/-- The kink difference is strictly negative at a middle fold. -/
lemma stockOwnDelta_neg_of_stockOwnMiddleFold
    (hf : stockOwnMiddleFold γh ζ γr η β x) :
    stockOwnDelta γh ζ γr η x < 0 :=
  stockOwnDelta_neg_of_between hf.1.2.1 hf.1.2.2.le

/-- At a middle fold, the residual at another strength is exactly the strength
increment times the negative kink slope. -/
lemma stockOwnPhi_eq_strength_sub_mul_delta_of_stockOwnMiddleFold
    (hf : stockOwnMiddleFold γh ζ γr η β x) (β' : ℝ) :
    stockOwnPhi γh ζ γr η β' x =
      (β' - β) * stockOwnDelta γh ζ γr η x := by
  have hb := stockOwnFixedPoint_bounds hf.1.1
  have hzero : stockOwnPhi γh ζ γr η β x = 0 :=
    (stockOwnFixedPoint_iff_phi hb.1 hb.2).1 hf.1.1
  have h := stockOwnPhi_sub_phi_strength
    (γh := γh) (ζ := ζ) (γr := γr) (η := η) β' β x
  rw [hzero, sub_zero] at h
  exact h

/-- Below the strength of a middle fold, the residual at the old fold point is
strictly positive. -/
lemma stockOwnPhi_pos_of_strength_lt_of_stockOwnMiddleFold
    (hf : stockOwnMiddleFold γh ζ γr η β x) (hβ : β' < β) :
    0 < stockOwnPhi γh ζ γr η β' x := by
  rw [stockOwnPhi_eq_strength_sub_mul_delta_of_stockOwnMiddleFold hf]
  exact mul_pos_of_neg_of_neg (sub_neg.mpr hβ)
    (stockOwnDelta_neg_of_stockOwnMiddleFold hf)

/-- Above the strength of a middle fold, the residual at the old fold point is
strictly negative. -/
lemma stockOwnPhi_neg_of_strength_gt_of_stockOwnMiddleFold
    (hf : stockOwnMiddleFold γh ζ γr η β x) (hβ : β < β') :
    stockOwnPhi γh ζ γr η β' x < 0 := by
  rw [stockOwnPhi_eq_strength_sub_mul_delta_of_stockOwnMiddleFold hf]
  exact mul_neg_of_pos_of_neg (sub_pos.mpr hβ)
    (stockOwnDelta_neg_of_stockOwnMiddleFold hf)

/-- Crossing below a middle-fold strength makes the own-reference map lie
strictly below the diagonal at the old fold point. -/
lemma stockOwnNext_lt_of_strength_lt_of_stockOwnMiddleFold
    (hf : stockOwnMiddleFold γh ζ γr η β x) (hβ : β' < β) :
    stockOwnNext γh ζ γr η β' x < x := by
  have hb := stockOwnFixedPoint_bounds hf.1.1
  exact (stockOwnPhi_pos_iff_stockOwnNext_lt hb.1 hb.2).1
    (stockOwnPhi_pos_of_strength_lt_of_stockOwnMiddleFold hf hβ)

/-- Crossing above a middle-fold strength makes the own-reference map lie
strictly above the diagonal at the old fold point. -/
lemma lt_stockOwnNext_of_strength_gt_of_stockOwnMiddleFold
    (hf : stockOwnMiddleFold γh ζ γr η β x) (hβ : β < β') :
    x < stockOwnNext γh ζ γr η β' x := by
  have hb := stockOwnFixedPoint_bounds hf.1.1
  exact (stockOwnPhi_neg_iff_lt_stockOwnNext hb.1 hb.2).1
    (stockOwnPhi_neg_of_strength_gt_of_stockOwnMiddleFold hf hβ)

/-- The strict residual-sign reversal persists for every nearby state, uniformly
in the strength increment. -/
lemma eventually_stockOwnPhi_sub_phi_strength_sign_of_stockOwnMiddleFold
    (hγh : 0 ≤ γh) (hγr : 0 ≤ γr)
    (hf : stockOwnMiddleFold γh ζ γr η β x) :
    ∀ᶠ y in 𝓝 x, ∀ β' : ℝ,
      (β' < β → 0 < stockOwnPhi γh ζ γr η β' y -
        stockOwnPhi γh ζ γr η β y) ∧
      (β < β' → stockOwnPhi γh ζ γr η β' y -
        stockOwnPhi γh ζ γr η β y < 0) := by
  have hb := stockOwnFixedPoint_bounds hf.1.1
  have hd : stockOwnDelta γh ζ γr η x < 0 :=
    stockOwnDelta_neg_of_stockOwnMiddleFold hf
  have hcont : ContinuousAt (fun y => stockOwnDelta γh ζ γr η y) x :=
    continuousAt_stockOwnDelta_x hγh hγr hb.1 hb.2
  filter_upwards [hcont.eventually (Iio_mem_nhds hd)] with y hy β'
  constructor
  · intro hβ
    rw [stockOwnPhi_sub_phi_strength]
    exact mul_pos_of_neg_of_neg (sub_neg.mpr hβ) hy
  · intro hβ
    rw [stockOwnPhi_sub_phi_strength]
    exact mul_neg_of_pos_of_neg (sub_pos.mpr hβ) hy

end SafeAgents.StockChain.OwnFixedPoint.FoldResidual


namespace SafeAgents.StockChain.OwnFixedPoint.Contraction

open SafeAgents SafeAgents.Constrained SafeAgents.TwoRates SafeAgents.ProposalEval
open SafeAgents.StockChain.OwnFixedPoint
open SafeAgents.StockChain.OwnFixedPoint.NoDiscount
open SafeAgents.StockChain.OwnFixedPoint.Order
open Filter Set
open scoped Topology NNReal

variable {γh ζ γr η β x p : ℝ}

/-- The logistic normal form inverts the log-odds map on the open unit interval. -/
lemma stockLogistic_neg_log_one_sub_div {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    stockLogistic (-Real.log ((1 - x) / x)) = x := by
  unfold stockLogistic
  rw [neg_neg, Real.exp_log (div_pos (sub_pos.mpr hx1) hx0)]
  field_simp [hx0.ne']
  ring

/-- The one-step displacement is at most one quarter of the absolute
fixed-point residual. -/
lemma dist_stockOwnNext_le_abs_stockOwnPhi_quarter
    {β x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    dist x (stockOwnNext γh ζ γr η β x) ≤
      (1 / 4 : ℝ) * |stockOwnPhi γh ζ γr η β x| := by
  let d := stockOwnDelta γh ζ γr η x
  let r := Real.log ((1 - x) / x)
  have harg : -(β * d) - (-r) = -stockOwnPhi γh ζ γr η β x := by
    unfold stockOwnPhi
    dsimp [d, r]
    ring
  calc
    dist x (stockOwnNext γh ζ γr η β x) =
        |stockOwnNext γh ζ γr η β x - x| := by
      rw [Real.dist_eq, abs_sub_comm]
    _ = |stockLogistic (-(β * d)) - stockLogistic (-r)| := by
      rw [stockOwnNext_eq_logistic]
      dsimp [d, r]
      rw [stockLogistic_neg_log_one_sub_div hx0 hx1]
    _ ≤ (1 / 4 : ℝ) * |-(β * d) - (-r)| :=
      abs_stockLogistic_sub_le_quarter _ _
    _ = (1 / 4 : ℝ) * |stockOwnPhi γh ζ γr η β x| := by
      rw [harg, abs_neg]

/-- An a posteriori fixed-point error bound using the logarithmic residual
rather than the one-step displacement. -/
lemma dist_fixedPoint_le_abs_stockOwnPhi_div
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 ≤ γr)
    {β x p : ℝ} (hβ : 0 ≤ β)
    (hK : stockOwnContractionConstant γh ζ γr η β < 1)
    (hx : x ∈ Ioo (0 : ℝ) 1) (hp : p ∈ Icc (0 : ℝ) 1)
    (hfix : stockOwnFixedPoint γh ζ γr η β p) :
    dist x p ≤ |stockOwnPhi γh ζ γr η β x| /
      (4 * (1 - stockOwnContractionConstant γh ζ γr η β)) := by
  have hxunit : x ∈ Icc (0 : ℝ) 1 := ⟨hx.1.le, hx.2.le⟩
  have hbase : dist x p ≤ dist x (stockOwnNext γh ζ γr η β x) /
      (1 - stockOwnContractionConstant γh ζ γr η β) := by
    simpa using dist_stockOwnIterFrom_fixedPoint_le_step_div
      (γh := γh) (ζ := ζ) (γr := γr) (η := η) (β := β) (x₀ := x) (p := p)
      hγh hθ hγr hβ hK hxunit hp hfix 0
  have hres := dist_stockOwnNext_le_abs_stockOwnPhi_quarter
    (γh := γh) (ζ := ζ) (γr := γr) (η := η) (β := β) hx.1 hx.2
  have hden : 0 ≤ 1 - stockOwnContractionConstant γh ζ γr η β := by linarith
  calc
    dist x p ≤ dist x (stockOwnNext γh ζ γr η β x) /
        (1 - stockOwnContractionConstant γh ζ γr η β) := hbase
    _ ≤ ((1 / 4 : ℝ) * |stockOwnPhi γh ζ γr η β x|) /
        (1 - stockOwnContractionConstant γh ζ γr η β) :=
      div_le_div_of_nonneg_right hres hden
    _ = |stockOwnPhi γh ζ γr η β x| /
        (4 * (1 - stockOwnContractionConstant γh ζ γr η β)) := by
      have hpos : (0 : ℝ) < 1 - stockOwnContractionConstant γh ζ γr η β := by linarith
      have h1 : (4 : ℝ) * (1 - stockOwnContractionConstant γh ζ γr η β) ≠ 0 := by positivity
      field_simp [h1]

/-- A geometric arbitrary-start error bound driven by the initial logarithmic
residual.  This sharpens the corresponding one-step-residual estimate by the
logistic factor `1 / 4`. -/
lemma dist_stockOwnIterFrom_fixedPoint_le_pow_mul_abs_stockOwnPhi_div
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 ≤ γr)
    {β x₀ p : ℝ} (hβ : 0 ≤ β)
    (hK : stockOwnContractionConstant γh ζ γr η β < 1)
    (hx₀ : x₀ ∈ Ioo (0 : ℝ) 1) (hp : p ∈ Icc (0 : ℝ) 1)
    (hfix : stockOwnFixedPoint γh ζ γr η β p) (n : ℕ) :
    dist (stockOwnIterFrom γh ζ γr η β x₀ n) p ≤
      stockOwnContractionConstant γh ζ γr η β ^ n *
        (|stockOwnPhi γh ζ γr η β x₀| /
          (4 * (1 - stockOwnContractionConstant γh ζ γr η β))) := by
  have hxunit : x₀ ∈ Icc (0 : ℝ) 1 := ⟨hx₀.1.le, hx₀.2.le⟩
  have hbase := dist_stockOwnIterFrom_fixedPoint_le_pow_mul_initial_step_div
    (γh := γh) (ζ := ζ) (γr := γr) (η := η) (β := β) (x₀ := x₀) (p := p)
    hγh hθ hγr hβ hK hxunit hp hfix n
  have hres := dist_stockOwnNext_le_abs_stockOwnPhi_quarter
    (γh := γh) (ζ := ζ) (γr := γr) (η := η) (β := β) hx₀.1 hx₀.2
  have hden : 0 ≤ 1 - stockOwnContractionConstant γh ζ γr η β := by linarith
  have hK0 : 0 ≤ stockOwnContractionConstant γh ζ γr η β :=
    stockOwnContractionConstant_nonneg hγh hθ hγr hβ
  calc
    dist (stockOwnIterFrom γh ζ γr η β x₀ n) p ≤
        stockOwnContractionConstant γh ζ γr η β ^ n *
          (dist x₀ (stockOwnNext γh ζ γr η β x₀) /
            (1 - stockOwnContractionConstant γh ζ γr η β)) := hbase
    _ ≤ stockOwnContractionConstant γh ζ γr η β ^ n *
          (((1 / 4 : ℝ) * |stockOwnPhi γh ζ γr η β x₀|) /
            (1 - stockOwnContractionConstant γh ζ γr η β)) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hres hden) (pow_nonneg hK0 n)
    _ = stockOwnContractionConstant γh ζ γr η β ^ n *
        (|stockOwnPhi γh ζ γr η β x₀| /
          (4 * (1 - stockOwnContractionConstant γh ζ γr η β))) := by
      have hpos : (0 : ℝ) < 1 - stockOwnContractionConstant γh ζ γr η β := by linarith
      have h1 : (4 : ℝ) * (1 - stockOwnContractionConstant γh ζ γr η β) ≠ 0 := by positivity
      field_simp [h1]

end SafeAgents.StockChain.OwnFixedPoint.Contraction
