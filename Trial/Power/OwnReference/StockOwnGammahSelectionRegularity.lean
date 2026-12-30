import Trial.Power.OwnReference.StockOwnGammahBranchContinuity
import Trial.Power.OwnReference.StockOwnBranchContinuity

/-!
# Regularity of the extreme fixed-point selections in `γh`

Both extreme selections are nondecreasing in `γh`.  The closed fixed-point graph
gives left-continuity of the least selection and right-continuity of the greatest
selection without any uniqueness assumption (in `StockOwnGammahBranchContinuity`).
This file proves the complementary one-sided statements at a parameter with a
unique fixed point, and hence continuity of both selections there.  It also records
the exact jump/multiplicity criterion: a discontinuity on the side not already
controlled by monotonicity forces two distinct fixed points at the parameter itself.
-/

namespace SafeAgents.StockChain.OwnFixedPoint.GammahSelectionRegularity

open SafeAgents SafeAgents.Constrained SafeAgents.TwoRates SafeAgents.ProposalEval
open SafeAgents.StockChain.OwnFixedPoint
open SafeAgents.StockChain.OwnFixedPoint.Order
open SafeAgents.StockChain.OwnFixedPoint.ComparativeStatics
open SafeAgents.StockChain.OwnFixedPoint.GammahBranchContinuity
open SafeAgents.StockChain.OwnFixedPoint.ParameterBranchContinuity
open Set Filter Function
open scoped Topology

variable {ζ γr η β x : ℝ}

/-- At a uniqueness parameter, the least fixed point is also right-continuous
in `γh`. -/
theorem continuousWithinAt_stockOwnLeast_gammah_right_of_unique
    (hζ : 0 < ζ) (hη : 0 < η) (hγr : 0 ≤ γr) (hβ : 0 ≤ β)
    {b : ℝ} (hb : 0 < b)
    (hu : ∀ x y : ℝ, stockOwnFixedPoint b ζ γr η β x →
      stockOwnFixedPoint b ζ γr η β y → x = y) :
    ContinuousWithinAt (fun a => stockOwnLeast a ζ γr η β) (Ioi b) b := by
  have hbc : b < b + 1 := by linarith
  have hnonempty : (Ioo b (b + 1)).Nonempty := nonempty_Ioo.mpr hbc
  have hmono : MonotoneOn (fun a => stockOwnLeast a ζ γr η β) (Ioo b (b + 1)) := by
    intro a ha c _ hac
    exact stockOwnLeast_le_of_gammah_le (hb.trans ha.1) hac hζ
      (div_pos hη hζ) hγr hβ
  have hbdd : BddBelow ((fun a => stockOwnLeast a ζ γr η β) '' Ioo b (b + 1)) := by
    refine ⟨1 / 2, ?_⟩
    rintro z ⟨a, ha, rfl⟩
    exact (stockOwnLeast_mem (hb.trans ha.1) (div_pos hη hζ) hγr hβ).1
  have hlim : Tendsto (fun a => stockOwnLeast a ζ γr η β) (𝓝[>] b)
      (𝓝 (sInf ((fun a => stockOwnLeast a ζ γr η β) '' Ioo b (b + 1)))) :=
    MonotoneOn.tendsto_nhdsWithin_Ioo_right hnonempty hmono hbdd
  have hfix : ∀ᶠ a in 𝓝[>] b,
      stockOwnFixedPoint a ζ γr η β (stockOwnLeast a ζ γr η β) := by
    filter_upwards [Ioo_mem_nhdsGT hbc] with a ha
    exact stockOwnLeast_fixedPoint (hb.trans ha.1) (div_pos hη hζ) hγr hβ
  have hb_tendsto : Tendsto (fun a : ℝ => a) (𝓝[>] b) (𝓝 b) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hfixlim : stockOwnFixedPoint b ζ γr η β
      (sInf ((fun a => stockOwnLeast a ζ γr η β) '' Ioo b (b + 1))) :=
    stockOwnFixedPoint_of_tendsto_gammah hζ hη hγr hb hb_tendsto hlim hfix
  have heq : sInf ((fun a => stockOwnLeast a ζ γr η β) '' Ioo b (b + 1)) =
      stockOwnLeast b ζ γr η β :=
    hu _ _ hfixlim (stockOwnLeast_fixedPoint hb (div_pos hη hζ) hγr hβ)
  rwa [heq] at hlim

/-- At a uniqueness parameter, the greatest fixed point is also left-continuous
in `γh`. -/
theorem continuousWithinAt_stockOwnGreatest_gammah_left_of_unique
    (hζ : 0 < ζ) (hη : 0 < η) (hγr : 0 ≤ γr) (hβ : 0 ≤ β)
    {b : ℝ} (hb : 0 < b)
    (hu : ∀ x y : ℝ, stockOwnFixedPoint b ζ γr η β x →
      stockOwnFixedPoint b ζ γr η β y → x = y) :
    ContinuousWithinAt (fun a => stockOwnGreatest a ζ γr η β) (Iio b) b := by
  have hnonempty : (Ioo (0 : ℝ) b).Nonempty := nonempty_Ioo.mpr hb
  have hmono : MonotoneOn (fun a => stockOwnGreatest a ζ γr η β) (Ioo 0 b) := by
    intro a ha c _ hac
    exact stockOwnGreatest_le_of_gammah_le ha.1 hac hζ (div_pos hη hζ) hγr hβ
  have hbdd : BddAbove ((fun a => stockOwnGreatest a ζ γr η β) '' Ioo 0 b) := by
    refine ⟨1, ?_⟩
    rintro z ⟨a, ha, rfl⟩
    exact (stockOwnGreatest_mem ha.1 (div_pos hη hζ) hγr hβ).2
  have hlim : Tendsto (fun a => stockOwnGreatest a ζ γr η β) (𝓝[<] b)
      (𝓝 (sSup ((fun a => stockOwnGreatest a ζ γr η β) '' Ioo 0 b))) :=
    MonotoneOn.tendsto_nhdsWithin_Ioo_left hnonempty hmono hbdd
  have hfix : ∀ᶠ a in 𝓝[<] b,
      stockOwnFixedPoint a ζ γr η β (stockOwnGreatest a ζ γr η β) := by
    filter_upwards [Ioo_mem_nhdsLT hb] with a ha
    exact stockOwnGreatest_fixedPoint ha.1 (div_pos hη hζ) hγr hβ
  have hb_tendsto : Tendsto (fun a : ℝ => a) (𝓝[<] b) (𝓝 b) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hfixlim : stockOwnFixedPoint b ζ γr η β
      (sSup ((fun a => stockOwnGreatest a ζ γr η β) '' Ioo 0 b)) :=
    stockOwnFixedPoint_of_tendsto_gammah hζ hη hγr hb hb_tendsto hlim hfix
  have heq : sSup ((fun a => stockOwnGreatest a ζ γr η β) '' Ioo 0 b) =
      stockOwnGreatest b ζ γr η β :=
    hu _ _ hfixlim (stockOwnGreatest_fixedPoint hb (div_pos hη hζ) hγr hβ)
  rwa [heq] at hlim

/-- The least extreme selection is continuous at every positive `γh` whose
fixed point is unique. -/
theorem continuousAt_stockOwnLeast_gammah_of_unique
    (hζ : 0 < ζ) (hη : 0 < η) (hγr : 0 ≤ γr) (hβ : 0 ≤ β)
    {b : ℝ} (hb : 0 < b)
    (hu : ∀ x y : ℝ, stockOwnFixedPoint b ζ γr η β x →
      stockOwnFixedPoint b ζ γr η β y → x = y) :
    ContinuousAt (fun a => stockOwnLeast a ζ γr η β) b :=
  continuousAt_iff_continuous_left'_right'.2
    ⟨continuousWithinAt_stockOwnLeast_gammah_left hζ hη hγr hβ hb,
      continuousWithinAt_stockOwnLeast_gammah_right_of_unique hζ hη hγr hβ hb hu⟩

/-- The greatest extreme selection is continuous at every positive `γh` whose
fixed point is unique. -/
theorem continuousAt_stockOwnGreatest_gammah_of_unique
    (hζ : 0 < ζ) (hη : 0 < η) (hγr : 0 ≤ γr) (hβ : 0 ≤ β)
    {b : ℝ} (hb : 0 < b)
    (hu : ∀ x y : ℝ, stockOwnFixedPoint b ζ γr η β x →
      stockOwnFixedPoint b ζ γr η β y → x = y) :
    ContinuousAt (fun a => stockOwnGreatest a ζ γr η β) b :=
  continuousAt_iff_continuous_left'_right'.2
    ⟨continuousWithinAt_stockOwnGreatest_gammah_left_of_unique hζ hη hγr hβ hb hu,
      continuousWithinAt_stockOwnGreatest_gammah_right hζ hη hγr hβ hb⟩

/-- On the physical parameter half-line, uniqueness gives continuity of the
least selection, restricted to that half-line. -/
theorem continuousWithinAt_stockOwnLeast_gammah_of_unique
    (hζ : 0 < ζ) (hη : 0 < η) (hγr : 0 ≤ γr) (hβ : 0 ≤ β)
    {b : ℝ} (hb : 0 < b)
    (hu : ∀ x y : ℝ, stockOwnFixedPoint b ζ γr η β x →
      stockOwnFixedPoint b ζ γr η β y → x = y) :
    ContinuousWithinAt (fun a => stockOwnLeast a ζ γr η β) (Ioi 0) b :=
  (continuousAt_stockOwnLeast_gammah_of_unique hζ hη hγr hβ hb hu).continuousWithinAt

/-- On the physical parameter half-line, uniqueness gives continuity of the
greatest selection, restricted to that half-line. -/
theorem continuousWithinAt_stockOwnGreatest_gammah_of_unique
    (hζ : 0 < ζ) (hη : 0 < η) (hγr : 0 ≤ γr) (hβ : 0 ≤ β)
    {b : ℝ} (hb : 0 < b)
    (hu : ∀ x y : ℝ, stockOwnFixedPoint b ζ γr η β x →
      stockOwnFixedPoint b ζ γr η β y → x = y) :
    ContinuousWithinAt (fun a => stockOwnGreatest a ζ γr η β) (Ioi 0) b :=
  (continuousAt_stockOwnGreatest_gammah_of_unique hζ hη hγr hβ hb hu).continuousWithinAt

/-- Failure of right-continuity of the least `γh`-branch forces two fixed points
at the parameter itself. -/
theorem exists_two_fixedPoints_of_not_continuousWithinAt_stockOwnLeast_gammah_right
    (hζ : 0 < ζ) (hη : 0 < η) (hγr : 0 ≤ γr) (hβ : 0 ≤ β)
    {b : ℝ} (hb : 0 < b)
    (hcont : ¬ ContinuousWithinAt (fun a => stockOwnLeast a ζ γr η β) (Ioi b) b) :
    ∃ x y : ℝ, x < y ∧ stockOwnFixedPoint b ζ γr η β x ∧
      stockOwnFixedPoint b ζ γr η β y := by
  apply exists_two_fixedPoints_of_not_unique
  intro hu
  exact hcont (continuousWithinAt_stockOwnLeast_gammah_right_of_unique
    hζ hη hγr hβ hb hu)

/-- Failure of left-continuity of the greatest `γh`-branch forces two fixed
points at the parameter itself. -/
theorem exists_two_fixedPoints_of_not_continuousWithinAt_stockOwnGreatest_gammah_left
    (hζ : 0 < ζ) (hη : 0 < η) (hγr : 0 ≤ γr) (hβ : 0 ≤ β)
    {b : ℝ} (hb : 0 < b)
    (hcont : ¬ ContinuousWithinAt (fun a => stockOwnGreatest a ζ γr η β) (Iio b) b) :
    ∃ x y : ℝ, x < y ∧ stockOwnFixedPoint b ζ γr η β x ∧
      stockOwnFixedPoint b ζ γr η β y := by
  apply exists_two_fixedPoints_of_not_unique
  intro hu
  exact hcont (continuousWithinAt_stockOwnGreatest_gammah_left_of_unique
    hζ hη hγr hβ hb hu)

/-- Any ordinary discontinuity of the least `γh`-branch forces multiplicity. -/
theorem exists_two_fixedPoints_of_not_continuousAt_stockOwnLeast_gammah
    (hζ : 0 < ζ) (hη : 0 < η) (hγr : 0 ≤ γr) (hβ : 0 ≤ β)
    {b : ℝ} (hb : 0 < b)
    (hcont : ¬ ContinuousAt (fun a => stockOwnLeast a ζ γr η β) b) :
    ∃ x y : ℝ, x < y ∧ stockOwnFixedPoint b ζ γr η β x ∧
      stockOwnFixedPoint b ζ γr η β y := by
  apply exists_two_fixedPoints_of_not_unique
  intro hu
  exact hcont (continuousAt_stockOwnLeast_gammah_of_unique hζ hη hγr hβ hb hu)

/-- Any ordinary discontinuity of the greatest `γh`-branch forces multiplicity. -/
theorem exists_two_fixedPoints_of_not_continuousAt_stockOwnGreatest_gammah
    (hζ : 0 < ζ) (hη : 0 < η) (hγr : 0 ≤ γr) (hβ : 0 ≤ β)
    {b : ℝ} (hb : 0 < b)
    (hcont : ¬ ContinuousAt (fun a => stockOwnGreatest a ζ γr η β) b) :
    ∃ x y : ℝ, x < y ∧ stockOwnFixedPoint b ζ γr η β x ∧
      stockOwnFixedPoint b ζ γr η β y := by
  apply exists_two_fixedPoints_of_not_unique
  intro hu
  exact hcont (continuousAt_stockOwnGreatest_gammah_of_unique hζ hη hγr hβ hb hu)

/-- If every positive `γh`-fibre has a unique fixed point, the least selection
is continuous on the whole physical parameter half-line. -/
theorem continuousOn_stockOwnLeast_gammah_of_forall_unique
    (hζ : 0 < ζ) (hη : 0 < η) (hγr : 0 ≤ γr) (hβ : 0 ≤ β)
    (hu : ∀ b ∈ Ioi (0 : ℝ), ∀ x y : ℝ,
      stockOwnFixedPoint b ζ γr η β x →
      stockOwnFixedPoint b ζ γr η β y → x = y) :
    ContinuousOn (fun a => stockOwnLeast a ζ γr η β) (Ioi 0) := by
  intro b hb
  exact (continuousAt_stockOwnLeast_gammah_of_unique hζ hη hγr hβ hb (hu b hb)).continuousWithinAt

/-- If every positive `γh`-fibre has a unique fixed point, the greatest selection
is continuous on the whole physical parameter half-line. -/
theorem continuousOn_stockOwnGreatest_gammah_of_forall_unique
    (hζ : 0 < ζ) (hη : 0 < η) (hγr : 0 ≤ γr) (hβ : 0 ≤ β)
    (hu : ∀ b ∈ Ioi (0 : ℝ), ∀ x y : ℝ,
      stockOwnFixedPoint b ζ γr η β x →
      stockOwnFixedPoint b ζ γr η β y → x = y) :
    ContinuousOn (fun a => stockOwnGreatest a ζ γr η β) (Ioi 0) := by
  intro b hb
  exact (continuousAt_stockOwnGreatest_gammah_of_unique hζ hη hγr hβ hb (hu b hb)).continuousWithinAt

/-- Fibre-wise uniqueness on the positive half-line yields a continuous
fixed-point selection there; no contraction or small-strength bound is needed. -/
theorem exists_continuousOn_stockOwnFixedPointSelection_gammah
    (hζ : 0 < ζ) (hη : 0 < η) (hγr : 0 ≤ γr) (hβ : 0 ≤ β)
    (hu : ∀ b ∈ Ioi (0 : ℝ), ∀ x y : ℝ,
      stockOwnFixedPoint b ζ γr η β x →
      stockOwnFixedPoint b ζ γr η β y → x = y) :
    ∃ f : ℝ → ℝ, ContinuousOn f (Ioi 0) ∧
      (∀ b ∈ Ioi (0 : ℝ), stockOwnFixedPoint b ζ γr η β (f b)) ∧
      ∀ b ∈ Ioi (0 : ℝ), ∀ x : ℝ,
        stockOwnFixedPoint b ζ γr η β x → x = f b := by
  refine ⟨fun b => stockOwnLeast b ζ γr η β,
    continuousOn_stockOwnLeast_gammah_of_forall_unique hζ hη hγr hβ hu, ?_, ?_⟩
  · intro b hb
    exact stockOwnLeast_fixedPoint hb (div_pos hη hζ) hγr hβ
  · intro b hb x hx
    exact hu b hb x _ hx (stockOwnLeast_fixedPoint hb (div_pos hη hζ) hγr hβ)

end SafeAgents.StockChain.OwnFixedPoint.GammahSelectionRegularity
