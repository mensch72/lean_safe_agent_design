import Trial.Power.WideMoveDirect

open scoped Topology
open Filter Set MeasureTheory

namespace SafeAgents.WideMoveM7.Outer

variable {H A Ar J S Y : Type} [MeasurableSpace Y]
  {W : WideModel H A Ar J S Y} [Fintype Ar] [Fintype H] [Fintype A]
  {m : MetricPar}

/-- The discounted stay length is nonnegative for positive discount and
nonnegative duration. -/
theorem stayExp_nonneg_of_pos {ω d : ℝ} (hω : 0 < ω) (hd : 0 ≤ d) :
    0 ≤ stayExp ω d :=
  div_nonneg (sub_nonneg.mpr (expFactor_le_one hω.le hd)) hω.le

/-- The present-stay integral is nonnegative for arbitrary, possibly
nonmeasurable, continuation values.  No integrability or measurability
 hypothesis is needed: mathlib's integral of a nonmeasurable function is zero. -/
theorem withStay_nonneg_of_fits (hW : W.Fits) (hωr : 0 < m.ωr)
    {low : ℝ} (hlow : 0 ≤ low) {u : S → ℝ} (hu : ∀ x, 0 ≤ u x)
    (b : Ar) (x : S) : 0 ≤ W.withStay m low u b x := by
  unfold WideModel.withStay
  apply integral_nonneg
  intro y
  exact mul_nonneg (hW.move_nonneg b x y)
    (add_nonneg
      (mul_nonneg (stayExp_nonneg_of_pos hωr (hW.dur_nonneg b x y)) hlow)
      (mul_nonneg (expFactor_pos _ _).le (hu _)))

/-- The lack of power is strictly positive for every model and every behaviour. -/
theorem wideLow_pos (m : MetricPar) (Vbar : H → S → ℝ) (x : S) :
    0 < W.wideLow m Vbar x :=
  Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _

/-- Long-term powerlessness is nonnegative for every behaviour, including a
nonmeasurable one.  The relation induction compares the defining rank recursion
with the zero recursion. -/
theorem wideVL_nonneg_of_fits (hW : W.Fits) (hωr : 0 < m.ωr)
    {Vbar : H → S → ℝ} {VLbar : S → ℝ} (hVL : ∀ x, 0 ≤ VLbar x) (x : S) :
    0 ≤ W.wideVL m Vbar VLbar x := by
  refine rankFix_rel (fun a _ : ℝ => 0 ≤ a) W.rank
    (F := W.lowStep m (W.wideLow m Vbar) VLbar)
    (F' := fun _ _ => 0) (bot := fun _ => 0) (bot' := fun _ => 0)
    (fun _ => le_rfl) ?_ x
  intro z v v' hv
  unfold WideModel.lowStep
  split_ifs with hz
  · exact hVL z
  · apply Finset.sum_nonneg
    intro b _
    exact mul_nonneg (hW.robot_nonneg z b)
      (withStay_nonneg_of_fits hW hωr (wideLow_pos m Vbar z).le hv b z)

/-- The exact argument of `levelL` in `wideQMove` is nonnegative for arbitrary
behaviours.  Thus the only possible boundary problem is at zero. -/
theorem wideQMove_arg_nonneg_of_fits (hW : W.Fits) (hωr : 0 < m.ωr)
    {Vbar : H → S → ℝ} {VLbar : S → ℝ} (hVL : ∀ x, 0 ≤ VLbar x)
    (b : Ar) (x : S) :
    0 ≤ W.withStay m (W.wideLow m Vbar x) (W.wideVL m Vbar VLbar) b x :=
  withStay_nonneg_of_fits hW hωr (wideLow_pos m Vbar x).le
    (wideVL_nonneg_of_fits hW hωr hVL) b x

end SafeAgents.WideMoveM7.Outer
