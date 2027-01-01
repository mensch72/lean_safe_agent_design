import Trial.Power.WideMoveLevelLCriteria
import Trial.Power.WideMoveMeasurable

/-!
# The zero boundary of the stay-inclusive action value

`wideQMove` is `levelL` of a scalar `withStay` argument.  This module separates
continuity of that argument from the logarithmic boundary: away from zero the
former suffices, while at zero continuity is equivalent to the argument being
locally zero.  It also proves that zero stay weight makes a one-state update
irrelevant, and gives an existence theorem combining these two cases.
-/

namespace SafeAgents.WideOpen.MoveBoundary

open MeasureTheory Constrained Set Filter
open scoped Topology

variable {H A Ar J S Y : Type} [MeasurableSpace Y]
  [Fintype Ar] [Fintype H] [Fintype A]

/-- The scalar argument of `levelL` in the stay-inclusive action value. -/
noncomputable def moveArg (O : WideOpen H A Ar J S Y) (m : MetricPar)
    (Vbar : H → S → ℝ) (VLbar : S → ℝ) (φ : S → Ar → ℝ) (x : S) (b : Ar) : ℝ :=
  (O.under φ).withStay m ((O.under φ).wideLow m Vbar x)
    ((O.under φ).wideVL m Vbar VLbar) b x

variable {O : WideOpen H A Ar J S Y} {m : MetricPar}
  {Vbar : H → S → ℝ} {VLbar : S → ℝ}

/-- The action value is definitionally the level of `moveArg`. -/
theorem wideQMove_eq_levelL_moveArg (φ : S → Ar → ℝ) (x : S) (b : Ar) :
    (O.under φ).wideQMove m Vbar VLbar x b =
      levelL m.η (moveArg O m Vbar VLbar φ x b) := by
  rfl

/-- Exact continuity criterion at the logarithmic boundary.  Once the scalar
argument is continuous, `wideQMove` is continuous precisely when every zero of
the argument is locally zero on the law domain. -/
theorem continuousOn_wideQMove_update_iff [DecidableEq S]
    {p : S → Ar → ℝ} {x : S} {b : Ar} {s : Set (Ar → ℝ)} (hη : m.η ≠ 0)
    (harg : ContinuousOn
      (fun q => moveArg O m Vbar VLbar (Function.update p x q) x b) s) :
    ContinuousOn (fun q => (O.under (Function.update p x q)).wideQMove m Vbar VLbar x b) s ↔
      ∀ q ∈ s, moveArg O m Vbar VLbar (Function.update p x q) x b = 0 →
        (fun r => moveArg O m Vbar VLbar (Function.update p x r) x b) =ᶠ[𝓝[s] q]
          fun _ => 0 := by
  change ContinuousOn (fun q => levelL m.η
    (moveArg O m Vbar VLbar (Function.update p x q) x b)) s ↔ _
  exact WideMoveM7.Outer.continuousOn_levelL_comp_iff hη harg

/-- Strict positivity of the scalar argument discharges the logarithmic
boundary, without any assumption that `η` is nonzero. -/
theorem continuousOn_wideQMove_update_of_pos [DecidableEq S]
    {p : S → Ar → ℝ} {x : S} {b : Ar} {s : Set (Ar → ℝ)}
    (harg : ContinuousOn
      (fun q => moveArg O m Vbar VLbar (Function.update p x q) x b) s)
    (hpos : ∀ q ∈ s, 0 < moveArg O m Vbar VLbar (Function.update p x q) x b) :
    ContinuousOn (fun q => (O.under (Function.update p x q)).wideQMove m Vbar VLbar x b) s := by
  change ContinuousOn (fun q => levelL m.η
    (moveArg O m Vbar VLbar (Function.update p x q) x b)) s
  apply WideMoveM7.Outer.continuousOn_levelL_comp_of_zero_eventually m.η harg
  intro q hq hzero
  exact ((ne_of_gt (hpos q hq)) hzero).elim

/-- A scalar argument constant on the law domain gives a continuous action
value, including when its constant value is zero. -/
theorem continuousOn_wideQMove_update_of_const [DecidableEq S]
    {p : S → Ar → ℝ} {x : S} {b : Ar} {s : Set (Ar → ℝ)} {c : ℝ}
    (harg : ∀ q ∈ s, moveArg O m Vbar VLbar (Function.update p x q) x b = c) :
    ContinuousOn (fun q => (O.under (Function.update p x q)).wideQMove m Vbar VLbar x b) s := by
  change ContinuousOn (fun q => levelL m.η
    (moveArg O m Vbar VLbar (Function.update p x q) x b)) s
  apply continuousOn_const.congr
  intro q hq
  exact congrArg (levelL m.η) (harg q hq)

/-- If the stay weight vanishes at every landing, a one-state law update does
not change the action value.  Later values agree by rank, and off the lower
ranks the move density vanishes. -/
theorem wideQMove_update_eq_of_stayExp_eq_zero [DecidableEq S]
    (hO : O.Fits) (hζ : 0 < m.ζ) {p : S → Ar → ℝ} (hp : IsBehaviour p)
    {x : S} {q : Ar → ℝ} (hq : q ∈ lawsOn (Finset.univ.toList : List Ar))
    (hx : x ∉ O.terminal) {b : Ar}
    (hstay : ∀ z, stayExp m.ωr (O.dur b x z) = 0) :
    (O.under (Function.update p x q)).wideQMove m Vbar VLbar x b =
      (O.under p).wideQMove m Vbar VLbar x b := by
  classical
  have hp' : IsBehaviour (Function.update p x q) := isBehaviour_update_of_lawsOn hp hq
  unfold WideModel.wideQMove
  apply congrArg (levelL m.η)
  unfold WideModel.withStay
  apply integral_congr_ae
  filter_upwards [] with z
  change O.move b x z * (stayExp m.ωr (O.dur b x z) *
      (O.under (Function.update p x q)).wideLow m Vbar x +
        expFactor m.ωr (O.dur b x z) *
          (O.under (Function.update p x q)).wideVL m Vbar VLbar (O.next x z)) =
    O.move b x z * (stayExp m.ωr (O.dur b x z) * (O.under p).wideLow m Vbar x +
      expFactor m.ωr (O.dur b x z) * (O.under p).wideVL m Vbar VLbar (O.next x z))
  by_cases hz : O.rank (O.next x z) < O.rank x
  · rw [wideVL_update_eq_of_rank_lt hO hζ hp hq hz, hstay z]
    ring
  · have hmove : O.move b x z = 0 :=
      (hO (Function.update p x q) hp').move_rank b x hx z (Nat.le_of_not_gt hz)
    simp [hmove]

/-- Zero stay weight gives the exact one-state continuity hypothesis for free,
even when the present count itself is not continuous. -/
theorem continuousOn_wideQMove_update_of_stayExp_eq_zero [DecidableEq S]
    (hO : O.Fits) (hζ : 0 < m.ζ) {p : S → Ar → ℝ} (hp : IsBehaviour p)
    {x : S} (hx : x ∉ O.terminal) {b : Ar}
    (hstay : ∀ z, stayExp m.ωr (O.dur b x z) = 0) :
    ContinuousOn (fun q => (O.under (Function.update p x q)).wideQMove m Vbar VLbar x b)
      (lawsOn (Finset.univ.toList : List Ar)) := by
  have hconst : ContinuousOn
      (fun _ : Ar → ℝ => (O.under p).wideQMove m Vbar VLbar x b)
      (lawsOn (Finset.univ.toList : List Ar)) := continuousOn_const
  refine hconst.congr ?_
  intro q hq
  exact wideQMove_update_eq_of_stayExp_eq_zero hO hζ hp hq hx hstay

/-- Existence for the present-stay rule when each one-state action value either
has zero stay weight or has a continuous, strictly positive scalar argument.
The first case needs no analytic continuity; the second avoids the only
logarithmic boundary of `levelL`. -/
theorem exists_followsMove_of_stayExp_eq_zero_or_arg_pos [DecidableEq S] [Nonempty Ar]
    (hO : O.Fits) (hζ : 0 < m.ζ)
    (hcases : ∀ p : S → Ar → ℝ, IsBehaviour p → ∀ x ∉ O.terminal, ∀ b : Ar,
      (∀ z, stayExp m.ωr (O.dur b x z) = 0) ∨
        (ContinuousOn (fun q => moveArg O m Vbar VLbar (Function.update p x q) x b)
            (lawsOn (Finset.univ.toList : List Ar)) ∧
          ∀ q ∈ lawsOn (Finset.univ.toList : List Ar),
            0 < moveArg O m Vbar VLbar (Function.update p x q) x b)) :
    ∃ φ, O.FollowsMove m Vbar VLbar φ := by
  apply O.exists_followsMove_of_continuous hO hζ
  intro p hp x hx b
  rcases hcases p hp x hx b with hzero | ⟨harg, hpos⟩
  · exact continuousOn_wideQMove_update_of_stayExp_eq_zero hO hζ hp hx hzero
  · exact continuousOn_wideQMove_update_of_pos harg hpos

end SafeAgents.WideOpen.MoveBoundary
