import Trial.Power.WideMoveStruct

/-!
# The present-stay Move rule at zero robot discount rate

When `m.ωr = 0`, every duration has discount factor one and zero stay weight.
Consequently `wideQMove` and `widePiMove` reduce to their ordinary counterparts
without any assumption on the durations.  The existing continuum existence theorem
therefore also solves this degenerate present-stay case.
-/

namespace SafeAgents.WideOpen.DurationZero

open MeasureTheory

variable {H A Ar J S Y : Type} [MeasurableSpace Y]

/-- At zero robot discount rate, the present-stay action value is the ordinary
action value for arbitrary durations. -/
theorem wideQMove_eq_wideQ_of_omegaR_eq_zero
    (W : WideModel H A Ar J S Y) [Fintype H] [Fintype A] [Fintype Ar]
    {m : MetricPar} (hω : m.ωr = 0)
    (Vbar : H → S → ℝ) (VLbar : S → ℝ) (x : S) (b : Ar) :
    W.wideQMove m Vbar VLbar x b = W.wideQ m Vbar VLbar x b := by
  simp [WideModel.wideQMove, WideModel.wideQ, WideModel.withStay,
    WideModel.after, stayExp, expFactor, hω]

/-- At zero robot discount rate, the present-stay soft rule is the ordinary soft
rule for arbitrary durations. -/
theorem widePiMove_eq_widePi_of_omegaR_eq_zero
    (W : WideModel H A Ar J S Y) [Fintype H] [Fintype A] [Fintype Ar]
    {m : MetricPar} (hω : m.ωr = 0)
    (Vbar : H → S → ℝ) (VLbar : S → ℝ) (x : S) (b : Ar) :
    W.widePiMove m Vbar VLbar x b = W.widePi m Vbar VLbar x b := by
  unfold WideModel.widePiMove WideModel.widePi
  have hQ : W.wideQMove m Vbar VLbar x = W.wideQ m Vbar VLbar x :=
    funext fun c => wideQMove_eq_wideQ_of_omegaR_eq_zero W hω Vbar VLbar x c
  rw [hQ]

variable (O : WideOpen H A Ar J S Y) [Fintype Ar] [Fintype H] [Fintype A]

/-- At zero robot discount rate, following the present-stay Move rule is exactly
following the ordinary rule, with no restriction on durations. -/
theorem followsMove_iff_follows_of_omegaR_eq_zero {φ : S → Ar → ℝ}
    {m : MetricPar} (hω : m.ωr = 0)
    (Vbar : H → S → ℝ) (VLbar : S → ℝ) :
    O.FollowsMove m Vbar VLbar φ ↔ O.Follows m Vbar VLbar φ := by
  have hπ := widePiMove_eq_widePi_of_omegaR_eq_zero (O.under φ) hω Vbar VLbar
  simp only [WideOpen.FollowsMove, WideOpen.Follows, hπ]

/-- The ordinary continuum existence theorem gives a present-stay Move behaviour
at zero robot discount rate, for arbitrary durations. -/
theorem exists_followsMove_of_omegaR_eq_zero [Nonempty Ar]
    {m : MetricPar} (hO : O.Fits) (hζ : 0 < m.ζ) (hω : m.ωr = 0)
    (Vbar : H → S → ℝ) (VLbar : S → ℝ) :
    ∃ φ, O.FollowsMove m Vbar VLbar φ := by
  obtain ⟨φ, hφ⟩ := O.exists_follows hO hζ Vbar VLbar
  exact ⟨φ, (followsMove_iff_follows_of_omegaR_eq_zero O hω Vbar VLbar).2 hφ⟩

end SafeAgents.WideOpen.DurationZero
