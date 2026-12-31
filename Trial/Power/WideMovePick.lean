import Trial.Power.WideMoveBridge
import Trial.Power.WideMoveContinuity

/-!
# Local continuity for the picked stay-inclusive Move rule

The generic `WideRule.Ok` asks for continuity of the score on all real inputs.  The Move score
contains `levelL`, so that global condition is unavailable.  This file uses a score-zero copy for
all arguments that concern numbers rather than the score, and proves the own-law continuity only
on the sound domain where its logarithm has a positive lower bound.
-/

namespace SafeAgents.WideMovePick

open MeasureTheory Constrained WideGrid Set Filter
open SafeAgents WideRule WideOpen WideMoveBridge

variable {H A Ar J S Y : Type} [MeasurableSpace Y]

/-- The bridge rule with zero score.  Its numbers, means, values and present steps are definitionally
the same as those of `WideMoveBridge.rule`; only the own-law score changes. -/
noncomputable def baseRule (O : WideOpen H A Ar J S Y) (m : MetricPar) [Fintype Ar] :
    WideRule H A Ar J S Y Empty Unit (Bool × Ar) :=
  { rule O m with score := fun _ _ _ _ => 0 }

section Topology

variable [TopologicalSpace J] [TopologicalSpace S] [CompactSpace S] [MeasurableSpace S]
  [BorelSpace S] [TopologicalSpace Y] [Fintype Ar]

/-- The score-zero copy satisfies all the global rule conditions. -/
theorem baseRule_ok {O : WideOpen H A Ar J S Y} (hO : O.Ok) (m : MetricPar) :
    (baseRule O m).Ok := by
  refine ⟨hO, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · constructor
    · intro e
      exact Empty.elim e
    · intro i x hx z hz
      exact hO.move_rank i.2 x hx z hz
  · intro e
    exact Empty.elim e
  · intro e
    exact Empty.elim e
  · intro e
    exact Empty.elim e
  · intro d
    exact Tame.of_continuous continuous_const _
  · intro i
    exact hO.move_cont i.2
  · rintro ⟨(_ | _), b⟩
    · exact (continuous_stayExp m.ωr).comp (hO.dur_cont b)
    · exact (continuous_expFactor m.ωr).comp (hO.dur_cont b)
  · rintro ⟨(_ | _), b⟩
    · exact continuous_const
    · exact (Real.continuous_const_rpow two_ne_zero).comp
        (continuous_const.mul (continuous_apply (Sum.inl none : Option H ⊕ Empty))).neg
  · intro e
    exact Empty.elim e
  · intro b
    exact continuous_const

end Topology

section Own

variable [TopologicalSpace J] [TopologicalSpace S] [MeasurableSpace S] [BorelSpace S]
  [TopologicalSpace Y] [Fintype H] [Nonempty H]

/-- Aggregation of already-computed player levels is continuous on the whole level space. -/
theorem continuous_levelP_levels (O : WideOpen H A Ar J S Y) (hO : O.Ok) (m : MetricPar) :
    Continuous fun w : Option H ⊕ Empty → ℝ =>
      levelP m.ξ O.humans (fun h => w (.inl (some h))) := by
  unfold levelP
  refine continuous_const.mul (Continuous.logb ?_ ?_)
  · refine continuous_finsetSum _ fun h _ => continuous_const.mul ?_
    exact (Real.continuous_const_rpow two_ne_zero).comp
      (continuous_const.mul (continuous_apply (Sum.inl (some h) : Option H ⊕ Empty))).neg
  · intro w
    exact (Finset.sum_pos (fun h _ => mul_pos (hO.humans_pos h)
      (Real.rpow_pos_of_pos two_pos _)) Finset.univ_nonempty).ne'

/-- The own field is continuous in the state and all present levels. -/
theorem continuous_own_pair (O : WideOpen H A Ar J S Y)
    (hO : O.Ok) (m : MetricPar) :
    Continuous fun p : S × (Option H ⊕ Empty → ℝ) => (own O m).own p.1 p.2 () := by
  have hP : Continuous fun p : S × (Option H ⊕ Empty → ℝ) =>
      levelP m.ξ O.humans (fun h => p.2 (Sum.inl (some h))) :=
    (continuous_levelP_levels O hO m).comp continuous_snd
  exact (Real.continuous_const_rpow two_ne_zero).comp (continuous_const.mul hP).neg

/-- The own record satisfies the generic conditions; no positivity restriction on the input levels
is needed because `levelP` already aggregates their exponentials. -/
theorem own_ok (O : WideOpen H A Ar J S Y)
    (hO : O.Ok) (m : MetricPar) : (own O m).Ok := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro d
    rcases d with ⟨⟩
    exact (continuous_own_pair O hO m).measurable
  · intro x d
    rcases d with ⟨⟩
    have h1 : Continuous fun w : Option H ⊕ Empty → ℝ => (x, w) :=
      continuous_const.prodMk continuous_id
    have h2 : Continuous fun p : S × (Option H ⊕ Empty → ℝ) => (own O m).own p.1 p.2 () :=
      continuous_own_pair O hO m
    exact Continuous.comp (f := fun w : Option H ⊕ Empty → ℝ => (x, w)) h2 h1
  · intro c hc
    simp only [WideMoveBridge.own, List.mem_singleton] at hc
    subst c
    exact continuous_levelP_levels O hO m
  · intro x w w' h
    have hc : levelP m.ξ O.humans (fun h => w (Sum.inl (some h))) =
        levelP m.ξ O.humans (fun h => w' (Sum.inl (some h))) :=
      h (fun w => levelP m.ξ O.humans (fun h => w (Sum.inl (some h))))
        (List.mem_singleton.2 rfl)
    funext d
    rcases d with ⟨⟩
    exact congrArg (fun P : ℝ => (2 : ℝ) ^ (-(m.η * P))) hc

end Own

end SafeAgents.WideMovePick
