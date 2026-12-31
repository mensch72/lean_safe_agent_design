import Trial.Power.WideMoveMeasurable

/-!
# Scalar continuity of a one-step count

The general `WideRule.continuous_countAt` theorem assumes that all later numbers are
`Sound`.  For a fixed player and state, only measurability and boundedness of that
player's later count are used.  This file records that sharper scalar statement.
-/

namespace SafeAgents

open MeasureTheory Constrained WideGrid Set Filter
open WideOpen (probs)

namespace WideOpen

variable {H A Ar J S Y : Type} [MeasurableSpace Y] {O : WideOpen H A Ar J S Y}
  [Fintype Ar] [Fintype H] [Fintype A]

variable [TopologicalSpace J] [CompactSpace J]
  [TopologicalSpace S] [CompactSpace S] [MeasurableSpace S]
  [TopologicalSpace.PseudoMetrizableSpace S] [BorelSpace S]
  [PseudoMetricSpace Y] [CompactSpace Y] [BorelSpace Y]

/-- At a fixed state, a one-step player count is continuous in the present law when
just that player's later count is measurable and bounded.  No condition on the other
players or on the long-term counts is needed. -/
theorem continuous_countAt_of_measurable_bounded {m : MetricPar}
    {Vbar : H → S → ℝ} {u : Option H × S → ℝ} (hO : O.Ok) (hζ : 0 < m.ζ)
    (h : H) (hu : Measurable fun y => u (some h, y))
    (hM : ∃ M, ∀ y, |u (some h, y)| ≤ M) (x : S) :
    Continuous fun q : probs Ar =>
      O.countAt (O.densAt m) id Vbar q.1 h x u := by
  unfold WideOpen.countAt
  split_ifs with hx
  · exact continuous_const
  · have := hO.lands.steady.finite x
    obtain ⟨B, hB⟩ := WideOpen.exists_densAt_le (m := m) hO hζ h
    obtain ⟨M, hM⟩ := hM
    refine continuous_const.add (continuous_of_dominated
      (F := fun (q : probs Ar) z =>
        O.densAt m q.1 h x z * u (some h, O.next x z))
      (μ := O.vol x) (bound := fun _ => |B| * |M|)
      (fun q => ?_) (fun q => Eventually.of_forall fun z => ?_)
      (integrable_const _) (Eventually.of_forall fun z => ?_))
    · exact ((WideOpen.measurable_densAt hO hζ h q x).mul
        (hu.comp (hO.lands.next_meas x))).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul ((hB q x z).trans (le_abs_self B))
        ((hM _).trans (le_abs_self M)) (abs_nonneg _) (abs_nonneg _)
    · exact ((WideOpen.continuous_densAt (m := m) hO hζ h).comp
        (f := fun q : probs Ar => ((q, x), z)) (by fun_prop)).mul continuous_const

end WideOpen

end SafeAgents
