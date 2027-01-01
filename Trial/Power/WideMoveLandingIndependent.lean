import Trial.Power.WideMoveBoundary

/-!
# The present-stay rule with landing-independent transitions

If `O.next x` does not depend on the landing, every continuation occurring in a
one-state update is constant in the integration variable.  This gives continuity
for an arbitrary behaviour, without measurability of the behaviour or of its
derived numbers.
-/

namespace SafeAgents.WideOpen.LandingIndependent

open MeasureTheory Constrained WideGrid Set Filter
open WideRule

variable {H A Ar J S Y : Type} [MeasurableSpace Y]
  {O : WideOpen H A Ar J S Y} [Fintype Ar] [Fintype H] [Fintype A]

variable [TopologicalSpace J] [CompactSpace J]
  [TopologicalSpace S] [CompactSpace S] [MeasurableSpace S]
  [TopologicalSpace.PseudoMetrizableSpace S] [BorelSpace S]
  [PseudoMetricSpace Y] [CompactSpace Y] [BorelSpace Y]

/-- A one-step count is continuous when its continuation is constant along all
landings from the fixed state.  The continuation itself need not be measurable. -/
theorem continuous_countAt_of_next_const {m : MetricPar} {Vbar : H → S → ℝ}
    {u : Option H × S → ℝ} (hO : O.Ok) (hζ : 0 < m.ζ) (h : H) (x : S)
    (hnext : ∀ z z' : Y, O.next x z = O.next x z') :
    Continuous fun q : probs Ar => O.countAt (O.densAt m) id Vbar q.1 h x u := by
  classical
  unfold WideOpen.countAt
  split_ifs with hx
  · exact continuous_const
  · have hfin := hO.lands.steady.finite x
    obtain ⟨B, hB⟩ := WideOpen.exists_densAt_le (m := m) hO hζ h
    cases isEmpty_or_nonempty Y with
    | inl hY =>
        haveI := hY
        simp [MeasureTheory.integral_of_isEmpty]
        exact continuous_const
    | inr hY =>
        letI := hY
        let z₀ : Y := Classical.choice hY
        let c : ℝ := u (some h, O.next x z₀)
        have hc : ∀ z, u (some h, O.next x z) = c := fun z => by
          rw [hnext z z₀]
        simp_rw [hc]
        refine continuous_const.add (continuous_of_dominated
          (F := fun (q : probs Ar) z => O.densAt m q.1 h x z * c)
          (μ := O.vol x) (bound := fun _ => |B| * |c|)
          (fun q => ?_) (fun q => Eventually.of_forall fun z => ?_)
          (integrable_const _) (Eventually.of_forall fun z => ?_))
        · exact (WideOpen.measurable_densAt hO hζ h q x).mul measurable_const |>.aestronglyMeasurable
        · rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul ((hB q x z).trans (le_abs_self B)) le_rfl
            (abs_nonneg _) (abs_nonneg _)
        · exact ((WideOpen.continuous_densAt (m := m) hO hζ h).comp
            (f := fun q : probs Ar => ((q, x), z)) (by fun_prop)).mul continuous_const

end SafeAgents.WideOpen.LandingIndependent
