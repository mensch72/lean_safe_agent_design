import Trial.Power.WideMoveSound

/-!
# Positive-duration Move behaviours on finite state spaces

On a finite state space with measurable singletons, every robot behaviour is measurable.
The sound-number continuity theorem therefore supplies the full one-state continuity
hypothesis of `exists_followsMove_of_continuous`, without restricting the fixed-point
construction to measurable behaviours.  We first allow any pseudo-metrizable Borel topology,
then specialize to a discrete topology, where compactness, metrizability, Borel measurability,
and continuity of the terminal data are automatic.
-/

namespace SafeAgents.WideOpen.FiniteStateMove

open MeasureTheory Constrained

variable {H A Ar J S Y : Type} [MeasurableSpace Y]
  {O : WideOpen H A Ar J S Y} [Fintype Ar] [Fintype H] [Fintype A]

section GeneralTopology

variable [TopologicalSpace J] [CompactSpace J]
  [TopologicalSpace S] [MeasurableSpace S]
  [TopologicalSpace.PseudoMetrizableSpace S] [BorelSpace S]
  [PseudoMetricSpace Y] [CompactSpace Y] [BorelSpace Y]
  [Fintype S] [MeasurableSingletonClass S]

/-- On a finite state space, the stay-inclusive action value is continuous in every
one-state law update.  Finiteness makes the old behaviour measurable automatically. -/
theorem wideQMove_contOn_of_finiteState [DecidableEq S] [Nonempty H] [Nonempty Ar] {m : MetricPar}
    {Vbar : H → S → ℝ} {VLbar : S → ℝ} (hO : O.Ok) (hζ : 0 < m.ζ)
    (hp₀ : 0 < m.p₀) (hωr : 0 < m.ωr) (hV : ∀ h, Continuous (Vbar h))
    (h1 : ∀ h x, 1 ≤ Vbar h x) (hVL : Continuous VLbar) (h0 : ∀ x, 0 < VLbar x)
    {p : S → Ar → ℝ} (hp : IsBehaviour p) (x : S) (hx : x ∉ O.terminal) (b : Ar) :
    ContinuousOn (fun q => (O.under (Function.update p x q)).wideQMove m Vbar VLbar x b)
      (lawsOn Finset.univ.toList) := by
  exact MoveSound.wideQMove_contOn_of_measurable hO hζ hp₀ hωr hV h1 hVL h0 hp
    (fun _ => measurable_of_finite _) x hx b

/-- **A positive-duration stay-inclusive Move behaviour exists on every finite state
space** satisfying the soundness and terminal-data hypotheses.  The action set may have any
finite cardinality; no continuity or measurability of the behaviour in the state is assumed. -/
theorem exists_followsMove_of_finiteState [DecidableEq S] [Nonempty H] [Nonempty Ar]
    {m : MetricPar} {Vbar : H → S → ℝ} {VLbar : S → ℝ} (hO : O.Ok) (hζ : 0 < m.ζ)
    (hp₀ : 0 < m.p₀) (hωr : 0 < m.ωr) (hV : ∀ h, Continuous (Vbar h))
    (h1 : ∀ h x, 1 ≤ Vbar h x) (hVL : Continuous VLbar) (h0 : ∀ x, 0 < VLbar x) :
    ∃ φ, O.FollowsMove m Vbar VLbar φ := by
  apply O.exists_followsMove_of_continuous hO.fits hζ
  intro p hp x hx b
  exact wideQMove_contOn_of_finiteState hO hζ hp₀ hωr hV h1 hVL h0 hp x hx b

end GeneralTopology

section DiscreteTopology

variable [TopologicalSpace J] [CompactSpace J]
  [TopologicalSpace S] [DiscreteTopology S] [MeasurableSpace S]
  [PseudoMetricSpace Y] [CompactSpace Y] [BorelSpace Y]
  [Fintype S] [MeasurableSingletonClass S]

/-- On a finite discrete state space, terminal continuity is automatic, so the full
one-state continuity hypothesis needs only the terminal bounds. -/
theorem wideQMove_contOn_of_finiteDiscreteState
    [DecidableEq S] [Nonempty H] [Nonempty Ar] {m : MetricPar}
    {Vbar : H → S → ℝ} {VLbar : S → ℝ} (hO : O.Ok) (hζ : 0 < m.ζ)
    (hp₀ : 0 < m.p₀) (hωr : 0 < m.ωr)
    (h1 : ∀ h x, 1 ≤ Vbar h x) (h0 : ∀ x, 0 < VLbar x)
    {p : S → Ar → ℝ} (hp : IsBehaviour p) (x : S) (hx : x ∉ O.terminal) (b : Ar) :
    ContinuousOn (fun q => (O.under (Function.update p x q)).wideQMove m Vbar VLbar x b)
      (lawsOn Finset.univ.toList) := by
  exact wideQMove_contOn_of_finiteState hO hζ hp₀ hωr
    (fun _ => continuous_of_discreteTopology) h1 continuous_of_discreteTopology h0 hp x hx b

/-- **Positive-duration Move existence on a finite discrete state space**, with no separate
continuity hypotheses on `Vbar` or `VLbar` and no measurability restriction on behaviours. -/
theorem exists_followsMove_of_finiteDiscreteState [DecidableEq S] [Nonempty H] [Nonempty Ar]
    {m : MetricPar} {Vbar : H → S → ℝ} {VLbar : S → ℝ} (hO : O.Ok) (hζ : 0 < m.ζ)
    (hp₀ : 0 < m.p₀) (hωr : 0 < m.ωr)
    (h1 : ∀ h x, 1 ≤ Vbar h x) (h0 : ∀ x, 0 < VLbar x) :
    ∃ φ, O.FollowsMove m Vbar VLbar φ := by
  exact exists_followsMove_of_finiteState hO hζ hp₀ hωr
    (fun _ => continuous_of_discreteTopology) h1 continuous_of_discreteTopology h0

end DiscreteTopology

end SafeAgents.WideOpen.FiniteStateMove
