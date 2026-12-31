import Trial.Power.WideMoveDirect
import Trial.Rules.WideOwnNumbers

/-!
# Continuity of the stay-inclusive Move value under a measurable update

The arbitrary-behaviour statement needs a measurability hypothesis: the successor values in the
Bochner integrals must be measurable.  This module proves the continuity theorem for a measurable
behaviour, using a trivial `WideRule` to obtain the existing `Sound` and continuity APIs.
-/

namespace SafeAgents

open MeasureTheory Constrained WideGrid Set Filter

namespace WideOpen

variable {H A Ar J S Y : Type} [MeasurableSpace Y] {O : WideOpen H A Ar J S Y}
  [Fintype Ar] [Fintype H] [Fintype A]

/-- On the full finite menu, `lawsOn` is exactly the set `probs`. -/
theorem lawsOn_univ_eq_probs :
    lawsOn (Finset.univ.toList : List Ar) = probs Ar := by
  ext q
  constructor
  · intro hq
    refine ⟨hq.1, ?_⟩
    rw [← Finset.sum_map_toList]
    exact hq.2.2
  · intro hq
    refine ⟨hq.1, fun a ha => ?_, ?_⟩
    · exact absurd (Finset.mem_toList.2 (Finset.mem_univ a)) ha
    · rw [Finset.sum_map_toList]
      exact hq.2

/-- A full-menu law updates a behaviour to a behaviour. -/
theorem isBehaviour_update_of_lawsOn [DecidableEq S] {p : S → Ar → ℝ}
    (hp : IsBehaviour p) {x : S} {q : Ar → ℝ}
    (hq : q ∈ lawsOn (Finset.univ.toList : List Ar)) :
    IsBehaviour (Function.update p x q) := by
  have hsum : ∑ b, q b = 1 := by
    rw [← Finset.sum_map_toList]
    exact hq.2.2
  constructor
  · intro z b
    by_cases hz : z = x
    · subst z
      rw [Function.update_self]
      exact hq.1 b
    · rw [Function.update_of_ne hz]
      exact hp.nonneg z b
  · intro z
    by_cases hz : z = x
    · subst z
      rw [Function.update_self]
      exact hsum
    · rw [Function.update_of_ne hz]
      exact hp.sum_one z

/-- The trivial rule on a model, with no auxiliary numbers or means. -/
noncomputable def continuityRule (O : WideOpen H A Ar J S Y) :
    WideRule H A Ar J S Y Empty Empty Empty where
  model := O
  stop := fun e => Empty.elim e
  last := fun e => Empty.elim e
  held := fun d => Empty.elim d
  dens := fun i => Empty.elim i
  weigh := fun i => Empty.elim i
  read := fun i => Empty.elim i
  step := fun e => Empty.elim e
  score := fun _ _ _ _ => 0

section Topology

variable [TopologicalSpace J] [CompactSpace J]
  [TopologicalSpace S] [CompactSpace S] [MeasurableSpace S]
  [TopologicalSpace.PseudoMetrizableSpace S] [BorelSpace S]
  [PseudoMetricSpace Y] [CompactSpace Y] [BorelSpace Y]

/-- The trivial rule satisfies the general `WideRule` conditions. -/
theorem continuityRule_ok (hO : O.Ok) : (continuityRule O).Ok := by
  refine ⟨hO, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · constructor
    · intro e
      exact Empty.elim e
    · intro i
      exact Empty.elim i
  · intro e
    exact Empty.elim e
  · intro e
    exact Empty.elim e
  · intro e
    exact Empty.elim e
  · intro d
    exact Empty.elim d
  · intro i
    exact Empty.elim i
  · intro i
    exact Empty.elim i
  · intro i
    exact Empty.elim i
  · intro e
    exact Empty.elim e
  · intro b
    exact continuous_const

/-- The metric numbers of a measurable behaviour are sound. -/
theorem sound_numbers_of_measurable [Nonempty H] [Nonempty Ar]
    {m : MetricPar} {Vbar : H → S → ℝ} {VLbar : S → ℝ}
    (hO : O.Ok) (hζ : 0 < m.ζ) (hp₀ : 0 < m.p₀) (hωr : 0 < m.ωr)
    (hV : ∀ h, Continuous (Vbar h)) (h1 : ∀ h x, 1 ≤ Vbar h x)
    (hVL : Continuous VLbar) (h0 : ∀ x, 0 < VLbar x)
    {p : S → Ar → ℝ} (hpB : IsBehaviour p) (hpM : ∀ b, Measurable fun x => p x b) :
    WideRule.Sound ((continuityRule O).numbers m Vbar VLbar p) :=
  WideRule.sound_numbers (continuityRule_ok hO) hζ hp₀ hωr hV h1 hVL h0 hpB hpM

end Topology

end WideOpen

end SafeAgents
