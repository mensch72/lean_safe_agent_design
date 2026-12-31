import Trial.Power.WideMoveContinuity

/-!
# Continuity of the Move value after a measurable behaviour is changed at one state

The arbitrary-behaviour continuity hypothesis in `WideMoveDirect` is too strong for the
Bochner-integral API: without measurability, the later numbers need not be bounded or measurable.
For a measurable behaviour, the general `WideRule` soundness and present-continuity results give
the required bounds and continuity.  This file specializes those results to `wideQMove`.
-/

namespace SafeAgents

open MeasureTheory Constrained WideGrid Set Filter
open WideOpen (probs)

namespace WideOpen

variable {H A Ar J S Y : Type} [MeasurableSpace Y] {O : WideOpen H A Ar J S Y}
  [Fintype Ar] [Fintype H] [Fintype A]

/-- Changing a behaviour at `x` gives the present count computed from the old later numbers. -/
theorem wideV_update_eq_countAt [DecidableEq S] {m : MetricPar} {Vbar : H → S → ℝ}
    {VLbar : S → ℝ} (hO : O.Fits) (hζ : 0 < m.ζ) {p : S → Ar → ℝ}
    (hp : IsBehaviour p) {x : S} {q : Ar → ℝ}
    (hq : q ∈ lawsOn (Finset.univ.toList : List Ar)) (h : H) :
    (O.under (Function.update p x q)).wideV m Vbar h x =
      O.countAt (O.densAt m) id Vbar q h x (O.numbers m Vbar VLbar p) := by
  classical
  let R := continuityRule O
  have hR : R.Lowers id := ⟨fun e => Empty.elim e, fun i => Empty.elim i⟩
  have hp' : IsBehaviour (Function.update p x q) := isBehaviour_update_of_lawsOn hp hq
  have hlower : ∀ y, O.rank y < O.rank x → Function.update p x q y = p y := by
    intro y hy
    have hyx : y ≠ x := by
      intro e
      subst y
      exact (Nat.lt_irrefl _ hy)
    rw [Function.update_of_ne hyx]
  have hn := WideRule.numbers_change (R := R) (m := m) (Vbar := Vbar) (VLbar := VLbar)
    hO hR hζ hp hp' hlower (.inl (some h))
  rw [Function.update_self] at hn
  change (O.under (Function.update p x q)).wideV m Vbar h x =
    O.countAt (O.densAt m) id Vbar q h x (O.numbers m Vbar VLbar p) at hn
  exact hn

/-- At a lower-rank state, changing the behaviour at `x` does not change the later count. -/
theorem wideVL_update_eq_of_rank_lt [DecidableEq S] {m : MetricPar} {Vbar : H → S → ℝ}
    {VLbar : S → ℝ} (hO : O.Fits) (hζ : 0 < m.ζ) {p : S → Ar → ℝ}
    (hp : IsBehaviour p) {x : S} {q : Ar → ℝ}
    (hq : q ∈ lawsOn (Finset.univ.toList : List Ar)) {y : S}
    (hy : O.rank y < O.rank x) :
    (O.under (Function.update p x q)).wideVL m Vbar VLbar y =
      (O.under p).wideVL m Vbar VLbar y := by
  classical
  let R := continuityRule O
  have hR : R.Lowers id := ⟨fun e => Empty.elim e, fun i => Empty.elim i⟩
  have hp' : IsBehaviour (Function.update p x q) := isBehaviour_update_of_lawsOn hp hq
  have hlower : ∀ z, O.rank z < O.rank x → Function.update p x q z = p z := by
    intro z hz
    have hzx : z ≠ x := by
      intro e
      subst z
      exact (Nat.lt_irrefl _ hz)
    rw [Function.update_of_ne hzx]
  have h := WideRule.numbers_lower (R := R) (m := m) (Vbar := Vbar) (VLbar := VLbar)
    hO hR hζ hp hp' hlower (.inl none, y) hy
  simpa [R, continuityRule, WideRule.numbers, WideRule.join, WideOpen.numbers] using h

end WideOpen

end SafeAgents
