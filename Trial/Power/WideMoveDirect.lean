import Trial.Power.WideMoveAlgebra
import Trial.Power.WideMoveCongr

/-!
# Existence for the stay-inclusive Move rule by rank induction

The general `Constrained.StepRule` construction supplies the rank induction and the
one-state Brouwer fixed-point argument.  This module instantiates it with a total rule
whose score is constant at terminal states (`moveTotalStepRule`), whose laws are exactly global
behaviours (`totalLaws_iff_isBehaviour`).  The rule satisfies the `StepRule` conditions
(`moveTotalStepRule_ok`) once its action values are continuous in the present law, and then
**`exists_followsMove_of_continuous`** gives a behaviour that follows the stay-inclusive rule
(`WideOpen.FollowsMove`).  Discharging that continuity hypothesis from `O.Ok` is still open.
-/

namespace SafeAgents

open MeasureTheory Constrained

namespace WideOpen

variable {H A Ar J S Y : Type} [MeasurableSpace Y] (O : WideOpen H A Ar J S Y)
variable [Fintype Ar] [Fintype H] [Fintype A]

open Classical in
/-- The Move rule made total on states.  Terminal scores are zero, so laws on this rule
are global behaviours; away from terminal states it is definitionally `moveStepRule`. -/
noncomputable def moveTotalStepRule (m : MetricPar) (Vbar : H → S → ℝ) (VLbar : S → ℝ) :
    Constrained.StepRule S Ar where
  rank := O.rank
  moves _ := True
  menu _ := Finset.univ.toList
  score φ x b := if x ∈ O.terminal then 0 else
    Real.log 2 * (m.β * (O.under φ).wideQMove m Vbar VLbar x b)

/-- Laws for the total Move rule are precisely global behaviours. -/
theorem totalLaws_iff_isBehaviour (m : MetricPar) (Vbar : H → S → ℝ) (VLbar : S → ℝ)
    {φ : S → Ar → ℝ} :
    (O.moveTotalStepRule m Vbar VLbar).Laws φ ↔ IsBehaviour φ := by
  constructor
  · intro h
    refine ⟨fun x b => (h x trivial).1 b, fun x => ?_⟩
    have hx : φ x ∈ lawsOn (Finset.univ.toList) := h x trivial
    rw [← Finset.sum_map_toList]
    exact hx.2.2
  · intro h x _
    refine ⟨h.nonneg x, fun b hb => ?_, ?_⟩
    · exact absurd (Finset.mem_toList.2 (Finset.mem_univ b)) hb
    · change (List.map (φ x) (Finset.univ.toList)).sum = 1
      rw [Finset.sum_map_toList]
      exact h.sum_one x

/-- The total Move rule satisfies the `StepRule` hypotheses when its action values are
continuous in the present law. -/
theorem moveTotalStepRule_ok [DecidableEq S] [Nonempty Ar] {m : MetricPar} {Vbar : H → S → ℝ} {VLbar : S → ℝ}
    (hO : O.Fits) (hζ : 0 < m.ζ)
    (hcont : ∀ p : S → Ar → ℝ, IsBehaviour p → ∀ x ∉ O.terminal, ∀ b : Ar,
      ContinuousOn (fun q => (O.under (Function.update p x q)).wideQMove m Vbar VLbar x b)
        (lawsOn Finset.univ.toList)) :
    (O.moveTotalStepRule m Vbar VLbar).Ok := by
  classical
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x _
    exact fun h => Finset.univ_nonempty.ne_empty (Finset.toList_eq_nil.1 h)
  · intro x _
    exact Finset.nodup_toList _
  · intro p p' hp hp' x _ hl hnow a _
    have hpB : IsBehaviour p := (O.totalLaws_iff_isBehaviour _ _ _).1 hp
    have hp'B : IsBehaviour p' := (O.totalLaws_iff_isBehaviour _ _ _).1 hp'
    by_cases hx : x ∈ O.terminal
    · simp [moveTotalStepRule, hx]
    · have hQ : (O.under p).wideQMove m Vbar VLbar x a =
          (O.under p').wideQMove m Vbar VLbar x a := by
        apply wideQMove_congr_later hO hζ hpB hp'B hx
        · intro y _ hy
          exact hl y trivial hy
        · apply wideP_congr_later hO hζ hpB hp'B x
          · intro y _ hy
            exact hl y trivial hy
          · intro _
            exact hnow
      simp only [moveTotalStepRule, hx, ite_false]
      rw [hQ]
  · intro p hp x _ a _
    have hpB : IsBehaviour p := (O.totalLaws_iff_isBehaviour _ _ _).1 hp
    by_cases hx : x ∈ O.terminal
    · simp only [moveTotalStepRule, hx, ite_true]
      exact continuousOn_const
    · simp only [moveTotalStepRule, hx, ite_false]
      exact continuousOn_const.mul (continuousOn_const.mul (hcont p hpB x hx a))

/-- A stay-inclusive Move behaviour exists by rank induction, given continuity of every
action value in the present law. -/
theorem exists_followsMove_of_continuous [DecidableEq S] [Nonempty Ar] {m : MetricPar}
    {Vbar : H → S → ℝ} {VLbar : S → ℝ} (hO : O.Fits) (hζ : 0 < m.ζ)
    (hcont : ∀ p : S → Ar → ℝ, IsBehaviour p → ∀ x ∉ O.terminal, ∀ b : Ar,
      ContinuousOn (fun q => (O.under (Function.update p x q)).wideQMove m Vbar VLbar x b)
        (lawsOn Finset.univ.toList)) :
    ∃ φ, O.FollowsMove m Vbar VLbar φ := by
  classical
  let R := O.moveTotalStepRule m Vbar VLbar
  have hR : R.Ok := O.moveTotalStepRule_ok hO hζ hcont
  have tr : ∀ p p' : S → Ar → ℝ, R.Laws p → R.Laws p' → ∀ x, R.moves x →
      R.SameLater p p' x → ∀ q ∈ lawsOn (R.menu x),
      R.SolvesAt (Function.update p x q) x → R.SolvesAt (Function.update p' x q) x := by
    intro p p' hp hp' x hx hl q hq h
    refine h.congr (by rw [Function.update_self, Function.update_self]) fun a ha => ?_
    refine hR.reads _ _ (hp.update hq) (hp'.update hq) x hx ?_ ?_ a ha
    · intro y hy hxy
      have hne : y ≠ x := fun e => absurd hxy (e ▸ lt_irrefl _)
      rw [Function.update_of_ne hne, Function.update_of_ne hne]
      exact hl y hy hxy
    · rw [Function.update_self, Function.update_self]
  obtain ⟨p, hp, hg⟩ := StepRule.build (R := R) hR.ne_nil hR.nodup
    (good := fun p x q => R.SolvesAt (Function.update p x q) x)
    (fun p hp x hx => by
      obtain ⟨q, hq, hqq, -⟩ := StepRule.best_exists (R := R) hR (crit := [])
        (by simp) hp hx
      exact ⟨q, hq, hqq⟩)
    (fun p p' hp hp' x hx hl q hq h => tr p p' hp hp' x hx hl q hq h)
  have hfollow : R.Follows p := fun x hx => by
    have h := hg x hx
    rwa [Function.update_eq_self] at h
  have hpB : IsBehaviour p := (O.totalLaws_iff_isBehaviour _ _ _).1 hp
  refine ⟨p, (O.followsMove_iff_stepRule m Vbar VLbar).2 ⟨hpB, ?_⟩⟩
  intro x hx
  have h := hfollow x trivial
  constructor
  · exact h.1
  · intro a ha
    have h2 := h.2 a ha
    have hs : ∀ c, (O.moveStepRule m Vbar VLbar).score p x c =
        (O.moveTotalStepRule m Vbar VLbar).score p x c := by
      intro c
      change Real.log 2 * (m.β * (O.under p).wideQMove m Vbar VLbar x c) =
        (if x ∈ O.terminal then (0 : ℝ) else
          Real.log 2 * (m.β * (O.under p).wideQMove m Vbar VLbar x c))
      rw [ite_eq_right (by exact hx)]
    simp only [hs]
    exact h2

end WideOpen

end SafeAgents
