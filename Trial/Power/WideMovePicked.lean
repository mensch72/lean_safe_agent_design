import Trial.Power.WideMoveDirect

/-!
# Picked stay-inclusive Move behaviours from the general step-rule theorem

The present power is a separating criterion for the Move scores: at a fixed state, the scores
depend on the present behaviour only through the present power, and on later behaviours only
through lower ranks.  This file records that fact and reduces picked existence to continuity of
the scores and of the present power in the current law.
-/

namespace SafeAgents

open MeasureTheory Constrained

namespace WideOpen

variable {H A Ar J S Y : Type} [MeasurableSpace Y] (O : WideOpen H A Ar J S Y)
variable [Fintype Ar] [Fintype H] [Fintype A]

open Classical in
/-- Present power for the total Move rule.  Its value at terminal states is immaterial; zero
there makes the criterion constant and hence continuous on the total rule. -/
noncomputable def moveTotalPower (m : MetricPar) (Vbar : H → S → ℝ)
    (φ : S → Ar → ℝ) (x : S) : ℝ :=
  if x ∈ O.terminal then 0 else O.movePower m Vbar φ x

/-- Present power reads only the present law and lower-rank laws. -/
theorem moveTotalPower_fromNow [DecidableEq S] {m : MetricPar} {Vbar : H → S → ℝ}
    {VLbar : S → ℝ} (hO : O.Fits) (hζ : 0 < m.ζ) :
    (O.moveTotalStepRule m Vbar VLbar).FromNow (O.moveTotalPower m Vbar) := by
  intro p p' hp hp' x _ hl hnow
  have hpB : IsBehaviour p := (O.totalLaws_iff_isBehaviour _ _ _).1 hp
  have hp'B : IsBehaviour p' := (O.totalLaws_iff_isBehaviour _ _ _).1 hp'
  by_cases hx : x ∈ O.terminal
  · simp [moveTotalPower, hx]
  · simp only [moveTotalPower, hx, ite_false, movePower]
    exact wideP_congr_now hO hζ hpB hp'B x
      (fun y hy => hl y trivial hy) hnow

/-- Continuity of present power in the current law gives the total rule's `ContNow` condition. -/
theorem moveTotalPower_contNow [DecidableEq S] {m : MetricPar} {Vbar : H → S → ℝ}
    {VLbar : S → ℝ}
    (hPcont : ∀ p : S → Ar → ℝ, IsBehaviour p → ∀ x ∉ O.terminal,
      ContinuousOn (fun q => O.movePower m Vbar (Function.update p x q) x)
        (lawsOn Finset.univ.toList)) :
    (O.moveTotalStepRule m Vbar VLbar).ContNow (O.moveTotalPower m Vbar) := by
  intro p hp x _
  have hpB : IsBehaviour p := (O.totalLaws_iff_isBehaviour _ _ _).1 hp
  by_cases hx : x ∈ O.terminal
  · simpa [moveTotalPower, moveTotalStepRule, hx] using
      (continuousOn_const : ContinuousOn (fun _ : Ar → ℝ => (0 : ℝ))
        (lawsOn (Finset.univ.toList : List Ar)))
  · simpa only [moveTotalPower, moveTotalStepRule, hx, ite_false] using hPcont p hpB x hx

/-- Present power separates the Move scores.  No continuity hypothesis is needed for this. -/
theorem moveTotalStepRule_separates_moveTotalPower [DecidableEq S]
    {m : MetricPar} {Vbar : H → S → ℝ} {VLbar : S → ℝ}
    (hO : O.Fits) (hζ : 0 < m.ζ) :
    (O.moveTotalStepRule m Vbar VLbar).Separates [O.moveTotalPower m Vbar] := by
  intro p p' hp hp' x _ hl hcrit a _
  have hpB : IsBehaviour p := (O.totalLaws_iff_isBehaviour _ _ _).1 hp
  have hp'B : IsBehaviour p' := (O.totalLaws_iff_isBehaviour _ _ _).1 hp'
  by_cases hx : x ∈ O.terminal
  · simp [moveTotalStepRule, hx]
  · have hP : (O.under p).wideP m Vbar x = (O.under p').wideP m Vbar x := by
      have h := hcrit (O.moveTotalPower m Vbar) (List.mem_singleton_self _)
      simpa only [moveTotalPower, hx, ite_false, movePower] using h
    have hQ : (O.under p).wideQMove m Vbar VLbar x a =
        (O.under p').wideQMove m Vbar VLbar x a :=
      wideQMove_congr_now hO hζ hpB hp'B hx
        (fun y hy => hl y trivial hy) hP a
    simp only [moveTotalStepRule, hx, ite_false]
    rw [hQ]

open Classical in
/-- A picked behaviour for the total rule is a picked stay-inclusive Move behaviour. -/
theorem pickedMove_of_totalPicked [Nonempty Ar]
    {m : MetricPar} {Vbar : H → S → ℝ} {VLbar : S → ℝ} {p : S → Ar → ℝ}
    (hp : (O.moveTotalStepRule m Vbar VLbar).Picked [O.moveTotalPower m Vbar] p) :
    O.PickedMove m Vbar VLbar p := by
  classical
  have hpB : IsBehaviour p := (O.totalLaws_iff_isBehaviour _ _ _).1 hp.1.laws
  rw [pickedMove_iff_max_movePower]
  constructor
  · rw [followsMove_iff_stepRule]
    refine ⟨hpB, fun x hx => ?_⟩
    have h := hp.1 x trivial
    unfold Constrained.StepRule.SolvesAt at h ⊢
    simpa only [moveTotalStepRule, moveStepRule, if_neg hx] using h
  · intro x hx q hq
    have hqTotal : (O.moveTotalStepRule m Vbar VLbar).SolvesAt
        (Function.update p x q) x := by
      unfold Constrained.StepRule.SolvesAt at hq ⊢
      simpa only [moveTotalStepRule, moveStepRule, if_neg hx] using hq
    have hbest := hp.2 x trivial q hqTotal
    simp only [List.map_cons, List.map_nil, Constrained.AtLeast,
      Function.update_eq_self, and_true, moveTotalPower, if_neg hx] at hbest
    rcases hbest with hlt | heq
    · exact hlt.le
    · exact heq.le

open Classical in
/-- Picked stay-inclusive Move behaviours exist when both the action values and present power
are continuous in the current law.  The second hypothesis is the only addition to
`exists_followsMove_of_continuous`. -/
theorem exists_pickedMove_of_continuous [Nonempty Ar]
    {m : MetricPar} {Vbar : H → S → ℝ} {VLbar : S → ℝ}
    (hO : O.Fits) (hζ : 0 < m.ζ)
    (hcont : ∀ p : S → Ar → ℝ, IsBehaviour p → ∀ x ∉ O.terminal, ∀ b : Ar,
      ContinuousOn (fun q => (O.under (Function.update p x q)).wideQMove m Vbar VLbar x b)
        (lawsOn Finset.univ.toList))
    (hPcont : ∀ p : S → Ar → ℝ, IsBehaviour p → ∀ x ∉ O.terminal,
      ContinuousOn (fun q => O.movePower m Vbar (Function.update p x q) x)
        (lawsOn Finset.univ.toList)) :
    ∃ φ, O.PickedMove m Vbar VLbar φ := by
  classical
  obtain ⟨p, hp, -⟩ := Constrained.StepRule.picked_exactly_one
    (R := O.moveTotalStepRule m Vbar VLbar) (crit := [O.moveTotalPower m Vbar])
    (O.moveTotalStepRule_ok hO hζ hcont)
    (by
      intro c hc
      rw [List.mem_singleton] at hc
      subst c
      exact O.moveTotalPower_fromNow hO hζ)
    (by
      intro c hc
      rw [List.mem_singleton] at hc
      subst c
      exact O.moveTotalPower_contNow hPcont)
    (O.moveTotalStepRule_separates_moveTotalPower hO hζ)
  exact ⟨p, O.pickedMove_of_totalPicked hp⟩

end WideOpen

end SafeAgents
