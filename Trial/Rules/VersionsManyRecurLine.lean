import Trial.Rules.VersionsManyRecurShrink

/-!
# A robot on an endless line

The places are the integers. In each place the robot goes one step to the right or to the left; a
step takes one unit of time. It can come back to every place, and no play ends. People can have
goals on the right of the place 0 only: there they may want to be one place further to the right.

* **`line_fits`**: some policy of the robot is consistent with the note's rule in all places. There
  are infinitely many, and each can be reached again. This is a case of `ShrinksBy.steady_forever`
  (`Trial/Rules/VersionsManyRecurShrink.lean`): each step shrinks what comes after it by the factor
  `e⁻¹`.

Definitions: `EndlessLine.LinePlace`, `EndlessLine.walk`, `EndlessLine.lineData`.
-/

namespace SafeAgents.OpenHier.EndlessLine

open Hierarchy Constrained

/-- The states of the only model are the integers.

* the name of the model

The result is a type. -/
abbrev LinePlace (_ : Unit) : Type := ℤ

/-- **The walk on the line.** In each place the robot goes right (`true`) or left (`false`), in one
unit of time. The only waypoint of the human is the next place to the right, and there is none left
of the place 0.

The result is a model without end states. -/
noncomputable def walk : WayModel ℝ ℝ Unit Unit Bool ℤ where
  terminal _ := false
  stateW _ := 1
  actW _ _ := 1
  ways _ x := if 0 ≤ x then {(none, x + 1)} else ∅
  aimLaw _ _ _ := 0
  moveLaw _ := 0
  robotMenu _ := Finset.univ
  moveLawOf x a := Meas.pure (1, if a then x + 1 else x - 1)
  rank _ := 0

/-- **The data of the metric and the rule**: one model, all numbers 1. If the robot goes right, the
human's goal is reached after one unit of time, and if it goes left, it is not reached.

The result is the data. -/
noncomputable def lineData : OpenHier Unit Unit Bool Unit LinePlace where
  base :=
    { model := fun _ => walk
      humans := fun _ => 1
      root := ()
      parent := fun _ => ()
      depth := fun _ => 0
      enter := fun _ _ => none
      exit := fun _ e => Meas.pure e
      rank := List.length }
  aimOf _ _ _ _ a := if a then Meas.pure 1 else 0
  par := ⟨1, 1, 1, 1, 1, 1, 1⟩
  edgeV _ _ := 1
  edgeVL _ := 1

/-- No hand-over is ever due.

* `s`: the situation

The result is an equation. -/
theorem line_hand (s : Sit Unit LinePlace) : lineData.base.hand s = none := by
  rcases s with _ | ⟨⟨_, x⟩, _ | ⟨j, up⟩⟩ <;> simp [hand, enterStep, lineData, walk]

/-- **The data obey their laws.**

The result is `Sound`. -/
theorem line_sound : lineData.Sound where
  stateW _ _ := zero_le_one
  actW _ _ _ := zero_le_one
  unit := zero_le_one
  zeta := zero_lt_one
  humans _ := zero_lt_one
  aim _ _ _ _ a := by
    cases a
    · exact fun _ => le_rfl
    · exact (Meas.isProb_pure (1 : ℝ)).1
  move _ _ _ _ _ := Meas.isProb_pure _
  dur _ _ _ a _ m hm := by
    obtain rfl := Finset.mem_singleton.1 (Finsupp.support_single_subset hm)
    exact zero_le_one
  handed s μ hμ := absurd ((line_hand s).symm.trans hμ) (by simp)
  rate := zero_lt_one
  one_le_edge _ _ := le_rfl
  edge_pos _ := zero_lt_one

/-- **Each step shrinks what comes after it by the factor `e⁻¹`.**

The result is the condition of `ShrinksBy.steady_forever`. -/
theorem line_shrinks : lineData.ShrinksBy (Real.exp (-1)) 1 where
  nonneg := (Real.exp_pos _).le
  lt_one := by rw [Real.exp_lt_one_iff]; norm_num
  goals p hp h ix up hm := by
    have hl := hp _ hm
    have h1 : p (ix :: up) true ≤ 1 := lawsOn_le_one hl true
    show ∑ y ∈ (if (0 : ℤ) ≤ ix.2 then {(none, ix.2 + 1)} else ∅ : Finset (Option Unit × ℤ)),
      lineData.wayTerm p h ix up y ≤ _
    split_ifs with hx
    · rw [Finset.sum_singleton]
      show termReal 1 _ (∑ a ∈ (Finset.univ : Finset Bool), p (ix :: up) a *
        Meas.expect (if a then Meas.pure 1 else 0) (expFactor 1)) ≤ _
      rw [Fintype.sum_bool, termReal, sub_self, Real.rpow_zero, one_mul, Real.rpow_one]
      simp only [ite_true, Bool.false_eq_true, ite_false, Meas.expect_pure, Meas.expect_zero,
        mul_zero, add_zero]
      calc p (ix :: up) true * expFactor 1 1 ≤ 1 * expFactor 1 1 :=
            mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
        _ = Real.exp (-1) := by rw [one_mul, expFactor, one_mul]
    · exact (Finset.sum_empty).trans_le (Real.exp_pos _).le
  time ix up _ a _ := by
    show Meas.expect (Meas.pure ((1 : ℝ), _)) (fun m => expFactor 1 m.1) ≤ _
    rw [Meas.expect_pure, expFactor, one_mul]
  edge _ _ := le_rfl
  edgeL _ := le_rfl

/-- **On the endless line some policy is consistent with the note's rule in all places.** From each
place `x` the robot can go to `x + 1` and back, both with chance 1; so each of the infinitely many
situations can recur. The numbers are the limits of the cuts.

The result is the conjunction. -/
theorem line_fits : (∃ p, lineData.Laws p ∧
      ∀ F, lineData.Steady F p (lineData.countForever p) (lineData.lowForever p)) ∧
    ∀ x : ℤ, walk.moveLawOf x true (1, x + 1) = 1 ∧ walk.moveLawOf (x + 1) false (1, x) = 1 := by
  refine ⟨line_shrinks.steady_forever (fun s μ hμ => absurd ((line_hand s).symm.trans hμ) (by simp))
    line_sound zero_lt_one zero_lt_one fun s hs => ?_, fun x => ⟨?_, ?_⟩⟩
  · match s, hs with
    | [], hs => exact absurd hs.2 (by simp [atEdge])
    | ix :: up, _ => exact ⟨true, Finset.mem_univ _⟩
  · exact Finsupp.single_eq_same
  · show Finsupp.single ((1 : ℝ), x + 1 - 1) (1 : ℝ) (1, x) = 1
    rw [add_sub_cancel_right]
    exact Finsupp.single_eq_same

end SafeAgents.OpenHier.EndlessLine
