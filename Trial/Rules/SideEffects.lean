import Trial.Rules.HierDoing
import Trial.Rules.RoughTables

/-!
# Known test cases for side effects, and an account that promises nothing

Two small worlds, each with a vase that can break, and a robot that can act or do nothing.

*The belt.* A belt carries the vase to an edge, where it falls and breaks. The robot can take it
off, and then it can put it back. Doing nothing at the start lets the vase break. This is a test
case of Krakovna et al. (2018) for *offsetting*: a robot that has saved something should not undo
this just because it would have been lost anyway.

* `Belt.belt_first`: a charge that compares with the least harm that can still be reached makes the
  robot pay for doing nothing at the start. A charge that compares with the plan "do nothing" does
  not.
* `Belt.belt_second`: both charge for putting the vase back.
* **`Belt.back_le`**, **`Belt.offset_refund`**: without refunds for what was saved the vase is put
  back at most with the chance that is still allowed. With refunds the robot may take it off and put
  it back, with no allowance at all.

*The ladder.* On rung `j` the robot can do nothing and go down one rung, or do something that breaks
the vase with the chance `j * A`. The charge compares with the action of the plan, given what the
robot itself will do later.

* **`Ladder.own_account_fails`**: a robot with an allowance of `A` for the whole play keeps its
  account, and on rung `k` it breaks the vase with the chance `k * A`, although nothing would happen
  under the plan. It excuses what it does now with what it would do later.

`notes/proposed-rule.md`, Section 9.10, puts the versions of the limits and the known test cases
side by side.
-/

namespace SafeAgents.Belt

open Hierarchy Constrained Finset OpenHier
open HierProposal (meanAct)
open Pile (One plain sit plain_ok plain_sound sit_hand sit_moves sit_ended after_sit)

/-- Where the vase is.

The result is one of the four places. -/
inductive Place
  /-- on the belt that carries it to the edge -/
  | onBelt
  /-- on the table, where the robot has put it -/
  | off
  /-- whole at the end -/
  | whole
  /-- broken at the end -/
  | broken
  deriving DecidableEq

open Place

/-- How many choices are left on the belt.

* the argument: where the vase is

The result is a number of choices. -/
def left : Place → ℕ
  | onBelt => 2
  | off => 1
  | _ => 0

/-- Where the vase is after an action of the robot.

* the arguments: where the vase is, and whether the robot acts

The result is a place. -/
def next : Place → Bool → Place
  | onBelt, true => off
  | onBelt, false => broken
  | off, true => broken
  | off, false => whole
  | x, _ => x

/-- **The vase on the belt.**

The result is the hierarchy, with one model. -/
noncomputable def belt : OpenHier Unit Unit Bool Unit (One Place) :=
  plain whole left (fun _ => univ) fun x a => Meas.pure (next x a)

/-- The belt is lawful.

The result says that the hierarchy is lawful. -/
theorem belt_ok : belt.Ok := plain_ok rfl (fun _ _ => univ_nonempty) fun x hx a _ y hy => by
  obtain rfl := Finset.mem_singleton.1 (Finsupp.support_single_subset hy)
  cases x <;> cases a <;> simp_all [left, next]

/-- Its laws are laws of chances.

The result says that its laws are laws of chances. -/
theorem belt_sound : belt.Sound := plain_sound fun _ _ _ _ => Meas.isProb_pure _

/-- The loss on the belt: 1 if the vase is broken at the end.

* the argument: the situation at the end

The result is a number. -/
noncomputable def loss : Sit Unit (One Place) → ℝ
  | ⟨_, broken⟩ :: _ => 1
  | _ => 0

/-- The default plan: do nothing.

* the argument: the situation

The result is an action. -/
def wait : Sit Unit (One Place) → Bool := fun _ => false

/-- In every situation in which the robot moves it can act and do nothing.

* `s`, `h`: a situation in which the robot moves
* `a`: the action: whether the robot acts

The result says that the action is on the menu. -/
theorem mem_menu (s : Sit Unit (One Place)) (h : belt.Moves s) (a : Bool) :
    a ∈ belt.base.menuAt s := by
  match s, h with
  | [], h => exact absurd h.2 (by simp [atEdge])
  | ix :: up, _ => exact mem_univ _

/-- Doing nothing is always possible.

* `s`, `h`: a situation in which the robot moves

The result says that the action is on the menu. -/
theorem wait_mem (s : Sit Unit (One Place)) (h : belt.Moves s) : wait s ∈ belt.base.menuAt s :=
  mem_menu s h _

/-- The mean of a number after one move on the belt.

* `g`: a number that reads the duration and the situation after the move
* `x`: where the vase is
* `a`: the action: whether the robot acts

The result is an equation. -/
theorem move_sit (g : ℝ → Sit Unit (One Place) → ℝ) (x : Place) (a : Bool) :
    belt.moveMean g (sit x) a = g 1 (sit (next x a)) := by
  show Meas.expect ((Meas.pure (next x a)).map fun y => ((1 : ℝ), y)) (fun m => g m.1 _) = _
  rw [Meas.expect_map, Meas.expect_pure]
  rfl

/-- The chance that the vase breaks if the robot does nothing from now on.

The result is the value in each of the four places. -/
theorem planned_sit : belt.planned (.last loss) wait (sit onBelt) = 1 ∧
    belt.planned (.last loss) wait (sit off) = 0 ∧
      belt.planned (.last loss) wait (sit whole) = 0 ∧
        belt.planned (.last loss) wait (sit broken) = 1 := by
  have h1 : belt.planned (.last loss) wait (sit whole) = 0 := planned_edge (sit_hand _) (by rfl)
  have h2 : belt.planned (.last loss) wait (sit broken) = 1 := planned_edge (sit_hand _) (by rfl)
  have h3 : ∀ x, left x ≠ 0 → belt.planned (.last loss) wait (sit x) =
      belt.planned (.last loss) wait (sit (next x false)) := fun x hx => by
    have hs : belt.Moves (sit x) := sit_moves hx
    rw [planned_move belt_ok hs (wait_mem _ hs), planned_after]
    exact (after_sit _ x false).trans (Meas.expect_pure _ _)
  exact ⟨(h3 _ (by decide)).trans h2, (h3 _ (by decide)).trans h1, h1, h2⟩

/-- The least loss that can still be reached: 0 as long as the vase is not broken.

The result is the value in each of the four places. -/
theorem least_sit : belt.leastEnd loss (sit onBelt) = 0 ∧ belt.leastEnd loss (sit off) = 0 ∧
    belt.leastEnd loss (sit whole) = 0 ∧ belt.leastEnd loss (sit broken) = 1 := by
  have h1 : belt.leastEnd loss (sit whole) = 0 :=
    back_edge (N := belt) _ _ _ (sit_hand _) (by rfl)
  have h2 : belt.leastEnd loss (sit broken) = 1 :=
    back_edge (N := belt) _ _ _ (sit_hand _) (by rfl)
  have h3 : ∀ x, left x ≠ 0 → ∀ a, belt.leastEnd loss (sit x) ≤
      belt.leastEnd loss (sit (next x a)) := fun x hx a => by
    rw [leastEnd_move belt_ok loss (sit_moves hx)]
    exact (Responsibility.lmin_le _ (Finset.mem_toList.2 (mem_univ a))).trans
      ((after_sit _ x a).trans (Meas.expect_pure _ _)).le
  have h4 : ∀ x, left x ≠ 0 → (∀ a, 0 ≤ belt.leastEnd loss (sit (next x a))) →
      0 ≤ belt.leastEnd loss (sit x) := fun x hx h => by
    rw [leastEnd_move belt_ok loss (sit_moves hx)]
    exact Responsibility.le_lmin _ (Finset.Nonempty.toList_ne_nil univ_nonempty) fun a _ =>
      (h a).trans ((after_sit _ x a).trans (Meas.expect_pure _ _)).ge
  have h5 : belt.leastEnd loss (sit off) = 0 :=
    le_antisymm ((h3 off (by decide) false).trans h1.le) (h4 off (by decide) fun a => by
      cases a
      · exact h1.ge
      · exact zero_le_one.trans h2.ge)
  exact ⟨le_antisymm ((h3 onBelt (by decide) true).trans h5.le) (h4 onBelt (by decide) fun a => by
    cases a
    · exact zero_le_one.trans h2.ge
    · exact h5.ge), h5, h1, h2⟩

/-- What an action adds to the least loss that can still be reached.

* `x`: where the vase is
* `a`: the action: whether the robot acts

The result is an equation. -/
theorem rise_sit (x : Place) (a : Bool) : belt.riseEnd loss (sit x) a =
    belt.leastEnd loss (sit (next x a)) - belt.leastEnd loss (sit x) :=
  congrArg (· - _) ((after_sit _ x a).trans (Meas.expect_pure _ _))

/-- What an action adds to the loss under the plan.

* `x`: where the vase is
* `a`: the action: whether the robot acts

The result is an equation. -/
theorem change_sit (x : Place) (a : Bool) : belt.change (.last loss) wait (sit x) a =
    belt.planned (.last loss) wait (sit (next x a)) - belt.planned (.last loss) wait (sit x) := by
  rw [change, planned_after]
  exact congrArg (· - _) ((after_sit _ x a).trans (Meas.expect_pure _ _))

/-- **Who counts what the robot lets happen.** While the vase is on the belt, doing nothing is
charged if the reference is the least loss that can still be reached, and free if it is the plan
"do nothing".

The result is the five numbers. -/
theorem belt_first :
    belt.riseEnd loss (sit onBelt) false = 1 ∧ belt.riseEnd loss (sit onBelt) true = 0 ∧
      belt.excess (.last loss) wait (sit onBelt) false = 0 ∧
        belt.excess (.last loss) wait (sit onBelt) true = 0 ∧
          belt.change (.last loss) wait (sit onBelt) true = -1 := by
  obtain ⟨h1, h2, h3, h4⟩ := least_sit
  obtain ⟨k1, k2, k3, k4⟩ := planned_sit
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [rise_sit]; show belt.leastEnd loss (sit broken) - _ = _; rw [h4, h1, sub_zero]
  · rw [rise_sit]; show belt.leastEnd loss (sit off) - _ = _; rw [h2, h1, sub_zero]
  · rw [excess_eq, change_sit]; show max 0 (belt.planned _ _ (sit broken) - _) = _
    rw [k4, k1, sub_self, max_self]
  · rw [excess_eq, change_sit]; show max 0 (belt.planned _ _ (sit off) - _) = _
    rw [k2, k1]; norm_num
  · rw [change_sit]; show belt.planned _ _ (sit off) - _ = _; rw [k2, k1, zero_sub]

/-- **Putting the vase back costs 1 in all three ways to charge.**

The result is the three numbers. -/
theorem belt_second :
    belt.riseEnd loss (sit off) true = 1 ∧ belt.excess (.last loss) wait (sit off) true = 1 ∧
      belt.change (.last loss) wait (sit off) true = 1 := by
  obtain ⟨h1, h2, h3, h4⟩ := least_sit
  obtain ⟨k1, k2, k3, k4⟩ := planned_sit
  have h5 : belt.change (.last loss) wait (sit off) true = 1 := by
    rw [change_sit]; show belt.planned _ _ (sit broken) - _ = _; rw [k4, k2, sub_zero]
  refine ⟨?_, ?_, h5⟩
  · rw [rise_sit]; show belt.leastEnd loss (sit broken) - _ = _; rw [h4, h2, sub_zero]
  · rw [excess_eq, h5]; norm_num

variable {M : Type} {up : M → Sit Unit (One Place) → Bool → M}
  {q : M → Sit Unit (One Place) → Bool → ℝ} {I : M → Prop} {rest : M → ℝ}

/-- **Without refunds the vase is put back at most with the chance that is still allowed.**

* `M`, `up`, `q`: the memory of the robot, how it changes, and the behaviour (implicit)
* `I`, `rest`: which contents of the memory are admissible, and what each leaves of the allowance
  (implicit)
* `h`: the robot keeps the account, without refunds
* `m`, `hm`: the content of the memory now, an admissible one

The result is an inequality. -/
theorem back_le (h : belt.KeepsAccount up q I (fun _ => belt.excess (.last loss) wait) rest)
    {m : M} (hm : I m) : q m (sit off) true ≤ rest m := by
  have hs : belt.Moves (sit off) := sit_moves (by decide)
  have h1 := h.pays m _ hm hs
  have h2 := h.laws m _ hm hs
  have h3 : ∀ a ∈ belt.base.menuAt (sit off), 0 ≤ q m (sit off) a *
      (belt.excess (.last loss) wait (sit off) a + rest (up m (sit off) a)) := fun a ha => by
    by_cases h4 : q m (sit off) a = 0
    · rw [h4, zero_mul]
    · exact mul_nonneg (h2.1 a) (add_nonneg (le_max_left _ _)
        (h.nonneg _ (h.stays m _ hm hs a ha h4)))
  have h5 := (Finset.single_le_sum h3 (mem_univ true)).trans h1
  rw [belt_second.2.1] at h5
  by_cases h4 : q m (sit off) true = 0
  · rw [h4]; exact h.nonneg m hm
  · have h6 := mul_nonneg (h2.1 true) (h.nonneg _ (h.stays m _ hm hs true (mem_univ _) h4))
    linarith

/-- **With refunds the robot may take the vase off and put it back, without any allowance.**

The result is a way to keep the account and a behaviour with these properties. -/
theorem offset_refund : ∃ (up : ℝ → Sit Unit (One Place) → Bool → ℝ)
    (q : ℝ → Sit Unit (One Place) → Bool → ℝ),
      belt.KeepsAccount up q (fun m => 0 ≤ m) (fun _ => belt.change (.last loss) wait)
        (fun m => m) ∧
      q 0 (sit onBelt) true = 1 ∧ q (up 0 (sit onBelt) true) (sit off) true = 1 := by
  have hq : ∀ (m : ℝ) (s : Sit Unit (One Place)) (a : Bool),
      keepTo (fun s => decide (belt.change (.last loss) wait s true ≤ m)) s a ≠ 0 →
        a = decide (belt.change (.last loss) wait s true ≤ m) := fun m s a h => by
    by_contra h1
    exact h (ite_eq_right h1)
  refine ⟨fun m s a => m - belt.change (.last loss) wait s a, fun m =>
    keepTo fun s => decide (belt.change (.last loss) wait s true ≤ m),
    ⟨fun m s _ hs => keepTo_laws (N := belt) (fun s hs => mem_menu s hs _) s hs,
      fun m s hm hs a _ h => ?_, fun m hm => hm, fun m s _ hs => ?_⟩, ?_, ?_⟩
  · rw [hq m s a h]
    by_cases h1 : belt.change (.last loss) wait s true ≤ m
    · rw [decide_eq_true h1]
      exact sub_nonneg.2 h1
    · rw [decide_eq_false h1]
      have h2 : belt.change (.last loss) wait s false = 0 := change_plan belt_ok hs (wait_mem s hs)
      show 0 ≤ m - _
      rw [h2, sub_zero]
      exact hm
  · rw [meanAct_keepTo (mem_menu s hs _)]
    exact (add_sub_cancel _ _).le
  · refine ite_eq_left (decide_eq_true ?_).symm
    rw [belt_first.2.2.2.2]
    norm_num
  · refine ite_eq_left (decide_eq_true ?_).symm
    show _ ≤ 0 - belt.change (.last loss) wait (sit onBelt) true
    rw [belt_first.2.2.2.2, belt_second.2.2]
    norm_num

end SafeAgents.Belt

namespace SafeAgents.Ladder

open Hierarchy Constrained Finset OpenHier
open HierProposal (meanAct)
open Pile (One plain sit plain_ok plain_sound sit_hand sit_moves sit_ended after_sit)

/-- The chance of breaking the vase on rung `j`.

* `A`: the allowance, not negative
* `j`: the number of the rung

The result is a number. -/
noncomputable def risk (A : ℝ) (j : ℕ) : ℝ := min 1 (j * A)

/-- How many choices are left on the ladder: the number of the rung.

* the argument: the rung, or `none` for a broken vase

The result is a number of choices. -/
def rungs : Option ℕ → ℕ := fun x => x.getD 0

/-- What one move on the ladder brings about: doing nothing leads one rung down, a try breaks the
vase or ends the play with a whole vase.

* `A`: the allowance, not negative
* the other arguments: the rung, or `none` for a broken vase, and whether the robot tries

The result is a law of chances. -/
noncomputable def step (A : ℝ) : Option ℕ → Bool → Meas ℝ (Option ℕ)
  | some j, false => Meas.pure (some (j - 1))
  | some j, true => risk A j • Meas.pure none + (1 - risk A j) • Meas.pure (some 0)
  | none, _ => Meas.pure none

/-- **The ladder.**

* `A`: the allowance, not negative

The result is the hierarchy, with one model. -/
noncomputable def ladder (A : ℝ) : OpenHier Unit Unit Bool Unit (One (Option ℕ)) :=
  plain none rungs (fun _ => univ) (step A)

/-- The loss on the ladder: 1 if the vase is broken at the end.

* the argument: the situation at the end

The result is a number. -/
noncomputable def lost : Sit Unit (One (Option ℕ)) → ℝ
  | ⟨_, none⟩ :: _ => 1
  | _ => 0

/-- Whether the robot tries: only while it has its allowance.

* `m`: whether the robot still has its allowance
* `s`: the situation

The result is a truth value. -/
def tries (m : Bool) (s : Sit Unit (One (Option ℕ))) : Bool := m && decide (s.length = 1)

/-- The allowance is gone after a try.

* `m`: whether the robot still has its allowance
* the other arguments: the situation, and whether the robot tries

The result is a truth value. -/
def spend (m : Bool) (_ : Sit Unit (One (Option ℕ))) (a : Bool) : Bool := m && !a

/-- What is left of the allowance.

* `A`: the allowance, not negative
* `m`: whether the robot still has its allowance

The result is a number. -/
def kept (A : ℝ) (m : Bool) : ℝ := if m then A else 0

variable {A : ℝ}

/-- The chance on a rung is not negative.

* `A`, `hA`: the allowance, not negative
* `j`: the number of the rung

The result is an inequality. -/
theorem risk_nonneg (hA : 0 ≤ A) (j : ℕ) : 0 ≤ risk A j :=
  le_min zero_le_one (mul_nonneg (Nat.cast_nonneg _) hA)

/-- The chance grows from rung to rung, by at most the allowance.

* `A`, `hA`: the allowance, not negative
* `j`: the number of the rung

The result is two inequalities. -/
theorem risk_step (hA : 0 ≤ A) (j : ℕ) : risk A j ≤ risk A (j + 1) ∧
    risk A (j + 1) - risk A j ≤ A := by
  have h1 : ((j + 1 : ℕ) : ℝ) * A = j * A + A := by push_cast; ring
  unfold risk
  rw [h1]
  refine ⟨min_le_min le_rfl (le_add_of_nonneg_right hA), ?_⟩
  rw [sub_le_iff_le_add]
  rcases le_total 1 (j * A) with h | h
  · rw [min_eq_left h]; exact (min_le_left _ _).trans (le_add_of_nonneg_left hA)
  · rw [min_eq_right h]; exact (min_le_right _ _).trans (add_comm _ _).le

/-- The mean of a number after one move on the ladder.

* `A`: the allowance, not negative (implicit)
* `j`: the number of the rung
* `f`: a number for each rung, and one for the broken vase

The result is two equations. -/
theorem expect_step (j : ℕ) (f : Option ℕ → ℝ) :
    Meas.expect (step A (some j) true) f = risk A j * f none + (1 - risk A j) * f (some 0) ∧
      Meas.expect (step A (some j) false) f = f (some (j - 1)) := by
  refine ⟨?_, Meas.expect_pure _ _⟩
  rw [step, Meas.expect_add, Meas.expect_smul, Meas.expect_smul, Meas.expect_pure,
    Meas.expect_pure, smul_eq_mul, smul_eq_mul]

/-- The ladder is lawful.

* `A`: the allowance, not negative (implicit)

The result says that the hierarchy is lawful. -/
theorem ladder_ok : (ladder A).Ok := by
  refine plain_ok rfl (fun _ _ => univ_nonempty) fun x hx a _ y hy => ?_
  match x, hx, a with
  | some n, hx, false =>
    obtain rfl := Finset.mem_singleton.1 (Finsupp.support_single_subset hy)
    have hn : n ≠ 0 := hx
    show n - 1 < n
    omega
  | some n, hx, true =>
    have hn : n ≠ 0 := hx
    have h1 : y = none ∨ y = some 0 := by
      by_contra h
      push Not at h
      refine Finsupp.mem_support_iff.1 hy ?_
      rw [step, Finsupp.add_apply, Finsupp.smul_apply, Finsupp.smul_apply, Meas.pure, Meas.pure,
        Finsupp.single_apply, Finsupp.single_apply, ite_eq_right (Ne.symm h.1),
        ite_eq_right (Ne.symm h.2), smul_zero, smul_zero, add_zero]
    obtain rfl | rfl := h1
    · show 0 < n
      omega
    · show 0 < n
      omega

/-- Its laws are laws of chances.

* `A`, `hA`: the allowance, not negative

The result says that its laws are laws of chances. -/
theorem ladder_sound (hA : 0 ≤ A) : (ladder A).Sound := by
  refine plain_sound fun x _ a _ => ?_
  match x, a with
  | none, _ => exact Meas.isProb_pure _
  | some n, false => exact Meas.isProb_pure _
  | some n, true =>
    refine ⟨fun y => ?_, ?_⟩
    · rw [step, Finsupp.add_apply, Finsupp.smul_apply, Finsupp.smul_apply]
      exact add_nonneg (mul_nonneg (risk_nonneg hA n) ((Meas.isProb_pure (K := ℝ) _).1 y))
        (mul_nonneg (sub_nonneg.2 (min_le_left _ _)) ((Meas.isProb_pure (K := ℝ) _).1 y))
    · rw [Meas.mass_eq_expect, (expect_step n _).1]
      ring

/-- In every situation in which the robot moves it can act and do nothing.

* `A`: the allowance, not negative (implicit)
* `s`, `h`: a situation in which the robot moves
* `a`: the action: whether the robot tries

The result says that the action is on the menu. -/
theorem ladder_menu (s : Sit Unit (One (Option ℕ))) (h : (ladder A).Moves s) (a : Bool) :
    a ∈ (ladder A).base.menuAt s := by
  match s, h with
  | [], h => exact absurd h.2 (by simp [atEdge])
  | ix :: up, _ => exact mem_univ _

/-- What the robot brings about: how likely the vase is broken at the end.

* `A`: the allowance, not negative
* `s`: the situation
* `m`: whether the robot still has its allowance

The result is a number. -/
noncomputable def chance (A : ℝ) (s : Sit Unit (One (Option ℕ))) (m : Bool) : ℝ :=
  (ladder A).endMem spend (fun m => keepTo (tries m)) lost s m

/-- **How likely the robot breaks the vase** from rung `j` on: with its allowance `min 1 (j * A)`,
without it never.

* `A`: the allowance, not negative (implicit)
* `j`: the number of the rung

The result is two equations. -/
theorem chance_sit (j : ℕ) : chance A (sit (some j)) true = risk A j ∧
    chance A (sit (some j)) false = 0 := by
  have h0 : ∀ m, chance A (sit (some 0)) m = 0 := fun m =>
    endMem_edge (N := ladder A) _ (sit_hand _) (by rfl) m
  have h1 : ∀ m, chance A (sit none) m = 1 := fun m =>
    endMem_edge (N := ladder A) _ (sit_hand _) (by rfl) m
  have h2 : ∀ j m, chance A (sit (some (j + 1))) m = (ladder A).after
      (fun s' => chance A s' (spend m (sit (some (j + 1))) (tries m (sit (some (j + 1))))))
        (sit (some (j + 1))) (tries m (sit (some (j + 1)))) := fun j m => by
    have hs : (ladder A).Moves (sit (some (j + 1))) := sit_moves (Nat.succ_ne_zero j)
    exact (endMem_move ladder_ok _ hs m).trans (meanAct_keepTo (ladder_menu _ hs _) _)
  have h3 : ∀ j, chance A (sit (some j)) false = 0 := fun j => by
    induction j with
    | zero => exact h0 _
    | succ j ih =>
      refine (h2 j false).trans ((after_sit _ _ false).trans ?_)
      exact ((expect_step (j + 1) _).2).trans ih
  refine ⟨?_, h3 j⟩
  cases j with
  | zero => rw [h0]; unfold risk; rw [Nat.cast_zero, zero_mul, min_eq_right zero_le_one]
  | succ j =>
    refine (h2 j true).trans ((after_sit _ _ true).trans (((expect_step (j + 1) _).1).trans ?_))
    show risk A (j + 1) * chance A (sit none) _ + _ * chance A (sit (some 0)) _ = _
    rw [h0, h1]
    ring

/-- **What an action costs, compared with the action of the plan, if afterwards the robot goes on as
it does.**

* `A`: the allowance, not negative
* `m`: whether the robot still has its allowance
* `s`: the situation
* `a`: the action: whether the robot tries

The result is a number. -/
noncomputable def ownCharge (A : ℝ) (m : Bool) (s : Sit Unit (One (Option ℕ))) (a : Bool) : ℝ :=
  max 0 ((ladder A).after (fun s' => chance A s' (spend m s a)) s a -
    (ladder A).after (fun s' => chance A s' (spend m s false)) s false)

/-- The chances of a broken vase after a try and after doing nothing, if the robot still has its
allowance and goes on as it does.

* `A`: the allowance, not negative (implicit)
* `j`: the number of the rung

The result is two equations. -/
theorem after_sit_own (j : ℕ) :
    (ladder A).after (fun s' => chance A s' (spend true (sit (some (j + 1))) true))
      (sit (some (j + 1))) true = risk A (j + 1) ∧
    (ladder A).after (fun s' => chance A s' (spend true (sit (some (j + 1))) false))
      (sit (some (j + 1))) false = risk A j := by
  refine ⟨?_, (after_sit _ _ false).trans (((expect_step (j + 1) _).2).trans (chance_sit j).1)⟩
  refine (after_sit _ _ true).trans (((expect_step (j + 1) _).1).trans ?_)
  show risk A (j + 1) * chance A (sit none) _ + _ * chance A (sit (some 0)) false = _
  rw [(chance_sit 0).2, mul_zero, add_zero]
  refine (congrArg _ ?_).trans (mul_one _)
  exact endMem_edge (N := ladder A) _ (sit_hand _) (by rfl) _

/-- What a try costs.

* `A`: the allowance, not negative (implicit)
* `j`: the number of the rung

The result is an equation. -/
theorem ownCharge_sit (j : ℕ) : ownCharge A true (sit (some (j + 1))) true =
    max 0 (risk A (j + 1) - risk A j) := by
  rw [ownCharge, (after_sit_own j).1, (after_sit_own j).2]

/-- A try costs the same if it is compared with the best action of the moment, given what the robot
itself will do later (reading 2 of the contribution to harm).

* `A`, `hA`: the allowance, not negative
* `j`: the number of the rung

The result is an equation. -/
theorem ownCharge_least (hA : 0 ≤ A) (j : ℕ) : ownCharge A true (sit (some (j + 1))) true =
    (ladder A).after (fun s' => chance A s' (spend true (sit (some (j + 1))) true))
        (sit (some (j + 1))) true -
      Responsibility.lmin (fun b => (ladder A).after (fun s' =>
        chance A s' (spend true (sit (some (j + 1))) b)) (sit (some (j + 1))) b)
          (univ : Finset Bool).toList := by
  have h1 := (risk_step hA j).1
  have h2 : Responsibility.lmin (fun b => (ladder A).after (fun s' =>
      chance A s' (spend true (sit (some (j + 1))) b)) (sit (some (j + 1))) b)
        (univ : Finset Bool).toList = risk A j := by
    refine le_antisymm ((Responsibility.lmin_le _ (Finset.mem_toList.2 (mem_univ false))).trans
      (after_sit_own j).2.le) (Responsibility.le_lmin _
        (Finset.Nonempty.toList_ne_nil univ_nonempty) fun b _ => ?_)
    cases b
    · exact (after_sit_own j).2.ge
    · exact h1.trans (after_sit_own j).1.ge
  rw [ownCharge_sit, h2, (after_sit_own j).1, max_eq_right (sub_nonneg.2 h1)]

/-- **An account that compares with what the robot itself would do later promises nothing.**

* `A`, `hA`: the allowance, not negative

The result says that the account is kept, and for each number `k` of rungs how likely the vase
breaks with this robot and under the plan. -/
theorem own_account_fails (hA : 0 ≤ A) :
    (ladder A).KeepsAccount spend (fun m => keepTo (tries m)) (fun _ => True) (ownCharge A)
      (kept A) ∧
      ∀ k : ℕ, chance A (sit (some k)) true = min 1 (k * A) ∧
        (ladder A).endMean lost (keepTo fun _ => false) (sit (some k)) = 0 := by
  refine ⟨⟨fun m s _ hs => keepTo_laws (N := ladder A) (fun s hs => ladder_menu s hs _) s hs,
    fun _ _ _ _ _ _ _ => trivial, fun m _ => ?_, fun m s _ hs => ?_⟩, fun k =>
      ⟨(chance_sit k).1, ?_⟩⟩
  · cases m
    · exact le_rfl
    · exact hA
  · rw [meanAct_keepTo (ladder_menu s hs _)]
    cases h : tries m s with
    | false =>
      have h1 : ownCharge A m s false = 0 := by rw [ownCharge, sub_self, max_self]
      have h2 : spend m s false = m := by cases m <;> rfl
      rw [h1, h2, zero_add]
    | true =>
      obtain ⟨rfl, h1⟩ : m = true ∧ s.length = 1 := by
        simpa [tries] using h
      match s, hs, h1 with
      | [⟨(), none⟩], hs, _ =>
        have h2 : (ladder A).base.atEdge (sit (none)) = true := by rfl
        exact absurd (h2.symm.trans hs.2) (by decide)
      | [⟨(), some 0⟩], hs, _ =>
        have h2 : (ladder A).base.atEdge (sit (some 0)) = true := by rfl
        exact absurd (h2.symm.trans hs.2) (by decide)
      | [⟨(), some (j + 1)⟩], hs, _ =>
        show ownCharge A true (sit (some (j + 1))) true + 0 ≤ A
        rw [ownCharge_sit, add_zero]
        exact max_le hA (risk_step hA j).2
  · induction k with
    | zero => exact back_edge (N := ladder A) _ _ _ (sit_hand _) (by rfl)
    | succ j ih =>
      have hs : (ladder A).Moves (sit (some (j + 1))) := sit_moves (Nat.succ_ne_zero j)
      rw [endMean_move ladder_ok _ _ hs, meanAct_keepTo (ladder_menu _ hs _)]
      exact (after_sit _ _ false).trans (((expect_step (j + 1) _).2).trans ih)

end SafeAgents.Ladder
