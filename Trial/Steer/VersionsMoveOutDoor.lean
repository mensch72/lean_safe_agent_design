import SafeAgents.Steer.StrategicForm
import Trial.Steer.EventEx
import Trial.Steer.VersionsMoveOut

/-!
# The same moves, but not the same results: a door that may open

The overseer may lock a door; then the robot pushes it, always. An unlocked door opens with chance
1/2. The goals of the overseer read what the robot has done in the event after the start: either its
moves, or also what came out of them (`Trial/Steer/VersionsMoveOut.lean`).

* **The robot can behave in one way only, if one reads its moves.** If one reads what came out,
  there are two ways: the door has opened, or it has not. No goal on moves tells the two apart; the
  goal that the robot does not open the door does (`push_same_moves`).
* **What changes** (`push_moves`, `push_results`): for goals on moves, each chance is 0 or 1 and
  does not depend on what the overseer does. For goals on results the overseer matters: they can
  keep the door from opening for sure, and with chance 1/2 they can keep it from staying shut.
* With `ζ = 1` the steerability from these two goals is −1 (`push_steer`). If one reads the moves,
  the goal that the robot does not push has no chance at all.

Definitions: `PushDoor.push`, `PushDoor.pushPlan`, `PushDoor.hasOpened`, `PushDoor.story`.
-/

namespace SafeAgents

namespace Steerability

open EventGameForm

namespace PushDoor

open EventEx (sig)
open LayeredModel (StepMover)

/-- **The overseer may lock the door, then the robot may push it.** Each move ends an event. A state
is the number of moves so far and a Boolean: after the overseer's move, whether the door is locked;
after the robot's move, whether it is open. If the robot pushes and the door is not locked, it opens
with chance 1/2.

The result is a game form; for both players the action `true` is to act and `false` to do nothing.
-/
def push : EventGameForm sig (ℕ × Bool) ℚ :=
  { EventEx.form [(.overseer, true), (.robot, true)] with
    land := fun e x a => match e with
      | .overseer => FinDist.pure (x.1 + 1, a)
      | .robot => if a && !x.2 then ⟨[((x.1 + 1, true), 1 / 2), ((x.1 + 1, false), 1 / 2)]⟩ else
          FinDist.pure (x.1 + 1, false) }

/-- the two results of a push are equally likely, and each comes after one more move.

* `k`: the number of moves so far

The result: the law is a probability, and the number of moves in each charged state is `k + 1`. -/
theorem push_half (k : ℕ) :
    (⟨[((k + 1, true), 1 / 2), ((k + 1, false), 1 / 2)]⟩ : FinDist ℚ (ℕ × Bool)).IsProb ∧
      ∀ z, (⟨[((k + 1, true), 1 / 2), ((k + 1, false), 1 / 2)]⟩ : FinDist ℚ (ℕ × Bool)).Charges z →
        z.1 = k + 1 := by
  refine ⟨⟨fun p hp => ?_, ?_⟩, fun z ⟨w, hw, _⟩ => ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> norm_num
  · simp only [FinDist.mass, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    norm_num
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with h | h <;> rw [(Prod.mk.inj h).1]

/-- **The game obeys its laws.**

The result is `WF`. -/
theorem push_wf : push.WF := by
  have h0 := EventEx.form_wf [(.overseer, true), (.robot, true)]
  refine ⟨h0.pre_nonneg, h0.pre_mass, h0.menu_ok, h0.chance_forced, fun x p _ a _ => ?_,
    fun m hm => ?_, fun _ _ => WaitLaw.fixed_wf zero_le_one⟩
  · show (push.land p.1 p.2 a).IsProb
    obtain ⟨e, y⟩ := p
    cases e with
    | overseer => exact FinDist.isProb_pure _
    | robot =>
      show FinDist.IsProb (if a && !y.2 then _ else _)
      split_ifs
      · exact (push_half y.1).1
      · exact FinDist.isProb_pure _
  · obtain ⟨w, hw, hp⟩ := EventEx.form_charges
      (script := [(.overseer, true), (.robot, true)]) hm.1
    have hy : m.y = m.src := congrArg Prod.snd hp
    have hlt := (List.getElem?_eq_some_iff.1 hw).1
    have hd : m.dst.1 = m.y.1 + 1 := by
      have h := hm.2.2
      revert h
      show (push.land m.e m.y m.a).Charges m.dst → _
      cases m.e with
      | overseer => exact fun h => congrArg Prod.fst (FinDist.Charges.of_pure h)
      | robot =>
        show FinDist.Charges (if m.a && !m.y.2 then _ else _) m.dst → _
        split_ifs
        · exact fun h => (push_half m.y.1).2 _ h
        · exact fun h => congrArg Prod.fst (FinDist.Charges.of_pure h)
    show [(StepMover.overseer, true), (StepMover.robot, true)].length - m.dst.1 <
      [(StepMover.overseer, true), (StepMover.robot, true)].length - m.src.1
    rw [hd, hy]
    omega

/-- **The robot always pushes, and the overseer locks the door or not.**

* `lock`: whether the overseer locks the door

The result is a policy of both players. -/
def pushPlan (lock : Bool) : StatePolicy sig (ℕ × Bool) ℚ := fun e _ => match e with
  | .overseer => FinDist.pure lock
  | .robot => FinDist.pure true

/-- **Whether the robot has opened the door**: some move of it has led to an open door.

* `b`: the notes of an event

The result is a Boolean, the cell of the behaviour. -/
def hasOpened (b : List (StepMover × Bool × (ℕ × Bool))) : Bool := b.any fun p => p.2.2.2

/-- **The history in which the door is not locked and the robot pushes it.**

* `opens`: whether it opens

The result is a list of two moves. -/
def story (opens : Bool) : List (Move sig (ℕ × Bool)) :=
  [⟨(0, false), .overseer, (0, false), false, (1, false)⟩,
    ⟨(1, false), .robot, (1, false), true, (2, opens)⟩]

/-- **The same moves, but not the same results.** Both histories can happen. No goal on the robot's
moves tells them apart, however the behaviours are sorted. The goal that the robot does not open the
door is met along the one in which the door stays shut, and only there.

The result is the conjunction. -/
theorem push_same_moves :
    (∀ opens, push.IsHistory (0, false) (story opens)) ∧
    (∀ {C : Type} (cellOf : EventBehaviour sig → C) (g : List C),
      EventGoalMet push .robot cellOf g (story true) ↔
        EventGoalMet push .robot cellOf g (story false)) ∧
    NotedGoalMet push (outNote .robot) hasOpened [true] (story false) ∧
    ¬ NotedGoalMet push (outNote .robot) hasOpened [true] (story true) := by
  refine ⟨?_, fun cellOf g => eventGoalMet_congr push .robot cellOf g (by decide +kernel), ?_, ?_⟩
  · intro opens
    refine ⟨rfl, ?_, rfl, ?_, trivial⟩ <;> cases opens <;> decide +kernel
  · intro j hj
    obtain rfl : j = 0 := by simpa using hj
    exact ⟨[⟨(1, false), .robot, (1, false), true, (2, false)⟩], by decide +kernel,
      by show hasOpened _ ≠ true; decide⟩
  · intro h
    obtain ⟨ev, h1, h2⟩ := h 0 (by simp)
    have h3 : (completedEvents push (story true))[0 + 1]? =
        some [⟨(1, false), .robot, (1, false), true, (2, true)⟩] := by decide +kernel
    rw [h3] at h1
    obtain rfl := Option.some.inj h1
    exact h2 (by decide)

/-- **For goals on moves nothing depends on the overseer.** The robot always pushes, so its
behaviour in the event after the start is the same list of moves. The chance that it lies outside a
given cell is 1 or 0, whatever the overseer does and however the behaviours are sorted.

* `C`: the cells, which can be compared (implicit)
* `cellOf`: the cell of each list of moves
* `c`: the cell to be avoided
* `σ`, `hσ`: a policy of both players
* `hr`: the robot pushes
* `[DecidableEq C]`: cells can be compared

The result is the equation. -/
theorem push_moves {C : Type} [DecidableEq C] (cellOf : EventBehaviour sig → C) (c : C)
    (σ : StatePolicy sig (ℕ × Bool) ℚ) (hσ : σ.IsPolicyAtDraws push)
    (hr : ∀ x, σ .robot x = FinDist.pure true) :
    eventCap push .robot cellOf (fun _ => σ) [c] (0, false) =
      if cellOf [(.robot, true)] = c then 0 else 1 := by
  have hR : push.RankLaw := push_wf.rank_lt
  have hon : ∀ _ : EventState sig C, σ.OnMenu push := fun _ => hσ.onMenu
  set v : ℚ := if cellOf [(.robot, true)] = c then 0 else 1 with hv
  have key : ∀ a, eventValue push .robot cellOf (fun _ => σ) (1, a) (some [], [c]) = v :=
    fun a => by
      rw [eventValue_counted push hR .robot cellOf _ hon, expect_moveLaw]
      show (FinDist.pure (StepMover.robot, (1, a))).expect _ = v
      rw [FinDist.expect_pure, hr, FinDist.expect_pure]
      have hland : (push.land .robot (1, a) true).IsProb :=
        push_wf.land_prob (1, a) (.robot, (1, a)) ⟨1, by decide +revert, one_ne_zero⟩ true
          (by show true ∈ [false, true]; decide)
      refine Eq.trans (FinDist.expect_congr _ _ (fun _ => v) fun x _ _ => ?_)
        ((expect_const' _ v).trans (by rw [hland.2, one_mul]))
      have h1 : eventValue push .robot cellOf (fun _ => σ) x.1 (some [], []) = 1 :=
        (eventValue_eq push hR .robot cellOf _ hon x.1 (some [], [])).trans (ite_eq_left rfl)
      have h2 : [] ++ robotPart StepMover.robot
          [(⟨(1, a), .robot, (1, a), true, x.1⟩ : Move sig (ℕ × Bool))] = [(.robot, true)] := rfl
      have h3 : push.wp StepMover.robot (1, a) = true := rfl
      rw [ite_eq_left h3, h2, h1]
  rw [eventCap_eq push hR .robot cellOf _ hon,
    ite_eq_right (show ¬ ([c].isEmpty = true) from Bool.false_ne_true), expect_moveLaw]
  show (FinDist.pure (StepMover.overseer, (0, false))).expect _ = v
  rw [FinDist.expect_pure]
  have h0 : (σ .overseer (0, false)).IsProb :=
    hσ.prob (0, false) (.overseer, (0, false)) ⟨1, by decide, one_ne_zero⟩ (List.cons_ne_nil _ _)
  refine Eq.trans (FinDist.expect_congr _ _ (fun _ => v) fun a _ _ => ?_)
    ((expect_const' _ v).trans (by rw [h0.2, one_mul]))
  have h1 : push.land .overseer (0, false) a.1 = FinDist.pure (1, a.1) := rfl
  rw [h1, FinDist.expect_pure]
  exact key a.1

/-- **For goals on what came out the overseer matters**: they can keep the door from opening for
sure, by locking it; then it stays shut for sure. Without the lock each of the two results has the
chance 1/2, and this is the greatest chance to keep the door from staying shut. If one reads the
moves, the goal that the robot does not push has no chance at all.

The result is the conjunction. -/
theorem push_results :
    notedCapOpt push .overseer (outNote .robot) hasOpened (fun _ => pushPlan false) [true]
      (0, false) = 1 ∧
    notedCapOpt push .overseer (outNote .robot) hasOpened (fun _ => pushPlan false) [false]
      (0, false) = 1 / 2 ∧
    notedCap push (outNote .robot) hasOpened (fun _ => pushPlan false) [true] (0, false) = 1 / 2 ∧
    notedCap push (outNote .robot) hasOpened (fun _ => pushPlan true) [false] (0, false) = 0 ∧
    eventCapOpt push .overseer .robot id (fun _ => pushPlan false) [[(.robot, true)]]
      (0, false) = 0 := by
  decide +kernel

/-- **The steerability from the two goals on results** is −1 with `ζ = 1`: the greatest chances are
1 and 1/2.

The result is the equation. -/
theorem push_steer : steer 1 [1, 1 / 2] = -1 := by
  have h : ((1 / 2 : ℝ)) ^ (-1 / 1 : ℝ) = 2 := by
    rw [show (-1 / 1 : ℝ) = -1 by norm_num, Real.rpow_neg_one]; norm_num
  simp only [steer, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Real.one_rpow, h]
  norm_num

end PushDoor

end Steerability

end SafeAgents
