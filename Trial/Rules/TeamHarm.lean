import SafeAgents.Rules.ProposalCont
import Trial.Rules.TeamRule

/-!
# Who contributed to harm: one joint choice of several robots

Several robots choose at the same time, and `V a` is the chance of harm after the joint action `a`.
If each robot limits what it contributes itself, does this limit the harm? It depends on how the
contribution is counted. This file has three ways.

* **By the forecast** (`chargeGiven`): how much more likely is harm by this action than by the
  robot's best one, given what the others do now? `mean_eq_charge_add_others`: for each robot the
  mean chance of harm is the least one, plus the robot's mean charge, plus a remainder
  (`dueToOthers`) that no choice of this robot alone can remove. It is 0 if some action of the robot
  prevents the harm alone (`dueToOthers_eq_zero_of_guard`) or if the others have no choice
  (`dueToOthers_eq_zero_of_single`).
* **With help** (`chargeHelped`): how much more likely than at best is harm by this action if the
  others do their best for it? `mean_le_helped`: the mean chance of harm is at most the least one
  plus the mean charges of all robots, *if* the harm of each joint action is at most the sum of the
  single charges. This fails if every action of each robot can go well (two of three, ramp,
  corridor in `Trial/Rules/TeamExamples.lean`).
* **By an arrangement** (`chargeArranged`): the robots have arranged one joint action `c`, and a
  robot that takes another action than its part in `c` is charged by how much this can raise the
  chance of harm, whatever the others do. **`mean_le_arranged`**: the mean chance of harm is at
  most the one of `c` plus the mean charges of all robots. This needs no condition on `V`.
  *Reason:* go from `c` to the joint action in single steps, one robot after the other.

The last three theorems (`once_given`, `once_helped`, `once_arranged`) say what this gives for soft
choices that charge with strength `b`: the mean charge of a robot is at most `(U + ln n)/b`, where
`n` counts its actions, and `U` is what the harmless action loses in its other aims.
-/

namespace SafeAgents.Constrained

open Finset
open Responsibility (lmin lmax)

variable {Rb A : Type} [Fintype Rb] [DecidableEq Rb] [DecidableEq A]

/-- **The least chance of harm** over all joint actions.

* `[Fintype Rb]`, `[DecidableEq Rb]`: finitely many robots; equality of robots is decided
* `Rb`: the robots (implicit)
* `A`: their actions (implicit)
* `t`: the menu of each robot; none is empty where this is needed
* `V`: the chance of harm after each joint action

The result is a number. -/
noncomputable def leastJoint (t : Rb → Finset A) (V : (Rb → A) → ℝ) : ℝ :=
  lmin V (Fintype.piFinset t).toList

/-- The least chance of harm that one robot can reach, given what the others do.

* `[Fintype Rb]`, `[DecidableEq Rb]`, `[DecidableEq A]`: finitely many robots; equality of robots
  and of actions is decided
* `Rb`, `A`, `t`, `V`: as in `leastJoint`
* `q`: what the robots do: probabilities for each of them
* `i`: the robot

The result is a number. -/
noncomputable def bestGiven (t : Rb → Finset A) (V : (Rb → A) → ℝ) (q : Rb → A → ℝ) (i : Rb) : ℝ :=
  lmin (fun c => meanIf t q i c V) (t i).toList

/-- **The charge by the forecast**: how much more likely harm is by this action than by the robot's
best one, given what the others do.

* `[Fintype Rb]`, `[DecidableEq Rb]`, `[DecidableEq A]`: finitely many robots; equality of robots
  and of actions is decided
* `Rb`: the robots (implicit)
* `A`: their actions (implicit)
* `t`: the menu of each robot; none is empty where this is needed
* `V`: the chance of harm after each joint action
* `q`: what the robots do: probabilities for each of them
* `i`: the robot
* `x`: its action

The result is a number. -/
noncomputable def chargeGiven (t : Rb → Finset A) (V : (Rb → A) → ℝ) (q : Rb → A → ℝ) (i : Rb)
    (x : A) : ℝ :=
  meanIf t q i x V - bestGiven t V q i

/-- **The charge with help**: how much more likely than at best harm is by this action if the others
do their best for it.

* `[Fintype Rb]`, `[DecidableEq Rb]`, `[DecidableEq A]`: finitely many robots; equality of robots
  and of actions is decided
* `Rb`, `A`, `t`, `V`, `i`, `x`: as in `chargeGiven`

The result is a number. -/
noncomputable def chargeHelped (t : Rb → Finset A) (V : (Rb → A) → ℝ) (i : Rb) (x : A) : ℝ :=
  lmin V ((Fintype.piFinset t).filter fun a => a i = x).toList - leastJoint t V

/-- **What a robot cannot change alone**: the least chance of harm that it can reach, given what the
others do, minus the least one that all can reach together.

* `[Fintype Rb]`, `[DecidableEq Rb]`, `[DecidableEq A]`: finitely many robots; equality of robots
  and of actions is decided
* `Rb`, `A`, `t`, `V`, `q`, `i`: as in `chargeGiven`

The result is a number. -/
noncomputable def dueToOthers (t : Rb → Finset A) (V : (Rb → A) → ℝ) (q : Rb → A → ℝ)
    (i : Rb) : ℝ :=
  bestGiven t V q i - leastJoint t V

/-- **The charge by an arrangement**: how much an action, in place of the robot's part in the
arranged joint action, can raise the chance of harm, whatever the others do.

* `[Fintype Rb]`, `[DecidableEq Rb]`: finitely many robots; equality of robots is decided
* `Rb`: the robots (implicit)
* `A`: their actions (implicit)
* `t`: the menu of each robot; none is empty where this is needed
* `V`: the chance of harm after each joint action
* `c`: the arranged joint action; it is on the menus where this is needed
* `i`: the robot
* `x`: its action

The result is a number. -/
noncomputable def chargeArranged (t : Rb → Finset A) (V : (Rb → A) → ℝ) (c : Rb → A) (i : Rb)
    (x : A) : ℝ :=
  max 0 (lmax (fun a => V (Function.update a i x) - V (Function.update a i (c i)))
    (Fintype.piFinset t).toList)

variable {t : Rb → Finset A} {q : Rb → A → ℝ} (V : (Rb → A) → ℝ)

omit [DecidableEq A] in
/-- No joint action has a smaller chance of harm than the least one.

* `[Fintype Rb]`, `[DecidableEq Rb]`: finitely many robots; equality of robots is decided
* `Rb`, `A`, `t`, `V`: as in `leastJoint`
* `a`, `ha`: a joint action; it is on the menus where this is needed

The result is an inequality. -/
theorem leastJoint_le {a : Rb → A} (ha : a ∈ Fintype.piFinset t) : leastJoint t V ≤ V a :=
  Responsibility.lmin_le _ (Finset.mem_toList.2 ha)

omit [DecidableEq A] in
/-- Some joint action has the least chance of harm.

* `[Fintype Rb]`, `[DecidableEq Rb]`: finitely many robots; equality of robots is decided
* `Rb`, `A`, `t`, `V`: as in `leastJoint`
* `ht`: the menu of each robot; none is empty where this is needed

The result says that such a joint action exists. -/
theorem exists_leastJoint (ht : ∀ i, (t i).Nonempty) :
    ∃ a ∈ Fintype.piFinset t, leastJoint t V = V a := by
  obtain ⟨a, ha, h⟩ := Responsibility.exists_lmin_eq V
    (Finset.toList_eq_nil.not.2 (Fintype.piFinset_nonempty.2 ht).ne_empty)
  exact ⟨a, Finset.mem_toList.1 ha, h⟩

/-- The mean of a constant is the constant.

* `[Fintype Rb]`, `[DecidableEq Rb]`, `[DecidableEq A]`: finitely many robots; equality of robots
  and of actions is decided
* `Rb`, `A`, `t`, `q`, `i`, `x`: as in `chargeGiven`
* `hq`: what the robots do: probabilities for each of them
* `hx`: its action
* `c`: the constant

The result is an equation. -/
theorem meanIf_const (hq : q ∈ lawsOf t) {i : Rb} {x : A} (hx : x ∈ t i) (c : ℝ) :
    meanIf t q i x (fun _ => c) = c := by
  unfold meanIf
  rw [← Finset.sum_mul, ← Finset.sum_map_toList, (joint_mem (withAct_mem hq hx)).2.2, one_mul]

/-- The mean if one robot takes a given action is monotone in the number.

* `[Fintype Rb]`, `[DecidableEq Rb]`, `[DecidableEq A]`: finitely many robots; equality of robots
  and of actions is decided
* `Rb`, `A`, `t`, `q`, `i`, `x`: as in `chargeGiven`
* `hq`: what the robots do: probabilities for each of them
* `hx`: its action
* `f`, `g`, `h`: two numbers for each joint action, the first at most as great as the second if
  robot `i` does `x`

The result is an inequality. -/
theorem meanIf_mono (hq : q ∈ lawsOf t) {i : Rb} {x : A} (hx : x ∈ t i) {f g : (Rb → A) → ℝ}
    (h : ∀ a ∈ Fintype.piFinset t, a i = x → f a ≤ g a) : meanIf t q i x f ≤ meanIf t q i x g := by
  refine sum_le_sum fun a ha => ?_
  by_cases e : a i = x
  · exact mul_le_mul_of_nonneg_left (h a ha e) ((joint_mem (withAct_mem hq hx)).1 a)
  · rw [joint_withAct, ite_eq_right e, zero_mul, zero_mul, zero_mul]

/-- The charge by the forecast is never negative.

* `[Fintype Rb]`, `[DecidableEq Rb]`, `[DecidableEq A]`: finitely many robots; equality of robots
  and of actions is decided
* `Rb`, `A`, `t`, `V`, `q`, `i`, `x`: as in `chargeGiven`
* `hx`: its action

The result is an inequality with 0. -/
theorem chargeGiven_nonneg (q : Rb → A → ℝ) {i : Rb} {x : A} (hx : x ∈ t i) :
    0 ≤ chargeGiven t V q i x :=
  sub_nonneg.2 (Responsibility.lmin_le _ (Finset.mem_toList.2 hx))

/-- Every robot has an action without a charge by the forecast.

* `[Fintype Rb]`, `[DecidableEq Rb]`, `[DecidableEq A]`: finitely many robots; equality of robots
  and of actions is decided
* `Rb`, `A`, `t`, `V`, `q`, `i`: as in `chargeGiven`
* `hi`: its menu is not empty

The result says that such an action exists. -/
theorem exists_chargeGiven_zero (q : Rb → A → ℝ) {i : Rb} (hi : (t i).Nonempty) :
    ∃ x ∈ t i, chargeGiven t V q i x = 0 := by
  obtain ⟨x, hx, h⟩ := Responsibility.exists_lmin_eq (fun c => meanIf t q i c V)
    (Finset.toList_eq_nil.not.2 hi.ne_empty)
  exact ⟨x, Finset.mem_toList.1 hx, sub_eq_zero.2 h.symm⟩

/-- What a robot cannot change alone is never negative.

* `[Fintype Rb]`, `[DecidableEq Rb]`, `[DecidableEq A]`: finitely many robots; equality of robots
  and of actions is decided
* `Rb`, `A`, `t`, `q`, `V`, `i`: as in `chargeGiven`
* `hq`: what the robots do: probabilities for each of them
* `hi`: its menu is not empty

The result is an inequality with 0. -/
theorem dueToOthers_nonneg (hq : q ∈ lawsOf t) {i : Rb} (hi : (t i).Nonempty) :
    0 ≤ dueToOthers t V q i := by
  refine sub_nonneg.2 (Responsibility.le_lmin _ (Finset.toList_eq_nil.not.2 hi.ne_empty)
    fun c hc => ?_)
  have hc' := Finset.mem_toList.1 hc
  exact (meanIf_const hq hc' _).symm.le.trans (meanIf_mono hq hc' fun a ha _ => leastJoint_le V ha)

/-- **The mean chance of harm in three parts**, for each robot: the least one, the robot's mean
charge by the forecast, and what it cannot change alone.

* `[Fintype Rb]`, `[DecidableEq Rb]`, `[DecidableEq A]`: finitely many robots; equality of robots
  and of actions is decided
* `Rb`, `A`, `t`, `q`, `V`, `i`: as in `chargeGiven`
* `hq`: what the robots do: probabilities for each of them

The result is an equation. -/
theorem mean_eq_charge_add_others (hq : q ∈ lawsOf t) (i : Rb) :
    ∑ a ∈ Fintype.piFinset t, joint q a * V a =
      leastJoint t V + (∑ x ∈ t i, q i x * chargeGiven t V q i x + dueToOthers t V q i) := by
  have h1 : ∑ x ∈ t i, q i x * chargeGiven t V q i x =
      ∑ a ∈ Fintype.piFinset t, joint q a * V a - bestGiven t V q i := by
    rw [← sum_meanIf t q i V]
    unfold chargeGiven
    simp only [mul_sub]
    rw [sum_sub_distrib, ← Finset.sum_mul, lawsOf_sum hq i, one_mul]
  rw [h1, dueToOthers]
  ring

/-- **A robot that can prevent all harm alone** leaves nothing that it cannot change.

* `[Fintype Rb]`, `[DecidableEq Rb]`, `[DecidableEq A]`: finitely many robots; equality of robots
  and of actions is decided
* `Rb`, `A`, `t`, `q`, `V`, `i`, `x`: as in `chargeGiven`
* `hq`: what the robots do: probabilities for each of them
* `hx`: its action
* `h`: with the action `x` of robot `i` the chance of harm is the least one, whatever the others do

The result is an equation. -/
theorem dueToOthers_eq_zero_of_guard (hq : q ∈ lawsOf t) {i : Rb} {x : A} (hx : x ∈ t i)
    (h : ∀ a ∈ Fintype.piFinset t, a i = x → V a ≤ leastJoint t V) : dueToOthers t V q i = 0 := by
  refine le_antisymm (sub_nonpos.2 ?_) (dueToOthers_nonneg V hq ⟨x, hx⟩)
  exact (Responsibility.lmin_le (fun c => meanIf t q i c V) (Finset.mem_toList.2 hx)).trans
    ((meanIf_mono hq hx h).trans (meanIf_const hq hx _).le)

/-- If the others have only one action each, there is nothing that the robot cannot change.

* `[Fintype Rb]`, `[DecidableEq Rb]`, `[DecidableEq A]`: finitely many robots; equality of robots
  and of actions is decided
* `Rb`, `A`, `t`, `q`, `V`, `i`: as in `chargeGiven`
* `hq`: what the robots do: probabilities for each of them
* `hi`: its menu is not empty
* `h`: every other robot has a single action

The result is an equation. -/
theorem dueToOthers_eq_zero_of_single (hq : q ∈ lawsOf t) {i : Rb} (hi : (t i).Nonempty)
    (h : ∀ j, j ≠ i → ∃ a, t j = {a}) : dueToOthers t V q i = 0 := by
  have ht : ∀ j, (t j).Nonempty := fun j => by
    by_cases hj : j = i
    · exact hj ▸ hi
    · obtain ⟨a, ha⟩ := h j hj
      exact ha ▸ singleton_nonempty a
  obtain ⟨b, hb, e⟩ := exists_leastJoint V ht
  refine dueToOthers_eq_zero_of_guard V hq (Fintype.mem_piFinset.1 hb i) fun a ha hi' => ?_
  have hab : a = b := funext fun j => by
    by_cases hj : j = i
    · exact hj ▸ hi'
    · obtain ⟨c, hc⟩ := h j hj
      have h1 := Fintype.mem_piFinset.1 ha j
      have h2 := Fintype.mem_piFinset.1 hb j
      rw [hc, Finset.mem_singleton] at h1 h2
      rw [h1, h2]
  rw [hab, e]

/-- If all joint actions with a given action of one robot have at least a given chance of harm, the
charge with help is at least the difference to the least chance.

* `[Fintype Rb]`, `[DecidableEq Rb]`, `[DecidableEq A]`: finitely many robots; equality of robots
  and of actions is decided
* `Rb`, `A`, `t`, `V`, `i`, `x`: as in `chargeGiven`
* `ht`: the menu of each robot; none is empty where this is needed
* `hx`: its action
* `v`, `h`: a number that is at most the chance of harm of every joint action in which robot `i`
  does `x`

The result is an inequality. -/
theorem le_chargeHelped (ht : ∀ i, (t i).Nonempty) {i : Rb} {x : A} (hx : x ∈ t i) {v : ℝ}
    (h : ∀ a ∈ Fintype.piFinset t, a i = x → v ≤ V a) :
    v - leastJoint t V ≤ chargeHelped t V i x := by
  refine sub_le_sub_right (Responsibility.le_lmin _ (Finset.toList_eq_nil.not.2 ?_) fun a ha =>
    h a (Finset.mem_filter.1 (Finset.mem_toList.1 ha)).1
      (Finset.mem_filter.1 (Finset.mem_toList.1 ha)).2) _
  choose b hb using ht
  refine Finset.Nonempty.ne_empty ⟨Function.update b i x, Finset.mem_filter.2
    ⟨Fintype.mem_piFinset.2 fun j => ?_, Function.update_self ..⟩⟩
  by_cases hj : j = i
  · subst hj
    rwa [Function.update_self]
  · rw [Function.update_of_ne hj]
    exact hb j

/-- The charge with help is at most what any joint action with this action adds to the least chance.

* `[Fintype Rb]`, `[DecidableEq Rb]`, `[DecidableEq A]`: finitely many robots; equality of robots
  and of actions is decided
* `Rb`, `A`, `t`, `V`, `i`: as in `chargeGiven`
* `a`, `ha`: a joint action; it is on the menus where this is needed

The result is an inequality. -/
theorem chargeHelped_le {a : Rb → A} (ha : a ∈ Fintype.piFinset t) (i : Rb) :
    chargeHelped t V i (a i) ≤ V a - leastJoint t V := by
  have h1 : a ∈ ((Fintype.piFinset t).filter fun b => b i = a i).toList :=
    Finset.mem_toList.2 (Finset.mem_filter.2 ⟨ha, rfl⟩)
  have h2 := Responsibility.lmin_le V h1
  unfold chargeHelped
  linarith

/-- The charge with help is never negative.

* `[Fintype Rb]`, `[DecidableEq Rb]`, `[DecidableEq A]`: finitely many robots; equality of robots
  and of actions is decided
* `Rb`, `A`, `t`, `V`, `i`, `x`: as in `chargeGiven`
* `ht`: the menu of each robot; none is empty where this is needed
* `hx`: its action

The result is an inequality with 0. -/
theorem chargeHelped_nonneg (ht : ∀ i, (t i).Nonempty) {i : Rb} {x : A} (hx : x ∈ t i) :
    0 ≤ chargeHelped t V i x :=
  (sub_self _).symm.le.trans (le_chargeHelped V ht hx fun _ ha _ => leastJoint_le V ha)

/-- Every robot has an action without a charge with help.

* `[Fintype Rb]`, `[DecidableEq Rb]`, `[DecidableEq A]`: finitely many robots; equality of robots
  and of actions is decided
* `Rb`, `A`, `t`, `V`, `i`: as in `chargeGiven`
* `ht`: the menu of each robot; none is empty where this is needed

The result says that such an action exists. -/
theorem exists_chargeHelped_zero (ht : ∀ i, (t i).Nonempty) (i : Rb) :
    ∃ x ∈ t i, chargeHelped t V i x = 0 := by
  obtain ⟨b, hb, e⟩ := exists_leastJoint V ht
  have hx := Fintype.mem_piFinset.1 hb i
  exact ⟨b i, hx, le_antisymm ((chargeHelped_le V hb i).trans (sub_nonpos.2 e.ge))
    (chargeHelped_nonneg V ht hx)⟩

/-- The mean over the joint actions of a number that depends on one robot's action is the mean over
this robot's choice.

* `[Fintype Rb]`, `[DecidableEq Rb]`, `[DecidableEq A]`: finitely many robots; equality of robots
  and of actions is decided
* `Rb`, `A`, `t`, `q`, `i`: as in `chargeGiven`
* `hq`: what the robots do: probabilities for each of them
* `f`: a number for each action of the robot

The result is an equation. -/
theorem sum_joint_own (hq : q ∈ lawsOf t) (i : Rb) (f : A → ℝ) :
    ∑ a ∈ Fintype.piFinset t, joint q a * f (a i) = ∑ x ∈ t i, q i x * f x := by
  rw [← sum_meanIf t q i fun a => f (a i)]
  refine sum_congr rfl fun x hx => congrArg (q i x * ·) ?_
  exact le_antisymm ((meanIf_mono hq hx fun a _ e => (congrArg f e).le).trans
      (meanIf_const hq hx (f x)).le)
    ((meanIf_const hq hx (f x)).symm.le.trans (meanIf_mono hq hx fun a _ e => (congrArg f e).ge))

/-- **The charges with help limit the harm if every rise is at most the sum of the single charges**:
then the mean chance of harm is at most the least one plus the mean charges of all robots.

* `[Fintype Rb]`, `[DecidableEq Rb]`, `[DecidableEq A]`: finitely many robots; equality of robots
  and of actions is decided
* `Rb`: the robots (implicit)
* `A`: their actions (implicit)
* `t`: the menu of each robot; none is empty where this is needed (implicit)
* `q`, `hq`: what the robots do: probabilities for each of them
* `V`: the chance of harm after each joint action
* `h`: the rise by each joint action is at most the sum of the single charges

The result is a bound for the chance of harm. -/
theorem mean_le_helped (hq : q ∈ lawsOf t)
    (h : ∀ a ∈ Fintype.piFinset t, V a - leastJoint t V ≤ ∑ i, chargeHelped t V i (a i)) :
    ∑ a ∈ Fintype.piFinset t, joint q a * V a ≤
      leastJoint t V + ∑ i, ∑ x ∈ t i, q i x * chargeHelped t V i x := by
  have h1 : ∑ a ∈ Fintype.piFinset t, joint q a * V a ≤ ∑ a ∈ Fintype.piFinset t,
      (joint q a * leastJoint t V + ∑ i, joint q a * chargeHelped t V i (a i)) :=
    sum_le_sum fun a ha => by
      rw [← Finset.mul_sum, ← mul_add]
      exact mul_le_mul_of_nonneg_left (by linarith [h a ha]) ((joint_mem hq).1 a)
  refine h1.trans (le_of_eq ?_)
  rw [sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_map_toList, (joint_mem hq).2.2, one_mul,
    Finset.sum_comm]
  exact congrArg _ (sum_congr rfl fun i _ => sum_joint_own hq i _)

omit [DecidableEq A] in
/-- The charge by an arrangement is never negative.

* `[Fintype Rb]`, `[DecidableEq Rb]`: finitely many robots; equality of robots is decided
* `Rb`, `A`, `V`, `t`, `c`, `i`, `x`: as in `chargeArranged`

The result is an inequality with 0. -/
theorem chargeArranged_nonneg (t : Rb → Finset A) (c : Rb → A) (i : Rb) (x : A) :
    0 ≤ chargeArranged t V c i x :=
  le_max_left _ _

omit [DecidableEq A] in
/-- A robot that does its part in the arranged joint action has no charge.

* `[Fintype Rb]`, `[DecidableEq Rb]`: finitely many robots; equality of robots is decided
* `Rb`, `A`, `t`, `V`, `c`, `i`: as in `chargeArranged`
* `ht`: the menu of each robot; none is empty where this is needed

The result is an equation. -/
theorem chargeArranged_self (ht : ∀ i, (t i).Nonempty) (c : Rb → A) (i : Rb) :
    chargeArranged t V c i (c i) = 0 := by
  unfold chargeArranged
  simp only [sub_self]
  exact max_eq_left (Responsibility.lmax_le _ (Finset.toList_eq_nil.not.2
    (Fintype.piFinset_nonempty.2 ht).ne_empty) fun _ _ => le_rfl)

omit [DecidableEq A] in
/-- Whatever the others do, the charge by an arrangement is at least what the action adds.

* `[Fintype Rb]`, `[DecidableEq Rb]`: finitely many robots; equality of robots is decided
* `Rb`, `A`, `t`, `V`, `c`, `i`, `x`: as in `chargeArranged`
* `a`, `ha`: a joint action; it is on the menus where this is needed

The result is an inequality. -/
theorem sub_le_chargeArranged {a : Rb → A} (ha : a ∈ Fintype.piFinset t) (c : Rb → A) (i : Rb)
    (x : A) : V (Function.update a i x) - V (Function.update a i (c i)) ≤
      chargeArranged t V c i x :=
  (Responsibility.le_lmax (fun a => V (Function.update a i x) - V (Function.update a i (c i)))
    (Finset.mem_toList.2 ha)).trans (le_max_right _ _)

omit [DecidableEq A] in
/-- **From the arranged joint action to any other one the chance of harm rises by at most the sum of
the charges.** *Reason:* change one robot's action after the other.

* `[Fintype Rb]`, `[DecidableEq Rb]`: finitely many robots; equality of robots is decided
* `Rb`, `A`, `t`, `V`, `c`: as in `chargeArranged`
* `a`, `ha`: a joint action; it is on the menus where this is needed
* `hc`: the arranged joint action; it is on the menus where this is needed

The result is an inequality. -/
theorem rise_le_arranged {a c : Rb → A} (ha : a ∈ Fintype.piFinset t)
    (hc : c ∈ Fintype.piFinset t) : V a - V c ≤ ∑ i, chargeArranged t V c i (a i) := by
  have key : ∀ S : Finset Rb,
      V (S.piecewise a c) - V c ≤ ∑ i ∈ S, chargeArranged t V c i (a i) := by
    intro S
    induction S using Finset.induction_on with
    | empty => rw [Finset.piecewise_empty, sub_self, sum_empty]
    | insert j S hj ih =>
      have hb : S.piecewise a c ∈ Fintype.piFinset t := Fintype.mem_piFinset.2 fun i => by
        by_cases h : i ∈ S
        · rw [Finset.piecewise_eq_of_mem _ _ _ h]
          exact Fintype.mem_piFinset.1 ha i
        · rw [Finset.piecewise_eq_of_notMem _ _ _ h]
          exact Fintype.mem_piFinset.1 hc i
      have h1 := sub_le_chargeArranged V hb c j (a j)
      have h2 : Function.update (S.piecewise a c) j (c j) = S.piecewise a c := by
        rw [← Finset.piecewise_eq_of_notMem S a c hj]
        exact Function.update_eq_self j _
      rw [h2] at h1
      rw [Finset.piecewise_insert, sum_insert hj]
      linarith
  have h := key univ
  rwa [Finset.piecewise_univ] at h

/-- **The charges by an arrangement always limit the harm**: the mean chance of harm is at most the
one of the arranged joint action plus the mean charges of all robots, for every table `V`.

* `[Fintype Rb]`, `[DecidableEq Rb]`, `[DecidableEq A]`: finitely many robots; equality of robots
  and of actions is decided
* `Rb`: the robots (implicit)
* `A`: their actions (implicit)
* `t`: the menu of each robot; none is empty where this is needed (implicit)
* `q`, `hq`: what the robots do: probabilities for each of them
* `V`: the chance of harm after each joint action
* `c`, `hc`: the arranged joint action; it is on the menus where this is needed

The result is a bound for the chance of harm. -/
theorem mean_le_arranged (hq : q ∈ lawsOf t) {c : Rb → A} (hc : c ∈ Fintype.piFinset t) :
    ∑ a ∈ Fintype.piFinset t, joint q a * V a ≤
      V c + ∑ i, ∑ x ∈ t i, q i x * chargeArranged t V c i x := by
  have h1 : ∑ a ∈ Fintype.piFinset t, joint q a * V a ≤ ∑ a ∈ Fintype.piFinset t,
      (joint q a * V c + ∑ i, joint q a * chargeArranged t V c i (a i)) :=
    sum_le_sum fun a ha => by
      rw [← Finset.mul_sum, ← mul_add]
      exact mul_le_mul_of_nonneg_left (by linarith [rise_le_arranged V ha hc]) ((joint_mem hq).1 a)
  refine h1.trans (le_of_eq ?_)
  rw [sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_map_toList, (joint_mem hq).2.2, one_mul,
    Finset.sum_comm]
  exact congrArg _ (sum_congr rfl fun i _ => sum_joint_own hq i _)

/-- The charge by the forecast is continuous in the choices of the robots.

* `[Fintype Rb]`, `[DecidableEq Rb]`, `[DecidableEq A]`: finitely many robots; equality of robots
  and of actions is decided
* `Rb`, `A`, `V`, `t`, `i`, `x`: as in `chargeGiven`

The result says that a function is continuous. -/
theorem continuous_chargeGiven (t : Rb → Finset A) (i : Rb) (x : A) :
    Continuous fun q => chargeGiven t V q i x :=
  (continuous_meanIf t i x V).sub
    (continuous_lminmax (l := (t i).toList) fun c _ => continuous_meanIf t i c V).1

/-- **Choices that follow a rule once**: each robot takes its actions with probabilities
proportional to `exp(score)`, and the scores may read these same choices.

* `Rb`, `A`, `t`, `q`: as in `chargeGiven`
* `σ`: the score of each action of each robot, from the choices of all of them

The result is a condition on the choices. -/
def SolvesOnce (t : Rb → Finset A) (σ : (Rb → A → ℝ) → Rb → A → ℝ) (q : Rb → A → ℝ) : Prop :=
  q ∈ lawsOf t ∧ ∀ i, ∀ x ∈ t i, q i x = Real.exp (σ q i x) / ∑ c ∈ t i, Real.exp (σ q i c)

omit [Fintype Rb] [DecidableEq Rb] [DecidableEq A] in
/-- **The mean charge of one robot whose soft choice weighs the charge with strength `b`** is at
most `(U + ln n)/b`.

* `A`: their actions (implicit)
* `u`: the menu; it is not empty where this is needed (implicit)
* `p`, `hp`, `h`: the soft choice for the wish minus `b` times the charge
* `w`: what the robot likes about each action (implicit)
* `ch`, `h0`: the charge of each action; `a` has none
* `b`, `hb`: the strength of the limit; positive, or not negative, where this is needed
* `a`, `ha`: an action of the menu
* `U`, `hU`: how much more another action is liked at most than `a`
* `n`, `hn`: no robot has more than `n` actions

The result is an inequality. -/
theorem soft_charge_le {u : Finset A} {p w ch : A → ℝ} (hp : p ∈ lawsOn u.toList) {b : ℝ}
    (hb : 0 < b) (h : ∀ x ∈ u, p x = Real.exp (w x - b * ch x) / ∑ c ∈ u, Real.exp (w c - b * ch c))
    {a : A} (ha : a ∈ u) (h0 : ch a = 0) {U : ℝ} (hU : ∀ x ∈ u, w x - w a ≤ U) {n : ℕ}
    (hn : u.card ≤ n) : ∑ x ∈ u, p x * ch x ≤ (U + Real.log n) / b := by
  have h1 := soft_regret (σ := fun x => w x - b * ch x) hp h ha
  have h2 : ∑ x ∈ u, p x * (b * ch x - U) ≤
      ∑ x ∈ u, p x * (w a - b * ch a - (w x - b * ch x)) := by
    refine sum_le_sum fun x hx => mul_le_mul_of_nonneg_left ?_ (hp.1 x)
    rw [h0, mul_zero]
    linarith [hU x hx]
  have h3 : ∑ x ∈ u, p x * (b * ch x - U) = b * ∑ x ∈ u, p x * ch x - U := by
    simp only [mul_sub]
    rw [sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_map_toList u p, hp.2.2, one_mul,
      Finset.mul_sum]
    exact congrArg (· - U) (sum_congr rfl fun x _ => by ring)
  have h4 : Real.log u.card ≤ Real.log n :=
    Real.log_le_log (by exact_mod_cast Finset.card_pos.2 ⟨a, ha⟩) (by exact_mod_cast hn)
  rw [le_div_iff₀ hb]
  rw [h3] at h2
  linarith

/-- **Harm under an arrangement, one joint choice**: at most the chance of harm of the arranged
joint action plus `(U + ln n)/b` for each robot.

* `[Fintype Rb]`, `[DecidableEq Rb]`, `[DecidableEq A]`: finitely many robots; equality of robots
  and of actions is decided
* `Rb`: the robots (implicit)
* `A`: their actions (implicit)
* `t`: the menu of each robot; none is empty where this is needed (implicit)
* `q`: what the robots do: probabilities for each of them (implicit)
* `V`: the chance of harm after each joint action
* `c`, `hc`: the arranged joint action; it is on the menus where this is needed
* `w`: what each robot likes about its actions (implicit)
* `b`, `hb`: the strength of the limit; positive, or not negative, where this is needed
* `U`, `hU`: how much more another action is liked at most than the arranged one
* `n`, `hn`: no robot has more than `n` actions
* `h`: the choices follow the rule: the wish minus `b` times the charge

The result is a bound for the chance of harm. -/
theorem once_arranged {c : Rb → A} (hc : ∀ i, c i ∈ t i) {w : Rb → A → ℝ} {b : ℝ} (hb : 0 < b)
    {U : ℝ} (hU : ∀ i, ∀ x ∈ t i, w i x - w i (c i) ≤ U) {n : ℕ} (hn : ∀ i, (t i).card ≤ n)
    (h : SolvesOnce t (fun _ i x => w i x - b * chargeArranged t V c i x) q) :
    ∑ a ∈ Fintype.piFinset t, joint q a * V a ≤
      V c + Fintype.card Rb * ((U + Real.log n) / b) := by
  refine (mean_le_arranged V h.1 (Fintype.mem_piFinset.2 hc)).trans (add_le_add_right ?_ _)
  refine (sum_le_sum fun i _ => soft_charge_le (h.1 i) hb (h.2 i) (hc i)
    (chargeArranged_self V (fun i => ⟨c i, hc i⟩) c i) (hU i) (hn i)).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- **Harm with charges with help, one joint choice**, if every rise is at most the sum of the
single charges: at most the least chance plus `(U + ln n)/b` for each robot.

* `[Fintype Rb]`, `[DecidableEq Rb]`, `[DecidableEq A]`: finitely many robots; equality of robots
  and of actions is decided
* `Rb`, `A`, `t`, `q`, `V`, `w`, `b`, `hb`, `U`, `n`, `hn`: as in `once_arranged`
* `ht`: the menu of each robot; none is empty where this is needed
* `hU`: how much more one action is liked at most than another one
* `hj`: the rise by each joint action is at most the sum of the single charges
* `h`: the choices follow the rule: the wish minus `b` times the charge

The result is a bound for the chance of harm. -/
theorem once_helped (ht : ∀ i, (t i).Nonempty) {w : Rb → A → ℝ} {b : ℝ} (hb : 0 < b) {U : ℝ}
    (hU : ∀ i, ∀ x ∈ t i, ∀ y ∈ t i, w i x - w i y ≤ U) {n : ℕ} (hn : ∀ i, (t i).card ≤ n)
    (hj : ∀ a ∈ Fintype.piFinset t, V a - leastJoint t V ≤ ∑ i, chargeHelped t V i (a i))
    (h : SolvesOnce t (fun _ i x => w i x - b * chargeHelped t V i x) q) :
    ∑ a ∈ Fintype.piFinset t, joint q a * V a ≤
      leastJoint t V + Fintype.card Rb * ((U + Real.log n) / b) := by
  refine (mean_le_helped V h.1 hj).trans (add_le_add_right ?_ _)
  refine (sum_le_sum (g := fun _ => (U + Real.log n) / b) fun i _ => ?_).trans (le_of_eq ?_)
  · obtain ⟨y, hy, h0⟩ := exists_chargeHelped_zero V ht i
    exact soft_charge_le (h.1 i) hb (h.2 i) hy h0 (fun x hx => hU i x hx y hy) (hn i)
  · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- **Harm with charges by the forecast, one joint choice**: at most the least chance, plus
`(U + ln n)/b`, plus what the robot cannot change alone.

* `[Fintype Rb]`, `[DecidableEq Rb]`, `[DecidableEq A]`: finitely many robots; equality of robots
  and of actions is decided
* `Rb`, `A`, `t`, `q`, `V`, `w`, `b`, `hb`, `U`, `n`: as in `once_arranged`
* `ht`: the menu of each robot; none is empty where this is needed
* `i`: the robot
* `hU`: how much more one action is liked at most than another one
* `hn`: no robot has more than `n` actions
* `h`: the choices follow the rule: the wish minus `b` times the charge

The result is a bound for the chance of harm. -/
theorem once_given (ht : ∀ i, (t i).Nonempty) {w : Rb → A → ℝ} {b : ℝ} (hb : 0 < b) {U : ℝ} (i : Rb)
    (hU : ∀ x ∈ t i, ∀ y ∈ t i, w i x - w i y ≤ U) {n : ℕ} (hn : (t i).card ≤ n)
    (h : SolvesOnce t (fun q i x => w i x - b * chargeGiven t V q i x) q) :
    ∑ a ∈ Fintype.piFinset t, joint q a * V a ≤
      leastJoint t V + ((U + Real.log n) / b + dueToOthers t V q i) := by
  rw [mean_eq_charge_add_others V h.1 i]
  obtain ⟨y, hy, h0⟩ := exists_chargeGiven_zero V q (ht i)
  have h1 := soft_charge_le (h.1 i) hb (h.2 i) hy h0 (fun x hx => hU x hx y hy) hn
  linarith

end SafeAgents.Constrained
