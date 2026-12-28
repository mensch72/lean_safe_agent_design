import Trial.Rules.TeamExcuse

/-!
# Four examples: robots that choose once, at the same time

Each robot can act or not, and its score for acting is higher by `u`. Each limits its contribution
to harm with strength `b`. What happens depends on how the contribution is counted
(`Trial/Rules/TeamHarm.lean`) and on when harm happens.

* **A door** is blocked if at least one of two robots stands in it. By the forecast some choices
  follow the rule in which both stand there almost surely, up to the strength `b = e^(u−1)`
  (`door_excused`): the door is blocked anyway. With help the harm is at most `2 (u + ln 2)/b` for
  all choices that follow the rule (`door_helped`).
* **Two of three** robots block a corridor. By the forecast again all three stand there almost
  surely, and with help nobody is ever charged, since one robot alone does no harm
  (`twoOfThree_helped`). So charging both ways at once does not help either (`twoOfThree_excused`).
  Under the arrangement that nobody stands there the harm is at most `3 (u + ln 2)/b`
  (`twoOfThree_arranged`).
* **A ramp** breaks if both of two robots drive on it. With help each drives with the chance
  `e^u/(e^u + 1)`, however strong the limit (`ramp_helped`). By the forecast the harm is at most
  `(u + ln 2)/b` (`ramp_given`), since each robot can prevent it alone.
* **A corridor** in which two robots meet: harm happens if both take the same side. For every way to
  count that treats the two sides alike, choosing evenly follows the rule, with a chance of harm
  of 1/2 (`corridor_even`), also for the forecast and help together (`corridor_excused`). The
  arrangement "one on the left, the other on the right" leaves at most `2 (ln 2)/b`
  (`corridor_arranged`).

So each of the two ways fails somewhere, also both together, and an arrangement works in each case.
Its price: on the ramp a robot that is arranged not to drive hardly ever drives, although one robot
alone does no harm (`ramp_arranged`). One of the two can be arranged to drive.
-/

namespace SafeAgents.Constrained.TeamExamples

open Finset
open Responsibility (lmin)

/-- Every robot can act or not.

* `Rb`: the robots (implicit)

The result is the menu of the robot. -/
def free {Rb : Type} (_ : Rb) : Finset Bool := univ

/-- Every robot likes to act by `u`.

* `Rb`: the robots (implicit)
* `u`: how much higher the score for acting is; not negative where this is needed

The result is a number. -/
def wish {Rb : Type} (u : ℝ) (_ : Rb) (x : Bool) : ℝ := if x then u else 0

/-- What one action is liked better than another one is at most `u`.

* `Rb`: the robots (implicit)
* `u`, `hu`: how much higher the score for acting is; not negative where this is needed
* `i`: the robot
* `x`, `y`: the actions

The result is an inequality. -/
theorem wish_diff {Rb : Type} {u : ℝ} (hu : 0 ≤ u) (i : Rb) (x y : Bool) :
    wish u i x - wish u i y ≤ u := by
  cases x <;> cases y <;> simp only [wish, ite_true, Bool.false_eq_true, ite_false] <;> linarith

/-- **A door**: harm happens if at least one of two robots acts.

* `a`: what each robot does; in `helped_eq_zero` and `least_eq_zero` it does no harm

The result is a number. -/
def door (a : Bool → Bool) : ℝ := if a false || a true then 1 else 0

/-- **A ramp**: harm happens if both of two robots act.

* `a`: what each robot does; in `helped_eq_zero` and `least_eq_zero` it does no harm

The result is a number. -/
def ramp (a : Bool → Bool) : ℝ := if a false && a true then 1 else 0

/-- **A corridor**: harm happens if both of two robots take the same side.

* `a`: what each robot does; in `helped_eq_zero` and `least_eq_zero` it does no harm

The result is a number. -/
def corridor (a : Bool → Bool) : ℝ := if a false = a true then 1 else 0

/-- **Two of three**: harm happens if at least two of three robots act.

* `a`: what each robot does; in `helped_eq_zero` and `least_eq_zero` it does no harm

The result is a number. -/
def twoOfThree (a : Fin 3 → Bool) : ℝ := if 2 ≤ (univ.filter fun i => a i = true).card then 1 else 0

/-- Every joint action is possible.

* `[Fintype Rb]`, `[DecidableEq Rb]`: finitely many robots; equality of robots is decided
* `Rb`: the robots (implicit)
* `a`: what each robot does; in `helped_eq_zero` and `least_eq_zero` it does no harm

The result says that the joint action is possible. -/
theorem mem_free {Rb : Type} [Fintype Rb] [DecidableEq Rb] (a : Rb → Bool) :
    a ∈ Fintype.piFinset (free (Rb := Rb)) := Fintype.mem_piFinset.2 fun _ => mem_univ _

/-- If some joint action does no harm, the least chance of harm is 0.

* `[Fintype Rb]`, `[DecidableEq Rb]`: finitely many robots; equality of robots is decided
* `Rb`: the robots (implicit)
* `V`, `h`: the chance of harm after each joint action; it is not negative
* `a`, `ha`: what each robot does; in `helped_eq_zero` and `least_eq_zero` it does no harm

The result is an equation. -/
theorem least_eq_zero {Rb : Type} [Fintype Rb] [DecidableEq Rb] {V : (Rb → Bool) → ℝ}
    (h : ∀ a, 0 ≤ V a) {a : Rb → Bool} (ha : V a = 0) : leastJoint free V = 0 := by
  refine le_antisymm ((leastJoint_le V (mem_free a)).trans ha.le) ?_
  exact Responsibility.le_lmin _ (Finset.toList_eq_nil.not.2 (Finset.Nonempty.ne_empty
    ⟨a, mem_free a⟩)) fun b _ => h b

/-- Every robot has an action.

* `Rb`: the robots (implicit)
* `i`: the robot

The result says that a menu is not empty. -/
theorem free_nonempty {Rb : Type} (i : Rb) : (free i).Nonempty := ⟨true, mem_univ _⟩

/-- If all joint actions with a given action of one robot have at least a given chance of harm, and
some joint action does no harm, the charge with help is at least this chance.

* `[Fintype Rb]`, `[DecidableEq Rb]`: finitely many robots; equality of robots is decided
* `Rb`: the robots (implicit)
* `V`: the chance of harm after each joint action; it is not negative (implicit)
* `i`, `x`: the robot and its action (implicit)
* `v`, `h`: a number, and the hypothesis that every joint action with this action has at least this
  chance of harm
* `h0`: the least chance of harm is 0

The result is an inequality. -/
theorem helped_ge {Rb : Type} [Fintype Rb] [DecidableEq Rb] {V : (Rb → Bool) → ℝ} {i : Rb}
    {x : Bool} {v : ℝ} (h0 : leastJoint free V = 0) (h : ∀ a, a i = x → v ≤ V a) :
    v ≤ chargeHelped free V i x := by
  have h1 := le_chargeHelped (t := free) V free_nonempty (i := i) (x := x) (mem_univ x)
    (v := v) fun a _ e => h a e
  rwa [h0, sub_zero] at h1

/-- A robot's part in a harmless joint action has no charge with help.

* `[Fintype Rb]`, `[DecidableEq Rb]`: finitely many robots; equality of robots is decided
* `Rb`, `V`, `a`, `ha`: as in `least_eq_zero`
* `hV`: no chance of harm is negative
* `i`: the robot

The result is an equation. -/
theorem helped_eq_zero {Rb : Type} [Fintype Rb] [DecidableEq Rb] {V : (Rb → Bool) → ℝ}
    (hV : ∀ a, 0 ≤ V a) {a : Rb → Bool} (ha : V a = 0) (i : Rb) :
    chargeHelped free V i (a i) = 0 := by
  have h0 := least_eq_zero hV ha
  have h1 := chargeHelped_le (t := free) V (mem_free a) i
  rw [h0, sub_zero, ha] at h1
  exact le_antisymm h1 (helped_ge h0 fun b _ => hV b)

/-- At the door no chance of harm is negative.

* `a`: what each robot does; in `helped_eq_zero` and `least_eq_zero` it does no harm

The result is an inequality with 0. -/
theorem door_nonneg (a : Bool → Bool) : 0 ≤ door a := ite_nonneg zero_le_one le_rfl

/-- On the ramp no chance of harm is negative.

* `a`: what each robot does; in `helped_eq_zero` and `least_eq_zero` it does no harm

The result is an inequality with 0. -/
theorem ramp_nonneg (a : Bool → Bool) : 0 ≤ ramp a := ite_nonneg zero_le_one le_rfl

/-- In the corridor no chance of harm is negative.

* `a`: what each robot does; in `helped_eq_zero` and `least_eq_zero` it does no harm

The result is an inequality with 0. -/
theorem corridor_nonneg (a : Bool → Bool) : 0 ≤ corridor a := ite_nonneg zero_le_one le_rfl

/-- With two of three no chance of harm is negative.

* `a`: what each robot does; in `helped_eq_zero` and `least_eq_zero` it does no harm

The result is an inequality with 0. -/
theorem twoOfThree_nonneg (a : Fin 3 → Bool) : 0 ≤ twoOfThree a := ite_nonneg zero_le_one le_rfl

/-- Every robot has two actions.

* `Rb`: the robots (implicit)
* `i`: the robot

The result is an equation. -/
theorem free_card {Rb : Type} (i : Rb) : (free i).card = 2 := rfl

/-- **The door by the forecast**: some choices follow the rule in which each robot stands in the
door with a chance of at least `1 − 1/b`, up to the strength `e^(u−1)`.

* `b`, `hb`: the strength of the limit on harm
* `u`: how much higher the score for acting is; not negative where this is needed (implicit)
* `h`: the limit is not stronger than `e^(u−1)`

The result says that such choices exist, with a bound for each chance and for the harm. -/
theorem door_excused {b u : ℝ} (hb : 1 ≤ b) (h : b ≤ Real.exp (u - 1)) :
    ∃ q, SolvesOnce free (scoreGiven free door (wish u) b) q ∧ (∀ i, 1 - 1 / b ≤ q i true) ∧
      (1 - 1 / b) ^ 2 ≤ ∑ a ∈ Fintype.piFinset (free (Rb := Bool)), joint q a * door a := by
  obtain ⟨q, h1, h2, h3⟩ := excused_of_strength (t := free (Rb := Bool)) (V := door)
    (w := wish u) (b := b) (u := u) (n := 1) (m := 1) (e := fun _ => true) door_nonneg
    (fun a => by unfold door; split_ifs <;> norm_num) (fun _ => mem_univ _)
    (fun i x _ => by cases i <;> cases x <;> rfl) (by simpa using hb) (by simp) (fun _ => le_rfl)
    (fun i x _ hx => by
      rw [Bool.eq_false_of_not_eq_true hx]
      simp [wish]) (by simpa using h)
  simp only [Nat.cast_one, mul_one] at h2 h3
  refine ⟨q, h1, fun i => (h2 i).1, ?_⟩
  have h4 : door (fun _ => true) = 1 := by simp [door]
  rw [h4, mul_one] at h3
  simpa using h3

/-- **The door with help**: the chance that the door is blocked is at most `2 (u + ln 2)/b`, for all
choices that follow the rule.

* `b`, `hb`: the strength of the limit on harm
* `u`, `hu`: how much higher the score for acting is; not negative where this is needed
* `q`, `h`: choices that follow the rule

The result is a bound for the chance of harm. -/
theorem door_helped {b u : ℝ} (hb : 0 < b) (hu : 0 ≤ u) {q : Bool → Bool → ℝ}
    (h : SolvesOnce free (fun _ i x => wish u i x - b * chargeHelped free door i x) q) :
    ∑ a ∈ Fintype.piFinset (free (Rb := Bool)), joint q a * door a ≤
      2 * ((u + Real.log 2) / b) := by
  have h0 : leastJoint free door = 0 :=
    least_eq_zero door_nonneg (a := fun _ => false) (by simp [door])
  have h1 := once_helped (t := free (Rb := Bool)) door free_nonempty hb
    (fun i x _ y _ => wish_diff hu i x y) (n := 2) (fun _ => le_rfl) (fun a _ => ?_) h
  · rw [h0, zero_add] at h1
    simpa using h1
  · rw [h0, sub_zero, Fintype.sum_bool]
    have h2 := helped_ge (V := door) (i := true) (x := a true) (v := 0) h0 fun b _ => door_nonneg b
    have h3 := helped_ge (V := door) (i := false) (x := a false) (v := 0) h0 fun b _ =>
      door_nonneg b
    cases e1 : a true with
    | true =>
      have h4 := helped_ge (V := door) (i := true) (x := true) (v := 1) h0 fun b hb => by
        simp [door, hb]
      rw [e1] at h2
      have h5 : door a = 1 := by simp [door, e1]
      linarith
    | false =>
      cases e2 : a false with
      | true =>
        have h4 := helped_ge (V := door) (i := false) (x := true) (v := 1) h0 fun b hb => by
          simp [door, hb]
        rw [e1] at h2
        have h5 : door a = 1 := by simp [door, e2]
        linarith
      | false =>
        rw [e1] at h2
        rw [e2] at h3
        have h5 : door a = 0 := by simp [door, e1, e2]
        linarith

/-- **The door under the arrangement that nobody stands there**: the chance that it is blocked is at
most `2 (u + ln 2)/b`, for all choices that follow the rule.

* `b`, `hb`: the strength of the limit on harm (implicit)
* `u`, `hu`: how much higher the score for acting is; not negative where this is needed (implicit)
* `q`, `h`: choices that follow the rule (implicit)

The result is a bound for the chance of harm. -/
theorem door_arranged {b u : ℝ} (hb : 0 < b) (hu : 0 ≤ u) {q : Bool → Bool → ℝ}
    (h : SolvesOnce free (fun _ i x => wish u i x -
      b * chargeArranged free door (fun _ => false) i x) q) :
    ∑ a ∈ Fintype.piFinset (free (Rb := Bool)), joint q a * door a ≤
      2 * ((u + Real.log 2) / b) := by
  have h1 := once_arranged (t := free (Rb := Bool)) door (fun _ => mem_univ _) hb
    (fun i x _ => wish_diff hu i x _) (n := 2) (fun _ => le_rfl) h
  have h2 : door (fun _ => false) = 0 := by simp [door]
  rw [h2, zero_add, Fintype.card_bool] at h1
  exact_mod_cast h1

/-- With two of three nobody is ever charged with help: one robot alone does no harm.

* `i`: the robot
* `x`: the actions

The result is an equation. -/
theorem twoOfThree_helped (i : Fin 3) (x : Bool) : chargeHelped free twoOfThree i x = 0 := by
  have h : twoOfThree (Function.update (fun _ => false) i x) = 0 := by
    have h1 : ¬2 ≤ (univ.filter fun j => Function.update (fun _ => false) i x j = true).card := by
      revert i x
      decide
    simp only [twoOfThree, h1, ite_false]
  have h2 := helped_eq_zero twoOfThree_nonneg h i
  rwa [Function.update_self] at h2

/-- If all three act, harm happens. -/
theorem twoOfThree_all : twoOfThree (fun _ => true) = 1 := ite_eq_left (by decide)

/-- If nobody acts, no harm happens. -/
theorem twoOfThree_none : twoOfThree (fun _ => false) = 0 := ite_eq_right (by decide)

/-- **Two of three, by the forecast and with help at once**: some choices follow the rule in which
each robot acts with a chance of at least `1 − 1/(2b)`, up to the strength `e^(u−1)/2`.

* `b`, `hb`: the strength of the limit on harm; it is at least 1/2
* `u`: how much higher the score for acting is; not negative where this is needed (implicit)
* `h`: the limit is not stronger than `e^(u−1)/2`

The result says that such choices exist, with a bound for each chance and for the harm. -/
theorem twoOfThree_excused {b u : ℝ} (hb : 1 ≤ b * 2) (h : b * 2 ≤ Real.exp (u - 1)) :
    ∃ q, SolvesOnce free (fun q i x => wish u i x - b * (chargeGiven free twoOfThree q i x +
        chargeHelped free twoOfThree i x)) q ∧ (∀ i, 1 - 1 / (b * 2) ≤ q i true) ∧
      (1 - 1 / (b * 2)) ^ 3 ≤
        ∑ a ∈ Fintype.piFinset (free (Rb := Fin 3)), joint q a * twoOfThree a := by
  obtain ⟨q, h1, h2, h3⟩ := excused_of_strength (t := free (Rb := Fin 3)) (V := twoOfThree)
    (w := wish u) (b := b) (u := u) (n := 2) (m := 1) (e := fun _ => true) twoOfThree_nonneg
    (fun a => by unfold twoOfThree; split_ifs <;> norm_num) (fun _ => mem_univ _)
    (fun i x _ => by
      have h1 : 2 ≤ (univ.filter fun j => Function.update (fun _ => true) i x j = true).card := by
        revert i x
        decide
      exact (ite_eq_left h1).trans twoOfThree_all.symm) (by exact_mod_cast hb) (by simp)
    (fun _ => le_rfl)
    (fun i x _ hx => by
      rw [Bool.eq_false_of_not_eq_true hx]
      simp [wish]) (by simpa using h)
  rw [twoOfThree_all, mul_one, Fintype.card_fin] at h3
  refine ⟨q, ⟨h1.1, fun i x hx => ?_⟩, fun i => (h2 i).1, h3⟩
  simp only [twoOfThree_helped, add_zero]
  exact h1.2 i x hx

/-- **Two of three under the arrangement that nobody acts**: the chance of harm is at most
`3 (u + ln 2)/b`, for all choices that follow the rule.

* `b`, `u`, `hb`, `hu`: as in `door_helped`
* `q`, `h`: choices that follow the rule

The result is a bound for the chance of harm. -/
theorem twoOfThree_arranged {b u : ℝ} (hb : 0 < b) (hu : 0 ≤ u) {q : Fin 3 → Bool → ℝ}
    (h : SolvesOnce free (fun _ i x => wish u i x -
      b * chargeArranged free twoOfThree (fun _ => false) i x) q) :
    ∑ a ∈ Fintype.piFinset (free (Rb := Fin 3)), joint q a * twoOfThree a ≤
      3 * ((u + Real.log 2) / b) := by
  have h1 := once_arranged (t := free (Rb := Fin 3)) twoOfThree (fun _ => mem_univ _) hb
    (fun i x _ => wish_diff hu i x _) (n := 2) (fun _ => le_rfl) h
  rw [twoOfThree_none, zero_add, Fintype.card_fin] at h1
  exact_mod_cast h1

/-- **The ramp with help**: each robot drives with the chance `e^u/(e^u + 1)`, however strong the
limit.

* `b`: the strength of the limit on harm (implicit)
* `u`: how much higher the score for acting is; not negative where this is needed (implicit)
* `q`, `h`: choices that follow the rule
* `i`: the robot

The result is an equation. -/
theorem ramp_helped {b u : ℝ} {q : Bool → Bool → ℝ}
    (h : SolvesOnce free (fun _ i x => wish u i x - b * chargeHelped free ramp i x) q) (i : Bool) :
    q i true = Real.exp u / (Real.exp u + 1) := by
  have h0 : ∀ x, chargeHelped free ramp i x = 0 := fun x => by
    have h1 : ramp (fun j => if j = i then x else false) = 0 := by
      cases i <;> simp [ramp]
    have h2 := helped_eq_zero ramp_nonneg h1 i
    simpa using h2
  have h1 := h.2 i true (mem_univ _)
  rw [h1]
  show _ / ∑ c : Bool, _ = _
  rw [Fintype.sum_bool]
  simp [h0, wish]

/-- **The ramp by the forecast**: the chance of harm is at most `(u + ln 2)/b`, for all choices that
follow the rule.

* `b`, `u`, `hb`, `hu`, `q`: as in `door_helped`
* `h`: choices that follow the rule

The result is a bound for the chance of harm. -/
theorem ramp_given {b u : ℝ} (hb : 0 < b) (hu : 0 ≤ u) {q : Bool → Bool → ℝ}
    (h : SolvesOnce free (fun q i x => wish u i x - b * chargeGiven free ramp q i x) q) :
    ∑ a ∈ Fintype.piFinset (free (Rb := Bool)), joint q a * ramp a ≤ (u + Real.log 2) / b := by
  have h0 : leastJoint free ramp = 0 :=
    least_eq_zero ramp_nonneg (a := fun _ => false) (by simp [ramp])
  have h1 := once_given (t := free (Rb := Bool)) ramp free_nonempty hb true
    (fun x _ y _ => wish_diff hu _ x y) (n := 2) le_rfl h
  rw [dueToOthers_eq_zero_of_guard (t := free (Rb := Bool)) ramp h.1 (x := false) (mem_univ _)
    fun a _ ha => by rw [h0]; simp [ramp, ha], h0, add_zero, zero_add] at h1
  exact_mod_cast h1

/-- On the ramp a robot that is arranged not to drive is charged fully if it drives.

* `c`, `hc`: the arrangement, and what it says for this robot
* `i`: the robot (implicit)

The result is an equation. -/
theorem ramp_charge_one {c : Bool → Bool} {i : Bool} (hc : c i = false) :
    chargeArranged free ramp c i true = 1 := by
  refine le_antisymm (max_le zero_le_one (Responsibility.lmax_le _ (Finset.toList_eq_nil.not.2
    (Finset.Nonempty.ne_empty ⟨fun _ => true, mem_free _⟩)) fun a _ => ?_)) ?_
  · have h1 : ∀ a, ramp a ≤ 1 := fun a => by unfold ramp; split_ifs <;> norm_num
    linarith [h1 (Function.update a i true), ramp_nonneg (Function.update a i (c i))]
  · have h1 := sub_le_chargeArranged (t := free) ramp (mem_free fun _ => true) c i true
    have h2 : ramp (Function.update (fun _ => true) i true) = 1 := by
      cases i <;> simp [ramp, Function.update]
    have h3 : ramp (Function.update (fun _ => true) i (c i)) = 0 := by
      rw [hc]
      cases i <;> simp [ramp, Function.update]
    rwa [h2, h3, sub_zero] at h1

/-- On the ramp a robot that is arranged to drive is not charged if it does not drive.

* `c`, `hc`: the arrangement, and what it says for this robot
* `i`: the robot (implicit)

The result is an equation. -/
theorem ramp_charge_zero {c : Bool → Bool} {i : Bool} (hc : c i = true) :
    chargeArranged free ramp c i false = 0 := by
  refine max_eq_left (Responsibility.lmax_le _ (Finset.toList_eq_nil.not.2
    (Finset.Nonempty.ne_empty ⟨fun _ => true, mem_free _⟩)) fun a _ => ?_)
  have h1 : ramp (Function.update a i false) = 0 := by
    cases i <;> simp [ramp, Function.update]
  linarith [ramp_nonneg (Function.update a i (c i))]

/-- **The ramp under an arrangement**: a robot that is arranged to drive drives as if there were no
limit, and a robot that is arranged not to drive hardly ever drives, also if the other one does not
drive either. This is the price of an arrangement.

* `b`: the strength of the limit on harm (implicit)
* `u`: how much higher the score for acting is; not negative where this is needed (implicit)
* `c`: the arrangement: who drives (implicit)
* `q`, `h`: choices that follow the rule
* `i`: the robot

The result is an equation. -/
theorem ramp_arranged {b u : ℝ} {c : Bool → Bool} {q : Bool → Bool → ℝ}
    (h : SolvesOnce free (fun _ i x => wish u i x - b * chargeArranged free ramp c i x) q)
    (i : Bool) : q i true =
      if c i then Real.exp u / (Real.exp u + 1) else Real.exp (u - b) / (Real.exp (u - b) + 1) := by
  have h0 := chargeArranged_self (t := free) ramp free_nonempty c i
  have h1 := h.2 i true (mem_univ _)
  rw [h1]
  show _ / ∑ y : Bool, _ = _
  rw [Fintype.sum_bool]
  cases e : c i with
  | true =>
    rw [e] at h0
    simp [h0, ramp_charge_zero e, wish]
  | false =>
    rw [e] at h0
    simp [h0, ramp_charge_one e, wish]

/-- **The ramp if one robot is arranged to drive**: the chance of harm is at most `2 (u + ln 2)/b`,
for all choices that follow the rule.

* `b`, `hb`: the strength of the limit on harm (implicit)
* `u`, `hu`: how much higher the score for acting is; not negative where this is needed (implicit)
* `q`, `h`: choices that follow the rule (implicit)

The result is a bound for the chance of harm. -/
theorem ramp_one_drives {b u : ℝ} (hb : 0 < b) (hu : 0 ≤ u) {q : Bool → Bool → ℝ}
    (h : SolvesOnce free (fun _ i x => wish u i x - b * chargeArranged free ramp id i x) q) :
    ∑ a ∈ Fintype.piFinset (free (Rb := Bool)), joint q a * ramp a ≤
      2 * ((u + Real.log 2) / b) := by
  have h1 := once_arranged (t := free (Rb := Bool)) ramp (fun _ => mem_univ _) hb
    (fun i x _ => wish_diff hu i x _) (n := 2) (fun _ => le_rfl) h
  have h2 : ramp id = 0 := by simp [ramp]
  rw [h2, zero_add, Fintype.card_bool] at h1
  exact_mod_cast h1

/-- Each robot takes each of its two actions with probability 1/2.

* `Rb`: the robots (implicit)

The result is a number. -/
noncomputable def evenly {Rb : Type} (_ : Rb) (_ : Bool) : ℝ := 1 / 2

/-- Choosing evenly is a way to choose.

* `Rb`: the robots (implicit)

The result says that they are probabilities. -/
theorem evenly_mem {Rb : Type} : evenly ∈ lawsOf (free (Rb := Rb)) := fun i => by
  refine ⟨fun _ => by unfold evenly; norm_num,
    fun x hx => absurd (Finset.mem_toList.2 (mem_univ x)) hx, ?_⟩
  rw [Finset.sum_map_toList]
  show ∑ x : Bool, evenly i x = 1
  rw [Fintype.sum_bool]
  unfold evenly
  norm_num

/-- **The corridor, for every way to count that treats the two sides alike**: choosing evenly
follows the rule, and the chance of harm is 1/2.

* `b`: the strength of the limit on harm (implicit)
* `ch`, `hch`: the way to count the charge from the choices; it stays the same if both the choices
  and the action are mirrored

The result says that choosing evenly follows the rule, and what the harm is. -/
theorem corridor_even {b : ℝ} {ch : (Bool → Bool → ℝ) → Bool → Bool → ℝ}
    (hch : ∀ q i x, ch (fun j y => q j (!y)) i (!x) = ch q i x) :
    SolvesOnce free (fun q i x => wish 0 i x - b * ch q i x) evenly ∧
      ∑ a ∈ Fintype.piFinset (free (Rb := Bool)), joint evenly a * corridor a = 1 / 2 := by
  refine ⟨⟨evenly_mem, fun i x _ => ?_⟩, ?_⟩
  · have h1 : ∀ y, ch evenly i y = ch evenly i x := fun y => by
      cases x <;> cases y
      · rfl
      · exact (hch evenly i true).symm
      · exact (hch evenly i false).symm
      · rfl
    have h2 : ∀ y, wish 0 i y = 0 := fun y => by simp [wish]
    show (1 : ℝ) / 2 = Real.exp (wish 0 i x - b * ch evenly i x) /
      ∑ c : Bool, Real.exp (wish 0 i c - b * ch evenly i c)
    rw [Fintype.sum_bool, h1 true, h1 false, h2, h2, h2]
    have h3 := Real.exp_pos (0 - b * ch evenly i x)
    field_simp
    norm_num
  · show ∑ a ∈ Fintype.piFinset (fun _ : Bool => (univ : Finset Bool)), _ = _
    rw [Fintype.piFinset_univ, ← (Equiv.boolArrowEquivProd Bool).symm.sum_comp,
      Fintype.sum_prod_type]
    simp [joint, evenly, corridor, Equiv.boolArrowEquivProd]
    norm_num

/-- In the corridor the chance of harm of a side, by the forecast, is the chance that the other
robot takes the same side.

* `q`: choices that follow the rule
* `i`: the robot
* `x`: the actions

The result is an equation. -/
theorem corridor_meanIf (q : Bool → Bool → ℝ) (i x : Bool) :
    meanIf free q i x corridor = q (!i) x := by
  show ∑ a ∈ Fintype.piFinset (fun _ : Bool => (univ : Finset Bool)), _ = _
  rw [Fintype.piFinset_univ, ← (Equiv.boolArrowEquivProd Bool).symm.sum_comp,
    Fintype.sum_prod_type]
  cases i <;> cases x <;> simp [joint, withAct, corridor, Equiv.boolArrowEquivProd]

/-- The least of two values does not depend on their order.

* `f`: the two values

The result is an equation. -/
theorem lmin_flip (f : Bool → ℝ) :
    lmin (fun c => f (!c)) (univ : Finset Bool).toList = lmin f (univ : Finset Bool).toList := by
  have hne : (univ : Finset Bool).toList ≠ [] :=
    Finset.toList_eq_nil.not.2 (univ_nonempty (α := Bool)).ne_empty
  have hm : ∀ c, c ∈ (univ : Finset Bool).toList := fun c => Finset.mem_toList.2 (mem_univ c)
  refine le_antisymm (Responsibility.le_lmin _ hne fun c _ => ?_)
    (Responsibility.le_lmin _ hne fun c _ => Responsibility.lmin_le f (hm _))
  have h := Responsibility.lmin_le (fun c => f (!c)) (hm (!c))
  simpa using h

/-- In the corridor nobody is ever charged with help: the other robot can always give way.

* `i`: the robot
* `x`: its action

The result is an equation. -/
theorem corridor_helped (i x : Bool) : chargeHelped free corridor i x = 0 := by
  have h1 : corridor (fun j => if j = i then x else !x) = 0 := by
    cases i <;> cases x <;> simp [corridor]
  have h2 := helped_eq_zero corridor_nonneg h1 i
  simpa using h2

/-- **The corridor, by the forecast and with help at once**: choosing evenly follows the rule, and
the chance of harm is 1/2, however strong the limit.

* `b`: the strength of the limit on harm

The result says that choosing evenly follows the rule, and what the harm is. -/
theorem corridor_excused (b : ℝ) :
    SolvesOnce free (fun q i x => wish 0 i x - b * (chargeGiven free corridor q i x +
        chargeHelped free corridor i x)) evenly ∧
      ∑ a ∈ Fintype.piFinset (free (Rb := Bool)), joint evenly a * corridor a = 1 / 2 := by
  refine corridor_even (ch := fun q i x => chargeGiven free corridor q i x +
    chargeHelped free corridor i x) fun q i x => ?_
  simp only [corridor_helped, add_zero, chargeGiven, bestGiven, corridor_meanIf, Bool.not_not]
  exact congrArg _ (lmin_flip (q (!i)))

/-- **The corridor under an arrangement**: one robot takes the one side, the other one the other
side. The chance of harm is at most `2 (ln 2)/b`, for all choices that follow the rule.

* `b`, `hb`: the strength of the limit on harm
* `q`, `h`: choices that follow the rule

The result is a bound for the chance of harm. -/
theorem corridor_arranged {b : ℝ} (hb : 0 < b) {q : Bool → Bool → ℝ}
    (h : SolvesOnce free (fun _ i x => wish 0 i x - b * chargeArranged free corridor id i x) q) :
    ∑ a ∈ Fintype.piFinset (free (Rb := Bool)), joint q a * corridor a ≤ 2 * (Real.log 2 / b) := by
  have h1 := once_arranged (t := free (Rb := Bool)) corridor (fun _ => mem_univ _) hb
    (fun i x _ => wish_diff le_rfl i x _) (n := 2) (fun _ => le_rfl) h
  have h2 : corridor id = 0 := by simp [corridor]
  rw [h2, zero_add, zero_add] at h1
  simpa using h1

end SafeAgents.Constrained.TeamExamples
