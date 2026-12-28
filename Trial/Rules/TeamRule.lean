import SafeAgents.Rules.FixedPoint
import SafeAgents.Rules.HierPlay

/-!
# Several robots that choose at the same time

A step rule (`SafeAgents/Rules/StepRule.lean`) says how one robot chooses. Here several robots
choose at the same time, each from its own menu and by its own score. What one of them expects from
an action depends on what the others do there, so the choices at a state solve one equation for each
robot, and each robot reads what the others do *now* (a right forecast; ruling 17 in
`DECISIONS.md`).

* `joint`: the probabilities of the joint actions if the robots draw independently.
* `lawsOf`: the ways to choose, one probability for each robot and action of its menu.
* `meanIf`: the mean of a number if one robot takes a given action and the others do what they do.
  **`sum_meanIf`**: averaged over the robot's own choice it is the mean over the joint actions, the
  same number for every robot.
* `soft_regret`: a soft choice loses on average at most the logarithm of the number of its actions.
* `TeamRule`: a menu and a score for each robot. `TeamRule.Follows`: a behaviour in which each robot
  follows its own score.
* **`TeamRule.exists_picked`**, `TeamRule.exists_follows`: such a behaviour exists, also one that a
  list of numbers picks among all of them. *Reason:* Brouwer's fixed point theorem at each state.
  `TeamRule.exists_follows_at`: choices at one state that follow the rule there whatever comes later
  belong to such a behaviour.
* **`TeamRule.follows_unique`**, **`TeamRule.picked_unique`**: there is only one if the robots take
  turns (`TeamRule.Turns`: at each state all but one have a single action) and the score of the
  robot whose turn it is does not read its own choice (`TeamRule.Free`), or the numbers that pick
  determine what it reads (`TeamRule.Separates`).

If several robots have a choice at the same time, there can be several solutions
(`Trial/Rules/TeamExamples.lean`, `corridor_even`).
-/

namespace SafeAgents.Constrained

open Finset

variable {X Rb A : Type} [Fintype Rb] [DecidableEq Rb] [DecidableEq A]

/-- **The probabilities of the joint actions** if the robots draw independently.

* `Rb`: the robots (implicit)
* `A`: their actions (implicit)
* `[Fintype Rb]`: finitely many robots
* `q`: what the robots do: probabilities for each of them
* `a`: a joint action; it is on the menus where this is needed

The result is a number. -/
def joint (q : Rb → A → ℝ) (a : Rb → A) : ℝ := ∏ i, q i (a i)

/-- **The ways to choose** from given menus: for each robot probabilities on its menu.

* `Rb`: the robots (implicit)
* `A`: their actions (implicit)
* `t`: the menu of each robot; none is empty where this is needed

The result is the set of these ways. -/
def lawsOf (t : Rb → Finset A) : Set (Rb → A → ℝ) := {q | ∀ i, q i ∈ lawsOn (t i).toList}

variable {t : Rb → Finset A} {q : Rb → A → ℝ}

omit [Fintype Rb] [DecidableEq Rb] [DecidableEq A] in
/-- The probabilities of one robot sum to 1 over its menu.

* `Rb`: the robots (implicit)
* `A`: their actions (implicit)
* `t`: the menu of each robot; none is empty where this is needed (implicit)
* `q`, `hq`: what the robots do: probabilities for each of them
* `i`: the robot

The result is an equation. -/
theorem lawsOf_sum (hq : q ∈ lawsOf t) (i : Rb) : ∑ x ∈ t i, q i x = 1 := by
  rw [← (hq i).2.2, Finset.sum_map_toList]

omit [DecidableEq A] in
/-- The probabilities of the joint actions are probabilities on the joint menu.

* `[Fintype Rb]`, `[DecidableEq Rb]`: finitely many robots; equality of robots is decided
* `Rb`, `A`, `t`, `q`, `hq`: as in `lawsOf_sum`

The result says that they are probabilities. -/
theorem joint_mem (hq : q ∈ lawsOf t) : joint q ∈ lawsOn (Fintype.piFinset t).toList := by
  refine ⟨fun a => prod_nonneg fun i _ => (hq i).1 _, fun a ha => ?_, ?_⟩
  · rw [Finset.mem_toList, Fintype.mem_piFinset] at ha
    push Not at ha
    obtain ⟨i, hi⟩ := ha
    exact prod_eq_zero (mem_univ i) ((hq i).2.1 _ fun h => hi (Finset.mem_toList.1 h))
  · rw [Finset.sum_map_toList]
    exact (Finset.prod_univ_sum t fun i x => q i x).symm.trans
      (prod_eq_one fun i _ => lawsOf_sum hq i)

omit [Fintype Rb] [DecidableEq Rb] [DecidableEq A] in
/-- The ways to choose are the behaviours of `SafeAgents/Rules/FixedPoint.lean`, with the robots in
place of the states.

* `Rb`: the robots (implicit)
* `A`: their actions (implicit)
* `t`: the menu of each robot; none is empty where this is needed

The result is an equation. -/
theorem behaviours_eq_lawsOf (t : Rb → Finset A) :
    behaviours (fun _ : Rb => True) (fun i => (t i).toList) = lawsOf t := by
  ext q
  exact ⟨fun h i => (h i).1 trivial, fun h i => ⟨fun _ => h i, fun h' => absurd trivial h'⟩⟩

/-- **The way to choose in which every robot takes a given action for sure.**

* `Rb`: the robots (implicit)
* `A`: their actions (implicit)
* `[DecidableEq A]`: equality of actions is decided
* `e`: the joint action in question: the part of each robot
* `i`: the robot
* `c`: the arranged joint action; it is on the menus where this is needed

The result is a number. -/
def sure (e : Rb → A) (i : Rb) (c : A) : ℝ := if c = e i then 1 else 0

omit [Fintype Rb] [DecidableEq Rb] in
/-- Taking given actions for sure is a way to choose if they are on the menus.

* `Rb`, `A`, `[DecidableEq A]`, `e`: as in `sure`
* `t`: the menu of each robot; none is empty where this is needed (implicit)
* `he`: the joint action in question: the part of each robot

The result says that it is a way to choose. -/
theorem sure_mem {e : Rb → A} (he : ∀ i, e i ∈ t i) : sure e ∈ lawsOf t := fun i => by
  refine ⟨fun c => ite_nonneg zero_le_one le_rfl, fun c hc => ite_eq_right fun h : c = e i =>
    hc (h ▸ Finset.mem_toList.2 (he i)), ?_⟩
  rw [Finset.sum_map_toList]
  exact (Finset.sum_ite_eq' (t i) (e i) fun _ => (1 : ℝ)).trans (ite_eq_left (he i))

omit [DecidableEq Rb] in
/-- If every robot takes a given action for sure, one joint action has probability 1.

* `Rb`, `A`, `[Fintype Rb]`, `a`: as in `joint`
* `[DecidableEq A]`: equality of actions is decided
* `e`: the joint action in question: the part of each robot

The result is an equation. -/
theorem joint_sure (e a : Rb → A) : joint (sure e) a = if ∀ i, a i = e i then 1 else 0 := by
  unfold joint sure
  split_ifs with h
  · exact prod_eq_one fun i _ => ite_eq_left (h i)
  · push Not at h
    obtain ⟨i, hi⟩ := h
    exact prod_eq_zero (mem_univ i) (ite_eq_right hi)

omit [DecidableEq Rb] [DecidableEq A] in
/-- The probability of a joint action is continuous in the choices of the robots.

* `Rb`, `A`, `[Fintype Rb]`, `a`: as in `joint`

The result says that a function is continuous. -/
theorem continuous_joint (a : Rb → A) : Continuous fun q : Rb → A → ℝ => joint q a :=
  continuous_finsetProd _ fun i _ => (continuous_apply (a i)).comp (continuous_apply i)

/-- **The same choices, except that one robot takes a given action for sure.**

* `Rb`, `A`, `q`, `i`: as in `lawsOf_sum`
* `[DecidableEq Rb]`: equality of robots is decided
* `[DecidableEq A]`: equality of actions is decided
* `x`: its action

The result is a number for each robot and action. -/
def withAct (q : Rb → A → ℝ) (i : Rb) (x : A) : Rb → A → ℝ :=
  Function.update q i fun c => if c = x then 1 else 0

omit [Fintype Rb] in
/-- If one robot takes an action of its menu for sure, this is still a way to choose.

* `Rb`, `A`, `t`, `q`, `hq`, `i`: as in `lawsOf_sum`
* `[DecidableEq Rb]`: equality of robots is decided
* `[DecidableEq A]`: equality of actions is decided
* `x`, `hx`: its action

The result says that it is a way to choose. -/
theorem withAct_mem (hq : q ∈ lawsOf t) {i : Rb} {x : A} (hx : x ∈ t i) :
    withAct q i x ∈ lawsOf t := fun j => by
  unfold withAct
  by_cases h : j = i
  · subst h
    rw [Function.update_self]
    refine ⟨fun c => ite_nonneg zero_le_one le_rfl, fun c hc => ite_eq_right fun (e : c = x) =>
      hc (e ▸ Finset.mem_toList.2 hx), ?_⟩
    rw [Finset.sum_map_toList, Finset.sum_ite_eq' (t j) x fun _ => (1 : ℝ), ite_eq_left hx]
  · rw [Function.update_of_ne h]
    exact hq j

/-- If one robot takes a given action for sure, only the joint actions with this action have a
probability other than 0, the product over the other robots.

* `[Fintype Rb]`, `[DecidableEq Rb]`, `[DecidableEq A]`: finitely many robots; equality of robots
  and of actions is decided
* `Rb`, `A`, `q`, `a`: as in `joint`
* `i`: the robot
* `x`: its action

The result is an equation. -/
theorem joint_withAct (q : Rb → A → ℝ) (i : Rb) (x : A) (a : Rb → A) :
    joint (withAct q i x) a = (if a i = x then 1 else 0) * ∏ j ∈ univ.erase i, q j (a j) := by
  unfold joint withAct
  rw [← Finset.mul_prod_erase univ _ (mem_univ i), Function.update_self]
  exact congrArg _ (prod_congr rfl fun j hj => by
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)])

/-- **The mean of a number if one robot takes a given action** and the others choose as they do.

* `[Fintype Rb]`, `[DecidableEq Rb]`, `[DecidableEq A]`: finitely many robots; equality of robots
  and of actions is decided
* `Rb`: the robots (implicit)
* `A`: their actions (implicit)
* `t`: the menu of each robot; none is empty where this is needed
* `q`: what the robots do: probabilities for each of them
* `i`: the robot
* `x`: its action
* `f`: a number for each joint action

The result is a number. -/
def meanIf (t : Rb → Finset A) (q : Rb → A → ℝ) (i : Rb) (x : A) (f : (Rb → A) → ℝ) : ℝ :=
  ∑ a ∈ Fintype.piFinset t, joint (withAct q i x) a * f a

/-- **Averaged over a robot's own choice, `meanIf` is the mean over the joint actions.** So this
average is the same number for every robot.

* `[Fintype Rb]`, `[DecidableEq Rb]`, `[DecidableEq A]`: finitely many robots; equality of robots
  and of actions is decided
* `Rb`, `A`, `t`, `q`, `i`, `f`: as in `meanIf`

The result is an equation. -/
theorem sum_meanIf (t : Rb → Finset A) (q : Rb → A → ℝ) (i : Rb) (f : (Rb → A) → ℝ) :
    ∑ x ∈ t i, q i x * meanIf t q i x f = ∑ a ∈ Fintype.piFinset t, joint q a * f a := by
  unfold meanIf
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun a ha => ?_
  have h1 : ∀ x ∈ t i, q i x * (joint (withAct q i x) a * f a) =
      if a i = x then q i x * ((∏ j ∈ univ.erase i, q j (a j)) * f a) else 0 := fun x _ => by
    rw [joint_withAct]
    split_ifs <;> ring
  rw [sum_congr rfl h1, Finset.sum_ite_eq (t i) (a i),
    ite_eq_left (Fintype.mem_piFinset.1 ha i)]
  unfold joint
  rw [← Finset.mul_prod_erase univ _ (mem_univ i)]
  ring

/-- The mean if one robot takes a given action is continuous in the choices of the robots.

* `[Fintype Rb]`, `[DecidableEq Rb]`, `[DecidableEq A]`: finitely many robots; equality of robots
  and of actions is decided
* `Rb`, `A`, `t`, `i`, `x`, `f`: as in `meanIf`

The result says that a function is continuous. -/
theorem continuous_meanIf (t : Rb → Finset A) (i : Rb) (x : A) (f : (Rb → A) → ℝ) :
    Continuous fun q => meanIf t q i x f := by
  unfold meanIf
  simp only [joint_withAct]
  exact continuous_finsetSum _ fun a _ => (continuous_const.mul (continuous_finsetProd _
    fun j _ => (continuous_apply (a j)).comp (continuous_apply j))).mul continuous_const

/-- The mean if one robot takes a given action is linear in the number.

* `[Fintype Rb]`, `[DecidableEq Rb]`, `[DecidableEq A]`: finitely many robots; equality of robots
  and of actions is decided
* `Rb`, `A`, `t`, `q`, `i`, `x`, `f`: as in `meanIf`
* `g`, `c`, `d`: the two numbers and the factors

The result is an equation. -/
theorem meanIf_lin (t : Rb → Finset A) (q : Rb → A → ℝ) (i : Rb) (x : A) (f g : (Rb → A) → ℝ)
    (c d : ℝ) :
    meanIf t q i x (fun a => c * f a + d * g a) = c * meanIf t q i x f + d * meanIf t q i x g := by
  unfold meanIf
  rw [Finset.mul_sum, Finset.mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun a _ => by ring

omit [DecidableEq A] in
/-- **The loss of a soft choice.** The score falls on average at most by the logarithm of the number
of actions below the score of any single action.

* `A`: their actions (implicit)
* `u`: the menu; it is not empty where this is needed (implicit)
* `w`, `hw`, `h`: the soft choice for these scores
* `σ`: the scores; where a topology is given they are continuous in what they depend on (implicit)
* `a`, `ha`: an action of the menu

The result is an inequality. -/
theorem soft_regret {u : Finset A} {w σ : A → ℝ} (hw : w ∈ lawsOn u.toList)
    (h : ∀ x ∈ u, w x = Real.exp (σ x) / ∑ c ∈ u, Real.exp (σ c)) {a : A} (ha : a ∈ u) :
    ∑ x ∈ u, w x * (σ a - σ x) ≤ Real.log u.card := by
  let R1 : StepRule Unit A :=
    { rank := fun _ => 0, moves := fun _ => True, menu := fun _ => u.toList, score := fun _ _ => σ }
  have h1 : R1.SolvesAt (fun _ => w) () := ⟨hw, fun x hx => by
    have h2 := h x (Finset.mem_toList.1 hx)
    rw [← Finset.sum_map_toList] at h2
    exact h2⟩
  have h2 := StepRule.SolvesAt.regret h1 (Finset.nodup_toList _) (Finset.mem_toList.2 ha)
  have h3 : ((R1.menu ()).length : ℝ) = u.card := by exact_mod_cast Finset.length_toList _
  rw [h3] at h2
  exact (Finset.sum_map_toList _ _).symm.le.trans h2

/-- **A rule for several robots**: a menu and a score for each of them. The score reads what the
robots do at all states, and their choices at the present one.

* `X`: the states
* `Rb`: the robots
* `A`: their actions

Its fields are the order of the states, the menus and the scores. -/
structure TeamRule (X Rb A : Type) where
  /-- how many steps can still follow; later states have a lower rank -/
  rank : X → ℕ
  /-- the states with a choice -/
  moves : X → Prop
  /-- what each robot can do at a state -/
  menu : X → Rb → Finset A
  /-- the score of an action, from what the robots do at all states and their choices here -/
  score : (X → (Rb → A) → ℝ) → X → (Rb → A → ℝ) → Rb → A → ℝ

namespace TeamRule

variable (R : TeamRule X Rb A)

/-- The rule as a step rule on joint actions. Only its menus and its order are used here.

* `[Fintype Rb]`, `[DecidableEq Rb]`: finitely many robots; equality of robots is decided
* `X`: the states (implicit)
* `Rb`: the robots (implicit)
* `A`: their actions (implicit)
* `R`: the rule; it satisfies `TeamRule.Ok` where this is needed

The result is a step rule. -/
noncomputable def whole : StepRule X (Rb → A) where
  rank := R.rank
  moves := R.moves
  menu s := (Fintype.piFinset (R.menu s)).toList
  score _ _ _ := 0

/-- **The joint behaviour**: the robots draw independently at each state.

* `X`, `Rb`, `A`, `[Fintype Rb]`: as in `whole`
* `p`: behaviours of all robots; they follow the rule, or are picked, where this is needed
* `s`: the state

The result is a probability for each joint action. -/
def together (p : X → Rb → A → ℝ) (s : X) : (Rb → A) → ℝ := joint (p s)

/-- **Choices at a state that follow the rule**: each robot takes its actions with probabilities
proportional to `exp(score)`, and the scores read these same choices.

* `X`, `Rb`, `A`, `R`: as in `whole`
* `P`: what the robots do together at all states; it consists of probabilities
* `s`: a state with a choice
* `q`: the choices at the state

The result is a condition on the choices. -/
def SolvesAt (P : X → (Rb → A) → ℝ) (s : X) (q : Rb → A → ℝ) : Prop :=
  q ∈ lawsOf (R.menu s) ∧ ∀ i, ∀ x ∈ R.menu s i,
    q i x = Real.exp (R.score P s q i x) / ∑ c ∈ R.menu s i, Real.exp (R.score P s q i c)

/-- **A behaviour that follows the rule** at every state with a choice.

* `X`, `Rb`, `A`, `[Fintype Rb]`, `R`: as in `whole`
* `p`: behaviours of all robots; they follow the rule, or are picked, where this is needed

The result is a condition on the behaviour. -/
def Follows (p : X → Rb → A → ℝ) : Prop :=
  ∀ s, R.moves s → R.SolvesAt (together p) s (p s)

/-- **What the rule needs so that some behaviour follows it.**

* `[Fintype Rb]`, `[DecidableEq Rb]`: finitely many robots; equality of robots is decided
* `X`, `Rb`, `A`, `R`: as in `whole`

Its fields are the conditions. -/
structure Ok : Prop where
  /-- every robot has an action -/
  nonempty : ∀ s, R.moves s → ∀ i, (R.menu s i).Nonempty
  /-- the score reads what the robots do later, and their choices here, but nothing else -/
  reads : ∀ P P', R.whole.Laws P → R.whole.Laws P' → ∀ s, R.moves s → R.whole.SameLater P P' s →
    ∀ q ∈ lawsOf (R.menu s), ∀ i, ∀ x ∈ R.menu s i, R.score P s q i x = R.score P' s q i x
  /-- the score is continuous in the choices here -/
  cont : ∀ P, R.whole.Laws P → ∀ s, R.moves s → ∀ i, ∀ x ∈ R.menu s i,
    ContinuousOn (fun q => R.score P s q i x) (lawsOf (R.menu s))

/-- **The picked choices at a state**: among all that follow the rule there they are the greatest by
a list of numbers, the first number first.

* `X`, `Rb`, `A`, `[Fintype Rb]`, `R`: as in `whole`
* `[DecidableEq X]`: equality of states is decided
* `crit`: the numbers that pick; they read what happens from the state on, are continuous, or
  determine what the scores read
* `P`: what the robots do together at all states; it consists of probabilities
* `s`: a state with a choice
* `q`: the choices at the state

The result is a condition on the choices. -/
def PickedAt [DecidableEq X] (crit : List ((X → (Rb → A) → ℝ) → X → ℝ)) (P : X → (Rb → A) → ℝ)
    (s : X) (q : Rb → A → ℝ) : Prop :=
  R.SolvesAt P s q ∧ ∀ q', R.SolvesAt P s q' →
    AtLeast (crit.map fun c q => c (Function.update P s (joint q)) s) q q'

/-- **A picked behaviour**: at every state with a choice its choices are the picked ones.

* `X`, `Rb`, `A`, `[Fintype Rb]`, `R`: as in `whole`
* `[DecidableEq X]`: equality of states is decided
* `crit`: the numbers that pick; they read what happens from the state on, are continuous, or
  determine what the scores read
* `p`: behaviours of all robots; they follow the rule, or are picked, where this is needed

The result is a condition on the behaviour. -/
def Picked [DecidableEq X] (crit : List ((X → (Rb → A) → ℝ) → X → ℝ))
    (p : X → Rb → A → ℝ) : Prop := ∀ s, R.moves s → R.PickedAt crit (together p) s (p s)

/-- **The robots take turns**: at each state all robots but one have a single action.

* `X`, `Rb`, `A`, `R`: as in `whole`
* `who`: the robot whose turn it is at each state

Its field is the condition. -/
structure Turns (who : X → Rb) : Prop where
  /-- every robot except the one whose turn it is has a single action -/
  single : ∀ s, R.moves s → ∀ j, j ≠ who s → ∃ a, R.menu s j = {a}

/-- **The score of the robot whose turn it is does not read its own choice.**

* `[Fintype Rb]`, `[DecidableEq Rb]`: finitely many robots; equality of robots is decided
* `X`, `Rb`, `A`, `R`: as in `whole`
* `who`: the robot whose turn it is at each state

The result is a condition. -/
def Free (who : X → Rb) : Prop :=
  ∀ P, R.whole.Laws P → ∀ s, R.moves s → ∀ q ∈ lawsOf (R.menu s), ∀ q' ∈ lawsOf (R.menu s),
    (∀ j, j ≠ who s → q j = q' j) →
      ∀ x ∈ R.menu s (who s), R.score P s q (who s) x = R.score P s q' (who s) x

/-- **The numbers that pick determine what the score reads**: if two choices of the robot whose turn
it is give the same numbers, they give the same score.

* `[Fintype Rb]`, `[DecidableEq Rb]`: finitely many robots; equality of robots is decided
* `X`, `Rb`, `A`, `R`: as in `whole`
* `[DecidableEq X]`: equality of states is decided
* `crit`: the numbers that pick; they read what happens from the state on, are continuous, or
  determine what the scores read
* `who`: the robot whose turn it is at each state

The result is a condition. -/
def Separates [DecidableEq X] (crit : List ((X → (Rb → A) → ℝ) → X → ℝ)) (who : X → Rb) : Prop :=
  ∀ P, R.whole.Laws P → ∀ s, R.moves s → ∀ q ∈ lawsOf (R.menu s), ∀ q' ∈ lawsOf (R.menu s),
    (∀ j, j ≠ who s → q j = q' j) →
      (∀ c ∈ crit, c (Function.update P s (joint q)) s = c (Function.update P s (joint q')) s) →
        ∀ x ∈ R.menu s (who s), R.score P s q (who s) x = R.score P s q' (who s) x

variable {R}

omit [DecidableEq A] in
/-- A behaviour that follows the rule consists of probabilities.

* `[Fintype Rb]`, `[DecidableEq Rb]`: finitely many robots; equality of robots is decided
* `X`, `Rb`, `A`, `R`: as in `whole`
* `p`: behaviours of all robots; they follow the rule, or are picked, where this is needed
  (implicit)
* `h`: it follows the rule, or is picked

The result says that it consists of probabilities. -/
theorem Follows.laws {p : X → Rb → A → ℝ} (h : R.Follows p) :
    R.whole.Laws (together p) := fun s hs => joint_mem (h s hs).1

omit [DecidableEq A] in
/-- What follows the rule at a state does not depend on what the robots do at states that are not
later ones.

* `[Fintype Rb]`, `[DecidableEq Rb]`: finitely many robots; equality of robots is decided
* `X`, `Rb`, `A`, `R`: as in `whole`
* `hR`: the rule; it satisfies `TeamRule.Ok` where this is needed
* `P`, `P'`, `hP`, `hP'`: what the robots do together at all states; it consists of probabilities
* `s`, `hs`: a state with a choice
* `hl`: both are the same at later states
* `q`: the choices at the state (implicit)
* `h`: the choices follow the rule, or are picked, for the first of them

The result says that the choices follow the rule for the second one, too. -/
theorem SolvesAt.congr (hR : R.Ok) {P P' : X → (Rb → A) → ℝ} (hP : R.whole.Laws P)
    (hP' : R.whole.Laws P') {s : X} (hs : R.moves s) (hl : R.whole.SameLater P P' s)
    {q : Rb → A → ℝ} (h : R.SolvesAt P s q) : R.SolvesAt P' s q :=
  ⟨h.1, fun i x hx => by
    rw [h.2 i x hx, hR.reads P P' hP hP' s hs hl q h.1 i x hx,
      sum_congr rfl fun c hc => congrArg Real.exp (hR.reads P P' hP hP' s hs hl q h.1 i c hc)]⟩

omit [DecidableEq A] in
/-- **At each state some choices follow the rule**, whatever the robots do later.

* `[Fintype Rb]`, `[DecidableEq Rb]`: finitely many robots; equality of robots is decided
* `X`, `Rb`, `A`, `R`: as in `whole`
* `hR`: the rule; it satisfies `TeamRule.Ok` where this is needed
* `P`, `hP`: what the robots do together at all states; it consists of probabilities
* `s`, `hs`: a state with a choice

The result says that such choices exist. -/
theorem solves_exists (hR : R.Ok) {P : X → (Rb → A) → ℝ} (hP : R.whole.Laws P) {s : X}
    (hs : R.moves s) : ∃ q, R.SolvesAt P s q := by
  let l : Rb → List A := fun i => (R.menu s i).toList
  have h0 : ∀ i, l i ≠ [] := fun i => Finset.toList_eq_nil.not.2 (hR.nonempty s hs i).ne_empty
  have h1 : ∀ i, (l i).Nodup := fun i => Finset.nodup_toList _
  have hB : behaviours (fun _ : Rb => True) l = lawsOf (R.menu s) := behaviours_eq_lawsOf _
  obtain ⟨p, hp⟩ := fixed_on_behaviours (c := fun _ : Rb => True) (l := l)
    (behaviours_nonempty fun i _ => ⟨h0 i, h1 i⟩)
    (F := fun q i => (boltz (l i) (R.score P s q.1 i)).toFinsupp)
    (fun q i => ⟨fun _ => boltz_mem (h0 i) (h1 i) _, fun h => absurd trivial h⟩)
    (continuous_pi fun i => continuous_pi fun x => continuous_boltz (h0 i) (h1 i)
      (fun a ha => by
        have h := hR.cont P hP s hs i a (Finset.mem_toList.1 ha)
        rw [← hB] at h
        exact continuousOn_iff_continuous_domRestrict.1 h) x)
  refine ⟨p.1, hB ▸ p.2, fun i x hx => ?_⟩
  have h2 : p.1 i x = _ := congrFun (congrFun hp.symm i) x
  rw [h2]
  refine (boltz_apply (h1 i) _ (Finset.mem_toList.2 hx)).trans ?_
  rw [Finset.sum_map_toList]

omit [DecidableEq A] in
/-- The choices that follow the rule at a state form a compact set.

* `[Fintype Rb]`, `[DecidableEq Rb]`: finitely many robots; equality of robots is decided
* `X`, `Rb`, `A`, `R`: as in `whole`
* `hR`: the rule; it satisfies `TeamRule.Ok` where this is needed
* `P`, `hP`: what the robots do together at all states; it consists of probabilities
* `s`, `hs`: a state with a choice

The result says that a set is compact. -/
theorem isCompact_solutions (hR : R.Ok) {P : X → (Rb → A) → ℝ} (hP : R.whole.Laws P) {s : X}
    (hs : R.moves s) : IsCompact {q | R.SolvesAt P s q} := by
  have hK : IsCompact (lawsOf (R.menu s)) := by
    have e : lawsOf (R.menu s) = Set.univ.pi fun i => lawsOn (R.menu s i).toList := by
      ext q
      exact ⟨fun h i _ => h i, fun h i => h i trivial⟩
    rw [e]
    exact isCompact_univ_pi fun i => isCompact_lawsOn _
  have e : {q | R.SolvesAt P s q} = lawsOf (R.menu s) ∩ ⋂ i, ⋂ x ∈ R.menu s i,
      {q | q ∈ lawsOf (R.menu s) ∧
      q i x = Real.exp (R.score P s q i x) / ∑ c ∈ R.menu s i, Real.exp (R.score P s q i c)} := by
    ext q
    simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
    exact ⟨fun h => ⟨h.1, fun i x hx => ⟨h.1, h.2 i x hx⟩⟩,
      fun h => ⟨h.1, fun i x hx => (h.2 i x hx).2⟩⟩
  rw [e]
  refine hK.inter_right (isClosed_iInter fun i => isClosed_iInter fun x =>
    isClosed_iInter fun hx => ?_)
  have h0 : ContinuousOn (fun q : Rb → A → ℝ => q i x) (lawsOf (R.menu s)) :=
    (by fun_prop : Continuous fun q : Rb → A → ℝ => q i x).continuousOn
  have h1 : ContinuousOn (fun q : Rb → A → ℝ => q i x - Real.exp (R.score P s q i x) /
      ∑ c ∈ R.menu s i, Real.exp (R.score P s q i c)) (lawsOf (R.menu s)) :=
    h0.sub ((hR.cont P hP s hs i x hx).rexp.div
        (continuousOn_finsetSum _ fun c hc => (hR.cont P hP s hs i c hc).rexp) fun q _ =>
          (sum_pos (fun c _ => Real.exp_pos _) ⟨x, hx⟩).ne')
  have h2 := h1.preimage_isClosed_of_isClosed hK.isClosed (isClosed_singleton (x := (0 : ℝ)))
  convert h2 using 1
  ext q
  simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff,
    sub_eq_zero]

omit [DecidableEq A] in
/-- What is picked at a state does not depend on what the robots do at states that are not later
ones.

* `[Fintype Rb]`, `[DecidableEq Rb]`: finitely many robots; equality of robots is decided
* `X`, `Rb`, `A`, `R`: as in `whole`
* `[DecidableEq X]`: equality of states is decided
* `hR`: the rule; it satisfies `TeamRule.Ok` where this is needed
* `crit`, `hr`: the numbers that pick; they read what happens from the state on, are continuous, or
  determine what the scores read
* `P`, `P'`, `hP`, `hP'`: what the robots do together at all states; it consists of probabilities
* `s`, `hs`: a state with a choice
* `hl`: both are the same at later states
* `q`: the choices at the state (implicit)
* `h`: the choices follow the rule, or are picked, for the first of them

The result says that the choices are picked for the second one, too. -/
theorem PickedAt.congr [DecidableEq X] (hR : R.Ok) {crit : List ((X → (Rb → A) → ℝ) → X → ℝ)}
    (hr : ∀ c ∈ crit, R.whole.FromNow c) {P P' : X → (Rb → A) → ℝ} (hP : R.whole.Laws P)
    (hP' : R.whole.Laws P') {s : X} (hs : R.moves s) (hl : R.whole.SameLater P P' s)
    {q : Rb → A → ℝ} (h : R.PickedAt crit P s q) : R.PickedAt crit P' s q := by
  refine ⟨h.1.congr hR hP hP' hs hl, fun q' hq' => ?_⟩
  have hq2 : R.SolvesAt P s q' := hq'.congr hR hP' hP hs fun s' h1 h2 => (hl s' h1 h2).symm
  have h1 := h.2 q' hq2
  have h2 := StepRule.atLeast_later (R := R.whole) hr hP hP' hs hl (joint_mem h.1.1)
    (joint_mem hq'.1)
  have e : ∀ P : X → (Rb → A) → ℝ, (crit.map fun c q => c (Function.update P s (joint q)) s) =
      (crit.map fun c Q => c (Function.update P s Q) s).map
        fun (c : ((Rb → A) → ℝ) → ℝ) q => c (joint q) := fun P => by
    rw [List.map_map]
    rfl
  rw [e, atLeast_map] at h1 ⊢
  exact h2 h1

omit [DecidableEq A] in
/-- **A picked behaviour exists.**

* `[Fintype Rb]`, `[DecidableEq Rb]`: finitely many robots; equality of robots is decided
* `X`: the states (implicit)
* `Rb`: the robots (implicit)
* `A`: their actions (implicit)
* `R`, `hR`: the rule; it satisfies `TeamRule.Ok` where this is needed
* `[DecidableEq X]`: equality of states is decided
* `crit`, `hr`, `hc`: the numbers that pick; they read what happens from the state on, are
  continuous, or determine what the scores read

The result says that such a behaviour exists. -/
theorem exists_picked [DecidableEq X] (hR : R.Ok) {crit : List ((X → (Rb → A) → ℝ) → X → ℝ)}
    (hr : ∀ c ∈ crit, R.whole.FromNow c) (hc : ∀ c ∈ crit, R.whole.ContNow c) :
    ∃ p, R.Picked crit p := by
  obtain ⟨P, hP, h⟩ := StepRule.build (R := R.whole)
    (fun s hs => Finset.toList_eq_nil.not.2
      (Fintype.piFinset_nonempty.2 (hR.nonempty s hs)).ne_empty)
    (fun s _ => Finset.nodup_toList _)
    (good := fun P s Q => ∃ q, R.PickedAt crit P s q ∧ joint q = Q)
    (fun P hP s hs => by
      obtain ⟨q, hq, hb⟩ := atLeast_exists (crit.map fun c q => c (Function.update P s (joint q)) s)
        (isCompact_solutions hR hP hs) (solves_exists hR hP hs) fun d hd => by
          obtain ⟨c, hc', rfl⟩ := List.mem_map.1 hd
          exact (hc c hc' P hP s hs).comp (continuous_pi continuous_joint).continuousOn
            fun q hq => joint_mem hq.1
      exact ⟨joint q, joint_mem hq.1, q, ⟨hq, hb⟩, rfl⟩)
    (fun P P' hP hP' s hs hl Q _ h => by
      obtain ⟨q, hq, e⟩ := h
      exact ⟨q, hq.congr hR hr hP hP' hs hl, e⟩)
  choose! p hp using h
  refine ⟨p, fun s hs => ?_⟩
  have hl : R.whole.Laws (together p) := fun s hs => joint_mem (hp s hs).1.1.1
  exact (hp s hs).1.congr hR hr hP hl hs fun s' hs' _ => (hp s' hs').2.symm

omit [DecidableEq Rb] [DecidableEq A] in
/-- A picked behaviour follows the rule.

* `X`, `Rb`, `A`, `[Fintype Rb]`, `R`, `[DecidableEq X]`, `crit`: as in `exists_picked`
* `p`: behaviours of all robots; they follow the rule, or are picked, where this is needed
  (implicit)
* `h`: it follows the rule, or is picked

The result says that it follows the rule. -/
theorem Picked.follows [DecidableEq X] {crit : List ((X → (Rb → A) → ℝ) → X → ℝ)}
    {p : X → Rb → A → ℝ} (h : R.Picked crit p) : R.Follows p := fun s hs => (h s hs).1

omit [DecidableEq A] in
/-- **A behaviour that follows the rule exists**, for any number of robots.

* `[Fintype Rb]`, `[DecidableEq Rb]`: finitely many robots; equality of robots is decided
* `X`, `Rb`, `A`, `R`, `hR`: as in `exists_picked`

The result says that such a behaviour exists. -/
theorem exists_follows (hR : R.Ok) : ∃ p, R.Follows p := by
  classical
  obtain ⟨p, hp⟩ := exists_picked hR (crit := []) (fun _ h => absurd h List.not_mem_nil)
    fun _ h => absurd h List.not_mem_nil
  exact ⟨p, hp.follows⟩

omit [DecidableEq A] in
/-- **Also one with given choices at one state exists, if these choices follow the rule there
whatever comes later.** So several such choices at a state give several behaviours that follow the
rule everywhere.

* `[Fintype Rb]`, `[DecidableEq Rb]`: finitely many robots; equality of robots is decided
* `X`, `Rb`, `A`, `R`, `hR`: as in `exists_picked`
* `s₀`, `hs₀`: a state at which robots choose (`s₀` implicit)
* `q₀`, `h₀`: the given choices; they follow the rule at `s₀` for all later choices (`q₀` implicit)

The result says that such a behaviour exists. -/
theorem exists_follows_at (hR : R.Ok) {s₀ : X} (hs₀ : R.moves s₀) {q₀ : Rb → A → ℝ}
    (h₀ : ∀ P, R.whole.Laws P → R.SolvesAt P s₀ q₀) : ∃ p, R.Follows p ∧ p s₀ = q₀ := by
  obtain ⟨P, hP, h⟩ := StepRule.build (R := R.whole)
    (fun s hs => Finset.toList_eq_nil.not.2
      (Fintype.piFinset_nonempty.2 (hR.nonempty s hs)).ne_empty)
    (fun s _ => Finset.nodup_toList _)
    (good := fun P s Q => ∃ q, R.SolvesAt P s q ∧ joint q = Q ∧ (s = s₀ → q = q₀))
    (fun P hP s hs => by
      by_cases e : s = s₀
      · subst e
        exact ⟨joint q₀, joint_mem (h₀ P hP).1, q₀, h₀ P hP, rfl, fun _ => rfl⟩
      · obtain ⟨q, hq⟩ := solves_exists hR hP hs
        exact ⟨joint q, joint_mem hq.1, q, hq, rfl, fun h => absurd h e⟩)
    (fun P P' hP hP' s hs hl Q _ h => by
      obtain ⟨q, hq, e⟩ := h
      exact ⟨q, hq.congr hR hP hP' hs hl, e⟩)
  choose! p hp using h
  have hl : R.whole.Laws (together p) := fun s hs => joint_mem (hp s hs).1.1
  exact ⟨p, fun s hs => (hp s hs).1.congr hR hP hl hs fun s' hs' _ => (hp s' hs').2.1.symm,
    (hp s₀ hs₀).2.2 rfl⟩

omit [Fintype Rb] [DecidableEq Rb] [DecidableEq A] in
/-- If the robots take turns, the robots whose turn it is not have only one way to choose.

* `X`, `Rb`, `A`, `R`: as in `whole`
* `who`, `ht`: the robot whose turn it is at each state
* `s`, `hs`: a state with a choice
* `q`, `q'`, `hq`, `hq'`: two ways to choose at the state
* `j`, `hj`: a robot whose turn it is not

The result is an equation. -/
theorem Turns.others {who : X → Rb} (ht : R.Turns who) {s : X} (hs : R.moves s)
    {q q' : Rb → A → ℝ} (hq : q ∈ lawsOf (R.menu s)) (hq' : q' ∈ lawsOf (R.menu s)) {j : Rb}
    (hj : j ≠ who s) : q j = q' j := by
  obtain ⟨a, ha⟩ := ht.single s hs j hj
  have h1 := lawsOf_sum hq j
  have h2 := lawsOf_sum hq' j
  rw [ha, sum_singleton] at h1 h2
  refine lawsOn_ext (hq j) (hq' j) fun x hx => ?_
  rw [Finset.mem_toList, ha, Finset.mem_singleton] at hx
  rw [hx, h1, h2]

omit [Fintype Rb] [DecidableEq A] in
/-- If the robots take turns, two choices that follow the rule and in which the robot whose turn it
is has the same scores are the same.

* `X`, `Rb`, `A`, `[DecidableEq Rb]`, `R`: as in `whole`
* `who`, `ht`: the robot whose turn it is at each state
* `P`: what the robots do together at all states; it consists of probabilities (implicit)
* `s`, `hs`: a state with a choice
* `q`, `q'`, `hq`, `hq'`: two choices that follow the rule at the state
* `e`: the robot whose turn it is has the same scores in both

The result is an equation. -/
theorem Turns.unique {who : X → Rb} (ht : R.Turns who) {P : X → (Rb → A) → ℝ} {s : X}
    (hs : R.moves s) {q q' : Rb → A → ℝ} (hq : R.SolvesAt P s q) (hq' : R.SolvesAt P s q')
    (e : ∀ x ∈ R.menu s (who s), R.score P s q (who s) x = R.score P s q' (who s) x) : q = q' := by
  funext j
  by_cases hj : j = who s
  · subst hj
    refine lawsOn_ext (hq.1 _) (hq'.1 _) fun x hx => ?_
    have hx' := Finset.mem_toList.1 hx
    rw [hq.2 _ x hx', hq'.2 _ x hx', e x hx',
      sum_congr rfl fun c hc => congrArg Real.exp (e c hc)]
  · exact ht.others hs hq.1 hq'.1 hj

omit [DecidableEq A] in
/-- Two behaviours are the same if at each state they are the same as soon as they are the same
later.

* `[Fintype Rb]`, `[DecidableEq Rb]`: finitely many robots; equality of robots is decided
* `X`, `Rb`, `A`, `R`: as in `whole`
* `p`, `p'`: behaviours of all robots; they follow the rule, or are picked, where this is needed
  (implicit)
* `h`: if they are the same at later states, they are the same here
* `s`: the state

The result is an equation. -/
theorem same_of {p p' : X → Rb → A → ℝ}
    (h : ∀ s, R.moves s → R.whole.SameLater (together p) (together p') s → p' s = p s) :
    ∀ s, R.moves s → p' s = p s := by
  intro s
  induction hn : R.rank s using Nat.strong_induction_on generalizing s with
  | _ n ih =>
    intro hs
    exact h s hs fun s' hs' hr => congrArg joint (ih _ (hn ▸ hr) s' rfl hs').symm

omit [DecidableEq A] in
/-- **If the robots take turns and no score reads the robot's own choice, only one behaviour follows
the rule**, up to what the robots do where there is no choice.

* `[Fintype Rb]`, `[DecidableEq Rb]`: finitely many robots; equality of robots is decided
* `X`: the states (implicit)
* `Rb`: the robots (implicit)
* `A`: their actions (implicit)
* `R`, `hR`: the rule; it satisfies `TeamRule.Ok` where this is needed
* `who`, `ht`: the robot whose turn it is at each state
* `hf`: its score does not read its own choice
* `p`, `p'`, `hp`, `hp'`: behaviours of all robots; they follow the rule, or are picked, where this
  is needed
* `s`: a state with a choice

The result is an equation. -/
theorem follows_unique (hR : R.Ok) {who : X → Rb} (ht : R.Turns who) (hf : R.Free who)
    {p p' : X → Rb → A → ℝ} (hp : R.Follows p) (hp' : R.Follows p') :
    ∀ s, R.moves s → p' s = p s :=
  same_of fun s hs hl => by
    have h1 : R.SolvesAt (together p) s (p' s) := (hp' s hs).congr hR hp'.laws hp.laws hs
      fun s' h1 h2 => (hl s' h1 h2).symm
    exact ht.unique hs h1 (hp s hs) (hf _ hp.laws s hs _ h1.1 _ (hp s hs).1
      fun j hj => ht.others hs h1.1 (hp s hs).1 hj)

omit [DecidableEq A] in
/-- **If the robots take turns and the numbers that pick determine what the scores read, only one
behaviour is picked**, up to what the robots do where there is no choice.

* `[Fintype Rb]`, `[DecidableEq Rb]`: finitely many robots; equality of robots is decided
* `X`: the states (implicit)
* `Rb`: the robots (implicit)
* `A`: their actions (implicit)
* `R`, `hR`: the rule; it satisfies `TeamRule.Ok` where this is needed
* `[DecidableEq X]`: equality of states is decided
* `crit`, `hr`, `hs'`: the numbers that pick; they read what happens from the state on, are
  continuous, or determine what the scores read
* `who`, `ht`: the robot whose turn it is at each state
* `p`, `p'`, `hp`, `hp'`: behaviours of all robots; they follow the rule, or are picked, where this
  is needed
* `s`: a state with a choice

The result is an equation. -/
theorem picked_unique [DecidableEq X] (hR : R.Ok) {crit : List ((X → (Rb → A) → ℝ) → X → ℝ)}
    (hr : ∀ c ∈ crit, R.whole.FromNow c) {who : X → Rb} (ht : R.Turns who)
    (hs' : R.Separates crit who) {p p' : X → Rb → A → ℝ} (hp : R.Picked crit p)
    (hp' : R.Picked crit p') : ∀ s, R.moves s → p' s = p s :=
  same_of fun s hs hl => by
    have h0 := hp s hs
    have h1 : R.PickedAt crit (together p) s (p' s) := (hp' s hs).congr hR hr hp'.follows.laws
      hp.follows.laws hs fun s' h1 h2 => (hl s' h1 h2).symm
    refine ht.unique hs h1.1 h0.1 (hs' _ hp.follows.laws s hs _ h1.1.1 _ h0.1.1
      (fun j hj => ht.others hs h1.1.1 h0.1.1 hj) fun c hc => ?_)
    exact atLeast_antisymm (h1.2 _ h0.1) (h0.2 _ h1.1) _ (List.mem_map_of_mem hc)

end TeamRule

end SafeAgents.Constrained
