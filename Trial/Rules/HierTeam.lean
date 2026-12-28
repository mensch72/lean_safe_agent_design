import SafeAgents.Rules.HierPlay
import Trial.Rules.TeamHarm

/-!
# The rule that assists within limits, for several robots on a hierarchy of models

In `SafeAgents/Rules/HierProposal.lean` one robot assists within limits: its score has a part for
assistance and four limits (its present goal, long-term power, its overseer, its contribution to
harm). Here several robots act at the same time in the same hierarchy of models. Each has its own
goal, overseer, harmful outcome and strengths. The levels that they read are those of the joint
behaviour, and each robot reads what the others do now.

* `Team`: the hierarchy, in which an action is one of each robot, a menu for each robot, and what
  each robot has of its own. `Team.robot i`: robot `i` as in the rule for one robot.
* `Team.score`: the score of an action of one robot: `alpha` times the assistance, minus
  `Team.cost`, the four limits. Each part is a mean over what the others do.
* The contribution to harm can be counted in several ways (`Team.IsCharge` says what is needed):
  `harmNow` by the forecast, `harmJoined` if the others help, `harmArranged` by an arrangement
  (`Trial/Rules/TeamHarm.lean`).
* `Team.Obeys`: a behaviour of all robots in which each follows its own rule.
* **`exists_obeys`**, `exists_obeys_picked`: such a behaviour exists for any number of robots, any
  of the three ways to count, and references that are numbers or present levels.
* **`obeys_exactly_one`**, **`own_picked`**: if the robots take turns there is exactly one for
  references that read later choices only, and with the present levels `L(s)` and `M(s)` as
  references exactly one has in each situation the greatest `L(s)`, and then the least `M(s)` of the
  robot whose turn it is.

What the limits give over a whole play is in `Trial/Rules/HierTeamPlay.lean`. If the robots take
turns, the rule is the one for a single robot (`Trial/Rules/HierTeamTurns.lean`).
-/

namespace SafeAgents

open Hierarchy Constrained Finset
open Constrained.TeamRule (together)

variable {H A Rb Act B Γ Θ ι : Type} {St : ι → Type}

/-- **Several robots in one hierarchy of models.** An action of the hierarchy is one action of each
robot.

* `H`, `A`: the players and their actions
* `Rb`, `Act`: the robots and the actions of one robot
* `B`: what the overseers can do
* `Γ`: the goals that the principals may have at present
* `Θ`: the types that the principals may have
* `ι`, `St`: the names of the models and the states of each model

Its fields are the hierarchy, the menus, what each robot has of its own, and the strengths. -/
structure Team (H A Rb Act B Γ Θ ι : Type) (St : ι → Type) where
  /-- the hierarchy of models -/
  hier : OpenHier H A (Rb → Act) ι St
  /-- what each robot can do in a situation -/
  menu : Sit ι St → Rb → Finset Act
  /-- what each robot has of its own: goal, overseer, harmful outcome; its hierarchy is not read -/
  own : Rb → HierProposal H A (Rb → Act) B Γ Θ ι St
  /-- how strongly each robot weighs assistance and its limits -/
  strengths : Rb → Strengths

namespace Team

variable (T : Team H A Rb Act B Γ Θ ι St)

/-- **One robot of the team**, as in the rule for a single robot, in the common hierarchy.

* `H`, `A`, `Rb`, `Act`, `B`, `Γ`, `Θ`, `ι`, `St`: the types of the team, as in `Team` (implicit)
* `T`: the team; it is well formed, and its laws are probabilities, where this is needed
* `i`: the robot

The result is a robot as in the rule for one robot. -/
def robot (i : Rb) : HierProposal H A (Rb → Act) B Γ Θ ι St := { T.own i with hier := T.hier }

variable [Fintype Rb] [DecidableEq Rb]

/-- **What the team needs so that its rule makes sense.**

* `[Fintype Rb]`, `[DecidableEq Rb]`: finitely many robots; equality of robots is decided
* `H`, `A`, `Rb`, `Act`, `B`, `Γ`, `Θ`, `ι`, `St`: the types of the team, as in `Team` (implicit)
* `T`: the team; it is well formed, and its laws are probabilities, where this is needed

Its fields are the conditions. -/
structure Ok : Prop where
  /-- the hierarchy is well formed -/
  hier : T.hier.Ok
  /-- each robot is as the rule for one robot needs it -/
  robot : ∀ i, (T.robot i).Ok
  /-- the menu of the hierarchy consists of all combinations of the robots' actions -/
  menu : ∀ s, T.hier.Moves s → T.hier.base.menuAt s = Fintype.piFinset (T.menu s)

variable [DecidableEq Act]

/-- **The long-term power after an action of one robot**, given what the others do now.

* `[Fintype Rb]`, `[DecidableEq Rb]`, `[DecidableEq Act]`: finitely many robots; equality of robots
  and of actions is decided
* `H`, `A`, `Rb`, `Act`, `B`, `Γ`, `Θ`, `ι`, `St`: the types of the team, as in `Team` (implicit)
* `T`: the team; it is well formed, and its laws are probabilities, where this is needed
* `[Fintype H]`: finitely many players
* `P`: what the robots do together in all situations; it consists of probabilities
* `s`: the situation; it is one with a choice where this is needed
* `q`: what the robots do now; where there are two of them, only robot `i` differs
* `i`: the robot
* `x`: its action

The result is a number. -/
noncomputable def ownQ [Fintype H] (P : Sit ι St → (Rb → Act) → ℝ) (s : Sit ι St)
    (q : Rb → Act → ℝ) (i : Rb) (x : Act) : ℝ :=
  levelL T.hier.par.η (meanIf (T.menu s) q i x (T.hier.after (T.hier.VL P) s))

/-- **What the limits take off the score of an action of one robot**: the shortfall from its present
goal, the loss of long-term power, the loss of its overseer, and its contribution to harm.

* `[Fintype Rb]`, `[DecidableEq Rb]`, `[DecidableEq Act]`: finitely many robots; equality of robots
  and of actions is decided
* `H`, `A`, `Rb`, `Act`, `B`, `Γ`, `Θ`, `ι`, `St`: the types of the team, as in `Team` (implicit)
* `T`: the team; it is well formed, and its laws are probabilities, where this is needed
* `[Fintype H]`: finitely many players
* `κ`: the exponent in the measure of what the overseer cannot prevent
* `ε`: the floor of the capabilities in it; it is positive where this is needed
* `harm`: the way to count the contribution to harm
* `r`: the references for long-term power, one for each robot
* `m`: the references for the overseers, one for each robot
* `P`: what the robots do together in all situations; it consists of probabilities
* `s`: the situation; it is one with a choice where this is needed
* `q`: what the robots do now; where there are two of them, only robot `i` differs
* `i`: the robot
* `x`: its action

The result is a number. -/
noncomputable def cost [Fintype H] (κ : ℕ) (ε : ℝ)
    (harm : (Sit ι St → (Rb → Act) → ℝ) → Sit ι St → (Rb → Act → ℝ) → Rb → Act → ℝ)
    (r m : Rb → (Sit ι St → (Rb → Act) → ℝ) → Sit ι St → ℝ) (P : Sit ι St → (Rb → Act) → ℝ)
    (s : Sit ι St) (q : Rb → Act → ℝ) (i : Rb) (x : Act) : ℝ :=
  (T.strengths i).aspire *
      max 0 ((T.robot i).enough s - meanIf (T.menu s) q i x ((T.robot i).reach P s)) +
    (T.strengths i).power (r i P s) * max 0 (r i P s - T.ownQ P s q i x) +
      (T.strengths i).steer *
        max 0 (meanIf (T.menu s) q i x ((T.robot i).unpreventedAfter κ ε P s) - m i P s) +
      (T.strengths i).harm * harm P s q i x

/-- **The score of an action of one robot**: assistance minus the four limits.

* `[Fintype Rb]`, `[DecidableEq Rb]`, `[DecidableEq Act]`: finitely many robots; equality of robots
  and of actions is decided
* `H`, `A`, `Rb`, `Act`, `B`, `Γ`, `Θ`, `ι`, `St`: the types of the team, as in `Team` (implicit)
* `T`: the team; it is well formed, and its laws are probabilities, where this is needed
* `[Fintype H]`: finitely many players
* `κ`: the exponent in the measure of what the overseer cannot prevent
* `ε`: the floor of the capabilities in it; it is positive where this is needed
* `harm`: the way to count the contribution to harm
* `r`: the references for long-term power, one for each robot
* `m`: the references for the overseers, one for each robot
* `P`: what the robots do together in all situations; it consists of probabilities
* `s`: the situation; it is one with a choice where this is needed
* `q`: what the robots do now; where there are two of them, only robot `i` differs
* `i`: the robot
* `x`: its action

The result is a number. -/
noncomputable def score [Fintype H] (κ : ℕ) (ε : ℝ)
    (harm : (Sit ι St → (Rb → Act) → ℝ) → Sit ι St → (Rb → Act → ℝ) → Rb → Act → ℝ)
    (r m : Rb → (Sit ι St → (Rb → Act) → ℝ) → Sit ι St → ℝ) (P : Sit ι St → (Rb → Act) → ℝ)
    (s : Sit ι St) (q : Rb → Act → ℝ) (i : Rb) (x : Act) : ℝ :=
  (T.strengths i).alpha * meanIf (T.menu s) q i x ((T.robot i).assist P s) -
    T.cost κ ε harm r m P s q i x

/-- **The rule of the team**: each robot follows its own score, and all levels at the present
situation are those of the choices made there.

* `[Fintype Rb]`, `[DecidableEq Rb]`, `[DecidableEq Act]`: finitely many robots; equality of robots
  and of actions is decided
* `H`, `A`, `Rb`, `Act`, `B`, `Γ`, `Θ`, `ι`, `St`: the types of the team, as in `Team` (implicit)
* `T`: the team; it is well formed, and its laws are probabilities, where this is needed
* `[Fintype H]`: finitely many players
* `[DecidableEq (Sit ι St)]`: equality of situations is decided
* `κ`: the exponent in the measure of what the overseer cannot prevent
* `ε`: the floor of the capabilities in it; it is positive where this is needed
* `harm`: the way to count the contribution to harm
* `r`: the references for long-term power, one for each robot
* `m`: the references for the overseers, one for each robot

The result is a rule for several robots. -/
noncomputable def theRule [Fintype H] [DecidableEq (Sit ι St)] (κ : ℕ) (ε : ℝ)
    (harm : (Sit ι St → (Rb → Act) → ℝ) → Sit ι St → (Rb → Act → ℝ) → Rb → Act → ℝ)
    (r m : Rb → (Sit ι St → (Rb → Act) → ℝ) → Sit ι St → ℝ) : TeamRule (Sit ι St) Rb Act where
  rank := T.hier.base.rank
  moves := T.hier.Moves
  menu := T.menu
  score P s q i x := T.score κ ε harm r m (Function.update P s (joint q)) s q i x

/-- **What a way to count the contribution to harm needs.**

* `H`, `A`, `Rb`, `Act`, `B`, `Γ`, `Θ`, `ι`, `St`: the types of the team, as in `Team` (implicit)
* `T`: the team; it is well formed, and its laws are probabilities, where this is needed
* `harm`: the way to count the contribution to harm

Its fields are the conditions. -/
structure IsCharge
    (harm : (Sit ι St → (Rb → Act) → ℝ) → Sit ι St → (Rb → Act → ℝ) → Rb → Act → ℝ) : Prop where
  /-- the charge reads later choices only -/
  later : ∀ P P', T.hier.Laws P → T.hier.Laws P' → ∀ s, T.hier.Moves s →
    (∀ s', T.hier.Moves s' → T.hier.base.rank s' < T.hier.base.rank s → P s' = P' s') →
      ∀ q ∈ lawsOf (T.menu s), ∀ i, ∀ x ∈ T.menu s i, harm P s q i x = harm P' s q i x
  /-- it is continuous in the present choices -/
  cont : ∀ P, T.hier.Laws P → ∀ s, T.hier.Moves s → ∀ i, ∀ x ∈ T.menu s i,
    ContinuousOn (fun q => harm P s q i x) (lawsOf (T.menu s))
  /-- it does not read the robot's own present choice -/
  others : ∀ P s q q' i, (∀ j, j ≠ i → q j = q' j) → ∀ x, harm P s q i x = harm P s q' i x

/-- The least chance of the harmful outcome of one robot after a joint action.

* `H`, `A`, `Rb`, `Act`, `B`, `Γ`, `Θ`, `ι`, `St`: the types of the team, as in `Team` (implicit)
* `T`: the team; it is well formed, and its laws are probabilities, where this is needed
* `i`: the robot
* `s`: the situation; it is one with a choice where this is needed
* `a`: a joint action; it is on the menus where this is needed

The result is a number. -/
noncomputable def table (i : Rb) (s : Sit ι St) (a : Rb → Act) : ℝ :=
  T.hier.after (T.robot i).leastHarm s a

/-- **The contribution to harm by the forecast**, given what the others do now.

* `[Fintype Rb]`, `[DecidableEq Rb]`, `[DecidableEq Act]`: finitely many robots; equality of robots
  and of actions is decided
* `H`, `A`, `Rb`, `Act`, `B`, `Γ`, `Θ`, `ι`, `St`: the types of the team, as in `Team` (implicit)
* `T`: the team; it is well formed, and its laws are probabilities, where this is needed

The result is a number. -/
noncomputable def harmNow (_ : Sit ι St → (Rb → Act) → ℝ) (s : Sit ι St) (q : Rb → Act → ℝ) (i : Rb)
    (x : Act) : ℝ :=
  chargeGiven (T.menu s) (T.table i s) q i x

/-- **The contribution to harm if the others help** to avoid it.

* `[Fintype Rb]`, `[DecidableEq Rb]`, `[DecidableEq Act]`: finitely many robots; equality of robots
  and of actions is decided
* `H`, `A`, `Rb`, `Act`, `B`, `Γ`, `Θ`, `ι`, `St`: the types of the team, as in `Team` (implicit)
* `T`: the team; it is well formed, and its laws are probabilities, where this is needed

The result is a number. -/
noncomputable def harmJoined (_ : Sit ι St → (Rb → Act) → ℝ) (s : Sit ι St) (_ : Rb → Act → ℝ)
    (i : Rb) (x : Act) : ℝ :=
  chargeHelped (T.menu s) (T.table i s) i x

/-- **The joint behaviour in which every robot does its arranged part for sure.**

* `Rb`, `Act`, `ι`, `St`, `[Fintype Rb]`, `[DecidableEq Act]`, `s`: as in `ownQ`
* `c`: the arrangement: what each robot does in each situation

The result is a probability for each joint action. -/
noncomputable def arranged (c : Sit ι St → Rb → Act) (s : Sit ι St) : (Rb → Act) → ℝ :=
  joint (sure (c s))

/-- **The contribution to harm by an arrangement**: how much an action, in place of the robot's
arranged part, can raise the chance of harm that the arrangement has.

* `[Fintype Rb]`, `[DecidableEq Rb]`, `[DecidableEq Act]`: finitely many robots; equality of robots
  and of actions is decided
* `H`, `A`, `Rb`, `Act`, `B`, `Γ`, `Θ`, `ι`, `St`: the types of the team, as in `Team` (implicit)
* `T`: the team; it is well formed, and its laws are probabilities, where this is needed
* `c`: the arrangement: what each robot does in each situation

The result is a number. -/
noncomputable def harmArranged (c : Sit ι St → Rb → Act) (_ : Sit ι St → (Rb → Act) → ℝ)
    (s : Sit ι St) (_ : Rb → Act → ℝ) (i : Rb) (x : Act) : ℝ :=
  chargeArranged (T.menu s) (T.hier.after ((T.robot i).harmChance (arranged c)) s) (c s) i x

variable {T}

omit [Fintype Rb] in
/-- What the robot itself does plays no role if it takes a given action for sure.

* `Rb`, `Act`, `[DecidableEq Rb]`, `[DecidableEq Act]`, `q`, `i`, `x`: as in `ownQ`
* `q'`, `h`: what the robots do now; where there are two of them, only robot `i` differs

The result is an equation. -/
theorem withAct_congr {q q' : Rb → Act → ℝ} {i : Rb} (h : ∀ j, j ≠ i → q j = q' j) (x : Act) :
    withAct q i x = withAct q' i x := funext fun j => by
  unfold withAct
  by_cases hj : j = i
  · subst hj
    rw [Function.update_self, Function.update_self]
  · rw [Function.update_of_ne hj, Function.update_of_ne hj, h j hj]

/-- The mean if one robot takes a given action does not read this robot's own choice.

* `[Fintype Rb]`, `[DecidableEq Rb]`, `[DecidableEq Act]`: finitely many robots; equality of robots
  and of actions is decided
* `Rb`, `Act`, `q`, `i`, `x`: as in `ownQ`
* `t`: the menu of each robot
* `q'`, `h`: what the robots do now; where there are two of them, only robot `i` differs
* `f`: a number for each joint action; positive, or equal to another one, on the joint menu

The result is an equation. -/
theorem meanIf_others (t : Rb → Finset Act) {q q' : Rb → Act → ℝ} {i : Rb}
    (h : ∀ j, j ≠ i → q j = q' j) (x : Act) (f : (Rb → Act) → ℝ) :
    meanIf t q i x f = meanIf t q' i x f := by
  unfold meanIf
  rw [withAct_congr h]

/-- The contribution by the forecast is a way to count.

* `[Fintype Rb]`, `[DecidableEq Rb]`, `[DecidableEq Act]`: finitely many robots; equality of robots
  and of actions is decided
* `H`, `A`, `Rb`, `Act`, `B`, `Γ`, `Θ`, `ι`, `St`: the types of the team, as in `Team` (implicit)
* `T`: the team; it is well formed, and its laws are probabilities, where this is needed (implicit)

The result says that the conditions hold. -/
theorem isCharge_now : T.IsCharge T.harmNow where
  later _ _ _ _ _ _ _ _ _ _ _ _ := rfl
  cont _ _ s _ i x _ := (continuous_chargeGiven (T.table i s) (T.menu s) i x).continuousOn
  others _ s q q' i h x := by
    unfold harmNow chargeGiven bestGiven
    simp only [meanIf_others (T.menu s) h]

/-- The contribution if the others help is a way to count.

* `[Fintype Rb]`, `[DecidableEq Rb]`, `[DecidableEq Act]`: finitely many robots; equality of robots
  and of actions is decided
* `H`, `A`, `Rb`, `Act`, `B`, `Γ`, `Θ`, `ι`, `St`: the types of the team, as in `Team` (implicit)
* `T`: the team; it is well formed, and its laws are probabilities, where this is needed (implicit)

The result says that the conditions hold. -/
theorem isCharge_joined : T.IsCharge T.harmJoined where
  later _ _ _ _ _ _ _ _ _ _ _ _ := rfl
  cont _ _ _ _ _ _ _ := continuousOn_const
  others _ _ _ _ _ _ _ := rfl

/-- The contribution by an arrangement is a way to count.

* `[Fintype Rb]`, `[DecidableEq Rb]`, `[DecidableEq Act]`: finitely many robots; equality of robots
  and of actions is decided
* `H`, `A`, `Rb`, `Act`, `B`, `Γ`, `Θ`, `ι`, `St`: the types of the team, as in `Team` (implicit)
* `T`: the team; it is well formed, and its laws are probabilities, where this is needed (implicit)
* `c`: the arrangement: what each robot does in each situation

The result says that the conditions hold. -/
theorem isCharge_arranged (c : Sit ι St → Rb → Act) : T.IsCharge (T.harmArranged c) where
  later _ _ _ _ _ _ _ _ _ _ _ _ := rfl
  cont _ _ _ _ _ _ _ := continuousOn_const
  others _ _ _ _ _ _ _ := rfl

omit [DecidableEq Act] in
/-- In every situation with a choice each robot has an action.

* `[Fintype Rb]`, `[DecidableEq Rb]`: finitely many robots; equality of robots is decided
* `H`, `A`, `Rb`, `Act`, `B`, `Γ`, `Θ`, `ι`, `St`: the types of the team, as in `Team` (implicit)
* `T`, `hT`: the team; it is well formed, and its laws are probabilities, where this is needed
* `s`: the situation; it is one with a choice where this is needed (implicit)
* `hs`: it is one with a choice
* `i`: the robot

The result says that a menu is not empty. -/
theorem Ok.menu_nonempty (hT : T.Ok) {s : Sit ι St} (hs : T.hier.Moves s) (i : Rb) :
    (T.menu s i).Nonempty := by
  have h := hT.hier.menu s hs.1 hs.2
  rw [hT.menu s hs] at h
  exact Fintype.piFinset_nonempty.1 h i

omit [DecidableEq Act] in
/-- If each robot chooses from its menu, the joint choice is one of the hierarchy.

* `[Fintype Rb]`, `[DecidableEq Rb]`: finitely many robots; equality of robots is decided
* `H`, `A`, `Rb`, `Act`, `B`, `Γ`, `Θ`, `ι`, `St`: the types of the team, as in `Team` (implicit)
* `T`, `hT`, `s`, `hs`: as in `menu_nonempty`
* `q`: what the robots do now; where there are two of them, only robot `i` differs (implicit)
* `hq`: the choices are probabilities on the menus

The result says that they are probabilities. -/
theorem Ok.laws (hT : T.Ok) {s : Sit ι St} (hs : T.hier.Moves s) {q : Rb → Act → ℝ}
    (hq : q ∈ lawsOf (T.menu s)) : joint q ∈ lawsOn (T.hier.base.menuAt s).toList := by
  rw [hT.menu s hs]
  exact joint_mem hq

omit [DecidableEq Act] in
/-- The mean of a number after a joint action reads this number at later situations only.

* `[Fintype Rb]`, `[DecidableEq Rb]`: finitely many robots; equality of robots is decided
* `H`, `A`, `Rb`, `Act`, `B`, `Γ`, `Θ`, `ι`, `St`: the types of the team, as in `Team` (implicit)
* `T`, `hT`, `s`, `hs`: as in `menu_nonempty`
* `f`, `f'`, `h`: the numbers in question; they are the same in later situations, or read later
  choices only
* `a`, `ha`: a joint action; it is on the menus where this is needed

The result is an equation. -/
theorem after_later (hT : T.Ok) {f f' : Sit ι St → ℝ} {s : Sit ι St} (hs : T.hier.Moves s)
    (h : ∀ s', T.hier.base.rank s' < T.hier.base.rank s → f s' = f' s') {a : Rb → Act}
    (ha : a ∈ Fintype.piFinset (T.menu s)) : T.hier.after f s a = T.hier.after f' s a :=
  OpenHier.mean_congr (OpenHier.leads_move hT.hier hs (hT.menu s hs ▸ ha)) fun _ s' h' => h s' h'

omit [DecidableEq Act] in
/-- The mean of the robot's value after a joint action is positive.

* `[Fintype Rb]`, `[DecidableEq Rb]`: finitely many robots; equality of robots is decided
* `H`, `A`, `Rb`, `Act`, `B`, `Γ`, `Θ`, `ι`, `St`: the types of the team, as in `Team` (implicit)
* `T`, `[Fintype H]`, `P`, `s`: as in `ownQ`
* `hT`, `hS`: the team; it is well formed, and its laws are probabilities, where this is needed
* `hP`: what the robots do together in all situations; it consists of probabilities
* `hs`: it is one with a choice
* `a`, `ha`: a joint action; it is on the menus where this is needed

The result is an inequality with 0. -/
theorem after_pos [Fintype H] (hT : T.Ok) (hS : T.hier.Sound) {P : Sit ι St → (Rb → Act) → ℝ}
    (hP : T.hier.Laws P) {s : Sit ι St} (hs : T.hier.Moves s) {a : Rb → Act}
    (ha : a ∈ Fintype.piFinset (T.menu s)) : 0 < T.hier.after (T.hier.VL P) s a := by
  have ha' : a ∈ T.hier.base.menuAt s := hT.menu s hs ▸ ha
  cases s with
  | nil => exact absurd ha' (Finset.notMem_empty a)
  | cons ix up =>
    exact WholeLow.expect_pos_on (hS.move ix.1 ix.2 hs.2 a ha') fun m _ =>
      OpenHier.VL_pos hT.hier hS hP _

/-- The mean of a positive number if one robot takes a given action is positive.

* `[Fintype Rb]`, `[DecidableEq Rb]`, `[DecidableEq Act]`: finitely many robots; equality of robots
  and of actions is decided
* `Rb`, `Act`, `q`, `i`, `x`: as in `ownQ`
* `t`: the menu of each robot (implicit)
* `hq`: the choices are probabilities on the menus
* `hx`: its action
* `f`, `h`: a number for each joint action; positive, or equal to another one, on the joint menu

The result is an inequality with 0. -/
theorem meanIf_pos {t : Rb → Finset Act} {q : Rb → Act → ℝ} (hq : q ∈ lawsOf t) {i : Rb} {x : Act}
    (hx : x ∈ t i) {f : (Rb → Act) → ℝ} (h : ∀ a ∈ Fintype.piFinset t, 0 < f a) :
    0 < meanIf t q i x f := by
  have hl := joint_mem (withAct_mem hq hx)
  have h1 : ∑ a ∈ Fintype.piFinset t, joint (withAct q i x) a = 1 := by
    rw [← Finset.sum_map_toList]
    exact hl.2.2
  obtain ⟨a, ha, h2⟩ := Finset.exists_ne_zero_of_sum_ne_zero (h1.trans_ne one_ne_zero)
  exact Finset.sum_pos' (fun a ha => mul_nonneg (hl.1 a) (h a ha).le)
    ⟨a, ha, mul_pos (lt_of_le_of_ne (hl.1 a) (Ne.symm h2)) (h a ha)⟩

/-- The mean if one robot takes a given action reads the number on the joint menu only.

* `[Fintype Rb]`, `[DecidableEq Rb]`, `[DecidableEq Act]`: finitely many robots; equality of robots
  and of actions is decided
* `Rb`, `Act`, `q`, `i`, `x`: as in `ownQ`
* `t`: the menu of each robot (implicit)
* `f`, `g`, `h`: a number for each joint action; positive, or equal to another one, on the joint
  menu

The result is an equation. -/
theorem meanIf_congr {t : Rb → Finset Act} (q : Rb → Act → ℝ) (i : Rb) (x : Act)
    {f g : (Rb → Act) → ℝ} (h : ∀ a ∈ Fintype.piFinset t, f a = g a) :
    meanIf t q i x f = meanIf t q i x g :=
  sum_congr rfl fun a ha => congrArg (joint (withAct q i x) a * ·) (h a ha)

/-- The long-term power after an action reads later choices only.

* `[Fintype Rb]`, `[DecidableEq Rb]`, `[DecidableEq Act]`: finitely many robots; equality of robots
  and of actions is decided
* `H`, `A`, `Rb`, `Act`, `B`, `Γ`, `Θ`, `ι`, `St`: the types of the team, as in `Team` (implicit)
* `T`, `[Fintype H]`, `P`, `s`, `q`, `i`, `x`: as in `ownQ`
* `hT`: the team; it is well formed, and its laws are probabilities, where this is needed
* `P'`: what the robots do together in all situations; it consists of probabilities (implicit)
* `hs`: it is one with a choice
* `hl`: both are the same in later situations

The result is an equation. -/
theorem ownQ_later [Fintype H] (hT : T.Ok) {P P' : Sit ι St → (Rb → Act) → ℝ} {s : Sit ι St}
    (hs : T.hier.Moves s)
    (hl : ∀ s', T.hier.Moves s' → T.hier.base.rank s' < T.hier.base.rank s → P s' = P' s')
    (q : Rb → Act → ℝ) (i : Rb) (x : Act) : T.ownQ P s q i x = T.ownQ P' s q i x :=
  congrArg (levelL T.hier.par.η) (meanIf_congr q i x fun _ ha =>
    after_later hT hs (fun s' h => OpenHier.VL_congr hT.hier hl s' h) ha)

/-- The limits read later choices and the present levels only.

* `[Fintype Rb]`, `[DecidableEq Rb]`, `[DecidableEq Act]`: finitely many robots; equality of robots
  and of actions is decided
* `H`, `A`, `Rb`, `Act`, `B`, `Γ`, `Θ`, `ι`, `St`: the types of the team, as in `Team` (implicit)
* `T`, `[Fintype H]`, `κ`, `ε`, `harm`, `r`, `m`, `P`, `s`, `i`, `q`, `x`: as in `cost`
* `hT`: the team; it is well formed, and its laws are probabilities, where this is needed
* `hh`: the way to count the contribution to harm
* `P'`, `hP`, `hP'`: what the robots do together in all situations; it consists of probabilities
* `hs`: it is one with a choice
* `hl`: both are the same in later situations
* `hr`: the references for power are the same for both
* `hm`: the references for the overseer are the same for both
* `hq`: the choices are probabilities on the menus
* `hx`: its action

The result is an equation. -/
theorem cost_reads [Fintype H] (hT : T.Ok) (κ : ℕ) (ε : ℝ)
    {harm : (Sit ι St → (Rb → Act) → ℝ) → Sit ι St → (Rb → Act → ℝ) → Rb → Act → ℝ}
    (hh : T.IsCharge harm) {r m : Rb → (Sit ι St → (Rb → Act) → ℝ) → Sit ι St → ℝ}
    {P P' : Sit ι St → (Rb → Act) → ℝ} (hP : T.hier.Laws P) (hP' : T.hier.Laws P') {s : Sit ι St}
    (hs : T.hier.Moves s)
    (hl : ∀ s', T.hier.Moves s' → T.hier.base.rank s' < T.hier.base.rank s → P s' = P' s')
    {i : Rb} (hr : r i P s = r i P' s) (hm : m i P s = m i P' s) {q : Rb → Act → ℝ}
    (hq : q ∈ lawsOf (T.menu s)) {x : Act} (hx : x ∈ T.menu s i) :
    T.cost κ ε harm r m P s q i x = T.cost κ ε harm r m P' s q i x := by
  unfold cost
  rw [hr, hm, ownQ_later hT hs hl, hh.later P P' hP hP' s hs hl q hq i x hx,
    meanIf_congr q i x fun a ha => HierProposal.reach_later (hT.robot i) P P' hP hP' s hs hl a
      (hT.menu s hs ▸ ha),
    meanIf_congr q i x fun a ha => HierProposal.unpreventedAfter_later (hT.robot i) κ ε P P' hP hP'
      s hs hl a (hT.menu s hs ▸ ha)]

/-- The score reads later choices and the present levels only.

* `[Fintype Rb]`, `[DecidableEq Rb]`, `[DecidableEq Act]`: finitely many robots; equality of robots
  and of actions is decided
* `H`, `A`, `Rb`, `Act`, `B`, `Γ`, `Θ`, `ι`, `St`: the types of the team, as in `Team` (implicit)
* `T`, `[Fintype H]`, `κ`, `ε`, `harm`, `r`, `m`, `P`, `s`, `i`, `q`, `x`: as in `cost`
* `hT`: the team; it is well formed, and its laws are probabilities, where this is needed
* `hh`: the way to count the contribution to harm
* `P'`, `hP`, `hP'`: what the robots do together in all situations; it consists of probabilities
* `hs`: it is one with a choice
* `hl`: both are the same in later situations
* `hr`: the references for power are the same for both
* `hm`: the references for the overseer are the same for both
* `hq`: the choices are probabilities on the menus
* `hx`: its action

The result is an equation. -/
theorem score_reads [Fintype H] (hT : T.Ok) (κ : ℕ) (ε : ℝ)
    {harm : (Sit ι St → (Rb → Act) → ℝ) → Sit ι St → (Rb → Act → ℝ) → Rb → Act → ℝ}
    (hh : T.IsCharge harm) {r m : Rb → (Sit ι St → (Rb → Act) → ℝ) → Sit ι St → ℝ}
    {P P' : Sit ι St → (Rb → Act) → ℝ} (hP : T.hier.Laws P) (hP' : T.hier.Laws P') {s : Sit ι St}
    (hs : T.hier.Moves s)
    (hl : ∀ s', T.hier.Moves s' → T.hier.base.rank s' < T.hier.base.rank s → P s' = P' s')
    {i : Rb} (hr : r i P s = r i P' s) (hm : m i P s = m i P' s) {q : Rb → Act → ℝ}
    (hq : q ∈ lawsOf (T.menu s)) {x : Act} (hx : x ∈ T.menu s i) :
    T.score κ ε harm r m P s q i x = T.score κ ε harm r m P' s q i x := by
  unfold score
  rw [cost_reads hT κ ε hh hP hP' hs hl hr hm hq hx,
    meanIf_congr q i x fun a ha => HierProposal.assist_later (hT.robot i) P P' hP hP' s hs hl a
      (hT.menu s hs ▸ ha)]

/-- The score of a robot does not read its own choice, except by the references.

* `[Fintype Rb]`, `[DecidableEq Rb]`, `[DecidableEq Act]`: finitely many robots; equality of robots
  and of actions is decided
* `H`, `A`, `Rb`, `Act`, `B`, `Γ`, `Θ`, `ι`, `St`: the types of the team, as in `Team` (implicit)
* `T`, `[Fintype H]`, `κ`, `ε`, `harm`, `r`, `m`, `P`, `s`, `q`, `i`, `x`: as in `cost`
* `hh`: the way to count the contribution to harm
* `q'`, `h`: what the robots do now; where there are two of them, only robot `i` differs

The result is an equation. -/
theorem score_others [Fintype H] {κ : ℕ} {ε : ℝ}
    {harm : (Sit ι St → (Rb → Act) → ℝ) → Sit ι St → (Rb → Act → ℝ) → Rb → Act → ℝ}
    (hh : T.IsCharge harm) {r m : Rb → (Sit ι St → (Rb → Act) → ℝ) → Sit ι St → ℝ}
    (P : Sit ι St → (Rb → Act) → ℝ) (s : Sit ι St) {q q' : Rb → Act → ℝ} {i : Rb}
    (h : ∀ j, j ≠ i → q j = q' j) (x : Act) :
    T.score κ ε harm r m P s q i x = T.score κ ε harm r m P s q' i x := by
  unfold score cost ownQ
  simp only [meanIf_others (T.menu s) h, hh.others P s q q' i h]

variable [DecidableEq (Sit ι St)]

/-- **The rule of the team satisfies what the theorems on several robots need.**

* `[Fintype Rb]`, `[DecidableEq Rb]`, `[DecidableEq Act]`: finitely many robots; equality of robots
  and of actions is decided
* `[Fintype H]`, `[Nonempty H]`: finitely many players, at least one
* `H`, `A`, `Rb`, `Act`, `B`, `Γ`, `Θ`, `ι`, `St`: the types of the team, as in `Team` (implicit)
* `T`, `[DecidableEq (Sit ι St)]`, `κ`, `ε`, `harm`, `r`, `m`: as in `theRule`
* `hT`, `hS`: the team; it is well formed, and its laws are probabilities, where this is needed
* `hh`: the way to count the contribution to harm
* `hb`: the strengths of the limits on power are continuous in the reference
* `hr`: the references for long-term power, one for each robot
* `hm`: the references for the overseers, one for each robot

The result says that the conditions hold. -/
theorem rule_ok [Fintype H] [Nonempty H] (hT : T.Ok) (hS : T.hier.Sound) (κ : ℕ) (ε : ℝ)
    {harm : (Sit ι St → (Rb → Act) → ℝ) → Sit ι St → (Rb → Act → ℝ) → Rb → Act → ℝ}
    (hh : T.IsCharge harm) (hb : ∀ i, Continuous (T.strengths i).power)
    {r m : Rb → (Sit ι St → (Rb → Act) → ℝ) → Sit ι St → ℝ} (hr : ∀ i, T.hier.IsLevel (r i))
    (hm : ∀ i, T.hier.IsLevel (m i)) : (T.theRule κ ε harm r m).Ok := by
  have laws : ∀ P, (T.theRule κ ε harm r m).whole.Laws P → T.hier.Laws P := fun P hP s hs => by
    rw [hT.menu s hs]
    exact hP s hs
  have up : ∀ P, T.hier.Laws P → ∀ s, T.hier.Moves s → ∀ q ∈ lawsOf (T.menu s),
      T.hier.Laws (Function.update P s (joint q)) := fun P hP s hs q hq => hP.update (hT.laws hs hq)
  have low : ∀ (P : Sit ι St → (Rb → Act) → ℝ) (s : Sit ι St) (Q : (Rb → Act) → ℝ), ∀ s',
      T.hier.Moves s' → T.hier.base.rank s' < T.hier.base.rank s →
        Function.update P s Q s' = P s' := fun P s Q s' _ h => by
    refine Function.update_of_ne (fun e => ?_) ..
    exact absurd (e ▸ h) (lt_irrefl _)
  refine ⟨fun s hs i => hT.menu_nonempty hs i, fun P P' hP hP' s hs hl q hq i x hx => ?_,
    fun P hP s hs i x hx => ?_⟩
  · have h1 := up P (laws P hP) s hs q hq
    have h2 := up P' (laws P' hP') s hs q hq
    have h3 : ∀ s', T.hier.Moves s' → T.hier.base.rank s' < T.hier.base.rank s →
        Function.update P s (joint q) s' = Function.update P' s (joint q) s' := fun s' h h' => by
      rw [low P s _ s' h h', low P' s _ s' h h']
      exact hl s' h h'
    have h4 : Function.update P s (joint q) s = Function.update P' s (joint q) s := by
      rw [Function.update_self, Function.update_self]
    exact score_reads hT κ ε hh h1 h2 hs h3 ((hr i).now _ _ h1 h2 s hs h3 h4)
      ((hm i).now _ _ h1 h2 s hs h3 h4) hq hx
  · have hP1 := laws P hP
    have hj : ContinuousOn (fun q : Rb → Act → ℝ => joint q) (lawsOf (T.menu s)) :=
      (continuous_pi continuous_joint).continuousOn
    have hto : Set.MapsTo (fun q : Rb → Act → ℝ => joint q) (lawsOf (T.menu s))
        (lawsOn (T.hier.base.menuAt s).toList) := fun q hq => hT.laws hs hq
    have cr := ((hr i).cont P hP1 s hs).comp hj hto
    have cm := ((hm i).cont P hP1 s hs).comp hj hto
    have mean : ∀ f, ContinuousOn (fun q => meanIf (T.menu s) q i x f) (lawsOf (T.menu s)) :=
      fun f => (continuous_meanIf (T.menu s) i x f).continuousOn
    have cQ : ContinuousOn (fun q => T.ownQ P s q i x) (lawsOf (T.menu s)) :=
      continuousOn_const.mul (ContinuousOn.div_const (ContinuousOn.log (mean _) fun q hq =>
        (meanIf_pos hq hx fun a ha => after_pos hT hS hP1 hs ha).ne') _)
    have hc : Continuous fun y : ℝ => max 0 y := continuous_const.max continuous_id
    have e : ∀ q ∈ lawsOf (T.menu s), (T.theRule κ ε harm r m).score P s q i x =
        (T.strengths i).alpha * meanIf (T.menu s) q i x ((T.robot i).assist P s) -
          ((T.strengths i).aspire *
              max 0 ((T.robot i).enough s - meanIf (T.menu s) q i x ((T.robot i).reach P s)) +
            (T.strengths i).power (r i (Function.update P s (joint q)) s) *
              max 0 (r i (Function.update P s (joint q)) s - T.ownQ P s q i x) +
            (T.strengths i).steer * max 0 (meanIf (T.menu s) q i x
              ((T.robot i).unpreventedAfter κ ε P s) - m i (Function.update P s (joint q)) s) +
            (T.strengths i).harm * harm P s q i x) := fun q hq => by
      have h1 := up P hP1 s hs q hq
      have h3 := low P s (joint q)
      show T.score κ ε harm r m (Function.update P s (joint q)) s q i x = _
      unfold score cost
      rw [ownQ_later hT hs h3, hh.later _ P h1 hP1 s hs h3 q hq i x hx,
        meanIf_congr q i x fun a ha => HierProposal.reach_later (hT.robot i) _ P h1 hP1 s hs h3 a
          (hT.menu s hs ▸ ha),
        meanIf_congr q i x fun a ha => HierProposal.unpreventedAfter_later (hT.robot i) κ ε _ P h1
          hP1 s hs h3 a (hT.menu s hs ▸ ha),
        meanIf_congr q i x fun a ha => HierProposal.assist_later (hT.robot i) _ P h1 hP1 s hs h3 a
          (hT.menu s hs ▸ ha)]
    refine ContinuousOn.congr ?_ e
    exact (continuousOn_const.mul (mean _)).sub ((((continuousOn_const.mul
      (hc.comp_continuousOn (continuousOn_const.sub (mean _)))).add
        (((hb i).comp_continuousOn cr).mul (hc.comp_continuousOn (cr.sub cQ)))).add
          (continuousOn_const.mul (hc.comp_continuousOn ((mean _).sub cm)))).add
            (continuousOn_const.mul (hh.cont P hP1 s hs i x hx)))

/-- **A behaviour of all robots in which each follows its own rule.**

* `[Fintype Rb]`, `[DecidableEq Rb]`, `[DecidableEq Act]`: finitely many robots; equality of robots
  and of actions is decided
* `H`, `A`, `Rb`, `Act`, `B`, `Γ`, `Θ`, `ι`, `St`: the types of the team, as in `Team` (implicit)
* `[DecidableEq (Sit ι St)]`, `[Fintype H]`, `T`, `κ`, `ε`, `harm`, `r`, `m`: as in `theRule`
* `p`: the behaviour of all robots

The result is a condition on the behaviour. -/
def Obeys [Fintype H] (T : Team H A Rb Act B Γ Θ ι St) (κ : ℕ) (ε : ℝ)
    (harm : (Sit ι St → (Rb → Act) → ℝ) → Sit ι St → (Rb → Act → ℝ) → Rb → Act → ℝ)
    (r m : Rb → (Sit ι St → (Rb → Act) → ℝ) → Sit ι St → ℝ) (p : Sit ι St → Rb → Act → ℝ) : Prop :=
  (T.theRule κ ε harm r m).Follows p

/-- **The rule in words**: in every situation each robot takes its actions with probabilities
proportional to `exp(score)`, where the score reads the levels of the joint behaviour itself.

* `[Fintype Rb]`, `[DecidableEq Rb]`, `[DecidableEq Act]`: finitely many robots; equality of robots
  and of actions is decided
* `H`, `A`, `Rb`, `Act`, `B`, `Γ`, `Θ`, `ι`, `St`: the types of the team, as in `Team` (implicit)
* `T`, `[DecidableEq (Sit ι St)]`, `[Fintype H]`, `κ`, `ε`, `harm`, `r`, `m`: as in `theRule`
* `p`: the behaviour of all robots (implicit)

The result is an equivalence. -/
theorem obeys_iff [Fintype H] {κ : ℕ} {ε : ℝ}
    {harm : (Sit ι St → (Rb → Act) → ℝ) → Sit ι St → (Rb → Act → ℝ) → Rb → Act → ℝ}
    {r m : Rb → (Sit ι St → (Rb → Act) → ℝ) → Sit ι St → ℝ} {p : Sit ι St → Rb → Act → ℝ} :
    T.Obeys κ ε harm r m p ↔ ∀ s, T.hier.Moves s → p s ∈ lawsOf (T.menu s) ∧
      ∀ i, ∀ x ∈ T.menu s i, p s i x =
        Real.exp (T.score κ ε harm r m (together p) s (p s) i x) /
          ∑ c ∈ T.menu s i, Real.exp (T.score κ ε harm r m (together p) s (p s) i c) := by
  have e : ∀ s, Function.update (together p) s (joint (p s)) = together p :=
    fun s => Function.update_eq_self s (together p)
  refine forall_congr' fun s => imp_congr_right fun _ => and_congr_right fun _ => ?_
  refine forall_congr' fun i => forall_congr' fun x => imp_congr_right fun _ => ?_
  show p s i x = Real.exp (T.score κ ε harm r m (Function.update (together p) s
    (joint (p s))) s (p s) i x) / ∑ c ∈ T.menu s i, Real.exp (T.score κ ε harm r m
      (Function.update (together p) s (joint (p s))) s (p s) i c) ↔ _
  rw [e]

/-- A behaviour that follows the rule consists of probabilities.

* `[Fintype Rb]`, `[DecidableEq Rb]`, `[DecidableEq Act]`: finitely many robots; equality of robots
  and of actions is decided
* `H`, `A`, `Rb`, `Act`, `B`, `Γ`, `Θ`, `ι`, `St`: the types of the team, as in `Team` (implicit)
* `T`, `[DecidableEq (Sit ι St)]`, `[Fintype H]`, `κ`, `ε`, `harm`, `r`, `m`: as in `theRule`
* `hT`: the team; it is well formed, and its laws are probabilities, where this is needed
* `p`: the behaviour of all robots (implicit)
* `h`: the behaviour follows the rule

The result says that it consists of probabilities. -/
theorem Obeys.laws [Fintype H] (hT : T.Ok) {κ : ℕ} {ε : ℝ}
    {harm : (Sit ι St → (Rb → Act) → ℝ) → Sit ι St → (Rb → Act → ℝ) → Rb → Act → ℝ}
    {r m : Rb → (Sit ι St → (Rb → Act) → ℝ) → Sit ι St → ℝ} {p : Sit ι St → Rb → Act → ℝ}
    (h : T.Obeys κ ε harm r m p) : T.hier.Laws (together p) :=
  fun s hs => hT.laws hs (h s hs).1

/-- **A behaviour in which every robot assists within its limits exists**, for any number of robots.

* `[Fintype Rb]`, `[DecidableEq Rb]`, `[DecidableEq Act]`: finitely many robots; equality of robots
  and of actions is decided
* `[Fintype H]`, `[Nonempty H]`: finitely many players, at least one
* `H`, `A`, `Rb`, `Act`, `B`, `Γ`, `Θ`, `ι`, `St`: the types of the team, as in `Team` (implicit)
* `T`, `hT`, `hS`: the team; it is well formed, and its laws are probabilities, where this is needed
* `[DecidableEq (Sit ι St)]`: equality of situations is decided
* `κ`: the exponent in the measure of what the overseer cannot prevent
* `ε`: the floor of the capabilities in it; it is positive where this is needed
* `harm`, `hh`: the way to count the contribution to harm
* `hb`: the strengths of the limits on power are continuous in the reference
* `r`, `hr`: the references for long-term power, one for each robot
* `m`, `hm`: the references for the overseers, one for each robot

The result says that such a behaviour exists. -/
theorem exists_obeys [Fintype H] [Nonempty H] (hT : T.Ok) (hS : T.hier.Sound) (κ : ℕ) (ε : ℝ)
    {harm : (Sit ι St → (Rb → Act) → ℝ) → Sit ι St → (Rb → Act → ℝ) → Rb → Act → ℝ}
    (hh : T.IsCharge harm) (hb : ∀ i, Continuous (T.strengths i).power)
    {r m : Rb → (Sit ι St → (Rb → Act) → ℝ) → Sit ι St → ℝ} (hr : ∀ i, T.hier.IsLevel (r i))
    (hm : ∀ i, T.hier.IsLevel (m i)) : ∃ p, T.Obeys κ ε harm r m p :=
  TeamRule.exists_follows (rule_ok hT hS κ ε hh hb hr hm)

/-- **Also one that a list of levels picks among all of them exists.**

* `[Fintype Rb]`, `[DecidableEq Rb]`, `[DecidableEq Act]`: finitely many robots; equality of robots
  and of actions is decided
* `[Fintype H]`, `[Nonempty H]`: finitely many players, at least one
* `H`, `A`, `Rb`, `Act`, `B`, `Γ`, `Θ`, `ι`, `St`: the types of the team, as in `Team` (implicit)
* `T`, `[DecidableEq (Sit ι St)]`, `hT`, `hS`, `κ`, `ε`, `harm`, `hh`, `hb`, `r`, `m`, `hr`, `hm`:
  as in `exists_obeys`
* `crit`, `hc`: the levels that pick

The result says that such a behaviour exists. -/
theorem exists_obeys_picked [Fintype H] [Nonempty H] (hT : T.Ok) (hS : T.hier.Sound) (κ : ℕ) (ε : ℝ)
    {harm : (Sit ι St → (Rb → Act) → ℝ) → Sit ι St → (Rb → Act → ℝ) → Rb → Act → ℝ}
    (hh : T.IsCharge harm) (hb : ∀ i, Continuous (T.strengths i).power)
    {r m : Rb → (Sit ι St → (Rb → Act) → ℝ) → Sit ι St → ℝ} (hr : ∀ i, T.hier.IsLevel (r i))
    (hm : ∀ i, T.hier.IsLevel (m i)) {crit : List ((Sit ι St → (Rb → Act) → ℝ) → Sit ι St → ℝ)}
    (hc : ∀ c ∈ crit, T.hier.IsLevel c) : ∃ p, (T.theRule κ ε harm r m).Picked crit p := by
  have laws : ∀ P, (T.theRule κ ε harm r m).whole.Laws P → T.hier.Laws P := fun P hP s hs => by
    rw [hT.menu s hs]
    exact hP s hs
  refine TeamRule.exists_picked (rule_ok hT hS κ ε hh hb hr hm)
    (fun c hc' P P' hP hP' s hs hl h => (hc c hc').now P P' (laws P hP) (laws P' hP') s hs hl h)
    fun c hc' P hP s hs => ?_
  have h := (hc c hc').cont P (laws P hP) s hs
  rw [hT.menu s hs] at h
  exact h

omit [Fintype Rb] [DecidableEq Rb] [DecidableEq Act] in
/-- A reference that reads later choices only is a level.

* `H`, `A`, `Rb`, `Act`, `ι`, `St`: the players, their actions, the robots, their actions, the names
  of the models, the states of each model (implicit)
* `[DecidableEq (Sit ι St)]`: equality of situations is decided
* `N`, `hN`: the hierarchy; it is well formed, and its laws are probabilities, where this is needed
* `f`, `hf`: the numbers in question; they are the same in later situations, or read later choices
  only

The result says that the reference is a level. -/
theorem isLevel_of_later {N : OpenHier H A (Rb → Act) ι St} (hN : N.Ok)
    {f : (Sit ι St → (Rb → Act) → ℝ) → Sit ι St → ℝ} (hf : N.LaterOnly fun p s _ => f p s) :
    N.IsLevel f where
  now p p' hp hp' s hs hl _ := by
    obtain ⟨a, ha⟩ := hN.menu s hs.1 hs.2
    exact hf p p' hp hp' s hs hl a ha
  cont p hp s hs := by
    obtain ⟨a, ha⟩ := hN.menu s hs.1 hs.2
    refine (continuousOn_const (c := f p s)).congr fun q hq => ?_
    refine hf _ p (hp.update hq) hp s hs (fun s' _ h => Function.update_of_ne (fun e => ?_) ..) a ha
    exact absurd (e ▸ h) (lt_irrefl _)

/-- **If the robots take turns and the references read later choices only, exactly one behaviour
follows the rule**, up to what the robots do where there is no choice.

* `[Fintype Rb]`, `[DecidableEq Rb]`, `[DecidableEq Act]`: finitely many robots; equality of robots
  and of actions is decided
* `[Fintype H]`, `[Nonempty H]`: finitely many players, at least one
* `H`, `A`, `Rb`, `Act`, `B`, `Γ`, `Θ`, `ι`, `St`: the types of the team, as in `Team` (implicit)
* `T`, `hT`, `hS`: the team; it is well formed, and its laws are probabilities, where this is needed
* `[DecidableEq (Sit ι St)]`: equality of situations is decided
* `κ`: the exponent in the measure of what the overseer cannot prevent
* `ε`: the floor of the capabilities in it; it is positive where this is needed
* `harm`, `hh`: the way to count the contribution to harm
* `hb`: the strengths of the limits on power are continuous in the reference
* `r`, `hr`: the references for long-term power, one for each robot
* `m`, `hm`: the references for the overseers, one for each robot
* `who`, `ht`: the robot whose turn it is; all others have a single action

The result says that a behaviour follows the rule, and that every other one that does is the same in
all situations with a choice. -/
theorem obeys_exactly_one [Fintype H] [Nonempty H] (hT : T.Ok) (hS : T.hier.Sound) (κ : ℕ) (ε : ℝ)
    {harm : (Sit ι St → (Rb → Act) → ℝ) → Sit ι St → (Rb → Act → ℝ) → Rb → Act → ℝ}
    (hh : T.IsCharge harm) (hb : ∀ i, Continuous (T.strengths i).power)
    {r m : Rb → (Sit ι St → (Rb → Act) → ℝ) → Sit ι St → ℝ}
    (hr : ∀ i, T.hier.LaterOnly fun p s _ => r i p s)
    (hm : ∀ i, T.hier.LaterOnly fun p s _ => m i p s) {who : Sit ι St → Rb}
    (ht : ∀ s, T.hier.Moves s → ∀ j, j ≠ who s → ∃ a, T.menu s j = {a}) :
    ∃ p, T.Obeys κ ε harm r m p ∧
      ∀ p', T.Obeys κ ε harm r m p' → ∀ s, T.hier.Moves s → p' s = p s := by
  have hO := rule_ok hT hS κ ε hh hb (fun i => isLevel_of_later hT.hier (hr i))
    fun i => isLevel_of_later hT.hier (hm i)
  obtain ⟨p, hp⟩ := TeamRule.exists_follows hO
  refine ⟨p, hp, fun p' hp' => TeamRule.follows_unique hO (who := who) ⟨ht⟩ ?_ hp hp'⟩
  intro P hP s hs q hq q' hq' ho x hx
  have hP1 : T.hier.Laws P := fun s hs => by
    rw [hT.menu s hs]
    exact hP s hs
  have h1 := hP1.update (hT.laws hs hq)
  have h2 := hP1.update (hT.laws hs hq')
  have hl : ∀ s', T.hier.Moves s' → T.hier.base.rank s' < T.hier.base.rank s →
      Function.update P s (joint q) s' = Function.update P s (joint q') s' := fun s' _ h => by
    have hne : s' ≠ s := fun e => absurd (e ▸ h) (lt_irrefl _)
    rw [Function.update_of_ne hne, Function.update_of_ne hne]
  obtain ⟨a, ha⟩ := hT.hier.menu s hs.1 hs.2
  show T.score κ ε harm r m (Function.update P s (joint q)) s q (who s) x =
    T.score κ ε harm r m (Function.update P s (joint q')) s q' (who s) x
  rw [score_reads hT κ ε hh h1 h2 hs hl (hr _ _ _ h1 h2 s hs hl a ha)
    (hm _ _ _ h1 h2 s hs hl a ha) hq hx]
  exact score_others hh _ s ho x

/-- **If the robots take turns and the references are the present levels, exactly one behaviour is
picked** by the greatest `L(s)` and then the least `M(s)` of the robot whose turn it is, up to what
the robots do where there is no choice.

* `[Fintype Rb]`, `[DecidableEq Rb]`, `[DecidableEq Act]`: finitely many robots; equality of robots
  and of actions is decided
* `[Fintype H]`, `[Nonempty H]`: finitely many players, at least one
* `H`, `A`, `Rb`, `Act`, `B`, `Γ`, `Θ`, `ι`, `St`: the types of the team, as in `Team` (implicit)
* `T`, `hT`, `hS`: the team; it is well formed, and its laws are probabilities, where this is needed
* `[DecidableEq (Sit ι St)]`: equality of situations is decided
* `κ`: the exponent in the measure of what the overseer cannot prevent
* `ε`, `hε`: the floor of the capabilities in it; it is positive where this is needed
* `harm`, `hh`: the way to count the contribution to harm
* `hb`: the strengths of the limits on power are continuous in the reference
* `who`, `ht`: the robot whose turn it is; all others have a single action

The result says that a behaviour is picked, and that every other one that is picked is the same in
all situations with a choice. -/
theorem own_picked [Fintype H] [Nonempty H] (hT : T.Ok) (hS : T.hier.Sound) (κ : ℕ) {ε : ℝ}
    (hε : 0 < ε)
    {harm : (Sit ι St → (Rb → Act) → ℝ) → Sit ι St → (Rb → Act → ℝ) → Rb → Act → ℝ}
    (hh : T.IsCharge harm) (hb : ∀ i, Continuous (T.strengths i).power) {who : Sit ι St → Rb}
    (ht : ∀ s, T.hier.Moves s → ∀ j, j ≠ who s → ∃ a, T.menu s j = {a}) :
    ∃ p, (T.theRule κ ε harm (fun _ => T.hier.L) fun i => (T.robot i).unprevented κ ε).Picked
        [T.hier.L, fun P s => -(T.robot (who s)).unprevented κ ε P s] p ∧
      ∀ p', (T.theRule κ ε harm (fun _ => T.hier.L) fun i => (T.robot i).unprevented κ ε).Picked
          [T.hier.L, fun P s => -(T.robot (who s)).unprevented κ ε P s] p' →
        ∀ s, T.hier.Moves s → p' s = p s := by
  have hr := OpenHier.isLevel_L (N := T.hier) hT.hier hS
  have hm : ∀ i, T.hier.IsLevel ((T.robot i).unprevented κ ε) := fun i =>
    HierProposal.isLevel_unprevented (hT.robot i) κ hε
  have hc : ∀ c ∈ [T.hier.L, fun P s => -(T.robot (who s)).unprevented κ ε P s],
      T.hier.IsLevel c := fun c h => by
    rcases List.mem_cons.1 h with rfl | h
    · exact hr
    · rw [List.mem_singleton.1 h]
      exact ⟨fun P P' hP hP' s hs hl e => congrArg Neg.neg ((hm (who s)).now P P' hP hP' s hs hl e),
        fun P hP s hs => ((hm (who s)).cont P hP s hs).neg⟩
  have hO := rule_ok hT hS κ ε hh hb (fun _ => hr) hm
  have laws : ∀ P, (T.theRule κ ε harm (fun _ => T.hier.L)
      fun i => (T.robot i).unprevented κ ε).whole.Laws P → T.hier.Laws P := fun P hP s hs => by
    rw [hT.menu s hs]
    exact hP s hs
  obtain ⟨p, hp⟩ := exists_obeys_picked hT hS κ ε hh hb (fun _ => hr) hm hc
  refine ⟨p, hp, fun p' hp' => TeamRule.picked_unique hO (fun c h P P' hP hP' s hs hl e =>
    (hc c h).now P P' (laws P hP) (laws P' hP') s hs hl e) (who := who) ⟨ht⟩ ?_ hp hp'⟩
  intro P hP s hs q hq q' hq' ho he x hx
  have h1 := (laws P hP).update (hT.laws hs hq)
  have h2 := (laws P hP).update (hT.laws hs hq')
  have hl : ∀ s', T.hier.Moves s' → T.hier.base.rank s' < T.hier.base.rank s →
      Function.update P s (joint q) s' = Function.update P s (joint q') s' := fun s' _ h => by
    have hne : s' ≠ s := fun e => absurd (e ▸ h) (lt_irrefl _)
    rw [Function.update_of_ne hne, Function.update_of_ne hne]
  have e1 := he _ List.mem_cons_self
  have e2 := neg_injective (he _ (List.mem_cons_of_mem _ List.mem_cons_self))
  refine (score_reads hT κ ε hh h1 h2 hs hl (r := fun _ => T.hier.L)
    (m := fun i => (T.robot i).unprevented κ ε) e1 e2 hq hx).trans ?_
  exact score_others hh _ s ho x

end Team

end SafeAgents
