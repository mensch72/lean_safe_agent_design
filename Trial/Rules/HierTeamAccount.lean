import Trial.Rules.HierRefill
import Trial.Rules.HierTeamArranged

/-!
# Several robots, each with its own allowances

Several robots act at the same time (`Trial/Rules/HierTeam.lean`).  They have settled beforehand
what each of them does in each situation if nothing speaks against it: the arrangement.  Here it is
their common default plan.  Each robot has its own allowance for each limit, for the whole play, and
keeps its own accounts.  It is charged for its share: the most that it can make things worse by
doing `x` in place of its arranged part, whatever the others do (`share`).

* **`le_sum_share`**: what a joint action costs is at most the sum of the shares of the robots.
* **`Thrifty.keeps_sum`**, **`Covered.keeps_sum`**: a team whose robots keep their own accounts is
  like one robot with the sum of these accounts.  The first is for soft limits, the second for hard
  ones: a robot never takes an action whose share is greater than what it has left.  All theorems on
  accounts of one robot apply.
* **`Thrifty.promise`**: so for any number of choices, long-term power, control and the chance of
  the outcome are worse than under the arrangement by at most the sum of the robots' allowances.
  **`Thrifty.promise_filled`**: the same with allowances per unit of time.  **`play_le`**:
  the bound on the outcome whatever people do.
* **`Covered.sum_le`**: with hard limits, in every play that can happen, the shares of each robot
  add up to at most its own allowance, whatever the other robots and the people do.
* No robot needs a forecast of the others, or has to know their accounts: its behaviour depends on
  the situation and on its own accounts only, and there is exactly one such behaviour
  (`exists_thrifty`, `Thrifty.same`).

So the designer of a fleet divides the risk that the fleet may take.  A new robot gets its allowance
from the others or raises the total.

Robots that pay for their lotteries, so that the promises hold for what they will really do:
`Trial/Rules/HierTeamLottery.lean`, `Trial/Rules/HierTeamReal.lean`.
-/

namespace SafeAgents

open Hierarchy Constrained Finset

open HierProposal (meanAct)

open OpenHier (keepTo)

namespace Team

variable {H A Rb Act Co B Γ Θ ι J : Type} {St : ι → Type} (T : Team H A Rb Act B Γ Θ ι St)
  [Fintype Rb] [DecidableEq Rb] [DecidableEq Act]

/-! ### The share of each robot in what a joint action costs -/

/-- **The share of a robot in a cost**: the most that it can raise the cost of the joint action by
doing `x` in place of its arranged part, whatever the others do.

* `H`, `A`, `Rb`, `Act`, `B`, `Γ`, `Θ`, `ι`, `St`: the players, their actions, the robots, the
  actions of one robot, the parts of a proposal (tasks of an overseer, present goals, types of the
  principal), the names of the models, the states of each model (implicit)
* `T`: the team
* `[Fintype Rb]`: finitely many robots
* `[DecidableEq Rb]`: equality of robots is decided
* `d`: the arrangement: the part of each robot in every situation
* `X`: what a joint action costs in each situation
* `s`: the situation
* `i`: a robot
* `x`: what it does

The result is a number. -/
noncomputable def share (d : Sit ι St → Rb → Act) (X : Sit ι St → (Rb → Act) → ℝ) (s : Sit ι St)
    (i : Rb) (x : Act) : ℝ := chargeArranged (T.menu s) (X s) (d s) i x

variable {T} {d : Sit ι St → Rb → Act} {X : Sit ι St → (Rb → Act) → ℝ}

omit [DecidableEq Act] in
/-- No share is negative.

* `H`, `A`, `Rb`, `Act`, `B`, `Γ`, `Θ`, `ι`, `St`: the players, their actions, the robots, the
  actions of one robot, the parts of a proposal (tasks of an overseer, present goals, types of the
  principal), the names of the models, the states of each model (implicit)
* `T`, `[Fintype Rb]`, `[DecidableEq Rb]`, `d`, `X`, `s`, `i`, `x`: as in `share`

The result is an inequality. -/
theorem share_nonneg (s : Sit ι St) (i : Rb) (x : Act) : 0 ≤ T.share d X s i x :=
  chargeArranged_nonneg _ _ _ _ _

omit [DecidableEq Act] in
/-- The arranged part of a robot costs it nothing.

* `H`, `A`, `Rb`, `Act`, `B`, `Γ`, `Θ`, `ι`, `St`: the players, their actions, the robots, the
  actions of one robot, the parts of a proposal (tasks of an overseer, present goals, types of the
  principal), the names of the models, the states of each model (implicit)
* `T`, `[Fintype Rb]`, `[DecidableEq Rb]`, `d`, `X`, `s`, `i`: as in `share`
* `hT`: the team; it is well formed
* `hs`: the robot chooses there

The result is an equation. -/
theorem share_own (hT : T.Ok) {s : Sit ι St} (hs : T.hier.Moves s) (i : Rb) :
    T.share d X s i (d s i) = 0 :=
  chargeArranged_self _ (fun i => hT.menu_nonempty hs i) (d s) i

omit [DecidableEq Act] in
/-- **A joint action costs at most the sum of the shares**, if the arranged one costs nothing.

* `H`, `A`, `Rb`, `Act`, `B`, `Γ`, `Θ`, `ι`, `St`: the players, their actions, the robots, the
  actions of one robot, the parts of a proposal (tasks of an overseer, present goals, types of the
  principal), the names of the models, the states of each model (implicit)
* `T`, `[Fintype Rb]`, `[DecidableEq Rb]`, `d`, `X`, `s`: as in `share`
* `hT`: the team; it is well formed
* `hs`: the robot chooses there
* `hd`: the arranged joint action is on the menu
* `h0`: the arranged joint action costs nothing
* `a`, `ha`: a joint action of the menu

The result is a bound on the cost of the joint action. -/
theorem le_sum_share (hT : T.Ok) {s : Sit ι St} (hs : T.hier.Moves s)
    (hd : d s ∈ T.hier.base.menuAt s) (h0 : X s (d s) = 0) {a : Rb → Act}
    (ha : a ∈ T.hier.base.menuAt s) : X s a ≤ ∑ i, T.share d X s i (a i) := by
  rw [hT.menu s hs] at hd ha
  have h1 := rise_le_arranged (X s) ha hd
  rw [h0, sub_zero] at h1
  exact h1

/-! ### Every robot reads only its own accounts -/

/-- **The joint behaviour** of robots of which each reads the situation and its own accounts.

* `Rb`, `Act`, `ι`, `J`, `St`: the robots, the actions of one robot, the names of the models, the
  names of the limits, the states of each model (implicit)
* `[Fintype Rb]`: finitely many robots
* `q`: the behaviour of each robot, for each content of its own accounts
* `m`: what each robot has in each account
* `s`: the situation

The result is a number for each joint action. -/
noncomputable def withOwn (q : Rb → (J → ℝ) → Sit ι St → Act → ℝ) (m : Rb → J → ℝ) (s : Sit ι St) :
    (Rb → Act) → ℝ := joint fun i => q i (m i) s

variable (T) in
/-- **What each robot pays**: from each of its accounts the mean of its own share.

* `H`, `A`, `Rb`, `Act`, `B`, `Γ`, `Θ`, `ι`, `J`, `St`: the players, their actions, the robots, the
  actions of one robot, the parts of a proposal (tasks of an overseer, present goals, types of the
  principal), the names of the models, the names of the limits, the states of each model (implicit)
* `T`: the team
* `y`: the share of each robot, for each limit, situation and action
* `q`: the behaviour of each robot, for each content of its own accounts
* `m`: what each robot has in each account
* `s`: the situation

The result is the accounts of all robots after the choice; they do not depend on the joint action
that is drawn. -/
noncomputable def payEach (y : J → Sit ι St → Rb → Act → ℝ)
    (q : Rb → (J → ℝ) → Sit ι St → Act → ℝ) (m : Rb → J → ℝ) (s : Sit ι St) (_ : Rb → Act) :
    Rb → J → ℝ :=
  fun i j => m i j - ∑ x ∈ T.menu s i, q i (m i) s x * y j s i x

/-- **What each robot pays with hard limits**: the share of the action that it took.

* `Rb`, `Act`, `ι`, `J`, `St`: the robots, the actions of one robot, the names of the models, the
  names of the limits, the states of each model (implicit)
* `y`: the share of each robot, for each limit, situation and action
* `m`: what each robot has in each account
* `s`: the situation
* `a`: the joint action

The result is the accounts of all robots after the choice. -/
def spendEach (y : J → Sit ι St → Rb → Act → ℝ) (m : Rb → J → ℝ) (s : Sit ι St) (a : Rb → Act) :
    Rb → J → ℝ :=
  fun i j => m i j - y j s i (a i)

section Soft

variable [Fintype J] {w : Rb → (J → ℝ) → Sit ι St → Act → ℝ} {y : J → Sit ι St → Rb → Act → ℝ}
  {K : Rb → J → ℝ} {q q' : Rb → (J → ℝ) → Sit ι St → Act → ℝ} {U C : Rb → ℝ} {n : Rb → ℕ}

variable (T) in
/-- **Each robot chooses softly, and the strength of each limit is `K i j` divided by what this
robot has left.** `w i` says what speaks for an action of the robot `i` apart from the limits.

* `H`, `A`, `Rb`, `Act`, `B`, `Γ`, `Θ`, `ι`, `J`, `St`: the players, their actions, the robots, the
  actions of one robot, the parts of a proposal (tasks of an overseer, present goals, types of the
  principal), the names of the models, the names of the limits, the states of each model (implicit)
* `T`: the team
* `[Fintype J]`: finitely many limits
* `w`: what speaks for an action of each robot apart from the limits; it may depend on the robot's
  own accounts
* `y`: the share of each robot, for each limit, situation and action
* `K`: the constant from which each robot makes the strength of each limit
* `q`: the behaviour of each robot, for each content of its own accounts

The result is a condition on the behaviour, for accounts none of which is empty. -/
def Thrifty (w : Rb → (J → ℝ) → Sit ι St → Act → ℝ) (y : J → Sit ι St → Rb → Act → ℝ)
    (K : Rb → J → ℝ) (q : Rb → (J → ℝ) → Sit ι St → Act → ℝ) : Prop :=
  ∀ i m s, (∀ j, 0 < m j) → T.hier.Moves s → q i m s ∈ lawsOn (T.menu s i).toList ∧
    ∀ x ∈ T.menu s i, q i m s x = Real.exp (w i m s x - ∑ j, K i j / m j * y j s i x) /
      ∑ c ∈ T.menu s i, Real.exp (w i m s c - ∑ j, K i j / m j * y j s i c)

omit [DecidableEq Act] in
/-- **Such a behaviour exists.**

* `H`, `A`, `Rb`, `Act`, `B`, `Γ`, `Θ`, `ι`, `J`, `St`: the players, their actions, the robots, the
  actions of one robot, the parts of a proposal (tasks of an overseer, present goals, types of the
  principal), the names of the models, the names of the limits, the states of each model (implicit)
* `T`, `[Fintype J]`, `w`, `y`, `K`: as in `Thrifty`
* `[Fintype Rb]`: finitely many robots
* `[DecidableEq Rb]`: equality of robots is decided
* `hT`: the team; it is well formed

The result is the existence of such a behaviour. -/
theorem exists_thrifty (hT : T.Ok) (w : Rb → (J → ℝ) → Sit ι St → Act → ℝ)
    (y : J → Sit ι St → Rb → Act → ℝ) (K : Rb → J → ℝ) : ∃ q, T.Thrifty w y K q := by
  refine ⟨fun i m s x => (boltz (T.menu s i).toList
    fun x => w i m s x - ∑ j, K i j / m j * y j s i x).toFinsupp x, fun i m s _ hs => ⟨boltz_mem
      (fun h => absurd (Finset.toList_eq_nil.1 h)
        (Finset.nonempty_iff_ne_empty.1 (hT.menu_nonempty hs i))) (Finset.nodup_toList _) _,
      fun x hx => ?_⟩⟩
  exact (boltz_apply (Finset.nodup_toList _) _ (Finset.mem_toList.2 hx)).trans
    (congrArg _ (Finset.sum_map_toList _ _))

omit [Fintype Rb] [DecidableEq Rb] [DecidableEq Act] in
/-- **There is only one**: two such behaviours agree wherever something is left in all accounts of
the robot.

* `H`, `A`, `Rb`, `Act`, `B`, `Γ`, `Θ`, `ι`, `J`, `St`: the players, their actions, the robots, the
  actions of one robot, the parts of a proposal (tasks of an overseer, present goals, types of the
  principal), the names of the models, the names of the limits, the states of each model (implicit)
* `T`, `[Fintype J]`, `w`, `y`, `K`, `q`: as in `Thrifty`
* `q'`, `h'`: another behaviour of this kind
* `h`: each robot chooses softly, with the strengths `K i j` divided by what it has left
* `i`: a robot
* `m`, `hm`: what this robot has in each account, a positive number
* `s`: the situation (implicit)
* `hs`: the robot chooses there

The result is an equation. -/
theorem Thrifty.same (h : T.Thrifty w y K q) (h' : T.Thrifty w y K q') (i : Rb) {m : J → ℝ}
    (hm : ∀ j, 0 < m j) {s : Sit ι St} (hs : T.hier.Moves s) : q' i m s = q i m s :=
  lawsOn_ext (h' i m s hm hs).1 (h i m s hm hs).1 fun x hx =>
    ((h' i m s hm hs).2 x (Finset.mem_toList.1 hx)).trans
      ((h i m s hm hs).2 x (Finset.mem_toList.1 hx)).symm

variable (T) in
/-- **What is asked of the shares**: none is negative, and the arranged part of each robot is free.

* `H`, `A`, `Rb`, `Act`, `B`, `Γ`, `Θ`, `ι`, `J`, `St`: the players, their actions, the robots, the
  actions of one robot, the parts of a proposal (tasks of an overseer, present goals, types of the
  principal), the names of the models, the names of the limits, the states of each model (implicit)
* `T`: the team
* `d`: the arrangement: the part of each robot in every situation
* `y`: the share of each robot, for each limit, situation and action

The result is a condition on the shares. -/
def FreeParts (d : Sit ι St → Rb → Act) (y : J → Sit ι St → Rb → Act → ℝ) : Prop :=
  ∀ j s, T.hier.Moves s → ∀ i, (∀ x ∈ T.menu s i, 0 ≤ y j s i x) ∧ y j s i (d s i) = 0

omit [Fintype J] [DecidableEq Act] in
/-- The shares in any costs satisfy this.

* `H`, `A`, `Rb`, `Act`, `B`, `Γ`, `Θ`, `ι`, `J`, `St`: the players, their actions, the robots, the
  actions of one robot, the parts of a proposal (tasks of an overseer, present goals, types of the
  principal), the names of the models, the names of the limits, the states of each model (implicit)
* `T`, `[Fintype Rb]`, `[DecidableEq Rb]`, `d`: as in `share`
* `hT`: the team; it is well formed
* `X`: what a joint action costs, for each limit

The result is that these shares satisfy it. -/
theorem freeParts_share (hT : T.Ok) (d : Sit ι St → Rb → Act)
    (X : J → Sit ι St → (Rb → Act) → ℝ) : T.FreeParts d fun j => T.share d (X j) :=
  fun _ s hs i => ⟨fun x _ => share_nonneg s i x, share_own hT hs i⟩

variable (T) in
/-- **What is asked of the wishes**: the arranged part of each robot is on its menu, no other action
is worth more to it by more than `U i`, and it has at most `n i` actions.

* `H`, `A`, `Rb`, `Act`, `B`, `Γ`, `Θ`, `ι`, `J`, `St`: the players, their actions, the robots, the
  actions of one robot, the parts of a proposal (tasks of an overseer, present goals, types of the
  principal), the names of the models, the names of the limits, the states of each model (implicit)
* `T`: the team
* `d`: the arrangement: the part of each robot in every situation
* `w`: what speaks for an action of each robot apart from the limits; it may depend on the robot's
  own accounts
* `U`: what another action can be worth more to each robot
* `n`: a bound on the number of actions of each robot

The result is a condition on the menus and on what the robots like. -/
def WishesWithin (d : Sit ι St → Rb → Act) (w : Rb → (J → ℝ) → Sit ι St → Act → ℝ) (U : Rb → ℝ)
    (n : Rb → ℕ) : Prop :=
  ∀ i m s, (∀ j, 0 < m j) → T.hier.Moves s → d s i ∈ T.menu s i ∧ (T.menu s i).card ≤ n i ∧
    ∀ x ∈ T.menu s i, w i m s x - w i m s (d s i) ≤ U i

omit [DecidableEq Act] [Fintype Rb] [DecidableEq Rb] in
/-- **In one choice a robot uses up at most the part `C i/K i j` of its account**, whatever the
others do.

* `H`, `A`, `Rb`, `Act`, `B`, `Γ`, `Θ`, `ι`, `J`, `St`: the players, their actions, the robots, the
  actions of one robot, the parts of a proposal (tasks of an overseer, present goals, types of the
  principal), the names of the models, the names of the limits, the states of each model (implicit)
* `T`: the team (implicit)
* `d`: the arrangement: the part of each robot in every situation (implicit)
* `[Fintype J]`: finitely many limits
* `w`: what speaks for an action of each robot apart from the limits; it may depend on the robot's
  own accounts (implicit)
* `y`: the share of each robot, for each limit, situation and action (implicit)
* `K`: the constant from which each robot makes the strength of each limit (implicit)
* `q`: the behaviour of each robot, for each content of its own accounts (implicit)
* `U`: what another action can be worth more to each robot (implicit)
* `C`, `hC`: a budget of one choice for each robot, for its own `U i` and `n i`
* `n`: a bound on the number of actions of each robot (implicit)
* `h`: each robot chooses softly, with the strengths `K i j` divided by what it has left
* `hy`: no share is negative, and the arranged parts are free
* `hw`: the arranged part of each robot is on its menu, no other action is worth more to it by more
  than `U i`, and it has at most `n i` actions
* `i`: a robot (implicit)
* `hK`: the constants of the robot are positive
* `m`, `hm`: what this robot has in each account, a positive number
* `s`: the situation (implicit)
* `hs`: the robot chooses there
* `j`: one of the limits

The result is a bound on the mean share of one choice. -/
theorem Thrifty.mean_share_le (h : T.Thrifty w y K q) (hy : T.FreeParts d y)
    (hw : T.WishesWithin d w U n) {i : Rb} (hC : IsBudget (U i) (n i) (C i)) (hK : ∀ j, 0 < K i j)
    {m : J → ℝ} (hm : ∀ j, 0 < m j) {s : Sit ι St} (hs : T.hier.Moves s) (j : J) :
    ∑ x ∈ T.menu s i, q i m s x * y j s i x ≤ m j * (C i / K i j) := by
  classical
  obtain ⟨hd, hn, hU⟩ := hw i m s hm hs
  have e : ∀ x, w i m s x - ∑ j', K i j' / m j' * y j' s i x =
      w i m s x - ∑ j' ∈ univ.erase j, K i j' / m j' * y j' s i x - K i j / m j * y j s i x :=
    fun x => by
    rw [← Finset.add_sum_erase univ (fun j' => K i j' / m j' * y j' s i x) (mem_univ j)]
    ring
  refine (hC.charge_le (p := q i m s) (ch := y j s i) (w := fun x => w i m s x -
    ∑ j' ∈ univ.erase j, K i j' / m j' * y j' s i x) (div_pos (hK j) (hm j)) (fun x hx => ?_) hd
      (hy j s hs i).2.le (fun x hx => ?_) hn).trans (le_of_eq ?_)
  · rw [(h i m s hm hs).2 x hx, e x]
    exact congrArg _ (sum_congr rfl fun c _ => by rw [e c])
  · have h1 : 0 ≤ ∑ j' ∈ univ.erase j, K i j' / m j' * y j' s i x :=
      sum_nonneg fun j' _ => mul_nonneg (div_nonneg (hK j').le (hm j').le) ((hy j' s hs i).1 x hx)
    have h2 : ∑ j' ∈ univ.erase j, K i j' / m j' * y j' s i (d s i) = 0 :=
      sum_eq_zero fun j' _ => by rw [(hy j' s hs i).2, mul_zero]
    simp only [h2]
    linarith [hU x hx]
  · rw [div_div_eq_mul_div, mul_comm, mul_div_assoc]

omit [Fintype J] in
/-- What a robot pays on average, read off the joint behaviour.

* `H`, `A`, `Rb`, `Act`, `B`, `Γ`, `Θ`, `ι`, `J`, `St`: the players, their actions, the robots, the
  actions of one robot, the parts of a proposal (tasks of an overseer, present goals, types of the
  principal), the names of the models, the names of the limits, the states of each model (implicit)
* `T`, `[Fintype Rb]`, `[DecidableEq Rb]`, `s`, `i`: as in `share`
* `[DecidableEq Act]`: equality of actions is decided
* `q`, `hq`: the behaviour of each robot, for each content of its own accounts
* `hT`: the team; it is well formed
* `hs`: the robot chooses there
* `m`: what each robot has in each account (implicit)
* `f`: a number for each action of this robot

The result is an equation. -/
theorem mean_own (hT : T.Ok) {s : Sit ι St} (hs : T.hier.Moves s) {m : Rb → J → ℝ}
    (hq : (fun i => q i (m i) s) ∈ lawsOf (T.menu s)) (i : Rb) (f : Act → ℝ) :
    meanAct (T.hier.base.menuAt s) (withOwn q m s) (fun a => f (a i)) =
      ∑ x ∈ T.menu s i, q i (m i) s x * f x := by
  rw [hT.menu s hs]
  exact sum_joint_own hq i f

/-- **A team with accounts is like one robot with the sum of the accounts**: for each limit the sum
of what the robots have left is an account for the sum of their shares. Each `K i j` has to be
greater than a budget `C i` of one choice of the robot `i` alone.

* `H`, `A`, `Rb`, `Act`, `B`, `Γ`, `Θ`, `ι`, `J`, `St`: the players, their actions, the robots, the
  actions of one robot, the parts of a proposal (tasks of an overseer, present goals, types of the
  principal), the names of the models, the names of the limits, the states of each model (implicit)
* `T`, `hT`: the team; it is well formed
* `[Fintype Rb]`: finitely many robots
* `[DecidableEq Rb]`: equality of robots is decided
* `[DecidableEq Act]`: equality of actions is decided
* `d`: the arrangement: the part of each robot in every situation (implicit)
* `[Fintype J]`: finitely many limits
* `w`: what speaks for an action of each robot apart from the limits; it may depend on the robot's
  own accounts (implicit)
* `y`: the share of each robot, for each limit, situation and action (implicit)
* `K`: the constant from which each robot makes the strength of each limit (implicit)
* `q`: the behaviour of each robot, for each content of its own accounts (implicit)
* `U`: what another action can be worth more to each robot (implicit)
* `C`, `hC`: a budget of one choice for each robot, for its own `U i` and `n i`
* `n`: a bound on the number of actions of each robot (implicit)
* `[Nonempty Rb]`: there is a robot
* `h`: each robot chooses softly, with the strengths `K i j` divided by what it has left
* `hy`: no share is negative, and the arranged parts are free
* `hw`: the arranged part of each robot is on its menu, no other action is worth more to it by more
  than `U i`, and it has at most `n i` actions
* `hK`: each constant is greater than the budget of its robot
* `j`: one of the limits

The result is that this sum is an account that is kept. -/
theorem Thrifty.keeps_sum [Nonempty Rb] (hT : T.Ok) (h : T.Thrifty w y K q) (hy : T.FreeParts d y)
    (hw : T.WishesWithin d w U n) (hC : ∀ i, IsBudget (U i) (n i) (C i)) (hK : ∀ i j, C i < K i j)
    (j : J) : T.hier.KeepsAccount (T.payEach y q) (withOwn q) (fun m => ∀ i j, 0 < m i j)
      (fun _ s a => ∑ i, y j s i (a i)) fun m => ∑ i, m i j := by
  refine OpenHier.KeepsAccount.sum univ_nonempty fun i _ => ?_
  have hK0 : ∀ i j, 0 < K i j := fun i j => (hC i).1.trans_lt (hK i j)
  refine ⟨fun m s hm hs => hT.laws hs fun i => (h i (m i) s (hm i) hs).1,
    fun m s hm hs a _ _ i' j' => ?_, fun m hm => (hm i j).le, fun m s hm hs => ?_⟩
  · have h1 := h.mean_share_le hy hw (hC i') (hK0 i') (hm i') hs j'
    have h2 : m i' j' * (C i' / K i' j') < m i' j' * 1 :=
      mul_lt_mul_of_pos_left ((div_lt_one (hK0 i' j')).2 (hK i' j')) (hm i' j')
    show 0 < m i' j' - _
    linarith
  · have hq : (fun i => q i (m i) s) ∈ lawsOf (T.menu s) := fun i => (h i (m i) s (hm i) hs).1
    have h1 := OpenHier.meanAct_lin (T.hier.base.menuAt s) (withOwn q m s)
      (fun a => y j s i (a i)) (fun _ => 1) 1
        (m i j - ∑ x ∈ T.menu s i, q i (m i) s x * y j s i x)
    have h2 : meanAct (T.hier.base.menuAt s) (withOwn q m s) (fun _ => 1) = 1 :=
      OpenHier.meanAct_const (hT.laws hs hq) 1
    rw [h2, mean_own hT hs hq i (y j s i)] at h1
    refine le_of_eq ((congrArg _ (funext fun a => ?_)).trans (h1.trans (by ring)))
    show y j s i (a i) + (m i j - _) = _
    ring

end Soft

section Hard

variable {y : J → Sit ι St → Rb → Act → ℝ} {q : Rb → (J → ℝ) → Sit ι St → Act → ℝ}

variable (T) in
/-- **Each robot keeps to what it has left**: it never takes an action whose share is greater than
what is in one of its accounts.

* `H`, `A`, `Rb`, `Act`, `B`, `Γ`, `Θ`, `ι`, `J`, `St`: the players, their actions, the robots, the
  actions of one robot, the parts of a proposal (tasks of an overseer, present goals, types of the
  principal), the names of the models, the names of the limits, the states of each model (implicit)
* `T`: the team
* `y`: the share of each robot, for each limit, situation and action
* `q`: the behaviour of each robot, for each content of its own accounts

The result is a condition on the behaviour. -/
def Covered (y : J → Sit ι St → Rb → Act → ℝ) (q : Rb → (J → ℝ) → Sit ι St → Act → ℝ) : Prop :=
  ∀ i m s, (∀ j, 0 ≤ m j) → T.hier.Moves s → q i m s ∈ lawsOn (T.menu s i).toList ∧
    ∀ x ∈ T.menu s i, q i m s x ≠ 0 → ∀ j, y j s i x ≤ m j

omit [DecidableEq Act] in
/-- **With hard limits the team is like one robot with the sum of the accounts, too.**

* `H`, `A`, `Rb`, `Act`, `B`, `Γ`, `Θ`, `ι`, `J`, `St`: the players, their actions, the robots, the
  actions of one robot, the parts of a proposal (tasks of an overseer, present goals, types of the
  principal), the names of the models, the names of the limits, the states of each model (implicit)
* `T`, `hT`: the team; it is well formed
* `[Fintype Rb]`: finitely many robots
* `[DecidableEq Rb]`: equality of robots is decided
* `y`: the share of each robot, for each limit, situation and action (implicit)
* `q`: the behaviour of each robot, for each content of its own accounts (implicit)
* `[Nonempty Rb]`: there is a robot
* `h`: no robot takes an action whose share is greater than what it has left
* `j`: one of the limits

The result is that this sum is an account that is kept. -/
theorem Covered.keeps_sum [Nonempty Rb] (hT : T.Ok) (h : T.Covered y q) (j : J) :
    T.hier.KeepsAccount (spendEach y) (withOwn q) (fun m => ∀ i j, 0 ≤ m i j)
      (fun _ s a => ∑ i, y j s i (a i)) fun m => ∑ i, m i j := by
  refine OpenHier.KeepsAccount.sum univ_nonempty fun i _ => ?_
  refine ⟨fun m s hm hs => hT.laws hs fun i => (h i (m i) s (hm i) hs).1,
    fun m s hm hs a ha h0 i' j' => ?_, fun m hm => hm i j, fun m s hm hs => ?_⟩
  · have h1 : q i' (m i') s (a i') ≠ 0 := Finset.prod_ne_zero_iff.1 h0 i' (mem_univ i')
    rw [hT.menu s hs] at ha
    exact sub_nonneg.2 ((h i' (m i') s (hm i') hs).2 (a i') (Fintype.mem_piFinset.1 ha i') h1 j')
  · refine le_of_eq ((congrArg _ (funext fun a => ?_)).trans (OpenHier.meanAct_const
      (hT.laws hs fun i => (h i (m i) s (hm i) hs).1) (m i j)))
    show y j s i (a i) + (m i j - y j s i (a i)) = m i j
    ring

/-- What one robot does in the course of a play can happen: each of its actions has a positive
probability, given what is in its accounts then.

* `Rb`, `Act`, `ι`, `J`, `St`: the robots, the actions of one robot, the names of the models, the
  names of the limits, the states of each model (implicit)
* `y`: the share of each robot, for each limit, situation and action
* `q`: the behaviour of each robot, for each content of its own accounts
* `i`: a robot

The result is a condition on the list of what the robot does. -/
def CanChoose (y : J → Sit ι St → Rb → Act → ℝ) (q : Rb → (J → ℝ) → Sit ι St → Act → ℝ) (i : Rb) :
    (J → ℝ) → List (Sit ι St × Act) → Prop
  | _, [] => True
  | m, c :: l => q i m c.1 c.2 ≠ 0 ∧ CanChoose y q i (fun j => m j - y j c.1 i c.2) l

omit [DecidableEq Act] [Fintype Rb] [DecidableEq Rb] in
/-- **In every play that can happen the shares of a robot add up to at most its own allowance**, for
each limit, whatever the other robots and the people do.

* `H`, `A`, `Rb`, `Act`, `B`, `Γ`, `Θ`, `ι`, `J`, `St`: the players, their actions, the robots, the
  actions of one robot, the parts of a proposal (tasks of an overseer, present goals, types of the
  principal), the names of the models, the names of the limits, the states of each model (implicit)
* `T`: the team (implicit)
* `y`: the share of each robot, for each limit, situation and action (implicit)
* `q`: the behaviour of each robot, for each content of its own accounts (implicit)
* `h`: no robot takes an action whose share is greater than what it has left
* `i`: a robot
* `j`: one of the limits
* `l`: the situations and what the robot does in them, in the order of the play
* `m`: what the robot has in each account at the start, at least 0

The result is a bound on the sum of the shares of this robot. -/
theorem Covered.sum_le (h : T.Covered y q) (i : Rb) (j : J) : ∀ (l : List (Sit ι St × Act))
    (m : J → ℝ), (∀ j, 0 ≤ m j) → (∀ c ∈ l, T.hier.Moves c.1 ∧ c.2 ∈ T.menu c.1 i) →
      CanChoose y q i m l → (l.map fun c => y j c.1 i c.2).sum ≤ m j
  | [], _, hm, _, _ => hm j
  | c :: l, m, hm, hl, hc => by
    have h1 := hl c List.mem_cons_self
    have h2 := (h i m c.1 hm h1.1).2 c.2 h1.2 hc.1
    have h3 := h.sum_le i j l _ (fun j' => sub_nonneg.2 (h2 j'))
      (fun c' h' => hl c' (List.mem_cons_of_mem _ h')) hc.2
    rw [List.map_cons, List.sum_cons]
    linarith

end Hard

/-! ### The promises -/

section Promise

variable {w : Rb → (Limit → ℝ) → Sit ι St → Act → ℝ} {K : Rb → Limit → ℝ}
  {q : Rb → (Limit → ℝ) → Sit ι St → Act → ℝ} {U C : Rb → ℝ} {n : Rb → ℕ} {κ : ℕ} {ε : ℝ}

variable (T) in
/-- **The share of each robot for the three limits**: how much worse than under the arrangement it
can make long-term power, the control of the overseer and the chance of the outcome in one choice.
The overseer and the outcome are the ones of the robot `o`.

* `H`, `A`, `Rb`, `Act`, `B`, `Γ`, `Θ`, `ι`, `St`: the players, their actions, the robots, the
  actions of one robot, the parts of a proposal (tasks of an overseer, present goals, types of the
  principal), the names of the models, the states of each model (implicit)
* `T`: the team
* `[Fintype Rb]`: finitely many robots
* `[DecidableEq Rb]`: equality of robots is decided
* `[Fintype H]`: finitely many players
* `o`: the robot whose overseer and outcome are meant
* `κ`, `ε`: the exponent and the floor in what the overseer cannot prevent
* `d`: the arrangement: the part of each robot in every situation

The result is a number for each limit, situation, robot and action. -/
noncomputable def shares [Fintype H] (o : Rb) (κ : ℕ) (ε : ℝ) (d : Sit ι St → Rb → Act) :
    Limit → Sit ι St → Rb → Act → ℝ :=
  fun j => T.share d (T.hier.excess ((T.robot o).concern κ ε d j) d)

omit [DecidableEq Act] in
/-- The sum of the accounts is an account for what the joint action costs beside the arrangement.

* `H`, `A`, `Rb`, `Act`, `B`, `Γ`, `Θ`, `ι`, `St`: the players, their actions, the robots, the
  actions of one robot, the parts of a proposal (tasks of an overseer, present goals, types of the
  principal), the names of the models, the states of each model (implicit)
* `T`, `hT`: the team; it is well formed
* `[Fintype Rb]`: finitely many robots
* `[DecidableEq Rb]`: equality of robots is decided
* `d`: the arrangement: the part of each robot in every situation (implicit)
* `κ`, `ε`: the exponent and the floor in what the overseer cannot prevent (implicit)
* `[Fintype H]`: finitely many players
* `[Nonempty Rb]`: there is a robot
* `hd`: the arranged joint action is on the menu
* `o`: the robot whose overseer and outcome are meant (implicit)
* `j`: one of the limits (implicit)
* `up`: how all accounts change after a choice (implicit)
* `P`: the joint behaviour, for each content of all accounts (implicit)
* `I`: which contents of the accounts are admissible; the one at the start is (implicit)
* `h`: the sum of the accounts is kept for the sum of the shares

The result is that this sum is an account that is kept. -/
theorem keeps_excess [Fintype H] [Nonempty Rb] (hT : T.Ok)
    (hd : ∀ s, T.hier.Moves s → d s ∈ T.hier.base.menuAt s) {o : Rb} {j : Limit}
    {up : (Rb → Limit → ℝ) → Sit ι St → (Rb → Act) → Rb → Limit → ℝ}
    {P : (Rb → Limit → ℝ) → Sit ι St → (Rb → Act) → ℝ} {I : (Rb → Limit → ℝ) → Prop}
    (h : T.hier.KeepsAccount up P I (fun _ s a => ∑ i, T.shares o κ ε d j s i (a i))
      fun m => ∑ i, m i j) :
    T.hier.KeepsAccount up P I (fun _ => T.hier.excess ((T.robot o).concern κ ε d j) d)
      fun m => ∑ i, m i j :=
  h.mono fun _ s _ hs _ ha => le_sum_share hT hs (hd s hs)
    (OpenHier.excess_plan hT.hier hs (hd s hs)) ha

/-- **The promise of a team with an arrangement**, for any number of choices: long-term power,
control and the chance of the outcome are worse than under the arrangement by at most the sum of the
allowances of the robots. No condition is put on the situations, and no robot needs a forecast of
the others.

* `H`, `A`, `Rb`, `Act`, `B`, `Γ`, `Θ`, `ι`, `St`: the players, their actions, the robots, the
  actions of one robot, the parts of a proposal (tasks of an overseer, present goals, types of the
  principal), the names of the models, the states of each model (implicit)
* `T`, `hT`: the team; it is well formed
* `[Fintype Rb]`: finitely many robots
* `[DecidableEq Rb]`: equality of robots is decided
* `[DecidableEq Act]`: equality of actions is decided
* `d`: the arrangement: the part of each robot in every situation (implicit)
* `w`: what speaks for an action of each robot apart from the limits; it may depend on the robot's
  own accounts (implicit)
* `K`: the constant from which each robot makes the strength of each limit (implicit)
* `q`: the behaviour of each robot, for each content of its own accounts (implicit)
* `U`: what another action can be worth more to each robot (implicit)
* `C`, `hC`: a budget of one choice for each robot, for its own `U i` and `n i`
* `n`: a bound on the number of actions of each robot (implicit)
* `κ`, `ε`: the exponent and the floor in what the overseer cannot prevent (implicit)
* `[Fintype H]`: finitely many players
* `[Nonempty Rb]`: there is a robot
* `hS`: the signs of the metric, and all chances are probabilities
* `hη`: the exponent for the time is positive
* `o`: the robot whose overseer and outcome are meant (implicit)
* `h`: each robot chooses softly, with the strengths `K i j` divided by what it has left
* `hw`: the arranged part of each robot is on its menu, no other action is worth more to it by more
  than `U i`, and it has at most `n i` actions
* `hd`: the arranged joint action is on the menu
* `hK`: each constant is greater than the budget of its robot
* `s`: the situation
* `m`, `hm`: what each robot has in each account, a positive number

The result has three parts: long-term power, what the overseer cannot prevent, and the chance of the
outcome. -/
theorem Thrifty.promise [Fintype H] [Nonempty Rb] (hT : T.Ok) (hS : T.hier.Sound)
    (hη : 0 < T.hier.par.η) {o : Rb} (h : T.Thrifty w (T.shares o κ ε d) K q)
    (hw : T.WishesWithin d w U n) (hd : ∀ s, T.hier.Moves s → d s ∈ T.hier.base.menuAt s)
    (hC : ∀ i, IsBudget (U i) (n i) (C i)) (hK : ∀ i j, C i < K i j) (s : Sit ι St)
    {m : Rb → Limit → ℝ} (hm : ∀ i j, 0 < m i j) :
    T.hier.L (keepTo d) s - 1 / T.hier.par.η *
        Real.logb 2 (1 + (∑ i, m i .power) / T.hier.VL (keepTo d) s) ≤
        levelL T.hier.par.η (T.hier.total (.power T.hier d) (T.payEach (T.shares o κ ε d) q)
          (withOwn q) s m) ∧
      T.hier.total ((T.robot o).concern κ ε d .steer) (T.payEach (T.shares o κ ε d) q) (withOwn q)
          s m ≤ T.hier.planned ((T.robot o).concern κ ε d .steer) d s + ∑ i, m i .steer ∧
      T.hier.endMem (T.payEach (T.shares o κ ε d) q) (withOwn q) (T.robot o).harmEnd s m ≤
        (T.robot o).harmChance (keepTo d) s + ∑ i, m i .harm := by
  have key : ∀ j, (T.robot o).hier.KeepsAccount (T.payEach (T.shares o κ ε d) q) (withOwn q)
      (fun m => ∀ i j, 0 < m i j)
        (fun _ => (T.robot o).hier.excess ((T.robot o).concern κ ε d j) d) fun m => ∑ i, m i j :=
    fun j => keeps_excess hT hd (h.keeps_sum hT (freeParts_share hT d _) hw hC hK j)
  have h1 := HierProposal.promise_of_accounts (D := T.robot o) (κ := κ) (ε := ε) (d := d)
    (up := T.payEach (T.shares o κ ε d) q) (q := withOwn q) (I := fun m => ∀ i j, 0 < m i j)
    (left := fun j m => ∑ i, m i j) (hT.robot o) hS hη hd key s (m := m) hm
  exact h1

/-- **The promise of a team with allowances per unit of time**: into the account `j` of the robot
`i` at most `ρ i j` per unit of time is paid. Then the sums of these numbers take the place of the
one of a single robot.

* `H`, `A`, `Rb`, `Act`, `B`, `Γ`, `Θ`, `ι`, `St`: the players, their actions, the robots, the
  actions of one robot, the parts of a proposal (tasks of an overseer, present goals, types of the
  principal), the names of the models, the states of each model (implicit)
* `T`, `hT`: the team; it is well formed
* `[Fintype Rb]`: finitely many robots
* `[DecidableEq Rb]`: equality of robots is decided
* `[DecidableEq Act]`: equality of actions is decided
* `d`: the arrangement: the part of each robot in every situation (implicit)
* `w`: what speaks for an action of each robot apart from the limits; it may depend on the robot's
  own accounts (implicit)
* `K`: the constant from which each robot makes the strength of each limit (implicit)
* `q`: the behaviour of each robot, for each content of its own accounts (implicit)
* `U`: what another action can be worth more to each robot (implicit)
* `C`, `hC`: a budget of one choice for each robot, for its own `U i` and `n i`
* `n`: a bound on the number of actions of each robot (implicit)
* `κ`, `ε`: the exponent and the floor in what the overseer cannot prevent (implicit)
* `[Fintype H]`: finitely many players
* `[Nonempty Rb]`: there is a robot
* `hS`: the signs of the metric, and all chances are probabilities
* `hη`: the exponent for the time is positive
* `o`: the robot whose overseer and outcome are meant (implicit)
* `h`: each robot chooses softly, with the strengths `K i j` divided by what it has left
* `hw`: the arranged part of each robot is on its menu, no other action is worth more to it by more
  than `U i`, and it has at most `n i` actions
* `hd`: the arranged joint action is on the menu
* `hK`: each constant is greater than the budget of its robot
* `ρ`, `hρ`: what is paid into each account per unit of time, at least 0
* `up`, `hu`: how the accounts change after a choice: they do not become empty, and at most what is
  paid in is added
* `s`: the situation
* `m`, `hm`: what each robot has in each account, a positive number

The result has three parts: long-term power, what the overseer cannot prevent, and the chance of the
outcome. -/
theorem Thrifty.promise_filled [Fintype H] [Nonempty Rb] (hT : T.Ok) (hS : T.hier.Sound)
    (hη : 0 < T.hier.par.η) {o : Rb} (h : T.Thrifty w (T.shares o κ ε d) K q)
    (hw : T.WishesWithin d w U n) (hd : ∀ s, T.hier.Moves s → d s ∈ T.hier.base.menuAt s)
    (hC : ∀ i, IsBudget (U i) (n i) (C i)) (hK : ∀ i j, C i < K i j) {ρ : Rb → Limit → ℝ}
    (hρ : ∀ i j, 0 ≤ ρ i j) {up : (Rb → Limit → ℝ) → Sit ι St → (Rb → Act) → Rb → Limit → ℝ}
    (hu : ∀ m s, (∀ i j, 0 < m i j) → T.hier.Moves s → ∀ a ∈ T.hier.base.menuAt s, ∀ i j,
      0 < up m s a i j ∧ up m s a i j ≤ T.payEach (T.shares o κ ε d) q m s a i j +
        (T.robot o).filling (ρ i) j s a) (s : Sit ι St) {m : Rb → Limit → ℝ}
    (hm : ∀ i j, 0 < m i j) :
    T.hier.L (keepTo d) s - 1 / T.hier.par.η * Real.logb 2 (1 + ((∑ i, ρ i .power) /
        T.hier.par.ωr + ∑ i, m i .power) / T.hier.VL (keepTo d) s) ≤
        levelL T.hier.par.η (T.hier.total (.power T.hier d) up (withOwn q) s m) ∧
      T.hier.total ((T.robot o).concern κ ε d .steer) up (withOwn q) s m ≤
        T.hier.planned ((T.robot o).concern κ ε d .steer) d s + (∑ i, ρ i .steer) / T.hier.par.ωr +
          ∑ i, m i .steer ∧
      T.hier.endMem up (withOwn q) (T.robot o).harmEnd s m ≤ (T.robot o).harmChance (keepTo d) s +
        (∑ i, ρ i .harm) * T.hier.restTime s + ∑ i, m i .harm := by
  have hf : ∀ j s a, ∑ i, (T.robot o).filling (ρ i) j s a =
      (T.robot o).filling (fun j => ∑ i, ρ i j) j s a := fun j s a => by
    cases j <;> exact (Finset.sum_mul _ _ _).symm
  have key : ∀ j, (T.robot o).hier.KeepsAccount up (withOwn q) (fun m => ∀ i j, 0 < m i j)
      (fun _ s a => (T.robot o).hier.excess ((T.robot o).concern κ ε d j) d s a -
        (T.robot o).filling (fun j => ∑ i, ρ i j) j s a) fun m => ∑ i, m i j := fun j =>
    (keeps_excess hT hd (h.keeps_sum hT (freeParts_share hT d _) hw hC hK j)).fill
      (fun m s hm hs a ha => by
        rw [← hf, ← Finset.sum_add_distrib]
        exact Finset.sum_le_sum fun i _ => (hu m s hm hs a ha i j).2)
      fun m s hm hs a ha _ i j => (hu m s hm hs a ha i j).1
  have h1 := HierProposal.promise_of_filled (D := T.robot o) (κ := κ) (ε := ε) (d := d) (up := up)
    (q := withOwn q) (I := fun m => ∀ i j, 0 < m i j) (left := fun j m => ∑ i, m i j) (hT.robot o)
    hS hη hd (ρ := fun j => ∑ i, ρ i j) (fun j => Finset.sum_nonneg fun i _ => hρ i j) key s
    (m := m) hm
  exact h1

omit [DecidableEq Act] in
/-- **The bound on the outcome whatever people do**: if each robot is charged for its share in the
rise of the worst chance beside the arrangement, the chance of the outcome is at most the worst one
under the arrangement plus the sum of the allowances.

* `H`, `A`, `Rb`, `Act`, `Co`, `B`, `Γ`, `Θ`, `ι`, `J`, `St`: the players, their actions, the
  robots, the actions of one robot, what people can do in one move, the parts of a proposal (tasks
  of an overseer, present goals, types of the principal), the names of the models, the names of the
  limits, the states of each model (implicit)
* `T`, `hT`: the team; it is well formed
* `[Fintype Rb]`: finitely many robots
* `[DecidableEq Rb]`: equality of robots is decided
* `d`: the arrangement: the part of each robot in every situation (implicit)
* `[Nonempty Rb]`: there is a robot
* `R`: what people may do in each situation, and the law of the move for each of it (implicit)
* `ν`, `hν`: what people really do: anything that they may do, and it may depend on all that has
  happened
* `e`: the number that is read at the end of the play, for example 1 for a harm and 0 else
  (implicit)
* `hS`: the signs of the metric, and all chances are probabilities
* `hR`: the laws of what people may do are probabilities, and lead on
* `hd`: the arranged joint action is on the menu
* `j`: one of the limits (implicit)
* `up`: how all accounts change after a choice (implicit)
* `P`: the joint behaviour, for each content of all accounts (implicit)
* `I`, `hm`: which contents of the accounts are admissible; the one at the start is
* `h`: the sum of the accounts is kept for the sum of the shares in the rise of the worst chance
* `m`: what each robot has in each account at the start (implicit)
* `s`: the situation

The result is a bound that does not contain the number of choices. -/
theorem play_le [Nonempty Rb] {R : Reactions ι St (Rb → Act) Co}
    {ν : HierPeople ι St (Rb → Act) Co} {e : Sit ι St → ℝ} (hT : T.Ok) (hS : T.hier.Sound)
    (hR : R.Ok T.hier) (hν : R.Within T.hier ν)
    (hd : ∀ s, T.hier.Moves s → d s ∈ T.hier.base.menuAt s) {j : J}
    {up : (Rb → J → ℝ) → Sit ι St → (Rb → Act) → Rb → J → ℝ}
    {P : (Rb → J → ℝ) → Sit ι St → (Rb → Act) → ℝ} {I : (Rb → J → ℝ) → Prop}
    (h : T.hier.KeepsAccount up P I
      (fun _ s a => ∑ i, T.share d (T.hier.planRise R e d) s i (a i)) fun m => ∑ i, m i j)
    {m : Rb → J → ℝ} (hm : I m) (s : Sit ι St) :
    T.hier.playPast R ν (fun past => P (OpenHier.memory up m past)) e s [] ≤
      T.hier.planWorst R e d s + ∑ i, m i j :=
  (h.mono (y' := fun _ => T.hier.planRise R e d) fun _ s _ hs _ ha => le_sum_share hT hs (hd s hs)
    (OpenHier.freePlan_rise hR hd () s hs).2 ha).play_le_plan hT.hier hS hR hν m hm s

end Promise

end Team

end SafeAgents
