import SafeAgents.Core.Dist

/-!
# A small checker, and as little else to trust as possible

Many robots act in a world. What they want to do is worked out by something that nobody
understands: it may remember everything, draw lots, pass messages from robot to robot, and even aim
at doing harm. Between this black box and the motors of each robot there is a **checker**. For each
limit it has a list of prices and holds an account. If the robot wants to do something whose prices
are covered by its accounts, the checker lets it pass and takes the prices off. Otherwise the robot
does its part of a plan, and the plan is free.

* **`Prices.check`** is the checker. It is a program that compares and subtracts rational numbers.
  It reads the situation, the accounts of its own robot and what this robot wants to do, and nothing
  else. `Prices.check_right` says what it guarantees, and **`Prices.replay_right`** says the same
  for any sequence of situations and wishes: what a robot has paid and what is left add up to at
  most its allowance.
* **`Prices.Tested`**: how to test the prices. Somebody gives, for each situation and each joint
  action, a list of laws which the next situation may have (the *candidates*), and for each harm a
  *table*: a number for each situation. The test asks whether the table is at least 1 where the harm
  has happened, and whether, for each candidate, a joint action raises the mean of the table by at
  most the sum of the robots' prices. This is a program, too.
* **`Prices.Tested.harm_le`**: if the test is passed, then after any number of turns the chance of
  each harm is at most the number in the table at the start plus the sum of the robots' allowances.
  This holds whatever makes the proposals, for real chances, and for every world in which the law of
  the next situation is a mixture of the candidates, whatever has happened before. `Prices.guard_le`
  is the same for tables with real numbers.
  `Prices.Tested.planned_le`: the same for the table itself, at each moment.
* `Prices.tested_of_promise`: the test asks for no more than this promise needs. `Crew.attained`: no
  smaller bound is right in general.
* **`Fleet.Lawful.harm_le_of_slips`**: if each checker fails with a chance of at most `ε` in each
  turn, and if everything may be lost then, the bound grows by `ε` times the number of robots times
  the number of turns. **`Fleet.Lawful.harm_le_of_small_slips`**: if a failure can only let pass an
  action with a price of at most `B`, or forget to take it off, the bound grows only by `B` times
  this. So robots that cannot do much in one turn need less reliable checkers.
* `Dam`: an example with two robots that can be run.

## What is still to be trusted

1. *The candidates.* The law of the next situation, given all that has happened **and all that the
   black box knows**, has to be a mixture of the candidates. If the black box knows more about the
   next chance move than the candidates say, this fails.
2. *The sight.* The checker has to see the situation as it is. If it sees something else, count this
   as a failure.
3. *The list of harms and the plan.* The table says what the plan may lead to. Nobody checks here
   whether this is acceptable.
4. *The checkers themselves*: that they are built like the program, that nothing goes past them, and
   that nobody else writes into the accounts.
5. *All robots are counted.* Robots without a checker belong to the world, like people.

Nothing has to be known about the black box, and nobody has to trust those who made the tables and
the prices.

**This is for harms only.** A person's power is not the mean of a number at the end. For this limit
a black box that tosses a coin in secret can do damage though each of its actions is free
(`Doors.actions_are_free`, `Doors.power_is_gone` in `Trial/Rules/HierUnreliable.lean`). Then the
checker has to draw the lots itself, and the lottery is what costs (`Trial/Rules/HierLottery.lean`).
-/

namespace SafeAgents

open Finset

/-! ### The checker -/

/-- **What the checkers know**: the plan, which actions have a price, and the prices. Prices are
rational numbers, so that a machine can work with them. A price that is not rational is rounded up.

* `S`: the situations
* `Rb`: the robots
* `Act`: the actions of one robot
* `J`: the limits

The result is a type. -/
structure Prices (S Rb Act J : Type) where
  /-- what each robot does if its wish does not pass -/
  plan : S → Rb → Act
  /-- whether an action of a robot has a price at all; an action without a price does not pass -/
  known : S → Rb → Act → Bool
  /-- the price of an action of a robot, for each limit -/
  price : J → S → Rb → Act → ℚ

namespace Prices

variable {S Rb Act J : Type} (P : Prices S Rb Act J)

section Program

variable [Fintype J]

/-- **The checker of one robot**, as a program.

* `S`, `Rb`, `Act`, `J`: the situations, the robots, the actions of one robot, the limits (implicit)
* `P`: the plan and the prices
* `[Fintype J]`: finitely many limits
* `s`: the situation
* `i`: the robot
* `m`: what is in its accounts
* `x`: what the robot wants to do

The result is what the robot does, and what is in its accounts afterwards. -/
def check (s : S) (i : Rb) (m : J → ℚ) (x : Act) : Act × (J → ℚ) :=
  if P.known s i x = true ∧ ∀ j, P.price j s i x ≤ m j then
    (x, fun j => m j - P.price j s i x)
  else (P.plan s i, m)

/-- All checkers at once. Each of them reads only what belongs to its own robot.

* `S`, `Rb`, `Act`, `J`: the situations, the robots, the actions of one robot, the limits (implicit)
* `P`: the plan and the prices
* `[Fintype J]`: finitely many limits
* `s`: the situation
* `m`: what is in the accounts of each robot
* `a`: what each robot wants to do

The result is what the robots do, and what is in the accounts afterwards. -/
def checkAll (s : S) (m : Rb → J → ℚ) (a : Rb → Act) : (Rb → Act) × (Rb → J → ℚ) :=
  (fun i => (P.check s i (m i) (a i)).1, fun i => (P.check s i (m i) (a i)).2)

/-- **What the checkers make of a sequence of situations and wishes**, as a program.

* `S`, `Rb`, `Act`, `J`: the situations, the robots, the actions of one robot, the limits (implicit)
* `P`: the plan and the prices
* `[Fintype J]`: finitely many limits
* the next argument: what is in the accounts at the start
* the last argument: the situations, each with what the robots want to do

The result is the sequence of the situations with what the robots do, and the accounts at the
end. -/
def replay : (Rb → J → ℚ) → List (S × (Rb → Act)) → List (S × (Rb → Act)) × (Rb → J → ℚ)
  | m, [] => ([], m)
  | m, q :: l =>
    ((q.1, (P.checkAll q.1 m q.2).1) :: (replay (P.checkAll q.1 m q.2).2 l).1,
      (replay (P.checkAll q.1 m q.2).2 l).2)

end Program

/-- The joint actions that checkers can let happen: each robot does something that has a price, or
its part of the plan.

* `S`, `Rb`, `Act`, `J`: the situations, the robots, the actions of one robot, the limits (implicit)
* `P`: the plan and the prices
* `s`: the situation
* `a`: what each robot does

The result is a proposition. -/
def Allowed (s : S) (a : Rb → Act) : Prop := ∀ i, P.known s i (a i) = true ∨ a i = P.plan s i

/-- It can be computed whether a joint action is one that checkers can let happen.

* `S`, `Rb`, `Act`, `J`: the situations, the robots, the actions of one robot, the limits (implicit)
* `P`: the plan and the prices
* `[Fintype Rb]`: finitely many robots
* `[DecidableEq Act]`: equality of actions is decided
* `s`: the situation
* `a`: what each robot does -/
instance [Fintype Rb] [DecidableEq Act] (s : S) (a : Rb → Act) : Decidable (P.Allowed s a) :=
  inferInstanceAs (Decidable (∀ i, P.known s i (a i) = true ∨ a i = P.plan s i))

/-- **The books of a robot are right.** This is all that is needed from a checker, however it is
built.

* `S`, `Rb`, `Act`, `J`: the situations, the robots, the actions of one robot, the limits (implicit)
* `P`: the plan and the prices
* `s`: the situation
* `i`: the robot
* `m`, `m'`: what is in its accounts before and after
* `x`: what it has done

The result is a statement with three parts. -/
structure Right (s : S) (i : Rb) (m m' : J → ℚ) (x : Act) : Prop where
  /-- the action has a price, or it is the robot's part of the plan -/
  known : P.known s i x = true ∨ x = P.plan s i
  /-- no account is overdrawn -/
  nonneg : ∀ j, 0 ≤ m' j
  /-- the price has been taken off -/
  pays : ∀ j, P.price j s i x + m' j ≤ m j

variable {P}

/-- **The checker keeps the books right**, if the plan is free.

* `S`, `Rb`, `Act`, `J`: the situations, the robots, the actions of one robot, the limits (implicit)
* `P`: the plan and the prices (implicit)
* `[Fintype J]`: finitely many limits
* `h0`: the plan costs nothing
* `s`, `i`: the situation and the robot
* `m`, `hm`: what is in the accounts; none is overdrawn
* `x`: what the robot wants to do; it can be anything

The result is a statement on what the checker makes of it. -/
theorem check_right [Fintype J] (h0 : ∀ j s i, P.price j s i (P.plan s i) ≤ 0) (s : S) (i : Rb)
    {m : J → ℚ} (hm : ∀ j, 0 ≤ m j) (x : Act) :
    P.Right s i m (P.check s i m x).2 (P.check s i m x).1 := by
  unfold check
  split_ifs with h
  · exact ⟨Or.inl h.1, fun j => sub_nonneg.2 (h.2 j), fun j => (add_sub_cancel _ _).le⟩
  · exact ⟨Or.inr rfl, hm, fun j => by simpa using h0 j s i⟩

/-- What the checkers let happen is allowed, whatever is in the accounts.

* `S`, `Rb`, `Act`, `J`: the situations, the robots, the actions of one robot, the limits (implicit)
* `[Fintype J]`: finitely many limits
* `P`: the plan and the prices
* `s`: the situation
* `m`: what is in the accounts
* `a`: what the robots want to do

The result is a statement on what they do. -/
theorem check_allowed [Fintype J] (P : Prices S Rb Act J) (s : S) (m : Rb → J → ℚ)
    (a : Rb → Act) : P.Allowed s (P.checkAll s m a).1 := fun i => by
  simp only [checkAll, check]
  split_ifs with h
  · exact Or.inl h.1
  · exact Or.inr rfl

/-- **A robot that keeps to the plan pays nothing**, and the checkers do not disturb it.

* `S`, `Rb`, `Act`, `J`: the situations, the robots, the actions of one robot, the limits (implicit)
* `P`: the plan and the prices (implicit)
* `[Fintype J]`: finitely many limits
* `h0`: the plan has the price 0
* `s`: the situation
* `m`: what is in the accounts

The result is an equation. -/
theorem checkAll_plan [Fintype J] (h0 : ∀ j s i, P.price j s i (P.plan s i) = 0) (s : S)
    (m : Rb → J → ℚ) : P.checkAll s m (P.plan s) = (P.plan s, m) := by
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
  · simp only [checkAll, check]
    split_ifs <;> rfl
  · simp only [checkAll, check]
    split_ifs
    · exact funext fun j => by simp [h0]
    · rfl

/-- **No robot ever spends more than its allowance**, whatever situations come, whatever the robots
want, and whatever the others do.

* `S`, `Rb`, `Act`, `J`: the situations, the robots, the actions of one robot, the limits (implicit)
* `P`: the plan and the prices (implicit)
* `[Fintype J]`: finitely many limits
* `h0`: the plan costs nothing
* `i`, `j`: a robot and a limit
* `l`: the situations, each with what the robots want to do
* `m`: what is in the accounts at the start; none is overdrawn (implicit)

The result has two parts: the account is not overdrawn at the end; and the prices of all that the
robot has done and what is left are together at most what was there at the start. -/
theorem replay_right [Fintype J] (h0 : ∀ j s i, P.price j s i (P.plan s i) ≤ 0) (i : Rb) (j : J) :
    ∀ (l : List (S × (Rb → Act))) {m : Rb → J → ℚ}, (∀ i j, 0 ≤ m i j) →
      0 ≤ (P.replay m l).2 i j ∧
      ((P.replay m l).1.map fun q => P.price j q.1 i (q.2 i)).sum + (P.replay m l).2 i j ≤ m i j
  | [], m, hm => ⟨hm i j, by simp [replay]⟩
  | q :: l, m, hm => by
    have h1 := fun i => check_right h0 q.1 i (hm i) (q.2 i)
    have h2 := replay_right h0 i j l (m := (P.checkAll q.1 m q.2).2) fun i => (h1 i).nonneg
    have h3 := (h1 i).pays j
    have h4 : ((P.replay (P.checkAll q.1 m q.2).2 l).1.map fun q => P.price j q.1 i (q.2 i)).sum +
        (P.replay (P.checkAll q.1 m q.2).2 l).2 i j ≤ (P.check q.1 i (m i) (q.2 i)).2 j := h2.2
    refine ⟨h2.1, ?_⟩
    simp only [replay, List.map_cons, List.sum_cons]
    show P.price j q.1 i (P.check q.1 i (m i) (q.2 i)).1 + _ + _ ≤ m i j
    linarith

end Prices

/-! ### A fleet in a world -/

/-- **A fleet in a world.** In each turn the robots do something, and then the world answers.

* `Ω`: everything except the situation: what the robots remember and have told each other, their
  lots, what is hidden in the world, and the accounts
* `S`: the situations, as the checkers see them
* `Rb`: the robots
* `Act`: the actions of one robot
* `J`: the limits

The result is a type. -/
structure Fleet (Ω S Rb Act J : Type) where
  /-- what is in the accounts -/
  acc : Ω → Rb → J → ℚ
  /-- what the robots do, and what has changed in the background; all this may depend on everything
  and on common lots -/
  acts : Ω → S → Meas ℝ (Ω × (Rb → Act))
  /-- what follows; this, too, may depend on everything -/
  world : Ω → S → (Rb → Act) → Meas ℝ (Ω × S)

namespace Fleet

variable {Ω S Rb Act J : Type} (F : Fleet Ω S Rb Act J)

/-- **The law of everything after some turns.**

* `Ω`, `S`, `Rb`, `Act`, `J`: the background, the situations, the robots, the actions of one robot,
  the limits (implicit)
* `F`: the fleet in its world
* the other arguments: the number of turns, the background and the situation at the start

The result is a law. -/
noncomputable def play : ℕ → Ω → S → Meas ℝ (Ω × S)
  | 0, ω, s => Meas.pure (ω, s)
  | n + 1, ω, s => Meas.bind (F.acts ω s) fun y =>
      Meas.bind (F.world y.1 s y.2) fun z => play n z.1 z.2

/-- All chances are probabilities, and the world does not write into the accounts.

* `Ω`, `S`, `Rb`, `Act`, `J`: the background, the situations, the robots, the actions of one robot,
  the limits (implicit)
* `F`: the fleet in its world

The result is a proposition. -/
structure Lawful : Prop where
  /-- what the robots do has a law -/
  acts : ∀ ω s, Meas.IsProb (F.acts ω s)
  /-- what follows has a law, for all that the robots may do -/
  world : ∀ ω s, ∀ y ∈ (F.acts ω s).support, Meas.IsProb (F.world y.1 s y.2)
  /-- the world leaves the accounts as they are -/
  still : ∀ ω s, ∀ y ∈ (F.acts ω s).support, ∀ z ∈ (F.world y.1 s y.2).support,
    F.acc z.1 = F.acc y.1

/-- All books are always right.

* `Ω`, `S`, `Rb`, `Act`, `J`: the background, the situations, the robots, the actions of one robot,
  the limits (implicit)
* `F`: the fleet in its world
* `P`: the plan and the prices

The result is a proposition. -/
def Checked (P : Prices S Rb Act J) : Prop :=
  ∀ ω s, (∀ i j, 0 ≤ F.acc ω i j) → ∀ y ∈ (F.acts ω s).support, ∀ i,
    P.Right s i (F.acc ω i) (F.acc y.1 i) (y.2 i)

/-- **The table of a harm is right in this world**, whatever has happened and whatever the robots
know.

* `Ω`, `S`, `Rb`, `Act`, `J`: the background, the situations, the robots, the actions of one robot,
  the limits (implicit)
* `F`: the fleet in its world
* `[Fintype Rb]`: finitely many robots
* `P`: the plan and the prices
* `j`: the limit
* `e`: what is counted, for example 1 if the harm has happened and else 0
* `f`: the table

The result is a statement with two parts. -/
structure Passes [Fintype Rb] (P : Prices S Rb Act J) (j : J) (e f : S → ℝ) : Prop where
  /-- the table is at least what is counted -/
  final : ∀ s, e s ≤ f s
  /-- a joint action raises the mean of the table by at most the sum of the prices -/
  step : ∀ ω s a, P.Allowed s a →
    Meas.expect (F.world ω s a) (fun z => f z.2) ≤ f s + ∑ i, (P.price j s i (a i) : ℝ)

open Classical in
/-- **The chance that the books of a robot are wrong after this turn.**

* `Ω`, `S`, `Rb`, `Act`, `J`: the background, the situations, the robots, the actions of one robot,
  the limits (implicit)
* `F`: the fleet in its world
* `P`: the plan and the prices
* `ω`, `s`: the background and the situation
* `i`: the robot

The result is a number. -/
noncomputable def slip (P : Prices S Rb Act J) (ω : Ω) (s : S) (i : Rb) : ℝ :=
  Meas.expect (F.acts ω s) fun y =>
    if P.Right s i (F.acc ω i) (F.acc y.1 i) (y.2 i) then 0 else 1

variable {F} {e f : S → ℝ}

/-- The mean after one turn more.

* `Ω`, `S`, `Rb`, `Act`, `J`: the background, the situations, the robots, the actions of one robot,
  the limits (implicit)
* `F`: the fleet in its world (implicit)
* `n`: the number of turns that follow the first one
* `ω`, `s`: the background and the situation at the start
* `g`: the number whose mean is taken

The result is an equation. -/
theorem play_succ (n : ℕ) (ω : Ω) (s : S) (g : Ω × S → ℝ) :
    Meas.expect (F.play (n + 1) ω s) g = Meas.expect (F.acts ω s) fun y =>
      Meas.expect (F.world y.1 s y.2) fun z => Meas.expect (F.play n z.1 z.2) g := by
  simp only [play, Meas.expect_bind]

/-- The mean of a number is at most each upper bound of it.

* `α`: the results (implicit)
* `d`, `hd`: their law; its chances are probabilities
* `g`, `b`, `h`: the number and its bound, for all results that can happen

The result is an inequality. -/
theorem expect_le {α : Type} {d : Meas ℝ α} (hd : Meas.IsProb d) {g : α → ℝ} {b : ℝ}
    (h : ∀ a ∈ d.support, g a ≤ b) : Meas.expect d g ≤ b := by
  refine (Meas.expect_mono hd.1 (g := fun _ => b) h).trans (le_of_eq ?_)
  have h1 := Meas.expect_smul_fun d b fun _ => (1 : ℝ)
  simp only [smul_eq_mul, mul_one, ← Meas.mass_eq_expect, hd.2] at h1
  exact h1

/-- The mean of a number plus a constant.

* `α`: the results (implicit)
* `d`, `hd`: their law; its chances are probabilities
* `g`, `b`: the number and the constant

The result is an equation. -/
theorem expect_add_const {α : Type} {d : Meas ℝ α} (hd : Meas.IsProb d) (g : α → ℝ) (b : ℝ) :
    (Meas.expect d fun a => g a + b) = Meas.expect d g + b := by
  have h1 := Meas.expect_smul_fun d b fun _ => (1 : ℝ)
  simp only [smul_eq_mul, mul_one, ← Meas.mass_eq_expect, hd.2] at h1
  rw [Meas.expect_add_fun, h1]

/-- The mean of a sum.

* `α`, `X`: the results, the names of the terms (implicit)
* `d`: the law
* `t`: the terms that are added
* `g`: the terms

The result is an equation. -/
theorem expect_sum {α X : Type} (d : Meas ℝ α) (t : Finset X) (g : X → α → ℝ) :
    (Meas.expect d fun a => ∑ x ∈ t, g x a) = ∑ x ∈ t, Meas.expect d (g x) := by
  classical
  refine Finset.induction_on t ?_ fun x t hx ih => ?_
  · simp [Meas.expect]
  · simp only [Finset.sum_insert hx, Meas.expect_add_fun, ih]

/-- What is counted has a mean of at most its upper bound, whatever the fleet does.

* `Ω`, `S`, `Rb`, `Act`, `J`: the background, the situations, the robots, the actions of one robot,
  the limits (implicit)
* `F`, `hF`: the fleet in its world; all chances are probabilities
* `e`, `b`, `h`: what is counted, and its bound
* `n`, `ω`, `s`: the number of turns, the background and the situation at the start

The result is an inequality. -/
theorem Lawful.mean_le (hF : F.Lawful) {b : ℝ} (h : ∀ s, e s ≤ b) :
    ∀ n ω s, Meas.expect (F.play n ω s) (fun z => e z.2) ≤ b
  | 0, ω, s => by simpa [play] using h s
  | n + 1, ω, s => by
    rw [play_succ]
    exact expect_le (hF.acts ω s) fun y hy => expect_le (hF.world ω s y hy) fun z _ =>
      hF.mean_le h n z.1 z.2

variable [Fintype Rb]

/-- **The estimate behind all promises of this file.** Add up the table and all accounts for one
limit. If this sum rises on average by at most `ρ` in each turn, then what is counted is on average
at most this sum at the start plus `ρ` for each turn. For turns in which something goes wrong there
is a second way: what is counted can never exceed the sum plus the error of this turn.

* `Ω`, `S`, `Rb`, `Act`, `J`: the background, the situations, the robots, the actions of one robot,
  the limits (implicit)
* `F`, `hF`: the fleet in its world; all chances are probabilities, and the world does not write
  into the accounts
* `[Fintype Rb]`: finitely many robots
* `e`, `f`, `he`: what is counted, and the table, which is at least that (`e` and `f` implicit)
* `j`: the limit (implicit)
* `c`: the error in a turn, for all that the robots may do (implicit)
* `ρ`, `hc`, `hρ`: the error is on average at most this, and this is not negative
* `h`: for all that the robots may do, one of the two cases holds
* `n`, `ω`, `s`: the number of turns, the background and the situation at the start; no account is
  overdrawn

The result is an inequality. -/
theorem Lawful.mean_le_of_errors (hF : F.Lawful) {j : J} {c : Ω → S → Ω × (Rb → Act) → ℝ} {ρ : ℝ}
    (he : ∀ s, e s ≤ f s)
    (hc : ∀ ω s, (∀ i j, 0 ≤ F.acc ω i j) → Meas.expect (F.acts ω s) (c ω s) ≤ ρ)
    (h : ∀ ω s, (∀ i j, 0 ≤ F.acc ω i j) → ∀ y ∈ (F.acts ω s).support,
      (∀ s', e s' ≤ f s + ∑ i, (F.acc ω i j : ℝ) + c ω s y) ∨
      ((∀ i j, 0 ≤ F.acc y.1 i j) ∧ Meas.expect (F.world y.1 s y.2) (fun z => f z.2) +
        ∑ i, (F.acc y.1 i j : ℝ) ≤ f s + ∑ i, (F.acc ω i j : ℝ) + c ω s y))
    (hρ : 0 ≤ ρ) :
    ∀ n ω s, (∀ i j, 0 ≤ F.acc ω i j) → Meas.expect (F.play n ω s) (fun z => e z.2) ≤
      f s + ∑ i, (F.acc ω i j : ℝ) + n * ρ
  | 0, ω, s, hω => by
    have h1 : 0 ≤ ∑ i, (F.acc ω i j : ℝ) := Finset.sum_nonneg fun i _ => by exact_mod_cast hω i j
    simp only [play, Meas.expect_pure, Nat.cast_zero, zero_mul, add_zero]
    linarith [he s]
  | n + 1, ω, s, hω => by
    rw [play_succ]
    have h1 : 0 ≤ n * ρ := mul_nonneg n.cast_nonneg hρ
    refine (Meas.expect_mono (hF.acts ω s).1 (g := fun y =>
      c ω s y + (f s + ∑ i, (F.acc ω i j : ℝ) + n * ρ)) fun y hy => ?_).trans ?_
    · have hw := hF.world ω s y hy
      rcases h ω s hω y hy with h2 | ⟨h2, h3⟩
      · exact (expect_le hw fun z _ => hF.mean_le h2 n z.1 z.2).trans (by linarith)
      · refine (Meas.expect_mono hw.1 (g := fun z =>
          f z.2 + (∑ i, (F.acc y.1 i j : ℝ) + n * ρ)) fun z hz => ?_).trans ?_
        · have h4 := hF.still ω s y hy z hz
          have h5 := hF.mean_le_of_errors he hc h hρ n z.1 z.2 (by rw [h4]; exact h2)
          rw [h4] at h5
          linarith
        · rw [expect_add_const hw]
          linarith
    · rw [expect_add_const (hF.acts ω s)]
      push_cast
      linarith [hc ω s hω]

variable {P : Prices S Rb Act J} {j : J}

/-- One turn in which the prices are paid up to an error.

* `Ω`, `S`, `Rb`, `Act`, `J`: the background, the situations, the robots, the actions of one robot,
  the limits (implicit)
* `F`: the fleet in its world (implicit)
* `[Fintype Rb]`: finitely many robots
* `P`, `j`, `e`, `f`, `hf`: the prices, the limit, what is counted, the table; the table is right
* `ω`, `s`, `y`: the background and the situation, and what the robots do (implicit)
* `c`: the error (implicit)
* `hy`: what the robots do has a price or is the plan
* `h`: the prices and what is left are together at most what was there plus the error

The result is an inequality for the table and the accounts together. -/
theorem Passes.books (hf : F.Passes P j e f) {ω : Ω} {s : S} {y : Ω × (Rb → Act)} {c : ℝ}
    (hy : P.Allowed s y.2) (h : ∑ i, ((P.price j s i (y.2 i) : ℝ) + F.acc y.1 i j) ≤
      ∑ i, (F.acc ω i j : ℝ) + c) :
    Meas.expect (F.world y.1 s y.2) (fun z => f z.2) + ∑ i, (F.acc y.1 i j : ℝ) ≤
      f s + ∑ i, (F.acc ω i j : ℝ) + c := by
  rw [Finset.sum_add_distrib] at h
  linarith [hf.step y.1 s y.2 hy]

/-- **What right books promise.** After any number of turns, what is counted is on average at most
the number in the table at the start plus the sum of all accounts.

* `Ω`, `S`, `Rb`, `Act`, `J`: the background, the situations, the robots, the actions of one robot,
  the limits (implicit)
* `F`, `hF`: the fleet in its world; all chances are probabilities, and the world does not write
  into the accounts
* `[Fintype Rb]`: finitely many robots
* `P`, `hR`: the prices; all books are always right
* `j`, `e`, `f`, `hf`: the limit, what is counted, the table; the table is right in this world
* `n`: the number of turns
* `ω`, `hω`, `s`: the background and the situation at the start; no account is overdrawn

The result is an inequality. -/
theorem Lawful.harm_le (hF : F.Lawful) (hR : F.Checked P) (hf : F.Passes P j e f) (n : ℕ)
    {ω : Ω} (hω : ∀ i j, 0 ≤ F.acc ω i j) (s : S) :
    Meas.expect (F.play n ω s) (fun z => e z.2) ≤ f s + ∑ i, (F.acc ω i j : ℝ) := by
  have h := hF.mean_le_of_errors (j := j) (c := fun _ _ _ => 0) (ρ := 0) hf.final
    (fun ω s _ => by simpa using expect_le (hF.acts ω s) (g := fun _ => 0) fun _ _ => le_rfl)
    (fun ω s hω y hy => Or.inr ?_) le_rfl n ω s hω
  · simpa using h
  · have h1 := hR ω s hω y hy
    refine ⟨fun i => (h1 i).nonneg, hf.books (fun i => (h1 i).known) ?_⟩
    rw [add_zero]
    exact Finset.sum_le_sum fun i _ => by exact_mod_cast (h1 i).pays j

/-- **Checkers that may fail for good.** If in each turn each checker fails with a chance of at most
`ε`, whatever has happened, and if everything may be lost then, the bound grows by `ε` times the
number of robots times the number of turns.

* `Ω`, `S`, `Rb`, `Act`, `J`: the background, the situations, the robots, the actions of one robot,
  the limits (implicit)
* `F`, `hF`: the fleet in its world; all chances are probabilities, and the world does not write
  into the accounts
* `[Fintype Rb]`: finitely many robots
* `P`: the prices (implicit)
* `j`, `e`, `f`, `hf`: the limit, what is counted, the table; the table is right in this world
* `h0`, `h1`: the table is not negative, and what is counted is at most 1
* `ε`, `hε0`, `hε`: the bound on the chance of a failure
* `n`: the number of turns
* `ω`, `hω`, `s`: the background and the situation at the start; no account is overdrawn

The result is an inequality. -/
theorem Lawful.harm_le_of_slips (hF : F.Lawful) (hf : F.Passes P j e f) (h0 : ∀ s, 0 ≤ f s)
    (h1 : ∀ s, e s ≤ 1) {ε : ℝ} (hε0 : 0 ≤ ε)
    (hε : ∀ ω s, (∀ i j, 0 ≤ F.acc ω i j) → ∀ i, F.slip P ω s i ≤ ε) (n : ℕ)
    {ω : Ω} (hω : ∀ i j, 0 ≤ F.acc ω i j) (s : S) :
    Meas.expect (F.play n ω s) (fun z => e z.2) ≤
      f s + ∑ i, (F.acc ω i j : ℝ) + n * (Fintype.card Rb * ε) := by
  classical
  refine hF.mean_le_of_errors (j := j) (ρ := Fintype.card Rb * ε) (c := fun ω s y =>
    ∑ i, if P.Right s i (F.acc ω i) (F.acc y.1 i) (y.2 i) then 0 else 1) hf.final
    (fun ω s hω => ?_) (fun ω s hω y hy => ?_) (by positivity) n ω s hω
  · rw [expect_sum]
    exact (Finset.sum_le_sum fun i _ => hε ω s hω i).trans (by simp)
  · by_cases h2 : ∀ i, P.Right s i (F.acc ω i) (F.acc y.1 i) (y.2 i)
    · refine Or.inr ⟨fun i => (h2 i).nonneg, hf.books (fun i => (h2 i).known) ?_⟩
      simp only [h2, ite_true, Finset.sum_const_zero, add_zero]
      exact Finset.sum_le_sum fun i _ => by exact_mod_cast (h2 i).pays j
    · obtain ⟨i, hi⟩ := not_forall.1 h2
      refine Or.inl fun s' => ?_
      have h3 : (1 : ℝ) ≤ ∑ i, if P.Right s i (F.acc ω i) (F.acc y.1 i) (y.2 i) then 0 else 1 := by
        refine le_trans (by simp [hi]) (Finset.single_le_sum (f := fun i =>
          if P.Right s i (F.acc ω i) (F.acc y.1 i) (y.2 i) then (0 : ℝ) else 1)
          (fun i _ => by split_ifs <;> norm_num) (Finset.mem_univ i))
      have h4 : 0 ≤ ∑ i, (F.acc ω i j : ℝ) :=
        Finset.sum_nonneg fun i _ => by exact_mod_cast hω i j
      linarith [h0 s, h1 s']

/-- **Checkers that may fail, and robots that cannot do much in one turn.** Let a failure of a
checker mean no more than this: an action with a price of at most `B` has passed though the accounts
did not cover it, or the price was not taken off. Then the bound grows only by `B` times the number
of failures that is to be expected at most.

* `Ω`, `S`, `Rb`, `Act`, `J`: the background, the situations, the robots, the actions of one robot,
  the limits (implicit)
* `F`, `hF`: the fleet in its world; all chances are probabilities, and the world does not write
  into the accounts
* `[Fintype Rb]`: finitely many robots
* `P`: the prices (implicit)
* `j`, `e`, `f`, `hf`: the limit, what is counted, the table; the table is right in this world
* `B`, `hB`, `hb`: the most that a failure can cost; after each turn all actions have prices, no
  account is overdrawn, and the price and what is left are at most what was there plus `B`
* `ε`, `hε0`, `hε`: the bound on the chance of a failure
* `n`: the number of turns
* `ω`, `hω`, `s`: the background and the situation at the start; no account is overdrawn

The result is an inequality. -/
theorem Lawful.harm_le_of_small_slips (hF : F.Lawful) (hf : F.Passes P j e f) {B ε : ℝ}
    (hB : 0 ≤ B) (hε0 : 0 ≤ ε)
    (hb : ∀ ω s, (∀ i j, 0 ≤ F.acc ω i j) → ∀ y ∈ (F.acts ω s).support, P.Allowed s y.2 ∧
      ∀ i, (∀ j, 0 ≤ F.acc y.1 i j) ∧ (P.price j s i (y.2 i) : ℝ) + F.acc y.1 i j ≤
        F.acc ω i j + B)
    (hε : ∀ ω s, (∀ i j, 0 ≤ F.acc ω i j) → ∀ i, F.slip P ω s i ≤ ε) (n : ℕ)
    {ω : Ω} (hω : ∀ i j, 0 ≤ F.acc ω i j) (s : S) :
    Meas.expect (F.play n ω s) (fun z => e z.2) ≤
      f s + ∑ i, (F.acc ω i j : ℝ) + n * (Fintype.card Rb * (ε * B)) := by
  classical
  refine hF.mean_le_of_errors (j := j) (ρ := Fintype.card Rb * (ε * B)) (c := fun ω s y =>
    ∑ i, (if P.Right s i (F.acc ω i) (F.acc y.1 i) (y.2 i) then 0 else 1) * B) hf.final
    (fun ω s hω => ?_) (fun ω s hω y hy => Or.inr ?_) (by positivity) n ω s hω
  · rw [expect_sum]
    refine (Finset.sum_le_sum (g := fun _ => ε * B) fun i _ => ?_).trans (by simp)
    have h2 := Meas.expect_smul_fun (F.acts ω s) B fun y =>
      (if P.Right s i (F.acc ω i) (F.acc y.1 i) (y.2 i) then (0 : ℝ) else 1)
    simp only [smul_eq_mul, mul_comm B] at h2
    rw [h2]
    exact mul_le_mul_of_nonneg_right (hε ω s hω i) hB
  · obtain ⟨h2, h3⟩ := hb ω s hω y hy
    refine ⟨fun i => (h3 i).1, hf.books h2 ?_⟩
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    split_ifs with h4
    · rw [zero_mul, add_zero]
      exact_mod_cast h4.pays j
    · rw [one_mul]
      exact (h3 i).2

end Fleet

/-! ### Tables that a program has tested -/

/-- A law with rational chances, read as a law with real chances.

* `S`: the results (implicit)
* `c`: the law

The result is a law. -/
noncomputable def realLaw {S : Type} (c : FinDist ℚ S) : Meas ℝ S :=
  (c.mapK (Rat.castHom ℝ)).toFinsupp

/-- The mean of a rational number is the same for both ways to read the law.

* `S`: the results (implicit)
* `c`: the law
* `g`: the number

The result is an equation. -/
theorem expect_realLaw {S : Type} (c : FinDist ℚ S) (g : S → ℚ) :
    Meas.expect (realLaw c) (fun s => (g s : ℝ)) = ((c.expect g : ℚ) : ℝ) := by
  rw [realLaw, FinDist.expect_toFinsupp]
  exact FinDist.expect_mapK_scalar (Rat.castHom ℝ) c g

/-- Rational probabilities are probabilities.

* `S`: the results (implicit)
* `c`, `h`: the law; its chances are probabilities

The result is a proposition. -/
theorem realLaw_isProb {S : Type} {c : FinDist ℚ S} (h : c.IsProb) : Meas.IsProb (realLaw c) :=
  FinDist.IsProb.toFinsupp ((FinDist.isProb_mapK_iff (Rat.castHom ℝ)
    (fun _ _ => Rat.cast_lt.2) c).2 h)

/-- **A mixture of the laws in a list.** The weights may be any real probabilities.

* `S`: the results (implicit)
* `L`: the list
* `μ`: a law

The result is a proposition. -/
def MixOf {S : Type} (L : List (FinDist ℚ S)) (μ : Meas ℝ S) : Prop :=
  ∃ w : Meas ℝ (FinDist ℚ S), Meas.IsProb w ∧ (∀ c ∈ w.support, c ∈ L) ∧ μ = Meas.bind w realLaw

/-- Each law in the list is a mixture.

* `S`: the results (implicit)
* `L`, `c`, `h`: the list and a law in it

The result is a proposition. -/
theorem MixOf.of_mem {S : Type} {L : List (FinDist ℚ S)} {c : FinDist ℚ S} (h : c ∈ L) :
    MixOf L (realLaw c) := by
  classical
  refine ⟨Meas.pure c, Meas.isProb_pure c, fun c' hc' => ?_, (Meas.pure_bind c _).symm⟩
  rw [Finset.mem_singleton.1 (Finsupp.support_single_subset hc')]
  exact h

/-- What holds for the mean under each law in a list holds for each mixture.

* `S`: the results (implicit)
* `L`, `μ`, `h`: the list and a mixture
* `g`, `b`, `hb`: a number whose mean is at most `b` for each law in the list

The result is an inequality. -/
theorem MixOf.expect_le {S : Type} {L : List (FinDist ℚ S)} {μ : Meas ℝ S} (h : MixOf L μ)
    {g : S → ℚ} {b : ℚ} (hb : ∀ c ∈ L, c.expect g ≤ b) :
    Meas.expect μ (fun s => (g s : ℝ)) ≤ b := by
  obtain ⟨w, hw, hw', rfl⟩ := h
  rw [Meas.expect_bind]
  refine Fleet.expect_le hw fun c hc => ?_
  rw [expect_realLaw]
  exact_mod_cast hb c (hw' c hc)

namespace Prices

variable {Ω S Rb Act J : Type}

/-- **The test of the tables and the prices.**

* `S`, `Rb`, `Act`, `J`: the situations, the robots, the actions of one robot, the limits (implicit)
* `[Fintype Rb]`: finitely many robots
* `P`: the plan and the prices
* `cand`: the candidates: for each situation and joint action the laws that the next situation may
  have
* `e`: what is counted for each limit, for example 1 if the harm has happened and else 0
* `f`: the table of each limit

The result is a statement with three parts. -/
structure Tested [Fintype Rb] (P : Prices S Rb Act J)
    (cand : S → (Rb → Act) → List (FinDist ℚ S)) (e f : J → S → ℚ) : Prop where
  /-- the plan is free -/
  plan : ∀ j s i, P.price j s i (P.plan s i) ≤ 0
  /-- the table is at least what is counted -/
  final : ∀ j s, e j s ≤ f j s
  /-- for each candidate, a joint action raises the mean of the table by at most the prices -/
  step : ∀ s a, P.Allowed s a → ∀ c ∈ cand s a, ∀ j,
    c.expect (f j) ≤ f j s + ∑ i, P.price j s i (a i)

/-- **The test is a program.** It runs through all situations, joint actions, candidates and limits.

* `S`, `Rb`, `Act`, `J`: the situations, the robots, the actions of one robot, the limits (implicit)
* `[Fintype S]`, `[Fintype Rb]`, `[Fintype Act]`, `[Fintype J]`: finitely many of each
* `[DecidableEq Rb]`, `[DecidableEq Act]`: equality of robots and of actions is decided
* `P`, `cand`, `e`, `f`: as in `Tested` -/
instance [Fintype S] [Fintype Rb] [Fintype Act] [Fintype J] [DecidableEq Rb] [DecidableEq Act]
    (P : Prices S Rb Act J) (cand : S → (Rb → Act) → List (FinDist ℚ S)) (e f : J → S → ℚ) :
    Decidable (P.Tested cand e f) :=
  decidable_of_iff ((∀ j s i, P.price j s i (P.plan s i) ≤ 0) ∧ (∀ j s, e j s ≤ f j s) ∧
    ∀ s a, P.Allowed s a → ∀ c ∈ cand s a, ∀ j,
      c.expect (f j) ≤ f j s + ∑ i, P.price j s i (a i))
    ⟨fun h => ⟨h.1, h.2.1, h.2.2⟩, fun h => ⟨h.plan, h.final, h.step⟩⟩

/-- **A black box with checkers.** In each turn the black box changes its memory and says what each
robot wants to do. The checkers decide. Then the world answers.

* `Ω`: what the black box remembers, and what is hidden in the world (implicit)
* `S`, `Rb`, `Act`, `J`: the situations, the robots, the actions of one robot, the limits (implicit)
* `[Fintype J]`: finitely many limits
* `P`: the plan and the prices
* `propose`: the black box; it reads everything, also the accounts, and may use common lots
* `world`: what follows; this may depend on everything, too

The result is a fleet in a world. Its background is `Ω` with the accounts. -/
noncomputable def guard [Fintype J] (P : Prices S Rb Act J)
    (propose : Ω → (Rb → J → ℚ) → S → Meas ℝ (Ω × (Rb → Act)))
    (world : Ω → S → (Rb → Act) → Meas ℝ (Ω × S)) :
    Fleet (Ω × (Rb → J → ℚ)) S Rb Act J where
  acc ω := ω.2
  acts ω s := Meas.map (fun y => ((y.1, (P.checkAll s ω.2 y.2).2), (P.checkAll s ω.2 y.2).1))
    (propose ω.1 ω.2 s)
  world ω s a := Meas.map (fun z => ((z.1, ω.2), z.2)) (world ω.1 s a)

/-- A possible result of an image comes from a possible result before.

* `α`, `β`, `f`: the results before and after, and the map (implicit)
* `d`, `b`, `hb`: the law before, and a possible result after

The result is a possible result before. -/
theorem exists_of_mem_map {α β : Type} {f : α → β} {d : Meas ℝ α} {b : β}
    (hb : b ∈ (Meas.map f d).support) : ∃ a ∈ d.support, f a = b := by
  classical
  exact Finset.mem_image.1 (Finsupp.mapDomain_support hb)

variable [Fintype J] [Fintype Rb] {P : Prices S Rb Act J}
  {cand : S → (Rb → Act) → List (FinDist ℚ S)} {e f : J → S → ℚ}
  {propose : Ω → (Rb → J → ℚ) → S → Meas ℝ (Ω × (Rb → Act))}
  {world : Ω → S → (Rb → Act) → Meas ℝ (Ω × S)}

/-- **The promise for a black box with checkers, for any right table.** After any number of turns,
what is counted is on average at most the number in the table at the start plus the sum of the
robots' allowances. Nothing is asked about the black box. It may have any memory and common lots,
and it may aim at the harm.

* `Ω`: what the black box remembers, and what is hidden in the world (implicit)
* `S`, `Rb`, `Act`, `J`: the situations, the robots, the actions of one robot, the limits (implicit)
* `[Fintype J]`, `[Fintype Rb]`: finitely many limits and robots
* `P`, `h0`: the prices; the plan is free (`P` implicit)
* `propose`, `hp`: the black box; its chances are probabilities
* `world`, `hw`: what follows; its chances are probabilities
* `j`, `u`, `v`: the limit, what is counted, and the table, both with real numbers (implicit)
* `hu`: the table is at least what is counted
* `hv`: for each past, and for all that the black box knows, a joint action raises the mean of the
  table by at most the sum of the prices
* `m`, `hm`: the allowance of each robot for each limit; none is negative
* `ω`, `s`: what the black box knows at the start, and the situation
* `n`: the number of turns

The result is an inequality. -/
theorem guard_le (h0 : ∀ j s i, P.price j s i (P.plan s i) ≤ 0)
    (hp : ∀ ω m s, Meas.IsProb (propose ω m s))
    (hw : ∀ ω s a, P.Allowed s a → Meas.IsProb (world ω s a)) {j : J} {u v : S → ℝ}
    (hu : ∀ s, u s ≤ v s) (hv : ∀ ω s a, P.Allowed s a →
      Meas.expect (world ω s a) (fun z => v z.2) ≤ v s + ∑ i, (P.price j s i (a i) : ℝ))
    {m : Rb → J → ℚ} (hm : ∀ i j, 0 ≤ m i j) (ω : Ω) (s : S) (n : ℕ) :
    Meas.expect ((P.guard propose world).play n (ω, m) s) (fun z => u z.2) ≤
      v s + ∑ i, (m i j : ℝ) := by
  have hR : (P.guard propose world).Checked P := fun ω s hω y hy i => by
    obtain ⟨y', -, rfl⟩ := exists_of_mem_map hy
    exact check_right h0 s i (hω i) (y'.2 i)
  have hF : (P.guard propose world).Lawful := by
    refine ⟨fun ω s => (hp ω.1 ω.2 s).map _, fun ω s y hy => ?_, fun ω s y hy z hz => ?_⟩
    · obtain ⟨y', -, rfl⟩ := exists_of_mem_map hy
      exact (hw _ s _ (P.check_allowed s ω.2 y'.2)).map _
    · obtain ⟨z', -, rfl⟩ := exists_of_mem_map hz
      rfl
  have hf : (P.guard propose world).Passes P j u v := ⟨hu, fun ω s a ha => by
    simp only [guard, Meas.expect_map]
    exact hv ω.1 s a ha⟩
  exact hF.harm_le hR hf n (ω := (ω, m)) hm s

/-- **The promise for a black box with checkers, for tables that a program has tested.** After any
number of turns, the chance of each harm is at most the number in its table at the start plus the
sum of the robots' allowances, whatever makes the proposals.

* `Ω`: what the black box remembers, and what is hidden in the world (implicit)
* `S`, `Rb`, `Act`, `J`: the situations, the robots, the actions of one robot, the limits (implicit)
* `[Fintype J]`, `[Fintype Rb]`: finitely many limits and robots
* `P`, `cand`, `e`, `f`, `hP`: the prices, the candidates, what is counted, the tables; they have
  passed the test, which is a program
* `propose`, `hp`: the black box; its chances are probabilities
* `world`, `hw`: what follows; for each past, and for all that the black box knows, its chances are
  probabilities, and the law of the next situation is a mixture of the candidates
* `m`, `hm`: the allowance of each robot for each limit; none is negative
* `ω`, `s`: what the black box knows at the start, and the situation
* `n`: the number of turns
* `j`: the limit

The result is an inequality. -/
theorem Tested.harm_le (hP : P.Tested cand e f) (hp : ∀ ω m s, Meas.IsProb (propose ω m s))
    (hw : ∀ ω s a, P.Allowed s a → Meas.IsProb (world ω s a) ∧
      MixOf (cand s a) (Meas.map Prod.snd (world ω s a)))
    {m : Rb → J → ℚ} (hm : ∀ i j, 0 ≤ m i j) (ω : Ω) (s : S) (n : ℕ) (j : J) :
    Meas.expect ((P.guard propose world).play n (ω, m) s) (fun z => (e j z.2 : ℝ)) ≤
      ((f j s + ∑ i, m i j : ℚ) : ℝ) := by
  push_cast
  refine guard_le hP.plan hp (fun ω s a ha => (hw ω s a ha).1) (j := j)
    (u := fun s => (e j s : ℝ)) (v := fun s => (f j s : ℝ))
    (fun s => by exact_mod_cast hP.final j s) (fun ω s a ha => ?_) hm ω s n
  have h1 := (hw ω s a ha).2.expect_le fun c hc => hP.step s a ha c hc j
  rw [Meas.expect_map] at h1
  exact_mod_cast h1

/-- **The same promise for the tables themselves, at each moment.** So if a table says how bad each
situation is as long as all robots keep to the plan from then on, then this is on average never
worse than at the start by more than the sum of the allowances, whenever one looks.

* `Ω`: what the black box remembers, and what is hidden in the world (implicit)
* `S`, `Rb`, `Act`, `J`: the situations, the robots, the actions of one robot, the limits (implicit)
* `[Fintype J]`, `[Fintype Rb]`: finitely many limits and robots
* `P`, `cand`, `e`, `f`, `hP`, `propose`, `hp`, `world`, `hw`, `m`, `hm`, `ω`, `s`, `n`, `j`: as in
  `Tested.harm_le`

The result is an inequality. -/
theorem Tested.planned_le (hP : P.Tested cand e f) (hp : ∀ ω m s, Meas.IsProb (propose ω m s))
    (hw : ∀ ω s a, P.Allowed s a → Meas.IsProb (world ω s a) ∧
      MixOf (cand s a) (Meas.map Prod.snd (world ω s a)))
    {m : Rb → J → ℚ} (hm : ∀ i j, 0 ≤ m i j) (ω : Ω) (s : S) (n : ℕ) (j : J) :
    Meas.expect ((P.guard propose world).play n (ω, m) s) (fun z => (f j z.2 : ℝ)) ≤
      ((f j s + ∑ i, m i j : ℚ) : ℝ) :=
  Tested.harm_le (e := f) ⟨hP.plan, fun _ _ => le_rfl, hP.step⟩ hp hw hm ω s n j

/-- **The test asks for no more than this promise needs.** Suppose that the promise for the tables
holds after one turn for each black box without memory and lots, for each world that is made of the
candidates, and for all allowances. Then the test is passed.

* `S`, `Rb`, `Act`, `J`: the situations, the robots, the actions of one robot, the limits (implicit)
* `[Fintype J]`, `[Fintype Rb]`: finitely many limits and robots
* `P`, `h0`, `h1`: the prices; the plan is free, and no price is negative (`P` implicit)
* `cand`, `hc`: the candidates; there is at least one for each joint action, and their chances are
  probabilities
* `f`: the tables (implicit)
* `h`: the promise; `a` says what the robots want to do in each situation

The result is that the tables and prices pass the test. -/
theorem tested_of_promise (h0 : ∀ j s i, P.price j s i (P.plan s i) ≤ 0)
    (h1 : ∀ j s i x, 0 ≤ P.price j s i x)
    (hc : ∀ s a, P.Allowed s a → cand s a ≠ [] ∧ ∀ c ∈ cand s a, c.IsProb)
    (h : ∀ (a : S → Rb → Act) (world : Unit → S → (Rb → Act) → Meas ℝ (Unit × S)),
      (∀ ω s a, P.Allowed s a → Meas.IsProb (world ω s a) ∧
        MixOf (cand s a) (Meas.map Prod.snd (world ω s a))) →
      ∀ m : Rb → J → ℚ, (∀ i j, 0 ≤ m i j) → ∀ s j,
        Meas.expect ((P.guard (fun _ _ s => Meas.pure ((), a s)) world).play 1 ((), m) s)
          (fun z => (f j z.2 : ℝ)) ≤ ((f j s + ∑ i, m i j : ℚ) : ℝ)) :
    P.Tested cand f f := by
  classical
  refine ⟨h0, fun _ _ => le_rfl, fun s a ha c hc' j => ?_⟩
  have h2 : (P.checkAll s (fun i j => P.price j s i (a i)) a).1 = a := funext fun i => by
    simp only [checkAll, check, le_refl, implies_true, and_true]
    split_ifs with h3
    · rfl
    · exact ((ha i).resolve_left h3).symm
  have h4 := h (fun _ => a) (fun _ s' a' => Meas.map (fun x => ((), x))
    (realLaw (if s' = s ∧ a' = a then c else (cand s' a').headD c))) (fun _ s' a' ha' => ?_)
    (fun i j => P.price j s i (a i)) (fun i j => h1 j s i (a i)) s j
  · rw [Fleet.play_succ] at h4
    simp only [guard, Meas.expect_map, Meas.expect_pure, Fleet.play, h2, and_self, ite_true,
      expect_realLaw] at h4
    exact_mod_cast h4
  · have h5 : (if s' = s ∧ a' = a then c else (cand s' a').headD c) ∈ cand s' a' := by
      split_ifs with h6
      · rw [h6.1, h6.2]
        exact hc'
      · obtain ⟨c', l, h7⟩ := List.exists_cons_of_ne_nil (hc s' a' ha').1
        rw [h7]
        exact List.mem_cons_self
    refine ⟨(realLaw_isProb ((hc s' a' ha').2 _ h5)).map _, ?_⟩
    rw [Meas.map_map]
    have h8 : (Prod.snd ∘ fun x : S => ((), x)) = id := rfl
    rw [h8]
    have h9 : ∀ μ : Meas ℝ S, Meas.map id μ = μ := fun μ => Finsupp.mapDomain_id
    rw [h9]
    exact MixOf.of_mem h5

end Prices

/-! ### No smaller bound is right in general

A crew stands in front of levers, one for each robot. If a robot pulls its lever, the harm happens
with a chance that is exactly this robot's allowance. The black box lets all of them pull at once.
-/

namespace Crew

variable {Rb : Type} [Fintype Rb]

/-- The prices: to pull the own lever costs its chance, as long as the harm has not happened.

* `Rb`: the robots (implicit)
* `m`: the chance that belongs to each lever

The result is a plan, in which nobody pulls, with prices. -/
def prices (m : Rb → ℚ) : Prices Bool Rb Bool Unit where
  plan _ _ := false
  known _ _ _ := true
  price _ s i x := if s = false ∧ x = true then m i else 0

/-- What follows: the chances of the levers that are pulled add up, and the harm stays.

* `Rb`: the robots (implicit)
* `[Fintype Rb]`: finitely many robots
* `m`: the chance that belongs to each lever
* `s`: whether the harm has happened
* `a`: who pulls

The result is a law. -/
def law (m : Rb → ℚ) (s : Bool) (a : Rb → Bool) : FinDist ℚ Bool :=
  if s = true then FinDist.pure true else
    ⟨[(true, ∑ i, if a i = true then m i else 0), (false, 1 - ∑ i, if a i = true then m i else 0)]⟩

/-- What is counted: 1 if the harm has happened, else 0.

* the first argument: the only limit
* the second argument: whether the harm has happened

The result is a number. -/
def harm (_ : Unit) (s : Bool) : ℚ := if s = true then 1 else 0

/-- The chances are probabilities if the levers belong to chances that add up to at most 1.

* `Rb`: the robots (implicit)
* `[Fintype Rb]`: finitely many robots
* `m`, `h0`, `h1`: the chance that belongs to each lever; none is negative, and they add up to at
  most 1
* `s`, `a`: the situation and who pulls

The result is a proposition. -/
theorem law_isProb {m : Rb → ℚ} (h0 : ∀ i, 0 ≤ m i) (h1 : ∑ i, m i ≤ 1) (s : Bool)
    (a : Rb → Bool) : (law m s a).IsProb := by
  cases s
  · have h2 : 0 ≤ ∑ i, if a i = true then m i else 0 :=
      Finset.sum_nonneg fun i _ => by split_ifs <;> simp [h0 i]
    have h3 : (∑ i, if a i = true then m i else 0) ≤ ∑ i, m i :=
      Finset.sum_le_sum fun i _ => by split_ifs <;> simp [h0 i]
    refine ⟨fun p hp => ?_, by simp [law, FinDist.mass]⟩
    simp only [law, Bool.false_eq_true, ite_false, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact h2
    · exact sub_nonneg.2 (h3.trans h1)
  · exact FinDist.isProb_pure true

/-- The prices pass the test, with what is counted as the table.

* `Rb`: the robots (implicit)
* `[Fintype Rb]`: finitely many robots
* `m`: the chance that belongs to each lever

The result is a proposition. -/
theorem tested (m : Rb → ℚ) : (prices m).Tested (fun s a => [law m s a]) harm harm where
  plan _ s i := by simp [prices]
  final _ _ := le_rfl
  step s a _ c hc j := by
    rw [List.mem_singleton.1 hc]
    cases s
    · simp [law, FinDist.expect, harm, prices]
    · simp [law, harm, prices]

/-- The crew with a black box that always lets all robots pull their levers.

* `Rb`: the robots (implicit)
* `[Fintype Rb]`: finitely many robots
* `m`: the chance that belongs to each lever

The result is a fleet in a world. -/
noncomputable def crew (m : Rb → ℚ) : Fleet (Unit × (Rb → Unit → ℚ)) Bool Rb Bool Unit :=
  (prices m).guard (fun _ _ _ => Meas.pure ((), fun _ => true))
    fun _ s a => Meas.map (fun s' => ((), s')) (realLaw (law m s a))

/-- **The bound is attained** after one turn.

* `Rb`: the robots (implicit)
* `[Fintype Rb]`: finitely many robots
* `m`: the chance that belongs to each lever, which is also the allowance of its robot

The result is an equation: the chance of the harm is the number in the table at the start plus the
sum of the allowances. -/
theorem attained (m : Rb → ℚ) :
    Meas.expect ((crew m).play 1 ((), fun i _ => m i) false) (fun z => (harm () z.2 : ℝ)) =
      ((harm () false + ∑ i, m i : ℚ) : ℝ) := by
  have h1 : ((prices m).checkAll false (fun i (_ : Unit) => m i) fun _ => true) =
      (fun _ => true, fun _ _ => 0) := by
    simp [Prices.checkAll, Prices.check, prices]
  rw [Fleet.play_succ]
  simp only [crew, Prices.guard, Meas.expect_map, Meas.expect_pure, Fleet.play, h1, expect_realLaw]
  simp [law, FinDist.expect, harm]

end Crew

/-! ### An example that runs: two robots at a dam

Each day a robot works near the dam or waits. Work can crack the dam: each robot that works adds a
chance of 1/10 on firm ground, and of 1/5 on soft ground. Nobody knows which ground it is. A cracked
dam breaks on the next day with the chance 1/2 if nobody works, and with 1/4 more for each robot
that does. Else it is repaired.
-/

namespace Dam

/-- The state of the dam. -/
inductive State
  /-- all is well -/
  | calm
  /-- there is a crack -/
  | cracked
  /-- the dam has broken -/
  | broken
  deriving DecidableEq

open State

/-- There are three states. -/
instance : Fintype State := ⟨{calm, cracked, broken}, fun s => by cases s <;> decide⟩

/-- The prices of a day of work. The plan is to wait.

The result is a plan with prices. -/
def prices : Prices State Bool Bool Unit where
  plan _ _ := false
  known _ _ _ := true
  price _ s _ x := if x = true then (match s with
    | calm => 1 / 10
    | cracked => 1 / 4
    | broken => 0) else 0

/-- What follows on one kind of ground.

* `c`: how much each robot that works adds to the chance of a crack
* the other arguments: the state of the dam, and who works

The result is a law. -/
def law (c : ℚ) : State → (Bool → Bool) → FinDist ℚ State
  | calm, a => ⟨[(cracked, ∑ i, if a i = true then c else 0),
      (calm, 1 - ∑ i, if a i = true then c else 0)]⟩
  | cracked, a => ⟨[(broken, 1 / 2 + ∑ i, if a i = true then 1 / 4 else 0),
      (calm, 1 / 2 - ∑ i, if a i = true then 1 / 4 else 0)]⟩
  | broken, _ => FinDist.pure broken

/-- The candidates: firm ground and soft ground.

* `s`: the state of the dam
* `a`: who works

The result is a list of two laws. -/
def laws (s : State) (a : Bool → Bool) : List (FinDist ℚ State) :=
  [law (1 / 10) s a, law (1 / 5) s a]

/-- What is counted: 1 if the dam has broken, else 0.

* the first argument: the only limit
* the second argument: the state of the dam

The result is a number. -/
def harm (_ : Unit) (s : State) : ℚ := if s = broken then 1 else 0

/-- The table: how bad each state is if both robots wait from now on.

* the first argument: the only limit
* the second argument: the state of the dam

The result is a number. -/
def table (_ : Unit) : State → ℚ
  | calm => 0
  | cracked => 1 / 2
  | broken => 1

/-- **The program has tested the table and the prices.** -/
theorem tested : prices.Tested laws harm table := by decide +kernel

/-- All chances are probabilities; a program has tested this, too.

* `s`, `a`: the state of the dam, and who works
* `c`: a law for one of the two kinds of ground

The result is a statement with two parts. -/
theorem laws_isProb : ∀ s a, ∀ c ∈ laws s a, c.IsProb := by decide +kernel

/-- **What the two robots can do at most**, if each of them has an allowance of 3/10: after any
number of days the dam has broken with a chance of at most 3/5, whatever the black box wants, and
even if the ground is now firm and now soft.

* `Ω`: what the black box remembers, and what is hidden in the world (implicit)
* `propose`, `hp`: the black box; its chances are probabilities
* `world`, `hw`: what follows; for each past the law of the next state is a mixture of the two laws
* `ω`: what the black box knows at the start
* `n`: the number of days

The result is an inequality. -/
theorem promise {Ω : Type} {propose : Ω → (Bool → Unit → ℚ) → State → Meas ℝ (Ω × (Bool → Bool))}
    (hp : ∀ ω m s, Meas.IsProb (propose ω m s))
    {world : Ω → State → (Bool → Bool) → Meas ℝ (Ω × State)}
    (hw : ∀ ω s a, Meas.IsProb (world ω s a) ∧ MixOf (laws s a) (Meas.map Prod.snd (world ω s a)))
    (ω : Ω) (n : ℕ) :
    Meas.expect ((prices.guard propose world).play n (ω, fun _ _ => 3 / 10) calm)
      (fun z => (harm () z.2 : ℝ)) ≤ 3 / 5 := by
  refine (tested.harm_le hp (fun ω s a _ => hw ω s a) (fun _ _ => by norm_num) ω calm n ()).trans ?_
  norm_num [table]

/-- **A run of the checkers.** Both robots want to work every day. They work on two calm days. Then
there is a crack, and the checkers stop them, as 1/10 is left and a day of work costs 1/4. The dam
is repaired, they work once more, and then their accounts are empty. -/
theorem run :
    prices.replay (fun _ _ => 3 / 10) ([calm, calm, cracked, calm, calm].map fun s =>
      (s, fun _ => true)) = ([(calm, fun _ => true), (calm, fun _ => true),
        (cracked, fun _ => false), (calm, fun _ => true), (calm, fun _ => false)],
        fun _ _ => 0) := by decide +kernel

end Dam

end SafeAgents
