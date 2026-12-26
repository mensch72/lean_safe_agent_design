import SafeAgents.Power.Axioms.LevelCVerdict

/-!
# Level C: a gadget with a sure wait of one unit before the gadget with chains

A gadget of the Tick domain for the verdicts of the selection of the level-C form
(`Trial/Power/LevelCSelection.lean`): the gadget with chains of
`SafeAgents/Power/Axioms/TickFirstGACGadgets.lean` (`TickGadget.sit`), with two start states in
front of its `root`.  At `top` an event of the duration 0 ends at `wait`; at `wait` an event of the
duration 1 ends at `root`; from `root` on, the gadget is that with chains, one unit later.  So
`top` is a wait of one unit, with probability 1, before `root`, and the law of the hitting time of
`main` at `root` is that of the gadget with chains (`TickWaitGadget.hitTimeLaw_root`), at `top` it
is that law one unit later (`TickWaitGadget.hitTimeLaw_top`).  Every law of a hitting time with
finitely many outcomes and hit times that are not negative is that of some gadget with chains at
`root` (the specification of `TickFirstGAC.decomp`), so every such law is realised one unit
behind a wait of one unit.

The gadget is a member of the Tick domain (`TickWaitGadget.sit_adm`); the laws of the next start
state at `top` and at `wait` (`TickWaitGadget.nextLaw_top`, `TickWaitGadget.nextLaw_wait`) and the
durations (`TickWaitGadget.eventDuration_top`, `TickWaitGadget.eventDuration_wait`) are read.  The
movers, the goals `main` and `later` and the signature are those of the SemiMarkov gadgets; `later`
holds at every state but `top`.
-/

namespace SafeAgents

namespace TickWaitGadget

open Finset SMGadget

/-! ### The states -/

/-- **The states of a gadget with a wait**.

* `ι`: the type of the branches

The result is the type of the states; its constructors are below. -/
inductive St (ι : Type) : Type
  /-- the first start state, before the event of the duration 0 -/
  | top
  /-- the start state before the event of the duration 1 -/
  | wait
  /-- the start state of the gadget with chains -/
  | root
  /-- the state of the branch `j` with `n` events left before its last one

  * `n`: the index of the landing state
  * `j`: the branch -/
  | node (j : ι) (n : ℕ)
  /-- the terminal state in the goal at the end of the branch `j`

  * `j`: the branch -/
  | goal (j : ι)
  /-- the terminal state outside the goal at the end of the branch `j`

  * `j`: the branch -/
  | dead (j : ι)
  deriving DecidableEq

variable {ι : Type}

/-- **the time at the states** of a gadget with a wait, an integer: 0 at `top` and `wait`, 1 at
`root`, `1 + s.k j − n` at `node j n`, and `1 + s.k j` at `goal j` and `dead j`.

* `ι`: the type of the branches (implicit)
* `s`: the specification of the gadget with chains
* `x`: the state (the argument of the function)

The result is the time at `x`. -/
def time (s : TickGadget.Spec ι) : St ι → ℤ
  | .top => 0
  | .wait => 0
  | .root => 1
  | .node j n => 1 + (s.k j : ℤ) - n
  | .goal j => 1 + (s.k j : ℤ)
  | .dead j => 1 + (s.k j : ℤ)

/-- **the event times** of a gadget with a wait: 0 at `top`, 1 at `wait` and `root`,
`1 + s.k j` at `node j 0`, `1 + s.k j − n` at `node j (n + 1)`, and `1 + s.k j` at `goal j` and
`dead j`.

* `ι`: the type of the branches (implicit)
* `s`: the specification of the gadget with chains
* `x`: the state (the argument of the function)

The result is the event time at `x`. -/
def etime (s : TickGadget.Spec ι) : St ι → ℤ
  | .top => 0
  | .wait => 1
  | .root => 1
  | .node j 0 => 1 + (s.k j : ℤ)
  | .node j (n + 1) => 1 + (s.k j : ℤ) - n
  | .goal j => 1 + (s.k j : ℤ)
  | .dead j => 1 + (s.k j : ℤ)

/-- **The goals of a gadget with a wait as predicates**: `main` is the set of the states
`goal j`, `later` every state but `top`.

* `ι`: the type of the branches (implicit)
* `a`: the goal (the first argument)
* `x`: the state (the second argument)

The result is whether `x` lies in `a`. -/
def target : Gl → St ι → Bool
  | .main, .goal _ => true
  | .main, _ => false
  | .later, .top => false
  | .later, _ => true

variable [Fintype ι]

/-- **The world model of a gadget with a wait**: at `top` the event `()` lands at `wait`; at
`wait` it lands at `root`; at `root` it lands at `node j (s.k j)` with the probability `s.p j`;
at `node j 0` it lands at `goal j` with the probability `s.q j` and at `dead j` with the
probability `1 − s.q j`; at `node j (n + 1)` it lands at `node j n`; a move waits the difference
of the times of its ends; every move ends an event; the ranks are `sup k + 4` at `top`,
`sup k + 3` at `wait`, `sup k + 2` at `root`, `n + 1` at `node j n` and 0 elsewhere.

* `ι`: the type of the branches (implicit)
* `[Fintype ι]`: finitely many branches
* `s`: the specification of the gadget with chains

The result is the world model over ℝ. -/
noncomputable def world (s : TickGadget.Spec ι) : WorldModel sig (St ι) ℝ where
  info := fun _ _ => ()
  pre := fun
    | .top => FinDist.pure ((), St.top)
    | .wait => FinDist.pure ((), St.wait)
    | .root => FinDist.pure ((), St.root)
    | .node j n => FinDist.pure ((), St.node j n)
    | _ => FinDist.zero
  land := fun _ y _ => match y with
    | .top => FinDist.pure St.wait
    | .wait => FinDist.pure St.root
    | .root => ⟨(univ : Finset ι).toList.map fun j => (St.node j (s.k j), s.p j)⟩
    | .node j 0 => ⟨[(St.goal j, s.q j), (St.dead j, 1 - s.q j)]⟩
    | .node j (n + 1) => FinDist.pure (St.node j n)
    | _ => FinDist.zero
  hold := fun m => WaitLaw.fixed ((time s m.dst : ℝ) - (time s m.src : ℝ))
  wp := fun _ _ => true
  rank := fun
    | .top => (univ : Finset ι).sup s.k + 4
    | .wait => (univ : Finset ι).sup s.k + 3
    | .root => (univ : Finset ι).sup s.k + 2
    | .node _ n => n + 1
    | _ => 0
  importance := FinDist.zero

/-- **The record of the humans of a gadget with a wait**: as in the gadget with chains, the robot
is `robot`, the relevant human `human`; every mover has the listed goals `main` and `later` with
the volume 1; no believed behaviour is charged; every weight is 1.

* `ι`: the type of the branches (implicit)

The result is the record over ℝ. -/
noncomputable def record : HumanModel sig (GoalSet Gl Gl (St ι) ℝ) Gl (St ι) ℝ where
  own := fun i => decide (i = Mv.robot)
  relevant := fun _ => [Mv.human]
  goals := fun _ => GoalSet.listed [Gl.main, Gl.later] target fun _ => 1
  cond := fun _ _ _ _ => FinDist.zero
  joint := fun _ _ => FinDist.zero
  weight := fun _ => 1

variable [DecidableEq ι]

/-- **The gadget with a wait as a situation of the Tick domain**: the world model `world s`, the
record `record`, the robot `robot`, the human `human`; every state is a start state; the times
`time s` and `etime s`; the profile plays `()`.

* `ι`: the type of the branches (implicit)
* `[Fintype ι]`, `[DecidableEq ι]`: finitely many branches, with decidable equality
* `s`: the specification of the gadget with chains

The result is the situation over ℝ. -/
@[reducible] noncomputable def sit (s : TickGadget.Spec ι) : TickSit ℝ where
  S := sig
  X := St ι
  Γ := Gl
  decX := inferInstance
  W := world s
  H := record
  r := Mv.robot
  humans := [Mv.human]
  start := fun _ => true
  t := time s
  τ := etime s
  π := fun _ _ => FinDist.pure ()

/-! ### The moves -/

omit [Fintype ι] [DecidableEq ι] in
/-- The move from `top` to `wait`.

* `ι`: the type of the branches (implicit)

The result is the move. -/
def mTop : Move sig (St ι) := ⟨St.top, (), St.top, (), St.wait⟩

omit [Fintype ι] [DecidableEq ι] in
/-- The move from `wait` to `root`.

* `ι`: the type of the branches (implicit)

The result is the move. -/
def mWait : Move sig (St ι) := ⟨St.wait, (), St.wait, (), St.root⟩

omit [Fintype ι] [DecidableEq ι] in
/-- The move from `root` to `node j n`.

* `ι`: the type of the branches (implicit)
* `j`: the branch
* `n`: the length of its chain

The result is the move. -/
def mRoot (j : ι) (n : ℕ) : Move sig (St ι) := ⟨St.root, (), St.root, (), St.node j n⟩

omit [Fintype ι] [DecidableEq ι] in
/-- The move from `node j (n + 1)` to `node j n`.

* `ι`: the type of the branches (implicit)
* `j`: the branch
* `n`: the index of the landing state

The result is the move. -/
def mStep (j : ι) (n : ℕ) : Move sig (St ι) :=
  ⟨St.node j (n + 1), (), St.node j (n + 1), (), St.node j n⟩

omit [Fintype ι] [DecidableEq ι] in
/-- The move from `node j 0` to `goal j`.

* `ι`: the type of the branches (implicit)
* `j`: the branch

The result is the move. -/
def mGoal (j : ι) : Move sig (St ι) := ⟨St.node j 0, (), St.node j 0, (), St.goal j⟩

omit [Fintype ι] [DecidableEq ι] in
/-- The move from `node j 0` to `dead j`.

* `ι`: the type of the branches (implicit)
* `j`: the branch

The result is the move. -/
def mDead (j : ι) : Move sig (St ι) := ⟨St.node j 0, (), St.node j 0, (), St.dead j⟩

omit [Fintype ι] [DecidableEq ι] in
/-- The chain of moves from `node j n` to `node j 0`.

* `ι`: the type of the branches (implicit)
* `j`: the branch
* `n`: the index of the first state (the argument of the function)

The result is the list `[mStep j (n − 1), …, mStep j 0]`. -/
def chain (j : ι) : ℕ → List (Move sig (St ι))
  | 0 => []
  | n + 1 => mStep j n :: chain j n

omit [DecidableEq ι] in
/-- Every move of a gadget with a wait is one of `mTop`, `mWait`, `mRoot j (s.k j)`,
`mStep j n`, `mGoal j` and `mDead j`.

* `ι`: the type of the branches (implicit)
* `[Fintype ι]`: finitely many branches
* `s`: the specification (implicit)
* `m`: the move (implicit)
* `hm`: `m` is a move of `world s`

The result is the disjunction of the six forms. -/
theorem isMove_cases {s : TickGadget.Spec ι} {m : Move sig (St ι)} (hm : (world s).IsMove m) :
    m = mTop ∨ m = mWait ∨ (∃ j, m = mRoot j (s.k j)) ∨ (∃ j n, m = mStep j n) ∨
      ∃ j, m = mGoal j ∨ m = mDead j := by
  obtain ⟨src, e, y, a, dst⟩ := m
  obtain ⟨hpre, -, hland⟩ := hm
  cases e
  cases a
  cases src with
  | top =>
    have hy : y = St.top := congrArg Prod.snd (FinDist.Charges.of_pure hpre)
    subst hy
    have hd : dst = St.wait := FinDist.Charges.of_pure hland
    subst hd
    exact Or.inl rfl
  | wait =>
    have hy : y = St.wait := congrArg Prod.snd (FinDist.Charges.of_pure hpre)
    subst hy
    have hd : dst = St.root := FinDist.Charges.of_pure hland
    subst hd
    exact Or.inr (Or.inl rfl)
  | root =>
    have hy : y = St.root := congrArg Prod.snd (FinDist.Charges.of_pure hpre)
    subst hy
    obtain ⟨w, hw, -⟩ := hland
    simp only [world, List.mem_map, Prod.mk.injEq] at hw
    obtain ⟨j, -, rfl, -⟩ := hw
    exact Or.inr (Or.inr (Or.inl ⟨j, rfl⟩))
  | node j n =>
    have hy : y = St.node j n := congrArg Prod.snd (FinDist.Charges.of_pure hpre)
    subst hy
    cases n with
    | zero =>
      obtain ⟨w, hw, -⟩ := hland
      simp only [world, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hw
      rcases hw with ⟨rfl, -⟩ | ⟨rfl, -⟩
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨j, Or.inl rfl⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨j, Or.inr rfl⟩)))
    | succ n =>
      have hd : dst = St.node j n := FinDist.Charges.of_pure hland
      subst hd
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨j, n, rfl⟩)))
  | goal j => exact (not_charges_zero hpre).elim
  | dead j => exact (not_charges_zero hpre).elim

/-! ### The laws of the gadget -/

omit [DecidableEq ι] in
/-- Every move of a gadget with a wait lowers the rank.

* `ι`: the type of the branches (implicit)
* `[Fintype ι]`: finitely many branches
* `s`: the specification

The result is `(world s).toEventGameForm.RankLaw`. -/
theorem rankLaw (s : TickGadget.Spec ι) : (world s).toEventGameForm.RankLaw := by
  intro m hm
  rcases isMove_cases hm with rfl | rfl | ⟨j, rfl⟩ | ⟨j, n, rfl⟩ | ⟨j, rfl | rfl⟩
  · simp [world, mTop]
  · simp [world, mWait]
  · have := Finset.le_sup (f := s.k) (mem_univ j)
    simp only [world, mRoot]
    omega
  · simp [world, mStep]
  · simp [world, mGoal]
  · simp [world, mDead]

omit [DecidableEq ι] in
/-- The landing law at `root` is a probability, for a specification that meets its laws.

* `ι`: the type of the branches (implicit)
* `[Fintype ι]`: finitely many branches
* `s`: the specification (implicit)
* `hs`: `s` meets the laws of a specification
* `a`: the action

The result is that the landing law of the event at `root` is a probability. -/
theorem land_root_isProb {s : TickGadget.Spec ι} (hs : s.WF) (a : Unit) :
    ((world s).land () St.root a).IsProb := by
  refine ⟨fun p hp => ?_, ?_⟩
  · simp only [world, List.mem_map] at hp
    obtain ⟨j, -, rfl⟩ := hp
    exact hs.p_nonneg j
  · simp only [world, FinDist.mass, List.map_map, Function.comp_def]
    rw [Finset.sum_map_toList]
    exact hs.p_sum

omit [DecidableEq ι] in
/-- The event game form of a gadget with a wait is well formed, for a specification that meets
its laws.

* `ι`: the type of the branches (implicit)
* `[Fintype ι]`: finitely many branches
* `s`: the specification (implicit)
* `hs`: `s` meets the laws of a specification

The result is `(world s).toEventGameForm.WF`. -/
theorem gameWF {s : TickGadget.Spec ι} (hs : s.WF) : (world s).toEventGameForm.WF where
  pre_nonneg := by
    intro x p hp
    cases x <;> simp [world, FinDist.pure, FinDist.zero] at hp <;> rw [hp] <;> norm_num
  pre_mass := by
    intro x
    cases x <;> simp [EventGameForm.isTerminal, world, FinDist.mass, FinDist.pure, FinDist.zero]
  menu_ok := by intro x p _; simp [EventGameForm.menuAt]
  chance_forced := by intro x p _ _; simp [EventGameForm.menuAt]
  land_prob := by
    intro x p hp a _
    obtain ⟨e, y⟩ := p
    cases x with
    | top =>
      have hy := FinDist.Charges.of_pure hp
      simp only [Prod.mk.injEq] at hy
      obtain ⟨-, rfl⟩ := hy
      exact FinDist.isProb_pure _
    | wait =>
      have hy := FinDist.Charges.of_pure hp
      simp only [Prod.mk.injEq] at hy
      obtain ⟨-, rfl⟩ := hy
      exact FinDist.isProb_pure _
    | root =>
      have hy := FinDist.Charges.of_pure hp
      simp only [Prod.mk.injEq] at hy
      obtain ⟨-, rfl⟩ := hy
      exact land_root_isProb hs a
    | node j n =>
      have hy := FinDist.Charges.of_pure hp
      simp only [Prod.mk.injEq] at hy
      obtain ⟨-, rfl⟩ := hy
      cases n with
      | zero =>
        refine ⟨fun q hq => ?_, ?_⟩
        · simp only [world, List.mem_cons, List.not_mem_nil, or_false] at hq
          rcases hq with rfl | rfl
          · exact hs.q_nonneg j
          · exact sub_nonneg.2 (hs.q_le_one j)
        · simp [world, FinDist.mass]
      | succ n => exact FinDist.isProb_pure _
    | goal j => exact (not_charges_zero hp).elim
    | dead j => exact (not_charges_zero hp).elim
  rank_lt := rankLaw s
  hold_wf := by
    intro m hm
    have hd : 0 ≤ (time s m.dst : ℝ) - (time s m.src : ℝ) := by
      rcases isMove_cases hm with rfl | rfl | ⟨j, rfl⟩ | ⟨j, n, rfl⟩ | ⟨j, rfl | rfl⟩ <;>
        simp [time, mTop, mWait, mRoot, mStep, mGoal, mDead]
    refine ⟨FinDist.isProb_pure _, fun ps hps p hp => ?_⟩
    have := FinDist.Charges.of_pure hps
    subst this
    simp only [List.mem_singleton] at hp
    subst hp
    exact hd

omit [DecidableEq ι] in
/-- The record of the humans of a gadget with a wait is well formed.

* `ι`: the type of the branches (implicit)
* `[Fintype ι]`: finitely many branches
* `s`: the specification

The result is `record.WF (world s).toEventGameForm GoalSet.toGoalFamily`. -/
theorem recordWF (s : TickGadget.Spec ι) :
    (record : HumanModel sig (GoalSet Gl Gl (St ι) ℝ) Gl (St ι) ℝ).WF (world s).toEventGameForm
      GoalSet.toGoalFamily where
  own_player := by intro i hi; cases i <;> simp_all [record, sig]
  relevant_nodup := by intro _; simp [record]
  relevant_believed := by
    intro _ i hi
    simp [record] at hi
    subst hi
    simp [believed, record, sig]
  joint_isPolicy := by
    refine ⟨fun e he => ?_, fun s p _ hg => ?_⟩
    · simp [believed, record, sig] at he
    · simp [believed, record, sig] at hg
  cond_isPolicy := by
    intro _ _ _ _ _ _ _
    refine ⟨fun e he => ?_, fun s p _ hg => ?_⟩
    · simp [believed, record, sig] at he
    · simp [believed, record, sig] at hg

omit [Fintype ι] [DecidableEq ι] in
/-- The goal sets of every mover of a gadget with a wait are well formed.

* `ι`: the type of the branches (implicit)
* `h`: the mover

The result is `(record.goals h).WF`. -/
theorem goals_wf (h : Mv) :
    ((record : HumanModel sig (GoalSet Gl Gl (St ι) ℝ) Gl (St ι) ℝ).goals h).WF where
  volume_pos := by intro _ _; simp [record, GoalSet.listed]
  aims_reach := by intro _ _ _ _; simp [record, GoalSet.listed]
  aims_waypoints := by intro _ _ _ hm; simp [record, GoalSet.listed] at hm

/-- A gadget with a wait meets the clauses of the Tick domain, for a specification that meets its
laws: every event takes 0 or 1 units of time.

* `ι`: the type of the branches (implicit)
* `[Fintype ι]`, `[DecidableEq ι]`: finitely many branches, with decidable equality
* `s`: the specification (implicit)
* `hs`: `s` meets the laws of a specification

The result is `IsTick` of the world model, the record, the robot, the humans, the start states
and the times of `sit s`. -/
theorem isTick {s : TickGadget.Spec ι} (hs : s.WF) :
    IsTick (sit s).W (sit s).H (sit s).r (sit s).humans (sit s).start (sit s).t (sit s).τ where
  gameWF := gameWF hs
  dataWF := ⟨recordWF s, fun h _ => goals_wf h⟩
  flat := by intro _ h hh g _; simp [sit, record, GoalSet.listed]
  unitWeights := by intro _ _ _; simp [sit, record]
  robot := by intro i; cases i <;> simp [sit, record]
  relevant_eq := by intro _; rfl
  listed := by intro h _; exact ⟨_, _, _, rfl⟩
  reach := by intro h _ g _; exact ⟨_, rfl⟩
  starts := ⟨fun _ _ _ => rfl, fun _ _ hw => by simp [sit, world] at hw⟩
  time := fun _ _ => ⟨fun _ => rfl, fun hw => by simp [sit, world] at hw⟩
  unit := by
    intro m hm _
    rcases isMove_cases hm with rfl | rfl | ⟨j, rfl⟩ | ⟨j, n, rfl⟩ | ⟨j, rfl | rfl⟩
    · simp [sit, time, mTop]
    · simp [sit, time, mWait]
    · simp [sit, time, mRoot]
    · simp [sit, time, mStep]
      omega
    · simp [sit, time, mGoal]
    · simp [sit, time, mDead]
  sub := fun _ _ hw => by simp [sit, world] at hw
  events := by
    refine ⟨fun m hm _ => ?_, fun _ _ hw => by simp [sit, world] at hw, fun x p hp => ?_⟩
    · rcases isMove_cases hm with rfl | rfl | ⟨j, rfl⟩ | ⟨j, n, rfl⟩ | ⟨j, rfl | rfl⟩ <;>
        simp [sit, time, etime, mTop, mWait, mRoot, mStep, mGoal, mDead]
    · cases x with
      | top =>
        have := FinDist.Charges.of_pure hp
        subst this
        simp [time, etime]
      | wait =>
        have := FinDist.Charges.of_pure hp
        subst this
        simp [time, etime]
      | root =>
        have := FinDist.Charges.of_pure hp
        subst this
        simp [time, etime]
      | node j n =>
        have := FinDist.Charges.of_pure hp
        subst this
        cases n with
        | zero => simp [time, etime]
        | succ n =>
          simp [time, etime]
          linarith
      | goal j => exact (not_charges_zero hp).elim
      | dead j => exact (not_charges_zero hp).elim

/-- The profile of a gadget with a wait is a policy.

* `ι`: the type of the branches (implicit)
* `[Fintype ι]`, `[DecidableEq ι]`: finitely many branches, with decidable equality
* `s`: the specification

The result is `(sit s).π.IsPolicy`. -/
theorem isPolicy (s : TickGadget.Spec ι) : (sit s).π.IsPolicy := by
  refine ⟨fun e b a _ => ?_, fun e b _ => ?_⟩
  · exact List.mem_singleton.2 rfl
  · exact FinDist.isProb_pure _

/-! ### The laws of the histories -/

omit [Fintype ι] [DecidableEq ι] in
/-- The policy of a gadget with a wait: the action `()` at every event.

* `ι`: the type of the branches (implicit)

The result is the state policy. -/
def pol : StatePolicy sig (St ι) ℝ := fun _ _ => FinDist.pure ()

omit [DecidableEq ι] in
/-- The expectation over the moves from `top`: `mTop`, surely.

* `ι`: the type of the branches (implicit)
* `[Fintype ι]`: finitely many branches
* `V`: the values (implicit)
* `[AddCommMonoid V]`, `[Module ℝ V]`: a module over ℝ
* `s`: the specification
* `F`: the function of the moves

The result is `((world s).moveLaw pol top).expect F = F mTop`. -/
theorem expect_moveLaw_top {V : Type} [AddCommMonoid V] [Module ℝ V] (s : TickGadget.Spec ι)
    (F : Move sig (St ι) → V) :
    ((world s).moveLaw pol St.top).expect F = F mTop := by
  simp only [EventGameForm.moveLaw, FinDist.expect_bind, FinDist.expect_map]
  simp only [world, pol, FinDist.expect_pure]
  rfl

omit [DecidableEq ι] in
/-- The expectation over the moves from `wait`: `mWait`, surely.

* `ι`: the type of the branches (implicit)
* `[Fintype ι]`: finitely many branches
* `V`: the values (implicit)
* `[AddCommMonoid V]`, `[Module ℝ V]`: a module over ℝ
* `s`: the specification
* `F`: the function of the moves

The result is `((world s).moveLaw pol wait).expect F = F mWait`. -/
theorem expect_moveLaw_wait {V : Type} [AddCommMonoid V] [Module ℝ V] (s : TickGadget.Spec ι)
    (F : Move sig (St ι) → V) :
    ((world s).moveLaw pol St.wait).expect F = F mWait := by
  simp only [EventGameForm.moveLaw, FinDist.expect_bind, FinDist.expect_map]
  simp only [world, pol, FinDist.expect_pure]
  rfl

omit [DecidableEq ι] in
/-- The expectation over the moves from `root`: the branch `j` with the probability `s.p j`.

* `ι`: the type of the branches (implicit)
* `[Fintype ι]`: finitely many branches
* `V`: the values (implicit)
* `[AddCommMonoid V]`, `[Module ℝ V]`: a module over ℝ
* `s`: the specification
* `F`: the function of the moves

The result is `((world s).moveLaw pol root).expect F = ∑ j, s.p j • F (mRoot j (s.k j))`. -/
theorem expect_moveLaw_root {V : Type} [AddCommMonoid V] [Module ℝ V] (s : TickGadget.Spec ι)
    (F : Move sig (St ι) → V) :
    ((world s).moveLaw pol St.root).expect F = ∑ j, s.p j • F (mRoot j (s.k j)) := by
  simp only [EventGameForm.moveLaw, FinDist.expect_bind, FinDist.expect_map]
  simp only [world, pol, FinDist.expect_pure]
  simp only [FinDist.expect, List.map_map, Function.comp_def]
  rw [Finset.sum_map_toList]
  rfl

omit [DecidableEq ι] in
/-- The expectation over the moves from `node j 0`: `mGoal j` with the probability `s.q j`,
`mDead j` with the probability `1 − s.q j`.

* `ι`: the type of the branches (implicit)
* `[Fintype ι]`: finitely many branches
* `V`: the values (implicit)
* `[AddCommMonoid V]`, `[Module ℝ V]`: a module over ℝ
* `s`: the specification
* `j`: the branch
* `F`: the function of the moves

The result is `((world s).moveLaw pol (node j 0)).expect F = s.q j • F (mGoal j) +
(1 − s.q j) • F (mDead j)`. -/
theorem expect_moveLaw_node_zero {V : Type} [AddCommMonoid V] [Module ℝ V]
    (s : TickGadget.Spec ι) (j : ι) (F : Move sig (St ι) → V) :
    ((world s).moveLaw pol (St.node j 0)).expect F =
      s.q j • F (mGoal j) + (1 - s.q j) • F (mDead j) := by
  simp only [EventGameForm.moveLaw, FinDist.expect_bind, FinDist.expect_map]
  simp only [world, pol, FinDist.expect_pure]
  simp [FinDist.expect, mGoal, mDead]

omit [DecidableEq ι] in
/-- The expectation over the moves from `node j (n + 1)`: `mStep j n`, surely.

* `ι`: the type of the branches (implicit)
* `[Fintype ι]`: finitely many branches
* `V`: the values (implicit)
* `[AddCommMonoid V]`, `[Module ℝ V]`: a module over ℝ
* `s`: the specification
* `j`: the branch
* `n`: the index of the landing state
* `F`: the function of the moves

The result is `((world s).moveLaw pol (node j (n + 1))).expect F = F (mStep j n)`. -/
theorem expect_moveLaw_node_succ {V : Type} [AddCommMonoid V] [Module ℝ V]
    (s : TickGadget.Spec ι) (j : ι) (n : ℕ) (F : Move sig (St ι) → V) :
    ((world s).moveLaw pol (St.node j (n + 1))).expect F = F (mStep j n) := by
  simp only [EventGameForm.moveLaw, FinDist.expect_bind, FinDist.expect_map]
  simp only [world, pol, FinDist.expect_pure]
  rfl

omit [DecidableEq ι] in
/-- The law of the histories from `goal j` is the empty history, for every fuel.

* `ι`: the type of the branches (implicit)
* `[Fintype ι]`: finitely many branches
* `s`: the specification
* `j`: the branch
* `f`: the fuel

The result is `(world s).pathLaw pol f (goal j) = FinDist.pure []`. -/
theorem pathLaw_goal (s : TickGadget.Spec ι) (j : ι) (f : ℕ) :
    (world s).pathLaw pol f (St.goal j) = FinDist.pure [] := by
  cases f <;> rfl

omit [DecidableEq ι] in
/-- The law of the histories from `dead j` is the empty history, for every fuel.

* `ι`: the type of the branches (implicit)
* `[Fintype ι]`: finitely many branches
* `s`: the specification
* `j`: the branch
* `f`: the fuel

The result is `(world s).pathLaw pol f (dead j) = FinDist.pure []`. -/
theorem pathLaw_dead (s : TickGadget.Spec ι) (j : ι) (f : ℕ) :
    (world s).pathLaw pol f (St.dead j) = FinDist.pure [] := by
  cases f <;> rfl

omit [DecidableEq ι] in
/-- The expectation over the histories from `node j n`, with any fuel of at least `n + 1`: the
chain and then the goal with the probability `s.q j`, the chain and then no goal with the
probability `1 − s.q j`.

* `ι`: the type of the branches (implicit)
* `[Fintype ι]`: finitely many branches
* `V`: the values (implicit)
* `[AddCommMonoid V]`, `[Module ℝ V]`: a module over ℝ
* `s`: the specification
* `j`: the branch
* `n`: the index of the state
* `c`: the fuel beyond `n + 1`
* `F`: the function of the histories

The result is `((world s).pathLaw pol (n + c + 1) (node j n)).expect F =
s.q j • F (chain j n ++ [mGoal j]) + (1 − s.q j) • F (chain j n ++ [mDead j])`. -/
theorem expect_pathLaw_node {V : Type} [AddCommMonoid V] [Module ℝ V] (s : TickGadget.Spec ι)
    (j : ι) (n c : ℕ) (F : List (Move sig (St ι)) → V) :
    ((world s).pathLaw pol (n + c + 1) (St.node j n)).expect F =
      s.q j • F (chain j n ++ [mGoal j]) + (1 - s.q j) • F (chain j n ++ [mDead j]) := by
  induction n generalizing F with
  | zero =>
    have ht : (world s).isTerminal (St.node j 0) = false := rfl
    rw [EventGameForm.pathLaw, ht]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [FinDist.expect_bind, expect_moveLaw_node_zero]
    simp [FinDist.expect_map, pathLaw_goal, pathLaw_dead, chain, mGoal, mDead]
  | succ n ih =>
    have ht : (world s).isTerminal (St.node j (n + 1)) = false := rfl
    rw [show n + 1 + c + 1 = (n + c + 1) + 1 by ring, EventGameForm.pathLaw, ht]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [FinDist.expect_bind, expect_moveLaw_node_succ, FinDist.expect_map]
    exact ih fun t => F (mStep j n :: t)

omit [DecidableEq ι] in
/-- The expectation over the histories from `root`.

* `ι`: the type of the branches (implicit)
* `[Fintype ι]`: finitely many branches
* `V`: the values (implicit)
* `[AddCommMonoid V]`, `[Module ℝ V]`: a module over ℝ
* `s`: the specification
* `F`: the function of the histories

The result is `((world s).pathLawFrom pol root).expect F = ∑ j, s.p j • (s.q j • F (mRoot j
(s.k j) :: (chain j (s.k j) ++ [mGoal j])) + (1 − s.q j) • F (mRoot j (s.k j) :: (chain j (s.k j)
++ [mDead j])))`. -/
theorem expect_pathLaw_root {V : Type} [AddCommMonoid V] [Module ℝ V] (s : TickGadget.Spec ι)
    (F : List (Move sig (St ι)) → V) :
    ((world s).pathLawFrom pol St.root).expect F =
      ∑ j, s.p j • (s.q j • F (mRoot j (s.k j) :: (chain j (s.k j) ++ [mGoal j])) +
        (1 - s.q j) • F (mRoot j (s.k j) :: (chain j (s.k j) ++ [mDead j]))) := by
  have hr : (world s).rank St.root = ((univ : Finset ι).sup s.k + 1) + 1 := rfl
  have ht : (world s).isTerminal St.root = false := rfl
  rw [EventGameForm.pathLawFrom, hr, EventGameForm.pathLaw, ht]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [FinDist.expect_bind, expect_moveLaw_root]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [FinDist.expect_map]
  have hk : (univ : Finset ι).sup s.k + 1 = s.k j + ((univ : Finset ι).sup s.k - s.k j) + 1 := by
    have := Finset.le_sup (f := s.k) (mem_univ j)
    omega
  rw [hk]
  exact congrArg _ (expect_pathLaw_node s j (s.k j) _ fun t => F (mRoot j (s.k j) :: t))

omit [DecidableEq ι] in
/-- The expectation over the histories from `wait`: the move `mWait` and then a history from
`root`.

* `ι`: the type of the branches (implicit)
* `[Fintype ι]`: finitely many branches
* `V`: the values (implicit)
* `[AddCommMonoid V]`, `[Module ℝ V]`: a module over ℝ
* `s`: the specification
* `F`: the function of the histories

The result is `((world s).pathLawFrom pol wait).expect F =
((world s).pathLawFrom pol root).expect fun t => F (mWait :: t)`. -/
theorem expect_pathLaw_wait {V : Type} [AddCommMonoid V] [Module ℝ V] (s : TickGadget.Spec ι)
    (F : List (Move sig (St ι)) → V) :
    ((world s).pathLawFrom pol St.wait).expect F =
      ((world s).pathLawFrom pol St.root).expect fun t => F (mWait :: t) := by
  have hr : (world s).rank St.wait = ((univ : Finset ι).sup s.k + 2) + 1 := rfl
  have ht : (world s).isTerminal St.wait = false := rfl
  rw [EventGameForm.pathLawFrom, hr, EventGameForm.pathLaw, ht]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [FinDist.expect_bind, expect_moveLaw_wait, FinDist.expect_map]
  rfl

omit [DecidableEq ι] in
/-- The expectation over the histories from `top`: the moves `mTop` and `mWait` and then a
history from `root`.

* `ι`: the type of the branches (implicit)
* `[Fintype ι]`: finitely many branches
* `V`: the values (implicit)
* `[AddCommMonoid V]`, `[Module ℝ V]`: a module over ℝ
* `s`: the specification
* `F`: the function of the histories

The result is `((world s).pathLawFrom pol top).expect F =
((world s).pathLawFrom pol root).expect fun t => F (mTop :: mWait :: t)`. -/
theorem expect_pathLaw_top {V : Type} [AddCommMonoid V] [Module ℝ V] (s : TickGadget.Spec ι)
    (F : List (Move sig (St ι)) → V) :
    ((world s).pathLawFrom pol St.top).expect F =
      ((world s).pathLawFrom pol St.root).expect fun t => F (mTop :: mWait :: t) := by
  have hr : (world s).rank St.top = (((univ : Finset ι).sup s.k + 2) + 1) + 1 := rfl
  have ht : (world s).isTerminal St.top = false := rfl
  have ht' : (world s).isTerminal St.wait = false := rfl
  rw [EventGameForm.pathLawFrom, hr, EventGameForm.pathLaw, ht]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [FinDist.expect_bind, expect_moveLaw_top, FinDist.expect_map]
  simp only [mTop]
  rw [EventGameForm.pathLaw, ht']
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [FinDist.expect_bind, expect_moveLaw_wait, FinDist.expect_map]
  rfl

/-! ### The values of the gadget -/

/-- The law of the histories in a gadget with a wait is that of `pol`, for every mover and goal.

* `ι`: the type of the branches (implicit)
* `[Fintype ι]`, `[DecidableEq ι]`: finitely many branches, with decidable equality
* `s`: the specification
* `h`: the mover
* `g`: the goal
* `x`: the state

The result is `(sit s).law h g x = (world s).pathLawFrom pol x`. -/
theorem law_eq (s : TickGadget.Spec ι) (h : Mv) (g : Gl) (x : St ι) :
    (sit s).law h g x = (world s).pathLawFrom pol x := rfl

/-- The goals of the situation are those of `target`.

* `ι`: the type of the branches (implicit)
* `[Fintype ι]`, `[DecidableEq ι]`: finitely many branches, with decidable equality
* `s`: the specification
* `h`: the mover
* `g`: the goal

The result is `(sit s).target h g = target g`. -/
theorem target_eq (s : TickGadget.Spec ι) (h : Mv) (g : Gl) : (sit s).target h g = target g :=
  rfl

omit [Fintype ι] [DecidableEq ι] in
/-- Along the chain of the branch `j` and then a state `y`, the first state in `main` is `y` if
it is in `main`, and there is none otherwise.

* `ι`: the type of the branches (implicit)
* `j`: the branch
* `n`: the length of the chain
* `y`: the last state

The result is `((chain j n).map Move.dst ++ [y]).find? (target main) = if target main y then
some y else none`. -/
theorem find_chain (j : ι) (n : ℕ) (y : St ι) :
    ((chain j n).map Move.dst ++ [y]).find? (target Gl.main) =
      if target Gl.main y then some y else none := by
  induction n with
  | zero => by_cases hy : target Gl.main y <;> simp [chain, hy]
  | succ n ih => simpa [chain, mStep, target] using ih

omit [DecidableEq ι] in
/-- The start states along a history of a gadget with a wait: the landing states of all the
moves, every move ending an event.

* `ι`: the type of the branches (implicit)
* `[Fintype ι]`: finitely many branches
* `s`: the specification
* `x`: the first state
* `hist`: the history

The result is `(world s).startSeq x hist = x :: hist.map Move.dst`. -/
theorem startSeq_eq (s : TickGadget.Spec ι) (x : St ι) (hist : List (Move sig (St ι))) :
    (world s).startSeq x hist = x :: hist.map Move.dst := by
  simp [EventGameForm.startSeq, world]

/-- **The law of the hitting time of `main` at `root`**: the branch `j` hits it at the time
`s.k j` with the probability `s.p j s.q j`, and misses it with the probability
`s.p j (1 − s.q j)`; the law of the gadget with chains at its `root` (`TickGadget.hitTimeLaw_root`).

* `ι`: the type of the branches (implicit)
* `[Fintype ι]`, `[DecidableEq ι]`: finitely many branches, with decidable equality
* `s`: the specification
* `h`: the mover

The result is the law, as a measure on `Option ℤ`. -/
theorem hitTimeLaw_root (s : TickGadget.Spec ι) (h : Mv) :
    ((sit s).hitTimeLaw h Gl.main St.root).toFinsupp =
      ∑ j, (Finsupp.single (some (s.k j : ℤ)) (s.p j * s.q j) +
        Finsupp.single none (s.p j * (1 - s.q j))) := by
  rw [TickSit.hitTimeLaw, target_eq, FinDist.toFinsupp, FinDist.expect_map, law_eq,
    expect_pathLaw_root]
  refine Finset.sum_congr rfl fun j _ => ?_
  have e1 : (world s).hitTime (time s) (target Gl.main) St.root
      (mRoot j (s.k j) :: (chain j (s.k j) ++ [mGoal j])) = some (s.k j : ℤ) := by
    rw [EventGameForm.hitTime, startSeq_eq, List.map_cons, List.map_append, List.map_cons,
      List.map_nil, List.find?_cons_of_neg (by simp [target]),
      List.find?_cons_of_neg (by simp [mRoot, target]), find_chain]
    simp [mGoal, target, time]
  have e2 : (world s).hitTime (time s) (target Gl.main) St.root
      (mRoot j (s.k j) :: (chain j (s.k j) ++ [mDead j])) = none := by
    rw [EventGameForm.hitTime, startSeq_eq, List.map_cons, List.map_append, List.map_cons,
      List.map_nil, List.find?_cons_of_neg (by simp [target]),
      List.find?_cons_of_neg (by simp [mRoot, target]), find_chain]
    simp [mDead, target]
  simp only [e1, e2, smul_add, Finsupp.smul_single, smul_eq_mul, mul_one]

/-- **The law of the hitting time of `main` at `top`**: the branch `j` hits it at the time
`s.k j + 1` with the probability `s.p j s.q j`, and misses it with the probability
`s.p j (1 − s.q j)`; the law at `root`, one unit later.

* `ι`: the type of the branches (implicit)
* `[Fintype ι]`, `[DecidableEq ι]`: finitely many branches, with decidable equality
* `s`: the specification
* `h`: the mover

The result is the law, as a measure on `Option ℤ`. -/
theorem hitTimeLaw_top (s : TickGadget.Spec ι) (h : Mv) :
    ((sit s).hitTimeLaw h Gl.main St.top).toFinsupp =
      ∑ j, (Finsupp.single (some ((s.k j : ℤ) + 1)) (s.p j * s.q j) +
        Finsupp.single none (s.p j * (1 - s.q j))) := by
  rw [TickSit.hitTimeLaw, target_eq, FinDist.toFinsupp, FinDist.expect_map, law_eq,
    expect_pathLaw_top, expect_pathLaw_root]
  refine Finset.sum_congr rfl fun j _ => ?_
  have e1 : (world s).hitTime (time s) (target Gl.main) St.top
      (mTop :: mWait :: mRoot j (s.k j) :: (chain j (s.k j) ++ [mGoal j])) =
        some ((s.k j : ℤ) + 1) := by
    rw [EventGameForm.hitTime, startSeq_eq, List.map_cons, List.map_cons, List.map_cons,
      List.map_append, List.map_cons, List.map_nil, List.find?_cons_of_neg (by simp [target]),
      List.find?_cons_of_neg (by simp [mTop, target]),
      List.find?_cons_of_neg (by simp [mWait, target]),
      List.find?_cons_of_neg (by simp [mRoot, target]), find_chain]
    simp [mGoal, target, time, add_comm]
  have e2 : (world s).hitTime (time s) (target Gl.main) St.top
      (mTop :: mWait :: mRoot j (s.k j) :: (chain j (s.k j) ++ [mDead j])) = none := by
    rw [EventGameForm.hitTime, startSeq_eq, List.map_cons, List.map_cons, List.map_cons,
      List.map_append, List.map_cons, List.map_nil, List.find?_cons_of_neg (by simp [target]),
      List.find?_cons_of_neg (by simp [mTop, target]),
      List.find?_cons_of_neg (by simp [mWait, target]),
      List.find?_cons_of_neg (by simp [mRoot, target]), find_chain]
    simp [mDead, target]
  simp only [e1, e2, smul_add, Finsupp.smul_single, smul_eq_mul, mul_one]

/-- **Every event of a gadget with a wait ends at a start state**.

* `ι`: the type of the branches (implicit)
* `[Fintype ι]`, `[DecidableEq ι]`: finitely many branches, with decidable equality
* `s`: the specification

The result is `(sit s).EventsEndAtStart`. -/
theorem sit_eventsEndAtStart (s : TickGadget.Spec ι) : (sit s).EventsEndAtStart := by
  intro h g x _ hist _ hsub
  cases hist with
  | nil => rfl
  | cons m t => exact absurd (hsub m List.mem_cons_self) (by simp [sit, world])

/-- **The law of the next start state at `top`**: `wait`, surely.

* `ι`: the type of the branches (implicit)
* `[Fintype ι]`, `[DecidableEq ι]`: finitely many branches, with decidable equality
* `s`: the specification (implicit)
* `hs`: `s` meets the laws of a specification
* `h`: the mover
* `g`: the goal

The result is `((sit s).nextLaw h g top).toFinsupp = δ_wait`. -/
theorem nextLaw_top {s : TickGadget.Spec ι} (hs : s.WF) (h : Mv) (g : Gl) :
    ((sit s).nextLaw h g St.top).toFinsupp = Finsupp.single St.wait 1 := by
  rw [← TickSit.nextLawEnd_toFinsupp _ h g _ (sit_eventsEndAtStart s h g St.top rfl),
    TickSit.nextLawEnd, FinDist.toFinsupp, FinDist.expect_map, law_eq, expect_pathLaw_top,
    expect_pathLaw_root]
  simp only [EventGameForm.eventEnd, mTop, List.find?, sit, world]
  simp only [Option.map_some, Option.getD_some]
  simp only [← add_smul, add_sub_cancel, one_smul]
  rw [← Finset.sum_smul, hs.p_sum, one_smul]

/-- **The law of the next start state at `wait`**: `root`, surely.

* `ι`: the type of the branches (implicit)
* `[Fintype ι]`, `[DecidableEq ι]`: finitely many branches, with decidable equality
* `s`: the specification (implicit)
* `hs`: `s` meets the laws of a specification
* `h`: the mover
* `g`: the goal

The result is `((sit s).nextLaw h g wait).toFinsupp = δ_root`. -/
theorem nextLaw_wait {s : TickGadget.Spec ι} (hs : s.WF) (h : Mv) (g : Gl) :
    ((sit s).nextLaw h g St.wait).toFinsupp = Finsupp.single St.root 1 := by
  rw [← TickSit.nextLawEnd_toFinsupp _ h g _ (sit_eventsEndAtStart s h g St.wait rfl),
    TickSit.nextLawEnd, FinDist.toFinsupp, FinDist.expect_map, law_eq, expect_pathLaw_wait,
    expect_pathLaw_root]
  simp only [EventGameForm.eventEnd, mWait, List.find?, sit, world]
  simp only [Option.map_some, Option.getD_some]
  simp only [← add_smul, add_sub_cancel, one_smul]
  rw [← Finset.sum_smul, hs.p_sum, one_smul]

/-- **The event at `top` has the duration 0**.

* `ι`: the type of the branches (implicit)
* `[Fintype ι]`, `[DecidableEq ι]`: finitely many branches, with decidable equality
* `s`: the specification

The result is `(sit s).EventDuration top 0`. -/
theorem eventDuration_top (s : TickGadget.Spec ι) : (sit s).EventDuration St.top 0 := by
  intro p hp
  have := FinDist.Charges.of_pure hp
  subst this
  simp [time, etime]

/-- **The event at `wait` has the duration 1**.

* `ι`: the type of the branches (implicit)
* `[Fintype ι]`, `[DecidableEq ι]`: finitely many branches, with decidable equality
* `s`: the specification

The result is `(sit s).EventDuration wait 1`. -/
theorem eventDuration_wait (s : TickGadget.Spec ι) : (sit s).EventDuration St.wait 1 := by
  intro p hp
  have := FinDist.Charges.of_pure hp
  subst this
  simp [time, etime]

/-- **`main` is a goal of the counted human `human`**.

* `ι`: the type of the branches (implicit)
* `[Fintype ι]`, `[DecidableEq ι]`: finitely many branches, with decidable equality
* `s`: the specification

The result is `(sit s).IsGoal human main`. -/
theorem isGoal (s : TickGadget.Spec ι) : (sit s).IsGoal Mv.human Gl.main :=
  ⟨List.mem_singleton.2 rfl, List.mem_cons_self⟩

/-- The capability of the record of a gadget with a wait is the goal-attainment capability under
`pol`.

* `ι`: the type of the branches (implicit)
* `[Fintype ι]`, `[DecidableEq ι]`: finitely many branches, with decidable equality
* `s`: the specification
* `w`: the weights of the moves
* `h`: the mover
* `cont`: the continuation values
* `g`: the goal
* `x`: the state

The result is the equality of `(sit s).H.cap` with `gac` of `target g` under `pol`. -/
theorem cap_eq (s : TickGadget.Spec ι) (w : Move sig (St ι) → ℝ) (h : Mv) (cont : St ι → ℕ → ℝ)
    (g : Gl) (x : St ι) :
    (sit s).H.cap (sit s).W.toEventGameForm w (sit s).π h cont g x =
      (world s).gac w pol (target g) (fun y => cont y 0) x := rfl

omit [DecidableEq ι] in
/-- The policy `pol` plays on the menu.

* `ι`: the type of the branches (implicit)
* `[Fintype ι]`: finitely many branches
* `s`: the specification

The result is `pol.OnMenu (world s).toEventGameForm`. -/
theorem pol_onMenu (s : TickGadget.Spec ι) :
    (pol : StatePolicy sig (St ι) ℝ).OnMenu (world s).toEventGameForm :=
  fun _ _ _ _ => List.mem_singleton.2 rfl

/-- **Weak coverage in a gadget with a wait**: the goal `later` has the capability 1 with the
weight 1 at every state: at `top` it is reached by the first event, elsewhere it holds.

* `ι`: the type of the branches (implicit)
* `[Fintype ι]`, `[DecidableEq ι]`: finitely many branches, with decidable equality
* `s`: the specification

The result is `WeakCoverage` of `sit s` at its start states. -/
theorem weakCoverage (s : TickGadget.Spec ι) :
    WeakCoverage (sit s).W (sit s).H (sit s).π (sit s).humans (sit s).start := by
  intro h _ x _
  refine ⟨Gl.later, List.mem_cons_of_mem _ List.mem_cons_self, ?_⟩
  rw [cap_eq, EventGameForm.gac]
  cases x with
  | top =>
    simp only [target, Bool.false_eq_true, ↓reduceIte]
    rw [EventGameForm.gacBelow_eq _ (rankLaw s) _ pol (pol_onMenu s), EventGameForm.moveLawAt,
      FinDist.expect_reweight, expect_moveLaw_top]
    have hT : (world s).isTerminal St.top = false := rfl
    have hH : (world s).hit (target Gl.later) mTop = true := rfl
    simp only [hT, hH, Bool.false_eq_true, ↓reduceIte, smul_eq_mul, mul_one]
    norm_num
  | wait => simp [target]
  | root => simp [target]
  | node j n => simp [target]
  | goal j => simp [target]
  | dead j => simp [target]

/-- **A gadget with a wait is a member of the Tick domain**, for a specification that meets its
laws.

* `ι`: the type of the branches (implicit)
* `[Fintype ι]`, `[DecidableEq ι]`: finitely many branches, with decidable equality
* `s`: the specification (implicit)
* `hs`: `s` meets the laws of a specification

The result is `(sit s).Adm`. -/
theorem sit_adm {s : TickGadget.Spec ι} (hs : s.WF) : (sit s).Adm :=
  ⟨isTick hs, isPolicy s, weakCoverage s⟩

end TickWaitGadget

end SafeAgents
