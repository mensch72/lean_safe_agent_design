import SafeAgents.Power.Axioms.SMGadgets

/-!
# The realisation gadgets on the Tick domain

The situations of the Tick domain that `tickFirstTheoremGACEnd` realises its values in: one family
of gadgets with chains (`TickGadget.sit`), members of the Tick domain (`TickGadget.sit_adm`).  A
gadget is given by its specification `s : TickGadget.Spec ι`: at the start state `root` an event
of the duration 0 ends at the start state `node j (s.k j)` with the probability `s.p j`, for `j`
in a finite type `ι`; at `node j (n + 1)` an event of the duration 1 ends at `node j n`; at
`node j 0` an event of the duration 0 ends at the terminal start state `goal j` with the
probability `s.q j` and at the terminal start state `dead j` with the probability `1 − s.q j`.
So from `node j n` the goal is hit at the time `n` with the probability `s.q j`.  On the Tick
domain every event takes 0 or 1 units of time, so a hit at the time `n` needs a chain of `n`
events.  The movers, the goals `main` and `later` and the signature are those of the SemiMarkov
gadgets (`SafeAgents/Power/Axioms/SMGadgets.lean`); every move ends an event, so every event ends
at a start state (`TickGadget.sit_eventsEndAtStart`).

The values: the law of the hitting time of `main` at each state (`hitTimeLaw_root`,
`hitTimeLaw_node`, `hitTimeLaw_goal`, `hitTimeLaw_dead`), the law of a value at the end of the
event at `root`, `node j 0` and `node j (n + 1)` (`valueLaw_root`, `valueLaw_node_zero`,
`valueLaw_node_succ`), the durations (`eventDuration_root`, `eventDuration_node_zero`,
`eventDuration_node_succ`), and the capability with the weight 1 at `dead j` (`cap_dead`).
-/

namespace SafeAgents

namespace TickGadget

open Finset SMGadget

/-! ### The specification and the states -/

/-- **the specification of a gadget with chains**, with the branches in `ι`: for each branch its
probability, the length of its chain and the probability of the goal at its end.

* `ι`: the type of the branches

The result is the type of such specifications; its fields are below. -/
structure Spec (ι : Type) where
  /-- the probability of the branch `j` -/
  p : ι → ℝ
  /-- the length of the chain of the branch `j`: the time of its hit -/
  k : ι → ℕ
  /-- the probability that the branch `j` ends in the goal -/
  q : ι → ℝ

/-- **the laws of a specification**: the probabilities of the branches form a probability, and
the probabilities of the goal lie in `[0, 1]`.

* `ι`: the type of the branches (implicit)
* `[Fintype ι]`: there are finitely many branches
* `s`: the specification

The result is the conjunction of the fields below. -/
structure Spec.WF {ι : Type} [Fintype ι] (s : Spec ι) : Prop where
  /-- the probabilities of the branches are not negative -/
  p_nonneg : ∀ j, 0 ≤ s.p j
  /-- they sum to 1 -/
  p_sum : ∑ j, s.p j = 1
  /-- the probabilities of the goal are not negative -/
  q_nonneg : ∀ j, 0 ≤ s.q j
  /-- they are at most 1 -/
  q_le_one : ∀ j, s.q j ≤ 1

/-- **The states of a gadget with chains**.

* `ι`: the type of the branches

The result is the type of the states; its constructors are below. -/
inductive St (ι : Type) : Type
  /-- the state where the first event starts -/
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

/-- **the time at the states** of a gadget, an integer: 0 at `root`, `s.k j − n` at `node j n`,
and `s.k j` at `goal j` and `dead j`.

* `ι`: the type of the branches (implicit)
* `s`: the specification
* `x`: the state (the argument of the function)

The result is the time at `x`. -/
def Spec.time (s : Spec ι) : St ι → ℤ
  | .root => 0
  | .node j n => (s.k j : ℤ) - n
  | .goal j => s.k j
  | .dead j => s.k j

/-- **the event times** of a gadget: 0 at `root`, `s.k j` at `node j 0`, `s.k j − n` at
`node j (n + 1)`, and `s.k j` at `goal j` and `dead j`.

* `ι`: the type of the branches (implicit)
* `s`: the specification
* `x`: the state (the argument of the function)

The result is the event time at `x`. -/
def Spec.etime (s : Spec ι) : St ι → ℤ
  | .root => 0
  | .node j 0 => s.k j
  | .node j (n + 1) => (s.k j : ℤ) - n
  | .goal j => s.k j
  | .dead j => s.k j

/-- **The goals of a gadget as predicates**: `main` is the set of the states `goal j`, `later`
every state but `root`.

* `ι`: the type of the branches (implicit)
* `a`: the goal (the first argument)
* `x`: the state (the second argument)

The result is whether `x` lies in `a`. -/
def target : Gl → St ι → Bool
  | .main, .goal _ => true
  | .main, _ => false
  | .later, .root => false
  | .later, _ => true

variable [Fintype ι]

/-- **The world model of a gadget with chains**: at `root` the event `()` starts surely and lands
at `node j (s.k j)` with the probability `s.p j`; at `node j 0` it lands at `goal j` with the
probability `s.q j` and at `dead j` with the probability `1 − s.q j`; at `node j (n + 1)` it lands
at `node j n`; a move waits the difference of the times of its ends; every move ends an event;
the ranks are `sup k + 2` at `root`, `n + 1` at `node j n` and 0 elsewhere.

* `ι`: the type of the branches (implicit)
* `[Fintype ι]`: finitely many branches
* `s`: the specification

The result is the world model over ℝ. -/
noncomputable def world (s : Spec ι) : WorldModel sig (St ι) ℝ where
  info := fun _ _ => ()
  pre := fun
    | .root => FinDist.pure ((), St.root)
    | .node j n => FinDist.pure ((), St.node j n)
    | _ => FinDist.zero
  land := fun _ y _ => match y with
    | .root => ⟨(univ : Finset ι).toList.map fun j => (St.node j (s.k j), s.p j)⟩
    | .node j 0 => ⟨[(St.goal j, s.q j), (St.dead j, 1 - s.q j)]⟩
    | .node j (n + 1) => FinDist.pure (St.node j n)
    | _ => FinDist.zero
  hold := fun m => WaitLaw.fixed ((s.time m.dst : ℝ) - (s.time m.src : ℝ))
  wp := fun _ _ => true
  rank := fun
    | .root => (univ : Finset ι).sup s.k + 2
    | .node _ n => n + 1
    | _ => 0
  importance := FinDist.zero

/-- **The record of the humans of a gadget with chains**: as in the SemiMarkov gadgets, the robot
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

/-- **The gadget with chains as a situation of the Tick domain**: the world model `world s`, the
record `record`, the robot `robot`, the human `human`; every state is a start state; the times
`s.time` and `s.etime`; the profile plays `()`.

* `ι`: the type of the branches (implicit)
* `[Fintype ι]`, `[DecidableEq ι]`: finitely many branches, with decidable equality
* `s`: the specification

The result is the situation over ℝ. -/
@[reducible] noncomputable def sit (s : Spec ι) : TickSit ℝ where
  S := sig
  X := St ι
  Γ := Gl
  decX := inferInstance
  W := world s
  H := record
  r := Mv.robot
  humans := [Mv.human]
  start := fun _ => true
  t := s.time
  τ := s.etime
  π := fun _ _ => FinDist.pure ()

/-! ### The moves -/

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
/-- Every move of a gadget with chains is one of `mRoot j (s.k j)`, `mStep j n`, `mGoal j` and
`mDead j`.

* `ι`: the type of the branches (implicit)
* `[Fintype ι]`: finitely many branches
* `s`: the specification (implicit)
* `m`: the move (implicit)
* `hm`: `m` is a move of `world s`

The result is the disjunction of the four forms. -/
theorem isMove_cases {s : Spec ι} {m : Move sig (St ι)} (hm : (world s).IsMove m) :
    (∃ j, m = mRoot j (s.k j)) ∨ (∃ j n, m = mStep j n) ∨ ∃ j, m = mGoal j ∨ m = mDead j := by
  obtain ⟨src, e, y, a, dst⟩ := m
  obtain ⟨hpre, -, hland⟩ := hm
  cases e
  cases a
  cases src with
  | root =>
    have hy : y = St.root := congrArg Prod.snd (FinDist.Charges.of_pure hpre)
    subst hy
    obtain ⟨w, hw, -⟩ := hland
    simp only [world, List.mem_map, Prod.mk.injEq] at hw
    obtain ⟨j, -, rfl, -⟩ := hw
    exact Or.inl ⟨j, rfl⟩
  | node j n =>
    have hy : y = St.node j n := congrArg Prod.snd (FinDist.Charges.of_pure hpre)
    subst hy
    cases n with
    | zero =>
      obtain ⟨w, hw, -⟩ := hland
      simp only [world, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hw
      rcases hw with ⟨rfl, -⟩ | ⟨rfl, -⟩
      · exact Or.inr (Or.inr ⟨j, Or.inl rfl⟩)
      · exact Or.inr (Or.inr ⟨j, Or.inr rfl⟩)
    | succ n =>
      have hd : dst = St.node j n := FinDist.Charges.of_pure hland
      subst hd
      exact Or.inr (Or.inl ⟨j, n, rfl⟩)
  | goal j => exact (not_charges_zero hpre).elim
  | dead j => exact (not_charges_zero hpre).elim

/-! ### The laws of the gadget -/

omit [DecidableEq ι] in
/-- Every move of a gadget with chains lowers the rank.

* `ι`: the type of the branches (implicit)
* `[Fintype ι]`: finitely many branches
* `s`: the specification

The result is `(world s).toEventGameForm.RankLaw`. -/
theorem rankLaw (s : Spec ι) : (world s).toEventGameForm.RankLaw := by
  intro m hm
  rcases isMove_cases hm with ⟨j, rfl⟩ | ⟨j, n, rfl⟩ | ⟨j, rfl | rfl⟩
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
theorem land_root_isProb {s : Spec ι} (hs : s.WF) (a : Unit) :
    ((world s).land () St.root a).IsProb := by
  refine ⟨fun p hp => ?_, ?_⟩
  · simp only [world, List.mem_map] at hp
    obtain ⟨j, -, rfl⟩ := hp
    exact hs.p_nonneg j
  · simp only [world, FinDist.mass, List.map_map, Function.comp_def]
    rw [Finset.sum_map_toList]
    exact hs.p_sum

omit [DecidableEq ι] in
/-- The event game form of a gadget with chains is well formed, for a specification that meets
its laws.

* `ι`: the type of the branches (implicit)
* `[Fintype ι]`: finitely many branches
* `s`: the specification (implicit)
* `hs`: `s` meets the laws of a specification

The result is `(world s).toEventGameForm.WF`. -/
theorem gameWF {s : Spec ι} (hs : s.WF) : (world s).toEventGameForm.WF where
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
    have hd : 0 ≤ (s.time m.dst : ℝ) - (s.time m.src : ℝ) := by
      rcases isMove_cases hm with ⟨j, rfl⟩ | ⟨j, n, rfl⟩ | ⟨j, rfl | rfl⟩ <;>
        simp [Spec.time, mRoot, mStep, mGoal, mDead]
    refine ⟨FinDist.isProb_pure _, fun ps hps p hp => ?_⟩
    have := FinDist.Charges.of_pure hps
    subst this
    simp only [List.mem_singleton] at hp
    subst hp
    exact hd

omit [DecidableEq ι] in
/-- The record of the humans of a gadget with chains is well formed.

* `ι`: the type of the branches (implicit)
* `[Fintype ι]`: finitely many branches
* `s`: the specification

The result is `record.WF (world s).toEventGameForm GoalSet.toGoalFamily`. -/
theorem recordWF (s : Spec ι) :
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
/-- The goal sets of every mover of a gadget with chains are well formed.

* `ι`: the type of the branches (implicit)
* `h`: the mover

The result is `(record.goals h).WF`. -/
theorem goals_wf (h : Mv) :
    ((record : HumanModel sig (GoalSet Gl Gl (St ι) ℝ) Gl (St ι) ℝ).goals h).WF where
  volume_pos := by intro _ _; simp [record, GoalSet.listed]
  aims_reach := by intro _ _ _ _; simp [record, GoalSet.listed]
  aims_waypoints := by intro _ _ _ hm; simp [record, GoalSet.listed] at hm

/-- A gadget with chains meets the clauses of the Tick domain, for a specification that meets its
laws: every event takes 0 or 1 units of time.

* `ι`: the type of the branches (implicit)
* `[Fintype ι]`, `[DecidableEq ι]`: finitely many branches, with decidable equality
* `s`: the specification (implicit)
* `hs`: `s` meets the laws of a specification

The result is `IsTick` of the world model, the record, the robot, the humans, the start states
and the times of `sit s`. -/
theorem isTick {s : Spec ι} (hs : s.WF) :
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
    rcases isMove_cases hm with ⟨j, rfl⟩ | ⟨j, n, rfl⟩ | ⟨j, rfl | rfl⟩
    · simp [sit, Spec.time, mRoot]
    · simp [sit, Spec.time, mStep]
      omega
    · simp [sit, Spec.time, mGoal]
    · simp [sit, Spec.time, mDead]
  sub := fun _ _ hw => by simp [sit, world] at hw
  events := by
    refine ⟨fun m hm _ => ?_, fun _ _ hw => by simp [sit, world] at hw, fun x p hp => ?_⟩
    · rcases isMove_cases hm with ⟨j, rfl⟩ | ⟨j, n, rfl⟩ | ⟨j, rfl | rfl⟩ <;>
        simp [sit, Spec.time, Spec.etime, mRoot, mStep, mGoal, mDead]
    · cases x with
      | root =>
        have := FinDist.Charges.of_pure hp
        subst this
        simp [Spec.time, Spec.etime]
      | node j n =>
        have := FinDist.Charges.of_pure hp
        subst this
        cases n with
        | zero => simp [Spec.time, Spec.etime]
        | succ n =>
          simp [Spec.time, Spec.etime]
          linarith
      | goal j => exact (not_charges_zero hp).elim
      | dead j => exact (not_charges_zero hp).elim

/-- The profile of a gadget with chains is a policy.

* `ι`: the type of the branches (implicit)
* `[Fintype ι]`, `[DecidableEq ι]`: finitely many branches, with decidable equality
* `s`: the specification

The result is `(sit s).π.IsPolicy`. -/
theorem isPolicy (s : Spec ι) : (sit s).π.IsPolicy := by
  refine ⟨fun e b a _ => ?_, fun e b _ => ?_⟩
  · exact List.mem_singleton.2 rfl
  · exact FinDist.isProb_pure _

/-! ### The laws of the histories -/

omit [Fintype ι] [DecidableEq ι] in
/-- The policy of a gadget with chains: the action `()` at every event.

* `ι`: the type of the branches (implicit)

The result is the state policy. -/
def pol : StatePolicy sig (St ι) ℝ := fun _ _ => FinDist.pure ()

/-- The policy aimed at any goal of any mover in a gadget with chains is `pol`.

* `ι`: the type of the branches (implicit)
* `[Fintype ι]`, `[DecidableEq ι]`: finitely many branches, with decidable equality
* `s`: the specification
* `h`: the mover
* `g`: the goal

The result is `(sit s).H.aimed (sit s).W.toEventGameForm (sit s).π h g = pol`. -/
theorem aimed_eq (s : Spec ι) (h : Mv) (g : Gl) :
    (sit s).H.aimed (sit s).W.toEventGameForm (sit s).π h g = pol := rfl

omit [DecidableEq ι] in
/-- The expectation over the moves from `root`: the branch `j` with the probability `s.p j`.

* `ι`: the type of the branches (implicit)
* `[Fintype ι]`: finitely many branches
* `V`: the values (implicit)
* `[AddCommMonoid V]`, `[Module ℝ V]`: a module over ℝ
* `s`: the specification
* `F`: the function of the moves

The result is `((world s).moveLaw pol root).expect F = ∑ j, s.p j • F (mRoot j (s.k j))`. -/
theorem expect_moveLaw_root {V : Type} [AddCommMonoid V] [Module ℝ V] (s : Spec ι)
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
theorem expect_moveLaw_node_zero {V : Type} [AddCommMonoid V] [Module ℝ V] (s : Spec ι) (j : ι)
    (F : Move sig (St ι) → V) :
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
theorem expect_moveLaw_node_succ {V : Type} [AddCommMonoid V] [Module ℝ V] (s : Spec ι) (j : ι)
    (n : ℕ) (F : Move sig (St ι) → V) :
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
theorem pathLaw_goal (s : Spec ι) (j : ι) (f : ℕ) :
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
theorem pathLaw_dead (s : Spec ι) (j : ι) (f : ℕ) :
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
theorem expect_pathLaw_node {V : Type} [AddCommMonoid V] [Module ℝ V] (s : Spec ι) (j : ι)
    (n c : ℕ) (F : List (Move sig (St ι)) → V) :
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
theorem expect_pathLaw_root {V : Type} [AddCommMonoid V] [Module ℝ V] (s : Spec ι)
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
/-- The expectation over the histories from `node j n`, with the fuel of its rank.

* `ι`: the type of the branches (implicit)
* `[Fintype ι]`: finitely many branches
* `V`: the values (implicit)
* `[AddCommMonoid V]`, `[Module ℝ V]`: a module over ℝ
* `s`: the specification
* `j`: the branch
* `n`: the index of the state
* `F`: the function of the histories

The result is `((world s).pathLawFrom pol (node j n)).expect F = s.q j • F (chain j n ++
[mGoal j]) + (1 − s.q j) • F (chain j n ++ [mDead j])`. -/
theorem expect_pathLawFrom_node {V : Type} [AddCommMonoid V] [Module ℝ V] (s : Spec ι) (j : ι)
    (n : ℕ) (F : List (Move sig (St ι)) → V) :
    ((world s).pathLawFrom pol (St.node j n)).expect F =
      s.q j • F (chain j n ++ [mGoal j]) + (1 - s.q j) • F (chain j n ++ [mDead j]) :=
  expect_pathLaw_node s j n 0 F

/-! ### The values of the gadget -/

/-- The law of the histories in a gadget with chains is that of `pol`, for every mover and goal.

* `ι`: the type of the branches (implicit)
* `[Fintype ι]`, `[DecidableEq ι]`: finitely many branches, with decidable equality
* `s`: the specification
* `h`: the mover
* `g`: the goal
* `x`: the state

The result is `(sit s).law h g x = (world s).pathLawFrom pol x`. -/
theorem law_eq (s : Spec ι) (h : Mv) (g : Gl) (x : St ι) :
    (sit s).law h g x = (world s).pathLawFrom pol x := rfl

/-- The goals of the situation are those of `target`.

* `ι`: the type of the branches (implicit)
* `[Fintype ι]`, `[DecidableEq ι]`: finitely many branches, with decidable equality
* `s`: the specification
* `h`: the mover
* `g`: the goal

The result is `(sit s).target h g = target g`. -/
theorem target_eq (s : Spec ι) (h : Mv) (g : Gl) : (sit s).target h g = target g := rfl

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
/-- The start states along the chain of the branch `j` from `node j n`, then a move `m`: the
landing states of all the moves, every move ending an event.

* `ι`: the type of the branches (implicit)
* `[Fintype ι]`: finitely many branches
* `s`: the specification
* `x`: the first state
* `hist`: the history

The result is `(world s).startSeq x hist = x :: hist.map Move.dst`. -/
theorem startSeq_eq (s : Spec ι) (x : St ι) (hist : List (Move sig (St ι))) :
    (world s).startSeq x hist = x :: hist.map Move.dst := by
  simp [EventGameForm.startSeq, world]

/-- **The law of the hitting time of `main` at `root`**: the branch `j` hits it at the time
`s.k j` with the probability `s.p j s.q j`, and misses it with the probability
`s.p j (1 − s.q j)`.

* `ι`: the type of the branches (implicit)
* `[Fintype ι]`, `[DecidableEq ι]`: finitely many branches, with decidable equality
* `s`: the specification
* `h`: the mover

The result is the law, as a measure on `Option ℤ`. -/
theorem hitTimeLaw_root (s : Spec ι) (h : Mv) :
    ((sit s).hitTimeLaw h Gl.main St.root).toFinsupp =
      ∑ j, (Finsupp.single (some (s.k j : ℤ)) (s.p j * s.q j) +
        Finsupp.single none (s.p j * (1 - s.q j))) := by
  rw [TickSit.hitTimeLaw, target_eq, FinDist.toFinsupp, FinDist.expect_map, law_eq,
    expect_pathLaw_root]
  refine Finset.sum_congr rfl fun j _ => ?_
  have e1 : (world s).hitTime s.time (target Gl.main) St.root
      (mRoot j (s.k j) :: (chain j (s.k j) ++ [mGoal j])) = some (s.k j : ℤ) := by
    rw [EventGameForm.hitTime, startSeq_eq, List.map_cons, List.map_append, List.map_cons,
      List.map_nil, List.find?_cons_of_neg (by simp [target]),
      List.find?_cons_of_neg (by simp [mRoot, target]), find_chain]
    simp [mGoal, target, Spec.time]
  have e2 : (world s).hitTime s.time (target Gl.main) St.root
      (mRoot j (s.k j) :: (chain j (s.k j) ++ [mDead j])) = none := by
    rw [EventGameForm.hitTime, startSeq_eq, List.map_cons, List.map_append, List.map_cons,
      List.map_nil, List.find?_cons_of_neg (by simp [target]),
      List.find?_cons_of_neg (by simp [mRoot, target]), find_chain]
    simp [mDead, target]
  simp only [e1, e2, smul_add, Finsupp.smul_single, smul_eq_mul, mul_one]

/-- **The law of the hitting time of `main` at `node j n`**: the time `n` with the probability
`s.q j`, no hit with the probability `1 − s.q j`.

* `ι`: the type of the branches (implicit)
* `[Fintype ι]`, `[DecidableEq ι]`: finitely many branches, with decidable equality
* `s`: the specification
* `h`: the mover
* `j`: the branch
* `n`: the index of the state

The result is the law, as a measure on `Option ℤ`. -/
theorem hitTimeLaw_node (s : Spec ι) (h : Mv) (j : ι) (n : ℕ) :
    ((sit s).hitTimeLaw h Gl.main (St.node j n)).toFinsupp =
      Finsupp.single (some (n : ℤ)) (s.q j) + Finsupp.single none (1 - s.q j) := by
  rw [TickSit.hitTimeLaw, target_eq, FinDist.toFinsupp, FinDist.expect_map, law_eq,
    expect_pathLawFrom_node]
  have e1 : (world s).hitTime s.time (target Gl.main) (St.node j n) (chain j n ++ [mGoal j]) =
      some (n : ℤ) := by
    rw [EventGameForm.hitTime, startSeq_eq, List.map_append, List.map_cons, List.map_nil,
      List.find?_cons_of_neg (by simp [target]), find_chain]
    simp [mGoal, target, Spec.time]
  have e2 : (world s).hitTime s.time (target Gl.main) (St.node j n) (chain j n ++ [mDead j]) =
      none := by
    rw [EventGameForm.hitTime, startSeq_eq, List.map_append, List.map_cons, List.map_nil,
      List.find?_cons_of_neg (by simp [target]), find_chain]
    simp [mDead, target]
  simp only [e1, e2, Finsupp.smul_single_one]

/-- **The law of the hitting time of `main` at `goal j`**: the time 0, surely.

* `ι`: the type of the branches (implicit)
* `[Fintype ι]`, `[DecidableEq ι]`: finitely many branches, with decidable equality
* `s`: the specification
* `h`: the mover
* `j`: the branch

The result is `(sit s).hitTimeLaw h main (goal j) = FinDist.pure (some 0)`. -/
theorem hitTimeLaw_goal (s : Spec ι) (h : Mv) (j : ι) :
    (sit s).hitTimeLaw h Gl.main (St.goal j) = FinDist.pure (some 0) := by
  rw [TickSit.hitTimeLaw, law_eq, EventGameForm.pathLawFrom, pathLaw_goal]
  simp [FinDist.map, FinDist.pure, EventGameForm.hitTime, EventGameForm.startSeq, target, sit,
    TickSit.target, record, GoalSet.listed, Meaning.reachTarget]

/-- **The law of the hitting time of `main` at `dead j`**: no hit, surely.

* `ι`: the type of the branches (implicit)
* `[Fintype ι]`, `[DecidableEq ι]`: finitely many branches, with decidable equality
* `s`: the specification
* `h`: the mover
* `j`: the branch

The result is `(sit s).hitTimeLaw h main (dead j) = FinDist.pure none`. -/
theorem hitTimeLaw_dead (s : Spec ι) (h : Mv) (j : ι) :
    (sit s).hitTimeLaw h Gl.main (St.dead j) = FinDist.pure none := by
  rw [TickSit.hitTimeLaw, law_eq, EventGameForm.pathLawFrom, pathLaw_dead]
  simp [FinDist.map, FinDist.pure, EventGameForm.hitTime, EventGameForm.startSeq, target, sit,
    TickSit.target, record, GoalSet.listed, Meaning.reachTarget]

/-- **The law of a value at the end of the event at `root`**: the value at `node j (s.k j)` with
the probability `s.p j`.

* `ι`: the type of the branches (implicit)
* `[Fintype ι]`, `[DecidableEq ι]`: finitely many branches, with decidable equality
* `s`: the specification
* `h`: the mover
* `g`: the goal
* `v`: the value at the states

The result is `valueLaw ((sit s).nextLawEnd h g root) v = ∑ j, δ_(v (node j (s.k j)))` with the
weights `s.p j`. -/
theorem valueLaw_root (s : Spec ι) (h : Mv) (g : Gl) (v : St ι → ℝ) :
    valueLaw ((sit s).nextLawEnd h g St.root) v =
      ∑ j, Finsupp.single (v (St.node j (s.k j))) (s.p j) := by
  rw [valueLaw, TickSit.nextLawEnd, FinDist.toFinsupp, FinDist.expect_map, FinDist.expect_map,
    law_eq, expect_pathLaw_root]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [EventGameForm.eventEnd, mRoot, List.find?, sit, world]
  simp only [Option.map_some, Option.getD_some]
  rw [← add_smul, add_sub_cancel, one_smul, Finsupp.smul_single, smul_eq_mul, mul_one]

/-- **The law of a value at the end of the event at `node j 0`**: the value at `goal j` with the
probability `s.q j`, that at `dead j` with the probability `1 − s.q j`.

* `ι`: the type of the branches (implicit)
* `[Fintype ι]`, `[DecidableEq ι]`: finitely many branches, with decidable equality
* `s`: the specification
* `h`: the mover
* `g`: the goal
* `j`: the branch
* `v`: the value at the states

The result is `valueLaw ((sit s).nextLawEnd h g (node j 0)) v = s.q j δ_(v (goal j)) +
(1 − s.q j) δ_(v (dead j))`. -/
theorem valueLaw_node_zero (s : Spec ι) (h : Mv) (g : Gl) (j : ι) (v : St ι → ℝ) :
    valueLaw ((sit s).nextLawEnd h g (St.node j 0)) v =
      Finsupp.single (v (St.goal j)) (s.q j) + Finsupp.single (v (St.dead j)) (1 - s.q j) := by
  rw [valueLaw, TickSit.nextLawEnd, FinDist.toFinsupp, FinDist.expect_map, FinDist.expect_map,
    law_eq, expect_pathLawFrom_node]
  simp [EventGameForm.eventEnd, chain, mGoal, mDead, sit, world, Finsupp.smul_single]

/-- **The law of a value at the end of the event at `node j (n + 1)`**: the value at `node j n`,
surely.

* `ι`: the type of the branches (implicit)
* `[Fintype ι]`, `[DecidableEq ι]`: finitely many branches, with decidable equality
* `s`: the specification
* `h`: the mover
* `g`: the goal
* `j`: the branch
* `n`: the index of the landing state
* `v`: the value at the states

The result is `valueLaw ((sit s).nextLawEnd h g (node j (n + 1))) v = δ_(v (node j n))`. -/
theorem valueLaw_node_succ (s : Spec ι) (h : Mv) (g : Gl) (j : ι) (n : ℕ) (v : St ι → ℝ) :
    valueLaw ((sit s).nextLawEnd h g (St.node j (n + 1))) v =
      Finsupp.single (v (St.node j n)) 1 := by
  rw [valueLaw, TickSit.nextLawEnd, FinDist.toFinsupp, FinDist.expect_map, FinDist.expect_map,
    law_eq, expect_pathLawFrom_node]
  simp only [chain, List.cons_append, EventGameForm.eventEnd, mStep, List.find?, sit, world]
  simp only [Option.map_some, Option.getD_some]
  rw [← add_smul, add_sub_cancel, one_smul]

/-- **Every event of a gadget with chains ends at a start state**.

* `ι`: the type of the branches (implicit)
* `[Fintype ι]`, `[DecidableEq ι]`: finitely many branches, with decidable equality
* `s`: the specification

The result is `(sit s).EventsEndAtStart`. -/
theorem sit_eventsEndAtStart (s : Spec ι) : (sit s).EventsEndAtStart := by
  intro h g x _ hist _ hsub
  cases hist with
  | nil => rfl
  | cons m t => exact absurd (hsub m List.mem_cons_self) (by simp [sit, world])

/-- **The event at `root` has the duration 0**.

* `ι`: the type of the branches (implicit)
* `[Fintype ι]`, `[DecidableEq ι]`: finitely many branches, with decidable equality
* `s`: the specification

The result is `(sit s).EventDuration root 0`. -/
theorem eventDuration_root (s : Spec ι) : (sit s).EventDuration St.root 0 := by
  intro p hp
  have := FinDist.Charges.of_pure hp
  subst this
  simp [Spec.time, Spec.etime]

/-- **The event at `node j 0` has the duration 0**.

* `ι`: the type of the branches (implicit)
* `[Fintype ι]`, `[DecidableEq ι]`: finitely many branches, with decidable equality
* `s`: the specification
* `j`: the branch

The result is `(sit s).EventDuration (node j 0) 0`. -/
theorem eventDuration_node_zero (s : Spec ι) (j : ι) : (sit s).EventDuration (St.node j 0) 0 := by
  intro p hp
  have := FinDist.Charges.of_pure hp
  subst this
  simp [Spec.time, Spec.etime]

/-- **The event at `node j (n + 1)` has the duration 1**.

* `ι`: the type of the branches (implicit)
* `[Fintype ι]`, `[DecidableEq ι]`: finitely many branches, with decidable equality
* `s`: the specification
* `j`: the branch
* `n`: the index of the landing state

The result is `(sit s).EventDuration (node j (n + 1)) 1`. -/
theorem eventDuration_node_succ (s : Spec ι) (j : ι) (n : ℕ) :
    (sit s).EventDuration (St.node j (n + 1)) 1 := by
  intro p hp
  have := FinDist.Charges.of_pure hp
  subst this
  simp only [Spec.time, Spec.etime]
  push_cast
  ring

/-- **`main` is a goal of the counted human `human`**.

* `ι`: the type of the branches (implicit)
* `[Fintype ι]`, `[DecidableEq ι]`: finitely many branches, with decidable equality
* `s`: the specification

The result is `(sit s).IsGoal human main`. -/
theorem isGoal (s : Spec ι) : (sit s).IsGoal Mv.human Gl.main :=
  ⟨List.mem_singleton.2 rfl, List.mem_cons_self⟩

/-- The capability of the record of a gadget with chains is the goal-attainment capability under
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
theorem cap_eq (s : Spec ι) (w : Move sig (St ι) → ℝ) (h : Mv) (cont : St ι → ℕ → ℝ) (g : Gl)
    (x : St ι) :
    (sit s).H.cap (sit s).W.toEventGameForm w (sit s).π h cont g x =
      (world s).gac w pol (target g) (fun y => cont y 0) x := rfl

omit [DecidableEq ι] in
/-- The policy `pol` plays on the menu.

* `ι`: the type of the branches (implicit)
* `[Fintype ι]`: finitely many branches
* `s`: the specification

The result is `pol.OnMenu (world s).toEventGameForm`. -/
theorem pol_onMenu (s : Spec ι) :
    (pol : StatePolicy sig (St ι) ℝ).OnMenu (world s).toEventGameForm :=
  fun _ _ _ _ => List.mem_singleton.2 rfl

/-- **The capability with the weight 1 of `main` at `dead j` is 0**: the goal is not reached.

* `ι`: the type of the branches (implicit)
* `[Fintype ι]`, `[DecidableEq ι]`: finitely many branches, with decidable equality
* `s`: the specification
* `h`: the mover
* `j`: the branch

The result is that the capability is 0. -/
theorem cap_dead (s : Spec ι) (h : Mv) (j : ι) :
    (sit s).H.cap (sit s).W.toEventGameForm (fun _ => 1) (sit s).π h (fun _ _ => 0) Gl.main
      (St.dead j) = 0 := by
  rw [cap_eq, EventGameForm.gac]
  simp only [target, Bool.false_eq_true, ↓reduceIte]
  rw [EventGameForm.gacBelow_eq _ (rankLaw s) _ pol (pol_onMenu s)]
  have hT : (world s).isTerminal (St.dead j) = true := rfl
  have hM : (world s).moveLaw pol (St.dead j) = FinDist.zero := rfl
  simp only [hT, ↓reduceIte, EventGameForm.moveLawAt, hM]
  simp [FinDist.reweight, FinDist.zero, FinDist.expect]

/-- **Weak coverage in a gadget with chains**: the goal `later` has the capability 1 with the
weight 1 at every state: at `root` it is reached by the first event, elsewhere it holds.

* `ι`: the type of the branches (implicit)
* `[Fintype ι]`, `[DecidableEq ι]`: finitely many branches, with decidable equality
* `s`: the specification (implicit)
* `hs`: `s` meets the laws of a specification

The result is `WeakCoverage` of `sit s` at its start states. -/
theorem weakCoverage {s : Spec ι} (hs : s.WF) :
    WeakCoverage (sit s).W (sit s).H (sit s).π (sit s).humans (sit s).start := by
  intro h _ x _
  refine ⟨Gl.later, List.mem_cons_of_mem _ List.mem_cons_self, ?_⟩
  rw [cap_eq, EventGameForm.gac]
  cases x with
  | root =>
    simp only [target, Bool.false_eq_true, ↓reduceIte]
    rw [EventGameForm.gacBelow_eq _ (rankLaw s) _ pol (pol_onMenu s), EventGameForm.moveLawAt,
      FinDist.expect_reweight, expect_moveLaw_root]
    have hT : (world s).isTerminal St.root = false := rfl
    have hH : ∀ j, (world s).hit (target Gl.later) (mRoot j (s.k j)) = true := fun j => rfl
    simp only [hT, hH, Bool.false_eq_true, ↓reduceIte, smul_eq_mul, mul_one, zero_add, hs.p_sum]
    norm_num
  | node j n => simp [target]
  | goal j => simp [target]
  | dead j => simp [target]

/-- **A gadget with chains is a member of the Tick domain**, for a specification that meets its
laws.

* `ι`: the type of the branches (implicit)
* `[Fintype ι]`, `[DecidableEq ι]`: finitely many branches, with decidable equality
* `s`: the specification (implicit)
* `hs`: `s` meets the laws of a specification

The result is `(sit s).Adm`. -/
theorem sit_adm {s : Spec ι} (hs : s.WF) : (sit s).Adm :=
  ⟨isTick hs, isPolicy s, weakCoverage hs⟩

end TickGadget

end SafeAgents
