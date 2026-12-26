import SafeAgents.Power.Axioms.LevelCEnd

/-!
# The realisation gadgets on the SemiMarkov domain

The timed situations that the first theorems on the SemiMarkov domain realise their values in
(`notes/phase-a-g-semimarkov.md`, Section 2.4; step Y2 of its Section 6): one family of two-level
gadgets (`SMGadget.sit`), members of the timed part of the SemiMarkov domain
(`SMGadget.sit_adm`).  A gadget is given by its specification `s : SMGadget.Spec ι`: at the start
state `root` an event of the duration `s.d₀` ends at the start state `mid j` with the probability
`s.p j`, for `j` in a finite type `ι`; at `mid j` an event of the duration `s.d j` ends at the
terminal start state `goal j` with the probability `s.q j` and at the terminal start state `dead j`
with the probability `1 − s.q j`.  The goal `main` is the set of the states `goal j`; the goal
`later` is every state but `root`, so that weak coverage holds and `root` lies outside every goal.
One chance mover owns every event, and every move ends an event, so every event ends at a start
state (`SMGadget.sit_eventsEndAtStart`) and the two readings of the next start state agree there.

The gadgets (i) to (iv) of Section 2.4 are instances:
(i) a chance event of duration 0 (`s.d₀ = 0`, a lottery over the continuations `mid j`);
(ii) a sure wait of any duration `d` (one branch, `s.d₀ = d`, or `s.d j = d` with `s.q j = 1`);
(iii) the commutation models A (a wait of `d` before a chance event) and B (the chance event
before the wait) as two specifications; (iv) the start state `root`, outside every goal.

The values: the law of the hitting time of `main` at each state (`hitTimeLaw_root`,
`hitTimeLaw_mid`, `hitTimeLaw_goal`, `hitTimeLaw_dead`), the law of a value at the end of the
event at `root` and at `mid j` (`valueLaw_root`, `valueLaw_mid`), the durations
(`eventDuration_root`, `eventDuration_mid`), and the capability with the weight 1 at `dead j`
(`cap_dead`, the probability 0 of the goal).
-/

namespace SafeAgents

namespace SMGadget

open Finset

/-! ### The specification and the states -/

/-- **the specification of a two-level gadget**, with the branches in `ι`: the duration of the
event at `root`, and for each branch its probability, the duration of its event and the
probability of the goal at its end.

* `ι`: the type of the branches

The result is the type of such specifications; its fields are below. -/
structure Spec (ι : Type) where
  /-- the duration of the event at `root` -/
  d₀ : ℝ
  /-- the probability of the branch `j` -/
  p : ι → ℝ
  /-- the duration of the event at `mid j` -/
  d : ι → ℝ
  /-- the probability that the event at `mid j` ends in the goal -/
  q : ι → ℝ

/-- **the laws of a specification**: the durations are not negative, the probabilities of the
branches form a probability, and the probabilities of the goal lie in `[0, 1]`.

* `ι`: the type of the branches (implicit)
* `[Fintype ι]`: there are finitely many branches
* `s`: the specification

The result is the conjunction of the fields below. -/
structure Spec.WF {ι : Type} [Fintype ι] (s : Spec ι) : Prop where
  /-- the event at `root` has a duration that is not negative -/
  d₀_nonneg : 0 ≤ s.d₀
  /-- the probabilities of the branches are not negative -/
  p_nonneg : ∀ j, 0 ≤ s.p j
  /-- they sum to 1 -/
  p_sum : ∑ j, s.p j = 1
  /-- the events at the states `mid j` have durations that are not negative -/
  d_nonneg : ∀ j, 0 ≤ s.d j
  /-- the probabilities of the goal are not negative -/
  q_nonneg : ∀ j, 0 ≤ s.q j
  /-- they are at most 1 -/
  q_le_one : ∀ j, s.q j ≤ 1

/-- **The states of a gadget**.

* `ι`: the type of the branches

The result is the type of the states; its constructors are below. -/
inductive St (ι : Type) : Type
  /-- the state where the first event starts -/
  | root
  /-- the state where the branch `j` starts

  * `j`: the branch -/
  | mid (j : ι)
  /-- the terminal state in the goal at the end of the branch `j`

  * `j`: the branch -/
  | goal (j : ι)
  /-- the terminal state outside the goal at the end of the branch `j`

  * `j`: the branch -/
  | dead (j : ι)
  deriving DecidableEq

/-- **The movers of a gadget**.

The result is the type of the three movers; its constructors are below. -/
inductive Mv : Type
  /-- the robot -/
  | robot
  /-- the human -/
  | human
  /-- the chance mover, which owns every event -/
  | chance
  deriving DecidableEq

/-- **The goals of a gadget**.

The result is the type of the two goals; its constructors are below. -/
inductive Gl : Type
  /-- the goal: the states `goal j` -/
  | main
  /-- every state but `root` -/
  | later
  deriving DecidableEq

/-- **The signature of a gadget**: the movers `Mv`, one event type, one belief and one action;
every event is owned by the chance mover; the menu is `[()]`.

It has no parameters; the result is the signature. -/
@[reducible] def sig : GameSig where
  M := Mv
  E := Unit
  B := Unit
  A := Unit
  kind := fun
    | .chance => Kind.chance
    | _ => Kind.player
  owner := fun _ => Mv.chance
  menu := fun _ _ => [()]

variable {ι : Type}

/-- **the time at the states** of a gadget: 0 at `root`, `s.d₀` at `mid j`, and `s.d₀ + s.d j` at
`goal j` and `dead j`.

* `ι`: the type of the branches (implicit)
* `s`: the specification
* `x`: the state

The result is the time at `x`. -/
def Spec.time (s : Spec ι) : St ι → ℝ
  | .root => 0
  | .mid _ => s.d₀
  | .goal j => s.d₀ + s.d j
  | .dead j => s.d₀ + s.d j

/-- **the event times** of a gadget: `s.d₀` at `root`, and `s.d₀ + s.d j` at the other states of
the branch `j`.

* `ι`: the type of the branches (implicit)
* `s`: the specification
* `x`: the state

The result is the event time at `x`. -/
def Spec.etime (s : Spec ι) : St ι → ℝ
  | .root => s.d₀
  | .mid j => s.d₀ + s.d j
  | .goal j => s.d₀ + s.d j
  | .dead j => s.d₀ + s.d j

/-- **The goals of a gadget as predicates**: `main` is the set of the states `goal j`, `later`
every state but `root`.

* `ι`: the type of the branches (implicit)
* `a`: the goal
* `x`: the state

The result is whether `x` lies in `a`. -/
def target : Gl → St ι → Bool
  | .main, .goal _ => true
  | .main, _ => false
  | .later, .root => false
  | .later, _ => true

variable [Fintype ι]

/-- **The world model of a gadget**: at `root` the event `()` starts surely and lands at `mid j`
with the probability `s.p j`; at `mid j` it lands at `goal j` with the probability `s.q j` and at
`dead j` with the probability `1 − s.q j`; a move waits the difference of the times of its ends;
every move ends an event; the ranks are 2, 1 and 0.

* `ι`: the type of the branches (implicit)
* `[Fintype ι]`: finitely many branches
* `s`: the specification

The result is the world model over ℝ. -/
noncomputable def world (s : Spec ι) : WorldModel sig (St ι) ℝ where
  info := fun _ _ => ()
  pre := fun
    | .root => FinDist.pure ((), St.root)
    | .mid j => FinDist.pure ((), St.mid j)
    | _ => FinDist.zero
  land := fun _ y _ => match y with
    | .root => ⟨(univ : Finset ι).toList.map fun j => (St.mid j, s.p j)⟩
    | .mid j => ⟨[(St.goal j, s.q j), (St.dead j, 1 - s.q j)]⟩
    | _ => FinDist.zero
  hold := fun m => WaitLaw.fixed (s.time m.dst - s.time m.src)
  wp := fun _ _ => true
  rank := fun
    | .root => 2
    | .mid _ => 1
    | _ => 0
  importance := FinDist.zero

/-- **The record of the humans of a gadget**: the robot is `robot`, the relevant human `human`;
every mover has the listed goals `main` and `later` with the volume 1; no believed behaviour is
charged (there are no player events); every weight is 1.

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

/-- **The gadget as a timed situation**: the world model `world s`, the record `record`, the robot
`robot`, the human `human`; every state is a start state; the times `s.time` and `s.etime`; the
profile plays `()`.

* `ι`: the type of the branches (implicit)
* `[Fintype ι]`, `[DecidableEq ι]`: finitely many branches, with decidable equality
* `s`: the specification

The result is the timed situation over ℝ. -/
@[reducible] noncomputable def sit (s : Spec ι) : TimedSit ℝ where
  S := sig
  X := St ι
  Γ := Gl
  decX := inferInstance
  W := world s
  H := record
  r := Mv.robot
  humans := [Mv.human]
  start := fun _ => true
  π := fun _ _ => FinDist.pure ()
  t := s.time
  τ := s.etime

/-! ### The moves -/

/-- The move from `root` to `mid j`.

* `ι`: the type of the branches (implicit)
* `j`: the branch

The result is the move. -/
def mRoot (j : ι) : Move sig (St ι) := ⟨St.root, (), St.root, (), St.mid j⟩

/-- The move from `mid j` to `goal j`.

* `ι`: the type of the branches (implicit)
* `j`: the branch

The result is the move. -/
def mGoal (j : ι) : Move sig (St ι) := ⟨St.mid j, (), St.mid j, (), St.goal j⟩

/-- The move from `mid j` to `dead j`.

* `ι`: the type of the branches (implicit)
* `j`: the branch

The result is the move. -/
def mDead (j : ι) : Move sig (St ι) := ⟨St.mid j, (), St.mid j, (), St.dead j⟩

/-- The zero law charges no point.

* `α`: the points (implicit)
* `a`: the point (implicit)

The result is `¬ FinDist.zero.Charges a`. -/
theorem not_charges_zero {α : Type} {a : α} : ¬ (FinDist.zero : FinDist ℝ α).Charges a := by
  rintro ⟨w, hw, -⟩
  simp [FinDist.zero] at hw

omit [DecidableEq ι] in
/-- Every move of a gadget is one of `mRoot j`, `mGoal j` and `mDead j`.

* `ι`: the type of the branches (implicit)
* `[Fintype ι]`: finitely many branches
* `s`: the specification (implicit)
* `m`: the move (implicit)
* `hm`: `m` is a move of `world s`

The result is that `m` is `mRoot j`, `mGoal j` or `mDead j` for some `j`. -/
theorem isMove_cases {s : Spec ι} {m : Move sig (St ι)} (hm : (world s).IsMove m) :
    ∃ j, m = mRoot j ∨ m = mGoal j ∨ m = mDead j := by
  obtain ⟨src, e, y, a, dst⟩ := m
  obtain ⟨hpre, -, hland⟩ := hm
  cases e
  cases a
  cases src with
  | root =>
    have hy : y = St.root := by
      have := FinDist.Charges.of_pure hpre
      exact (congrArg Prod.snd this)
    subst hy
    obtain ⟨w, hw, -⟩ := hland
    simp only [world, List.mem_map, Prod.mk.injEq] at hw
    obtain ⟨j, -, rfl, -⟩ := hw
    exact ⟨j, Or.inl rfl⟩
  | mid j =>
    have hy : y = St.mid j := by
      have := FinDist.Charges.of_pure hpre
      exact (congrArg Prod.snd this)
    subst hy
    obtain ⟨w, hw, -⟩ := hland
    simp only [world, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hw
    rcases hw with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · exact ⟨j, Or.inr (Or.inl rfl)⟩
    · exact ⟨j, Or.inr (Or.inr rfl)⟩
  | goal j => exact (not_charges_zero hpre).elim
  | dead j => exact (not_charges_zero hpre).elim

/-! ### The laws of the gadget -/

omit [DecidableEq ι] in
/-- Every move of a gadget lowers the rank.

* `ι`: the type of the branches (implicit)
* `[Fintype ι]`: finitely many branches
* `s`: the specification

The result is `(world s).toEventGameForm.RankLaw`. -/
theorem rankLaw (s : Spec ι) : (world s).toEventGameForm.RankLaw := by
  intro m hm
  obtain ⟨j, rfl | rfl | rfl⟩ := isMove_cases hm <;> simp [world, mRoot, mGoal, mDead]

omit [DecidableEq ι] in
/-- The landing law at `root` charges only the states `mid j`, and is a probability for a
specification that meets its laws.

* `ι`: the type of the branches (implicit)
* `[Fintype ι]`: finitely many branches
* `s`: the specification (implicit)
* `hs`: the laws of `s`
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
/-- The event game form of a gadget is well formed, for a specification that meets its laws.

* `ι`: the type of the branches (implicit)
* `[Fintype ι]`: finitely many branches
* `s`: the specification (implicit)
* `hs`: the laws of `s`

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
    | mid j =>
      have hy := FinDist.Charges.of_pure hp
      simp only [Prod.mk.injEq] at hy
      obtain ⟨-, rfl⟩ := hy
      refine ⟨fun q hq => ?_, ?_⟩
      · simp only [world, List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl
        · exact hs.q_nonneg j
        · exact sub_nonneg.2 (hs.q_le_one j)
      · simp [world, FinDist.mass]
    | goal j => exact (not_charges_zero hp).elim
    | dead j => exact (not_charges_zero hp).elim
  rank_lt := rankLaw s
  hold_wf := by
    intro m hm
    have hd : 0 ≤ s.time m.dst - s.time m.src := by
      obtain ⟨j, rfl | rfl | rfl⟩ := isMove_cases hm <;>
        simp [Spec.time, mRoot, mGoal, mDead, hs.d₀_nonneg, hs.d_nonneg j]
    refine ⟨FinDist.isProb_pure _, fun ps hps p hp => ?_⟩
    have := FinDist.Charges.of_pure hps
    subst this
    simp only [List.mem_singleton] at hp
    subst hp
    exact hd

omit [DecidableEq ι] in
/-- The record of the humans of a gadget is well formed.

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
/-- The goal sets of every mover of a gadget are well formed.

* `ι`: the type of the branches (implicit)
* `h`: the mover

The result is `(record.goals h).WF`. -/
theorem goals_wf (h : Mv) :
    ((record : HumanModel sig (GoalSet Gl Gl (St ι) ℝ) Gl (St ι) ℝ).goals h).WF where
  volume_pos := by intro _ _; simp [record, GoalSet.listed]
  aims_reach := by intro _ _ _ _; simp [record, GoalSet.listed]
  aims_waypoints := by intro _ _ _ hm; simp [record, GoalSet.listed] at hm

/-- A gadget meets the clauses of the SemiMarkov domain, for a specification that meets its laws.

* `ι`: the type of the branches (implicit)
* `[Fintype ι]`, `[DecidableEq ι]`: finitely many branches, with decidable equality
* `s`: the specification (implicit)
* `hs`: the laws of `s`

The result is `IsSemiMarkov` of the world model, the record, the robot, the humans and the start
states of `sit s`. -/
theorem isSemiMarkov {s : Spec ι} (hs : s.WF) :
    IsSemiMarkov (sit s).W (sit s).H (sit s).r (sit s).humans (sit s).start where
  gameWF := gameWF hs
  dataWF := ⟨recordWF s, fun h _ => goals_wf h⟩
  flat := by intro _ h hh g _; simp [sit, record, GoalSet.listed]
  posWeights := by intro _ _ _; simp [sit, record]
  robot := by intro i; cases i <;> simp [sit, record]
  relevant_eq := by intro _; rfl
  listed := by intro h _; exact ⟨_, _, _, rfl⟩
  reach := by intro h _ g _; exact ⟨_, rfl⟩
  starts := ⟨fun _ _ _ => rfl, fun _ _ hw => by simp [sit, world] at hw⟩
  sub := fun _ _ hw => by simp [sit, world] at hw

/-- The profile of a gadget is a policy.

* `ι`: the type of the branches (implicit)
* `[Fintype ι]`, `[DecidableEq ι]`: finitely many branches, with decidable equality
* `s`: the specification

The result is `(sit s).π.IsPolicy`. -/
theorem isPolicy (s : Spec ι) : (sit s).π.IsPolicy := by
  refine ⟨fun e b a _ => ?_, fun e b _ => ?_⟩
  · exact List.mem_singleton.2 rfl
  · exact FinDist.isProb_pure _

/-- A gadget is timed, with the times `s.time` and the event times `s.etime`, for a specification
that meets its laws.

* `ι`: the type of the branches (implicit)
* `[Fintype ι]`, `[DecidableEq ι]`: finitely many branches, with decidable equality
* `s`: the specification (implicit)
* `hs`: the laws of `s`

The result is `(sit s).W.toEventGameForm.Timed WaitLaw.fixed (sit s).t (sit s).τ`. -/
theorem timed {s : Spec ι} (hs : s.WF) :
    (sit s).W.toEventGameForm.Timed WaitLaw.fixed (sit s).t (sit s).τ where
  time := fun _ _ => ⟨fun _ => rfl, fun hw => by simp [sit, world] at hw⟩
  events := by
    refine ⟨fun m hm _ => ?_, fun _ _ hw => by simp [sit, world] at hw, fun x p hp => ?_⟩
    · obtain ⟨j, rfl | rfl | rfl⟩ := isMove_cases hm <;>
        simp [sit, Spec.time, Spec.etime, mRoot, mGoal, mDead]
    · cases x with
      | root =>
        have := FinDist.Charges.of_pure hp
        subst this
        simp [Spec.time, Spec.etime, hs.d₀_nonneg]
      | mid j =>
        have := FinDist.Charges.of_pure hp
        subst this
        simp [Spec.time, Spec.etime, hs.d_nonneg j]
      | goal j => exact (not_charges_zero hp).elim
      | dead j => exact (not_charges_zero hp).elim

/-! ### The laws of the histories -/

omit [Fintype ι] [DecidableEq ι] in
/-- The policy of a gadget: the action `()` at every event.

* `ι`: the type of the branches (implicit)

The result is the state policy. -/
def pol : StatePolicy sig (St ι) ℝ := fun _ _ => FinDist.pure ()

/-- The policy aimed at any goal of any mover in a gadget is `pol`: every event is owned by the
chance mover, which follows the profile.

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
* `[AddCommMonoid V]`, `[Module ℝ V]`: a real module
* `s`: the specification
* `F`: the integrand on the moves

The result is `((world s).moveLaw pol root).expect F = ∑ j, s.p j • F (mRoot j)`. -/
theorem expect_moveLaw_root {V : Type} [AddCommMonoid V] [Module ℝ V] (s : Spec ι)
    (F : Move sig (St ι) → V) :
    ((world s).moveLaw pol St.root).expect F = ∑ j, s.p j • F (mRoot j) := by
  simp only [EventGameForm.moveLaw, FinDist.expect_bind, FinDist.expect_map]
  simp only [world, pol, FinDist.expect_pure]
  simp only [FinDist.expect, List.map_map, Function.comp_def]
  rw [Finset.sum_map_toList]
  rfl

omit [DecidableEq ι] in
/-- The expectation over the moves from `mid j`: `mGoal j` with the probability `s.q j`, `mDead j`
with the probability `1 − s.q j`.

* `ι`: the type of the branches (implicit)
* `[Fintype ι]`: finitely many branches
* `V`: the values (implicit)
* `[AddCommMonoid V]`, `[Module ℝ V]`: a real module
* `s`: the specification
* `j`: the branch
* `F`: the integrand on the moves

The result is `((world s).moveLaw pol (mid j)).expect F = s.q j • F (mGoal j) +
(1 − s.q j) • F (mDead j)`. -/
theorem expect_moveLaw_mid {V : Type} [AddCommMonoid V] [Module ℝ V] (s : Spec ι) (j : ι)
    (F : Move sig (St ι) → V) :
    ((world s).moveLaw pol (St.mid j)).expect F =
      s.q j • F (mGoal j) + (1 - s.q j) • F (mDead j) := by
  simp only [EventGameForm.moveLaw, FinDist.expect_bind, FinDist.expect_map]
  simp only [world, pol, FinDist.expect_pure]
  simp [FinDist.expect, mGoal, mDead]

omit [DecidableEq ι] in
/-- The expectation over the histories from `mid j`.

* `ι`: the type of the branches (implicit)
* `[Fintype ι]`: finitely many branches
* `V`: the values (implicit)
* `[AddCommMonoid V]`, `[Module ℝ V]`: a real module
* `s`: the specification
* `j`: the branch
* `F`: the integrand on the histories

The result is `((world s).pathLawFrom pol (mid j)).expect F = s.q j • F [mGoal j] +
(1 − s.q j) • F [mDead j]`. -/
theorem expect_pathLaw_mid {V : Type} [AddCommMonoid V] [Module ℝ V] (s : Spec ι) (j : ι)
    (F : List (Move sig (St ι)) → V) :
    ((world s).pathLawFrom pol (St.mid j)).expect F =
      s.q j • F [mGoal j] + (1 - s.q j) • F [mDead j] := by
  have hr : (world s).rank (St.mid j) = 0 + 1 := rfl
  have ht : (world s).isTerminal (St.mid j) = false := rfl
  rw [EventGameForm.pathLawFrom, hr, EventGameForm.pathLaw, ht]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [FinDist.expect_bind, expect_moveLaw_mid]
  simp [EventGameForm.pathLaw, FinDist.expect_map]

omit [DecidableEq ι] in
/-- The expectation over the histories from `root`.

* `ι`: the type of the branches (implicit)
* `[Fintype ι]`: finitely many branches
* `V`: the values (implicit)
* `[AddCommMonoid V]`, `[Module ℝ V]`: a real module
* `s`: the specification
* `F`: the integrand on the histories

The result is `((world s).pathLawFrom pol root).expect F = ∑ j, s.p j • (s.q j • F [mRoot j,
mGoal j] + (1 − s.q j) • F [mRoot j, mDead j])`. -/
theorem expect_pathLaw_root {V : Type} [AddCommMonoid V] [Module ℝ V] (s : Spec ι)
    (F : List (Move sig (St ι)) → V) :
    ((world s).pathLawFrom pol St.root).expect F =
      ∑ j, s.p j • (s.q j • F [mRoot j, mGoal j] + (1 - s.q j) • F [mRoot j, mDead j]) := by
  have hr : (world s).rank St.root = 1 + 1 := rfl
  have ht : (world s).isTerminal St.root = false := rfl
  rw [EventGameForm.pathLawFrom, hr, EventGameForm.pathLaw, ht]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [FinDist.expect_bind, expect_moveLaw_root]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [FinDist.expect_map]
  exact congrArg _ (expect_pathLaw_mid s j fun t => F (mRoot j :: t))

omit [DecidableEq ι] in
/-- The law of the histories from a terminal state `goal j` or `dead j` is the empty history.

* `ι`: the type of the branches (implicit)
* `[Fintype ι]`: finitely many branches
* `s`: the specification
* `x`: the state (implicit)
* `hx`: `x` is `goal j` or `dead j`

The result is `(world s).pathLawFrom pol x = FinDist.pure []`. -/
theorem pathLaw_leaf (s : Spec ι) {x : St ι} (hx : ∃ j, x = St.goal j ∨ x = St.dead j) :
    (world s).pathLawFrom pol x = FinDist.pure [] := by
  obtain ⟨j, rfl | rfl⟩ := hx <;> rfl

/-! ### The values of the gadget -/

/-- The law of the histories in a gadget is that of `pol`, for every mover and goal.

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

/-- **The law of the hitting time of `main` at `root`**: the branch `j` hits it at the time
`s.d₀ + s.d j` with the probability `s.p j s.q j`, and misses it with the probability
`s.p j (1 − s.q j)`.

* `ι`: the type of the branches (implicit)
* `[Fintype ι]`, `[DecidableEq ι]`: finitely many branches, with decidable equality
* `s`: the specification
* `h`: the mover

The result is the law, as a measure on `Option ℝ`. -/
theorem hitTimeLaw_root (s : Spec ι) (h : Mv) :
    ((sit s).hitTimeLaw h Gl.main St.root).toFinsupp =
      ∑ j, (Finsupp.single (some (s.d₀ + s.d j)) (s.p j * s.q j) +
        Finsupp.single none (s.p j * (1 - s.q j))) := by
  rw [TimedSit.hitTimeLaw, target_eq, FinDist.toFinsupp, FinDist.expect_map, law_eq,
    expect_pathLaw_root]
  refine Finset.sum_congr rfl fun j _ => ?_
  have e1 : (world s).hitTimeIn s.time (target Gl.main) St.root [mRoot j, mGoal j] =
      some (s.d₀ + s.d j) := by
    simp [EventGameForm.hitTimeIn, EventGameForm.startSeq, mRoot, mGoal, target, Spec.time,
      world]
  have e2 : (world s).hitTimeIn s.time (target Gl.main) St.root [mRoot j, mDead j] = none := by
    simp [EventGameForm.hitTimeIn, EventGameForm.startSeq, mRoot, mDead, target, world]
  simp only [e1, e2, smul_add, Finsupp.smul_single, smul_eq_mul, mul_one]

/-- **The law of the hitting time of `main` at `mid j`**: the time `s.d j` with the probability
`s.q j`, no hit with the probability `1 − s.q j`.

* `ι`: the type of the branches (implicit)
* `[Fintype ι]`, `[DecidableEq ι]`: finitely many branches, with decidable equality
* `s`: the specification
* `h`: the mover
* `j`: the branch

The result is the law, as a measure on `Option ℝ`. -/
theorem hitTimeLaw_mid (s : Spec ι) (h : Mv) (j : ι) :
    ((sit s).hitTimeLaw h Gl.main (St.mid j)).toFinsupp =
      Finsupp.single (some (s.d j)) (s.q j) + Finsupp.single none (1 - s.q j) := by
  rw [TimedSit.hitTimeLaw, target_eq, FinDist.toFinsupp, FinDist.expect_map, law_eq,
    expect_pathLaw_mid]
  have e1 : (world s).hitTimeIn s.time (target Gl.main) (St.mid j) [mGoal j] = some (s.d j) := by
    simp [EventGameForm.hitTimeIn, EventGameForm.startSeq, mGoal, target, Spec.time, world]
  have e2 : (world s).hitTimeIn s.time (target Gl.main) (St.mid j) [mDead j] = none := by
    simp [EventGameForm.hitTimeIn, EventGameForm.startSeq, mDead, target, world]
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
  rw [TimedSit.hitTimeLaw, law_eq, pathLaw_leaf s ⟨j, Or.inl rfl⟩]
  simp [FinDist.map, FinDist.pure, EventGameForm.hitTimeIn, EventGameForm.startSeq, target, sit,
    SemiMarkovSit.target, record, GoalSet.listed, Meaning.reachTarget]

/-- **The law of the hitting time of `main` at `dead j`**: no hit, surely.

* `ι`: the type of the branches (implicit)
* `[Fintype ι]`, `[DecidableEq ι]`: finitely many branches, with decidable equality
* `s`: the specification
* `h`: the mover
* `j`: the branch

The result is `(sit s).hitTimeLaw h main (dead j) = FinDist.pure none`. -/
theorem hitTimeLaw_dead (s : Spec ι) (h : Mv) (j : ι) :
    (sit s).hitTimeLaw h Gl.main (St.dead j) = FinDist.pure none := by
  rw [TimedSit.hitTimeLaw, law_eq, pathLaw_leaf s ⟨j, Or.inr rfl⟩]
  simp [FinDist.map, FinDist.pure, EventGameForm.hitTimeIn, EventGameForm.startSeq, target, sit,
    SemiMarkovSit.target, record, GoalSet.listed, Meaning.reachTarget]

/-- **The law of a value at the end of the event at `root`**: the value at `mid j` with the
probability `s.p j`.

* `ι`: the type of the branches (implicit)
* `[Fintype ι]`, `[DecidableEq ι]`: finitely many branches, with decidable equality
* `s`: the specification
* `h`: the mover
* `g`: the goal
* `v`: the value at each state

The result is `valueLaw ((sit s).nextLawEnd h g root) v = ∑ j, δ_{v (mid j)}` with the weights
`s.p j`. -/
theorem valueLaw_root (s : Spec ι) (h : Mv) (g : Gl) (v : St ι → ℝ) :
    valueLaw ((sit s).nextLawEnd h g St.root) v =
      ∑ j, Finsupp.single (v (St.mid j)) (s.p j) := by
  rw [valueLaw, TimedSit.nextLawEnd, FinDist.toFinsupp, FinDist.expect_map, FinDist.expect_map,
    law_eq, expect_pathLaw_root]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [EventGameForm.eventEnd, mRoot, mGoal, mDead, List.find?, sit, world]
  simp only [Option.map_some, Option.getD_some]
  rw [← add_smul, add_sub_cancel, one_smul, Finsupp.smul_single, smul_eq_mul, mul_one]

/-- **The law of a value at the end of the event at `mid j`**: the value at `goal j` with the
probability `s.q j`, that at `dead j` with the probability `1 − s.q j`.

* `ι`: the type of the branches (implicit)
* `[Fintype ι]`, `[DecidableEq ι]`: finitely many branches, with decidable equality
* `s`: the specification
* `h`: the mover
* `g`: the goal
* `j`: the branch
* `v`: the value at each state

The result is `valueLaw ((sit s).nextLawEnd h g (mid j)) v = s.q j δ_{v (goal j)} +
(1 − s.q j) δ_{v (dead j)}`. -/
theorem valueLaw_mid (s : Spec ι) (h : Mv) (g : Gl) (j : ι) (v : St ι → ℝ) :
    valueLaw ((sit s).nextLawEnd h g (St.mid j)) v =
      Finsupp.single (v (St.goal j)) (s.q j) + Finsupp.single (v (St.dead j)) (1 - s.q j) := by
  rw [valueLaw, TimedSit.nextLawEnd, FinDist.toFinsupp, FinDist.expect_map, FinDist.expect_map,
    law_eq, expect_pathLaw_mid]
  simp [EventGameForm.eventEnd, mGoal, mDead, sit, world, Finsupp.smul_single]

/-- **Every event of a gadget ends at a start state**.

* `ι`: the type of the branches (implicit)
* `[Fintype ι]`, `[DecidableEq ι]`: finitely many branches, with decidable equality
* `s`: the specification

The result is `(sit s).EventsEndAtStart`. -/
theorem sit_eventsEndAtStart (s : Spec ι) : (sit s).EventsEndAtStart := by
  intro h g x _ hist _ hsub
  cases hist with
  | nil => rfl
  | cons m t => exact absurd (hsub m List.mem_cons_self) (by simp [sit, world])

/-- **The event at `root` has the duration `s.d₀`**.

* `ι`: the type of the branches (implicit)
* `[Fintype ι]`, `[DecidableEq ι]`: finitely many branches, with decidable equality
* `s`: the specification

The result is `(sit s).EventDuration root s.d₀`. -/
theorem eventDuration_root (s : Spec ι) : (sit s).EventDuration St.root s.d₀ := by
  intro p hp
  have := FinDist.Charges.of_pure hp
  subst this
  simp [Spec.time, Spec.etime]

/-- **The event at `mid j` has the duration `s.d j`**.

* `ι`: the type of the branches (implicit)
* `[Fintype ι]`, `[DecidableEq ι]`: finitely many branches, with decidable equality
* `s`: the specification
* `j`: the branch

The result is `(sit s).EventDuration (mid j) (s.d j)`. -/
theorem eventDuration_mid (s : Spec ι) (j : ι) : (sit s).EventDuration (St.mid j) (s.d j) := by
  intro p hp
  have := FinDist.Charges.of_pure hp
  subst this
  simp [Spec.time, Spec.etime]

/-- **`main` is a goal of the counted human `human`**.

* `ι`: the type of the branches (implicit)
* `[Fintype ι]`, `[DecidableEq ι]`: finitely many branches, with decidable equality
* `s`: the specification

The result is `(sit s).IsGoal human main`. -/
theorem isGoal (s : Spec ι) : (sit s).IsGoal Mv.human Gl.main :=
  ⟨List.mem_singleton.2 rfl, List.mem_cons_self⟩

/-- The capability of the record of a gadget is the goal-attainment capability under `pol`.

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

/-- **Weak coverage in a gadget**: the goal `later` has the capability 1 with the weight 1 at
every state: at `root` it is reached by the first event, elsewhere it holds.

* `ι`: the type of the branches (implicit)
* `[Fintype ι]`, `[DecidableEq ι]`: finitely many branches, with decidable equality
* `s`: the specification (implicit)
* `hs`: the laws of `s`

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
    have hH : ∀ j, (world s).hit (target Gl.later) (mRoot j) = true := fun j => rfl
    simp only [hT, hH, Bool.false_eq_true, ↓reduceIte, smul_eq_mul, mul_one, zero_add, hs.p_sum]
    norm_num
  | mid j => simp [target]
  | goal j => simp [target]
  | dead j => simp [target]

/-- **A gadget is a member of the timed part of the SemiMarkov domain**, for a specification that
meets its laws.

* `ι`: the type of the branches (implicit)
* `[Fintype ι]`, `[DecidableEq ι]`: finitely many branches, with decidable equality
* `s`: the specification (implicit)
* `hs`: the laws of `s`

The result is `(sit s).Adm`. -/
theorem sit_adm {s : Spec ι} (hs : s.WF) : (sit s).Adm :=
  ⟨⟨isSemiMarkov hs, isPolicy s, weakCoverage hs⟩, timed hs⟩

end SMGadget

end SafeAgents
