import SafeAgents.Power.Axioms.SMMultiGadget
import SafeAgents.Power.Axioms.TickReadings

/-!
# A gadget with several counted humans and two roots on the Tick domain

The gadget `SMMulti` (`SafeAgents/Power/Axioms/SMMultiGadget.lean`) has `N` counted humans and two
start states `root false`, `root true` with a lottery each; its second event has a duration in ℝ.
On the Tick domain an event takes 0 or 1 units of time, so the second event becomes a chain: at
`root l` an event of the duration 0 ends at `node l b (s.k l)` with the probability `s.p l b`; at
`node l b (m + 1)` an event of the duration 1 ends at `node l b m` surely; `node l b 0` is
terminal.  The movers and the signature are those of `SMMulti` (`SMMulti.Mv`, `SMMulti.sig`).

* `TickMulti.isTick`, `TickMulti.isPolicy`: the situation `TickMulti.sit` meets the clauses of the
  Tick domain, and its profile is a policy.
* `TickMulti.expect_pathLaw_root`: the law of the histories from `root l`.

The weak coverage, the hitting times and the capabilities are in
`SafeAgents/Power/Axioms/P5aExpTickReal.lean`.

**Status**: every result is proved in Lean, with the standard axioms only.
-/

namespace SafeAgents

namespace TickMulti

open Finset
open SMMulti (Mv sig)

/-! ### The states, the specification and the world -/

/-- **The states**: the two roots, and below the root `l` the states `node l b m`, from which `m`
events of the duration 1 are left on the branch `b`.

* `ι`: the type of the branches

The result is the type of the states; its constructors are below. -/
inductive St (ι : Type) : Type
  /-- the root `l`

  * `l`: the root -/
  | root (l : Bool)
  /-- the state of the branch `b` below the root `l` with `m` events left; terminal for `m = 0`

  * `l`: the root
  * `b`: the branch
  * `m`: a natural number -/
  | node (l : Bool) (b : ι) (m : ℕ)
  deriving DecidableEq

/-- **the specification**: the probability of the branch `b` below the root `l`, and the length of
the chains below the root `l`.

* `ι`: the type of the branches

The result is the type of the specifications; its fields are below. -/
structure Spec (ι : Type) where
  /-- the probability of the branch `b` below the root `l` -/
  p : Bool → ι → ℝ
  /-- the length of the chains below the root `l` -/
  k : Bool → ℕ

/-- **the laws of a specification**: the probabilities below each root form a probability.

* `ι`: the type of the branches (implicit)
* `[Fintype ι]`: finitely many branches
* `s`: the specification

The result is a proposition, the conjunction of the fields. -/
structure Spec.WF {ι : Type} [Fintype ι] (s : Spec ι) : Prop where
  /-- the probabilities are not negative -/
  p_nonneg : ∀ l b, 0 ≤ s.p l b
  /-- they sum to 1 below each root -/
  p_sum : ∀ l, ∑ b, s.p l b = 1

/-- **the time at the states**, an integer: 0 at the roots, `s.k l − m` at `node l b m`.

* `ι`: the type of the branches (implicit)
* `s`: the specification
* `x`: the state

The result is the time at `x`. -/
def Spec.time {ι : Type} (s : Spec ι) : St ι → ℤ
  | .root _ => 0
  | .node l _ m => (s.k l : ℤ) - m

/-- **the event times**: 0 at the roots, `s.k l − m` at `node l b (m + 1)`, and `s.k l` at
`node l b 0`.

* `ι`: the type of the branches (implicit)
* `s`: the specification
* `x`: the state

The result is the event time at `x`. -/
def Spec.etime {ι : Type} (s : Spec ι) : St ι → ℤ
  | .root _ => 0
  | .node l _ 0 => s.k l
  | .node l _ (m + 1) => (s.k l : ℤ) - m

/-- **The world model**: at `root l` the event `()` starts surely and lands at `node l b (s.k l)`
with the probability `s.p l b`; at `node l b (m + 1)` it lands at `node l b m` surely; a move
waits the difference of the times of its ends; every move ends an event; the rank is the number
of the events left.

* `ι`: the type of the branches (implicit)
* `[Fintype ι]`: finitely many branches
* `N`: the number of humans
* `s`: the specification

The result is the world model over ℝ. -/
noncomputable def world {ι : Type} [Fintype ι] (N : ℕ) (s : Spec ι) :
    WorldModel (sig N) (St ι) ℝ where
  info := fun _ _ => ()
  pre := fun
    | .root l => FinDist.pure ((), St.root l)
    | .node l b (m + 1) => FinDist.pure ((), St.node l b (m + 1))
    | .node _ _ 0 => FinDist.zero
  land := fun _ y _ => match y with
    | .root l => ⟨(univ : Finset ι).toList.map fun b => (St.node l b (s.k l), s.p l b)⟩
    | .node l b (m + 1) => FinDist.pure (St.node l b m)
    | .node _ _ 0 => FinDist.zero
  hold := fun m => WaitLaw.fixed ((s.time m.dst : ℝ) - (s.time m.src : ℝ))
  wp := fun _ _ => true
  rank := fun
    | .root l => s.k l + 1
    | .node _ _ m => m
  importance := FinDist.zero

/-- The move from `root l` to `node l b m`.

* `ι`: the type of the branches (implicit)
* `N`: the number of humans (implicit)
* `l`: the root
* `b`: the branch
* `m`: the number of events left

The result is the move. -/
def mRoot {ι : Type} {N : ℕ} (l : Bool) (b : ι) (m : ℕ) : Move (sig N) (St ι) :=
  ⟨St.root l, (), St.root l, (), St.node l b m⟩

/-- The move from `node l b (m + 1)` to `node l b m`.

* `ι`: the type of the branches (implicit)
* `N`: the number of humans (implicit)
* `l`: the root
* `b`: the branch
* `m`: the number of events left after the move

The result is the move. -/
def mStep {ι : Type} {N : ℕ} (l : Bool) (b : ι) (m : ℕ) : Move (sig N) (St ι) :=
  ⟨St.node l b (m + 1), (), St.node l b (m + 1), (), St.node l b m⟩

/-- The chain of moves from `node l b m` to `node l b 0`.

* `ι`: the type of the branches (implicit)
* `N`: the number of humans (implicit)
* `l`: the root
* `b`: the branch
* `m`: the number of events

The result is the list `[mStep l b (m − 1), …, mStep l b 0]`. -/
def chain {ι : Type} {N : ℕ} (l : Bool) (b : ι) : ℕ → List (Move (sig N) (St ι))
  | 0 => []
  | m + 1 => mStep l b m :: chain l b m

/-- Every move is `mRoot l b (s.k l)` or `mStep l b n`.

* `ι`: the type of the branches (implicit)
* `[Fintype ι]`: finitely many branches
* `N`: the number of humans (implicit)
* `s`: the specification (implicit)
* `m`: the move (implicit)
* `hm`: `m` is a move of `world N s`

The result is that `m` has one of the two forms for some `l`, `b` (and `n`). -/
theorem isMove_cases {ι : Type} [Fintype ι] {N : ℕ} {s : Spec ι} {m : Move (sig N) (St ι)}
    (hm : (world N s).IsMove m) :
    ∃ l b, m = mRoot l b (s.k l) ∨ ∃ n, m = mStep l b n := by
  obtain ⟨src, e, y, a, dst⟩ := m
  obtain ⟨hpre, -, hland⟩ := hm
  cases e
  cases a
  rcases src with l | ⟨l, b, _ | n⟩
  · have hy : y = St.root l := congrArg Prod.snd (FinDist.Charges.of_pure hpre)
    subst hy
    obtain ⟨w, hw, -⟩ := hland
    simp only [world, List.mem_map, Prod.mk.injEq] at hw
    obtain ⟨b, -, rfl, -⟩ := hw
    exact ⟨l, b, Or.inl rfl⟩
  · exact (SMGadget.not_charges_zero hpre).elim
  · have hy : y = St.node l b (n + 1) := congrArg Prod.snd (FinDist.Charges.of_pure hpre)
    subst hy
    have hd : dst = St.node l b n := FinDist.Charges.of_pure hland
    subst hd
    exact ⟨l, b, Or.inr ⟨n, rfl⟩⟩

/-- Every move lowers the rank.

* `ι`: the type of the branches (implicit)
* `[Fintype ι]`: finitely many branches
* `N`: the number of humans
* `s`: the specification

The result is `(world N s).toEventGameForm.RankLaw`. -/
theorem rankLaw {ι : Type} [Fintype ι] (N : ℕ) (s : Spec ι) :
    (world N s).toEventGameForm.RankLaw := by
  intro m hm
  obtain ⟨l, b, rfl | ⟨n, rfl⟩⟩ := isMove_cases hm <;> simp [world, mRoot, mStep]

/-- The event game form is well formed, for a specification that meets its laws.

* `ι`: the type of the branches (implicit)
* `[Fintype ι]`: finitely many branches
* `N`: the number of humans (implicit)
* `s`: the specification (implicit)
* `hs`: `s` meets its laws

The result is `(world N s).toEventGameForm.WF`. -/
theorem gameWF {ι : Type} [Fintype ι] {N : ℕ} {s : Spec ι} (hs : s.WF) :
    (world N s).toEventGameForm.WF where
  pre_nonneg := by
    intro x p hp
    rcases x with l | ⟨l, b, _ | n⟩ <;> simp [world, FinDist.pure, FinDist.zero] at hp <;>
      rw [hp] <;> norm_num
  pre_mass := by
    intro x
    rcases x with l | ⟨l, b, _ | n⟩ <;>
      simp [EventGameForm.isTerminal, world, FinDist.mass, FinDist.pure, FinDist.zero]
  menu_ok := by intro x p _; simp [EventGameForm.menuAt]
  chance_forced := by intro x p _ _; simp [EventGameForm.menuAt]
  land_prob := by
    intro x p hp a _
    obtain ⟨e, y⟩ := p
    rcases x with l | ⟨l, b, _ | n⟩
    · have hy := FinDist.Charges.of_pure hp
      simp only [Prod.mk.injEq] at hy
      obtain ⟨-, rfl⟩ := hy
      refine ⟨fun q hq => ?_, ?_⟩
      · simp only [world, List.mem_map] at hq
        obtain ⟨b, -, rfl⟩ := hq
        exact hs.p_nonneg l b
      · simp only [world, FinDist.mass, List.map_map, Function.comp_def]
        rw [Finset.sum_map_toList]
        exact hs.p_sum l
    · exact (SMGadget.not_charges_zero hp).elim
    · have hy := FinDist.Charges.of_pure hp
      simp only [Prod.mk.injEq] at hy
      obtain ⟨-, rfl⟩ := hy
      exact FinDist.isProb_pure _
  rank_lt := rankLaw N s
  hold_wf := by
    intro m hm
    have hd : 0 ≤ (s.time m.dst : ℝ) - (s.time m.src : ℝ) := by
      obtain ⟨l, b, rfl | ⟨n, rfl⟩⟩ := isMove_cases hm <;> simp [Spec.time, mRoot, mStep]
    refine ⟨FinDist.isProb_pure _, fun ps hps p hp => ?_⟩
    have := FinDist.Charges.of_pure hps
    subst this
    simp only [List.mem_singleton] at hp
    subst hp
    exact hd

/-! ### The record and the situation -/

/-- **the targets of every mover**: those of `T i` for the human `i`, no state for the robot and
the chance mover.

* `ι`: the type of the branches (implicit)
* `N`: the number of humans (implicit)
* `n`: the number of goals of each human (implicit)
* `T`: the targets of the humans
* `h`: the mover

The result is the targets of `h`. -/
def Tm {ι : Type} {N n : ℕ} (T : Fin N → Fin n → St ι → Bool) : Mv N → Fin n → St ι → Bool
  | .human i => T i
  | _ => fun _ _ => false

/-- **The record of the humans**: the robot is `robot`, the relevant humans are `human i` for
`i : Fin N`; every mover `h` has the listed goals `j : Fin n` with the targets `Tm T h j` and the
volume 1; no believed behaviour is charged; every weight is 1.

* `ι`: the type of the branches (implicit)
* `N`: the number of humans
* `n`: the number of goals of each human
* `T`: the targets

The result is the record over ℝ. -/
noncomputable def record {ι : Type} (N n : ℕ) (T : Fin N → Fin n → St ι → Bool) :
    HumanModel (sig N) (GoalSet (Fin n) (Fin n) (St ι) ℝ) (Fin n) (St ι) ℝ where
  own := fun i => decide (i = Mv.robot)
  relevant := fun _ => (List.finRange N).map Mv.human
  goals := fun h => GoalSet.listed (List.finRange n) (Tm T h) fun _ => 1
  cond := fun _ _ _ _ => FinDist.zero
  joint := fun _ _ => FinDist.zero
  weight := fun _ => 1

/-- **The situation of the Tick domain**: the world model `world N s`, the record `record N n T`,
the robot `robot`, the humans `human i`; every state is a start state; the times `s.time` and
`s.etime`; the profile plays `()`.

* `ι`: the type of the branches (implicit)
* `[Fintype ι]`, `[DecidableEq ι]`: finitely many branches, with decidable equality
* `N`: the number of humans
* `s`: the specification
* `n`: the number of goals of each human
* `T`: the targets

The result is the situation over ℝ. -/
@[reducible] noncomputable def sit {ι : Type} [Fintype ι] [DecidableEq ι] (N : ℕ) (s : Spec ι)
    (n : ℕ) (T : Fin N → Fin n → St ι → Bool) : TickSit ℝ where
  S := sig N
  X := St ι
  Γ := Fin n
  decX := inferInstance
  W := world N s
  H := record N n T
  r := Mv.robot
  humans := (List.finRange N).map Mv.human
  start := fun _ => true
  t := s.time
  τ := s.etime
  π := fun _ _ => FinDist.pure ()

/-- The record is well formed.

* `ι`: the type of the branches (implicit)
* `[Fintype ι]`: finitely many branches
* `N`: the number of humans
* `s`: the specification
* `n`: the number of goals of each human
* `T`: the targets

The result is `(record N n T).WF (world N s).toEventGameForm GoalSet.toGoalFamily`. -/
theorem recordWF {ι : Type} [Fintype ι] (N : ℕ) (s : Spec ι) (n : ℕ)
    (T : Fin N → Fin n → St ι → Bool) :
    (record N n T).WF (world N s).toEventGameForm GoalSet.toGoalFamily where
  own_player := by intro i hi; cases i <;> simp_all [record, sig]
  relevant_nodup := by intro _; exact SMMulti.humans_nodup N
  relevant_believed := by
    intro _ i hi
    obtain ⟨k, -, rfl⟩ := List.mem_map.1 hi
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

/-- The goal sets of every mover are well formed.

* `ι`: the type of the branches (implicit)
* `N`: the number of humans
* `n`: the number of goals of each human
* `T`: the targets
* `h`: the mover

The result is `((record N n T).goals h).WF`. -/
theorem goals_wf {ι : Type} (N n : ℕ) (T : Fin N → Fin n → St ι → Bool) (h : Mv N) :
    ((record N n T).goals h).WF where
  volume_pos := by intro _ _; simp [record, GoalSet.listed]
  aims_reach := by intro _ _ _ _; simp [record, GoalSet.listed]
  aims_waypoints := by intro _ _ _ hm; simp [record, GoalSet.listed] at hm

/-- The situation meets the clauses of the Tick domain, for a specification that meets its laws:
the event at a root takes no time, every event of a chain one unit.

* `ι`: the type of the branches (implicit)
* `[Fintype ι]`, `[DecidableEq ι]`: finitely many branches, with decidable equality
* `N`: the number of humans (implicit)
* `s`: the specification (implicit)
* `n`: the number of goals of each human (implicit)
* `T`: the targets (implicit)
* `hs`: `s` meets its laws

The result is `IsTick` of the parts of `sit N s n T`. -/
theorem isTick {ι : Type} [Fintype ι] [DecidableEq ι] {N : ℕ} {s : Spec ι} {n : ℕ}
    {T : Fin N → Fin n → St ι → Bool} (hs : s.WF) :
    IsTick (sit N s n T).W (sit N s n T).H (sit N s n T).r (sit N s n T).humans
      (sit N s n T).start (sit N s n T).t (sit N s n T).τ where
  gameWF := gameWF hs
  dataWF := ⟨recordWF N s n T, fun h _ => goals_wf N n T h⟩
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
    obtain ⟨l, b, rfl | ⟨n, rfl⟩⟩ := isMove_cases hm
    · simp [sit, Spec.time, mRoot]
    · simp [sit, Spec.time, mStep]
      omega
  sub := fun _ _ hw => by simp [sit, world] at hw
  events := by
    refine ⟨fun m hm _ => ?_, fun _ _ hw => by simp [sit, world] at hw, fun x p hp => ?_⟩
    · obtain ⟨l, b, rfl | ⟨n, rfl⟩⟩ := isMove_cases hm <;>
        simp [sit, Spec.time, Spec.etime, mRoot, mStep]
    · rcases x with l | ⟨l, b, _ | n⟩
      · have := FinDist.Charges.of_pure hp
        subst this
        simp [Spec.time, Spec.etime]
      · exact (SMGadget.not_charges_zero hp).elim
      · have := FinDist.Charges.of_pure hp
        subst this
        simp [Spec.time, Spec.etime]
        linarith

/-- The profile of the situation is a policy.

* `ι`: the type of the branches (implicit)
* `[Fintype ι]`, `[DecidableEq ι]`: finitely many branches, with decidable equality
* `N`: the number of humans
* `s`: the specification
* `n`: the number of goals of each human
* `T`: the targets

The result is `(sit N s n T).π.IsPolicy`. -/
theorem isPolicy {ι : Type} [Fintype ι] [DecidableEq ι] (N : ℕ) (s : Spec ι) (n : ℕ)
    (T : Fin N → Fin n → St ι → Bool) : (sit N s n T).π.IsPolicy := by
  refine ⟨fun e b a _ => ?_, fun e b _ => ?_⟩
  · exact List.mem_singleton.2 rfl
  · exact FinDist.isProb_pure _

/-! ### The laws of the histories -/

/-- The policy: the action `()` at every event.

* `ι`: the type of the branches (implicit)
* `N`: the number of humans (implicit)

The result is the state policy. -/
def pol {ι : Type} {N : ℕ} : StatePolicy (sig N) (St ι) ℝ := fun _ _ => FinDist.pure ()

/-- The policy `pol` plays on the menu.

* `ι`: the type of the branches (implicit)
* `[Fintype ι]`: finitely many branches
* `N`: the number of humans
* `s`: the specification

The result is `pol.OnMenu (world N s).toEventGameForm`. -/
theorem pol_onMenu {ι : Type} [Fintype ι] (N : ℕ) (s : Spec ι) :
    (pol : StatePolicy (sig N) (St ι) ℝ).OnMenu (world N s).toEventGameForm :=
  fun _ _ _ _ => List.mem_singleton.2 rfl

/-- The expectation over the moves from `root l`: the branch `b` with the probability `s.p l b`.

* `ι`: the type of the branches (implicit)
* `[Fintype ι]`: finitely many branches
* `V`, `[AddCommMonoid V]`, `[Module ℝ V]`: the values (implicit)
* `N`: the number of humans
* `s`: the specification
* `l`: the root
* `F`: the function of the moves

The result is `((world N s).moveLaw pol (root l)).expect F =
∑ b, s.p l b • F (mRoot l b (s.k l))`. -/
theorem expect_moveLaw_root {ι : Type} [Fintype ι] {V : Type} [AddCommMonoid V] [Module ℝ V]
    (N : ℕ) (s : Spec ι) (l : Bool) (F : Move (sig N) (St ι) → V) :
    ((world N s).moveLaw pol (St.root l)).expect F = ∑ b, s.p l b • F (mRoot l b (s.k l)) := by
  simp only [EventGameForm.moveLaw, FinDist.expect_bind, FinDist.expect_map]
  simp only [world, pol, FinDist.expect_pure]
  simp only [FinDist.expect, List.map_map, Function.comp_def]
  rw [Finset.sum_map_toList]
  rfl

/-- The expectation over the moves from `node l b (m + 1)`: the move `mStep l b m` surely.

* `ι`: the type of the branches (implicit)
* `[Fintype ι]`: finitely many branches
* `V`, `[AddCommMonoid V]`, `[Module ℝ V]`: the values (implicit)
* `N`: the number of humans
* `s`: the specification
* `l`: the root
* `b`: the branch
* `m`: the number of events left after the move
* `F`: the function of the moves

The result is `((world N s).moveLaw pol (node l b (m + 1))).expect F = F (mStep l b m)`. -/
theorem expect_moveLaw_node {ι : Type} [Fintype ι] {V : Type} [AddCommMonoid V] [Module ℝ V]
    (N : ℕ) (s : Spec ι) (l : Bool) (b : ι) (m : ℕ) (F : Move (sig N) (St ι) → V) :
    ((world N s).moveLaw pol (St.node l b (m + 1))).expect F = F (mStep l b m) := by
  simp only [EventGameForm.moveLaw, FinDist.expect_bind, FinDist.expect_map]
  simp only [world, pol, FinDist.expect_pure]
  rfl

/-- The law of the histories from `node l b 0` is the empty history, for every fuel.

* `ι`: the type of the branches (implicit)
* `[Fintype ι]`: finitely many branches
* `N`: the number of humans
* `s`: the specification
* `l`: the root
* `b`: the branch
* `c`: the fuel

The result is `(world N s).pathLaw pol c (node l b 0) = FinDist.pure []`. -/
theorem pathLaw_leaf {ι : Type} [Fintype ι] (N : ℕ) (s : Spec ι) (l : Bool) (b : ι) (c : ℕ) :
    (world N s).pathLaw pol c (St.node l b 0) = FinDist.pure [] := by
  cases c <;> rfl

/-- The expectation over the histories from `node l b m`, with any fuel of at least `m`: the chain
surely.

* `ι`: the type of the branches (implicit)
* `[Fintype ι]`: finitely many branches
* `V`, `[AddCommMonoid V]`, `[Module ℝ V]`: the values (implicit)
* `N`: the number of humans
* `s`: the specification
* `l`: the root
* `b`: the branch
* `m`: the number of events left
* `c`: the fuel beyond `m`
* `F`: the function of the histories

The result is `((world N s).pathLaw pol (m + c) (node l b m)).expect F = F (chain l b m)`. -/
theorem expect_pathLaw_node {ι : Type} [Fintype ι] {V : Type} [AddCommMonoid V] [Module ℝ V]
    (N : ℕ) (s : Spec ι) (l : Bool) (b : ι) (m c : ℕ) (F : List (Move (sig N) (St ι)) → V) :
    ((world N s).pathLaw pol (m + c) (St.node l b m)).expect F = F (chain l b m) := by
  induction m generalizing F with
  | zero => rw [pathLaw_leaf, FinDist.expect_pure, chain]
  | succ m ih =>
    have ht : (world N s).isTerminal (St.node l b (m + 1)) = false := rfl
    rw [show m + 1 + c = (m + c) + 1 by ring, EventGameForm.pathLaw, ht]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [FinDist.expect_bind, expect_moveLaw_node, FinDist.expect_map]
    exact ih fun t => F (mStep l b m :: t)

/-- The expectation over the histories from `root l`: the branch `b` with the probability
`s.p l b`, then its chain.

* `ι`: the type of the branches (implicit)
* `[Fintype ι]`: finitely many branches
* `V`, `[AddCommMonoid V]`, `[Module ℝ V]`: the values (implicit)
* `N`: the number of humans
* `s`: the specification
* `l`: the root
* `F`: the function of the histories

The result is `((world N s).pathLawFrom pol (root l)).expect F =
∑ b, s.p l b • F (mRoot l b (s.k l) :: chain l b (s.k l))`. -/
theorem expect_pathLaw_root {ι : Type} [Fintype ι] {V : Type} [AddCommMonoid V] [Module ℝ V]
    (N : ℕ) (s : Spec ι) (l : Bool) (F : List (Move (sig N) (St ι)) → V) :
    ((world N s).pathLawFrom pol (St.root l)).expect F =
      ∑ b, s.p l b • F (mRoot l b (s.k l) :: chain l b (s.k l)) := by
  have hr : (world N s).rank (St.root l) = s.k l + 1 := rfl
  have ht : (world N s).isTerminal (St.root l) = false := rfl
  rw [EventGameForm.pathLawFrom, hr, EventGameForm.pathLaw, ht]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [FinDist.expect_bind, expect_moveLaw_root]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [FinDist.expect_map]
  exact congrArg _
    (expect_pathLaw_node N s l b (s.k l) 0 fun t => F (mRoot l b (s.k l) :: t))

end TickMulti

end SafeAgents
