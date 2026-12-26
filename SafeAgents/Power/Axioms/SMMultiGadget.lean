import SafeAgents.Power.Axioms.SMIPC01Gadget

/-!
# A gadget with several counted humans and two roots on the SemiMarkov domain

The realisation gadget of `SafeAgents/Power/Axioms/SMIPC01Gadget.lean` has one counted human.
Here the same two-level design carries `N` counted humans and two start states `root false` and
`root true`, each with its own lottery: at `root l` an event of the duration 0 ends at `mid l b`
with the probability `s.p l b`; at `mid l b` an event of the duration `s.D l` ends at `goal l b`
surely.  Every mover of `Mv N` but the chance mover is a player; the counted humans are
`human i`, each with the listed goals `j : Fin n` of the targets `T i j`.

* `SMMulti.sit_adm`: the situation is a member of the timed part of the SemiMarkov domain, for a
  specification that meets its laws and targets that give every human, below each root, a goal
  that contains every state `goal l b`.
* `SMMulti.realise_sit`: for a capability object with the form `SMGACForm` whose values on the
  timed part lie in `[0, 1]`, every two families of profiles `p l i` in `[0, 1]ⁿ`, each with a
  positive entry, are the capabilities of the humans at the two roots: independent coins of the
  biases `q l k` at `root l`, and the targets of `tgt`.
-/

namespace SafeAgents

namespace SMMulti

open Finset

/-! ### The signature, the states and the world -/

/-- **The movers**: the robot, the chance mover, and the humans `human i`, `i : Fin N`.

* `N`: the number of humans

The result is the type of the movers; its constructors are below. -/
inductive Mv (N : ℕ) : Type
  /-- the robot -/
  | robot
  /-- the chance mover, which owns every event -/
  | chance
  /-- the human `i`

  * `i`: the human -/
  | human (i : Fin N)
  deriving DecidableEq

/-- **The states**: the two roots, and below the root `l` the states `mid l b` and `goal l b`.

* `ι`: the type of the branches

The result is the type of the states; its constructors are below. -/
inductive St (ι : Type) : Type
  /-- the root `l`

  * `l`: the root -/
  | root (l : Bool)
  /-- the state where the branch `b` below the root `l` starts

  * `l`: the root
  * `b`: the branch -/
  | mid (l : Bool) (b : ι)
  /-- the terminal state at the end of the branch `b` below the root `l`

  * `l`: the root
  * `b`: the branch -/
  | goal (l : Bool) (b : ι)
  deriving DecidableEq

/-- **The signature**: the movers `Mv N`, one event type, one belief and one action; every event
is owned by the chance mover; the menu is `[()]`.

* `N`: the number of humans

The result is the signature. -/
@[reducible] def sig (N : ℕ) : GameSig where
  M := Mv N
  E := Unit
  B := Unit
  A := Unit
  kind := fun
    | .chance => Kind.chance
    | _ => Kind.player
  owner := fun _ => Mv.chance
  menu := fun _ _ => [()]

/-- **the specification**: the probability of the branch `b` below the root `l`, and the
duration of the second event below the root `l`.

* `ι`: the type of the branches

The result is the type of the specifications; its fields are below. -/
structure Spec (ι : Type) where
  /-- the probability of the branch `b` below the root `l` -/
  p : Bool → ι → ℝ
  /-- the duration of the event at `mid l b` -/
  D : Bool → ℝ

/-- **the laws of a specification**: the probabilities below each root form a probability, and
the durations are not negative.

* `ι`: the type of the branches (implicit)
* `[Fintype ι]`: finitely many branches
* `s`: the specification

The result is a proposition, the conjunction of the fields. -/
structure Spec.WF {ι : Type} [Fintype ι] (s : Spec ι) : Prop where
  /-- the probabilities are not negative -/
  p_nonneg : ∀ l b, 0 ≤ s.p l b
  /-- they sum to 1 below each root -/
  p_sum : ∀ l, ∑ b, s.p l b = 1
  /-- the durations are not negative -/
  D_nonneg : ∀ l, 0 ≤ s.D l

variable {ι : Type}

/-- **the time at the states**: 0 at the roots and at `mid l b`, `s.D l` at `goal l b`.

* `ι`: the type of the branches (implicit)
* `s`: the specification
* `x`: the state

The result is the time at `x`. -/
def Spec.time (s : Spec ι) : St ι → ℝ
  | .root _ => 0
  | .mid _ _ => 0
  | .goal l _ => s.D l

/-- **the event times**: 0 at the roots, `s.D l` at `mid l b` and `goal l b`.

* `ι`: the type of the branches (implicit)
* `s`: the specification
* `x`: the state

The result is the event time at `x`. -/
def Spec.etime (s : Spec ι) : St ι → ℝ
  | .root _ => 0
  | .mid l _ => s.D l
  | .goal l _ => s.D l

variable [Fintype ι]

/-- **The world model**: at `root l` the event `()` starts surely and lands at `mid l b` with the
probability `s.p l b`; at `mid l b` it lands at `goal l b` surely; a move waits the difference of
the times of its ends; every move ends an event; the ranks are 2, 1 and 0.

* `ι`: the type of the branches (implicit)
* `[Fintype ι]`: finitely many branches
* `N`: the number of humans
* `s`: the specification

The result is the world model over ℝ. -/
noncomputable def world (N : ℕ) (s : Spec ι) : WorldModel (sig N) (St ι) ℝ where
  info := fun _ _ => ()
  pre := fun
    | .root l => FinDist.pure ((), St.root l)
    | .mid l b => FinDist.pure ((), St.mid l b)
    | _ => FinDist.zero
  land := fun _ y _ => match y with
    | .root l => ⟨(univ : Finset ι).toList.map fun b => (St.mid l b, s.p l b)⟩
    | .mid l b => ⟨[(St.goal l b, 1)]⟩
    | _ => FinDist.zero
  hold := fun m => WaitLaw.fixed (s.time m.dst - s.time m.src)
  wp := fun _ _ => true
  rank := fun
    | .root _ => 2
    | .mid _ _ => 1
    | _ => 0
  importance := FinDist.zero

/-- The move from `root l` to `mid l b`.

* `ι`: the type of the branches (implicit)
* `N`: the number of humans (implicit)
* `l`: the root
* `b`: the branch

The result is the move. -/
def mRoot {N : ℕ} (l : Bool) (b : ι) : Move (sig N) (St ι) :=
  ⟨St.root l, (), St.root l, (), St.mid l b⟩

/-- The move from `mid l b` to `goal l b`.

* `ι`: the type of the branches (implicit)
* `N`: the number of humans (implicit)
* `l`: the root
* `b`: the branch

The result is the move. -/
def mGoal {N : ℕ} (l : Bool) (b : ι) : Move (sig N) (St ι) :=
  ⟨St.mid l b, (), St.mid l b, (), St.goal l b⟩

/-- Every move is `mRoot l b` or `mGoal l b`.

* `ι`: the type of the branches (implicit)
* `[Fintype ι]`: finitely many branches
* `N`: the number of humans (implicit)
* `s`: the specification (implicit)
* `m`: the move (implicit)
* `hm`: `m` is a move of `world N s`

The result is that `m` is `mRoot l b` or `mGoal l b` for some `l` and `b`. -/
theorem isMove_cases {N : ℕ} {s : Spec ι} {m : Move (sig N) (St ι)}
    (hm : (world N s).IsMove m) : ∃ l b, m = mRoot l b ∨ m = mGoal l b := by
  obtain ⟨src, e, y, a, dst⟩ := m
  obtain ⟨hpre, -, hland⟩ := hm
  cases e
  cases a
  cases src with
  | root l =>
    have hy : y = St.root l := congrArg Prod.snd (FinDist.Charges.of_pure hpre)
    subst hy
    obtain ⟨w, hw, -⟩ := hland
    simp only [world, List.mem_map, Prod.mk.injEq] at hw
    obtain ⟨b, -, rfl, -⟩ := hw
    exact ⟨l, b, Or.inl rfl⟩
  | mid l b =>
    have hy : y = St.mid l b := congrArg Prod.snd (FinDist.Charges.of_pure hpre)
    subst hy
    obtain ⟨w, hw, -⟩ := hland
    simp only [world, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hw
    obtain ⟨rfl, -⟩ := hw
    exact ⟨l, b, Or.inr rfl⟩
  | goal l b => exact (SMGadget.not_charges_zero hpre).elim

/-- Every move lowers the rank.

* `ι`: the type of the branches (implicit)
* `[Fintype ι]`: finitely many branches
* `N`: the number of humans
* `s`: the specification

The result is `(world N s).toEventGameForm.RankLaw`. -/
theorem rankLaw (N : ℕ) (s : Spec ι) : (world N s).toEventGameForm.RankLaw := by
  intro m hm
  obtain ⟨l, b, rfl | rfl⟩ := isMove_cases hm <;> simp [world, mRoot, mGoal]

/-- The event game form is well formed, for a specification that meets its laws.

* `ι`: the type of the branches (implicit)
* `[Fintype ι]`: finitely many branches
* `N`: the number of humans (implicit)
* `s`: the specification (implicit)
* `hs`: `s` meets its laws

The result is `(world N s).toEventGameForm.WF`. -/
theorem gameWF {N : ℕ} {s : Spec ι} (hs : s.WF) : (world N s).toEventGameForm.WF where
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
    | root l =>
      have hy := FinDist.Charges.of_pure hp
      simp only [Prod.mk.injEq] at hy
      obtain ⟨-, rfl⟩ := hy
      refine ⟨fun q hq => ?_, ?_⟩
      · simp only [world, List.mem_map] at hq
        obtain ⟨b, -, rfl⟩ := hq
        exact hs.p_nonneg l b
      · simp only [world, FinDist.mass, List.map_map, Function.comp_def]
        rw [Finset.sum_map_toList]
        exact hs.p_sum l
    | mid l b =>
      have hy := FinDist.Charges.of_pure hp
      simp only [Prod.mk.injEq] at hy
      obtain ⟨-, rfl⟩ := hy
      refine ⟨fun q hq => ?_, ?_⟩
      · simp only [world, List.mem_singleton] at hq
        subst hq
        norm_num
      · simp [world, FinDist.mass]
    | goal l b => exact (SMGadget.not_charges_zero hp).elim
  rank_lt := rankLaw N s
  hold_wf := by
    intro m hm
    have hd : 0 ≤ s.time m.dst - s.time m.src := by
      obtain ⟨l, b, rfl | rfl⟩ := isMove_cases hm <;>
        simp [Spec.time, mRoot, mGoal, hs.D_nonneg l]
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
def Tm {N n : ℕ} (T : Fin N → Fin n → St ι → Bool) : Mv N → Fin n → St ι → Bool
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
noncomputable def record (N n : ℕ) (T : Fin N → Fin n → St ι → Bool) :
    HumanModel (sig N) (GoalSet (Fin n) (Fin n) (St ι) ℝ) (Fin n) (St ι) ℝ where
  own := fun i => decide (i = Mv.robot)
  relevant := fun _ => (List.finRange N).map Mv.human
  goals := fun h => GoalSet.listed (List.finRange n) (Tm T h) fun _ => 1
  cond := fun _ _ _ _ => FinDist.zero
  joint := fun _ _ => FinDist.zero
  weight := fun _ => 1

variable [DecidableEq ι]

/-- **The timed situation**: the world model `world N s`, the record `record N n T`, the robot
`robot`, the humans `human i`; every state is a start state; the times `s.time` and `s.etime`;
the profile plays `()`.

* `ι`: the type of the branches (implicit)
* `[Fintype ι]`, `[DecidableEq ι]`: finitely many branches, with decidable equality
* `N`: the number of humans
* `s`: the specification
* `n`: the number of goals of each human
* `T`: the targets

The result is the timed situation over ℝ. -/
@[reducible] noncomputable def sit (N : ℕ) (s : Spec ι) (n : ℕ)
    (T : Fin N → Fin n → St ι → Bool) : TimedSit ℝ where
  S := sig N
  X := St ι
  Γ := Fin n
  decX := inferInstance
  W := world N s
  H := record N n T
  r := Mv.robot
  humans := (List.finRange N).map Mv.human
  start := fun _ => true
  π := fun _ _ => FinDist.pure ()
  t := s.time
  τ := s.etime

omit [Fintype ι] [DecidableEq ι] in
/-- The humans are listed without repetitions.

* `N`: the number of humans

The result is `((List.finRange N).map Mv.human).Nodup`. -/
theorem humans_nodup (N : ℕ) : ((List.finRange N).map Mv.human).Nodup :=
  (List.nodup_finRange N).map fun _ _ h => Mv.human.inj h

omit [DecidableEq ι] in
/-- The record is well formed.

* `ι`: the type of the branches (implicit)
* `[Fintype ι]`: finitely many branches
* `N`: the number of humans
* `s`: the specification
* `n`: the number of goals of each human
* `T`: the targets

The result is `(record N n T).WF (world N s).toEventGameForm GoalSet.toGoalFamily`. -/
theorem recordWF (N : ℕ) (s : Spec ι) (n : ℕ) (T : Fin N → Fin n → St ι → Bool) :
    (record N n T).WF (world N s).toEventGameForm GoalSet.toGoalFamily where
  own_player := by intro i hi; cases i <;> simp_all [record, sig]
  relevant_nodup := by intro _; exact humans_nodup N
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

omit [Fintype ι] [DecidableEq ι] in
/-- The goal sets of every mover are well formed.

* `ι`: the type of the branches (implicit)
* `N`: the number of humans
* `n`: the number of goals of each human
* `T`: the targets
* `h`: the mover

The result is `((record N n T).goals h).WF`. -/
theorem goals_wf (N n : ℕ) (T : Fin N → Fin n → St ι → Bool) (h : Mv N) :
    ((record N n T).goals h).WF where
  volume_pos := by intro _ _; simp [record, GoalSet.listed]
  aims_reach := by intro _ _ _ _; simp [record, GoalSet.listed]
  aims_waypoints := by intro _ _ _ hm; simp [record, GoalSet.listed] at hm

/-- The situation meets the clauses of the SemiMarkov domain, for a specification that meets its
laws.

* `ι`: the type of the branches (implicit)
* `[Fintype ι]`, `[DecidableEq ι]`: finitely many branches, with decidable equality
* `N`: the number of humans (implicit)
* `s`: the specification (implicit)
* `n`: the number of goals of each human (implicit)
* `T`: the targets (implicit)
* `hs`: `s` meets its laws

The result is `IsSemiMarkov` of the world model, the record, the robot, the humans and the start
states of `sit N s n T`. -/
theorem isSemiMarkov {N : ℕ} {s : Spec ι} {n : ℕ} {T : Fin N → Fin n → St ι → Bool}
    (hs : s.WF) :
    IsSemiMarkov (sit N s n T).W (sit N s n T).H (sit N s n T).r (sit N s n T).humans
      (sit N s n T).start where
  gameWF := gameWF hs
  dataWF := ⟨recordWF N s n T, fun h _ => goals_wf N n T h⟩
  flat := by intro _ h hh g _; simp [sit, record, GoalSet.listed]
  posWeights := by intro _ _ _; simp [sit, record]
  robot := by intro i; cases i <;> simp [sit, record]
  relevant_eq := by intro _; rfl
  listed := by intro h _; exact ⟨_, _, _, rfl⟩
  reach := by intro h _ g _; exact ⟨_, rfl⟩
  starts := ⟨fun _ _ _ => rfl, fun _ _ hw => by simp [sit, world] at hw⟩
  sub := fun _ _ hw => by simp [sit, world] at hw

/-- The profile of the situation is a policy.

* `ι`: the type of the branches (implicit)
* `[Fintype ι]`, `[DecidableEq ι]`: finitely many branches, with decidable equality
* `N`: the number of humans
* `s`: the specification
* `n`: the number of goals of each human
* `T`: the targets

The result is `(sit N s n T).π.IsPolicy`. -/
theorem isPolicy (N : ℕ) (s : Spec ι) (n : ℕ) (T : Fin N → Fin n → St ι → Bool) :
    (sit N s n T).π.IsPolicy := by
  refine ⟨fun e b a _ => ?_, fun e b _ => ?_⟩
  · exact List.mem_singleton.2 rfl
  · exact FinDist.isProb_pure _

/-- The situation is timed, with the times `s.time` and the event times `s.etime`, for a
specification that meets its laws.

* `ι`: the type of the branches (implicit)
* `[Fintype ι]`, `[DecidableEq ι]`: finitely many branches, with decidable equality
* `N`: the number of humans (implicit)
* `s`: the specification (implicit)
* `n`: the number of goals of each human (implicit)
* `T`: the targets (implicit)
* `hs`: `s` meets its laws

The result is `(sit N s n T).W.toEventGameForm.Timed WaitLaw.fixed (sit N s n T).t
(sit N s n T).τ`. -/
theorem timed {N : ℕ} {s : Spec ι} {n : ℕ} {T : Fin N → Fin n → St ι → Bool} (hs : s.WF) :
    (sit N s n T).W.toEventGameForm.Timed WaitLaw.fixed (sit N s n T).t (sit N s n T).τ where
  time := fun _ _ => ⟨fun _ => rfl, fun hw => by simp [sit, world] at hw⟩
  events := by
    refine ⟨fun m hm _ => ?_, fun _ _ hw => by simp [sit, world] at hw, fun x p hp => ?_⟩
    · obtain ⟨l, b, rfl | rfl⟩ := isMove_cases hm <;>
        simp [sit, Spec.time, Spec.etime, mRoot, mGoal]
    · cases x with
      | root l =>
        have := FinDist.Charges.of_pure hp
        subst this
        simp [Spec.time, Spec.etime]
      | mid l b =>
        have := FinDist.Charges.of_pure hp
        subst this
        simp [Spec.time, Spec.etime, hs.D_nonneg l]
      | goal l b => exact (SMGadget.not_charges_zero hp).elim

/-! ### The laws of the histories -/

omit [Fintype ι] [DecidableEq ι] in
/-- The policy: the action `()` at every event.

* `ι`: the type of the branches (implicit)
* `N`: the number of humans (implicit)

The result is the state policy. -/
def pol {N : ℕ} : StatePolicy (sig N) (St ι) ℝ := fun _ _ => FinDist.pure ()

omit [DecidableEq ι] in
/-- The policy `pol` plays on the menu.

* `ι`: the type of the branches (implicit)
* `[Fintype ι]`: finitely many branches
* `N`: the number of humans
* `s`: the specification

The result is `pol.OnMenu (world N s).toEventGameForm`. -/
theorem pol_onMenu (N : ℕ) (s : Spec ι) :
    (pol : StatePolicy (sig N) (St ι) ℝ).OnMenu (world N s).toEventGameForm :=
  fun _ _ _ _ => List.mem_singleton.2 rfl

omit [DecidableEq ι] in
/-- The expectation over the moves from `root l`: the branch `b` with the probability `s.p l b`.

* `ι`: the type of the branches (implicit)
* `[Fintype ι]`: finitely many branches
* `V`: the type of the values (implicit)
* `[AddCommMonoid V]`, `[Module ℝ V]`: the values form a module over ℝ
* `N`: the number of humans
* `s`: the specification
* `l`: the root
* `F`: the function of the moves

The result is `((world N s).moveLaw pol (root l)).expect F = ∑ b, s.p l b • F (mRoot l b)`. -/
theorem expect_moveLaw_root {V : Type} [AddCommMonoid V] [Module ℝ V] (N : ℕ) (s : Spec ι)
    (l : Bool) (F : Move (sig N) (St ι) → V) :
    ((world N s).moveLaw pol (St.root l)).expect F = ∑ b, s.p l b • F (mRoot l b) := by
  simp only [EventGameForm.moveLaw, FinDist.expect_bind, FinDist.expect_map]
  simp only [world, pol, FinDist.expect_pure]
  simp only [FinDist.expect, List.map_map, Function.comp_def]
  rw [Finset.sum_map_toList]
  rfl

omit [DecidableEq ι] in
/-- The expectation over the moves from `mid l b`: the move `mGoal l b` surely.

* `ι`: the type of the branches (implicit)
* `[Fintype ι]`: finitely many branches
* `V`: the type of the values (implicit)
* `[AddCommMonoid V]`, `[Module ℝ V]`: the values form a module over ℝ
* `N`: the number of humans
* `s`: the specification
* `l`: the root
* `b`: the branch
* `F`: the function of the moves

The result is `((world N s).moveLaw pol (mid l b)).expect F = F (mGoal l b)`. -/
theorem expect_moveLaw_mid {V : Type} [AddCommMonoid V] [Module ℝ V] (N : ℕ) (s : Spec ι)
    (l : Bool) (b : ι) (F : Move (sig N) (St ι) → V) :
    ((world N s).moveLaw pol (St.mid l b)).expect F = F (mGoal l b) := by
  simp only [EventGameForm.moveLaw, FinDist.expect_bind, FinDist.expect_map]
  simp only [world, pol, FinDist.expect_pure]
  simp [FinDist.expect, mGoal]

omit [DecidableEq ι] in
/-- The expectation over the histories from `root l`.

* `ι`: the type of the branches (implicit)
* `[Fintype ι]`: finitely many branches
* `V`: the type of the values (implicit)
* `[AddCommMonoid V]`, `[Module ℝ V]`: the values form a module over ℝ
* `N`: the number of humans
* `s`: the specification
* `l`: the root
* `F`: the function of the histories

The result is `((world N s).pathLawFrom pol (root l)).expect F =
∑ b, s.p l b • F [mRoot l b, mGoal l b]`. -/
theorem expect_pathLaw_root {V : Type} [AddCommMonoid V] [Module ℝ V] (N : ℕ) (s : Spec ι)
    (l : Bool) (F : List (Move (sig N) (St ι)) → V) :
    ((world N s).pathLawFrom pol (St.root l)).expect F =
      ∑ b, s.p l b • F [mRoot l b, mGoal l b] := by
  have hr : (world N s).rank (St.root l) = 1 + 1 := rfl
  have ht : (world N s).isTerminal (St.root l) = false := rfl
  rw [EventGameForm.pathLawFrom, hr, EventGameForm.pathLaw, ht]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [FinDist.expect_bind, expect_moveLaw_root]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [FinDist.expect_map]
  have hr' : (world N s).rank (St.mid l b) = 0 + 1 := rfl
  have ht' : (world N s).isTerminal (St.mid l b) = false := rfl
  congr 1
  show ((world N s).pathLaw pol (1) (St.mid l b)).expect _ = _
  rw [show (1 : ℕ) = 0 + 1 from rfl, EventGameForm.pathLaw, ht']
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [FinDist.expect_bind, expect_moveLaw_mid]
  simp [EventGameForm.pathLaw, FinDist.expect_map, mGoal]

/-! ### The capabilities -/

/-- The capability of the record is the goal-attainment capability under `pol`.

* `ι`: the type of the branches (implicit)
* `[Fintype ι]`, `[DecidableEq ι]`: finitely many branches, with decidable equality
* `N`: the number of humans
* `s`: the specification
* `n`: the number of goals of each human
* `T`: the targets
* `w`: the weights of the moves
* `i`: the human
* `cont`: the continuation values
* `j`: the goal
* `x`: the state

The result is the equality of `(sit N s n T).H.cap` with `gac` of `T i j` under `pol`. -/
theorem cap_eq (N : ℕ) (s : Spec ι) (n : ℕ) (T : Fin N → Fin n → St ι → Bool)
    (w : Move (sig N) (St ι) → ℝ) (i : Fin N) (cont : St ι → ℕ → ℝ) (j : Fin n) (x : St ι) :
    (sit N s n T).H.cap (sit N s n T).W.toEventGameForm w (sit N s n T).π (Mv.human i) cont j x
      = (world N s).gac w pol (T i j) (fun y => cont y 0) x := rfl

omit [DecidableEq ι] in
/-- The goal-attainment capability with the weight 1 of a goal that contains `goal l b` is 1 at
`mid l b`.

* `ι`: the type of the branches (implicit)
* `[Fintype ι]`: finitely many branches
* `N`: the number of humans
* `s`: the specification
* `g`: the target
* `l`: the root
* `b`: the branch
* `hg`: `g` contains `goal l b`

The result is `(world N s).gacBelow (fun _ => 1) pol g (fun _ => 0) (mid l b) = 1`. -/
theorem gacBelow_mid (N : ℕ) (s : Spec ι) (g : St ι → Bool) (l : Bool) (b : ι)
    (hg : g (St.goal l b) = true) :
    (world N s).gacBelow (fun _ => 1) pol g (fun _ => 0) (St.mid l b) = 1 := by
  rw [EventGameForm.gacBelow_eq _ (rankLaw N s) _ pol (pol_onMenu N s), EventGameForm.moveLawAt,
    FinDist.expect_reweight, expect_moveLaw_mid]
  have hT : (world N s).isTerminal (St.mid l b) = false := rfl
  have h1 : (world N s).hit g (mGoal l b) = true := by
    simp [EventGameForm.hit, mGoal, world, hg]
  simp only [hT, h1, Bool.false_eq_true, ↓reduceIte, smul_eq_mul, mul_one, zero_add]

/-- **Weak coverage**: if every human has, below each root, a goal that contains every state
`goal l b`, that goal has a positive capability with the weight 1 at every state below the root.

* `ι`: the type of the branches (implicit)
* `[Fintype ι]`, `[DecidableEq ι]`: finitely many branches, with decidable equality
* `N`: the number of humans (implicit)
* `s`: the specification (implicit)
* `n`: the number of goals of each human (implicit)
* `T`: the targets (implicit)
* `hs`: `s` meets its laws
* `hcov`: for every human `i` and root `l` a goal `j` of `i` contains every `goal l b`

The result is `WeakCoverage` of `sit N s n T` at its start states. -/
theorem weakCoverage {N : ℕ} {s : Spec ι} {n : ℕ} {T : Fin N → Fin n → St ι → Bool}
    (hs : s.WF) (hcov : ∀ i l, ∃ j, ∀ b, T i j (St.goal l b) = true) :
    WeakCoverage (sit N s n T).W (sit N s n T).H (sit N s n T).π (sit N s n T).humans
      (sit N s n T).start := by
  intro h hh x _
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 hh
  have key : ∀ l, ∃ j : Fin n, j ∈ List.finRange n ∧
      ∀ y, (y = St.root l ∨ ∃ b, y = St.mid l b ∨ y = St.goal l b) →
        0 < (world N s).gac (fun _ => 1) pol (T i j) (fun _ => 0) y := by
    intro l
    obtain ⟨j, hj⟩ := hcov i l
    refine ⟨j, List.mem_finRange j, fun y hy => ?_⟩
    rw [EventGameForm.gac]
    rcases hy with rfl | ⟨b, rfl | rfl⟩
    · by_cases hr : T i j (St.root l) = true
      · simp [hr]
      · simp only [hr, Bool.false_eq_true, ↓reduceIte]
        rw [EventGameForm.gacBelow_eq _ (rankLaw N s) _ pol (pol_onMenu N s),
          EventGameForm.moveLawAt, FinDist.expect_reweight, expect_moveLaw_root]
        have hT : (world N s).isTerminal (St.root l) = false := rfl
        have hv : ∀ b, (if (world N s).hit (T i j) (mRoot l b) = true then (1 : ℝ) else
            (world N s).gacBelow (fun _ => 1) pol (T i j) (fun _ => 0)
              (mRoot (N := N) l b).dst) = 1 := by
          intro b
          split_ifs
          · rfl
          · exact gacBelow_mid N s (T i j) l b (hj b)
        simp only [hT, Bool.false_eq_true, ↓reduceIte, smul_eq_mul, mul_one, hv, hs.p_sum l]
        norm_num
    · by_cases hm : T i j (St.mid l b) = true
      · simp [hm]
      · simp only [hm, Bool.false_eq_true, ↓reduceIte]
        rw [gacBelow_mid N s (T i j) l b (hj b)]
        norm_num
    · simp [hj b]
  cases x with
  | root l =>
    obtain ⟨j, hj, hp⟩ := key l
    exact ⟨j, hj, hp _ (Or.inl rfl)⟩
  | mid l b =>
    obtain ⟨j, hj, hp⟩ := key l
    exact ⟨j, hj, hp _ (Or.inr ⟨b, Or.inl rfl⟩)⟩
  | goal l b =>
    obtain ⟨j, hj, hp⟩ := key l
    exact ⟨j, hj, hp _ (Or.inr ⟨b, Or.inr rfl⟩)⟩

/-- **The situation is a member of the timed part of the SemiMarkov domain**, for a specification
that meets its laws and targets that give every human, below each root, a goal that contains
every state `goal l b`.

* `ι`: the type of the branches (implicit)
* `[Fintype ι]`, `[DecidableEq ι]`: finitely many branches, with decidable equality
* `N`: the number of humans (implicit)
* `s`: the specification (implicit)
* `n`: the number of goals of each human (implicit)
* `T`: the targets (implicit)
* `hs`: `s` meets its laws
* `hcov`: for every human `i` and root `l` a goal `j` of `i` contains every `goal l b`

The result is `(sit N s n T).Adm`. -/
theorem sit_adm {N : ℕ} {s : Spec ι} {n : ℕ} {T : Fin N → Fin n → St ι → Bool} (hs : s.WF)
    (hcov : ∀ i l, ∃ j, ∀ b, T i j (St.goal l b) = true) : (sit N s n T).Adm :=
  ⟨⟨isSemiMarkov hs, isPolicy N s n T, weakCoverage hs hcov⟩, timed hs⟩

/-- **The expectation over the hitting time of a goal at `root l`**, for a target that does not
contain `root l`: the branch `b` with the probability `s.p l b`; the hit is at `mid l b` (time
0), at `goal l b` (time `s.D l`), or none.

* `ι`: the type of the branches (implicit)
* `[Fintype ι]`, `[DecidableEq ι]`: finitely many branches, with decidable equality
* `N`: the number of humans
* `s`: the specification
* `n`: the number of goals of each human
* `T`: the targets
* `i`: the human
* `j`: the goal
* `l`: the root
* `hr`: the target does not contain `root l`
* `F`: the function of the hitting times

The result is the expectation of `F` under `(sit N s n T).hitTimeLaw (human i) j (root l)`, as
a sum over the branches. -/
theorem expect_hitTimeLaw_root (N : ℕ) (s : Spec ι) (n : ℕ) (T : Fin N → Fin n → St ι → Bool)
    (i : Fin N) (j : Fin n) (l : Bool) (hr : T i j (St.root l) = false) (F : Option ℝ → ℝ) :
    ((sit N s n T).hitTimeLaw (Mv.human i) j (St.root l)).expect F =
      ∑ b, s.p l b * F (if T i j (St.mid l b) then some 0 else
        if T i j (St.goal l b) then some (s.D l) else none) := by
  rw [TimedSit.hitTimeLaw, FinDist.expect_map]
  show ((world N s).pathLawFrom pol (St.root l)).expect _ = _
  rw [expect_pathLaw_root]
  refine Finset.sum_congr rfl fun b _ => ?_
  have htg : (sit N s n T).target (Mv.human i) j = T i j := rfl
  simp only [htg, smul_eq_mul]
  congr 2
  by_cases hm : T i j (St.mid l b) = true
  · simp [EventGameForm.hitTimeIn, EventGameForm.startSeq, mRoot, mGoal, world, hr, hm,
      Spec.time]
  · by_cases hg : T i j (St.goal l b) = true
    · simp [EventGameForm.hitTimeIn, EventGameForm.startSeq, mRoot, mGoal, world, hr, hm, hg,
        Spec.time]
    · simp [EventGameForm.hitTimeIn, EventGameForm.startSeq, mRoot, mGoal, world, hr, hm, hg]

/-! ### The coins and the realisation -/

section Coins

variable {κ : Type} [Fintype κ] [DecidableEq κ]

omit [DecidableEq ι] in
/-- **the law of independent coins** of the biases `q`, indexed by a finite type: the
probability of the outcome `b`, `∏ₖ (b k ? q k : 1 − q k)`.

* `κ`: the type of the coins (implicit)
* `[Fintype κ]`, `[DecidableEq κ]`: finitely many coins, with decidable equality
* `q`: the biases
* `b`: the outcome

The result is the probability of `b`. -/
noncomputable def coins (q : κ → ℝ) (b : κ → Bool) : ℝ :=
  ∏ k, if b k then q k else 1 - q k

omit [DecidableEq ι] in
/-- The law of the coins is a probability.

* `κ`: the type of the coins (implicit)
* `[Fintype κ]`, `[DecidableEq κ]`: finitely many coins, with decidable equality
* `q`: the biases

The result is `∑ b, coins q b = 1`. -/
theorem sum_coins (q : κ → ℝ) : ∑ b, coins q b = 1 := by
  unfold coins
  rw [← Fintype.prod_sum (fun k (x : Bool) => if x then q k else 1 - q k)]
  simp

omit [DecidableEq ι] in
/-- The coin `j` shows `true` with the probability `q j`.

* `κ`: the type of the coins (implicit)
* `[Fintype κ]`, `[DecidableEq κ]`: finitely many coins, with decidable equality
* `q`: the biases
* `j`: the coin

The result is `∑ b, coins q b * (if b j then 1 else 0) = q j`. -/
theorem sum_coins_ind (q : κ → ℝ) (j : κ) :
    ∑ b, coins q b * (if b j then 1 else 0) = q j := by
  have hprod : ∀ b : κ → Bool, coins q b * (if b j then 1 else 0) =
      ∏ k, (if k = j then (if b k then q k else 0) else (if b k then q k else 1 - q k)) := by
    intro b
    unfold coins
    by_cases hb : b j = true
    · simp only [hb, ↓reduceIte, mul_one]
      refine Finset.prod_congr rfl fun k _ => ?_
      by_cases hk : k = j
      · subst hk; simp [hb]
      · simp [hk]
    · simp only [hb, Bool.false_eq_true, ↓reduceIte, mul_zero]
      rw [eq_comm]
      refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
      simp [hb]
  simp only [hprod]
  rw [← Fintype.prod_sum (fun k (x : Bool) =>
    if k = j then (if x then q k else 0) else (if x then q k else 1 - q k))]
  simp only [Fintype.sum_bool, ↓reduceIte]
  rw [Finset.prod_eq_single j]
  · simp
  · intro k _ hk
    simp [hk]
  · intro h
    exact absurd (Finset.mem_univ j) h

omit [DecidableEq ι] [DecidableEq κ] in
/-- For biases in `[0, 1]` the probabilities of the coins are not negative.

* `κ`: the type of the coins (implicit)
* `[Fintype κ]`: finitely many coins
* `q`: the biases (implicit)
* `hq`: the biases lie in `[0, 1]`
* `b`: the outcome

The result is `0 ≤ coins q b`. -/
theorem coins_nonneg {q : κ → ℝ} (hq : ∀ k, q k ∈ Set.Icc (0 : ℝ) 1) (b : κ → Bool) :
    0 ≤ coins q b :=
  Finset.prod_nonneg fun k _ => by
    split_ifs
    · exact (hq k).1
    · exact sub_nonneg.2 (hq k).2

omit [DecidableEq ι] [DecidableEq κ] in
/-- **A lower bound in `(0, 1)` below the positive entries** of a family in `[0, 1]`.

* `κ`: the index type (implicit)
* `[Fintype κ]`: a finite index type
* `y`: the family
* `hy`: its entries lie in `[0, 1]`

The result is some `c` with `0 < c < 1` below every positive entry. -/
theorem exists_lower (y : κ → ℝ) (hy : ∀ k, y k ∈ Set.Icc (0 : ℝ) 1) :
    ∃ c : ℝ, 0 < c ∧ c < 1 ∧ ∀ k, 0 < y k → c < y k := by
  classical
  by_cases hpos : ∃ k, 0 < y k
  · obtain ⟨k₀, hk₀⟩ := hpos
    set S := Finset.univ.filter fun k => 0 < y k with hS
    have hne : S.Nonempty := ⟨k₀, by simp [hS, hk₀]⟩
    have hm : 0 < S.inf' hne y := (Finset.lt_inf'_iff hne).2 fun k hk => by
      simpa [hS] using hk
    have hle : ∀ k, 0 < y k → S.inf' hne y ≤ y k := fun k hk =>
      Finset.inf'_le _ (by simp [hS, hk])
    refine ⟨S.inf' hne y / 2, half_pos hm, ?_, fun k hk => ?_⟩
    · have := (hle k₀ hk₀).trans (hy k₀).2
      linarith
    · have := hle k hk
      linarith
  · exact ⟨1 / 2, by norm_num, by norm_num, fun k hk => absurd ⟨k, hk⟩ hpos⟩

end Coins

/-- **the specification of the realisation**: below the root `l`, the coins of the biases `q l`
and the duration `D l`.

* `κ`: the type of the coins (implicit)
* `[Fintype κ]`, `[DecidableEq κ]`: finitely many coins, with decidable equality
* `q`: the biases at each root
* `D`: the durations at each root

The result is the specification over the branches `κ → Bool`. -/
noncomputable def spec {κ : Type} [Fintype κ] [DecidableEq κ] (q : Bool → κ → ℝ)
    (D : Bool → ℝ) : Spec (κ → Bool) :=
  ⟨fun l => coins (q l), D⟩

/-- The specification meets its laws, for biases in `[0, 1]` and durations `D l ≥ 0`.

* `κ`: the type of the coins (implicit)
* `[Fintype κ]`, `[DecidableEq κ]`: finitely many coins, with decidable equality
* `q`: the biases (implicit)
* `D`: the durations (implicit)
* `hq`: the biases lie in `[0, 1]`
* `hD`: the durations are not negative

The result is `(spec q D).WF`. -/
theorem spec_wf {κ : Type} [Fintype κ] [DecidableEq κ] {q : Bool → κ → ℝ} {D : Bool → ℝ}
    (hq : ∀ l k, q l k ∈ Set.Icc (0 : ℝ) 1) (hD : ∀ l, 0 ≤ D l) : (spec q D).WF where
  p_nonneg := fun l => coins_nonneg (hq l)
  p_sum := fun l => sum_coins (q l)
  D_nonneg := hD

/-- **the targets of the realisation**: for the goal `j` of the human `i` marked positive below
the root `l` (`pos l (i, j)`), the states `mid l b` with `b (i, j)` and every state `goal l b`;
otherwise no state below `l`.

* `N`: the number of humans (implicit)
* `n`: the number of goals of each human (implicit)
* `pos`: the marks
* `i`: the human
* `j`: the goal
* `x`: the state

The result is whether `x` lies in the target. -/
def tgt {N n : ℕ} (pos : Bool → Fin N × Fin n → Bool) (i : Fin N) (j : Fin n) :
    St (Fin N × Fin n → Bool) → Bool
  | .root _ => false
  | .mid l b => pos l (i, j) && b (i, j)
  | .goal l _ => pos l (i, j)

/-- **The gadget realises two families of profiles**, for a capability object with the form
`SMGACForm` whose values on the timed part lie in `[0, 1]`: for `p l (i, j) ∈ [0, 1]`, with a
positive entry for each root `l` and human `i`, at `root l` the goal `j` of the human `i` has the
capability `p l (i, j)` (with `a^(D l) = c l` below every positive `f (p l k)` and
`q l k = (f (p l k) − c l)/(1 − c l)`, as in `SMIPC01.realise_sit`).

* `C`: the capability object (implicit)
* `hF`: `C` has the form `SMGACForm`
* `hmem`: the capabilities of the timed part lie in `[0, 1]`
* `N`: the number of humans (implicit)
* `n`: the number of goals of each human (implicit)
* `p`: the capabilities to realise
* `hp`: they lie in `[0, 1]`
* `hpos`: for each root and human some entry is positive

The result is the existence of biases `q`, durations `D` and marks `pos` such that `spec q D`
meets its laws, the targets `tgt pos` give every human below each root a goal containing every
`goal l b`, and the capabilities at the roots are `p`. -/
theorem realise_sit {C : GACObject ℝ} (hF : SMGACForm C)
    (hmem : ∀ (σ : TimedSit ℝ) (h : σ.S.M) (g : σ.Γ) (x : σ.X), σ.Adm → σ.IsGoal h g →
      σ.start x = true → σ.capv C h g x ∈ Set.Icc (0 : ℝ) 1)
    {N n : ℕ} (p : Bool → Fin N × Fin n → ℝ) (hp : ∀ l k, p l k ∈ Set.Icc (0 : ℝ) 1)
    (hpos : ∀ l i, ∃ j, 0 < p l (i, j)) :
    ∃ (q : Bool → Fin N × Fin n → ℝ) (D : Bool → ℝ) (pos : Bool → Fin N × Fin n → Bool),
      (spec q D).WF ∧ (∀ i l, ∃ j, ∀ b, tgt pos i j (St.goal l b) = true) ∧
      ∀ l i j, (sit N (spec q D) n (tgt pos)).capv C (Mv.human i) j (St.root l) = p l (i, j) := by
  classical
  obtain ⟨f, a, -, hfm, hf0, hf1, ha0, ha1, hform⟩ := hF
  have h0m : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1m : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hy : ∀ l k, f (p l k) ∈ Set.Icc (0 : ℝ) 1 := fun l k =>
    ⟨hf0 ▸ hfm.monotoneOn h0m (hp l k) (hp l k).1, hf1 ▸ hfm.monotoneOn (hp l k) h1m (hp l k).2⟩
  have hypos : ∀ l k, 0 < f (p l k) ↔ 0 < p l k := by
    intro l k
    constructor
    · intro h
      by_contra hn
      have : p l k = 0 := le_antisymm (not_lt.1 hn) (hp l k).1
      rw [this, hf0] at h
      exact lt_irrefl _ h
    · intro h
      rw [← hf0]
      exact hfm h0m (hp l k) h
  have hc : ∀ l, ∃ c : ℝ, 0 < c ∧ c < 1 ∧ ∀ k, 0 < f (p l k) → c < f (p l k) :=
    fun l => exists_lower (fun k => f (p l k)) (hy l)
  choose c hc0 hc1 hcy using hc
  set D : Bool → ℝ := fun l => Real.logb a (c l) with hD
  have haD : ∀ l, Real.rpow a (D l) = c l := fun l => Real.rpow_logb ha0 ha1.ne (hc0 l)
  have hD0 : ∀ l, 0 ≤ D l := by
    intro l
    simp only [hD, Real.logb]
    exact div_nonneg_of_nonpos (Real.log_nonpos (hc0 l).le (hc1 l).le)
      (Real.log_nonpos ha0.le ha1.le)
  set pos : Bool → Fin N × Fin n → Bool := fun l k => decide (0 < p l k) with hpos_def
  set q : Bool → Fin N × Fin n → ℝ :=
    fun l k => if 0 < p l k then (f (p l k) - c l) / (1 - c l) else 0 with hq_def
  have hq : ∀ l k, q l k ∈ Set.Icc (0 : ℝ) 1 := by
    intro l k
    simp only [hq_def]
    split_ifs with hk
    · have h1 := hcy l k ((hypos l k).2 hk)
      have h2 := (hy l k).2
      have h3 := hc1 l
      exact ⟨div_nonneg (by linarith) (by linarith), (div_le_one (by linarith)).2 (by linarith)⟩
    · exact h0m
  have hcov : ∀ i l, ∃ j, ∀ b, tgt pos i j (St.goal l b) = true := by
    intro i l
    obtain ⟨j, hj⟩ := hpos l i
    exact ⟨j, fun b => by simp [tgt, hpos_def, hj]⟩
  set σ := sit N (spec q D) n (tgt pos) with hσ
  have hA : σ.Adm := sit_adm (spec_wf hq hD0) hcov
  have hcap : ∀ l i j, σ.capv C (Mv.human i) j (St.root l) = p l (i, j) := by
    intro l i j
    have hg : σ.IsGoal (Mv.human i) j :=
      ⟨List.mem_map.2 ⟨i, List.mem_finRange i, rfl⟩, (List.mem_finRange j : j ∈ List.finRange n)⟩
    have he := hform σ (Mv.human i) j (St.root l) hA hg rfl
    rw [expect_hitTimeLaw_root N (spec q D) n (tgt pos) i j l rfl] at he
    have hcm := hmem σ (Mv.human i) j (St.root l) hA hg rfl
    by_cases hk : 0 < p l (i, j)
    · have hpj : pos l (i, j) = true := by simp [hpos_def, hk]
      have h1c : 1 - c l ≠ 0 := ne_of_gt (by linarith [hc1 l])
      have hsum : ∑ b, coins (q l) b * (if b (i, j) then (1 : ℝ) else c l) = f (p l (i, j)) := by
        have e : ∀ b : Fin N × Fin n → Bool, coins (q l) b * (if b (i, j) then (1 : ℝ) else c l)
            = c l * coins (q l) b + (1 - c l) * (coins (q l) b * (if b (i, j) then 1 else 0)) := by
          intro b
          split_ifs <;> ring
        simp only [e, Finset.sum_add_distrib, ← Finset.mul_sum, sum_coins, sum_coins_ind]
        simp only [hq_def, hk, ↓reduceIte]
        field_simp
        ring
      refine hfm.injOn hcm (hp l (i, j)) (he.trans (Eq.trans ?_ hsum))
      refine Finset.sum_congr rfl fun b _ => ?_
      by_cases hb : b (i, j) = true
      · simp [spec, tgt, hpj, hb, Real.rpow_zero]
      · have haD' : a ^ D l = c l := haD l
        simp [spec, tgt, hpj, hb, haD']
    · have hpj : pos l (i, j) = false := by simp [hpos_def, hk]
      have hp0 : p l (i, j) = 0 := le_antisymm (not_lt.1 hk) (hp l (i, j)).1
      have hz : f (σ.capv C (Mv.human i) j (St.root l)) = f 0 := by
        rw [he, hf0]
        refine Finset.sum_eq_zero fun b _ => ?_
        simp [spec, tgt, hpj]
      rw [hp0]
      exact hfm.injOn hcm h0m hz
  exact ⟨q, D, pos, spec_wf hq hD0, hcov, hcap⟩

end SMMulti

end SafeAgents
