import SafeAgents.Models.Domains.Operations

/-!
# The Tick domain as a type, and the operations that change states

`TickModel` extends `RoundModel` by the duration of the round that starts at each state (0 or 1
units of time) and the time at each state. Its interpretation is the image of `RoundForm.toGame` in
which the landing of chance has the fixed duration of its round. The operations that add a human, a
state or a copy of a state are written on this type.

Moved from `Trial/Power/TickModel.lean` in Phase A, step 1 (`notes/phase-a-move.md`), with names,
statements, proofs and documentation comments unchanged. Specification: `notes/tick-domain.md`,
Sections 1.2, 2.6 and 3.5.
-/

namespace SafeAgents

/-- **A model of the Tick domain, as a type**: a model of the Round domain with the duration of
the round that starts at each state and the time at each state.  The model of the Round domain
is inherited as the field `toRoundModel`.

* `n`: the number of humans
* `St`: the paper's states
* `Ar`, `Ah`: the robot's and the humans' actions
* `Γ`: the goal labels
* `K`: the scalars

The result is the type of such models. -/
structure TickModel (n : ℕ) (St Ar Ah Γ K : Type) extends RoundModel n St Ar Ah Γ K where
  /-- the duration of the round that starts at a state: `true` for one unit of time, `false`
  for none -/
  dur : St → Bool
  /-- the time at a state -/
  clock : St → ℤ

namespace TickModel

variable {n : ℕ} {St Ar Ah Γ K : Type}

/-- The duration of the round at `s`, as an integer: 1 or 0.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `K`: the number of humans, the states, the robot's and the
  humans' actions, the goal labels and the scalars
* `M`: the model
* `s`: the state

The result is an integer. -/
def durZ (M : TickModel n St Ar Ah Γ K) (s : St) : ℤ := if M.dur s then 1 else 0

/-- The time at a state of the image: the time of the state at which its round began.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `K`: the number of humans, the states, the robot's and the
  humans' actions, the goal labels and the scalars
* `M`: the model
* `x`: a state of the interpretation

The result is an integer. -/
def time (M : TickModel n St Ar Ah Γ K) (x : RoundState St Ar Ah) : ℤ := M.clock x.base

/-- The event time at a pre-event state of the image: the time at which its round ends, the clock
of the state at which the round began plus the duration of the round.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `K`: the number of humans, the states, the robot's and the
  humans' actions, the goal labels and the scalars
* `M`: the model
* `y`: a pre-event state of the interpretation

The result is an integer. -/
def eventTime (M : TickModel n St Ar Ah Γ K) (y : RoundState St Ar Ah) : ℤ :=
  M.clock y.base + M.durZ y.base

/-- **The laws of a model of the Tick domain**: those of a model of the Round domain without
coverage (ruling 59: weak coverage, which reads the robot's policy, takes its place), and the law
of the clock: a transition from `s` lands at the time of `s` plus the duration of its round.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `K`: the number of humans, the states, the robot's and the
  humans' actions, the goal labels and the scalars
* `[Semiring K]`, `[PartialOrder K]`: the arithmetic and order of a probability
* `M`: the model

The result is a proposition, the conjunction of the fields. -/
structure WF [Semiring K] [PartialOrder K] (M : TickModel n St Ar Ah Γ K) : Prop where
  /-- the laws of the form -/
  form : M.toRoundForm.WF
  /-- no goal label of a human is listed twice -/
  goals_nodup : ∀ h, (M.goals h).Nodup
  /-- the believed behaviour under every listed goal is a joint law -/
  cond_joint : ∀ h, ∀ g ∈ M.goals h, M.toRoundForm.IsJoint (M.cond h g)
  /-- so is the believed behaviour when no goal is conditioned on -/
  joint_joint : M.toRoundForm.IsJoint M.joint
  /-- **the law of the clock** -/
  clock_step : ∀ s, M.terminal s = false → ∀ ar ∈ M.robotMenu s, ∀ as,
    M.toRoundForm.JointAction s as → ∀ s', (M.trans s ar as).Charges s' →
      M.clock s' = M.clock s + M.durZ s

variable [DecidableEq St] [DecidableEq Ar] [DecidableEq Ah]

/-- **The interpreted game form**: the image `RoundForm.toGame` of the form, in which the landing
of chance, which ends a round, has the fixed duration of the round, and every other move takes no
time.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `K`: the number of humans, the states, the robot's and the
  humans' actions, the goal labels and the scalars
* `[DecidableEq St]`, `[DecidableEq Ar]`, `[DecidableEq Ah]`: decidable equality of states and
  actions, which the interpreted signature needs
* `[Semiring K]`: the arithmetic of the weights
* `M`: the model

The result is an event game form over the interpreted signature and states. -/
def toGame [Semiring K] (M : TickModel n St Ar Ah Γ K) :
    EventGameForm M.toRoundForm.sig (RoundState St Ar Ah) K :=
  { M.toRoundForm.toGame with
    hold := fun m =>
      if m.e = RoundMover.chance then WaitLaw.fixed (if M.dur m.src.base then 1 else 0)
      else WaitLaw.none }

/-- The world model of a model of the Tick domain: the interpreted form and the weight on the
states at which a round starts.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `K`: the number of humans, the states, the robot's and the
  humans' actions, the goal labels and the scalars
* `[DecidableEq St]`, `[DecidableEq Ar]`, `[DecidableEq Ah]`: decidable equality of states and
  actions, which the interpreted signature needs
* `[Semiring K]`: the arithmetic of the weights
* `M`: the model

The result is a world model. -/
def toWorld [Semiring K] (M : TickModel n St Ar Ah Γ K) :
    WorldModel M.toRoundForm.sig (RoundState St Ar Ah) K :=
  { M.toGame with importance := M.weight.map RoundState.round }

/-- The record of a model of the Tick domain: that of its model of the Round domain.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `K`: the number of humans, the states, the robot's and the
  humans' actions, the goal labels and the scalars
* `[DecidableEq St]`, `[DecidableEq Ar]`, `[DecidableEq Ah]`: decidable equality of states and
  actions, which the interpreted signature needs
* `[Field K]`, `[DecidableEq K]`: the arithmetic of the conditional laws
* `M`: the model

The result is a record with listed goal sets. -/
def toHumanModel [Field K] [DecidableEq K] (M : TickModel n St Ar Ah Γ K) :
    HumanModel M.toRoundForm.sig (GoalSet Γ Γ (RoundState St Ar Ah) K) Γ (RoundState St Ar Ah) K :=
  M.toRoundModel.toHumanModel

/-- The move that ends a round has the fixed duration of the round.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `K`: the number of humans, the states, the robot's and the
  humans' actions, the goal labels and the scalars
* `[DecidableEq St]`, `[DecidableEq Ar]`, `[DecidableEq Ah]`: decidable equality of states and
  actions, which the interpreted signature needs
* `[Semiring K]`: the arithmetic of the weights
* `M`: the model
* `m`: a move of the interpretation
* `h`: the hypothesis that `m` is a waypoint move

The result is `M.toGame.hold m = WaitLaw.fixed (1 or 0)` by the duration of the round. -/
theorem toGame_hold_waypoint [Semiring K] (M : TickModel n St Ar Ah Γ K)
    (m : Move M.toRoundForm.sig (RoundState St Ar Ah)) (h : M.toGame.wp m.e m.y = true) :
    M.toGame.hold m = WaitLaw.fixed (if M.dur m.src.base then 1 else 0) := by
  have : m.e = RoundMover.chance := by simpa [toGame, RoundForm.toGame] using h
  simp [toGame, this]

/-- The sub-moves before it take no time.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `K`: the number of humans, the states, the robot's and the
  humans' actions, the goal labels and the scalars
* `[DecidableEq St]`, `[DecidableEq Ar]`, `[DecidableEq Ah]`: decidable equality of states and
  actions, which the interpreted signature needs
* `[Semiring K]`: the arithmetic of the weights
* `M`: the model
* `m`: a move of the interpretation
* `h`: the hypothesis that `m` is not a waypoint move

The result is `M.toGame.hold m = WaitLaw.none`. -/
theorem toGame_hold_sub [Semiring K] (M : TickModel n St Ar Ah Γ K)
    (m : Move M.toRoundForm.sig (RoundState St Ar Ah)) (h : M.toGame.wp m.e m.y = false) :
    M.toGame.hold m = WaitLaw.none := by
  have : m.e ≠ RoundMover.chance := by simpa [toGame, RoundForm.toGame] using h
  simp [toGame, this]

/-! ### The models of the Round domain -/

/-- **A model of the Round domain with a horizon** `T` as a model of the Tick domain: every round
lasts one unit of time, and the time is minus the number of rounds that remain.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `K`: the number of humans, the states, the robot's and the
  humans' actions, the goal labels and the scalars
* `[DecidableEq St]`, `[DecidableEq Ar]`, `[DecidableEq Ah]`: decidable equality of states and
  actions, which the interpreted signature needs
* `M`: the model of the Round domain
* `T`: the number of rounds that remain at each state

The result is a model of the Tick domain. -/
def ofRound (M : RoundModel n St Ar Ah Γ K) (T : St → ℕ) : TickModel n St Ar Ah Γ K :=
  { M with dur := fun _ => true, clock := fun s => -(T s : ℤ) }

/-- On a model of the Round domain the interpretation is the image of `RoundForm.toGame`.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `K`: the number of humans, the states, the robot's and the
  humans' actions, the goal labels and the scalars
* `[DecidableEq St]`, `[DecidableEq Ar]`, `[DecidableEq Ah]`: decidable equality of states and
  actions, which the interpreted signature needs
* `[Semiring K]`: the arithmetic of the weights
* `M`: the model of the Round domain
* `T`: the horizon

The result is `(ofRound M T).toGame = M.toRoundForm.toGame`. -/
theorem ofRound_toGame [Semiring K] (M : RoundModel n St Ar Ah Γ K) (T : St → ℕ) :
    (ofRound M T).toGame = M.toRoundForm.toGame := by
  simp only [toGame, ofRound, ↓reduceIte]
  rfl

omit [DecidableEq St] [DecidableEq Ar] [DecidableEq Ah] in
/-- A well-formed model of the Round domain with a horizon gives a well-formed model of the Tick
domain.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `K`: the number of humans, the states, the robot's and the
  humans' actions, the goal labels and the scalars
* `[Semiring K]`, `[PartialOrder K]`: the arithmetic and order of a probability
* `M`: the model of the Round domain
* `hM`: the laws of `M`
* `T`: the number of rounds that remain at each state
* `hT`: the hypothesis that `T` is a horizon of the form (`RoundForm.HasHorizon`)

The result is `(ofRound M T).WF`. -/
theorem ofRound_wf [Semiring K] [PartialOrder K] {M : RoundModel n St Ar Ah Γ K} (hM : M.WF)
    {T : St → ℕ} (hT : M.toRoundForm.HasHorizon T) : (ofRound M T).WF where
  form := hM.form
  goals_nodup := hM.goals_nodup
  cond_joint := hM.cond_joint
  joint_joint := hM.joint_joint
  clock_step := fun s hs ar har as has s' hs' => by
    have := hT.step s hs ar har as has s' hs'
    simp only [ofRound, durZ, ↓reduceIte]
    omega

/-! ### Adding a human -/

/-- **Adding a human** whose actions the transition kernel does not read (a bystander), as
`RoundModel.addHuman`; the durations and the clock are kept.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `K`: the number of humans, the states, the robot's and the
  humans' actions, the goal labels and the scalars
* `[DecidableEq St]`, `[DecidableEq Ar]`, `[DecidableEq Ah]`: decidable equality of states and
  actions, which the interpreted signature needs
* `Γ'`: the goal labels of the new human
* `M`: the model
* `menu`: the new human's menu at each state
* `goals'`: the new human's goal labels
* `target'`: the set of states of each new goal label
* `cond'`: the joint law of the `n + 1` humans while a human has a goal (old or new label)
* `joint'`: the joint law of the `n + 1` humans when no goal is conditioned on

The result is a model with `n + 1` humans and goal labels `Γ ⊕ Γ'`. -/
def addHuman {Γ' : Type} (M : TickModel n St Ar Ah Γ K) (menu : St → List Ah)
    (goals' : List Γ') (target' : Γ' → St → Bool)
    (cond' : Fin (n + 1) → Γ ⊕ Γ' → St → FinDist K (List Ah))
    (joint' : St → FinDist K (List Ah)) : TickModel (n + 1) St Ar Ah (Γ ⊕ Γ') K :=
  { M.toRoundModel.addHuman menu goals' target' cond' joint' with dur := M.dur, clock := M.clock }

/-! ### A delay -/

/-- **A delay before the state `s₀`**: a new state `none` in no goal, whose round has the single
actions `ar` and `ah` and the duration `d` and leads to `s₀` for sure (as `RoundModel.delay`); its
time is that of `s₀` less the duration.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `K`: the number of humans, the states, the robot's and the
  humans' actions, the goal labels and the scalars
* `[DecidableEq St]`, `[DecidableEq Ar]`, `[DecidableEq Ah]`: decidable equality of states and
  actions, which the interpreted signature needs
* `[One K]`: the weight 1 of the sure transition
* `M`: the model
* `s₀`: the state before which the delay is put
* `ar`: the robot's single action at the new state
* `ah`: each human's single action at the new state
* `d`: the duration of the new round (`true` for one unit of time)

The result is a model on the states `Option St` (`none` the new state). -/
def delay [One K] (M : TickModel n St Ar Ah Γ K) (s₀ : St) (ar : Ar) (ah : Ah) (d : Bool) :
    TickModel n (Option St) Ar Ah Γ K :=
  { M.toRoundModel.delay s₀ ar ah with
    dur := fun
      | none => d
      | some s => M.dur s
    clock := fun
      | none => M.clock s₀ - if d then 1 else 0
      | some s => M.clock s }

/-- The robot's policy on the model with a delay: the single action at the new state.

* `St`, `Ar`, `K`: the states, the robot's actions and the scalars
* `[DecidableEq St]`, `[DecidableEq Ar]`: decidable equality (section variables)
* `[One K]`: the weight 1 of the point mass
* `πr`: the robot's policy on the old states
* `ar`: the robot's action at the new state

The result is a policy on `Option St`. -/
abbrev delayPolicy [One K] (πr : St → FinDist K Ar) (ar : Ar) : Option St → FinDist K Ar :=
  RoundModel.delayPolicy πr ar

omit [DecidableEq St] [DecidableEq Ar] [DecidableEq Ah] in
/-- **A delay keeps the laws of a model of the Tick domain** (on the Round domain it leads out,
since the new state lies in no goal: `RoundModel.delay_not_wf`).

* `n`, `St`, `Ar`, `Ah`, `Γ`, `K`: the number of humans, the states, the robot's and the
  humans' actions, the goal labels and the scalars
* `[Semiring K]`, `[PartialOrder K]`, `[IsOrderedRing K]`: an ordered semiring
* `M`: the model
* `hM`: the laws of `M`
* `s₀`: the state before which the delay is put
* `ar`, `ah`: the single actions at the new state
* `d`: the duration of the new round

The result is `(M.delay s₀ ar ah d).WF`. -/
theorem delay_wf [Semiring K] [PartialOrder K] [IsOrderedRing K] {M : TickModel n St Ar Ah Γ K}
    (hM : M.WF) (s₀ : St) (ar : Ar) (ah : Ah) (d : Bool) : (M.delay s₀ ar ah d).WF := by
  have hj : ∀ ν : St → FinDist K (List Ah), M.toRoundForm.IsJoint ν →
      (M.delay s₀ ar ah d).toRoundForm.IsJoint fun
        | none => FinDist.pure (List.replicate n ah)
        | some s => ν s := by
    intro ν hν x hx
    cases x with
    | none =>
      refine ⟨FinDist.isProb_pure _, fun as has => ?_⟩
      rw [FinDist.Charges.of_pure has]
      refine ⟨by simp, by simp, fun h a ha => ?_⟩
      have : a = ah := by
        rw [List.getElem?_replicate] at ha
        split_ifs at ha; simp_all
      subst this
      simp [delay, RoundModel.delay]
    | some s =>
      obtain ⟨h1, h2⟩ := hν s hx
      exact ⟨h1, fun as has => h2 as has⟩
  have hform : (M.delay s₀ ar ah d).toRoundForm.WF := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rintro (_ | s) hs
      · exact ⟨by simp [delay, RoundModel.delay], by simp [delay, RoundModel.delay]⟩
      · exact hM.form.robotMenu_ok s hs
    · rintro (_ | s) hs h
      · exact ⟨by simp [delay, RoundModel.delay], by simp [delay, RoundModel.delay]⟩
      · exact hM.form.humanMenu_ok s hs h
    · rintro (_ | s) hs a ha as has
      · exact FinDist.isProb_pure _
      · exact (hM.form.trans_prob s hs a ha as has).map _
    · rintro (_ | s) hs a ha as has s' hs'
      · have h' := FinDist.Charges.of_pure hs'
        subst h'
        simp [delay, RoundModel.delay]
      · obtain ⟨s'', h'', rfl⟩ := FinDist.charges_map_iff.1 hs'
        exact hM.form.rank_lt s hs a ha as has s'' h''
  refine ⟨hform, hM.goals_nodup, fun h g hg => hj _ (hM.cond_joint h g hg),
    hj _ hM.joint_joint, ?_⟩
  rintro (_ | s) hs a ha as has s' hs'
  · obtain rfl := FinDist.Charges.of_pure hs'
    cases d <;> simp [delay, durZ]
  · obtain ⟨s'', h'', rfl⟩ := FinDist.charges_map_iff.1 hs'
    exact hM.clock_step s hs a ha as has s'' h''

/-! ### The time refinement: inserting a copy -/

/-- The states `s` with `A s` that are refined, as originals: `(s, false)`.

* `St`: the states
* `[DecidableEq St]`: decidable equality of states (a section variable)
* `A`: the set of states to refine
* `x`: a state of the refined model, a pair (state, copy flag)

The result is a Boolean, `true` exactly at `(s, false)` with `A s`. -/
def refined (A : St → Bool) (x : St × Bool) : Bool := !x.2 && A x.1

/-- **Inserting a copy** (the time refinement (R0)): before each start state `s` with `A s` an
event of duration 0 with one outcome (the single actions `ar` and `ah`) to a copy `(s, true)` of
`s`, which has the round, the time and the goal membership of `s` (the copy rule); the believed
behaviour at the inserted round is the point mass on the joint action in which each human plays
`ah`.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `K`: the number of humans, the states, the robot's and the
  humans' actions, the goal labels and the scalars
* `[DecidableEq St]`, `[DecidableEq Ar]`, `[DecidableEq Ah]`: decidable equality of states and
  actions, which the interpreted signature needs
* `[One K]`: the weight 1 of the point masses
* `M`: the model
* `A`: the states to refine
* `ar`: the robot's single action at an inserted round
* `ah`: each human's single action at an inserted round

The result is a model on the states `St × Bool`. -/
def insertCopy [One K] (M : TickModel n St Ar Ah Γ K) (A : St → Bool) (ar : Ar) (ah : Ah) :
    TickModel n (St × Bool) Ar Ah Γ K where
  terminal := fun x => if refined A x then false else M.terminal x.1
  robotMenu := fun x => if refined A x then [ar] else M.robotMenu x.1
  humanMenu := fun h x => if refined A x then [ah] else M.humanMenu h x.1
  trans := fun x a as =>
    if refined A x then FinDist.pure (x.1, true) else (M.trans x.1 a as).map fun s => (s, false)
  rank := fun x => if x.2 then 2 * M.rank x.1 else 2 * M.rank x.1 + 1
  goals := M.goals
  target := fun g x => M.target g x.1
  cond := fun h g x => if refined A x then FinDist.pure (List.replicate n ah) else M.cond h g x.1
  joint := fun x => if refined A x then FinDist.pure (List.replicate n ah) else M.joint x.1
  weight := M.weight.map fun s => (s, false)
  dur := fun x => if refined A x then false else M.dur x.1
  clock := fun x => M.clock x.1

/-- The robot's policy on a refined model: the single action at an inserted round.

* `St`, `Ar`, `K`: the states, the robot's actions and the scalars
* `[DecidableEq St]`, `[DecidableEq Ar]`: decidable equality (section variables)
* `[One K]`: the weight 1 of the point mass
* `A`: the refined states
* `πr`: the robot's policy on the old states
* `ar`: the robot's action at an inserted round

The result is a policy on `St × Bool`. -/
def insertPolicy [One K] (A : St → Bool) (πr : St → FinDist K Ar) (ar : Ar) :
    St × Bool → FinDist K Ar :=
  fun x => if refined A x then FinDist.pure ar else πr x.1

omit [DecidableEq St] [DecidableEq Ar] [DecidableEq Ah] in
/-- **The copy rule**: the original and the copy of a state lie in the goals of the state.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `K`: the number of humans, the states, the robot's and the
  humans' actions, the goal labels and the scalars
* `[One K]`: the weight 1 of the point masses
* `M`: the model
* `A`: the refined states
* `ar`, `ah`: the single actions at an inserted round
* `g`: a goal label
* `s`: a state
* `b`: the copy flag

The result is `(M.insertCopy A ar ah).target g (s, b) = M.target g s`. -/
theorem insertCopy_target [One K] (M : TickModel n St Ar Ah Γ K) (A : St → Bool) (ar : Ar)
    (ah : Ah) (g : Γ) (s : St) (b : Bool) :
    (M.insertCopy A ar ah).target g (s, b) = M.target g s := rfl

omit [DecidableEq St] [DecidableEq Ar] [DecidableEq Ah] in
/-- **Inserting copies keeps the laws of a model of the Tick domain.**

* `n`, `St`, `Ar`, `Ah`, `Γ`, `K`: the number of humans, the states, the robot's and the
  humans' actions, the goal labels and the scalars
* `[Semiring K]`, `[PartialOrder K]`, `[IsOrderedRing K]`: an ordered semiring
* `M`: the model
* `hM`: the laws of `M`
* `A`: the refined states
* `ar`, `ah`: the single actions at an inserted round

The result is `(M.insertCopy A ar ah).WF`. -/
theorem insertCopy_wf [Semiring K] [PartialOrder K] [IsOrderedRing K]
    {M : TickModel n St Ar Ah Γ K} (hM : M.WF) (A : St → Bool) (ar : Ar) (ah : Ah) :
    (M.insertCopy A ar ah).WF := by
  have hja : ∀ x, refined A x = true →
      (M.insertCopy A ar ah).toRoundForm.JointAction x (List.replicate n ah) := by
    intro x hx
    refine ⟨by simp, by simp, fun h a ha => ?_⟩
    have : a = ah := by
      rw [List.getElem?_replicate] at ha
      split_ifs at ha; simp_all
    subst this
    simp [insertCopy, hx]
  have hja' : ∀ x, refined A x = false → ∀ as,
      (M.insertCopy A ar ah).toRoundForm.JointAction x as ↔ M.toRoundForm.JointAction x.1 as := by
    intro x hx as
    simp [RoundForm.JointAction, RoundForm.OkPrefix, insertCopy, hx]
  have hj : ∀ ν : St → FinDist K (List Ah), M.toRoundForm.IsJoint ν →
      (M.insertCopy A ar ah).toRoundForm.IsJoint fun x =>
        if refined A x then FinDist.pure (List.replicate n ah) else ν x.1 := by
    intro ν hν x hx
    by_cases hr : refined A x = true
    · simp only [hr, ↓reduceIte]
      refine ⟨FinDist.isProb_pure _, fun as has => ?_⟩
      rw [FinDist.Charges.of_pure has]
      exact hja x hr
    · have hr' : refined A x = false := by simpa using hr
      have hx' : M.terminal x.1 = false := by simpa [insertCopy, hr'] using hx
      simp only [hr', Bool.false_eq_true, ↓reduceIte]
      obtain ⟨h1, h2⟩ := hν x.1 hx'
      exact ⟨h1, fun as has => (hja' x hr' as).2 (h2 as has)⟩
  refine ⟨⟨?_, ?_, ?_, ?_⟩, hM.goals_nodup, fun h g hg => hj _ (hM.cond_joint h g hg),
    hj _ hM.joint_joint, ?_⟩
  · intro x hx
    by_cases hr : refined A x = true
    · simp [insertCopy, hr]
    · have hr' : refined A x = false := by simpa using hr
      have hx' : M.terminal x.1 = false := by simpa [insertCopy, hr'] using hx
      simpa [insertCopy, hr'] using hM.form.robotMenu_ok x.1 hx'
  · intro x hx h
    by_cases hr : refined A x = true
    · simp [insertCopy, hr]
    · have hr' : refined A x = false := by simpa using hr
      have hx' : M.terminal x.1 = false := by simpa [insertCopy, hr'] using hx
      simpa [insertCopy, hr'] using hM.form.humanMenu_ok x.1 hx' h
  · intro x hx a ha as has
    by_cases hr : refined A x = true
    · simp only [insertCopy, hr, ↓reduceIte]
      exact FinDist.isProb_pure _
    · have hr' : refined A x = false := by simpa using hr
      have hx' : M.terminal x.1 = false := by simpa [insertCopy, hr'] using hx
      simp only [insertCopy, hr', Bool.false_eq_true, ↓reduceIte] at ha ⊢
      exact (hM.form.trans_prob x.1 hx' a ha as ((hja' x hr' as).1 has)).map _
  · intro x hx a ha as has s' hs'
    by_cases hr : refined A x = true
    · simp only [insertCopy, hr, ↓reduceIte] at hs' ⊢
      obtain rfl := FinDist.Charges.of_pure hs'
      have : x.2 = false := by simp [refined] at hr; exact hr.1
      simp [this]
    · have hr' : refined A x = false := by simpa using hr
      have hx' : M.terminal x.1 = false := by simpa [insertCopy, hr'] using hx
      simp only [insertCopy, hr', Bool.false_eq_true, ↓reduceIte] at ha hs' ⊢
      obtain ⟨s'', h'', rfl⟩ := FinDist.charges_map_iff.1 hs'
      have := hM.form.rank_lt x.1 hx' a ha as ((hja' x hr' as).1 has) s'' h''
      dsimp only
      split_ifs <;> omega
  · intro x hx a ha as has s' hs'
    by_cases hr : refined A x = true
    · simp only [insertCopy, hr, ↓reduceIte] at hs'
      obtain rfl := FinDist.Charges.of_pure hs'
      simp [insertCopy, durZ, hr]
    · have hr' : refined A x = false := by simpa using hr
      have hx' : M.terminal x.1 = false := by simpa [insertCopy, hr'] using hx
      simp only [insertCopy, hr', Bool.false_eq_true, ↓reduceIte] at ha hs'
      obtain ⟨s'', h'', rfl⟩ := FinDist.charges_map_iff.1 hs'
      have := hM.clock_step x.1 hx' a ha as ((hja' x hr' as).1 has) s'' h''
      simpa [insertCopy, durZ, hr'] using this

end TickModel

end SafeAgents
