import SafeAgents.Models.Domains.TickModel

/-!
# The SemiMarkov domain as a type, and the operations that change states

`SemiMarkovModel` extends `RoundModel` by the law of the wait of every round, read at the state
before the landing of chance and the landing; its interpretation is the image of `RoundForm.toGame`
in which the landing of chance has that law. With `ofRound` and `ofTick`, and the operations
`addHuman`, `delay` and `insertCopy`. The statements not yet proved are trial statements.

Moved from `Trial/Power/SemiMarkovModel.lean` in Phase A, step 1 (`notes/phase-a-move.md`), with
names, statements, proofs and documentation comments unchanged. Specification:
`notes/semi-markov-domain.md`, Sections 8.2 and 11.5.
-/

namespace SafeAgents

/-- A change of the state of the paper and of the recorded sub-moves of a state of a round: `f` is
applied to the state, `g` to the list of the humans' actions; the robot's action is kept.

* `St`, `St'`: the old and the new states of the paper
* `Ar`, `Ah`: the robot's and the humans' actions
* `f`: the map of states
* `g`: the map of the lists of recorded sub-moves

The result is a function between the states of the interpretation. -/
def RoundState.map {St St' Ar Ah : Type} (f : St → St') (g : List Ah → List Ah) :
    RoundState St Ar Ah → RoundState St' Ar Ah
  | .round s => .round (f s)
  | .mid s ar as => .mid (f s) ar (g as)

/-- **A model of the SemiMarkov domain, as a type**: a model of the Round domain with the law of
the wait of every round.  The model of the Round domain is inherited as `toRoundModel`.

* `n`: the number of humans
* `St`: the paper's states
* `Ar`, `Ah`: the robot's and the humans' actions
* `Γ`: the goal labels
* `K`: the scalars

The result is the type of such models. -/
structure SemiMarkovModel (n : ℕ) (St Ar Ah Γ K : Type) extends RoundModel n St Ar Ah Γ K where
  /-- the law of the wait of the round, read at the state before the landing of chance (the state
  at which the round began, the robot's action, the humans' actions) and at the landing -/
  wait : RoundState St Ar Ah → St → WaitLaw K

namespace SemiMarkovModel

variable {n : ℕ} {St Ar Ah Γ K : Type}

/-- **The laws of a model of the SemiMarkov domain**: those of a model of the Round domain
without coverage (weak coverage takes its place, as on the Tick domain), and well-formed laws of
the waits.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `K`: the number of humans, the states, the robot's and the
  humans' actions, the goal labels and the scalars
* `[Semiring K]`, `[PartialOrder K]`: the arithmetic and order of a probability
* `M`: the model

The result is a proposition, the conjunction of the fields. -/
structure WF [Semiring K] [PartialOrder K] (M : SemiMarkovModel n St Ar Ah Γ K) : Prop where
  /-- the laws of the form -/
  form : M.toRoundForm.WF
  /-- no goal label of a human is listed twice -/
  goals_nodup : ∀ h, (M.goals h).Nodup
  /-- the believed behaviour under every listed goal is a joint law -/
  cond_joint : ∀ h, ∀ g ∈ M.goals h, M.toRoundForm.IsJoint (M.cond h g)
  /-- so is the believed behaviour when no goal is conditioned on -/
  joint_joint : M.toRoundForm.IsJoint M.joint
  /-- the laws of the waits are well-formed -/
  wait_wf : ∀ y s', (M.wait y s').WF

/-- **A clock**: the wait of the round from `s` has the fixed duration `dur s ≥ 0`, and `clock`
rises by it along every transition.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `K`: the number of humans, the states, the robot's and the
  humans' actions, the goal labels and the scalars
* `[Semiring K]`, `[PartialOrder K]`: the arithmetic and order of the durations
* `M`: the model
* `dur`: the duration of the round from each state
* `clock`: the time at each state

The result is a proposition, the conjunction of the fields. -/
structure HasClock [Semiring K] [PartialOrder K] (M : SemiMarkovModel n St Ar Ah Γ K)
    (dur clock : St → K) : Prop where
  /-- durations are not negative -/
  dur_nonneg : ∀ s, 0 ≤ dur s
  /-- the clock rises by the duration -/
  clock_step : ∀ s, M.terminal s = false → ∀ ar ∈ M.robotMenu s, ∀ as,
    M.toRoundForm.JointAction s as → ∀ s', (M.trans s ar as).Charges s' →
      clock s' = clock s + dur s
  /-- the wait of the round from `s` is fixed at its start -/
  wait_eq : ∀ s ar as s', M.wait (.mid s ar as) s' = WaitLaw.fixed (dur s)

variable [DecidableEq St] [DecidableEq Ar] [DecidableEq Ah]

/-- **The interpreted game form**: the image `RoundForm.toGame` of the form, in which the landing
of chance has the law of the wait of its round, and every other move takes no time.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `K`: the number of humans, the states, the robot's and the
  humans' actions, the goal labels and the scalars
* `[DecidableEq St]`, `[DecidableEq Ar]`, `[DecidableEq Ah]`: decidable equality of states and
  actions, which the interpreted signature needs
* `[Semiring K]`: the arithmetic of the weights
* `M`: the model

The result is an event game form over the interpreted signature and states. -/
def toGame [Semiring K] (M : SemiMarkovModel n St Ar Ah Γ K) :
    EventGameForm M.toRoundForm.sig (RoundState St Ar Ah) K :=
  { M.toRoundForm.toGame with
    hold := fun m =>
      if m.e = RoundMover.chance then M.wait m.src m.dst.base else WaitLaw.none }

/-- The world model: the interpreted form and the weight on the states at which a round starts.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `K`: the number of humans, the states, the robot's and the
  humans' actions, the goal labels and the scalars
* `[DecidableEq St]`, `[DecidableEq Ar]`, `[DecidableEq Ah]`: decidable equality of states and
  actions, which the interpreted signature needs
* `[Semiring K]`: the arithmetic of the weights
* `M`: the model

The result is a world model. -/
def toWorld [Semiring K] (M : SemiMarkovModel n St Ar Ah Γ K) :
    WorldModel M.toRoundForm.sig (RoundState St Ar Ah) K :=
  { M.toGame with importance := M.weight.map RoundState.round }

/-- The record: that of its model of the Round domain.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `K`: the number of humans, the states, the robot's and the
  humans' actions, the goal labels and the scalars
* `[DecidableEq St]`, `[DecidableEq Ar]`, `[DecidableEq Ah]`: decidable equality of states and
  actions, which the interpreted signature needs
* `[Field K]`, `[DecidableEq K]`: the arithmetic of the conditional laws
* `M`: the model

The result is a record with listed goal sets. -/
def toHumanModel [Field K] [DecidableEq K] (M : SemiMarkovModel n St Ar Ah Γ K) :
    HumanModel M.toRoundForm.sig (GoalSet Γ Γ (RoundState St Ar Ah) K) Γ (RoundState St Ar Ah) K :=
  M.toRoundModel.toHumanModel

/-- The move that ends a round has the law of the wait of the round.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `K`: the number of humans, the states, the robot's and the
  humans' actions, the goal labels and the scalars
* `[DecidableEq St]`, `[DecidableEq Ar]`, `[DecidableEq Ah]`: decidable equality of states and
  actions, which the interpreted signature needs
* `[Semiring K]`: the arithmetic of the weights
* `M`: the model
* `m`: a move of the interpretation
* `h`: the hypothesis that `m` is a waypoint move

The result is `M.toGame.hold m = M.wait m.src m.dst.base`. -/
theorem toGame_hold_waypoint [Semiring K] (M : SemiMarkovModel n St Ar Ah Γ K)
    (m : Move M.toRoundForm.sig (RoundState St Ar Ah)) (h : M.toGame.wp m.e m.y = true) :
    M.toGame.hold m = M.wait m.src m.dst.base := by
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
theorem toGame_hold_sub [Semiring K] (M : SemiMarkovModel n St Ar Ah Γ K)
    (m : Move M.toRoundForm.sig (RoundState St Ar Ah)) (h : M.toGame.wp m.e m.y = false) :
    M.toGame.hold m = WaitLaw.none := by
  have : m.e ≠ RoundMover.chance := by simpa [toGame, RoundForm.toGame] using h
  simp [toGame, this]

/-! ### The models of the Round and Tick domains -/

/-- **A model of the Round domain** as a model of the SemiMarkov domain: every wait has the
duration 1; no horizon is needed.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `K`: the number of humans, the states, the robot's and the
  humans' actions, the goal labels and the scalars
* `[DecidableEq St]`, `[DecidableEq Ar]`, `[DecidableEq Ah]`: decidable equality of states and
  actions, which the interpreted signature needs
* `[One K]`: the weight 1 of the fixed law
* `M`: the model of the Round domain

The result is a model of the SemiMarkov domain. -/
def ofRound [One K] (M : RoundModel n St Ar Ah Γ K) : SemiMarkovModel n St Ar Ah Γ K :=
  { M with wait := fun _ _ => WaitLaw.fixed 1 }

/-- On a model of the Round domain the interpretation is the image of `RoundForm.toGame`.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `K`: the number of humans, the states, the robot's and the
  humans' actions, the goal labels and the scalars
* `[DecidableEq St]`, `[DecidableEq Ar]`, `[DecidableEq Ah]`: decidable equality of states and
  actions, which the interpreted signature needs
* `[Semiring K]`: the arithmetic of the weights
* `M`: the model of the Round domain

The result is `(ofRound M).toGame = M.toRoundForm.toGame`. -/
theorem ofRound_toGame [Semiring K] (M : RoundModel n St Ar Ah Γ K) :
    (ofRound M).toGame = M.toRoundForm.toGame := rfl

omit [DecidableEq St] [DecidableEq Ar] [DecidableEq Ah] in
/-- A well-formed model of the Round domain gives a well-formed model of the SemiMarkov domain.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `K`: the number of humans, the states, the robot's and the
  humans' actions, the goal labels and the scalars
* `[Semiring K]`, `[PartialOrder K]`, `[IsOrderedRing K]`: an ordered semiring
* `M`: the model of the Round domain
* `hM`: the laws of `M`

The result is `(ofRound M).WF`. -/
theorem ofRound_wf [Semiring K] [PartialOrder K] [IsOrderedRing K] {M : RoundModel n St Ar Ah Γ K}
    (hM : M.WF) : (ofRound M).WF :=
  ⟨hM.form, hM.goals_nodup, hM.cond_joint, hM.joint_joint,
    fun _ _ => WaitLaw.fixed_wf zero_le_one⟩

/-- **A model of the Tick domain** as a model of the SemiMarkov domain: the wait of the round from
`s` has the fixed duration of the round.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `K`: the number of humans, the states, the robot's and the
  humans' actions, the goal labels and the scalars
* `[DecidableEq St]`, `[DecidableEq Ar]`, `[DecidableEq Ah]`: decidable equality of states and
  actions, which the interpreted signature needs
* `[One K]`, `[Zero K]`: the durations 1 and 0
* `M`: the model of the Tick domain

The result is a model of the SemiMarkov domain. -/
def ofTick [One K] [Zero K] (M : TickModel n St Ar Ah Γ K) : SemiMarkovModel n St Ar Ah Γ K :=
  { M.toRoundModel with wait := fun y _ => WaitLaw.fixed (if M.dur y.base then 1 else 0) }

/-- On a model of the Tick domain the interpretation is `TickModel.toGame`.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `K`: the number of humans, the states, the robot's and the
  humans' actions, the goal labels and the scalars
* `[DecidableEq St]`, `[DecidableEq Ar]`, `[DecidableEq Ah]`: decidable equality of states and
  actions, which the interpreted signature needs
* `[Semiring K]`: the arithmetic of the weights
* `M`: the model of the Tick domain

The result is `(ofTick M).toGame = M.toGame`. -/
theorem ofTick_toGame [Semiring K] (M : TickModel n St Ar Ah Γ K) :
    (ofTick M).toGame = M.toGame := rfl

omit [DecidableEq St] [DecidableEq Ar] [DecidableEq Ah] in
/-- A well-formed model of the Tick domain gives a well-formed model of the SemiMarkov domain.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `K`: the number of humans, the states, the robot's and the
  humans' actions, the goal labels and the scalars
* `[Semiring K]`, `[PartialOrder K]`, `[IsOrderedRing K]`: an ordered semiring
* `M`: the model of the Tick domain
* `hM`: the laws of `M`

The result is `(ofTick M).WF`. -/
theorem ofTick_wf [Semiring K] [PartialOrder K] [IsOrderedRing K] {M : TickModel n St Ar Ah Γ K}
    (hM : M.WF) : (ofTick M).WF :=
  ⟨hM.form, hM.goals_nodup, hM.cond_joint, hM.joint_joint, fun _ _ =>
    WaitLaw.fixed_wf (by split_ifs <;> simp)⟩

omit [DecidableEq St] [DecidableEq Ar] [DecidableEq Ah] in
/-- A model of the Tick domain has a clock: its durations and its time, cast into the scalars.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `K`: the number of humans, the states, the robot's and the
  humans' actions, the goal labels and the scalars
* `[Ring K]`, `[PartialOrder K]`, `[IsOrderedRing K]`: an ordered ring
* `M`: the model of the Tick domain
* `hM`: the laws of `M`

The result is `HasClock` of `ofTick M` with the durations `durZ` and the clock, cast to `K`. -/
theorem ofTick_hasClock [Ring K] [PartialOrder K] [IsOrderedRing K]
    {M : TickModel n St Ar Ah Γ K} (hM : M.WF) :
    (ofTick M).HasClock (fun s => (M.durZ s : K)) fun s => (M.clock s : K) where
  dur_nonneg := fun s => by unfold TickModel.durZ; split_ifs <;> simp
  clock_step := fun s hs ar har as has s' hs' => by
    have := hM.clock_step s hs ar har as has s' hs'
    simp only [this, Int.cast_add]
  wait_eq := fun s ar as s' => by
    simp only [ofTick, TickModel.durZ, RoundState.base]
    split_ifs with hd <;> simp [hd]

/-! ### A model of the Tick domain with no time

The laws of the round structure of the operations are those of the Tick domain: a model of the
SemiMarkov domain read as a model of the Tick domain whose rounds all have the duration 0 and
whose clock is 0 meets the law of the clock, so `TickModel.delay_wf` and `TickModel.insertCopy_wf`
give the laws of the round structure. -/

/-- The model of the Tick domain with the round structure of `M`, every duration 0 and the clock
0.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `K`: the number of humans, the states, the robot's and the
  humans' actions, the goal labels and the scalars
* `[DecidableEq St]`, `[DecidableEq Ar]`, `[DecidableEq Ah]`: decidable equality (section
  variables)
* `M`: the model of the SemiMarkov domain

The result is a model of the Tick domain. -/
def toTick0 (M : SemiMarkovModel n St Ar Ah Γ K) : TickModel n St Ar Ah Γ K :=
  { M.toRoundModel with dur := fun _ => false, clock := fun _ => 0 }

omit [DecidableEq St] [DecidableEq Ar] [DecidableEq Ah] in
/-- The laws of a model of the SemiMarkov domain give those of `toTick0`.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `K`: the number of humans, the states, the robot's and the
  humans' actions, the goal labels and the scalars
* `[Semiring K]`, `[PartialOrder K]`: the arithmetic and order of a probability
* `M`: the model
* `hM`: the laws of `M`

The result is `M.toTick0.WF`. -/
theorem toTick0_wf [Semiring K] [PartialOrder K] {M : SemiMarkovModel n St Ar Ah Γ K}
    (hM : M.WF) : M.toTick0.WF :=
  ⟨hM.form, hM.goals_nodup, hM.cond_joint, hM.joint_joint, fun _ _ _ _ _ _ _ _ => by
    simp [toTick0, TickModel.durZ]⟩

/-! ### Adding a human -/

/-- **Adding a human** whose actions the transition kernel and the waits do not read (a
bystander), as `RoundModel.addHuman`.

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
def addHuman {Γ' : Type} (M : SemiMarkovModel n St Ar Ah Γ K) (menu : St → List Ah)
    (goals' : List Γ') (target' : Γ' → St → Bool)
    (cond' : Fin (n + 1) → Γ ⊕ Γ' → St → FinDist K (List Ah))
    (joint' : St → FinDist K (List Ah)) : SemiMarkovModel (n + 1) St Ar Ah (Γ ⊕ Γ') K :=
  { M.toRoundModel.addHuman menu goals' target' cond' joint' with
    wait := fun y s' => M.wait (y.map id (List.take n)) s' }

/-! ### A delay -/

/-- **A delay before the state `s₀`**: a new state `none` in no goal, whose round has the single
actions `ar` and `ah`, waits with the law `l` and leads to `s₀` for sure (as `RoundModel.delay`).

* `n`, `St`, `Ar`, `Ah`, `Γ`, `K`: the number of humans, the states, the robot's and the
  humans' actions, the goal labels and the scalars
* `[DecidableEq St]`, `[DecidableEq Ar]`, `[DecidableEq Ah]`: decidable equality of states and
  actions, which the interpreted signature needs
* `[One K]`: the weight 1 of the sure transition
* `M`: the model
* `s₀`: the state before which the delay is put
* `ar`: the robot's single action at the new state
* `ah`: each human's single action at the new state
* `l`: the law of the wait of the new round

The result is a model on the states `Option St` (`none` the new state). -/
def delay [One K] (M : SemiMarkovModel n St Ar Ah Γ K) (s₀ : St) (ar : Ar) (ah : Ah)
    (l : WaitLaw K) : SemiMarkovModel n (Option St) Ar Ah Γ K :=
  { M.toRoundModel.delay s₀ ar ah with
    wait := fun y s' =>
      match y.base, s' with
      | some _, some s' => M.wait (y.map (fun s => s.getD s₀) id) s'
      | _, _ => l }

omit [DecidableEq St] [DecidableEq Ar] [DecidableEq Ah] in
/-- **A delay keeps the laws** if its law is well-formed.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `K`: the number of humans, the states, the robot's and the
  humans' actions, the goal labels and the scalars
* `[Semiring K]`, `[PartialOrder K]`, `[IsOrderedRing K]`: an ordered semiring
* `M`: the model
* `hM`: the laws of `M`
* `s₀`: the state before which the delay is put
* `ar`, `ah`: the single actions at the new state
* `l`: the law of the new wait
* `hl`: the hypothesis that `l` is well-formed

The result is `(M.delay s₀ ar ah l).WF`. -/
theorem delay_wf [Semiring K] [PartialOrder K] [IsOrderedRing K]
    {M : SemiMarkovModel n St Ar Ah Γ K} (hM : M.WF) (s₀ : St) (ar : Ar) (ah : Ah)
    {l : WaitLaw K} (hl : l.WF) : (M.delay s₀ ar ah l).WF := by
  have h := TickModel.delay_wf (toTick0_wf hM) s₀ ar ah false
  refine ⟨h.form, h.goals_nodup, h.cond_joint, h.joint_joint, fun y s' => ?_⟩
  simp only [delay]
  split
  · exact hM.wait_wf _ _
  · exact hl

/-! ### The time refinement: inserting a copy -/

/-- **Inserting a copy** (the time refinement (R0)): before each start state `s` with `A s` an
event of duration 0 with one outcome to a copy `(s, true)` of `s`, as `TickModel.insertCopy`; the
copy has the waits of `s`.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `K`: the number of humans, the states, the robot's and the
  humans' actions, the goal labels and the scalars
* `[DecidableEq St]`, `[DecidableEq Ar]`, `[DecidableEq Ah]`: decidable equality of states and
  actions, which the interpreted signature needs
* `[One K]`, `[Zero K]`: the weight 1 and the duration 0
* `M`: the model
* `A`: the states to refine
* `ar`: the robot's single action at an inserted round
* `ah`: each human's single action at an inserted round

The result is a model on the states `St × Bool`. -/
def insertCopy [One K] [Zero K] (M : SemiMarkovModel n St Ar Ah Γ K) (A : St → Bool) (ar : Ar)
    (ah : Ah) : SemiMarkovModel n (St × Bool) Ar Ah Γ K :=
  { (M.toTick0.insertCopy A ar ah).toRoundModel with
    wait := fun y s' =>
      if TickModel.refined A y.base then WaitLaw.fixed 0 else M.wait (y.map Prod.fst id) s'.1 }

omit [DecidableEq St] [DecidableEq Ar] [DecidableEq Ah] in
/-- **The copy rule**: the original and the copy of a state lie in the goals of the state.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `K`: the number of humans, the states, the robot's and the
  humans' actions, the goal labels and the scalars
* `[One K]`, `[Zero K]`: the weight 1 and the duration 0
* `M`: the model
* `A`: the refined states
* `ar`, `ah`: the single actions at an inserted round
* `g`: a goal label
* `s`: a state
* `b`: the copy flag

The result is `(M.insertCopy A ar ah).target g (s, b) = M.target g s`. -/
theorem insertCopy_target [One K] [Zero K] (M : SemiMarkovModel n St Ar Ah Γ K) (A : St → Bool)
    (ar : Ar) (ah : Ah) (g : Γ) (s : St) (b : Bool) :
    (M.insertCopy A ar ah).target g (s, b) = M.target g s := rfl

omit [DecidableEq St] [DecidableEq Ar] [DecidableEq Ah] in
/-- **Inserting copies keeps the laws.**

* `n`, `St`, `Ar`, `Ah`, `Γ`, `K`: the number of humans, the states, the robot's and the
  humans' actions, the goal labels and the scalars
* `[Semiring K]`, `[PartialOrder K]`, `[IsOrderedRing K]`: an ordered semiring
* `M`: the model
* `hM`: the laws of `M`
* `A`: the refined states
* `ar`, `ah`: the single actions at an inserted round

The result is `(M.insertCopy A ar ah).WF`. -/
theorem insertCopy_wf [Semiring K] [PartialOrder K] [IsOrderedRing K]
    {M : SemiMarkovModel n St Ar Ah Γ K} (hM : M.WF) (A : St → Bool) (ar : Ar) (ah : Ah) :
    (M.insertCopy A ar ah).WF := by
  have h := TickModel.insertCopy_wf (toTick0_wf hM) A ar ah
  refine ⟨h.form, h.goals_nodup, h.cond_joint, h.joint_joint, fun y s' => ?_⟩
  simp only [insertCopy]
  split_ifs
  · exact WaitLaw.fixed_wf le_rfl
  · exact hM.wait_wf _ _

end SemiMarkovModel

end SafeAgents
