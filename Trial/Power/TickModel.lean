import Trial.Power.TickDomain

/-!
# Trial: the Tick domain as a type, and the operations that change states (plan task 2.20)

The specification is `notes/tick-domain.md`, Sections 1.2, 2.6 and 3.5.  The general layer has no
operation that adds a human, a state or a copy of a state, so these operations are written on a
type, as for the Round domain (`Trial/Power/Operations.lean`): `TickModel` extends `RoundModel` by
the duration of the round that starts at each state (0 or 1 units of time) and the time at each
state.  Its interpretation is the image of `RoundForm.toGame` in which the landing of chance has the
fixed duration of its round.

## What is here

* `TickModel`, `TickModel.durZ`, `TickModel.time`, `TickModel.eventTime`; the interpretation
  `TickModel.toGame`, `toWorld`, `toHumanModel`; the laws `TickModel.WF` (those of `RoundModel.WF`
  without coverage, and the law of the clock); `TickModel.ofRound` (a model of the Round domain
  with a horizon: every duration 1, the time minus the horizon).
* The operations: `addHuman` (a bystander, as `RoundModel.addHuman`); `delay` (a new state in no
  goal before a given state, with an event of duration 0 or 1; on the Round domain it leads out,
  `RoundModel.delay_not_wf`); `insertCopy` (the time refinement (R0): before each start state with
  `A`, an event of duration 0 with one outcome, to a copy of the state that has its round, its
  time and its goal membership), with the transported robot policies `delayPolicy`,
  `insertPolicy`.

## Statements

* Proved: `toGame_hold_waypoint`, `toGame_hold_sub`, `ofRound_toGame` (on a model of the Round
  domain the interpretation is that of `RoundForm.toGame`), `ofRound_wf`, `delay_wf`,
  `insertCopy_wf` (the laws are kept); `insertCopy_target` (the copy rule).
* Stated, without proof (`sorry`): `toWorld_isTick` (the image satisfies the clauses of the Tick
  domain; it rests on `RoundForm.toGame_wf` and `RoundModel.toHumanModel_wf`, which are statements
  of the Round domain); `addHuman_weak`, `delay_weak`, `insertCopy_weak` (weak coverage is kept);
  `delay_cap` and `insertCopy_cap` (the capabilities under formula (1) in time: the delay
  multiplies them by the factor of its duration, the insertion leaves them unchanged).  The proofs
  of the last five need the correspondence between a round of the image and a step of the model
  (`RoundForm.toGame_nextWaypointAt`, a statement of the Round domain) and a transfer of the
  capability along the embedding of the old states; neither is in the library.
* *14 December 2026, ruling 58*: `IsTick` has the clause `unitWeights`, which the image meets
  (`RoundModel.toHumanModel_unitWeights`); `toWorld_isTick` keeps its form.

## Choices to revisit

* `dur : St → Bool` (true: one unit of time), not a law; the duration is a function of the state
  at which the round starts.
* `insertCopy` takes the actions of the inserted round as arguments, as `RoundModel.delay` does;
  the original of a state is `(s, false)`, its copy `(s, true)`; the copy of a state that is not
  refined is a state that no play reaches.
* The new state of a delay and the copies get no weight of their own: the weight of a delay is
  that of `RoundModel.delay` (the new state with the weight 1), that of a refinement the old weight
  on the originals.
-/

namespace SafeAgents

/-- **A model of the Tick domain, as a type**: a model of the Round domain with the duration of
the round that starts at each state and the time at each state -/
structure TickModel (n : ℕ) (St Ar Ah Γ K : Type) extends RoundModel n St Ar Ah Γ K where
  /-- the duration of the round that starts at a state: `true` for one unit of time, `false`
  for none -/
  dur : St → Bool
  /-- the time at a state -/
  clock : St → ℤ

namespace TickModel

variable {n : ℕ} {St Ar Ah Γ K : Type}

/-- the duration of the round at `s`, as an integer -/
def durZ (M : TickModel n St Ar Ah Γ K) (s : St) : ℤ := if M.dur s then 1 else 0

/-- the time at a state of the image: the time of the state at which its round began -/
def time (M : TickModel n St Ar Ah Γ K) (x : RoundState St Ar Ah) : ℤ := M.clock x.base

/-- the event time at a pre-event state of the image: the time at which its round ends -/
def eventTime (M : TickModel n St Ar Ah Γ K) (y : RoundState St Ar Ah) : ℤ :=
  M.clock y.base + M.durZ y.base

/-- **The laws of a model of the Tick domain**: those of a model of the Round domain without
coverage (ruling 59: weak coverage, which reads the robot's policy, takes its place), and the law
of the clock: a transition from `s` lands at the time of `s` plus the duration of its round -/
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

/-- **the interpreted game form**: the image `RoundForm.toGame` of the form, in which the landing
of chance, which ends a round, has the fixed duration of the round, and every other move takes no
time -/
def toGame [Semiring K] (M : TickModel n St Ar Ah Γ K) :
    EventGameForm M.toRoundForm.sig (RoundState St Ar Ah) K :=
  { M.toRoundForm.toGame with
    hold := fun m =>
      if m.e = RoundMover.chance then WaitLaw.fixed (if M.dur m.src.base then 1 else 0)
      else WaitLaw.none }

/-- the world model of a model of the Tick domain: the interpreted form and the weight on the
states at which a round starts -/
def toWorld [Semiring K] (M : TickModel n St Ar Ah Γ K) :
    WorldModel M.toRoundForm.sig (RoundState St Ar Ah) K :=
  { M.toGame with importance := M.weight.map RoundState.round }

/-- the record of a model of the Tick domain: that of its model of the Round domain -/
def toHumanModel [Field K] [DecidableEq K] (M : TickModel n St Ar Ah Γ K) :
    HumanModel M.toRoundForm.sig (GoalSet Γ Γ (RoundState St Ar Ah) K) Γ (RoundState St Ar Ah) K :=
  M.toRoundModel.toHumanModel

/-- the move that ends a round has the fixed duration of the round -/
theorem toGame_hold_waypoint [Semiring K] (M : TickModel n St Ar Ah Γ K)
    (m : Move M.toRoundForm.sig (RoundState St Ar Ah)) (h : M.toGame.wp m.e m.y = true) :
    M.toGame.hold m = WaitLaw.fixed (if M.dur m.src.base then 1 else 0) := by
  have : m.e = RoundMover.chance := by simpa [toGame, RoundForm.toGame] using h
  simp [toGame, this]

/-- the sub-moves before it take no time -/
theorem toGame_hold_sub [Semiring K] (M : TickModel n St Ar Ah Γ K)
    (m : Move M.toRoundForm.sig (RoundState St Ar Ah)) (h : M.toGame.wp m.e m.y = false) :
    M.toGame.hold m = WaitLaw.none := by
  have : m.e ≠ RoundMover.chance := by simpa [toGame, RoundForm.toGame] using h
  simp [toGame, this]

/-- **the image lies in the Tick domain** (statement 3 of the Round domain, for this type): the
witnesses are the robot, the humans in their order, the states of stage 0, the time of the state
at which a round began and the time at which it ends -/
theorem toWorld_isTick [Field K] [LinearOrder K] [IsStrictOrderedRing K] [DecidableEq K]
    (M : TickModel n St Ar Ah Γ K) (hM : M.WF) :
    IsTick M.toWorld M.toHumanModel RoundMover.robot ((List.finRange n).map RoundMover.human)
      (fun x => x.stage == 0) M.time M.eventTime := by
  sorry

/-! ### The models of the Round domain -/

/-- **a model of the Round domain with a horizon** `T` as a model of the Tick domain: every round
lasts one unit of time, and the time is minus the number of rounds that remain -/
def ofRound (M : RoundModel n St Ar Ah Γ K) (T : St → ℕ) : TickModel n St Ar Ah Γ K :=
  { M with dur := fun _ => true, clock := fun s => -(T s : ℤ) }

/-- on a model of the Round domain the interpretation is the image of `RoundForm.toGame` -/
theorem ofRound_toGame [Semiring K] (M : RoundModel n St Ar Ah Γ K) (T : St → ℕ) :
    (ofRound M T).toGame = M.toRoundForm.toGame := by
  simp only [toGame, ofRound, ↓reduceIte]
  rfl

omit [DecidableEq St] [DecidableEq Ar] [DecidableEq Ah] in
/-- a well-formed model of the Round domain with a horizon gives a well-formed model of the Tick
domain -/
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

/-- **adding a human** whose actions the transition kernel does not read (a bystander), as
`RoundModel.addHuman`; the durations and the clock are kept -/
def addHuman {Γ' : Type} (M : TickModel n St Ar Ah Γ K) (menu : St → List Ah)
    (goals' : List Γ') (target' : Γ' → St → Bool)
    (cond' : Fin (n + 1) → Γ ⊕ Γ' → St → FinDist K (List Ah))
    (joint' : St → FinDist K (List Ah)) : TickModel (n + 1) St Ar Ah (Γ ⊕ Γ') K :=
  { M.toRoundModel.addHuman menu goals' target' cond' joint' with dur := M.dur, clock := M.clock }

/-- **adding a human keeps weak coverage** if the new human satisfies it and the old humans'
believed laws keep their marginals (the law of the old humans' actions under the new joint law
for an old goal is the old law) -/
theorem addHuman_weak {Γ' : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [DecidableEq K] (M : TickModel n St Ar Ah Γ K) (hM : M.WF) {menu : St → List Ah}
    {goals' : List Γ'} {target' : Γ' → St → Bool}
    {cond' : Fin (n + 1) → Γ ⊕ Γ' → St → FinDist K (List Ah)}
    {joint' : St → FinDist K (List Ah)} {M' : TickModel (n + 1) St Ar Ah (Γ ⊕ Γ') K}
    (hM' : M' = M.addHuman menu goals' target' cond' joint') (hM'wf : M'.WF)
    {πr : St → FinDist K Ar} (hr : IsPolicy M.robotMenu πr) (πh : Fin n → St → FinDist K Ah)
    (πh' : Fin (n + 1) → St → FinDist K Ah)
    (hmarg : ∀ (h : Fin n), ∀ g ∈ M.goals h, ∀ s, M.terminal s = false →
      ((cond' h.castSucc (Sum.inl g) s).map (List.take n)).toFinsupp = (M.cond h g s).toFinsupp)
    (hw : WeakCoverage M.toWorld M.toHumanModel (M.toRoundForm.toProfile πr πh)
      ((List.finRange n).map RoundMover.human) fun x => x.stage == 0)
    (hnew : ∀ x : RoundState St Ar Ah, x.stage = 0 → ∃ g ∈ goals',
      0 < M'.toHumanModel.cap M'.toWorld.toEventGameForm (fun _ => 1)
        (M'.toRoundForm.toProfile πr πh') (RoundMover.human (Fin.last n)) (fun _ _ => 0)
        (Sum.inr g) x) :
    WeakCoverage M'.toWorld M'.toHumanModel (M'.toRoundForm.toProfile πr πh')
      ((List.finRange (n + 1)).map RoundMover.human) fun x => x.stage == 0 := by
  sorry

/-! ### A delay -/

/-- **a delay before the state `s₀`**: a new state `none` in no goal, whose round has the single
actions `ar` and `ah` and the duration `d` and leads to `s₀` for sure (as `RoundModel.delay`); its
time is that of `s₀` less the duration -/
def delay [One K] (M : TickModel n St Ar Ah Γ K) (s₀ : St) (ar : Ar) (ah : Ah) (d : Bool) :
    TickModel n (Option St) Ar Ah Γ K :=
  { M.toRoundModel.delay s₀ ar ah with
    dur := fun
      | none => d
      | some s => M.dur s
    clock := fun
      | none => M.clock s₀ - if d then 1 else 0
      | some s => M.clock s }

/-- the robot's policy on the model with a delay: the single action at the new state -/
abbrev delayPolicy [One K] (πr : St → FinDist K Ar) (ar : Ar) : Option St → FinDist K Ar :=
  RoundModel.delayPolicy πr ar

omit [DecidableEq St] [DecidableEq Ar] [DecidableEq Ah] in
/-- **a delay keeps the laws of a model of the Tick domain** (on the Round domain it leads out,
since the new state lies in no goal: `RoundModel.delay_not_wf`) -/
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

/-- **a delay keeps weak coverage**: at the new state every goal that has a positive reach
probability at `s₀` has the same one (the round has one outcome); at the old states nothing
changes -/
theorem delay_weak [Field K] [LinearOrder K] [IsStrictOrderedRing K] [DecidableEq K]
    (M : TickModel n St Ar Ah Γ K) (hM : M.WF) (s₀ : St) (ar : Ar) (ah : Ah) (d : Bool)
    {πr : St → FinDist K Ar} (hr : IsPolicy M.robotMenu πr) (πh : Fin n → St → FinDist K Ah)
    (πh' : Fin n → Option St → FinDist K Ah)
    (hw : WeakCoverage M.toWorld M.toHumanModel (M.toRoundForm.toProfile πr πh)
      ((List.finRange n).map RoundMover.human) fun x => x.stage == 0) :
    WeakCoverage (M.delay s₀ ar ah d).toWorld (M.delay s₀ ar ah d).toHumanModel
      ((M.delay s₀ ar ah d).toRoundForm.toProfile (delayPolicy πr ar) πh')
      ((List.finRange n).map RoundMover.human) fun x => x.stage == 0 := by
  sorry

/-- **the capabilities after a delay** (formula (1) in time): with a weight under which no wait
weighs 1, the capability of every goal at the new state is the weight of the duration of its
round times the capability at `s₀`; at the old states it is the old capability -/
theorem delay_cap [Field K] [LinearOrder K] [IsStrictOrderedRing K] [DecidableEq K]
    (M : TickModel n St Ar Ah Γ K) (hM : M.WF) (s₀ : St) (ar : Ar) (ah : Ah) (d : Bool)
    {πr : St → FinDist K Ar} (hr : IsPolicy M.robotMenu πr) (πh : Fin n → St → FinDist K Ah)
    (πh' : Fin n → Option St → FinDist K Ah) (δ : WaitLaw K → K) (hδ : δ WaitLaw.none = 1)
    (h : Fin n) (g : Γ) (s : St) :
    (M.delay s₀ ar ah d).toHumanModel.cap (M.delay s₀ ar ah d).toWorld.toEventGameForm
        ((M.delay s₀ ar ah d).toWorld.weight δ)
        ((M.delay s₀ ar ah d).toRoundForm.toProfile (delayPolicy πr ar) πh') (RoundMover.human h)
        (fun _ _ => 0) g (RoundState.round none)
      = δ (WaitLaw.fixed (if d then 1 else 0)) *
        M.toHumanModel.cap M.toWorld.toEventGameForm (M.toWorld.weight δ)
          (M.toRoundForm.toProfile πr πh) (RoundMover.human h) (fun _ _ => 0) g
          (RoundState.round s₀) ∧
    (M.delay s₀ ar ah d).toHumanModel.cap (M.delay s₀ ar ah d).toWorld.toEventGameForm
        ((M.delay s₀ ar ah d).toWorld.weight δ)
        ((M.delay s₀ ar ah d).toRoundForm.toProfile (delayPolicy πr ar) πh') (RoundMover.human h)
        (fun _ _ => 0) g (RoundState.round (some s))
      = M.toHumanModel.cap M.toWorld.toEventGameForm (M.toWorld.weight δ)
          (M.toRoundForm.toProfile πr πh) (RoundMover.human h) (fun _ _ => 0) g
          (RoundState.round s) := by
  sorry

/-! ### The time refinement: inserting a copy -/

/-- the states `s` with `A s` that are refined, as originals: `(s, false)` -/
def refined (A : St → Bool) (x : St × Bool) : Bool := !x.2 && A x.1

/-- **inserting a copy** (the time refinement (R0)): before each start state `s` with `A s` an
event of duration 0 with one outcome (the single actions `ar` and `ah`) to a copy `(s, true)` of
`s`, which has the round, the time and the goal membership of `s` (the copy rule); the believed
behaviour at the inserted round is the point mass on the joint action in which each human plays
`ah` -/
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

/-- the robot's policy on a refined model: the single action at an inserted round -/
def insertPolicy [One K] (A : St → Bool) (πr : St → FinDist K Ar) (ar : Ar) :
    St × Bool → FinDist K Ar :=
  fun x => if refined A x then FinDist.pure ar else πr x.1

omit [DecidableEq St] [DecidableEq Ar] [DecidableEq Ah] in
/-- **the copy rule**: the original and the copy of a state lie in the goals of the state -/
theorem insertCopy_target [One K] (M : TickModel n St Ar Ah Γ K) (A : St → Bool) (ar : Ar)
    (ah : Ah) (g : Γ) (s : St) (b : Bool) :
    (M.insertCopy A ar ah).target g (s, b) = M.target g s := rfl

omit [DecidableEq St] [DecidableEq Ar] [DecidableEq Ah] in
/-- **inserting copies keeps the laws of a model of the Tick domain** -/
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

/-- **inserting copies keeps weak coverage**, with the transported robot policy -/
theorem insertCopy_weak [Field K] [LinearOrder K] [IsStrictOrderedRing K] [DecidableEq K]
    (M : TickModel n St Ar Ah Γ K) (hM : M.WF) (A : St → Bool) (ar : Ar) (ah : Ah)
    {πr : St → FinDist K Ar} (hr : IsPolicy M.robotMenu πr) (πh : Fin n → St → FinDist K Ah)
    (πh' : Fin n → St × Bool → FinDist K Ah)
    (hw : WeakCoverage M.toWorld M.toHumanModel (M.toRoundForm.toProfile πr πh)
      ((List.finRange n).map RoundMover.human) fun x => x.stage == 0) :
    WeakCoverage (M.insertCopy A ar ah).toWorld (M.insertCopy A ar ah).toHumanModel
      ((M.insertCopy A ar ah).toRoundForm.toProfile (insertPolicy A πr ar) πh')
      ((List.finRange n).map RoundMover.human) fun x => x.stage == 0 := by
  sorry

/-- **(R0) at the level of capabilities, for formula (1) in time** (`notes/tick-domain.md`,
(M10)): with a weight under which no wait and the wait of duration 0 weigh 1, the capability of
every goal at the original and at the copy of a state equals the old capability at the state -/
theorem insertCopy_cap [Field K] [LinearOrder K] [IsStrictOrderedRing K] [DecidableEq K]
    (M : TickModel n St Ar Ah Γ K) (hM : M.WF) (A : St → Bool) (ar : Ar) (ah : Ah)
    {πr : St → FinDist K Ar} (hr : IsPolicy M.robotMenu πr) (πh : Fin n → St → FinDist K Ah)
    (πh' : Fin n → St × Bool → FinDist K Ah) (δ : WaitLaw K → K) (hδ : δ WaitLaw.none = 1)
    (hδ0 : δ (WaitLaw.fixed 0) = 1) (h : Fin n) (g : Γ) (s : St) (b : Bool) :
    (M.insertCopy A ar ah).toHumanModel.cap (M.insertCopy A ar ah).toWorld.toEventGameForm
        ((M.insertCopy A ar ah).toWorld.weight δ)
        ((M.insertCopy A ar ah).toRoundForm.toProfile (insertPolicy A πr ar) πh')
        (RoundMover.human h) (fun _ _ => 0) g (RoundState.round (s, b))
      = M.toHumanModel.cap M.toWorld.toEventGameForm (M.toWorld.weight δ)
          (M.toRoundForm.toProfile πr πh) (RoundMover.human h) (fun _ _ => 0) g
          (RoundState.round s) := by
  sorry

end TickModel

end SafeAgents
