import Trial.Power.MainDomain

/-!
# Trial: the main domain as a type, and the operations that change states (plan task 2.20)

The specification is `notes/main-domain.md`, Sections 1.2, 2.6 and 3.5.  The general layer has no
operation that adds a human, a state or a copy of a state, so these operations are written on a
type, as for the first domain (`Trial/Power/Operations.lean`): `MainModel` extends `SyncModel` by
the duration of the round that starts at each state (0 or 1 units of time) and the time at each
state.  Its interpretation is the image of `SyncForm.toGame` in which the landing of chance has the
fixed duration of its round.

## What is here

* `MainModel`, `MainModel.durZ`, `MainModel.time`, `MainModel.eventTime`; the interpretation
  `MainModel.toGame`, `toWorld`, `toHumanModel`; the laws `MainModel.WF` (those of `SyncModel.WF`
  without coverage, and the law of the clock); `MainModel.ofSync` (a model of the first domain
  with a horizon: every duration 1, the time minus the horizon).
* The operations: `addHuman` (a bystander, as `SyncModel.addHuman`); `delay` (a new state in no
  goal before a given state, with an event of duration 0 or 1; on the first domain it leads out,
  `SyncModel.delay_not_wf`); `insertCopy` (the time refinement (R0): before each start state with
  `A`, an event of duration 0 with one outcome, to a copy of the state that has its round, its
  time and its goal membership), with the transported robot policies `delayPolicy`,
  `insertPolicy`.

## Statements

* Proved: `toGame_hold_waypoint`, `toGame_hold_sub`, `ofSync_toGame` (on a model of the first
  domain the interpretation is that of `SyncForm.toGame`), `ofSync_wf`, `delay_wf`,
  `insertCopy_wf` (the laws are kept); `insertCopy_target` (the copy rule).
* Stated, without proof (`sorry`): `toWorld_isMain` (the image satisfies the clauses of the main
  domain; it rests on `SyncForm.toGame_wf` and `SyncModel.toHumanModel_wf`, which are statements of
  the first domain); `addHuman_weak`, `delay_weak`, `insertCopy_weak` (weak coverage is kept);
  `delay_cap` and `insertCopy_cap` (the capabilities under formula (1) in time: the delay
  multiplies them by the factor of its duration, the insertion leaves them unchanged).  The proofs
  of the last five need the correspondence between a round of the image and a step of the model
  (`SyncForm.toGame_nextWaypointAt`, a statement of the first domain) and a transfer of the
  capability along the embedding of the old states; neither is in the library.
* *14 December 2026, ruling 58*: `IsMain` has the clause `unitWeights`, which the image meets
  (`SyncModel.toHumanModel_unitWeights`); `toWorld_isMain` keeps its form.

## Choices to revisit

* `dur : St → Bool` (true: one unit of time), not a law; the duration is a function of the state
  at which the round starts.
* `insertCopy` takes the actions of the inserted round as arguments, as `SyncModel.delay` does;
  the original of a state is `(s, false)`, its copy `(s, true)`; the copy of a state that is not
  refined is a state that no play reaches.
* The new state of a delay and the copies get no weight of their own: the weight of a delay is
  that of `SyncModel.delay` (the new state with the weight 1), that of a refinement the old weight
  on the originals.
-/

namespace SafeAgents

/-- **A model of the main domain, as a type**: a model of the first domain with the duration of
the round that starts at each state and the time at each state -/
structure MainModel (n : ℕ) (St Ar Ah Γ K : Type) extends SyncModel n St Ar Ah Γ K where
  /-- the duration of the round that starts at a state: `true` for one unit of time, `false`
  for none -/
  dur : St → Bool
  /-- the time at a state -/
  clock : St → ℤ

namespace MainModel

variable {n : ℕ} {St Ar Ah Γ K : Type}

/-- the duration of the round at `s`, as an integer -/
def durZ (M : MainModel n St Ar Ah Γ K) (s : St) : ℤ := if M.dur s then 1 else 0

/-- the time at a state of the image: the time of the state at which its round began -/
def time (M : MainModel n St Ar Ah Γ K) (x : SyncState St Ar Ah) : ℤ := M.clock x.base

/-- the event time at a pre-event state of the image: the time at which its round ends -/
def eventTime (M : MainModel n St Ar Ah Γ K) (y : SyncState St Ar Ah) : ℤ :=
  M.clock y.base + M.durZ y.base

/-- **The laws of a model of the main domain**: those of a model of the first domain without
coverage (ruling 59: weak coverage, which reads the robot's policy, takes its place), and the law
of the clock: a transition from `s` lands at the time of `s` plus the duration of its round -/
structure WF [Semiring K] [PartialOrder K] (M : MainModel n St Ar Ah Γ K) : Prop where
  /-- the laws of the form -/
  form : M.toSyncForm.WF
  /-- no goal label of a human is listed twice -/
  goals_nodup : ∀ h, (M.goals h).Nodup
  /-- the believed behaviour under every listed goal is a joint law -/
  cond_joint : ∀ h, ∀ g ∈ M.goals h, M.toSyncForm.IsJoint (M.cond h g)
  /-- so is the believed behaviour when no goal is conditioned on -/
  joint_joint : M.toSyncForm.IsJoint M.joint
  /-- **the law of the clock** -/
  clock_step : ∀ s, M.terminal s = false → ∀ ar ∈ M.robotMenu s, ∀ as,
    M.toSyncForm.JointAction s as → ∀ s', (M.trans s ar as).Charges s' →
      M.clock s' = M.clock s + M.durZ s

variable [DecidableEq St] [DecidableEq Ar] [DecidableEq Ah]

/-- **the interpreted game form**: the image `SyncForm.toGame` of the form, in which the landing
of chance, which ends a round, has the fixed duration of the round, and every other move takes no
time -/
def toGame [Semiring K] (M : MainModel n St Ar Ah Γ K) :
    EventGameForm M.toSyncForm.sig (SyncState St Ar Ah) K :=
  { M.toSyncForm.toGame with
    hold := fun m =>
      if m.e = SyncMover.chance then WaitLaw.fixed (if M.dur m.src.base then 1 else 0)
      else WaitLaw.none }

/-- the world model of a model of the main domain: the interpreted form and the weight on the
states at which a round starts -/
def toWorld [Semiring K] (M : MainModel n St Ar Ah Γ K) :
    WorldModel M.toSyncForm.sig (SyncState St Ar Ah) K :=
  { M.toGame with importance := M.weight.map SyncState.round }

/-- the record of a model of the main domain: that of its model of the first domain -/
def toHumanModel [Field K] [DecidableEq K] (M : MainModel n St Ar Ah Γ K) :
    HumanModel M.toSyncForm.sig (GoalSet Γ Γ (SyncState St Ar Ah) K) Γ (SyncState St Ar Ah) K :=
  M.toSyncModel.toHumanModel

/-- the move that ends a round has the fixed duration of the round -/
theorem toGame_hold_waypoint [Semiring K] (M : MainModel n St Ar Ah Γ K)
    (m : Move M.toSyncForm.sig (SyncState St Ar Ah)) (h : M.toGame.wp m.e m.y = true) :
    M.toGame.hold m = WaitLaw.fixed (if M.dur m.src.base then 1 else 0) := by
  have : m.e = SyncMover.chance := by simpa [toGame, SyncForm.toGame] using h
  simp [toGame, this]

/-- the sub-moves before it take no time -/
theorem toGame_hold_sub [Semiring K] (M : MainModel n St Ar Ah Γ K)
    (m : Move M.toSyncForm.sig (SyncState St Ar Ah)) (h : M.toGame.wp m.e m.y = false) :
    M.toGame.hold m = WaitLaw.none := by
  have : m.e ≠ SyncMover.chance := by simpa [toGame, SyncForm.toGame] using h
  simp [toGame, this]

/-- **the image lies in the main domain** (statement 3 of the first domain, for this type): the
witnesses are the robot, the humans in their order, the states of stage 0, the time of the state
at which a round began and the time at which it ends -/
theorem toWorld_isMain [Field K] [LinearOrder K] [IsStrictOrderedRing K] [DecidableEq K]
    (M : MainModel n St Ar Ah Γ K) (hM : M.WF) :
    IsMain M.toWorld M.toHumanModel SyncMover.robot ((List.finRange n).map SyncMover.human)
      (fun x => x.stage == 0) M.time M.eventTime := by
  sorry

/-! ### The models of the first domain -/

/-- **a model of the first domain with a horizon** `T` as a model of the main domain: every round
lasts one unit of time, and the time is minus the number of rounds that remain -/
def ofSync (M : SyncModel n St Ar Ah Γ K) (T : St → ℕ) : MainModel n St Ar Ah Γ K :=
  { M with dur := fun _ => true, clock := fun s => -(T s : ℤ) }

/-- on a model of the first domain the interpretation is the image of `SyncForm.toGame` -/
theorem ofSync_toGame [Semiring K] (M : SyncModel n St Ar Ah Γ K) (T : St → ℕ) :
    (ofSync M T).toGame = M.toSyncForm.toGame := by
  simp only [toGame, ofSync, ↓reduceIte]
  rfl

omit [DecidableEq St] [DecidableEq Ar] [DecidableEq Ah] in
/-- a well-formed model of the first domain with a horizon gives a well-formed model of the main
domain -/
theorem ofSync_wf [Semiring K] [PartialOrder K] {M : SyncModel n St Ar Ah Γ K} (hM : M.WF)
    {T : St → ℕ} (hT : M.toSyncForm.HasHorizon T) : (ofSync M T).WF where
  form := hM.form
  goals_nodup := hM.goals_nodup
  cond_joint := hM.cond_joint
  joint_joint := hM.joint_joint
  clock_step := fun s hs ar har as has s' hs' => by
    have := hT.step s hs ar har as has s' hs'
    simp only [ofSync, durZ, ↓reduceIte]
    omega

/-! ### Adding a human -/

/-- **adding a human** whose actions the transition kernel does not read (a bystander), as
`SyncModel.addHuman`; the durations and the clock are kept -/
def addHuman {Γ' : Type} (M : MainModel n St Ar Ah Γ K) (menu : St → List Ah)
    (goals' : List Γ') (target' : Γ' → St → Bool)
    (cond' : Fin (n + 1) → Γ ⊕ Γ' → St → FinDist K (List Ah))
    (joint' : St → FinDist K (List Ah)) : MainModel (n + 1) St Ar Ah (Γ ⊕ Γ') K :=
  { M.toSyncModel.addHuman menu goals' target' cond' joint' with dur := M.dur, clock := M.clock }

/-- **adding a human keeps weak coverage** if the new human satisfies it and the old humans'
believed laws keep their marginals (the law of the old humans' actions under the new joint law
for an old goal is the old law) -/
theorem addHuman_weak {Γ' : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [DecidableEq K] (M : MainModel n St Ar Ah Γ K) (hM : M.WF) {menu : St → List Ah}
    {goals' : List Γ'} {target' : Γ' → St → Bool}
    {cond' : Fin (n + 1) → Γ ⊕ Γ' → St → FinDist K (List Ah)}
    {joint' : St → FinDist K (List Ah)} {M' : MainModel (n + 1) St Ar Ah (Γ ⊕ Γ') K}
    (hM' : M' = M.addHuman menu goals' target' cond' joint') (hM'wf : M'.WF)
    {πr : St → FinDist K Ar} (hr : IsPolicy M.robotMenu πr) (πh : Fin n → St → FinDist K Ah)
    (πh' : Fin (n + 1) → St → FinDist K Ah)
    (hmarg : ∀ (h : Fin n), ∀ g ∈ M.goals h, ∀ s, M.terminal s = false →
      ((cond' h.castSucc (Sum.inl g) s).map (List.take n)).toFinsupp = (M.cond h g s).toFinsupp)
    (hw : WeakCoverage M.toWorld M.toHumanModel (M.toSyncForm.toProfile πr πh)
      ((List.finRange n).map SyncMover.human) fun x => x.stage == 0)
    (hnew : ∀ x : SyncState St Ar Ah, x.stage = 0 → ∃ g ∈ goals',
      0 < M'.toHumanModel.cap M'.toWorld.toEventGameForm (fun _ => 1)
        (M'.toSyncForm.toProfile πr πh') (SyncMover.human (Fin.last n)) (fun _ _ => 0)
        (Sum.inr g) x) :
    WeakCoverage M'.toWorld M'.toHumanModel (M'.toSyncForm.toProfile πr πh')
      ((List.finRange (n + 1)).map SyncMover.human) fun x => x.stage == 0 := by
  sorry

/-! ### A delay -/

/-- **a delay before the state `s₀`**: a new state `none` in no goal, whose round has the single
actions `ar` and `ah` and the duration `d` and leads to `s₀` for sure (as `SyncModel.delay`); its
time is that of `s₀` less the duration -/
def delay [One K] (M : MainModel n St Ar Ah Γ K) (s₀ : St) (ar : Ar) (ah : Ah) (d : Bool) :
    MainModel n (Option St) Ar Ah Γ K :=
  { M.toSyncModel.delay s₀ ar ah with
    dur := fun
      | none => d
      | some s => M.dur s
    clock := fun
      | none => M.clock s₀ - if d then 1 else 0
      | some s => M.clock s }

/-- the robot's policy on the model with a delay: the single action at the new state -/
abbrev delayPolicy [One K] (πr : St → FinDist K Ar) (ar : Ar) : Option St → FinDist K Ar :=
  SyncModel.delayPolicy πr ar

omit [DecidableEq St] [DecidableEq Ar] [DecidableEq Ah] in
/-- **a delay keeps the laws of a model of the main domain** (on the first domain it leads out,
since the new state lies in no goal: `SyncModel.delay_not_wf`) -/
theorem delay_wf [Semiring K] [PartialOrder K] [IsOrderedRing K] {M : MainModel n St Ar Ah Γ K}
    (hM : M.WF) (s₀ : St) (ar : Ar) (ah : Ah) (d : Bool) : (M.delay s₀ ar ah d).WF := by
  have hj : ∀ ν : St → FinDist K (List Ah), M.toSyncForm.IsJoint ν →
      (M.delay s₀ ar ah d).toSyncForm.IsJoint fun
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
      simp [delay, SyncModel.delay]
    | some s =>
      obtain ⟨h1, h2⟩ := hν s hx
      exact ⟨h1, fun as has => h2 as has⟩
  have hform : (M.delay s₀ ar ah d).toSyncForm.WF := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rintro (_ | s) hs
      · exact ⟨by simp [delay, SyncModel.delay], by simp [delay, SyncModel.delay]⟩
      · exact hM.form.robotMenu_ok s hs
    · rintro (_ | s) hs h
      · exact ⟨by simp [delay, SyncModel.delay], by simp [delay, SyncModel.delay]⟩
      · exact hM.form.humanMenu_ok s hs h
    · rintro (_ | s) hs a ha as has
      · exact FinDist.isProb_pure _
      · exact (hM.form.trans_prob s hs a ha as has).map _
    · rintro (_ | s) hs a ha as has s' hs'
      · have h' := FinDist.Charges.of_pure hs'
        subst h'
        simp [delay, SyncModel.delay]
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
    (M : MainModel n St Ar Ah Γ K) (hM : M.WF) (s₀ : St) (ar : Ar) (ah : Ah) (d : Bool)
    {πr : St → FinDist K Ar} (hr : IsPolicy M.robotMenu πr) (πh : Fin n → St → FinDist K Ah)
    (πh' : Fin n → Option St → FinDist K Ah)
    (hw : WeakCoverage M.toWorld M.toHumanModel (M.toSyncForm.toProfile πr πh)
      ((List.finRange n).map SyncMover.human) fun x => x.stage == 0) :
    WeakCoverage (M.delay s₀ ar ah d).toWorld (M.delay s₀ ar ah d).toHumanModel
      ((M.delay s₀ ar ah d).toSyncForm.toProfile (delayPolicy πr ar) πh')
      ((List.finRange n).map SyncMover.human) fun x => x.stage == 0 := by
  sorry

/-- **the capabilities after a delay** (formula (1) in time): with a weight under which no wait
weighs 1, the capability of every goal at the new state is the weight of the duration of its
round times the capability at `s₀`; at the old states it is the old capability -/
theorem delay_cap [Field K] [LinearOrder K] [IsStrictOrderedRing K] [DecidableEq K]
    (M : MainModel n St Ar Ah Γ K) (hM : M.WF) (s₀ : St) (ar : Ar) (ah : Ah) (d : Bool)
    {πr : St → FinDist K Ar} (hr : IsPolicy M.robotMenu πr) (πh : Fin n → St → FinDist K Ah)
    (πh' : Fin n → Option St → FinDist K Ah) (δ : WaitLaw K → K) (hδ : δ WaitLaw.none = 1)
    (h : Fin n) (g : Γ) (s : St) :
    (M.delay s₀ ar ah d).toHumanModel.cap (M.delay s₀ ar ah d).toWorld.toEventGameForm
        ((M.delay s₀ ar ah d).toWorld.weight δ)
        ((M.delay s₀ ar ah d).toSyncForm.toProfile (delayPolicy πr ar) πh') (SyncMover.human h)
        (fun _ _ => 0) g (SyncState.round none)
      = δ (WaitLaw.fixed (if d then 1 else 0)) *
        M.toHumanModel.cap M.toWorld.toEventGameForm (M.toWorld.weight δ)
          (M.toSyncForm.toProfile πr πh) (SyncMover.human h) (fun _ _ => 0) g
          (SyncState.round s₀) ∧
    (M.delay s₀ ar ah d).toHumanModel.cap (M.delay s₀ ar ah d).toWorld.toEventGameForm
        ((M.delay s₀ ar ah d).toWorld.weight δ)
        ((M.delay s₀ ar ah d).toSyncForm.toProfile (delayPolicy πr ar) πh') (SyncMover.human h)
        (fun _ _ => 0) g (SyncState.round (some s))
      = M.toHumanModel.cap M.toWorld.toEventGameForm (M.toWorld.weight δ)
          (M.toSyncForm.toProfile πr πh) (SyncMover.human h) (fun _ _ => 0) g
          (SyncState.round s) := by
  sorry

/-! ### The time refinement: inserting a copy -/

/-- the states `s` with `A s` that are refined, as originals: `(s, false)` -/
def refined (A : St → Bool) (x : St × Bool) : Bool := !x.2 && A x.1

/-- **inserting a copy** (the time refinement (R0)): before each start state `s` with `A s` an
event of duration 0 with one outcome (the single actions `ar` and `ah`) to a copy `(s, true)` of
`s`, which has the round, the time and the goal membership of `s` (the copy rule); the believed
behaviour at the inserted round is the point mass on the joint action in which each human plays
`ah` -/
def insertCopy [One K] (M : MainModel n St Ar Ah Γ K) (A : St → Bool) (ar : Ar) (ah : Ah) :
    MainModel n (St × Bool) Ar Ah Γ K where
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
theorem insertCopy_target [One K] (M : MainModel n St Ar Ah Γ K) (A : St → Bool) (ar : Ar)
    (ah : Ah) (g : Γ) (s : St) (b : Bool) :
    (M.insertCopy A ar ah).target g (s, b) = M.target g s := rfl

omit [DecidableEq St] [DecidableEq Ar] [DecidableEq Ah] in
/-- **inserting copies keeps the laws of a model of the main domain** -/
theorem insertCopy_wf [Semiring K] [PartialOrder K] [IsOrderedRing K]
    {M : MainModel n St Ar Ah Γ K} (hM : M.WF) (A : St → Bool) (ar : Ar) (ah : Ah) :
    (M.insertCopy A ar ah).WF := by
  have hja : ∀ x, refined A x = true →
      (M.insertCopy A ar ah).toSyncForm.JointAction x (List.replicate n ah) := by
    intro x hx
    refine ⟨by simp, by simp, fun h a ha => ?_⟩
    have : a = ah := by
      rw [List.getElem?_replicate] at ha
      split_ifs at ha; simp_all
    subst this
    simp [insertCopy, hx]
  have hja' : ∀ x, refined A x = false → ∀ as,
      (M.insertCopy A ar ah).toSyncForm.JointAction x as ↔ M.toSyncForm.JointAction x.1 as := by
    intro x hx as
    simp [SyncForm.JointAction, SyncForm.OkPrefix, insertCopy, hx]
  have hj : ∀ ν : St → FinDist K (List Ah), M.toSyncForm.IsJoint ν →
      (M.insertCopy A ar ah).toSyncForm.IsJoint fun x =>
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
    (M : MainModel n St Ar Ah Γ K) (hM : M.WF) (A : St → Bool) (ar : Ar) (ah : Ah)
    {πr : St → FinDist K Ar} (hr : IsPolicy M.robotMenu πr) (πh : Fin n → St → FinDist K Ah)
    (πh' : Fin n → St × Bool → FinDist K Ah)
    (hw : WeakCoverage M.toWorld M.toHumanModel (M.toSyncForm.toProfile πr πh)
      ((List.finRange n).map SyncMover.human) fun x => x.stage == 0) :
    WeakCoverage (M.insertCopy A ar ah).toWorld (M.insertCopy A ar ah).toHumanModel
      ((M.insertCopy A ar ah).toSyncForm.toProfile (insertPolicy A πr ar) πh')
      ((List.finRange n).map SyncMover.human) fun x => x.stage == 0 := by
  sorry

/-- **(R0) at the level of capabilities, for formula (1) in time** (`notes/main-domain.md`,
(M10)): with a weight under which no wait and the wait of duration 0 weigh 1, the capability of
every goal at the original and at the copy of a state equals the old capability at the state -/
theorem insertCopy_cap [Field K] [LinearOrder K] [IsStrictOrderedRing K] [DecidableEq K]
    (M : MainModel n St Ar Ah Γ K) (hM : M.WF) (A : St → Bool) (ar : Ar) (ah : Ah)
    {πr : St → FinDist K Ar} (hr : IsPolicy M.robotMenu πr) (πh : Fin n → St → FinDist K Ah)
    (πh' : Fin n → St × Bool → FinDist K Ah) (δ : WaitLaw K → K) (hδ : δ WaitLaw.none = 1)
    (hδ0 : δ (WaitLaw.fixed 0) = 1) (h : Fin n) (g : Γ) (s : St) (b : Bool) :
    (M.insertCopy A ar ah).toHumanModel.cap (M.insertCopy A ar ah).toWorld.toEventGameForm
        ((M.insertCopy A ar ah).toWorld.weight δ)
        ((M.insertCopy A ar ah).toSyncForm.toProfile (insertPolicy A πr ar) πh')
        (SyncMover.human h) (fun _ _ => 0) g (SyncState.round (s, b))
      = M.toHumanModel.cap M.toWorld.toEventGameForm (M.toWorld.weight δ)
          (M.toSyncForm.toProfile πr πh) (SyncMover.human h) (fun _ _ => 0) g
          (SyncState.round s) := by
  sorry

end MainModel

end SafeAgents
