import Trial.Power.SemiMarkovDomain
import Trial.Power.TickModel

/-!
# Trial: the SemiMarkov domain as a type, and the operations that change states (plan tasks 2.20
and 2.1 (b))

The specification is `notes/semi-markov-domain.md`, Sections 8.2 and 11.5.  As for the Tick
domain (`Trial/Power/TickModel.lean`), the operations that add a human or a state are written on
a type: `SemiMarkovModel` extends `RoundModel` by the law of the wait of every round, read at the
state before the landing of chance (which records the state at which the round began, the robot's
action and the humans' actions) and the landing.  Its interpretation is the image of
`RoundForm.toGame` in which the landing of chance has that law.

## What is here

* `SemiMarkovModel`, its interpretation `toGame`, `toWorld`, `toHumanModel`; the laws
  `SemiMarkovModel.WF` (those of `RoundModel.WF` without coverage, and well-formed laws of the
  waits); `HasClock` (fixed durations and a clock that counts them: the timed variant).
* `ofRound` (every wait of duration 1) and `ofTick` (the wait of the duration of the round of a
  model of the Tick domain), whose interpretations are those of `RoundForm.toGame` and
  `TickModel.toGame`.
* The operations: `addHuman` (a bystander); `delay` (a new state in no goal before a given state,
  whose round waits with a given law); `insertCopy` (the time refinement (R0): an event of
  duration 0 before each start state with `A`, to a copy of the state).

## Statements

* Proved: `toGame_hold_waypoint`, `toGame_hold_sub`, `ofRound_toGame`, `ofRound_wf`,
  `ofTick_toGame`, `ofTick_wf`, `ofTick_hasClock`, `delay_wf`, `insertCopy_wf` (the laws are
  kept; the laws of the round structure are those of `TickModel.delay_wf` and
  `TickModel.insertCopy_wf`, read through a model of the Tick domain with no time,
  `toTick0`), `insertCopy_target` (the copy rule).
* Stated, without proof (`sorry`), as their counterparts on the Tick domain:
  `toWorld_isSemiMarkov` (the image is in the SemiMarkov domain; it rests on the statements of the
  Round domain `RoundForm.toGame_wf` and `RoundModel.toHumanModel_wf`), `toWorld_timed` (with a
  clock the image is timed), `addHuman_weak`, `delay_weak`, `insertCopy_weak`, `delay_cap` (the
  delay multiplies the capabilities by the weight of its law) and `insertCopy_cap`.

## Choices to revisit

* `wait` reads the state before the landing of chance and the landing (the specification's
  `St → Ar → List Ah → St → WaitLaw K` read through that state), so that `ofRound` and `ofTick`
  have the interpretations of `RoundForm.toGame` and `TickModel.toGame` as they stand.
* The split of a wait (`splitWait` of the specification, Section 8.2) is not written: its states
  must record the actions of the round whose wait is split (`St × Option (Ar × List Ah)`); an
  open item of phase 2.
-/

namespace SafeAgents

/-- a change of the state of the paper and of the recorded sub-moves of a state of a round -/
def RoundState.map {St St' Ar Ah : Type} (f : St → St') (g : List Ah → List Ah) :
    RoundState St Ar Ah → RoundState St' Ar Ah
  | .round s => .round (f s)
  | .mid s ar as => .mid (f s) ar (g as)

/-- **A model of the SemiMarkov domain, as a type**: a model of the Round domain with the law of
the wait of every round -/
structure SemiMarkovModel (n : ℕ) (St Ar Ah Γ K : Type) extends RoundModel n St Ar Ah Γ K where
  /-- the law of the wait of the round, read at the state before the landing of chance (the state
  at which the round began, the robot's action, the humans' actions) and at the landing -/
  wait : RoundState St Ar Ah → St → WaitLaw K

namespace SemiMarkovModel

variable {n : ℕ} {St Ar Ah Γ K : Type}

/-- **The laws of a model of the SemiMarkov domain**: those of a model of the Round domain
without coverage (weak coverage takes its place, as on the Tick domain), and well-formed laws of
the waits -/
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

/-- **a clock**: the wait of the round from `s` has the fixed duration `dur s ≥ 0`, and `clock`
rises by it along every transition -/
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

/-- **the interpreted game form**: the image `RoundForm.toGame` of the form, in which the landing
of chance has the law of the wait of its round, and every other move takes no time -/
def toGame [Semiring K] (M : SemiMarkovModel n St Ar Ah Γ K) :
    EventGameForm M.toRoundForm.sig (RoundState St Ar Ah) K :=
  { M.toRoundForm.toGame with
    hold := fun m =>
      if m.e = RoundMover.chance then M.wait m.src m.dst.base else WaitLaw.none }

/-- the world model: the interpreted form and the weight on the states at which a round starts -/
def toWorld [Semiring K] (M : SemiMarkovModel n St Ar Ah Γ K) :
    WorldModel M.toRoundForm.sig (RoundState St Ar Ah) K :=
  { M.toGame with importance := M.weight.map RoundState.round }

/-- the record: that of its model of the Round domain -/
def toHumanModel [Field K] [DecidableEq K] (M : SemiMarkovModel n St Ar Ah Γ K) :
    HumanModel M.toRoundForm.sig (GoalSet Γ Γ (RoundState St Ar Ah) K) Γ (RoundState St Ar Ah) K :=
  M.toRoundModel.toHumanModel

/-- the move that ends a round has the law of the wait of the round -/
theorem toGame_hold_waypoint [Semiring K] (M : SemiMarkovModel n St Ar Ah Γ K)
    (m : Move M.toRoundForm.sig (RoundState St Ar Ah)) (h : M.toGame.wp m.e m.y = true) :
    M.toGame.hold m = M.wait m.src m.dst.base := by
  have : m.e = RoundMover.chance := by simpa [toGame, RoundForm.toGame] using h
  simp [toGame, this]

/-- the sub-moves before it take no time -/
theorem toGame_hold_sub [Semiring K] (M : SemiMarkovModel n St Ar Ah Γ K)
    (m : Move M.toRoundForm.sig (RoundState St Ar Ah)) (h : M.toGame.wp m.e m.y = false) :
    M.toGame.hold m = WaitLaw.none := by
  have : m.e ≠ RoundMover.chance := by simpa [toGame, RoundForm.toGame] using h
  simp [toGame, this]

/-- **the image lies in the SemiMarkov domain**: the witnesses are the robot, the humans in their
order and the states of stage 0 -/
theorem toWorld_isSemiMarkov [Field K] [LinearOrder K] [IsStrictOrderedRing K] [DecidableEq K]
    (M : SemiMarkovModel n St Ar Ah Γ K) (hM : M.WF) :
    IsSemiMarkov M.toWorld M.toHumanModel RoundMover.robot
      ((List.finRange n).map RoundMover.human) fun x => x.stage == 0 := by
  sorry

/-- **with a clock the image is timed**: the time of a state is the clock at the state at which
its round began, the event time the clock there plus the duration -/
theorem toWorld_timed [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (M : SemiMarkovModel n St Ar Ah Γ K) (hM : M.WF) {dur clock : St → K}
    (hc : M.HasClock dur clock) :
    M.toWorld.toEventGameForm.Timed WaitLaw.fixed (fun x => clock x.base)
      fun y => clock y.base + dur y.base := by
  sorry

/-! ### The models of the Round and Tick domains -/

/-- **a model of the Round domain** as a model of the SemiMarkov domain: every wait has the
duration 1; no horizon is needed -/
def ofRound [One K] (M : RoundModel n St Ar Ah Γ K) : SemiMarkovModel n St Ar Ah Γ K :=
  { M with wait := fun _ _ => WaitLaw.fixed 1 }

/-- on a model of the Round domain the interpretation is the image of `RoundForm.toGame` -/
theorem ofRound_toGame [Semiring K] (M : RoundModel n St Ar Ah Γ K) :
    (ofRound M).toGame = M.toRoundForm.toGame := rfl

omit [DecidableEq St] [DecidableEq Ar] [DecidableEq Ah] in
/-- a well-formed model of the Round domain gives a well-formed model of the SemiMarkov domain -/
theorem ofRound_wf [Semiring K] [PartialOrder K] [IsOrderedRing K] {M : RoundModel n St Ar Ah Γ K}
    (hM : M.WF) : (ofRound M).WF :=
  ⟨hM.form, hM.goals_nodup, hM.cond_joint, hM.joint_joint,
    fun _ _ => WaitLaw.fixed_wf zero_le_one⟩

/-- **a model of the Tick domain** as a model of the SemiMarkov domain: the wait of the round from
`s` has the fixed duration of the round -/
def ofTick [One K] [Zero K] (M : TickModel n St Ar Ah Γ K) : SemiMarkovModel n St Ar Ah Γ K :=
  { M.toRoundModel with wait := fun y _ => WaitLaw.fixed (if M.dur y.base then 1 else 0) }

/-- on a model of the Tick domain the interpretation is `TickModel.toGame` -/
theorem ofTick_toGame [Semiring K] (M : TickModel n St Ar Ah Γ K) :
    (ofTick M).toGame = M.toGame := rfl

omit [DecidableEq St] [DecidableEq Ar] [DecidableEq Ah] in
/-- a well-formed model of the Tick domain gives a well-formed model of the SemiMarkov domain -/
theorem ofTick_wf [Semiring K] [PartialOrder K] [IsOrderedRing K] {M : TickModel n St Ar Ah Γ K}
    (hM : M.WF) : (ofTick M).WF :=
  ⟨hM.form, hM.goals_nodup, hM.cond_joint, hM.joint_joint, fun _ _ =>
    WaitLaw.fixed_wf (by split_ifs <;> simp)⟩

omit [DecidableEq St] [DecidableEq Ar] [DecidableEq Ah] in
/-- a model of the Tick domain has a clock: its durations and its time, cast into the scalars -/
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

/-- the model of the Tick domain with the round structure of `M`, every duration 0 and the clock
0 -/
def toTick0 (M : SemiMarkovModel n St Ar Ah Γ K) : TickModel n St Ar Ah Γ K :=
  { M.toRoundModel with dur := fun _ => false, clock := fun _ => 0 }

omit [DecidableEq St] [DecidableEq Ar] [DecidableEq Ah] in
theorem toTick0_wf [Semiring K] [PartialOrder K] {M : SemiMarkovModel n St Ar Ah Γ K}
    (hM : M.WF) : M.toTick0.WF :=
  ⟨hM.form, hM.goals_nodup, hM.cond_joint, hM.joint_joint, fun _ _ _ _ _ _ _ _ => by
    simp [toTick0, TickModel.durZ]⟩

/-! ### Adding a human -/

/-- **adding a human** whose actions the transition kernel and the waits do not read (a
bystander), as `RoundModel.addHuman` -/
def addHuman {Γ' : Type} (M : SemiMarkovModel n St Ar Ah Γ K) (menu : St → List Ah)
    (goals' : List Γ') (target' : Γ' → St → Bool)
    (cond' : Fin (n + 1) → Γ ⊕ Γ' → St → FinDist K (List Ah))
    (joint' : St → FinDist K (List Ah)) : SemiMarkovModel (n + 1) St Ar Ah (Γ ⊕ Γ') K :=
  { M.toRoundModel.addHuman menu goals' target' cond' joint' with
    wait := fun y s' => M.wait (y.map id (List.take n)) s' }

/-- **adding a human keeps weak coverage**, under the hypotheses of `TickModel.addHuman_weak` -/
theorem addHuman_weak {Γ' : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [DecidableEq K] (M : SemiMarkovModel n St Ar Ah Γ K) (hM : M.WF) {menu : St → List Ah}
    {goals' : List Γ'} {target' : Γ' → St → Bool}
    {cond' : Fin (n + 1) → Γ ⊕ Γ' → St → FinDist K (List Ah)}
    {joint' : St → FinDist K (List Ah)} {M' : SemiMarkovModel (n + 1) St Ar Ah (Γ ⊕ Γ') K}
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
actions `ar` and `ah`, waits with the law `l` and leads to `s₀` for sure (as `RoundModel.delay`) -/
def delay [One K] (M : SemiMarkovModel n St Ar Ah Γ K) (s₀ : St) (ar : Ar) (ah : Ah)
    (l : WaitLaw K) : SemiMarkovModel n (Option St) Ar Ah Γ K :=
  { M.toRoundModel.delay s₀ ar ah with
    wait := fun y s' =>
      match y.base, s' with
      | some _, some s' => M.wait (y.map (fun s => s.getD s₀) id) s'
      | _, _ => l }

omit [DecidableEq St] [DecidableEq Ar] [DecidableEq Ah] in
/-- **a delay keeps the laws** if its law is well-formed -/
theorem delay_wf [Semiring K] [PartialOrder K] [IsOrderedRing K]
    {M : SemiMarkovModel n St Ar Ah Γ K} (hM : M.WF) (s₀ : St) (ar : Ar) (ah : Ah)
    {l : WaitLaw K} (hl : l.WF) : (M.delay s₀ ar ah l).WF := by
  have h := TickModel.delay_wf (toTick0_wf hM) s₀ ar ah false
  refine ⟨h.form, h.goals_nodup, h.cond_joint, h.joint_joint, fun y s' => ?_⟩
  simp only [delay]
  split
  · exact hM.wait_wf _ _
  · exact hl

/-- **a delay keeps weak coverage**, as `TickModel.delay_weak` -/
theorem delay_weak [Field K] [LinearOrder K] [IsStrictOrderedRing K] [DecidableEq K]
    (M : SemiMarkovModel n St Ar Ah Γ K) (hM : M.WF) (s₀ : St) (ar : Ar) (ah : Ah) (l : WaitLaw K)
    {πr : St → FinDist K Ar} (hr : IsPolicy M.robotMenu πr) (πh : Fin n → St → FinDist K Ah)
    (πh' : Fin n → Option St → FinDist K Ah)
    (hw : WeakCoverage M.toWorld M.toHumanModel (M.toRoundForm.toProfile πr πh)
      ((List.finRange n).map RoundMover.human) fun x => x.stage == 0) :
    WeakCoverage (M.delay s₀ ar ah l).toWorld (M.delay s₀ ar ah l).toHumanModel
      ((M.delay s₀ ar ah l).toRoundForm.toProfile (TickModel.delayPolicy πr ar) πh')
      ((List.finRange n).map RoundMover.human) fun x => x.stage == 0 := by
  sorry

/-- **the capabilities after a delay**: with a weight under which no wait weighs 1, the capability
of every goal at the new state is the weight of the law of the delay times the capability at
`s₀`; at the old states it is the old capability -/
theorem delay_cap [Field K] [LinearOrder K] [IsStrictOrderedRing K] [DecidableEq K]
    (M : SemiMarkovModel n St Ar Ah Γ K) (hM : M.WF) (s₀ : St) (ar : Ar) (ah : Ah) (l : WaitLaw K)
    {πr : St → FinDist K Ar} (hr : IsPolicy M.robotMenu πr) (πh : Fin n → St → FinDist K Ah)
    (πh' : Fin n → Option St → FinDist K Ah) (δ : WaitLaw K → K) (hδ : δ WaitLaw.none = 1)
    (h : Fin n) (g : Γ) (s : St) :
    (M.delay s₀ ar ah l).toHumanModel.cap (M.delay s₀ ar ah l).toWorld.toEventGameForm
        ((M.delay s₀ ar ah l).toWorld.weight δ)
        ((M.delay s₀ ar ah l).toRoundForm.toProfile (TickModel.delayPolicy πr ar) πh')
        (RoundMover.human h) (fun _ _ => 0) g (RoundState.round none)
      = δ l * M.toHumanModel.cap M.toWorld.toEventGameForm (M.toWorld.weight δ)
          (M.toRoundForm.toProfile πr πh) (RoundMover.human h) (fun _ _ => 0) g
          (RoundState.round s₀) ∧
    (M.delay s₀ ar ah l).toHumanModel.cap (M.delay s₀ ar ah l).toWorld.toEventGameForm
        ((M.delay s₀ ar ah l).toWorld.weight δ)
        ((M.delay s₀ ar ah l).toRoundForm.toProfile (TickModel.delayPolicy πr ar) πh')
        (RoundMover.human h) (fun _ _ => 0) g (RoundState.round (some s))
      = M.toHumanModel.cap M.toWorld.toEventGameForm (M.toWorld.weight δ)
          (M.toRoundForm.toProfile πr πh) (RoundMover.human h) (fun _ _ => 0) g
          (RoundState.round s) := by
  sorry

/-! ### The time refinement: inserting a copy -/

/-- **inserting a copy** (the time refinement (R0)): before each start state `s` with `A s` an
event of duration 0 with one outcome to a copy `(s, true)` of `s`, as `TickModel.insertCopy`; the
copy has the waits of `s` -/
def insertCopy [One K] [Zero K] (M : SemiMarkovModel n St Ar Ah Γ K) (A : St → Bool) (ar : Ar)
    (ah : Ah) : SemiMarkovModel n (St × Bool) Ar Ah Γ K :=
  { (M.toTick0.insertCopy A ar ah).toRoundModel with
    wait := fun y s' =>
      if TickModel.refined A y.base then WaitLaw.fixed 0 else M.wait (y.map Prod.fst id) s'.1 }

omit [DecidableEq St] [DecidableEq Ar] [DecidableEq Ah] in
/-- **the copy rule**: the original and the copy of a state lie in the goals of the state -/
theorem insertCopy_target [One K] [Zero K] (M : SemiMarkovModel n St Ar Ah Γ K) (A : St → Bool)
    (ar : Ar) (ah : Ah) (g : Γ) (s : St) (b : Bool) :
    (M.insertCopy A ar ah).target g (s, b) = M.target g s := rfl

omit [DecidableEq St] [DecidableEq Ar] [DecidableEq Ah] in
/-- **inserting copies keeps the laws** -/
theorem insertCopy_wf [Semiring K] [PartialOrder K] [IsOrderedRing K]
    {M : SemiMarkovModel n St Ar Ah Γ K} (hM : M.WF) (A : St → Bool) (ar : Ar) (ah : Ah) :
    (M.insertCopy A ar ah).WF := by
  have h := TickModel.insertCopy_wf (toTick0_wf hM) A ar ah
  refine ⟨h.form, h.goals_nodup, h.cond_joint, h.joint_joint, fun y s' => ?_⟩
  simp only [insertCopy]
  split_ifs
  · exact WaitLaw.fixed_wf le_rfl
  · exact hM.wait_wf _ _

/-- **inserting copies keeps weak coverage**, with the transported robot policy -/
theorem insertCopy_weak [Field K] [LinearOrder K] [IsStrictOrderedRing K] [DecidableEq K]
    (M : SemiMarkovModel n St Ar Ah Γ K) (hM : M.WF) (A : St → Bool) (ar : Ar) (ah : Ah)
    {πr : St → FinDist K Ar} (hr : IsPolicy M.robotMenu πr) (πh : Fin n → St → FinDist K Ah)
    (πh' : Fin n → St × Bool → FinDist K Ah)
    (hw : WeakCoverage M.toWorld M.toHumanModel (M.toRoundForm.toProfile πr πh)
      ((List.finRange n).map RoundMover.human) fun x => x.stage == 0) :
    WeakCoverage (M.insertCopy A ar ah).toWorld (M.insertCopy A ar ah).toHumanModel
      ((M.insertCopy A ar ah).toRoundForm.toProfile (TickModel.insertPolicy A πr ar) πh')
      ((List.finRange n).map RoundMover.human) fun x => x.stage == 0 := by
  sorry

/-- **(R0) at the level of capabilities**: with a weight under which no wait and the wait of
duration 0 weigh 1, the capability of every goal at the original and at the copy of a state
equals the old capability at the state -/
theorem insertCopy_cap [Field K] [LinearOrder K] [IsStrictOrderedRing K] [DecidableEq K]
    (M : SemiMarkovModel n St Ar Ah Γ K) (hM : M.WF) (A : St → Bool) (ar : Ar) (ah : Ah)
    {πr : St → FinDist K Ar} (hr : IsPolicy M.robotMenu πr) (πh : Fin n → St → FinDist K Ah)
    (πh' : Fin n → St × Bool → FinDist K Ah) (δ : WaitLaw K → K) (hδ : δ WaitLaw.none = 1)
    (hδ0 : δ (WaitLaw.fixed 0) = 1) (h : Fin n) (g : Γ) (s : St) (b : Bool) :
    (M.insertCopy A ar ah).toHumanModel.cap (M.insertCopy A ar ah).toWorld.toEventGameForm
        ((M.insertCopy A ar ah).toWorld.weight δ)
        ((M.insertCopy A ar ah).toRoundForm.toProfile (TickModel.insertPolicy A πr ar) πh')
        (RoundMover.human h) (fun _ _ => 0) g (RoundState.round (s, b))
      = M.toHumanModel.cap M.toWorld.toEventGameForm (M.toWorld.weight δ)
          (M.toRoundForm.toProfile πr πh) (RoundMover.human h) (fun _ _ => 0) g
          (RoundState.round s) := by
  sorry

end SemiMarkovModel

end SafeAgents
