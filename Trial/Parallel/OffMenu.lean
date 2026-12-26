import Trial.Parallel.SemiMarkovProduct
import SafeAgents.Power.Axioms.ParStaticCap
import SafeAgents.Models.Discount

/-!
# A believed policy off the menu: the counter-model of the static capability of the race product

The record of a member of the Tick or SemiMarkov domain asks the believed policy `π_H(a)` to keep
to the menus only for the aims `a` of goals of the human's goal set (`HumanModel.WF`).  For a goal
label outside the goal set the believed policy may charge actions off the menu.  The clauses of the
domains read the moves only (`IsMove`: actions of the menu), so a move with an action off the
menu may have any wait; the race product, whose waits are differences of the times, gives it the
wait that the times give.  The capability of a pair goal at a state where component 2 has ended can
then differ from the capability of component 1's goal (`ParAStaticCap`, `ParAStaticCap'` in
`Trial/Parallel/TickProduct.lean` and `Trial/Parallel/SemiMarkovProduct.lean`).

The counter-model here: the movers of `parSGStuckCounter`; one event, owned by the human, with the
menu `[false]`; a world with two states `s₀`, `s₁` and the time 0 everywhere, in which every action
at `s₀` lands at the terminal `s₁`, the action `false` with the fixed wait 0 and the action `true`
(off the menu) with no wait.  The human's goal set is `[true]`, with the target `s₁`; the believed
policy for the label `true` charges `false`, for the label `false` (outside the goal set) it charges
`true`.  The weight `δ₀` counts the pieces of a law of waiting times: 1 for a fixed wait, 0 for no
wait.  The product of the world with itself, at `(s₀, s₁, fresh)`, for the pair goal
`(false, true)`, has the capability 1 (`prod_cap`), while component 1's capability for `false` at
`s₀` is 0 (`world_cap_false`).  The repairs, with the goal of component 1 in the goal set, are
`parA_static_cap_of_carrier` and `parA_static_cap_of_carrier'`
(`SafeAgents/Power/Axioms/ParStaticCap.lean`).

The same believed move refutes the repairs of (PE2) and (PE1) that ask every play to end with a
waypoint move (`ParADecidedCapOfWaypointEnd`, `ParAPairGeOfWaypointEnd` and their SemiMarkov
forms, in the same two files).  A second component `world₁` has the time 0 at `s₀` and 1 at `s₁`,
the event time 1, and the fixed wait 1 for the action `false`.  (PE2): `world₁` at `s₀` with
`world` decided at once at `s₀`; under `δ₀` the pair's capability for `(false, true)` is 1
(`prod_cap_decided`: component 2 moves first, then component 1 with the believed action `true`,
which the product gives the fixed wait 1), component 1's is 0 (`world₁_cap_false`).  (PE1):
`world₁` at `s₀` with `world` at its target `s₁`; under the standard weight
`WaitLaw.discount 1 (expFactor 1)` both components' capabilities are 1, the pair's is `e^(−1)`
(`prod_cap_pair`).  The further repairs, with both goals in the goal sets, are
`parA_decided_cap_of_carrier` and its primed form (proved, in
`SafeAgents/Power/Axioms/ParDecidedCap.lean`) and `parA_pair_ge_of_carrier` and its primed form
(proved, in `SafeAgents/Power/Axioms/ParPrimeTick.lean` and `ParPrimeSemiMarkov.lean`).
-/

namespace SafeAgents

namespace parSGOffMenuCounter

open parSGStuckCounter (Mv St)

/-! ### The component -/

/-- **The signature of the counter-model**: the movers of `parSGStuckCounter`, one event type, one
belief, the actions `Bool`; every event is owned by the human; the menu is `[false]`.

It has no parameters; the result is the signature. -/
@[reducible] def sig : GameSig where
  M := Mv
  E := Unit
  B := Unit
  A := Bool
  kind := fun
    | .chance => Kind.chance
    | _ => Kind.player
  owner := fun _ => Mv.human
  menu := fun _ _ => [false]

/-- **The world model of the counter-model**: at `s₀` the event starts surely and every action
lands at `s₁`; `s₁` is terminal; every move is a waypoint; the action `false` has the fixed wait 0,
the action `true` (off the menu) no wait; the rank is 1 at `s₀` and 0 at `s₁`.

It has no parameters; the result is the world model over ℝ. -/
noncomputable def world : WorldModel sig St ℝ where
  info := fun _ _ => ()
  pre := fun
    | .s₀ => FinDist.pure ((), St.s₀)
    | .s₁ => FinDist.zero
  land := fun _ y _ => match y with
    | .s₀ => FinDist.pure St.s₁
    | .s₁ => FinDist.zero
  hold := fun m => if m.a then WaitLaw.none else WaitLaw.fixed 0
  wp := fun _ _ => true
  rank := fun
    | .s₀ => 1
    | .s₁ => 0
  importance := FinDist.zero

/-- **The integer time of the counter-model**: 0 at every state.

* `_s`: an element of `parSGStuckCounter.St`
* `s`: the state

The result is the time 0. -/
def tz (_s : St) : ℤ := 0

/-- **The time of the counter-model in the scalars**: the cast of `tz`.

* `s`: the state

The result is the time at `s`, in ℝ. -/
noncomputable abbrev tR (s : St) : ℝ := ((tz s : ℤ) : ℝ)

/-- **The one move of the world**, from `s₀` to `s₁` with the action `false`.

It has no parameters; the result is the move. -/
def move : Move sig St := ⟨St.s₀, (), St.s₀, false, St.s₁⟩

/-- The moves of the world: the one move `move`.

* `m`: the move

The result is that `m` is a move of `world` exactly when it is `move`. -/
theorem isMove_iff (m : Move sig St) : world.IsMove m ↔ m = move := by
  obtain ⟨src, e, y, act, dst⟩ := m
  cases e
  cases src <;> cases y <;> cases dst <;> cases act <;>
    simp [EventGameForm.IsMove, world, FinDist.Charges, FinDist.pure, FinDist.zero,
      EventGameForm.menuAt, sig, move]

/-- The draws of the world: the one draw `((), s₀)` at `s₀`.

* `s`: the state
* `p`: the draw

The result is that the law of the draws at `s` charges `p` exactly when `s = s₀` and
`p = ((), s₀)`. -/
theorem pre_charges_iff (s : St) (p : Unit × St) :
    (world.pre s).Charges p ↔ s = St.s₀ ∧ p = ((), St.s₀) := by
  obtain ⟨e, y⟩ := p
  cases e
  cases s <;> cases y <;> simp [world, FinDist.Charges, FinDist.pure, FinDist.zero]

/-- The form of the world is well formed.

It has no parameters; the result is `world.toEventGameForm.WF`. -/
theorem gameWF : world.toEventGameForm.WF where
  pre_nonneg := by
    intro s p hp
    cases s <;> simp [world, FinDist.zero, FinDist.pure] at hp
    subst hp
    norm_num
  pre_mass := by
    intro s
    cases s <;> simp [EventGameForm.isTerminal, world, FinDist.mass, FinDist.zero, FinDist.pure]
  menu_ok := by intro s p _; simp [EventGameForm.menuAt]
  chance_forced := by intro s p _ _; simp [EventGameForm.menuAt]
  land_prob := by
    intro s p hp act _
    obtain ⟨rfl, rfl⟩ := (pre_charges_iff s p).1 hp
    exact FinDist.isProb_pure _
  rank_lt := by
    intro m hm
    rw [(isMove_iff m).1 hm]
    simp [world, move]
  hold_wf := by
    intro m hm
    rw [(isMove_iff m).1 hm]
    exact WaitLaw.fixed_wf le_rfl

/-- The time `tz` is in the states of the world, with the fixed laws.

It has no parameters; the result is `TimeInState` of the form of `world` with the cast times. -/
theorem timeInState : world.toEventGameForm.TimeInState WaitLaw.fixed tR := by
  intro m hm
  rw [(isMove_iff m).1 hm]
  refine ⟨fun _ => ?_, fun h => by simp [world] at h⟩
  show WaitLaw.fixed 0 = WaitLaw.fixed (((0 : ℤ) : ℝ) - ((0 : ℤ) : ℝ))
  simp

/-- The time `tz` and the event time 0 are event times of the world.

It has no parameters; the result is `EventTimes` of the form of `world` with the cast times. -/
theorem eventTimes : world.toEventGameForm.EventTimes tR tR where
  land_time := fun _ _ _ => rfl
  keep := fun _ _ h => by simp [world] at h
  not_past := fun _ _ _ => le_rfl

/-! ### The record -/

/-- **The record of the counter-model**: the robot is the own mover; the human counts at every
state, with the one goal `true` of reaching `s₁`, of volume 1; the believed policy for the label `g`
charges the action `!g` (off the menu for `g = false`); the joint policy charges `false`; every
weight is 1.

It has no parameters; the result is the record over ℝ. -/
def record : HumanModel sig (GoalSet Bool Bool St ℝ) Bool St ℝ where
  own := fun i => decide (i = Mv.robot)
  relevant := fun _ => [Mv.human]
  goals := fun _ => GoalSet.listed [true] (fun _ s => decide (s = St.s₁)) fun _ => 1
  cond := fun _ g _ _ => FinDist.pure (!g)
  joint := fun _ _ => FinDist.pure false
  weight := fun _ => 1

/-- The joint policy that charges `false` at every event is a policy of the believed players.

It has no parameters; the result is `IsPolicyOn` of that joint policy on the form of `world` for
the believed players of `record`. -/
theorem false_isPolicyOn :
    InfoPolicy.IsPolicyOn (fun _ _ => FinDist.pure false : InfoPolicy sig ℝ)
      world.toEventGameForm record.believed := by
  refine ⟨fun e _ y a ha => ?_, fun _ _ _ _ _ => FinDist.isProb_pure _⟩
  have := FinDist.Charges.of_pure ha
  subst this
  exact List.mem_singleton.2 rfl

/-- The record is well formed.

It has no parameters; the result is `record.WF` on the form of `world`. -/
theorem recordWF : record.WF world.toEventGameForm GoalSet.toGoalFamily where
  own_player := by intro i hi; cases i <;> simp_all [record, sig]
  relevant_nodup := by intro _; simp [record]
  relevant_believed := by intro _ i hi; simp [record] at hi; subst hi; rfl
  joint_isPolicy := false_isPolicyOn
  cond_isPolicy := by
    intro _ _ _ g hg a ha
    have hg' : g = true := List.mem_singleton.1 hg
    have ha' : a = g := List.mem_singleton.1 ha
    subst hg' ha'
    exact false_isPolicyOn

/-- **The world is a member of the Tick domain**, with the robot `robot`, the counted human
`human`, every state a start state, the time `tz` and the event time 0.

It has no parameters; the result is `IsTick world record robot [human] (fun _ => true) tz tz`. -/
theorem isTick : IsTick world record Mv.robot [Mv.human] (fun _ => true) tz tz where
  gameWF := gameWF
  dataWF := ⟨recordWF, fun _ _ => ⟨fun _ _ => one_pos, fun _ _ _ _ => rfl,
    fun _ _ _ h => by simp [record, GoalSet.listed] at h⟩⟩
  flat := fun _ _ _ _ _ => rfl
  unitWeights := fun _ _ _ => rfl
  robot := by intro i; simp [record]
  relevant_eq := fun _ => rfl
  listed := fun _ _ => ⟨[true], fun _ s => decide (s = St.s₁), fun _ => 1, rfl⟩
  reach := fun _ _ _ _ => ⟨fun s => decide (s = St.s₁), rfl⟩
  starts := ⟨fun _ _ _ => rfl, fun _ _ h => by simp [world] at h⟩
  time := timeInState
  unit := fun _ _ _ => Or.inl rfl
  sub := fun _ _ h => by simp [world] at h
  events := eventTimes

/-- **The profile of the counter-model**: the action `false` at every label.

It has no parameters; the result is the profile over ℝ. -/
def π₀ : Profile sig ℝ := fun _ _ => FinDist.pure false

/-- The profile `π₀` is a policy.

It has no parameters; the result is `π₀.IsPolicy`. -/
theorem π₀_isPolicy : π₀.IsPolicy := by
  refine ⟨fun e b a ha => ?_, fun _ _ _ => FinDist.isProb_pure _⟩
  have := FinDist.Charges.of_pure ha
  subst this
  exact List.mem_singleton.2 rfl

/-- `μ = κ = id` is a matching of the signature with itself.

It has no parameters; the result is `GameSig.IsMatching sig sig id id`. -/
theorem isMatching : GameSig.IsMatching sig sig id id :=
  ⟨fun _ => rfl, fun _ _ => rfl, fun _ => rfl⟩

/-- **The weight of the counter-model**: the number of pieces of a law of waiting times, 1 for a
fixed wait and 0 for no wait.

* `l`: the law of waiting times

The result is the expected number of pieces. -/
noncomputable def δ₀ (l : WaitLaw ℝ) : ℝ := l.expect fun ps => (ps.length : ℝ)

/-! ### The capabilities -/

/-- **The capability of the human of the component for the label `false`** (outside its goal set)
at `s₀` is 0: the believed policy charges the action `true`, whose move has no wait and the
weight 0.

It has no parameters; the result is that `HumanModel.cap` of `record` for `false` at `s₀`, with the
weights `weight δ₀` and the continuation 0, is 0. -/
theorem world_cap_false :
    record.cap world.toEventGameForm (world.weight δ₀) π₀ Mv.human (fun _ _ => 0) false St.s₀
      = 0 := by
  rw [HumanModel.cap_listed (H := record) (h := Mv.human) rfl false]
  unfold EventGameForm.gac EventGameForm.gacBelow EventGameForm.linValue linSolve rankFix
  simp only [rankRec, linStep, EventGameForm.linConst, EventGameForm.linKernel, FinKernel.toKern,
    FinDist.expect_toFinsupp, FinDist.expect_map, FinDist.expect_reweight]
  simp [EventGameForm.moveLaw, EventGameForm.isTerminal, world, FinDist.bind, FinDist.map,
    FinDist.expect, FinDist.pure, HumanModel.aimed, EventGameForm.closeWith, believed, record,
    EventGameForm.liftInfo, EventGameForm.hit, EventGameForm.weight, δ₀, WaitLaw.none]

/-- **The capability of the pair goal `(false, true)` in the product at `(s₀, s₁, fresh)`** is 1:
the product moves as component 1, with the believed policy's action `true`, and the lifted move
has the fixed wait 0 of the product, of weight 1, and lands in the pair goal.

It has no parameters; the result is that `HumanModel.cap` of the product record for `(false, true)`
at `(s₀, s₁, fresh)`, with the weights `weight δ₀` and the continuation 0, is 1. -/
theorem prod_cap :
    (HumanModel.par id id record record).cap (world.par world id id tR tR tR tR).toEventGameForm
        ((world.par world id id tR tR tR tR).weight δ₀) (Profile.par sig sig id π₀ π₀) Mv.human
        (fun _ _ => 0) (false, true) (St.s₀, St.s₁, .fresh) = 1 := by
  have hpol : ∀ e y, (HumanModel.par id id record record).aimed
      (world.par world id id tR tR tR tR).toEventGameForm (Profile.par sig sig id π₀ π₀)
      Mv.human (false, true) (Sum.inl e) (y, St.s₁, .in₁ none)
        = (record.aimed world.toEventGameForm π₀ Mv.human false e y).map Sum.inl := fun e y =>
    parSG_closeWith_inl world.toEventGameForm world.toEventGameForm id id WaitLaw.fixed tR tR tR
      tR record.own record.own (fun i => by cases i <;> rfl) π₀ π₀ (record.cond Mv.human false)
      (record.cond Mv.human true) e (y, St.s₁, .in₁ none)
  have hx₂ : world.isTerminal St.s₁ = true := rfl
  have hexp : ∀ f, ((world.par world id id tR tR tR tR).toEventGameForm.moveLaw
      ((HumanModel.par id id record record).aimed
        (world.par world id id tR tR tR tR).toEventGameForm (Profile.par sig sig id π₀ π₀)
        Mv.human (false, true)) (St.s₀, St.s₁, .fresh)).expect f
      = (world.moveLaw (record.aimed world.toEventGameForm π₀ Mv.human false) St.s₀).expect
          fun m => f (parSGLift world.toEventGameForm id St.s₁ .fresh m) := fun f =>
    parSG_expect_moveLaw_static world.toEventGameForm world.toEventGameForm id id WaitLaw.fixed
      tR tR tR tR hx₂ _ _ hpol St.s₀ .fresh (Or.inl rfl) f
  have hL : (HumanModel.par id id record record).cap
      (world.par world id id tR tR tR tR).toEventGameForm
      ((world.par world id id tR tR tR tR).weight δ₀) (Profile.par sig sig id π₀ π₀) Mv.human
      (fun _ _ => 0) (false, true) = (world.par world id id tR tR tR tR).gac
        ((world.par world id id tR tR tR tR).weight δ₀)
        ((HumanModel.par id id record record).aimed
          (world.par world id id tR tR tR tR).toEventGameForm (Profile.par sig sig id π₀ π₀)
          Mv.human (false, true))
        (fun x => decide (x.1 = St.s₁) && decide (x.2.1 = St.s₁)) (fun _ => 0) := by
    funext x
    simp only [HumanModel.cap, HumanModel.par, GoalSet.par, record, GoalSet.listed, Meaning.par,
      List.zip_cons_cons, List.zip_nil_left, HumanModel.capability, id]
  rw [hL]
  unfold EventGameForm.gac
  rw [ite_eq_right_of_eq_false _ _ (eq_false (by decide))]
  unfold EventGameForm.gacBelow EventGameForm.linValue linSolve rankFix
  simp only [rankRec, linStep, EventGameForm.linConst, EventGameForm.linKernel, FinKernel.toKern,
    FinDist.expect_toFinsupp, FinDist.expect_map, FinDist.expect_reweight]
  rw [hexp, hexp]
  simp [EventGameForm.moveLaw, EventGameForm.isTerminal, world, FinDist.bind, FinDist.map,
    FinDist.expect, FinDist.pure, HumanModel.aimed, EventGameForm.closeWith, believed, record,
    EventGameForm.liftInfo, EventGameForm.hit, EventGameForm.weight, δ₀, WaitLaw.fixed,
    parSGLift, WorldModel.par, EventGameForm.parA, EventGameForm.parWp, parTime,
    ParPhase.isJoint₁, tz]

/-! ### A second component, whose event lasts one unit of time -/

/-- **The world model with the duration 1**: as `world`, but the action `false` has the fixed
wait 1 (the action `true`, off the menu, has no wait).

It has no parameters; the result is the world model over ℝ. -/
noncomputable def world₁ : WorldModel sig St ℝ where
  info := fun _ _ => ()
  pre := fun
    | .s₀ => FinDist.pure ((), St.s₀)
    | .s₁ => FinDist.zero
  land := fun _ y _ => match y with
    | .s₀ => FinDist.pure St.s₁
    | .s₁ => FinDist.zero
  hold := fun m => if m.a then WaitLaw.none else WaitLaw.fixed 1
  wp := fun _ _ => true
  rank := fun
    | .s₀ => 1
    | .s₁ => 0
  importance := FinDist.zero

/-- **The integer time of `world₁`**: 0 at `s₀`, 1 at `s₁`.

It has no parameters; the result is the time function (the state is the argument). -/
def t1 : St → ℤ
  | .s₀ => 0
  | .s₁ => 1

/-- **The integer event time of `world₁`**: 1 at every state.

* `_s`: an element of `parSGStuckCounter.St`
* `s`: the state

The result is the event time 1. -/
def τ1 (_s : St) : ℤ := 1

/-- **The time of `world₁` in the scalars**: the cast of `t1`.

* `s`: the state

The result is the time at `s`, in ℝ. -/
noncomputable abbrev t1R (s : St) : ℝ := ((t1 s : ℤ) : ℝ)

/-- **The event time of `world₁` in the scalars**: the cast of `τ1`.

* `s`: the state

The result is the event time at `s`, in ℝ. -/
noncomputable abbrev τ1R (s : St) : ℝ := ((τ1 s : ℤ) : ℝ)

/-- The moves of `world₁`: the one move `move`.

* `m`: the move

The result is that `m` is a move of `world₁` exactly when it is `move`. -/
theorem isMove_iff₁ (m : Move sig St) : world₁.IsMove m ↔ m = move := by
  obtain ⟨src, e, y, act, dst⟩ := m
  cases e
  cases src <;> cases y <;> cases dst <;> cases act <;>
    simp [EventGameForm.IsMove, world₁, FinDist.Charges, FinDist.pure, FinDist.zero,
      EventGameForm.menuAt, sig, move]

/-- The draws of `world₁`: the one draw `((), s₀)` at `s₀`.

* `s`: the state
* `p`: the draw

The result is that the law of the draws at `s` charges `p` exactly when `s = s₀` and
`p = ((), s₀)`. -/
theorem pre_charges_iff₁ (s : St) (p : Unit × St) :
    (world₁.pre s).Charges p ↔ s = St.s₀ ∧ p = ((), St.s₀) := by
  obtain ⟨e, y⟩ := p
  cases e
  cases s <;> cases y <;> simp [world₁, FinDist.Charges, FinDist.pure, FinDist.zero]

/-- The form of `world₁` is well formed.

It has no parameters; the result is `world₁.toEventGameForm.WF`. -/
theorem gameWF₁ : world₁.toEventGameForm.WF where
  pre_nonneg := by
    intro s p hp
    cases s <;> simp [world₁, FinDist.zero, FinDist.pure] at hp
    subst hp
    norm_num
  pre_mass := by
    intro s
    cases s <;> simp [EventGameForm.isTerminal, world₁, FinDist.mass, FinDist.zero, FinDist.pure]
  menu_ok := by intro s p _; simp [EventGameForm.menuAt]
  chance_forced := by intro s p _ _; simp [EventGameForm.menuAt]
  land_prob := by
    intro s p hp act _
    obtain ⟨rfl, rfl⟩ := (pre_charges_iff₁ s p).1 hp
    exact FinDist.isProb_pure _
  rank_lt := by
    intro m hm
    rw [(isMove_iff₁ m).1 hm]
    simp [world₁, move]
  hold_wf := by
    intro m hm
    rw [(isMove_iff₁ m).1 hm]
    exact WaitLaw.fixed_wf zero_le_one

/-- The time `t1` is in the states of `world₁`, with the fixed laws.

It has no parameters; the result is `TimeInState` of the form of `world₁` with the cast times. -/
theorem timeInState₁ : world₁.toEventGameForm.TimeInState WaitLaw.fixed t1R := by
  intro m hm
  rw [(isMove_iff₁ m).1 hm]
  refine ⟨fun _ => ?_, fun h => by simp [world₁] at h⟩
  show WaitLaw.fixed 1 = WaitLaw.fixed (((1 : ℤ) : ℝ) - ((0 : ℤ) : ℝ))
  simp

/-- The time `t1` and the event time `τ1` are event times of `world₁`.

It has no parameters; the result is `EventTimes` of the form of `world₁` with the cast times. -/
theorem eventTimes₁ : world₁.toEventGameForm.EventTimes t1R τ1R where
  land_time := fun m hm _ => by rw [(isMove_iff₁ m).1 hm]; rfl
  keep := fun _ _ h => by simp [world₁] at h
  not_past := fun x p hp => by
    obtain ⟨rfl, rfl⟩ := (pre_charges_iff₁ x p).1 hp
    show ((0 : ℤ) : ℝ) ≤ ((1 : ℤ) : ℝ)
    norm_num

/-- The joint policy that charges `false` at every event is a policy of the believed players on
the form of `world₁`.

It has no parameters; the result is `IsPolicyOn` of that joint policy on the form of `world₁` for
the believed players of `record`. -/
theorem false_isPolicyOn₁ :
    InfoPolicy.IsPolicyOn (fun _ _ => FinDist.pure false : InfoPolicy sig ℝ)
      world₁.toEventGameForm record.believed := by
  refine ⟨fun e _ y a ha => ?_, fun _ _ _ _ _ => FinDist.isProb_pure _⟩
  have := FinDist.Charges.of_pure ha
  subst this
  exact List.mem_singleton.2 rfl

/-- The record is well formed on the form of `world₁`.

It has no parameters; the result is `record.WF` on the form of `world₁`. -/
theorem recordWF₁ : record.WF world₁.toEventGameForm GoalSet.toGoalFamily where
  own_player := by intro i hi; cases i <;> simp_all [record, sig]
  relevant_nodup := by intro _; simp [record]
  relevant_believed := by intro _ i hi; simp [record] at hi; subst hi; rfl
  joint_isPolicy := false_isPolicyOn₁
  cond_isPolicy := by
    intro _ _ _ g hg a ha
    have hg' : g = true := List.mem_singleton.1 hg
    have ha' : a = g := List.mem_singleton.1 ha
    subst hg' ha'
    exact false_isPolicyOn₁

/-- **`world₁` is a member of the Tick domain**, with the robot `robot`, the counted human `human`,
every state a start state, the time `t1` and the event time `τ1`.

It has no parameters; the result is `IsTick world₁ record robot [human] (fun _ => true) t1 τ1`. -/
theorem isTick₁ : IsTick world₁ record Mv.robot [Mv.human] (fun _ => true) t1 τ1 where
  gameWF := gameWF₁
  dataWF := ⟨recordWF₁, fun _ _ => ⟨fun _ _ => one_pos, fun _ _ _ _ => rfl,
    fun _ _ _ h => by simp [record, GoalSet.listed] at h⟩⟩
  flat := fun _ _ _ _ _ => rfl
  unitWeights := fun _ _ _ => rfl
  robot := by intro i; simp [record]
  relevant_eq := fun _ => rfl
  listed := fun _ _ => ⟨[true], fun _ s => decide (s = St.s₁), fun _ => 1, rfl⟩
  reach := fun _ _ _ _ => ⟨fun s => decide (s = St.s₁), rfl⟩
  starts := ⟨fun _ _ _ => rfl, fun _ _ h => by simp [world₁] at h⟩
  time := timeInState₁
  unit := fun m hm _ => by rw [(isMove_iff₁ m).1 hm]; exact Or.inr (by decide)
  sub := fun _ _ h => by simp [world₁] at h
  events := eventTimes₁

/-- **The capability of the human of `world₁` for the label `false`** (outside its goal set) at
`s₀` under the weight `δ₀` is 0: the believed policy charges the action `true`, whose move has no
wait and the weight 0.

It has no parameters; the result is that `HumanModel.cap` of `record` on `world₁` for `false` at
`s₀`, with the weights `weight δ₀` and the continuation 0, is 0. -/
theorem world₁_cap_false :
    record.cap world₁.toEventGameForm (world₁.weight δ₀) π₀ Mv.human (fun _ _ => 0) false St.s₀
      = 0 := by
  rw [HumanModel.cap_listed (H := record) (h := Mv.human) rfl false]
  unfold EventGameForm.gac EventGameForm.gacBelow EventGameForm.linValue linSolve rankFix
  simp only [rankRec, linStep, EventGameForm.linConst, EventGameForm.linKernel, FinKernel.toKern,
    FinDist.expect_toFinsupp, FinDist.expect_map, FinDist.expect_reweight]
  simp [EventGameForm.moveLaw, EventGameForm.isTerminal, world₁, FinDist.bind, FinDist.map,
    FinDist.expect, FinDist.pure, HumanModel.aimed, EventGameForm.closeWith, believed, record,
    EventGameForm.liftInfo, EventGameForm.hit, EventGameForm.weight, δ₀, WaitLaw.none]

/-- **The capability of the human of `world₁` for the label `false` at `s₀` under the standard
weight** `WaitLaw.discount 1 (expFactor 1)` is 1: the move of the action `true` has no wait, of
weight 1, and lands at the target `s₁`.

It has no parameters; the result is that `HumanModel.cap` of `record` on `world₁` for `false` at
`s₀`, with the weights `weight (WaitLaw.discount 1 (expFactor 1))` and the continuation 0, is 1. -/
theorem world₁_cap_false_discount :
    record.cap world₁.toEventGameForm (world₁.weight (WaitLaw.discount 1 (expFactor 1))) π₀
      Mv.human (fun _ _ => 0) false St.s₀ = 1 := by
  rw [HumanModel.cap_listed (H := record) (h := Mv.human) rfl false]
  unfold EventGameForm.gac EventGameForm.gacBelow EventGameForm.linValue linSolve rankFix
  simp only [rankRec, linStep, EventGameForm.linConst, EventGameForm.linKernel, FinKernel.toKern,
    FinDist.expect_toFinsupp, FinDist.expect_map, FinDist.expect_reweight]
  simp [EventGameForm.moveLaw, EventGameForm.isTerminal, world₁, FinDist.bind, FinDist.map,
    FinDist.expect, FinDist.pure, HumanModel.aimed, EventGameForm.closeWith, believed, record,
    EventGameForm.liftInfo, EventGameForm.hit, EventGameForm.weight, WaitLaw.discount_none]

/-- **The race at `(s₀, s₀, fresh)`** of the product of `world₁` with `world`: the draw of
component 2 (event time 0) beats that of component 1 (event time 1), whose draw is stored.

It has no parameters; the result is the law of the draws of the product there. -/
theorem pre_race : (world₁.par world id id t1R τ1R tR tR).pre (St.s₀, St.s₀, .fresh)
    = (FinDist.pure (Sum.inr (), (St.s₀, St.s₀, .in₂ (some ((), St.s₀))))
      : FinDist ℝ ((GameSig.par sig sig id).E × ParState sig sig St St)) := by
  simp [WorldModel.par, EventGameForm.parA, EventGameForm.parPre, EventGameForm.parLaw₁,
    EventGameForm.parLaw₂, FinDist.race, FinDist.prod, FinDist.map, FinDist.pure, FinDist.bind,
    world, world₁, τ1, tz]
  rfl

/-- **The pending draw at `(s₀, s₁, pend₁ ((), s₀))`**: component 2 is terminal, so component 1's
stored draw starts.

It has no parameters; the result is the law of the draws of the product there. -/
theorem pre_pend : (world₁.par world id id t1R τ1R tR tR).pre (St.s₀, St.s₁, .pend₁ ((), St.s₀))
    = (FinDist.pure (Sum.inl (), (St.s₀, St.s₁, .in₁ none))
      : FinDist ℝ ((GameSig.par sig sig id).E × ParState sig sig St St)) := by
  simp [WorldModel.par, EventGameForm.parA, EventGameForm.parPre, EventGameForm.parLaw₁,
    EventGameForm.parLaw₂, FinDist.race, FinDist.prod, FinDist.map, FinDist.pure, world, world₁,
    FinDist.Charges, FinDist.zero]
  rfl

/-- The believed policy of the pair goal `(false, true)` at the event of component 2 charges the
action `false` of component 2 (its aim `true`).

It has no parameters; the result is the law of the product's action at that label. -/
theorem aimed_inr : (HumanModel.par id id record record).aimed
    (world₁.par world id id t1R τ1R tR tR).toEventGameForm (Profile.par sig sig id π₀ π₀)
    Mv.human (false, true) (Sum.inr ()) (St.s₀, St.s₀, .in₂ (some ((), St.s₀)))
    = (FinDist.pure (Sum.inr false) : FinDist ℝ (GameSig.par sig sig id).A) := by
  rfl

/-- The believed policy of the pair goal `(false, true)` at the event of component 1 charges the
action `true` of component 1 (its aim `false`), which is off the menu.

It has no parameters; the result is the law of the product's action at that label. -/
theorem aimed_inl : (HumanModel.par id id record record).aimed
    (world₁.par world id id t1R τ1R tR tR).toEventGameForm (Profile.par sig sig id π₀ π₀)
    Mv.human (false, true) (Sum.inl ()) (St.s₀, St.s₁, .in₁ none)
    = (FinDist.pure (Sum.inl true) : FinDist ℝ (GameSig.par sig sig id).A) := by
  rfl

/-- The product of `world₁` with `world` is terminal at `(s₁, s₁, fresh)`.

It has no parameters; the result is that the law of the draws there is zero. -/
theorem pre_done : (world₁.par world id id t1R τ1R tR tR).pre (St.s₁, St.s₁, .fresh)
    = (FinDist.zero : FinDist ℝ ((GameSig.par sig sig id).E × ParState sig sig St St)) := by
  simp [WorldModel.par, EventGameForm.parA, EventGameForm.parPre, EventGameForm.parLaw₁,
    EventGameForm.parLaw₂, FinDist.race, FinDist.map, world, world₁, FinDist.zero]
  rfl

/-- **The move of component 2 in the product** from `(s₀, s₀, fresh)`, with the action `false`,
to `(s₀, s₁, pend₁ ((), s₀))`.

It has no parameters; the result is the move. -/
def moveR : Move (GameSig.par sig sig id) (ParState sig sig St St) :=
  ⟨(St.s₀, St.s₀, .fresh), Sum.inr (), (St.s₀, St.s₀, .in₂ (some ((), St.s₀))), Sum.inr false,
    (St.s₀, St.s₁, .pend₁ ((), St.s₀))⟩

/-- **The move of component 1 in the product** from `(s₀, s₁, pend₁ ((), s₀))`, with the action
`true`, to `(s₁, s₁, fresh)`.

It has no parameters; the result is the move. -/
def moveL : Move (GameSig.par sig sig id) (ParState sig sig St St) :=
  ⟨(St.s₀, St.s₁, .pend₁ ((), St.s₀)), Sum.inl (), (St.s₀, St.s₁, .in₁ none), Sum.inl true,
    (St.s₁, St.s₁, .fresh)⟩

/-- The law of one move of the product from `(s₀, s₀, fresh)` under the believed policy of
`(false, true)`: the move `moveR`.

* `f`: the function of the moves

The result is that the expectation of `f` is `f moveR`. -/
theorem moveLaw_race (f : Move (GameSig.par sig sig id) (ParState sig sig St St) → ℝ) :
    ((world₁.par world id id t1R τ1R tR tR).toEventGameForm.moveLaw
      ((HumanModel.par id id record record).aimed
        (world₁.par world id id t1R τ1R tR tR).toEventGameForm (Profile.par sig sig id π₀ π₀)
        Mv.human (false, true)) (St.s₀, St.s₀, .fresh)).expect f
      = f moveR := by
  rw [EventGameForm.moveLaw, pre_race, FinDist.expect_bind, FinDist.expect_pure,
    FinDist.expect_bind, aimed_inr]
  erw [FinDist.expect_pure, FinDist.expect_map]
  have hl : (world₁.par world id id t1R τ1R tR tR).land (Sum.inr ())
      (St.s₀, St.s₀, .in₂ (some ((), St.s₀))) (Sum.inr false)
      = (FinDist.pure (St.s₀, St.s₁, .pend₁ ((), St.s₀)) : FinDist ℝ (ParState sig sig St St)) := by
    simp [WorldModel.par, EventGameForm.parA, EventGameForm.parLand, world, FinDist.map,
      FinDist.pure, ParPhase.after₂]
  dsimp only
  rw [hl, FinDist.expect_pure]
  rfl

/-- The law of one move of the product from `(s₀, s₁, pend₁ ((), s₀))` under the believed policy of
`(false, true)`: the move `moveL`.

* `f`: the function of the moves

The result is that the expectation of `f` is `f moveL`. -/
theorem moveLaw_pend (f : Move (GameSig.par sig sig id) (ParState sig sig St St) → ℝ) :
    ((world₁.par world id id t1R τ1R tR tR).toEventGameForm.moveLaw
      ((HumanModel.par id id record record).aimed
        (world₁.par world id id t1R τ1R tR tR).toEventGameForm (Profile.par sig sig id π₀ π₀)
        Mv.human (false, true)) (St.s₀, St.s₁, .pend₁ ((), St.s₀))).expect f
      = f moveL := by
  rw [EventGameForm.moveLaw, pre_pend, FinDist.expect_bind, FinDist.expect_pure,
    FinDist.expect_bind, aimed_inl]
  erw [FinDist.expect_pure, FinDist.expect_map]
  have hl : (world₁.par world id id t1R τ1R tR tR).land (Sum.inl ())
      (St.s₀, St.s₁, .in₁ none) (Sum.inl true)
      = (FinDist.pure (St.s₁, St.s₁, .fresh) : FinDist ℝ (ParState sig sig St St)) := by
    simp [WorldModel.par, EventGameForm.parA, EventGameForm.parLand, world₁, FinDist.map,
      FinDist.pure, ParPhase.after₁]
  dsimp only
  rw [hl, FinDist.expect_pure]
  rfl

/-- The product has no move from `(s₁, s₁, fresh)`.

* `σ`: any policy
* `f`: the function of the moves

The result is that the expectation of `f` is 0. -/
theorem moveLaw_done (σ : StatePolicy (GameSig.par sig sig id) (ParState sig sig St St) ℝ)
    (f : Move (GameSig.par sig sig id) (ParState sig sig St St) → ℝ) :
    ((world₁.par world id id t1R τ1R tR tR).toEventGameForm.moveLaw σ
      (St.s₁, St.s₁, .fresh)).expect f = 0 := by
  rw [EventGameForm.moveLaw, pre_done]
  rfl

/-- **The capability of the pair goal `(false, true)` at `(s₀, s₀, fresh)`** in the product of
`world₁` with `world`, under the weight `δ₀`, is 1: component 2 moves first, with a fixed wait;
then component 1 moves with the believed action `true`, which the product gives the fixed wait of
the times, of weight 1, and both land at `s₁`.

It has no parameters; the result is that `HumanModel.cap` of the product record for `(false, true)`
at `(s₀, s₀, fresh)`, with the weights `weight δ₀` and the continuation 0, is 1. -/
theorem prod_cap_decided :
    (HumanModel.par id id record record).cap
        (world₁.par world id id t1R τ1R tR tR).toEventGameForm
        ((world₁.par world id id t1R τ1R tR tR).weight δ₀) (Profile.par sig sig id π₀ π₀)
        Mv.human (fun _ _ => 0) (false, true) (St.s₀, St.s₀, .fresh) = 1 := by
  have hL : (HumanModel.par id id record record).cap
      (world₁.par world id id t1R τ1R tR tR).toEventGameForm
      ((world₁.par world id id t1R τ1R tR tR).weight δ₀) (Profile.par sig sig id π₀ π₀) Mv.human
      (fun _ _ => 0) (false, true) = (world₁.par world id id t1R τ1R tR tR).gac
        ((world₁.par world id id t1R τ1R tR tR).weight δ₀)
        ((HumanModel.par id id record record).aimed
          (world₁.par world id id t1R τ1R tR tR).toEventGameForm (Profile.par sig sig id π₀ π₀)
          Mv.human (false, true))
        (fun x => decide (x.1 = St.s₁) && decide (x.2.1 = St.s₁)) (fun _ => 0) := by
    funext x
    simp only [HumanModel.cap, HumanModel.par, GoalSet.par, record, GoalSet.listed, Meaning.par,
      List.zip_cons_cons, List.zip_nil_left, HumanModel.capability, id]
  rw [hL]
  unfold EventGameForm.gac
  rw [ite_eq_right_of_eq_false _ _ (eq_false (by decide))]
  unfold EventGameForm.gacBelow EventGameForm.linValue linSolve rankFix
  simp only [rankRec, linStep, EventGameForm.linConst, EventGameForm.linKernel, FinKernel.toKern,
    FinDist.expect_toFinsupp, FinDist.expect_map, FinDist.expect_reweight]
  rw [moveLaw_race, moveLaw_race]
  have hd0 : moveR.dst = (St.s₀, St.s₁, .pend₁ ((), St.s₀)) := rfl
  have hr0 : (world₁.par world id id t1R τ1R tR tR).rank (St.s₀, St.s₀, .fresh) = 1 + 1 := rfl
  rw [hd0, hr0]
  simp only [rankRec, linStep, EventGameForm.linConst, EventGameForm.linKernel, FinKernel.toKern,
    FinDist.expect_toFinsupp, FinDist.expect_map, FinDist.expect_reweight]
  rw [moveLaw_pend, moveLaw_pend]
  have hd1 : moveL.dst = (St.s₁, St.s₁, .fresh) := rfl
  rw [hd1, moveLaw_done, moveLaw_done]
  have hw0 : (world₁.par world id id t1R τ1R tR tR).weight δ₀ moveR = 1 := by
    simp [EventGameForm.weight, WorldModel.par, EventGameForm.parA, EventGameForm.parWp, moveR, δ₀,
      WaitLaw.fixed, world]
  have hw1 : (world₁.par world id id t1R τ1R tR tR).weight δ₀ moveL = 1 := by
    simp [EventGameForm.weight, WorldModel.par, EventGameForm.parA, EventGameForm.parWp, moveL, δ₀,
      WaitLaw.fixed, world₁, ParPhase.isJoint₁]
  have hh0 : (world₁.par world id id t1R τ1R tR tR).hit
      (fun x => decide (x.1 = St.s₁) && decide (x.2.1 = St.s₁)) moveR = false := by
    rfl
  have hh1 : (world₁.par world id id t1R τ1R tR tR).hit
      (fun x => decide (x.1 = St.s₁) && decide (x.2.1 = St.s₁)) moveL = true := by
    rfl
  simp [hw0, hw1, hh0, hh1]

/-- **The draw at `(s₀, s₁, fresh)`**: component 2 is terminal, so the draw of component 1 starts.

It has no parameters; the result is the law of the draws of the product there. -/
theorem pre_static : (world₁.par world id id t1R τ1R tR tR).pre (St.s₀, St.s₁, .fresh)
    = (FinDist.pure (Sum.inl (), (St.s₀, St.s₁, .in₁ none))
      : FinDist ℝ ((GameSig.par sig sig id).E × ParState sig sig St St)) := by
  simp [WorldModel.par, EventGameForm.parA, EventGameForm.parPre, EventGameForm.parLaw₁,
    EventGameForm.parLaw₂, FinDist.race, FinDist.map, FinDist.pure, world, world₁, FinDist.zero]
  rfl

/-- **The move of component 1 in the product** from `(s₀, s₁, fresh)`, with the action `true`, to
`(s₁, s₁, fresh)`.

It has no parameters; the result is the move. -/
def moveS : Move (GameSig.par sig sig id) (ParState sig sig St St) :=
  ⟨(St.s₀, St.s₁, .fresh), Sum.inl (), (St.s₀, St.s₁, .in₁ none), Sum.inl true,
    (St.s₁, St.s₁, .fresh)⟩

/-- The law of one move of the product from `(s₀, s₁, fresh)` under the believed policy of
`(false, true)`: the move `moveS`.

* `f`: the function of the moves

The result is that the expectation of `f` is `f moveS`. -/
theorem moveLaw_static (f : Move (GameSig.par sig sig id) (ParState sig sig St St) → ℝ) :
    ((world₁.par world id id t1R τ1R tR tR).toEventGameForm.moveLaw
      ((HumanModel.par id id record record).aimed
        (world₁.par world id id t1R τ1R tR tR).toEventGameForm (Profile.par sig sig id π₀ π₀)
        Mv.human (false, true)) (St.s₀, St.s₁, .fresh)).expect f
      = f moveS := by
  rw [EventGameForm.moveLaw, pre_static, FinDist.expect_bind, FinDist.expect_pure,
    FinDist.expect_bind, aimed_inl]
  erw [FinDist.expect_pure, FinDist.expect_map]
  have hl : (world₁.par world id id t1R τ1R tR tR).land (Sum.inl ())
      (St.s₀, St.s₁, .in₁ none) (Sum.inl true)
      = (FinDist.pure (St.s₁, St.s₁, .fresh) : FinDist ℝ (ParState sig sig St St)) := by
    simp [WorldModel.par, EventGameForm.parA, EventGameForm.parLand, world₁, FinDist.map,
      FinDist.pure, ParPhase.after₁]
  dsimp only
  rw [hl, FinDist.expect_pure]
  rfl

/-- **The capability of the pair goal `(false, true)` at `(s₀, s₁, fresh)`** in the product of
`world₁` with `world`, under the standard weight `WaitLaw.discount 1 (expFactor 1)`, is `e^(−1)`:
the product gives the believed move of component 1 (off the menu, no wait in the component) the
fixed wait 1 of the times.

It has no parameters; the result is that `HumanModel.cap` of the product record for `(false, true)`
at `(s₀, s₁, fresh)`, with the weights `weight (WaitLaw.discount 1 (expFactor 1))` and the
continuation 0, is `expFactor 1 1`. -/
theorem prod_cap_pair :
    (HumanModel.par id id record record).cap
        (world₁.par world id id t1R τ1R tR tR).toEventGameForm
        ((world₁.par world id id t1R τ1R tR tR).weight (WaitLaw.discount 1 (expFactor 1)))
        (Profile.par sig sig id π₀ π₀) Mv.human (fun _ _ => 0) (false, true)
        (St.s₀, St.s₁, .fresh) = expFactor 1 1 := by
  have hL : (HumanModel.par id id record record).cap
      (world₁.par world id id t1R τ1R tR tR).toEventGameForm
      ((world₁.par world id id t1R τ1R tR tR).weight (WaitLaw.discount 1 (expFactor 1)))
      (Profile.par sig sig id π₀ π₀) Mv.human
      (fun _ _ => 0) (false, true) = (world₁.par world id id t1R τ1R tR tR).gac
        ((world₁.par world id id t1R τ1R tR tR).weight (WaitLaw.discount 1 (expFactor 1)))
        ((HumanModel.par id id record record).aimed
          (world₁.par world id id t1R τ1R tR tR).toEventGameForm (Profile.par sig sig id π₀ π₀)
          Mv.human (false, true))
        (fun x => decide (x.1 = St.s₁) && decide (x.2.1 = St.s₁)) (fun _ => 0) := by
    funext x
    simp only [HumanModel.cap, HumanModel.par, GoalSet.par, record, GoalSet.listed, Meaning.par,
      List.zip_cons_cons, List.zip_nil_left, HumanModel.capability, id]
  rw [hL]
  unfold EventGameForm.gac
  rw [ite_eq_right_of_eq_false _ _ (eq_false (by decide))]
  unfold EventGameForm.gacBelow EventGameForm.linValue linSolve rankFix
  simp only [rankRec, linStep, EventGameForm.linConst, EventGameForm.linKernel, FinKernel.toKern,
    FinDist.expect_toFinsupp, FinDist.expect_map, FinDist.expect_reweight]
  rw [moveLaw_static, moveLaw_static]
  have hd : moveS.dst = (St.s₁, St.s₁, .fresh) := rfl
  have hr : (world₁.par world id id t1R τ1R tR tR).rank (St.s₀, St.s₁, .fresh) = 1 := rfl
  rw [hd, hr]
  simp only [rankRec, linStep, EventGameForm.linConst, EventGameForm.linKernel, FinKernel.toKern,
    FinDist.expect_toFinsupp, FinDist.expect_map, FinDist.expect_reweight]
  rw [moveLaw_done, moveLaw_done]
  have hw : (world₁.par world id id t1R τ1R tR tR).weight (WaitLaw.discount 1 (expFactor 1)) moveS
      = expFactor 1 1 := by
    simp [EventGameForm.weight, WorldModel.par, EventGameForm.parA, EventGameForm.parWp, moveS,
      WaitLaw.discount_fixed, world₁, ParPhase.isJoint₁, parTime, t1R, t1, tR, tz]
  have hh : (world₁.par world id id t1R τ1R tR tR).hit
      (fun x => decide (x.1 = St.s₁) && decide (x.2.1 = St.s₁)) moveS = true := rfl
  simp [hw, hh]

/-- **The capability of the human of `world` for the label `true` at `s₁`** is 1: `s₁` is its
target.

* `δ`: the weight of each law of waiting times

The result is that `HumanModel.cap` of `record` on `world` for `true` at `s₁`, with the weights
`weight δ` and the continuation 0, is 1. -/
theorem world_cap_true (δ : WaitLaw ℝ → ℝ) :
    record.cap world.toEventGameForm (world.weight δ) π₀ Mv.human (fun _ _ => 0) true St.s₁
      = 1 := by
  rw [HumanModel.cap_listed (H := record) (h := Mv.human) rfl true]
  unfold EventGameForm.gac
  rfl


/-- `world` ends every play with a waypoint move (every move is a waypoint).

It has no parameters; the result is `WaypointBeforeEnd` of the form of `world`. -/
theorem waypointEnd : world.toEventGameForm.WaypointBeforeEnd := fun _ _ _ => rfl

/-- `world₁` ends every play with a waypoint move (every move is a waypoint).

It has no parameters; the result is `WaypointBeforeEnd` of the form of `world₁`. -/
theorem waypointEnd₁ : world₁.toEventGameForm.WaypointBeforeEnd := fun _ _ _ => rfl

/-- `world` is decided at once at `s₀` for the target `s₁`, with `s₀` as the only instant state.

It has no parameters; the result is `DecidedAtOnce` of the form of `world` at `s₀`. -/
theorem decided :
    world.toEventGameForm.DecidedAtOnce (fun x => decide (x = St.s₀))
      (fun s => decide (s = St.s₁)) St.s₀ where
  instant := rfl
  not_terminal := rfl
  lands_terminal := fun m hm _ => by rw [(isMove_iff m).1 hm]; rfl
  goal_kept := fun h => absurd h (by decide)

/-- The weight `δ₀` gives the fixed duration 0 the factor 1.

It has no parameters; the result is `δ₀ (WaitLaw.fixed 0) = 1`. -/
theorem δ₀_fixed : δ₀ (WaitLaw.fixed 0) = 1 := by
  simp [δ₀, WaitLaw.fixed]

/-- The target `s₁` is persistent in `world` (no move leaves `s₁`).

It has no parameters; the result is `Persistent` of the form of `world` for the target `s₁`. -/
theorem persistent : world.toEventGameForm.Persistent fun s => decide (s = St.s₁) :=
  fun m hm _ => by rw [(isMove_iff m).1 hm]; rfl

/-- The target `s₁` is persistent in `world₁` (no move leaves `s₁`).

It has no parameters; the result is `Persistent` of the form of `world₁` for the target `s₁`. -/
theorem persistent₁ : world₁.toEventGameForm.Persistent fun s => decide (s = St.s₁) :=
  fun m hm _ => by rw [(isMove_iff₁ m).1 hm]; rfl

/-- `e^(−1) < 1`: the factor of the duration 1 at the rate 1.

It has no parameters; the result is `expFactor 1 1 < 1`. -/
theorem expFactor_one_lt : expFactor 1 1 < 1 := by
  unfold expFactor
  exact exp_neg_lt_one (by norm_num)

end parSGOffMenuCounter

/-! ### The disproofs -/

open parSGOffMenuCounter in
open parSGStuckCounter (Mv St) in
/-- **`ParAStaticCap` is false**: the counter-model `parSGOffMenuCounter`, the world with itself
as both components of the Tick domain (time 0 everywhere), at `(s₀, s₁, fresh)` for the pair goal
`(false, true)` with the weight `δ₀`: the pair's capability is 1 (`prod_cap`), component 1's
capability for the label `false`, which is outside the human's goal set, is 0
(`world_cap_false`) (ruling 112).  The repair is `parA_static_cap_of_carrier`.

It has no parameters; the result is `¬ ParAStaticCap`. -/
theorem not_parAStaticCap : ¬ ParAStaticCap := by
  intro h
  have h' := h isTick isTick isMatching (fun _ _ _ => rfl) rfl rfl π₀_isPolicy π₀_isPolicy δ₀
    (List.mem_singleton.2 rfl) false true (tg₂ := fun s => decide (s = St.s₁)) rfl St.s₀
    (x₂ := St.s₁) rfl le_rfl
  have hR : record.cap world.toEventGameForm (world.weight δ₀) π₀ Mv.human (fun _ _ => 0) false
      St.s₀ * (if decide (St.s₁ = St.s₁) then 1 else 0) = 0 := by
    rw [world_cap_false, zero_mul]
  exact one_ne_zero (prod_cap.symm.trans (h'.trans hR))

open parSGOffMenuCounter in
open parSGStuckCounter (Mv St) in
/-- **`ParAStaticCap'` is false**: the counter-model of `not_parAStaticCap`, whose component is a
member of the Tick domain and hence a timed member of the SemiMarkov domain
(`IsTick.toSemiMarkov`, with the times `tR`) (ruling 112).  The repair is
`parA_static_cap_of_carrier'`.

It has no parameters; the result is `¬ ParAStaticCap'`. -/
theorem not_parAStaticCap' : ¬ ParAStaticCap' := by
  intro h
  have h' := h isTick.toSemiMarkov ⟨timeInState, eventTimes⟩ isTick.toSemiMarkov
    ⟨timeInState, eventTimes⟩ isMatching (fun _ _ _ => rfl) rfl rfl π₀_isPolicy π₀_isPolicy δ₀
    (List.mem_singleton.2 rfl) false true (tg₂ := fun s => decide (s = St.s₁)) rfl St.s₀
    (x₂ := St.s₁) rfl le_rfl
  have hR : record.cap world.toEventGameForm (world.weight δ₀) π₀ Mv.human (fun _ _ => 0) false
      St.s₀ * (if decide (St.s₁ = St.s₁) then 1 else 0) = 0 := by
    rw [world_cap_false, zero_mul]
  exact one_ne_zero (prod_cap.symm.trans (h'.trans hR))

open parSGOffMenuCounter in
open parSGStuckCounter (Mv St) in
/-- **`ParADecidedCapOfWaypointEnd` is false**: the counter-model `parSGOffMenuCounter` with
`world₁` (the event of duration 1) as component 1 and `world` (decided at once at `s₀`) as
component 2, both ending every play with a waypoint move, at `(s₀, s₀, fresh)` for the pair goal
`(false, true)` with the weight `δ₀`: the pair's capability is 1 (`prod_cap_decided`), component
1's capability for the label `false`, which is outside the human's goal set, is 0
(`world₁_cap_false`) (ruling 112).  The repair is `parA_decided_cap_of_carrier`
(proved, `SafeAgents/Power/Axioms/ParDecidedCap.lean`).

It has no parameters; the result is `¬ ParADecidedCapOfWaypointEnd`. -/
theorem not_parADecidedCapOfWaypointEnd : ¬ ParADecidedCapOfWaypointEnd := by
  intro h
  have h' := h isTick₁ isTick isMatching (fun _ _ _ => rfl) rfl rfl waypointEnd₁ waypointEnd
    π₀_isPolicy π₀_isPolicy δ₀ δ₀_fixed (List.mem_singleton.2 rfl) false true
    (tg₂ := fun s => decide (s = St.s₁)) rfl (x₁ := St.s₀) decided (fun _ _ => rfl) rfl
    (fun _ _ => rfl)
  have hR : record.cap world₁.toEventGameForm (world₁.weight δ₀) π₀ Mv.human (fun _ _ => 0) false
      St.s₀ * record.cap world.toEventGameForm (world.weight δ₀) π₀ Mv.human (fun _ _ => 0) true
      St.s₀ = 0 := by
    rw [world₁_cap_false, zero_mul]
  exact one_ne_zero (prod_cap_decided.symm.trans (h'.trans hR))

open parSGOffMenuCounter in
open parSGStuckCounter (Mv St) in
/-- **`ParADecidedCapOfWaypointEnd'` is false**: the counter-model of
`not_parADecidedCapOfWaypointEnd`, whose components are members of the Tick domain and hence
timed members of the SemiMarkov domain (`IsTick.toSemiMarkov`, with the cast times), with the
duration `d = 1` (ruling 112).  The repair is
`parA_decided_cap_of_carrier'` (proved, `SafeAgents/Power/Axioms/ParDecidedCap.lean`).

It has no parameters; the result is `¬ ParADecidedCapOfWaypointEnd'`. -/
theorem not_parADecidedCapOfWaypointEnd' : ¬ ParADecidedCapOfWaypointEnd' := by
  intro h
  have h' := h isTick₁.toSemiMarkov ⟨timeInState₁, eventTimes₁⟩ isTick.toSemiMarkov
    ⟨timeInState, eventTimes⟩ isMatching (fun _ _ _ => rfl) rfl rfl waypointEnd₁ waypointEnd
    π₀_isPolicy π₀_isPolicy δ₀ δ₀_fixed (List.mem_singleton.2 rfl) false true
    (tg₂ := fun s => decide (s = St.s₁)) rfl (x₁ := St.s₀) (d := 1) one_pos decided
    (fun _ _ => rfl) rfl (fun _ _ => by norm_num [τ1R, τ1, t1R, t1])
  have hR : record.cap world₁.toEventGameForm (world₁.weight δ₀) π₀ Mv.human (fun _ _ => 0) false
      St.s₀ * record.cap world.toEventGameForm (world.weight δ₀) π₀ Mv.human (fun _ _ => 0) true
      St.s₀ = 0 := by
    rw [world₁_cap_false, zero_mul]
  exact one_ne_zero (prod_cap_decided.symm.trans (h'.trans hR))

open parSGOffMenuCounter in
open parSGStuckCounter (Mv St) in
/-- **`ParAPairGeOfWaypointEnd` is false**: the counter-model `parSGOffMenuCounter` with `world₁`
as component 1 at `s₀` and `world` as component 2 at its terminal target `s₁`, both at the time 0
and ending every play with a waypoint move, with the persistent targets `s₁`, for the pair goal
`(false, true)` and the standard weight `WaitLaw.discount 1 (expFactor 1)` (no wait 1, the
duration `d` the factor `e^(−d)`): the components' capabilities are 1
(`world₁_cap_false_discount`, the believed move off the menu has no wait) and 1
(`world_cap_true`), the pair's is `e^(−1) < 1` (`prod_cap_pair`) (ruling 112).  The repair is
`parA_pair_ge_of_carrier`.

It has no parameters; the result is `¬ ParAPairGeOfWaypointEnd`. -/
theorem not_parAPairGeOfWaypointEnd : ¬ ParAPairGeOfWaypointEnd := by
  intro h
  have h' := h isTick₁ isTick isMatching (fun _ _ _ => rfl) rfl rfl waypointEnd₁ waypointEnd
    π₀_isPolicy π₀_isPolicy (WaitLaw.discount 1 (expFactor 1)) (WaitLaw.discount_none _ _)
    (by rw [WaitLaw.discount_fixed, expFactor_zero])
    (by rw [WaitLaw.discount_fixed]; exact (expFactor_pos _ _).le)
    (by rw [WaitLaw.discount_fixed]; exact expFactor_le_one zero_le_one zero_le_one)
    (List.mem_singleton.2 rfl) false true (tg₁ := fun s => decide (s = St.s₁))
    (tg₂ := fun s => decide (s = St.s₁)) rfl rfl persistent₁ persistent (x₁ := St.s₀)
    (x₂ := St.s₁) rfl
  have hL : record.cap world₁.toEventGameForm
      (world₁.weight (WaitLaw.discount 1 (expFactor 1))) π₀ Mv.human (fun _ _ => 0) false St.s₀ *
      record.cap world.toEventGameForm (world.weight (WaitLaw.discount 1 (expFactor 1))) π₀
        Mv.human (fun _ _ => 0) true St.s₁ = 1 := by
    rw [world₁_cap_false_discount, world_cap_true, one_mul]
  exact absurd ((hL.symm.trans_le h').trans_eq prod_cap_pair) (not_le.2 expFactor_one_lt)

open parSGOffMenuCounter in
open parSGStuckCounter (Mv St) in
/-- **`ParAPairGeOfWaypointEnd'` is false**: the counter-model of `not_parAPairGeOfWaypointEnd`,
whose components are timed members of the SemiMarkov domain (`IsTick.toSemiMarkov`), with the
rate `ω = 1` and the factor `χ = expFactor 1`, which is 1 at 0, multiplicative and in `[0, 1]`
(ruling 112).  The repair is `parA_pair_ge_of_carrier'`.

It has no parameters; the result is `¬ ParAPairGeOfWaypointEnd'`. -/
theorem not_parAPairGeOfWaypointEnd' : ¬ ParAPairGeOfWaypointEnd' := by
  intro h
  have h' := h isTick₁.toSemiMarkov ⟨timeInState₁, eventTimes₁⟩ isTick.toSemiMarkov
    ⟨timeInState, eventTimes⟩ isMatching (fun _ _ _ => rfl) rfl rfl waypointEnd₁ waypointEnd
    π₀_isPolicy π₀_isPolicy 1 (expFactor 1) (expFactor_zero 1)
    (fun a b _ _ => expFactor_add 1 a b)
    (fun _ hd => ⟨(expFactor_pos _ _).le, expFactor_le_one zero_le_one hd⟩)
    (List.mem_singleton.2 rfl) false true (tg₁ := fun s => decide (s = St.s₁))
    (tg₂ := fun s => decide (s = St.s₁)) rfl rfl persistent₁ persistent (x₁ := St.s₀)
    (x₂ := St.s₁) rfl
  have hL : record.cap world₁.toEventGameForm
      (world₁.weight (WaitLaw.discount 1 (expFactor 1))) π₀ Mv.human (fun _ _ => 0) false St.s₀ *
      record.cap world.toEventGameForm (world.weight (WaitLaw.discount 1 (expFactor 1))) π₀
        Mv.human (fun _ _ => 0) true St.s₁ = 1 := by
    rw [world₁_cap_false_discount, world_cap_true, one_mul]
  exact absurd ((hL.symm.trans_le h').trans_eq prod_cap_pair) (not_le.2 expFactor_one_lt)

end SafeAgents
