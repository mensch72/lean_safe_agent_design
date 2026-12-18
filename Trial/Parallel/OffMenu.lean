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

end SafeAgents
