import SafeAgents.Power.Axioms.SemiMarkovReadings

/-!
# Level C: (C3) conflicts with (C1c) and with (C4a), on the Tick domain and on the timed part

The strict part of (C3) read at states (`AxiomC3Tick`) fails for every capability object that
meets (C1c) on the Tick domain (`AxiomC1cTick`; `FindingC3StatesC1c`, (M2)), and (C3-t)
(`AxiomC3t`) fails for every capability object that meets (C4a) (`AxiomC4aTick`;
`FindingC4aC3t`, (M3)); the same on the timed part of the SemiMarkov domain
(`FindingC3StatesC1cSM`, `FindingC4aC3tSM`).  Moved from `Trial/Power/TickReadings.lean` and
`Trial/Power/SemiMarkovReadings.lean` in Phase A (plan task 3.8 (b)), with names, statements and
documentation comments unchanged; the proofs and the counter-situation (namespace `domQBTimeC`)
are new.

The counter-situation `domQBTimeC.sit`, over any ordered field: the start state `a0` (time 0)
has a sure event of duration 0 into the state `b` (time 0), the start state `a1` (time `-1`) a
sure event of duration 1 into `b`; `b` is terminal and the goal `toB` is `{b}`.  The hitting time
of `toB` is 0 from `a0` and from `b`, and 1 from `a1`.

* (M2): (C1c) gives `a0` the capability of `b`, which (C3) at states asks to be 1 at `b` and
  below 1 at `a0`, outside the goal.
* (M3): the steps at `a0` and at `a1` have the same law of the next capability (that of `b`) and
  the durations 0 and 1, so (C4a) gives them one value; (C3-t) asks 1 at `a0`, where the goal is
  attained now, and below 1 at `a1`, where it is not.

The timed reading `domQBTimeC.timed` casts the integer times to the scalars; it lies in the timed
part of the SemiMarkov domain (`domQBTimeC.timed_adm`).
-/

namespace SafeAgents

namespace domQBTimeC

/-- **The states of the counter-situation**.

The result is the type of the three states; its constructors are below. -/
inductive St : Type
  /-- the start state at time 0 whose event, of duration 0, ends at `b` -/
  | a0
  /-- the start state at time `-1` whose event, of duration 1, ends at `b` -/
  | a1
  /-- the terminal start state, the goal `toB` -/
  | b
  deriving DecidableEq

/-- **The movers of the counter-situation**.

The result is the type of the three movers; its constructors are below. -/
inductive Mv : Type
  /-- the robot -/
  | robot
  /-- the human -/
  | human
  /-- the chance mover, which owns every event -/
  | chance
  deriving DecidableEq

/-- **The goals of the counter-situation**.

The result is the type of the two goals; its constructors are below. -/
inductive Gl : Type
  /-- the goal `{b}` -/
  | toB
  /-- the goal of all states -/
  | all
  deriving DecidableEq

/-- **The signature of the counter-situation**: the movers `Mv`, one event type, one belief and
one action; every event is owned by the chance mover `chance`; the menu is `[()]`.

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

/-- **The time in a state of the counter-situation**: `-1` at `a1`, 0 elsewhere.

* `s`: the state

The result is the time in `s`, an integer. -/
def clock (s : St) : ℤ :=
  match s with
  | .a1 => -1
  | _ => 0

/-- **The world model of the counter-situation**: at `a0` and at `a1` the one event starts
surely and lands at `b`; `b` is terminal; the wait of a move is fixed, the difference of the
times of its target and its source (0 from `a0`, 1 from `a1`); every event is a waypoint; the
ranks are 1 at `a0` and `a1` and 0 at `b`.

* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: `K` is an ordered field

The result is the world model over `K`. -/
def world (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K] : WorldModel sig St K where
  info := fun _ _ => ()
  pre := fun
    | .a0 => ⟨[(((), St.a0), 1)]⟩
    | .a1 => ⟨[(((), St.a1), 1)]⟩
    | .b => FinDist.zero
  land := fun _ y' _ => match y' with
    | .a0 => FinDist.pure St.b
    | .a1 => FinDist.pure St.b
    | .b => FinDist.zero
  hold := fun m => WaitLaw.fixed ((clock m.dst : K) - (clock m.src : K))
  wp := fun _ _ => true
  rank := fun
    | .b => 0
    | _ => 1
  importance := FinDist.zero

/-- **The goal sets of the counter-situation as predicates**: `toB` is `{b}`, `all` every state.

* `a`: the goal
* `s`: the state

The result is whether `s` lies in `a`. -/
def target (a : Gl) (s : St) : Bool :=
  match a with
  | .toB => decide (s = St.b)
  | .all => true

/-- **The record of the humans of the counter-situation**: the robot is `robot`, the relevant
human `human`; every mover has the listed goals `toB`, `all` with the volume 1; no believed
behaviour is charged (there are no player events); every weight is 1.

* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: `K` is an ordered field

The result is the record of the humans over `K`. -/
def record (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K] :
    HumanModel sig (GoalSet Gl Gl St K) Gl St K where
  own := fun i => decide (i = Mv.robot)
  relevant := fun _ => [Mv.human]
  goals := fun _ => GoalSet.listed [Gl.toB, Gl.all] target fun _ => 1
  cond := fun _ _ _ _ => FinDist.zero
  joint := fun _ _ => FinDist.zero
  weight := fun _ => 1

/-- **The counter-situation on the Tick domain**: the world model `world`, the record `record`,
the robot `robot`, the counted human `human`, every state a start state, the time `clock`, every
event ending at time 0, and the robot's only policy.

* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: `K` is an ordered field

The result is the situation of the Tick domain over `K`. -/
def sit (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K] : TickSit K where
  S := sig
  X := St
  Γ := Gl
  decX := inferInstance
  W := world K
  H := record K
  r := Mv.robot
  humans := [Mv.human]
  start := fun _ => true
  t := clock
  τ := fun _ => 0
  π := fun _ _ => FinDist.pure ()

/-- **The counter-situation as a timed situation**: `sit` with the integer times cast to `K`.

* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: `K` is an ordered field

The result is the timed situation over `K`. -/
def timed (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K] : TimedSit K where
  S := sig
  X := St
  Γ := Gl
  decX := inferInstance
  W := world K
  H := record K
  r := Mv.robot
  humans := [Mv.human]
  start := fun _ => true
  π := fun _ _ => FinDist.pure ()
  t := fun s => ((sit K).t s : K)
  τ := fun s => ((sit K).τ s : K)

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- **The moves of the counter-situation**: the event at `a0` into `b` and that at `a1`.

* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: `K` is an ordered field
* `m`: the move

The result is that `m` is a move of `world K` exactly if it is one of the two. -/
private theorem isMove_iff (m : Move sig St) : (world K).IsMove m ↔
    (m = ⟨St.a0, (), St.a0, (), St.b⟩ ∨ m = ⟨St.a1, (), St.a1, (), St.b⟩) := by
  obtain ⟨src, e, y', a, dst⟩ := m
  cases a
  cases e
  cases src <;> cases y' <;> cases dst <;>
    simp [EventGameForm.IsMove, world, FinDist.Charges, FinDist.pure, FinDist.zero,
      EventGameForm.menuAt, sig]

/-- **The events that start in the counter-situation**.

* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: `K` is an ordered field
* `s`: the state
* `p`: the event type and the state at its start

The result is that the law of the events at `s` charges `p` exactly if `s` is `a0` or `a1` and
`p` is the event at `s`. -/
private theorem pre_charges_iff (s : St) (p : Unit × St) : ((world K).pre s).Charges p ↔
    (s = St.a0 ∧ p = ((), St.a0)) ∨ (s = St.a1 ∧ p = ((), St.a1)) := by
  obtain ⟨e, y'⟩ := p
  cases e
  cases s <;> cases y' <;> simp [world, FinDist.Charges, FinDist.zero]

/-- **The world model of the counter-situation is well formed**.

* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: `K` is an ordered field

The result is that the event game form of `world K` is well formed. -/
private theorem gameWF : (world K).toEventGameForm.WF where
  pre_nonneg := by
    intro s p hp
    cases s <;> simp [world, FinDist.zero] at hp <;> subst hp <;> norm_num
  pre_mass := by
    intro s
    cases s <;> simp [EventGameForm.isTerminal, world, FinDist.mass, FinDist.zero]
  menu_ok := by intro s p _; simp [EventGameForm.menuAt]
  chance_forced := by intro s p _ _; simp [EventGameForm.menuAt]
  land_prob := by
    intro s p hp a _
    rcases (pre_charges_iff s p).1 hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      refine ⟨?_, ?_⟩ <;>
      simp [world, FinDist.NonNeg, FinDist.mass, FinDist.pure]
  rank_lt := by
    intro m hm
    rcases (isMove_iff m).1 hm with rfl | rfl <;> simp [world]
  hold_wf := by
    intro m hm
    rcases (isMove_iff m).1 hm with rfl | rfl
    · exact WaitLaw.fixed_wf (by simp [clock])
    · exact WaitLaw.fixed_wf (by simp [clock])

/-- **The record of the counter-situation is well formed**.

* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: `K` is an ordered field

The result is that `record K` is well formed over the event game form of `world K`. -/
private theorem recordWF : (record K).WF (world K).toEventGameForm GoalSet.toGoalFamily where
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

/-- **The goal sets of the counter-situation are well formed**.

* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: `K` is an ordered field
* `h`: the mover

The result is that the goal set of `h` in `record K` is well formed. -/
private theorem goals_wf (h : Mv) : ((record K).goals h).WF where
  volume_pos := by intro _ _; simp [record, GoalSet.listed]
  aims_reach := by intro _ _ _ _; simp [record, GoalSet.listed]
  aims_waypoints := by intro _ _ _ hm; simp [record, GoalSet.listed] at hm

/-- **The counter-situation lies in the Tick domain**.

* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: `K` is an ordered field

The result is the witnesses of `IsTick` for `sit K`. -/
private theorem isTick : IsTick (sit K).W (sit K).H (sit K).r (sit K).humans (sit K).start
    (sit K).t (sit K).τ where
  gameWF := gameWF
  dataWF := ⟨recordWF, fun h _ => goals_wf h⟩
  flat := by intro _ h hh g _; simp [sit, record, GoalSet.listed]
  unitWeights := by intro _ _ _; rfl
  robot := by intro i; cases i <;> simp [sit, record]
  relevant_eq := by intro _; rfl
  listed := by intro h _; exact ⟨_, _, _, rfl⟩
  reach := by intro h _ g _; exact ⟨_, rfl⟩
  starts := ⟨fun _ _ _ => rfl, fun _ _ hw => by simp [sit, world] at hw⟩
  time := by
    intro m hm
    refine ⟨fun _ => rfl, fun hw => by simp [sit, world] at hw⟩
  unit := by
    intro m hm _
    rcases (isMove_iff m).1 hm with rfl | rfl <;> simp [sit, clock]
  sub := by intro m _ hw; simp [sit, world] at hw
  events := by
    refine ⟨fun m hm _ => ?_, fun m _ hw => by simp [sit, world] at hw, fun x p hp => ?_⟩
    · rcases (isMove_iff m).1 hm with rfl | rfl <;> rfl
    · rcases (pre_charges_iff x p).1 hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [sit, clock]

/-- **The robot's profile of the counter-situation is a policy**.

* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: `K` is an ordered field

The result is that the profile of `sit K` is a policy. -/
private theorem isPolicy : (sit K).π.IsPolicy := by
  refine ⟨fun e b a _ => ?_, fun e b _ => ?_⟩
  · exact List.mem_singleton.2 rfl
  · exact FinDist.isProb_pure _

/-- **The capability of the goal of all states is 1**.

* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: `K` is an ordered field
* `w`: the weights of the moves
* `s`: the state

The result is that the capability of `human` for the goal `all` at `s` is 1. -/
private theorem cap_all (w : Move sig St → K) (s : St) :
    (sit K).H.cap (sit K).W.toEventGameForm w (sit K).π Mv.human (fun _ _ => 0) Gl.all s
      = 1 := by
  simp [HumanModel.cap, HumanModel.capability, sit, record, GoalSet.listed, EventGameForm.gac,
    target]

/-- **Weak coverage holds in the counter-situation**, through the goal of all states.

* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: `K` is an ordered field

The result is weak coverage for `sit K` at its start states. -/
private theorem weak :
    WeakCoverage (sit K).W (sit K).H (sit K).π (sit K).humans (sit K).start := by
  intro h hh s _
  have hh' : h = Mv.human := List.mem_singleton.1 hh
  subst hh'
  exact ⟨Gl.all, by simp [sit, record, GoalSet.listed],
    lt_of_lt_of_eq zero_lt_one (cap_all _ s).symm⟩

/-- **The counter-situation is admissible**.

* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: `K` is an ordered field

The result is that `sit K` is admissible. -/
private theorem sit_adm : (sit K).Adm := ⟨isTick, isPolicy, weak⟩

/-- **The goal `toB` is a goal of the counted human**.

* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: `K` is an ordered field

The result is that `toB` is a goal of `human` in `sit K`. -/
private theorem isGoal : (sit K).IsGoal Mv.human Gl.toB :=
  ⟨List.mem_singleton.2 rfl, by simp [sit, record, GoalSet.listed]⟩

/-- **The law of the histories from `a0`**: the one move into `b`, surely.

* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: `K` is an ordered field
* `h`: the human
* `g`: the goal

The result is that the law of the histories from `a0` is the move from `a0` into `b` with the
weight `1 * (1 * 1) * 1`. -/
private theorem law_a0 (h : Mv) (g : Gl) :
    (sit K).law h g St.a0 = ⟨[([⟨St.a0, (), St.a0, (), St.b⟩], 1 * (1 * 1) * 1)]⟩ := by
  simp only [TickSit.law, sit, EventGameForm.pathLawFrom, world,
    EventGameForm.pathLaw, EventGameForm.moveLaw, EventGameForm.isTerminal]
  rfl

/-- **The law of the histories from `a1`**: the one move into `b`, surely.

* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: `K` is an ordered field
* `h`: the human
* `g`: the goal

The result is that the law of the histories from `a1` is the move from `a1` into `b` with the
weight `1 * (1 * 1) * 1`. -/
private theorem law_a1 (h : Mv) (g : Gl) :
    (sit K).law h g St.a1 = ⟨[([⟨St.a1, (), St.a1, (), St.b⟩], 1 * (1 * 1) * 1)]⟩ := by
  simp only [TickSit.law, sit, EventGameForm.pathLawFrom, world,
    EventGameForm.pathLaw, EventGameForm.moveLaw, EventGameForm.isTerminal]
  rfl

/-- **The law of the histories from `b`**: the empty history, surely.

* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: `K` is an ordered field
* `h`: the human
* `g`: the goal

The result is that the law of the histories from `b` is the point mass at the empty history. -/
private theorem law_b (h : Mv) (g : Gl) : (sit K).law h g St.b = FinDist.pure [] := by
  simp only [TickSit.law, sit, EventGameForm.pathLawFrom, world, EventGameForm.pathLaw]

/-- **The hitting time of `toB` from `a0` is 0**.

* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: `K` is an ordered field

The result is that the law of the hitting time from `a0` is 0 with the weight `1 * (1 * 1) * 1`.
-/
private theorem hitTimeLaw_a0 :
    (sit K).hitTimeLaw Mv.human Gl.toB St.a0 = ⟨[(some 0, 1 * (1 * 1) * 1)]⟩ := by
  simp only [TickSit.hitTimeLaw, law_a0, FinDist.map]
  rfl

/-- **The hitting time of `toB` from `a1` is 1**.

* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: `K` is an ordered field

The result is that the law of the hitting time from `a1` is 1 with the weight `1 * (1 * 1) * 1`.
-/
private theorem hitTimeLaw_a1 :
    (sit K).hitTimeLaw Mv.human Gl.toB St.a1 = ⟨[(some 1, 1 * (1 * 1) * 1)]⟩ := by
  simp only [TickSit.hitTimeLaw, law_a1, FinDist.map]
  rfl

/-- **`b` and `a0` have the same law of the hitting time of `toB`**.

* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: `K` is an ordered field

The result is that the laws of the hitting time from `b` and from `a0`, as measures, are equal. -/
private theorem hitTimeLaw_eq : ((sit K).hitTimeLaw Mv.human Gl.toB St.b).toFinsupp =
    ((sit K).hitTimeLaw Mv.human Gl.toB St.a0).toFinsupp := by
  have hb : (sit K).hitTimeLaw Mv.human Gl.toB St.b = FinDist.pure (some 0) := by
    simp only [TickSit.hitTimeLaw, law_b, FinDist.map, FinDist.pure]
    rfl
  rw [hitTimeLaw_a0, hb]
  simp [FinDist.toFinsupp, FinDist.expect, FinDist.pure]

/-- **The goal `toB` is attained now at `a0`**.

* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: `K` is an ordered field

The result is that `toB` is attained now at `a0` in `sit K`. -/
private theorem attained_a0 : (sit K).AttainedNow Mv.human Gl.toB St.a0 := by
  intro o ho
  rw [hitTimeLaw_a0] at ho
  obtain ⟨w, hw, -⟩ := ho
  simp at hw
  exact hw.1

/-- **The goal `toB` is not attained now at `a1`**.

* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: `K` is an ordered field

The result is that `toB` is not attained now at `a1` in `sit K`. -/
private theorem not_attained_a1 : ¬ (sit K).AttainedNow Mv.human Gl.toB St.a1 := by
  intro h
  have := h (some 1) (by rw [hitTimeLaw_a1]; exact ⟨_, List.mem_singleton.2 rfl, by norm_num⟩)
  simp at this

/-- **`a1` and `a0` have the same law of the next value**: both step to `b`.

* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: `K` is an ordered field
* `v`: the values of the states

The result is that the laws of `v` at the next start state from `a1` and from `a0` are equal. -/
private theorem nextLaw_eq (v : St → K) :
    valueLaw ((sit K).nextLaw Mv.human Gl.toB St.a1) v =
      valueLaw ((sit K).nextLaw Mv.human Gl.toB St.a0) v := by
  simp only [TickSit.nextLaw, law_a0, law_a1, FinDist.map]
  rfl

/-- **The events of the counter-situation take `τ − t`**: 0 at `a0`, 1 at `a1`.

* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: `K` is an ordered field
* `s`: the state

The result is that every event at `s` has the duration `τ s − t s`. -/
private theorem evDur (s : St) : (sit K).EventDuration s ((sit K).τ s - (sit K).t s) := by
  intro p hp
  rcases (pre_charges_iff s p).1 hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl

/-- **The timed counter-situation lies in the SemiMarkov domain**, by the clauses of `IsTick`.

* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: `K` is an ordered field

The result is the witnesses of `IsSemiMarkov` for `timed K`. -/
private theorem isSemiMarkov : IsSemiMarkov (timed K).W (timed K).H (timed K).r
    (timed K).humans (timed K).start where
  gameWF := isTick.gameWF
  dataWF := isTick.dataWF
  flat := isTick.flat
  posWeights := fun _ _ _ => zero_lt_one
  robot := isTick.robot
  relevant_eq := isTick.relevant_eq
  listed := isTick.listed
  reach := isTick.reach
  starts := isTick.starts
  sub := isTick.sub

/-- **The timed counter-situation is admissible**.

* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: `K` is an ordered field

The result is that `timed K` is admissible. -/
theorem timed_adm : (timed K).Adm :=
  ⟨⟨isSemiMarkov, isPolicy, weak⟩, ⟨isTick.time, isTick.events⟩⟩

/-- **The law of the histories of the timed reading is that of `sit`**.

* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: `K` is an ordered field
* `h`: the human
* `g`: the goal
* `x`: the state

The result is that the laws of the histories from `x` in `timed K` and in `sit K` are equal. -/
private theorem timed_law (h : Mv) (g : Gl) (x : St) :
    (timed K).law h g x = (sit K).law h g x := rfl

/-- **The hitting time of `toB` from `a0` in the timed reading is 0**.

* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: `K` is an ordered field

The result is that the law of the hitting time from `a0` is `0 − 0` with the weight
`1 * (1 * 1) * 1`. -/
private theorem timed_hitTimeLaw_a0 : (timed K).hitTimeLaw Mv.human Gl.toB St.a0 =
    ⟨[(some ((0 : ℤ) - (0 : ℤ) : K), 1 * (1 * 1) * 1)]⟩ := by
  simp only [TimedSit.hitTimeLaw, timed_law, law_a0, FinDist.map]
  rfl

/-- **The hitting time of `toB` from `a1` in the timed reading is 1**.

* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: `K` is an ordered field

The result is that the law of the hitting time from `a1` is `0 − (−1)` with the weight
`1 * (1 * 1) * 1`. -/
private theorem timed_hitTimeLaw_a1 : (timed K).hitTimeLaw Mv.human Gl.toB St.a1 =
    ⟨[(some ((0 : ℤ) - (-1 : ℤ) : K), 1 * (1 * 1) * 1)]⟩ := by
  simp only [TimedSit.hitTimeLaw, timed_law, law_a1, FinDist.map]
  rfl

/-- **`b` and `a0` have the same law of the hitting time of `toB` in the timed reading**.

* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: `K` is an ordered field

The result is that the laws of the hitting time from `b` and from `a0`, as measures, are equal. -/
private theorem timed_hitTimeLaw_eq : ((timed K).hitTimeLaw Mv.human Gl.toB St.b).toFinsupp =
    ((timed K).hitTimeLaw Mv.human Gl.toB St.a0).toFinsupp := by
  have hb : (timed K).hitTimeLaw Mv.human Gl.toB St.b =
      FinDist.pure (some ((0 : ℤ) - (0 : ℤ) : K)) := by
    simp only [TimedSit.hitTimeLaw, timed_law, law_b, FinDist.map, FinDist.pure]
    rfl
  rw [timed_hitTimeLaw_a0, hb]
  simp [FinDist.toFinsupp, FinDist.expect, FinDist.pure]

/-- **The goal `toB` is attained now at `a0` in the timed reading**.

* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: `K` is an ordered field

The result is that `toB` is attained now at `a0` in `timed K`. -/
private theorem timed_attained_a0 : (timed K).AttainedNow Mv.human Gl.toB St.a0 := by
  intro o ho
  rw [timed_hitTimeLaw_a0] at ho
  obtain ⟨w, hw, -⟩ := ho
  simp at hw
  simp [hw.1]

/-- **The goal `toB` is not attained now at `a1` in the timed reading**.

* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: `K` is an ordered field

The result is that `toB` is not attained now at `a1` in `timed K`. -/
private theorem timed_not_attained_a1 : ¬ (timed K).AttainedNow Mv.human Gl.toB St.a1 := by
  intro h
  have := h _ (by rw [timed_hitTimeLaw_a1]; exact ⟨_, List.mem_singleton.2 rfl, by norm_num⟩)
  simp at this

/-- **`a1` and `a0` have the same law of the next value in the timed reading**.

* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: `K` is an ordered field
* `v`: the values of the states

The result is that the laws of `v` at the next start state from `a1` and from `a0` are equal. -/
private theorem timed_nextLaw_eq (v : St → K) :
    valueLaw ((timed K).nextLaw Mv.human Gl.toB St.a1) v =
      valueLaw ((timed K).nextLaw Mv.human Gl.toB St.a0) v := by
  simp only [TimedSit.nextLaw, timed_law, law_a0, law_a1, FinDist.map]
  rfl

/-- **The events of the timed reading take `τ − t`**.

* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: `K` is an ordered field
* `s`: the state

The result is that every event at `s` has the duration `τ s − t s` in `timed K`. -/
private theorem timed_evDur (s : St) :
    (timed K).EventDuration s ((timed K).τ s - (timed K).t s) := by
  intro p hp
  rcases (pre_charges_iff s p).1 hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl

/-- **The steps at `a0` and at `a1`, of the durations 0 and 1, read on the Tick domain**.

* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: `K` is an ordered field
* `C`: the capability object

The result is that the capabilities at `a0` and at `a1` are steps of `C` of the durations 0 and
1 with the law of the next capability from `a0`. -/
private theorem tickSteps (C : GACObject K) :
    TickGACStep C 0 (valueLaw ((sit K).nextLaw Mv.human Gl.toB St.a0)
      ((sit K).capv C Mv.human Gl.toB)) ((sit K).capv C Mv.human Gl.toB St.a0) ∧
    TickGACStep C 1 (valueLaw ((sit K).nextLaw Mv.human Gl.toB St.a0)
      ((sit K).capv C Mv.human Gl.toB)) ((sit K).capv C Mv.human Gl.toB St.a1) :=
  ⟨⟨sit K, Mv.human, Gl.toB, St.a0, sit_adm, isGoal, rfl, rfl, rfl, evDur St.a0, rfl, rfl⟩,
    ⟨sit K, Mv.human, Gl.toB, St.a1, sit_adm, isGoal, rfl, rfl, rfl, evDur St.a1,
      nextLaw_eq _, rfl⟩⟩

/-- **The steps at `a0` and at `a1` read on the timed part**.

* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: `K` is an ordered field
* `C`: the capability object

The result is that the capabilities at `a0` and at `a1` in `timed K` are steps of `C` of the
durations `τ − t` with the law of the next capability from `a0`. -/
private theorem timedSteps (C : GACObject K) :
    SMGACStep C ((timed K).τ St.a0 - (timed K).t St.a0)
      (valueLaw ((timed K).nextLaw Mv.human Gl.toB St.a0) ((timed K).capv C Mv.human Gl.toB))
      ((timed K).capv C Mv.human Gl.toB St.a0) ∧
    SMGACStep C ((timed K).τ St.a1 - (timed K).t St.a1)
      (valueLaw ((timed K).nextLaw Mv.human Gl.toB St.a0) ((timed K).capv C Mv.human Gl.toB))
      ((timed K).capv C Mv.human Gl.toB St.a1) :=
  ⟨⟨timed K, Mv.human, Gl.toB, St.a0, timed_adm, isGoal, rfl, rfl, rfl, timed_evDur St.a0, rfl,
      rfl⟩,
    ⟨timed K, Mv.human, Gl.toB, St.a1, timed_adm, isGoal, rfl, rfl, rfl, timed_evDur St.a1,
      timed_nextLaw_eq _, rfl⟩⟩

end domQBTimeC

section

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

open domQBTimeC in
/-- **(M2): (C1c) and the strict part of (C3) read at states conflict on the Tick domain**.  A
start state outside the goal whose one event, of duration 0, leads into the goal has the hitting
time 0, as a state in the goal has.

* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: `K` is an ordered field
* `C`: the capability object on the general layer (level C)

The result: if `C` meets (C1c) on the Tick domain (`AxiomC1cTick`), it fails (C3) read at states
(`AxiomC3Tick`). -/
theorem FindingC3StatesC1c (C : GACObject K) :
    AxiomC1cTick C → ¬ AxiomC3Tick C := by
  intro h1 h3
  have e := h1 (sit K) Mv.human Gl.toB St.b (sit K) Mv.human Gl.toB St.a0 sit_adm sit_adm isGoal
    isGoal rfl rfl hitTimeLaw_eq
  have c1 := (h3 (sit K) Mv.human Gl.toB St.b sit_adm isGoal rfl).1 rfl
  have c2 := (h3 (sit K) Mv.human Gl.toB St.a0 sit_adm isGoal rfl).2 rfl
  rw [← e, c1] at c2
  exact lt_irrefl _ c2

open domQBTimeC in
/-- **(M3): (C4a), one dependence for all durations, conflicts with (C3-t)**.  A state with a
sure event of duration 0 and a state with a sure event of duration 1 to the same state of
capability 1 have the same law of the next capability.

* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: `K` is an ordered field
* `C`: the capability object on the general layer (level C)

The result: if `C` meets (C4a) on the Tick domain (`AxiomC4aTick`), it fails (C3-t) (`AxiomC3t`). -/
theorem FindingC4aC3t (C : GACObject K) :
    AxiomC4aTick C → ¬ AxiomC3t C := by
  intro h4 h3
  have e := h4 _ _ _ _ _ (tickSteps C).1 (tickSteps C).2
  have c0 := (h3 (sit K) Mv.human Gl.toB St.a0 sit_adm isGoal rfl).1 attained_a0
  have c1 := (h3 (sit K) Mv.human Gl.toB St.a1 sit_adm isGoal rfl).2 not_attained_a1
  rw [← e, c0] at c1
  exact lt_irrefl _ c1

open domQBTimeC in
/-- **(M2) on the timed part**: (C1c) and the strict part of (C3) read at states conflict.

* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: `K` is an ordered field
* `C`: the capability object on the general layer (level C)

The result: if `C` meets (C1c) on the timed part (`AxiomC1cSM`), it fails (C3) read at states
(`AxiomC3SM`). -/
theorem FindingC3StatesC1cSM (C : GACObject K) :
    AxiomC1cSM C → ¬ AxiomC3SM C := by
  intro h1 h3
  have e := h1 (timed K) Mv.human Gl.toB St.b (timed K) Mv.human Gl.toB St.a0 timed_adm
    timed_adm isGoal isGoal rfl rfl timed_hitTimeLaw_eq
  have c1 := (h3 (timed K).toSemiMarkovSit Mv.human Gl.toB St.b timed_adm.1 isGoal rfl).1 rfl
  have c2 := (h3 (timed K).toSemiMarkovSit Mv.human Gl.toB St.a0 timed_adm.1 isGoal rfl).2 rfl
  rw [← e, c1] at c2
  exact lt_irrefl _ c2

open domQBTimeC in
/-- **(M3) on the timed part**: (C4a) conflicts with (C3-t).

* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: `K` is an ordered field
* `C`: the capability object on the general layer (level C)

The result: if `C` meets (C4a) on the timed part (`AxiomC4aSM`), it fails (C3-t) (`AxiomC3tSM`). -/
theorem FindingC4aC3tSM (C : GACObject K) :
    AxiomC4aSM C → ¬ AxiomC3tSM C := by
  intro h4 h3
  have e := h4 _ _ _ _ _ (timedSteps C).1 (timedSteps C).2
  have c0 := (h3 (timed K) Mv.human Gl.toB St.a0 timed_adm isGoal rfl).1 timed_attained_a0
  have c1 := (h3 (timed K) Mv.human Gl.toB St.a1 timed_adm isGoal rfl).2 timed_not_attained_a1
  rw [← e, c0] at c1
  exact lt_irrefl _ c1

end

end SafeAgents
