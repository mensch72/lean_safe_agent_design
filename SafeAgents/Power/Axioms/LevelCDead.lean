import SafeAgents.Power.Axioms.SemiMarkovReadings

/-!
# Level C: an event that ends at a terminal state outside the start states

The readings (C1c), (C2a) and (C5a) of the level C on the Tick domain (`AxiomC1cTick`,
`AxiomC2aTick`, `AxiomC5aTick`) are met by no capability object (`not_axiomsC1cC2aC5aTick`), and
neither are their readings on the timed part of the SemiMarkov domain (`AxiomC1cSM`,
`AxiomC2aSM`, `AxiomC5aSM`; `not_axiomsC1cC2aC5aSM`).

The domains allow an event that ends at a terminal state which is not a start state (a
sub-move into it).  The law of the next start state, `TickSit.nextLaw`, reads such a history as
staying at the state where the event began, so the step that (C5a) compares has there the value of
that state itself.  The counter-situation `LevelCDead.sit`: at the start state `x` an event of
duration 0 ends with probability `1/2` at the terminal non-start state `z` (by a sub-move) and
with probability `1/2` at the goal state `y` (by a waypoint move); at the start state `x₂` an
event of duration 0 ends with probability `1/2` at `y` and with probability `1/2` at the terminal
state `f`, outside the goal.  Both states have the same law of the hitting time of the goal
(`1/2` on `0`, `1/2` on `none`), so (C1c) gives them one capability `u`; (C2a) gives `u ≠ 0` and
the capability 0 at `f`.  The step at `x` has the law `½δ_u + ½δ_{C(y)}`, that at `x₂` the law
`½δ_{C(y)} + ½δ_{C(f)}`, both of duration 0 and value `u`; whichever of `C(f)` and `u` is the
larger, the strictness of (C5a) gives `u < u`.

The situation lies in the Tick domain (`LevelCDead.sit_adm`); read as a timed situation
(`levelCTimedOf`, which casts the integer times; `levelCTimedOf_adm`, `levelCTimedOf_hitTimeLaw`)
it lies in the timed part of the SemiMarkov domain.
-/

namespace SafeAgents

/-! ### A situation of the Tick domain read as a timed situation -/

/-- **A situation of the Tick domain read as a timed situation**: the same model, record of the
humans and profile, with the integer times `t` and `τ` cast to the reals.

* `σ`: the situation of the Tick domain over ℝ

The result is the timed situation over ℝ. -/
def levelCTimedOf (σ : TickSit ℝ) : TimedSit ℝ where
  S := σ.S
  X := σ.X
  Γ := σ.Γ
  decX := σ.decX
  W := σ.W
  H := σ.H
  r := σ.r
  humans := σ.humans
  start := σ.start
  π := σ.π
  t := fun x => (σ.t x : ℝ)
  τ := fun x => (σ.τ x : ℝ)

/-- **An admissible situation of the Tick domain is admissible as a timed situation**: the Tick
domain gives the SemiMarkov domain (`IsTick.toSemiMarkov`), and its clauses on the time in a
state and on the event times are those of `Timed` for the fixed waits.

* `σ`: the situation of the Tick domain over ℝ
* `hσ`: that `σ` is admissible

The result is that `levelCTimedOf σ` is admissible. -/
theorem levelCTimedOf_adm {σ : TickSit ℝ} (hσ : σ.Adm) : (levelCTimedOf σ).Adm :=
  ⟨⟨hσ.1.toSemiMarkov, hσ.2.1, hσ.2.2⟩, ⟨hσ.1.time, hσ.1.events⟩⟩

/-- **The law of the hitting time of the timed reading is the cast of that of the situation**.

* `σ`: the situation of the Tick domain over ℝ
* `h`: the human
* `g`: the goal
* `x`: the state

The result is that the law of the hitting time of `g` for `h` from `x` in `levelCTimedOf σ`, as a
measure, is the image of that in `σ` under the cast of the integers to the reals. -/
theorem levelCTimedOf_hitTimeLaw (σ : TickSit ℝ) (h : σ.S.M) (g : σ.Γ) (x : σ.X) :
    ((levelCTimedOf σ).hitTimeLaw h g x).toFinsupp =
      Meas.map (Option.map fun k : ℤ => (k : ℝ)) (σ.hitTimeLaw h g x).toFinsupp := by
  rw [← FinDist.toFinsupp_map]
  congr 1
  simp only [TimedSit.hitTimeLaw, TickSit.hitTimeLaw, FinDist.map, List.map_map]
  congr 1
  refine List.map_congr_left fun p _ => ?_
  have key : ∀ o : Option σ.X, Option.map (fun y => (σ.t y : ℝ) - σ.t x) o =
      Option.map (fun k : ℤ => (k : ℝ)) (Option.map (fun y => σ.t y - σ.t x) o) := by
    intro o
    cases o <;> simp
  exact Prod.ext (key _) rfl

/-! ### The counter-situation -/

namespace LevelCDead

/-- **The states of the counter-situation**.

The result is the type of the five states; its constructors are below. -/
inductive St : Type
  /-- the start state whose event ends at `z` or at `y` -/
  | x
  /-- the start state whose event ends at `y` or at `f` -/
  | x₂
  /-- the terminal start state in the goal `toY` -/
  | y
  /-- the terminal start state in the goal `toF` only -/
  | f
  /-- the terminal state that is not a start state -/
  | z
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

/-- **The event types of the counter-situation**.

The result is the type of the two event types; its constructors are below. -/
inductive Ev : Type
  /-- the event that ends by a sub-move -/
  | sub
  /-- the event that ends by a waypoint move -/
  | wp
  deriving DecidableEq

/-- **The goals of the counter-situation**.

The result is the type of the two goals; its constructors are below. -/
inductive Gl : Type
  /-- the goal `{y}` -/
  | toY
  /-- the goal `{f}` -/
  | toF
  deriving DecidableEq

/-- **The signature of the counter-situation**: the movers `Mv`, the event types `Ev`, one
belief and one action; every event is owned by the chance mover `chance`; the menu is `[()]`.

It has no parameters; the result is the signature. -/
@[reducible] def sig : GameSig where
  M := Mv
  E := Ev
  B := Unit
  A := Unit
  kind := fun
    | .chance => Kind.chance
    | _ => Kind.player
  owner := fun _ => Mv.chance
  menu := fun _ _ => [()]

/-- **The world model of the counter-situation**: at `x` the events `sub` and `wp` start with
probability `1/2` each, at `x₂` the event `wp` starts surely; `sub` from `x` lands at `z`, `wp`
from `x` lands at `y`, `wp` from `x₂` lands at `y` or `f` with probability `1/2` each; the event
`wp` has the fixed wait 0, the event `sub` none; `wp` alone is a waypoint; the ranks are 1 at `x`
and `x₂` and 0 elsewhere.

It has no parameters; the result is the world model over ℝ. -/
noncomputable def world : WorldModel sig St ℝ where
  info := fun _ _ => ()
  pre := fun
    | .x => ⟨[((Ev.sub, St.x), 1 / 2), ((Ev.wp, St.x), 1 / 2)]⟩
    | .x₂ => ⟨[((Ev.wp, St.x₂), 1)]⟩
    | _ => FinDist.zero
  land := fun e y' _ => match e, y' with
    | .sub, .x => FinDist.pure St.z
    | .wp, .x => FinDist.pure St.y
    | .wp, .x₂ => ⟨[(St.y, 1 / 2), (St.f, 1 / 2)]⟩
    | _, _ => FinDist.zero
  hold := fun m => if m.e = Ev.wp then WaitLaw.fixed 0 else WaitLaw.none
  wp := fun e _ => decide (e = Ev.wp)
  rank := fun
    | .x => 1
    | .x₂ => 1
    | _ => 0
  importance := FinDist.zero

/-- **The goal sets of the counter-situation as predicates**: `toY` is `{y}`, `toF` is `{f}`.

* `a`: the goal
* `s`: the state

The result is whether `s` lies in `a`. -/
def target (a : Gl) (s : St) : Bool :=
  match a with
  | .toY => decide (s = St.y)
  | .toF => decide (s = St.f)

/-- **The record of the humans of the counter-situation**: the robot is `robot`, the relevant
human `human`; every mover has the listed goals `toY`, `toF` with the volume 1; no believed
behaviour is charged (there are no player events); every weight is 1.

It has no parameters; the result is the record of the humans over ℝ. -/
noncomputable def record : HumanModel sig (GoalSet Gl Gl St ℝ) Gl St ℝ where
  own := fun i => decide (i = Mv.robot)
  relevant := fun _ => [Mv.human]
  goals := fun _ => GoalSet.listed [Gl.toY, Gl.toF] target fun _ => 1
  cond := fun _ _ _ _ => FinDist.zero
  joint := fun _ _ => FinDist.zero
  weight := fun _ => 1

/-- **The counter-situation**: the world model `world`, the record `record`, the robot `robot`,
the human `human`; every state but `z` is a start state; all times are 0; the profile plays `()`.

It has no parameters; the result is the situation of the Tick domain over ℝ. -/
noncomputable def sit : TickSit ℝ where
  S := sig
  X := St
  Γ := Gl
  decX := inferInstance
  W := world
  H := record
  r := Mv.robot
  humans := [Mv.human]
  start := fun s => !decide (s = St.z)
  t := fun _ => 0
  τ := fun _ => 0
  π := fun _ _ => FinDist.pure ()

/-- The moves of the counter-situation: `sub` from `x` to `z`, `wp` from `x` to `y`, and `wp`
from `x₂` to `y` or to `f`.

* `m`: the move

The result is that `m` is a move of `world` exactly when it is one of the four. -/
private theorem isMove_iff (m : Move sig St) : world.IsMove m ↔
    (m = ⟨St.x, Ev.sub, St.x, (), St.z⟩ ∨ m = ⟨St.x, Ev.wp, St.x, (), St.y⟩ ∨
      m = ⟨St.x₂, Ev.wp, St.x₂, (), St.y⟩ ∨ m = ⟨St.x₂, Ev.wp, St.x₂, (), St.f⟩) := by
  obtain ⟨src, e, y', a, dst⟩ := m
  cases a
  cases src <;> cases e <;> cases y' <;> cases dst <;>
    simp [EventGameForm.IsMove, world, FinDist.Charges, FinDist.pure, FinDist.zero,
      EventGameForm.menuAt, sig]

/-- Every move of the counter-situation lowers the rank.

It has no parameters; the result is `world.toEventGameForm.RankLaw`. -/
private theorem rankLaw : world.toEventGameForm.RankLaw := by
  intro m hm
  rcases (isMove_iff m).1 hm with rfl | rfl | rfl | rfl <;> simp [world]

/-- The events that start: `sub` and `wp` at `x`, `wp` at `x₂`.

* `s`: the state
* `p`: the pair of an event type and the state where the event began

The result is that the law of the events at `s` charges `p` exactly in these cases. -/
private theorem pre_charges_iff (s : St) (p : Ev × St) : (world.pre s).Charges p ↔
    (s = St.x ∧ (p = (Ev.sub, St.x) ∨ p = (Ev.wp, St.x))) ∨
      (s = St.x₂ ∧ p = (Ev.wp, St.x₂)) := by
  obtain ⟨e, y'⟩ := p
  cases s <;> cases e <;> cases y' <;> simp [world, FinDist.Charges, FinDist.zero]

/-- The event game form of the counter-situation is well formed.

It has no parameters; the result is `world.toEventGameForm.WF`. -/
private theorem gameWF : world.toEventGameForm.WF where
  pre_nonneg := by
    intro s p hp
    cases s <;> simp [world, FinDist.zero] at hp <;> rcases hp with rfl | rfl <;> norm_num
  pre_mass := by
    intro s
    cases s <;> simp [EventGameForm.isTerminal, world, FinDist.mass, FinDist.zero]
    norm_num
  menu_ok := by intro s p _; simp [EventGameForm.menuAt]
  chance_forced := by intro s p _ _; simp [EventGameForm.menuAt]
  land_prob := by
    intro s p hp a _
    rcases (pre_charges_iff s p).1 hp with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩ <;>
      refine ⟨?_, ?_⟩ <;>
      simp [world, FinDist.NonNeg, FinDist.mass, FinDist.pure]
    norm_num
  rank_lt := rankLaw
  hold_wf := by
    intro m hm
    rcases (isMove_iff m).1 hm with rfl | rfl | rfl | rfl <;>
      simp [world, WaitWF.WF, WaitLaw.WF, WaitLaw.fixed, WaitLaw.none, FinDist.IsProb,
        FinDist.NonNeg, FinDist.mass, FinDist.pure, FinDist.Charges, WaitPiece.WF]

/-- The record of the humans of the counter-situation is well formed.

It has no parameters; the result is `record.WF world.toEventGameForm GoalSet.toGoalFamily`. -/
private theorem recordWF : record.WF world.toEventGameForm GoalSet.toGoalFamily where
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

/-- The goal sets of every mover of the counter-situation are well formed.

* `h`: the mover

The result is `(record.goals h).WF`. -/
private theorem goals_wf (h : Mv) : (record.goals h).WF where
  volume_pos := by intro _ _; simp [record, GoalSet.listed]
  aims_reach := by intro _ _ _ _; simp [record, GoalSet.listed]
  aims_waypoints := by intro _ _ _ hm; simp [record, GoalSet.listed] at hm

/-- The counter-situation meets the clauses of the Tick domain.

It has no parameters; the result is `IsTick` of its model, record, robot, humans, start states and
times. -/
private theorem isTick : IsTick sit.W sit.H sit.r sit.humans sit.start sit.t sit.τ where
  gameWF := gameWF
  dataWF := ⟨recordWF, fun h _ => goals_wf h⟩
  flat := by intro _ h hh g _; simp [sit, record, GoalSet.listed]
  unitWeights := by intro _ _ _; rfl
  robot := by intro i; cases i <;> simp [sit, record]
  relevant_eq := by intro _; rfl
  listed := by intro h _; exact ⟨_, _, _, rfl⟩
  reach := by intro h _ g _; exact ⟨_, rfl⟩
  starts := by
    refine ⟨fun m hm hw => ?_, fun m hm hw => ?_⟩ <;>
      rcases (isMove_iff m).1 hm with rfl | rfl | rfl | rfl <;> simp_all [sit, world]
  time := by
    intro m hm
    refine ⟨fun hw => ?_, fun _ => rfl⟩
    rcases (isMove_iff m).1 hm with rfl | rfl | rfl | rfl <;> simp_all [sit, world]
  unit := by intro m _ _; left; rfl
  sub := by
    intro m hm hw
    rcases (isMove_iff m).1 hm with rfl | rfl | rfl | rfl <;> simp_all [sit, world]
  events := ⟨fun _ _ _ => rfl, fun _ _ _ _ _ => rfl, fun _ _ _ => le_rfl⟩

/-- The profile of the counter-situation is a policy.

It has no parameters; the result is `sit.π.IsPolicy`. -/
private theorem isPolicy : sit.π.IsPolicy := by
  refine ⟨fun e b a _ => ?_, fun e b _ => ?_⟩
  · exact List.mem_singleton.2 rfl
  · refine ⟨fun q hq => ?_, ?_⟩
    · simp only [sit, FinDist.pure] at hq
      have hq' : q = ((), 1) := List.mem_singleton.1 hq
      rw [hq']
      norm_num
    · simp [sit, FinDist.mass, FinDist.pure]

/-! #### The computation of the laws and the capabilities -/

/-- The model of the counter-situation is `world`.

It has no parameters; the result is `sit.W = world`. -/
private theorem sit_W : sit.W = world := rfl

/-- The events at `x`.

It has no parameters; the result is the law of the events that start at `x`. -/
private theorem pre_x : world.pre St.x = ⟨[((Ev.sub, St.x), 1 / 2), ((Ev.wp, St.x), 1 / 2)]⟩ :=
  rfl

/-- The events at `x₂`.

It has no parameters; the result is the law of the events that start at `x₂`. -/
private theorem pre_x₂ : world.pre St.x₂ = ⟨[((Ev.wp, St.x₂), 1)]⟩ := rfl

/-- No event starts at `y`.

It has no parameters; the result is that the law of the events at `y` is zero. -/
private theorem pre_y : world.pre St.y = FinDist.zero := rfl

/-- No event starts at `f`.

It has no parameters; the result is that the law of the events at `f` is zero. -/
private theorem pre_f : world.pre St.f = FinDist.zero := rfl

/-- No event starts at `z`.

It has no parameters; the result is that the law of the events at `z` is zero. -/
private theorem pre_z : world.pre St.z = FinDist.zero := rfl

/-- The event `sub` from `x` lands at `z`.

* `a`: the action

The result is the landing law. -/
private theorem land_sub_x (a : Unit) : world.land Ev.sub St.x a = FinDist.pure St.z := rfl

/-- The event `wp` from `x` lands at `y`.

* `a`: the action

The result is the landing law. -/
private theorem land_wp_x (a : Unit) : world.land Ev.wp St.x a = FinDist.pure St.y := rfl

/-- The event `wp` from `x₂` lands at `y` or at `f`, with probability `1/2` each.

* `a`: the action

The result is the landing law. -/
private theorem land_wp_x₂ (a : Unit) :
    world.land Ev.wp St.x₂ a = ⟨[(St.y, 1 / 2), (St.f, 1 / 2)]⟩ := rfl

/-- The rank of `x` is 1.

It has no parameters; the result is `world.rank St.x = 1`. -/
private theorem rank_x : world.rank St.x = 1 := rfl

/-- The rank of `x₂` is 1.

It has no parameters; the result is `world.rank St.x₂ = 1`. -/
private theorem rank_x₂ : world.rank St.x₂ = 1 := rfl

/-- The waypoints: the event `wp` alone.

* `e`: the event type
* `y'`: the state where the event began

The result is that `e` at `y'` is a waypoint exactly when `e = wp`. -/
private theorem wp_eq (e : Ev) (y' : St) : world.toEventGameForm.wp e y' = decide (e = Ev.wp) :=
  rfl

/-- The move of `sub` from `x` to `z`.

It has no parameters; the result is the move. -/
private def mSub : Move sig St := ⟨St.x, Ev.sub, St.x, (), St.z⟩

/-- The move of `wp` from `x` to `y`.

It has no parameters; the result is the move. -/
private def mWp : Move sig St := ⟨St.x, Ev.wp, St.x, (), St.y⟩

/-- The move of `wp` from `x₂` to `y`.

It has no parameters; the result is the move. -/
private def mY : Move sig St := ⟨St.x₂, Ev.wp, St.x₂, (), St.y⟩

/-- The move of `wp` from `x₂` to `f`.

It has no parameters; the result is the move. -/
private def mF : Move sig St := ⟨St.x₂, Ev.wp, St.x₂, (), St.f⟩

/-- The law of the histories from `x`: one move, `mSub` or `mWp`, with probability `1/2` each.

* `h`: the human
* `g`: the goal

The result is the law of the histories from `x`. -/
private theorem law_x (h : Mv) (g : Gl) :
    sit.law h g St.x = ⟨[([mSub], 1 / 2 * (1 * 1) * 1), ([mWp], 1 / 2 * (1 * 1) * 1)]⟩ := by
  simp only [TickSit.law, sit_W, EventGameForm.pathLawFrom, rank_x,
    EventGameForm.pathLaw, EventGameForm.moveLaw, EventGameForm.isTerminal, pre_x]
  rfl

/-- The law of the histories from `x₂`: one move, `mY` or `mF`, with probability `1/2` each.

* `h`: the human
* `g`: the goal

The result is the law of the histories from `x₂`. -/
private theorem law_x₂ (h : Mv) (g : Gl) :
    sit.law h g St.x₂ = ⟨[([mY], 1 * (1 * (1 / 2)) * 1), ([mF], 1 * (1 * (1 / 2)) * 1)]⟩ := by
  simp only [TickSit.law, sit_W, EventGameForm.pathLawFrom, rank_x₂,
    EventGameForm.pathLaw, EventGameForm.moveLaw, EventGameForm.isTerminal, pre_x₂]
  rfl

/-- The goals of the situation are those of `target`.

* `h`: the human
* `g`: the goal

The result is `sit.target h g = target g`. -/
private theorem target_eq (h : Mv) (g : Gl) : sit.target h g = target g := rfl

/-- The law of the hitting time from `x`: `1/2` on `none` (the history to `z`) and `1/2` on the
hitting time of the history to `y`.

* `g`: the goal

The result is the law of the hitting time of `g` for `human` from `x`, as a measure. -/
private theorem hitTimeLaw_x (g : Gl) : (sit.hitTimeLaw Mv.human g St.x).toFinsupp =
    Finsupp.single (none : Option ℤ) (1 / 2) +
      Finsupp.single (if target g St.y then some 0 else none) (1 / 2) := by
  simp only [TickSit.hitTimeLaw, law_x, target_eq]
  cases g <;>
    simp [FinDist.toFinsupp, FinDist.expect, FinDist.map, EventGameForm.hitTime,
      EventGameForm.startSeq, mSub, mWp, wp_eq, target, sit]

/-- The law of the hitting time from `x₂`: `1/2` on each of the hitting times of the histories to
`y` and to `f`.

* `g`: the goal

The result is the law of the hitting time of `g` for `human` from `x₂`, as a measure. -/
private theorem hitTimeLaw_x₂ (g : Gl) : (sit.hitTimeLaw Mv.human g St.x₂).toFinsupp =
    Finsupp.single (if target g St.y then some 0 else none) (1 / 2) +
      Finsupp.single (if target g St.f then some 0 else none) (1 / 2) := by
  simp only [TickSit.hitTimeLaw, law_x₂, target_eq]
  cases g <;>
    simp [FinDist.toFinsupp, FinDist.expect, FinDist.map, EventGameForm.hitTime,
      EventGameForm.startSeq, mY, mF, wp_eq, target, sit]

/-- The states `x` and `x₂` have the same law of the hitting time of the goal `toY`.

It has no parameters; the result is the equality of the two laws, as measures. -/
private theorem hitTimeLaw_eq : (sit.hitTimeLaw Mv.human Gl.toY St.x).toFinsupp =
    (sit.hitTimeLaw Mv.human Gl.toY St.x₂).toFinsupp := by
  rw [hitTimeLaw_x, hitTimeLaw_x₂]
  simp [target, add_comm]

/-- The law of the value at the next start state from `x`: the history to `z` is read as staying
at `x`.

* `g`: the goal
* `v`: the values at the states

The result is `½δ_{v x} + ½δ_{v y}`. -/
private theorem nextLaw_x (g : Gl) (v : St → ℝ) : valueLaw (sit.nextLaw Mv.human g St.x) v =
    Finsupp.single (v St.x) (1 / 2) + Finsupp.single (v St.y) (1 / 2) := by
  simp only [valueLaw, TickSit.nextLaw, law_x]
  simp [FinDist.toFinsupp, FinDist.expect, FinDist.map, mSub, mWp, sit_W]
  rfl

/-- The law of the value at the next start state from `x₂`.

* `g`: the goal
* `v`: the values at the states

The result is `½δ_{v y} + ½δ_{v f}`. -/
private theorem nextLaw_x₂ (g : Gl) (v : St → ℝ) : valueLaw (sit.nextLaw Mv.human g St.x₂) v =
    Finsupp.single (v St.y) (1 / 2) + Finsupp.single (v St.f) (1 / 2) := by
  simp only [valueLaw, TickSit.nextLaw, law_x₂]
  simp [FinDist.toFinsupp, FinDist.expect, FinDist.map, mY, mF, sit_W]
  rfl

/-- The policy that plays `()` at every event.

It has no parameters; the result is the state policy. -/
private def pol : StatePolicy sig St ℝ := fun _ _ => FinDist.pure ()

/-- The policy `pol` plays on the menu.

It has no parameters; the result is `pol.OnMenu world.toEventGameForm`. -/
private theorem pol_onMenu : pol.OnMenu world.toEventGameForm := by
  intro e y' a _
  exact List.mem_singleton.2 rfl

/-- The capability of the counter-situation is the goal-attainment capability under `pol`.

* `w`: the weights of the moves
* `g`: the goal
* `s`: the state

The result is the equality of `sit.H.cap` with the weights `w` and `gac` of `target g` under
`pol`, both with the continuation 0. -/
private theorem cap_eq (w : Move sig St → ℝ) (g : Gl) (s : St) :
    sit.H.cap sit.W.toEventGameForm w sit.π Mv.human (fun _ _ => 0) g s =
      world.toEventGameForm.gac w pol (target g) (fun _ => 0) s := by
  simp only [HumanModel.cap, HumanModel.capability]
  rfl

/-- The capability below the goal is 0 at a terminal state.

* `w`: the weights of the moves
* `g`: the goal
* `s`: the state
* `hs`: that `s` is `y`, `f` or `z`

The result is that `gacBelow` is 0 at `s`. -/
private theorem gacBelow_term (w : Move sig St → ℝ) (g : Gl) (s : St)
    (hs : s = St.y ∨ s = St.f ∨ s = St.z) :
    world.toEventGameForm.gacBelow w pol (target g) (fun _ => 0) s = 0 := by
  rw [EventGameForm.gacBelow_eq _ rankLaw w pol pol_onMenu]
  rcases hs with rfl | rfl | rfl <;>
    simp [EventGameForm.moveLawAt, EventGameForm.moveLaw, pre_y, pre_f, pre_z,
      FinDist.reweight, FinDist.bind, FinDist.zero, FinDist.expect]

/-- The capability of the goal `toY` with the weights 1 at `x` is `1/2`.

It has no parameters; the result is the value `1/2`. -/
private theorem gac_x :
    world.toEventGameForm.gac (fun _ => 1) pol (target Gl.toY) (fun _ => 0) St.x = 1 / 2 := by
  rw [EventGameForm.gac, EventGameForm.gacBelow_eq _ rankLaw _ pol pol_onMenu]
  simp [EventGameForm.moveLawAt, EventGameForm.moveLaw, pre_x, FinDist.reweight,
    FinDist.bind, FinDist.map, FinDist.expect, pol, land_sub_x, land_wp_x, EventGameForm.hit,
    wp_eq, target, EventGameForm.isTerminal, FinDist.pure]
  exact gacBelow_term _ Gl.toY _ (Or.inr (Or.inr rfl))

/-- The capability of the goal `toY` with the weights 1 at `x₂` is `1/2`.

It has no parameters; the result is the value `1/2`. -/
private theorem gac_x₂ :
    world.toEventGameForm.gac (fun _ => 1) pol (target Gl.toY) (fun _ => 0) St.x₂ = 1 / 2 := by
  rw [EventGameForm.gac, EventGameForm.gacBelow_eq _ rankLaw _ pol pol_onMenu]
  simp [EventGameForm.moveLawAt, EventGameForm.moveLaw, pre_x₂, FinDist.reweight,
    FinDist.bind, FinDist.map, FinDist.expect, pol, land_wp_x₂, EventGameForm.hit, wp_eq,
    target, EventGameForm.isTerminal, FinDist.pure]
  exact gacBelow_term _ Gl.toY _ (Or.inr (Or.inl rfl))

/-- The capability of the goal `toY` with the weights 1 at `f` is 0.

It has no parameters; the result is the value 0. -/
private theorem gac_f :
    world.toEventGameForm.gac (fun _ => 1) pol (target Gl.toY) (fun _ => 0) St.f = 0 := by
  rw [EventGameForm.gac]
  simp only [target]
  exact gacBelow_term _ Gl.toY _ (Or.inr (Or.inl rfl))

/-- The capability of a goal is 1 in the goal.

* `w`: the weights of the moves
* `g`: the goal
* `s`: the state
* `hs`: that `s` lies in `g`

The result is the value 1. -/
private theorem gac_target (w : Move sig St → ℝ) (g : Gl) (s : St) (hs : target g s = true) :
    world.toEventGameForm.gac w pol (target g) (fun _ => 0) s = 1 := by
  rw [EventGameForm.gac, ite_eq_left_iff.2 (fun h => absurd hs h)]

/-- The counter-situation meets the weak coverage: at `x`, `x₂` and `y` the human has the
capability `1/2` or 1 for `toY`, at `f` the capability 1 for `toF`.

It has no parameters; the result is `WeakCoverage` of the situation. -/
private theorem weak : WeakCoverage sit.W sit.H sit.π sit.humans sit.start := by
  intro h hh s hs
  have hh' : h = Mv.human := List.mem_singleton.1 hh
  subst hh'
  cases s
  · exact ⟨Gl.toY, List.mem_cons_self ..,
      lt_of_lt_of_eq (by norm_num : (0 : ℝ) < 1 / 2) ((cap_eq _ _ _).trans gac_x).symm⟩
  · exact ⟨Gl.toY, List.mem_cons_self ..,
      lt_of_lt_of_eq (by norm_num : (0 : ℝ) < 1 / 2) ((cap_eq _ _ _).trans gac_x₂).symm⟩
  · exact ⟨Gl.toY, List.mem_cons_self .., lt_of_lt_of_eq zero_lt_one
      ((cap_eq _ _ _).trans (gac_target _ _ _ rfl)).symm⟩
  · exact ⟨Gl.toF, (by simp : Gl.toF ∈ [Gl.toY, Gl.toF]), lt_of_lt_of_eq zero_lt_one
      ((cap_eq _ _ _).trans (gac_target _ _ _ rfl)).symm⟩
  · exact absurd hs (by simp [sit])

/-- **The counter-situation lies in the Tick domain**.

It has no parameters; the result is `sit.Adm`. -/
theorem sit_adm : sit.Adm := ⟨isTick, isPolicy, weak⟩

/-- The goal `toY` is a goal of the human `human`.

It has no parameters; the result is `sit.IsGoal Mv.human Gl.toY`. -/
private theorem isGoal : sit.IsGoal Mv.human Gl.toY :=
  ⟨List.mem_singleton.2 rfl, List.mem_cons_self ..⟩

/-- Every event of the counter-situation has the duration 0.

* `s`: the state

The result is `sit.EventDuration s 0`. -/
private theorem evDur (s : St) : sit.EventDuration s 0 := by
  intro _ _
  simp [sit]

/-- The counter-situation read as a timed situation.

It has no parameters; the result is `levelCTimedOf sit`. -/
private noncomputable def timed : TimedSit ℝ := levelCTimedOf sit

/-- Every event of the timed reading has the duration 0.

* `s`: the state

The result is `timed.EventDuration s 0`. -/
private theorem evDur_timed (s : St) : timed.EventDuration s 0 := by
  intro _ _
  simp [timed, levelCTimedOf, sit]

/-- The timed reading: `x` and `x₂` have the same law of the hitting time of `toY`.

It has no parameters; the result is the equality of the two laws, as measures. -/
private theorem hitTimeLaw_eq_timed : (timed.hitTimeLaw Mv.human Gl.toY St.x).toFinsupp =
    (timed.hitTimeLaw Mv.human Gl.toY St.x₂).toFinsupp :=
  (levelCTimedOf_hitTimeLaw sit Mv.human Gl.toY St.x).trans
    ((congrArg (Meas.map _) hitTimeLaw_eq).trans
      (levelCTimedOf_hitTimeLaw sit Mv.human Gl.toY St.x₂).symm)

end LevelCDead

/-! ### No capability object meets (C1c), (C2a) and (C5a) -/

open LevelCDead in
/-- **No capability object meets (C1c), (C2a) and (C5a) on the Tick domain** [proved]: in the
counter-situation `LevelCDead.sit` (module docstring), (C1c) gives `x` and `x₂` one capability
`u`, (C2a) gives `u ≠ 0` and the capability 0 at `f`, and the steps at `x` and `x₂`, of duration
0 and value `u`, have the laws `½δ_u + ½δ_{C(y)}` and `½δ_{C(y)} + ½δ_{C(f)}`; the strictness of
(C5a) at the duration 0 then gives `u < u`, whichever of `C(f)` and `u` is the larger.

The theorem has no parameters; the result is that no capability object over ℝ meets
`AxiomC1cTick`, `AxiomC2aTick` and `AxiomC5aTick`. -/
theorem not_axiomsC1cC2aC5aTick :
    ¬ ∃ C : GACObject ℝ, AxiomC1cTick C ∧ AxiomC2aTick C ∧ AxiomC5aTick C := by
  rintro ⟨C, h1, h2, h5⟩
  have e1 : sit.capv C Mv.human Gl.toY St.x = sit.capv C Mv.human Gl.toY St.x₂ :=
    h1 sit _ _ _ sit _ _ _ sit_adm sit_adm isGoal isGoal rfl rfl hitTimeLaw_eq
  have hf : sit.capv C Mv.human Gl.toY St.f = 0 :=
    (h2 sit Mv.human Gl.toY St.f sit_adm isGoal rfl).2 fun hp =>
      lt_irrefl (0 : ℝ) (lt_of_lt_of_eq hp ((cap_eq _ _ _).trans gac_f))
  have hx : sit.capv C Mv.human Gl.toY St.x ≠ 0 := fun h0 =>
    (h2 sit Mv.human Gl.toY St.x sit_adm isGoal rfl).1 h0
      (lt_of_lt_of_eq (by norm_num : (0 : ℝ) < 1 / 2) ((cap_eq _ _ _).trans gac_x).symm)
  set cx := sit.capv C Mv.human Gl.toY St.x
  set cy := sit.capv C Mv.human Gl.toY St.y
  set cf := sit.capv C Mv.human Gl.toY St.f
  have sx : TickGACStep C 0 (Finsupp.single cx (1 / 2) + Finsupp.single cy (1 / 2)) cx :=
    ⟨sit, Mv.human, Gl.toY, St.x, sit_adm, isGoal, rfl, rfl, rfl, evDur _, nextLaw_x _ _, rfl⟩
  have sx₂ : TickGACStep C 0 (Finsupp.single cy (1 / 2) + Finsupp.single cf (1 / 2)) cx := by
    rw [e1]
    exact ⟨sit, Mv.human, Gl.toY, St.x₂, sit_adm, isGoal, rfl, rfl, rfl, evDur _,
      nextLaw_x₂ _ _, rfl⟩
  rcases lt_trichotomy cf cx with hlt | heq | hgt
  · exact lt_irrefl _ <| (h5 0).1 _ _ _ _ sx₂ sx
      ⟨Finsupp.single cy (1 / 2), 1 / 2, cf, cx, by norm_num, hlt, rfl, add_comm _ _⟩
  · exact hx (heq ▸ hf)
  · exact lt_irrefl _ <| (h5 0).1 _ _ _ _ sx sx₂
      ⟨Finsupp.single cy (1 / 2), 1 / 2, cx, cf, by norm_num, hgt, add_comm _ _, rfl⟩

open LevelCDead in
/-- **No capability object meets (C1c), (C2a) and (C5a) on the timed part of the SemiMarkov
domain** [proved]: the argument of `not_axiomsC1cC2aC5aTick`, in the counter-situation read as a
timed situation (`levelCTimedOf`), which lies in the timed part (`levelCTimedOf_adm`) and has the
cast laws of the hitting time (`levelCTimedOf_hitTimeLaw`).

The theorem has no parameters; the result is that no capability object over ℝ meets
`AxiomC1cSM`, `AxiomC2aSM` and `AxiomC5aSM`. -/
theorem not_axiomsC1cC2aC5aSM :
    ¬ ∃ C : GACObject ℝ, AxiomC1cSM C ∧ AxiomC2aSM C ∧ AxiomC5aSM C := by
  rintro ⟨C, h1, h2, h5⟩
  have admT : timed.Adm := levelCTimedOf_adm sit_adm
  have isGoalT : timed.IsGoal Mv.human Gl.toY := isGoal
  have e1 : timed.capv C Mv.human Gl.toY St.x = timed.capv C Mv.human Gl.toY St.x₂ :=
    h1 timed _ _ _ timed _ _ _ admT admT isGoalT isGoalT rfl rfl hitTimeLaw_eq_timed
  have hf : timed.capv C Mv.human Gl.toY St.f = 0 :=
    (h2 timed.toSemiMarkovSit Mv.human Gl.toY St.f admT.1 isGoalT rfl).2 fun hp =>
      lt_irrefl (0 : ℝ) (lt_of_lt_of_eq hp ((cap_eq _ _ _).trans gac_f))
  have hx : timed.capv C Mv.human Gl.toY St.x ≠ 0 := fun h0 =>
    (h2 timed.toSemiMarkovSit Mv.human Gl.toY St.x admT.1 isGoalT rfl).1 h0
      (lt_of_lt_of_eq (by norm_num : (0 : ℝ) < 1 / 2) ((cap_eq _ _ _).trans gac_x).symm)
  set cx := timed.capv C Mv.human Gl.toY St.x
  set cy := timed.capv C Mv.human Gl.toY St.y
  set cf := timed.capv C Mv.human Gl.toY St.f
  have sx : SMGACStep C 0 (Finsupp.single cx (1 / 2) + Finsupp.single cy (1 / 2)) cx :=
    ⟨timed, Mv.human, Gl.toY, St.x, admT, isGoalT, rfl, rfl, rfl, evDur_timed _, nextLaw_x _ _, rfl⟩
  have sx₂ : SMGACStep C 0 (Finsupp.single cy (1 / 2) + Finsupp.single cf (1 / 2)) cx := by
    rw [e1]
    exact ⟨timed, Mv.human, Gl.toY, St.x₂, admT, isGoalT, rfl, rfl, rfl, evDur_timed _,
      nextLaw_x₂ _ _, rfl⟩
  rcases lt_trichotomy cf cx with hlt | heq | hgt
  · exact lt_irrefl _ <| (h5 0).1 _ _ _ _ sx₂ sx
      ⟨Finsupp.single cy (1 / 2), 1 / 2, cf, cx, by norm_num, hlt, rfl, add_comm _ _⟩
  · exact hx (heq ▸ hf)
  · exact lt_irrefl _ <| (h5 0).1 _ _ _ _ sx sx₂
      ⟨Finsupp.single cy (1 / 2), 1 / 2, cx, cf, by norm_num, hgt, add_comm _ _, rfl⟩

end SafeAgents
