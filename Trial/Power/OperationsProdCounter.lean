import SafeAgents.Models.Domains.OperationsProd

/-!
# Trial: the counter-instance of `IsRound.ProdNextWaypointAt` over a semiring that is not
commutative

`IsRound.ProdNextWaypointAt` (stated in `Trial/Power/Operations.lean`, formerly the theorem
`IsRound.prod_nextWaypointAt`; disproved there by `IsRound.not_prodNextWaypointAt`) says over any
semiring `K` with any partial order that at a pair of round starts the kernel of the waypoint chain
of the synchronous product is the product of the two kernels.  The weight of a run of the product
multiplies, stage by stage, the factor of the first component and then that of the second, in the
order of play; the product of the kernels multiplies all factors of the first component before those
of the second.  Over a commutative semiring the two agree (`IsRound.prod_nextWaypointAt_comm`,
`SafeAgents/Models/Domains/OperationsProd.lean`); here they do not.

**The scalars** (`Scal`): the 2 × 2 matrices over `ZMod 2`, with the order of the entries
(`0 ≤ 1`), so every matrix is non-negative and a law is a probability where its weights sum to
the identity.  (The matrices over `ℕ` or `ℚ` with the entrywise order would not do: non-negative
weights that sum to the identity are diagonal there, and diagonal matrices commute.)
`P = !![1, 0; 0, 0]` and `C = !![1, 1; 0, 0]` do not commute: `P * C = C ≠ P = C * P`.

**The world** (`world`, no humans): a round is a move of the robot and then a draw of chance.
From the start state `x` the robot plays `a` into `ya` or `b` into `yb`; from `ya` chance lands at
`za` with the weight `C` and at `zb` with `1 + C`; from `yb` chance lands at `zc`; `za`, `zb`,
`zc` are terminal round starts.  Every mover reads the start state of the round.

**The instance**: the product of `world` with itself along the identity, the first component
under `π₁` (the robot plays `a`), the second under `π₂` (the robot plays `a` with the weight `P`
and `b` with `1 + P`).  The one run of the product from `(x, x)` to `(za, zc)` weighs
`(1 + P) * C` (the robot's factor of the second component comes before chance's factor of the
first); the product of the kernels gives `C * (1 + P)` at `(za, zc)`
(`nextWaypointAt_prod_at`, `nextWaypointAt_pair_at`).

Phase A, plan task 3.8 (b); ruling 108.  Helper prefix `domRF`.
-/

namespace SafeAgents

namespace domRFCounter

/-! ### The scalars -/

/-- **The scalars of the counter-instance**: the 2 × 2 matrices over `ZMod 2`, a semiring that is
not commutative.

It has no parameters; the result is a type. -/
def Scal : Type := Matrix (Fin 2) (Fin 2) (ZMod 2)

/-- The semiring of the 2 × 2 matrices over `ZMod 2`. -/
instance : Semiring Scal := inferInstanceAs (Semiring (Matrix (Fin 2) (Fin 2) (ZMod 2)))

/-- Equality of matrices over `ZMod 2` is decidable. -/
instance : DecidableEq Scal := inferInstanceAs (DecidableEq (Matrix (Fin 2) (Fin 2) (ZMod 2)))

/-- **The order of the scalars**: entrywise, with `0 ≤ 1` on `ZMod 2` (read through `ZMod.val`). -/
instance : PartialOrder Scal :=
  PartialOrder.lift
    (fun A : Scal => fun i j => ((show Matrix (Fin 2) (Fin 2) (ZMod 2) from A) i j).val)
    fun _ _ h => Matrix.ext fun i j => ZMod.val_injective 2 (congrFun (congrFun h i) j)

/-- Every scalar is non-negative.

* `A`: the scalar

The result is `0 ≤ A`. -/
theorem nonneg (A : Scal) : 0 ≤ A := fun _ _ => Nat.zero_le _

/-- The robot's weight on `a` in the second component, `!![1, 0; 0, 0]`.

It has no parameters; the result is a scalar. -/
def P : Scal := !![1, 0; 0, 0]

/-- Chance's weight on `za` from `ya`, `!![1, 1; 0, 0]`.

It has no parameters; the result is a scalar. -/
def C : Scal := !![1, 1; 0, 0]

/-- **`P` and `C` do not commute**, and neither do `1 + P` and `C`.

It has no parameters; the result is `(1 + P) * C ≠ C * (1 + P)`. -/
theorem noncomm : (1 + P) * C ≠ C * (1 + P) := by decide

/-! ### The world -/

/-- **The movers**.

The result is the type of the two movers; its constructors are below. -/
inductive Mv : Type
  /-- the robot -/
  | robot
  /-- chance -/
  | chance
  deriving DecidableEq

/-- **The event types**.

The result is the type of the two event types; its constructors are below. -/
inductive Ev : Type
  /-- the robot's move -/
  | move
  /-- chance's draw -/
  | draw
  deriving DecidableEq

/-- **The actions**.

The result is the type of the three actions; its constructors are below. -/
inductive Ac : Type
  /-- the robot's action into `ya` -/
  | a
  /-- the robot's action into `yb` -/
  | b
  /-- chance's one action -/
  | c
  deriving DecidableEq

/-- **The states**.

The result is the type of the six states; its constructors are below. -/
inductive St : Type
  /-- the start state -/
  | x
  /-- the state after the robot's `a` -/
  | ya
  /-- the state after the robot's `b` -/
  | yb
  /-- a landing state of chance from `ya` -/
  | za
  /-- the other landing state of chance from `ya` -/
  | zb
  /-- the landing state of chance from `yb` -/
  | zc
  deriving DecidableEq

/-- **The signature**: the robot owns `move` with the menu `[a, b]`, chance owns `draw` with the
menu `[c]`; the information states are states.

It has no parameters; the result is the signature. -/
@[reducible] def sig : GameSig where
  M := Mv
  E := Ev
  B := St
  A := Ac
  kind := fun
    | .robot => Kind.player
    | .chance => Kind.chance
  owner := fun
    | .move => Mv.robot
    | .draw => Mv.chance
  menu := fun e _ => match e with
    | .move => [Ac.a, Ac.b]
    | .draw => [Ac.c]

/-- **The start state of the round** of a state, which every mover observes.

* `s`: the state

The result is `x` at `x`, `ya` and `yb`, and `s` elsewhere. -/
def root (s : St) : St :=
  match s with
  | .ya => St.x
  | .yb => St.x
  | s => s

/-- **The stage map**: 1 at `ya` and `yb`, 0 elsewhere.

* `s`: the state

The result is the number of sub-moves made in the round of `s`. -/
def stage (s : St) : ℕ :=
  match s with
  | .ya => 1
  | .yb => 1
  | _ => 0

/-- **The waypoint flag**: the draw of chance ends a round.

* `e`: the event type

The result is `true` for `draw`. -/
def wpOf (e : Ev) : Bool :=
  match e with
  | .move => false
  | .draw => true

/-- **The world model**: the robot moves at `x`, chance draws at `ya` and `yb`, the states `za`,
`zb`, `zc` are terminal; chance lands from `ya` at `za` with the weight `C` and at `zb` with
`1 + C`; the draw of chance takes the time 1, the robot's move none; the ranks are 2, 1, 0 along
a round.

It has no parameters; the result is the world model over `Scal`. -/
def world : WorldModel sig St Scal where
  info := fun _ s => root s
  pre := fun
    | .x => FinDist.pure (Ev.move, St.x)
    | .ya => FinDist.pure (Ev.draw, St.ya)
    | .yb => FinDist.pure (Ev.draw, St.yb)
    | _ => FinDist.zero
  land := fun e y act => match e, y, act with
    | .move, _, .a => FinDist.pure St.ya
    | .move, _, .b => FinDist.pure St.yb
    | .draw, .ya, _ => ⟨[(St.za, C), (St.zb, 1 + C)]⟩
    | .draw, .yb, _ => FinDist.pure St.zc
    | _, _, _ => FinDist.zero
  hold := fun m => if wpOf m.e then WaitLaw.fixed 1 else WaitLaw.none
  wp := fun e _ => wpOf e
  rank := fun
    | .x => 2
    | .ya => 1
    | .yb => 1
    | _ => 0
  importance := FinDist.zero

/-- **The record**: the robot is the own mover, nobody counts, no goal; every believed law is
zero (there is no believed player).

It has no parameters; the result is a record of the other players of `world`. -/
def record : HumanModel sig (GoalSet Unit Unit St Scal) Unit St Scal where
  own := fun i => decide (i = Mv.robot)
  relevant := fun _ => []
  goals := fun _ => GoalSet.listed [] (fun _ _ => false) fun _ => 1
  cond := fun _ _ _ _ => FinDist.zero
  joint := fun _ _ => FinDist.zero
  weight := fun _ => 1

/-- **The draws**: a charged draw is `move` at `x`, or `draw` at `ya` or at `yb`.

* `s`: the state
* `p`: the draw
* `h`: the hypothesis that `world` charges `p` at `s`

The result is the disjunction of the three cases. -/
theorem pre_charges {s : St} {p : Ev × St} (h : (world.pre s).Charges p) :
    (s = St.x ∧ p = (Ev.move, St.x)) ∨ (s = St.ya ∧ p = (Ev.draw, St.ya)) ∨
      (s = St.yb ∧ p = (Ev.draw, St.yb)) := by
  obtain ⟨w, hw, -⟩ := h
  cases s <;> simp_all [world, FinDist.pure, FinDist.zero]

/-- **The landings**: a charged landing is `ya` or `yb` after the robot's `a` or `b`, `za` or
`zb` after the draw at `ya`, and `zc` after the draw at `yb`.

* `e`: the event type
* `y`: the pre-event state
* `act`: the action
* `z`: the landing state
* `h`: the hypothesis that `world` charges `z` after `e`, `y` and `act`

The result is the disjunction of the four cases. -/
theorem land_charges {e : Ev} {y : St} {act : Ac} {z : St}
    (h : (world.land e y act).Charges z) :
    (e = Ev.move ∧ act = Ac.a ∧ z = St.ya) ∨ (e = Ev.move ∧ act = Ac.b ∧ z = St.yb) ∨
      (e = Ev.draw ∧ y = St.ya ∧ (z = St.za ∨ z = St.zb)) ∨
      (e = Ev.draw ∧ y = St.yb ∧ z = St.zc) := by
  obtain ⟨w, hw, -⟩ := h
  cases e <;> cases y <;> cases act <;> simp_all [world, FinDist.pure, FinDist.zero]
  all_goals (rcases hw with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp)

/-- **The moves**: a move of `world` is the robot's `a` or `b` from `x`, or a draw of chance from
`ya` to `za` or `zb`, or from `yb` to `zc`.

* `m`: the move
* `hm`: the hypothesis that `m` is a move of `world`

The result is the disjunction of the five cases, each with the five fields of `m`. -/
theorem isMove_cases {m : Move sig St} (hm : world.IsMove m) :
    m = ⟨St.x, Ev.move, St.x, Ac.a, St.ya⟩ ∨ m = ⟨St.x, Ev.move, St.x, Ac.b, St.yb⟩ ∨
      m = ⟨St.ya, Ev.draw, St.ya, Ac.c, St.za⟩ ∨ m = ⟨St.ya, Ev.draw, St.ya, Ac.c, St.zb⟩ ∨
      m = ⟨St.yb, Ev.draw, St.yb, Ac.c, St.zc⟩ := by
  obtain ⟨src, e, y, act, dst⟩ := m
  obtain ⟨hpre, hmn, hland⟩ := hm
  have hp := pre_charges hpre
  have hl := land_charges hland
  simp only [EventGameForm.menuAt, sig] at hmn
  rcases hp with ⟨rfl, hp⟩ | ⟨rfl, hp⟩ | ⟨rfl, hp⟩ <;> simp only [Prod.mk.injEq] at hp <;>
    obtain ⟨rfl, rfl⟩ := hp <;> cases act <;> simp_all

/-- The laws of a waiting time of the world are well-formed.

* `m`: the move

The result is `WaitWF.WF (world.hold m)`. -/
theorem hold_wf (m : Move sig St) : WaitWF.WF (world.hold m) := by
  show WaitLaw.WF (if wpOf m.e then WaitLaw.fixed 1 else WaitLaw.none)
  split
  · refine ⟨⟨fun q _ => nonneg _, by simp [WaitLaw.fixed, FinDist.mass, FinDist.pure]⟩, ?_⟩
    intro ps hps p hp
    obtain ⟨w, hw, -⟩ := hps
    simp [WaitLaw.fixed, FinDist.pure] at hw
    obtain ⟨rfl, -⟩ := hw
    simp only [List.mem_singleton] at hp
    subst hp
    exact nonneg _
  · refine ⟨⟨fun q _ => nonneg _, by simp [WaitLaw.none, FinDist.mass, FinDist.pure]⟩, ?_⟩
    intro ps hps p hp
    obtain ⟨w, hw, -⟩ := hps
    simp [WaitLaw.none, FinDist.pure] at hw
    obtain ⟨rfl, -⟩ := hw
    simp at hp

/-- **The game form of the world is well-formed.**

It has no parameters; the result is `world.toEventGameForm.WF`. -/
theorem form_wf : world.toEventGameForm.WF where
  pre_nonneg := fun _ q _ => nonneg _
  pre_mass := fun s => by
    cases s <;> simp [world, EventGameForm.isTerminal, FinDist.mass, FinDist.pure, FinDist.zero]
  menu_ok := fun _ p _ => by
    obtain ⟨e, y⟩ := p
    cases e <;> simp [EventGameForm.menuAt, sig]
  chance_forced := fun _ p _ => by
    obtain ⟨e, y⟩ := p
    cases e <;> simp [EventGameForm.menuAt, sig]
  land_prob := fun s p hp act ha => by
    refine ⟨fun q _ => nonneg _, ?_⟩
    rcases pre_charges hp with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ <;>
      simp only [EventGameForm.menuAt, sig, List.mem_cons, List.not_mem_nil, or_false] at ha
    · rcases ha with rfl | rfl <;> simp [world, FinDist.mass, FinDist.pure]
    · subst ha
      show (C + ((1 + C) + 0) : Scal) = 1
      decide
    · subst ha
      simp [world, FinDist.mass, FinDist.pure]
  rank_lt := fun m hm => by
    rcases isMove_cases hm with rfl | rfl | rfl | rfl | rfl <;> decide
  hold_wf := fun m _ => hold_wf m

/-- **The world is in the Round domain**, with the robot, no humans and the stage map `stage`.

It has no parameters; the result is `IsRound world record Mv.robot [] stage`. -/
theorem isRound : IsRound world record Mv.robot [] stage where
  gameWF := form_wf
  dataWF := by
    refine ⟨⟨fun i hi => ?_, fun _ => List.nodup_nil, fun _ _ h => absurd h List.not_mem_nil,
      ⟨fun e he => ?_, fun _ p _ he => ?_⟩, fun _ _ h => absurd h List.not_mem_nil⟩,
      fun _ h => absurd h List.not_mem_nil⟩
    · cases i <;> simp_all [record]
    · cases e <;> simp [HumanModel.believed, believed, record, sig] at he
    · obtain ⟨e, y⟩ := p
      cases e <;> simp [HumanModel.believed, believed, record, sig] at he
  flat := fun _ _ h => absurd h List.not_mem_nil
  unitWeights := fun _ _ h => absurd h List.not_mem_nil
  robot := fun i => by cases i <;> simp [record]
  relevant_eq := fun _ => rfl
  listed := fun _ h => absurd h List.not_mem_nil
  draw_same := fun s p hp => by
    rcases pre_charges hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
  stage_le := fun s p hp => by
    rcases pre_charges hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  owner_robot := fun s p hp hs => by
    rcases pre_charges hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact absurd hs (by decide)
    · exact absurd hs (by decide)
  owner_human := fun _ _ _ k _ hk => absurd hk (Nat.not_lt_zero k)
  owner_chance := fun s p hp hs => by
    rcases pre_charges hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact absurd hs (by decide)
    · rfl
    · rfl
  wp_iff := fun s p hp => by
    rcases pre_charges hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  stage_next := fun m hm => by
    rcases isMove_cases hm with rfl | rfl | rfl | rfl | rfl <;> decide
  observed := fun i s s' hs hs' h => by
    cases s <;> cases s' <;> simp_all [stage, world, root]
  hidden := fun i m hm hw hi => by
    rcases isMove_cases hm with rfl | rfl | rfl | rfl | rfl <;> first | rfl | simp_all [world, wpOf]
  reach := fun _ h => absurd h List.not_mem_nil
  coverage := fun _ h => absurd h List.not_mem_nil
  time := fun _ _ => rfl

/-- **The owners of simultaneous draws are matched** by the identity, in the product of `world`
with itself.

It has no parameters; the result is `OwnersMatch` of the two forms along `id`. -/
theorem ownersMatch :
    world.toEventGameForm.OwnersMatch world.toEventGameForm id stage stage := by
  intro s s' p p' hs hp hp'
  rcases pre_charges hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases pre_charges hp' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    first | rfl | exact absurd hs (by decide)

/-! ### The two profiles and the kernels -/

/-- **The profile with the robot's law `r`**: the robot plays by `r` at every information
state, chance plays its one action.

* `r`: the robot's law

The result is a profile of `sig` over `Scal`. -/
def prof (r : FinDist Scal Ac) : Profile sig Scal := fun e _ =>
  match e with
  | .move => r
  | .draw => FinDist.pure Ac.c

/-- **The robot's law of the second component**: `a` with the weight `P`, `b` with `1 + P`.

It has no parameters; the result is a weighted list of actions. -/
def mix : FinDist Scal Ac := ⟨[(Ac.a, P), (Ac.b, 1 + P)]⟩

/-- The profile of the first component, in which the robot plays `a`, is a policy.

It has no parameters; the result is `(prof (FinDist.pure Ac.a)).IsPolicy`. -/
theorem prof_pure_isPolicy : (prof (FinDist.pure Ac.a)).IsPolicy where
  onMenu := fun e _ act h => by
    obtain ⟨w, hw, -⟩ := h
    cases e <;> simp_all [prof, FinDist.pure, sig]
  prob := fun e _ _ => by
    refine ⟨fun q _ => nonneg _, ?_⟩
    cases e <;> simp [prof, FinDist.pure, FinDist.mass]

/-- The profile of the second component, in which the robot plays by `mix`, is a policy.

It has no parameters; the result is `(prof mix).IsPolicy`. -/
theorem prof_mix_isPolicy : (prof mix).IsPolicy where
  onMenu := fun e _ act h => by
    obtain ⟨w, hw, -⟩ := h
    cases e <;> simp_all [prof, mix, FinDist.pure, sig]
    rcases hw with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp
  prob := fun e _ _ => by
    refine ⟨fun q _ => nonneg _, ?_⟩
    cases e
    · show P + ((1 + P) + 0) = 1
      decide
    · simp [prof, FinDist.pure, FinDist.mass]

/-- **The kernel of `world` at `ya`**: chance lands at `za` with the weight `C` and at `zb` with
`1 + C`.

* `r`: the robot's law
* `hr`: the hypothesis that `prof r` is on the menu

The result is the equation of the kernel at `ya` with `C • δ_za + (1 + C) • δ_zb`. -/
theorem kernel_ya (r : FinDist Scal Ac) (hr : (prof r).OnMenu) :
    world.nextWaypointAt (fun _ => 1) (world.lift (prof r)) St.ya
      = C • Meas.pure St.za + (1 + C) • Meas.pure St.zb := by
  rw [EventGameForm.nextWaypointAt_eq _ form_wf.rank_lt _ _
    (world.toEventGameForm.domRF_lift_onMenu hr)]
  simp [EventGameForm.moveLawAt, EventGameForm.moveLaw, EventGameForm.lift, world, prof,
    FinDist.reweight, FinDist.bind, FinDist.map, FinDist.pure, FinDist.expect, wpOf]

/-- **The kernel of `world` at `yb`**: chance lands at `zc`.

* `r`: the robot's law
* `hr`: the hypothesis that `prof r` is on the menu

The result is the equation of the kernel at `yb` with `δ_zc`. -/
theorem kernel_yb (r : FinDist Scal Ac) (hr : (prof r).OnMenu) :
    world.nextWaypointAt (fun _ => 1) (world.lift (prof r)) St.yb = Meas.pure St.zc := by
  rw [EventGameForm.nextWaypointAt_eq _ form_wf.rank_lt _ _
    (world.toEventGameForm.domRF_lift_onMenu hr)]
  simp [EventGameForm.moveLawAt, EventGameForm.moveLaw, EventGameForm.lift, world, prof,
    FinDist.reweight, FinDist.bind, FinDist.map, FinDist.pure, FinDist.expect, wpOf]

/-- **The kernel of the first component at `x` gives `za` the weight `C`**: the robot plays `a`,
then chance lands at `za` with the weight `C`.

It has no parameters; the result is the equation of the weight of `za`. -/
theorem kernel₁_x_za :
    world.nextWaypointAt (fun _ => 1) (world.lift (prof (FinDist.pure Ac.a))) St.x St.za = C := by
  rw [EventGameForm.nextWaypointAt_eq _ form_wf.rank_lt _ _
    (world.toEventGameForm.domRF_lift_onMenu prof_pure_isPolicy.onMenu)]
  set N := world.nextWaypointAt (fun _ => 1) (world.lift (prof (FinDist.pure Ac.a))) with hN
  simp [EventGameForm.moveLawAt, EventGameForm.moveLaw, EventGameForm.lift, world, prof,
    FinDist.reweight, FinDist.bind, FinDist.map, FinDist.pure, FinDist.expect, wpOf]
  rw [hN, kernel_ya _ prof_pure_isPolicy.onMenu]
  simp [Meas.pure]

/-- **The kernel of the second component at `x` gives `zc` the weight `1 + P`**: the robot plays
`b` with the weight `1 + P`, then chance lands at `zc`.

It has no parameters; the result is the equation of the weight of `zc`. -/
theorem kernel₂_x_zc :
    world.nextWaypointAt (fun _ => 1) (world.lift (prof mix)) St.x St.zc = 1 + P := by
  rw [EventGameForm.nextWaypointAt_eq _ form_wf.rank_lt _ _
    (world.toEventGameForm.domRF_lift_onMenu prof_mix_isPolicy.onMenu)]
  set N := world.nextWaypointAt (fun _ => 1) (world.lift (prof mix)) with hN
  simp [EventGameForm.moveLawAt, EventGameForm.moveLaw, EventGameForm.lift, world, prof, mix,
    FinDist.reweight, FinDist.bind, FinDist.map, FinDist.pure, FinDist.expect, wpOf]
  rw [hN, kernel_ya _ prof_mix_isPolicy.onMenu, kernel_yb _ prof_mix_isPolicy.onMenu]
  simp [Meas.pure]

/-! ### The product

The fields of the product at the pairs of states that a run from `(x, x)` reaches, written with
the types of the product (`GameSig.prod`), so that `simp` reads their listed entries. -/

/-- The draw of the product at `(x, x)`: the pair of the robots' moves.

It has no parameters; the result is the equation of the weighted list of draws. -/
theorem prodPre_xx :
    (world.toEventGameForm.syncProd world.toEventGameForm id stage stage).pre (St.x, St.x)
      = (⟨[(((Ev.move, Ev.move), (St.x, St.x)), 1 * 1)]⟩ :
          FinDist Scal ((sig.prod sig).E × (St × St))) := rfl

/-- The draw of the product at `(ya, ya)`: the pair of chance's draws.

It has no parameters; the result is the equation of the weighted list of draws. -/
theorem prodPre_yaya :
    (world.toEventGameForm.syncProd world.toEventGameForm id stage stage).pre (St.ya, St.ya)
      = (⟨[(((Ev.draw, Ev.draw), (St.ya, St.ya)), 1 * 1)]⟩ :
          FinDist Scal ((sig.prod sig).E × (St × St))) := rfl

/-- The draw of the product at `(ya, yb)`: the pair of chance's draws.

It has no parameters; the result is the equation of the weighted list of draws. -/
theorem prodPre_yayb :
    (world.toEventGameForm.syncProd world.toEventGameForm id stage stage).pre (St.ya, St.yb)
      = (⟨[(((Ev.draw, Ev.draw), (St.ya, St.yb)), 1 * 1)]⟩ :
          FinDist Scal ((sig.prod sig).E × (St × St))) := rfl

/-- The law of the pair of the robots' actions in the product: `(a, a)` with the weight `1 * P`,
`(a, b)` with `1 * (1 + P)`.

* `y`: the pair of pre-event states

The result is the equation of the weighted list of pairs of actions. -/
theorem prodPol_move (y : St × St) :
    (world.toEventGameForm.syncProd world.toEventGameForm id stage stage).lift
        ((prof (FinDist.pure Ac.a)).prod (prof mix)) (Ev.move, Ev.move) y
      = (⟨[((Ac.a, Ac.a), 1 * P), ((Ac.a, Ac.b), 1 * (1 + P))]⟩ : FinDist Scal (sig.prod sig).A) :=
  rfl

/-- The law of the pair of chance's actions in the product: `(c, c)` with the weight `1 * 1`.

* `y`: the pair of pre-event states

The result is the equation of the weighted list of pairs of actions. -/
theorem prodPol_draw (y : St × St) :
    (world.toEventGameForm.syncProd world.toEventGameForm id stage stage).lift
        ((prof (FinDist.pure Ac.a)).prod (prof mix)) (Ev.draw, Ev.draw) y
      = (⟨[((Ac.c, Ac.c), 1 * 1)]⟩ : FinDist Scal (sig.prod sig).A) := rfl

/-- The landing law of the product is the product of the landing laws.

* `e`: the pair of event types
* `y`: the pair of pre-event states
* `act`: the pair of actions

The result is the equation of the landing law with the product of the two. -/
theorem prodLand (e : (sig.prod sig).E) (y : St × St) (act : (sig.prod sig).A) :
    (world.toEventGameForm.syncProd world.toEventGameForm id stage stage).land e y act
      = (world.land e.1 y.1 act.1).prod (world.land e.2 y.2 act.2) := rfl

/-- The waypoint flag of the product is the conjunction of the two flags.

* `e`: the pair of event types
* `y`: the pair of pre-event states

The result is the equation of the flag with `wpOf e.1 && wpOf e.2`. -/
theorem prodWp (e : (sig.prod sig).E) (y : St × St) :
    (world.toEventGameForm.syncProd world.toEventGameForm id stage stage).wp e y
      = (wpOf e.1 && wpOf e.2) := rfl

/-- The rank law of the product of `world` with itself along the identity.

It has no parameters; the result is the rank law of the product. -/
theorem prod_rankLaw :
    (world.toEventGameForm.syncProd world.toEventGameForm id stage stage).RankLaw :=
  EventGameForm.domRF_syncProd_rankLaw form_wf.rank_lt form_wf.rank_lt ownersMatch

/-- The lift of the product of the two profiles is on the menu of the product.

It has no parameters; the result is that `OnMenu` proposition. -/
theorem prod_onMenu :
    ((world.toEventGameForm.syncProd world.toEventGameForm id stage stage).lift
      ((prof (FinDist.pure Ac.a)).prod (prof mix))).OnMenu
      (world.toEventGameForm.syncProd world.toEventGameForm id stage stage) :=
  EventGameForm.domRF_lift_prod_onMenu _ _ id stage stage prof_pure_isPolicy.onMenu
    prof_mix_isPolicy.onMenu

/-- **The kernel of the product at `(ya, ya)` gives `(za, zc)` no weight**: from `ya` chance lands
at `za` or `zb` in both components.

It has no parameters; the result is the equation of the weight of `(za, zc)` with 0. -/
theorem prodKernel_yaya :
    (world.toEventGameForm.syncProd world.toEventGameForm id stage stage).nextWaypointAt
      (fun _ => 1) ((world.toEventGameForm.syncProd world.toEventGameForm id stage stage).lift
        ((prof (FinDist.pure Ac.a)).prod (prof mix))) (St.ya, St.ya) (St.za, St.zc) = 0 := by
  rw [EventGameForm.nextWaypointAt_eq _ prod_rankLaw _ _ prod_onMenu]
  simp only [EventGameForm.moveLawAt, EventGameForm.moveLaw]
  rw [prodPre_yaya]
  simp only [FinDist.bind, FinDist.reweight, FinDist.map, FinDist.expect, List.flatMap_cons,
    List.flatMap_nil, List.append_nil]
  rw [prodPol_draw]
  simp [EventGameForm.syncProd, world, FinDist.prod, FinDist.bind, FinDist.map, FinDist.pure,
    wpOf, Meas.pure]

/-- **The kernel of the product at `(ya, yb)` gives `(za, zc)` the weight `C`**: chance lands at
`za` with the weight `C` in the first component and at `zc` in the second.

It has no parameters; the result is the equation of the weight of `(za, zc)` with `C`. -/
theorem prodKernel_yayb :
    (world.toEventGameForm.syncProd world.toEventGameForm id stage stage).nextWaypointAt
      (fun _ => 1) ((world.toEventGameForm.syncProd world.toEventGameForm id stage stage).lift
        ((prof (FinDist.pure Ac.a)).prod (prof mix))) (St.ya, St.yb) (St.za, St.zc) = C := by
  rw [EventGameForm.nextWaypointAt_eq _ prod_rankLaw _ _ prod_onMenu]
  simp only [EventGameForm.moveLawAt, EventGameForm.moveLaw]
  rw [prodPre_yayb]
  simp only [FinDist.bind, FinDist.reweight, FinDist.map, FinDist.expect, List.flatMap_cons,
    List.flatMap_nil, List.append_nil]
  rw [prodPol_draw]
  simp [EventGameForm.syncProd, world, FinDist.prod, FinDist.bind, FinDist.map, FinDist.pure,
    wpOf, Meas.pure]

/-- **The kernel of the product at `(x, x)` gives `(za, zc)` the weight `(1 + P) * C`**: the one
run from `(x, x)` to `(za, zc)` is the pair of the robots' moves `(a, b)`, of the weight
`1 * (1 + P)`, and then the pair of chance's draws, of the weight `C * 1`; the factor `1 + P` of
the second component comes first.

It has no parameters; the result is the equation of the weight of `(za, zc)`. -/
theorem nextWaypointAt_prod_at :
    (world.toEventGameForm.syncProd world.toEventGameForm id stage stage).nextWaypointAt
      (fun _ => 1) ((world.toEventGameForm.syncProd world.toEventGameForm id stage stage).lift
        ((prof (FinDist.pure Ac.a)).prod (prof mix))) (St.x, St.x) (St.za, St.zc)
      = (1 + P) * C := by
  rw [EventGameForm.nextWaypointAt_eq _ prod_rankLaw _ _ prod_onMenu]
  simp only [EventGameForm.moveLawAt, EventGameForm.moveLaw]
  rw [prodPre_xx]
  simp only [FinDist.bind, FinDist.reweight, FinDist.map, FinDist.expect, List.flatMap_cons,
    List.flatMap_nil, List.append_nil]
  rw [prodPol_move]
  have hyaya := prodKernel_yaya
  have hyayb := prodKernel_yayb
  generalize (world.toEventGameForm.syncProd world.toEventGameForm id stage stage).nextWaypointAt
      (fun _ => 1) ((world.toEventGameForm.syncProd world.toEventGameForm id stage stage).lift
        ((prof (FinDist.pure Ac.a)).prod (prof mix))) = N at hyaya hyayb ⊢
  simp [EventGameForm.syncProd, world, FinDist.prod, FinDist.bind, FinDist.map, FinDist.pure,
    wpOf, hyaya, hyayb]

/-! ### The product of the two kernels -/

/-- **The weight of a pair under the product of two measures** is the product of the two
weights, the first factor first: `(d ⊗ e)(a, b) = d(a) e(b)`.

* `K`: the scalars
* `α`, `β`: the outcomes of the two factors
* `[Semiring K]`: the sums and products of weights
* `d`, `e`: the two finite measures
* `a`, `b`: the two points

The result is the equation of the weight of `(a, b)` under `d >>= fun z₁ => (z₁, ·)_* e` with
`d a * e b`. -/
theorem pair_apply {K α β : Type} [Semiring K] (d : Meas K α) (e : Meas K β) (a : α) (b : β) :
    (Meas.bind d fun z₁ => Meas.map (fun z₂ => (z₁, z₂)) e) (a, b) = d a * e b := by
  classical
  have h : ∀ z₁, Meas.map (fun z₂ => (z₁, z₂)) e (a, b) = if z₁ = a then e b else 0 := by
    intro z₁
    split_ifs with hz
    · subst hz
      exact Finsupp.mapDomain_apply_of_injective (fun _ _ h => (Prod.mk.inj h).2) e b
    · exact Finsupp.mapDomain_of_notMem_range _ _ fun ⟨z₂, hz₂⟩ => hz (Prod.mk.inj hz₂).1
  rw [Meas.bind_apply]
  simp only [h]
  rw [Meas.expect, Finsupp.sum_eq_single a]
  · simp
  · intro z _ hz
    simp [hz]
  · intro _
    simp

/-- **The product of the two kernels at `(x, x)` gives `(za, zc)` the weight `C * (1 + P)`**:
the weight `C` of `za` in the first component times the weight `1 + P` of `zc` in the second.

It has no parameters; the result is the equation of the weight of `(za, zc)`. -/
theorem nextWaypointAt_pair_at :
    (Meas.bind (world.nextWaypointAt (fun _ => 1) (world.lift (prof (FinDist.pure Ac.a))) St.x)
      fun z₁ => Meas.map (fun z₂ => (z₁, z₂))
        (world.nextWaypointAt (fun _ => 1) (world.lift (prof mix)) St.x)) (St.za, St.zc)
      = C * (1 + P) := by
  rw [pair_apply, kernel₁_x_za, kernel₂_x_zc]

end domRFCounter

end SafeAgents
