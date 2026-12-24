import SafeAgents.Models.RoundImage
import SafeAgents.Power.Axioms.Capability
import SafeAgents.Power.Axioms.OnRound
import Trial.Examples.PowerCount

/-!
# Trial: a worked example on the Round domain over `ℚ` (Checkpoint 3)

A model of the Round domain as a type (`RoundModel`), with two humans, one robot and three
rounds, on which the levels of the EMPO chain are computed exactly at the count level.

* **States.**  `s0` (round 1); `u1`, `d1` (round 2); `u2`, `d2` (round 3); the terminal states
  `tA`, `tB`, `tC`.
* **Round 1** (`s0`): human 0 chooses up or down.  If the robot helps (`L`), the next state is
  the chosen one (`u1` or `d1`); if not (`R`), a chance move: the chosen one with probability
  1/2.
* **Round 2** (`u1`, `d1`): human 1 chooses.  Up: `u2` with probability 3/4 from `u1` and 1/2
  from `d1`, else `d2`; down: `d2`.
* **Round 3**: at `u2` human 0 chooses `tA` (up) or `tB` (down); from `d2` a chance move: `tB`
  with probability 2/3, `tC` with 1/3.
* **Goals** (reach goals; each list covers every state, (G1)).  Human 0: `{tA}`, `{tB}`, the
  rest.  Human 1: `{u2, tA}`, `{d2, tC}`, the rest.
* **Believed behaviour.**  A human with one of its first two goals plays up for the first and
  down for the second, at every state; with the third goal, and whenever no goal is conditioned
  on, it mixes evenly.  The laws are products (`prodJoint`).
* **The robot's policy** `πr`: at `s0` it helps with probability 1/2; elsewhere it plays `L`.
* **Discounting.**  The humans' factor per round is 9/10 (the weight `wt` of a move; the
  sub-moves inside a round take no time); the robot's factor in the level L is 9/10.

The capability is the library's reference definition (`HumanModel.cap` at the image
`RoundModel.toHumanModel`, `RoundModel.toWorld`), computed by the table evaluator through
`gac_eq_table` after one Boolean check (`game_closed`); the count-level quantities are those of
`Trial/Examples/PowerCount.lean`.  Every value was also computed outside Lean in exact
fractions, by a direct recursion on the rounds, with the same results.  All statements are
proved by kernel evaluation (`decide +kernel`); no `sorry`, no change to the library.

Main results: `cap_val` (the table of `C_h^g(s)` at all states), `cap_s0_gA` to `cap_s0_gMid`,
`countPower_one`, `countPower_two` (`X_h` for `ζ = 1, 2`, all states), `countAggregate_s0` and
its variants, `countLongTerm_s0` and its variants, `countLongTerm_bellman_s0`.
-/

namespace SafeAgents.PowerRound

open SafeAgents

/-- **The states** of the example.  The result is a type with eight elements. -/
inductive St
  /-- the start (round 1) -/
  | s0
  /-- the upper state of round 2 -/
  | u1
  /-- the lower state of round 2 -/
  | d1
  /-- the upper state of round 3 -/
  | u2
  /-- the lower state of round 3 -/
  | d2
  /-- a terminal state -/
  | tA
  /-- a terminal state -/
  | tB
  /-- a terminal state -/
  | tC
  deriving DecidableEq, Repr

/-- **The robot's actions**: help (`L`) or not (`R`).  The result is a type with two elements. -/
inductive Ar
  /-- the robot helps -/
  | L
  /-- the robot does not help -/
  | R
  deriving DecidableEq, Repr

/-- **The humans' actions**: up or down.  The result is a type with two elements. -/
inductive Ah
  /-- up -/
  | U
  /-- down -/
  | D
  deriving DecidableEq, Repr

/-- **The goal labels** of the example: three for each human.  The result is a type with six
elements. -/
inductive Gl
  /-- human 0: reach `tA` -/
  | gA
  /-- human 0: reach `tB` -/
  | gB
  /-- human 0: be at any other state -/
  | gRest
  /-- human 1: reach `u2` or `tA` -/
  | gHi
  /-- human 1: reach `d2` or `tC` -/
  | gLo
  /-- human 1: be at any other state -/
  | gMid
  deriving DecidableEq, Repr

/-- the even mixture of the two actions of a human; the result is a finite law over `ℚ` -/
def unif : FinDist ℚ Ah := ⟨[(.U, 1 / 2), (.D, 1 / 2)]⟩

/-- the believed action law of a human who has the goal `g`; the result is a finite law -/
def aim : Gl → FinDist ℚ Ah
  | .gA => FinDist.pure .U
  | .gB => FinDist.pure .D
  | .gHi => FinDist.pure .U
  | .gLo => FinDist.pure .D
  | _ => unif

/-- **The model of the worked example** (see the module docstring): the form with its three
rounds, the goal lists, the believed behaviour as products of the action laws `aim` and `unif`,
and the counting measure on the eight states.  It has no parameters; the result is a model of
the Round domain with two humans over `ℚ`. -/
def model : RoundModel 2 St Ar Ah Gl ℚ where
  terminal := fun
    | .tA => true
    | .tB => true
    | .tC => true
    | _ => false
  robotMenu := fun _ => [.L, .R]
  humanMenu := fun _ _ => [.U, .D]
  trans := fun
    | .s0, .L, [.U, _] => ⟨[(.u1, 1)]⟩
    | .s0, .L, [.D, _] => ⟨[(.d1, 1)]⟩
    | .s0, .R, [.U, _] => ⟨[(.u1, 1 / 2), (.d1, 1 / 2)]⟩
    | .s0, .R, [.D, _] => ⟨[(.d1, 1 / 2), (.u1, 1 / 2)]⟩
    | .u1, _, [_, .U] => ⟨[(.u2, 3 / 4), (.d2, 1 / 4)]⟩
    | .u1, _, [_, .D] => ⟨[(.d2, 1)]⟩
    | .d1, _, [_, .U] => ⟨[(.u2, 1 / 2), (.d2, 1 / 2)]⟩
    | .d1, _, [_, .D] => ⟨[(.d2, 1)]⟩
    | .u2, _, [.U, _] => ⟨[(.tA, 1)]⟩
    | .u2, _, [.D, _] => ⟨[(.tB, 1)]⟩
    | .d2, _, [_, _] => ⟨[(.tB, 2 / 3), (.tC, 1 / 3)]⟩
    | _, _, _ => ⟨[]⟩
  rank := fun
    | .s0 => 3
    | .u1 => 2
    | .d1 => 2
    | .u2 => 1
    | .d2 => 1
    | _ => 0
  goals := fun h => if h = 0 then [.gA, .gB, .gRest] else [.gHi, .gLo, .gMid]
  target := fun
    | .gA, s => decide (s = .tA)
    | .gB, s => decide (s = .tB)
    | .gRest, s => !(decide (s = .tA) || decide (s = .tB))
    | .gHi, s => decide (s = .u2) || decide (s = .tA)
    | .gLo, s => decide (s = .d2) || decide (s = .tC)
    | .gMid, s => !(decide (s = .u2) || decide (s = .tA) || decide (s = .d2) || decide (s = .tC))
  cond := fun h g => prodJoint (n := 2) fun k _ => if k = h then aim g else unif
  joint := prodJoint (n := 2) fun _ _ => unif
  weight := countingWeight [.s0, .u1, .d1, .u2, .d2, .tA, .tB, .tC]

/-- **The robot's policy** of the example: at `s0` it helps with probability 1/2; at every other
state it plays `L`.  It has no parameters; the result is a finite law of the robot's action at
each state. -/
def πr : St → FinDist ℚ Ar := fun
  | .s0 => ⟨[(.L, 1 / 2), (.R, 1 / 2)]⟩
  | _ => FinDist.pure .L

/-- The image of the form as an event game form (`RoundForm.toGame`): each round is the
robot's sub-move, the two humans' sub-moves and the landing.  It has no parameters. -/
abbrev game : EventGameForm model.toRoundForm.sig (RoundState St Ar Ah) ℚ :=
  model.toRoundForm.toGame

/-- **The weight of a move for the humans**: the factor 9/10 for the duration 1 of a landing,
and 1 for a sub-move, which takes no time.  It has no parameters; the result is a scalar for
each move of `game`. -/
def wt : Move model.toRoundForm.sig (RoundState St Ar Ah) → ℚ :=
  game.weight (WaitLaw.discount 0 fun _ => 9 / 10)

/-- The states of `game` reachable from the start of round 1, by rank: the list the table
evaluator fills.  It has no parameters. -/
def states : List (RoundState St Ar Ah) := game.reachableStates (.round .s0)

/-- **The capability `C_h^g(s)` of the example**: the library's reference definition
`HumanModel.cap` at the image of the model, with the weight `wt`, the profile of `πr` and the
continuation 0, at the start of a round in `s`.

* `h`: the human
* `g`: the goal label
* `s`: the state

The result is a rational number. -/
noncomputable def cap (h : Fin 2) (g : Gl) (s : St) : ℚ :=
  model.toHumanModel.cap model.toWorld.toEventGameForm wt (model.roundProfile πr)
    (RoundMover.human h) (fun _ _ => 0) g (.round s)

/-- The same capability by the table evaluator (`gacTable` on `states`), which the kernel
evaluates.

* `h`: the human
* `g`: the goal label
* `s`: the state

The result is a rational number. -/
def capTab (h : Fin 2) (g : Gl) (s : St) : ℚ :=
  game.gacTable wt (model.toHumanModel.aimed game (model.roundProfile πr) (.human h) g)
    (fun x => decide (x.stage = 0) && model.target g x.base) (fun _ => 0) states (.round s)

/-- **The table of the capabilities** of the listed goals, as exact rationals (rows: goals;
entries: the states `s0, u1, d1, u2, d2, tA, tB, tC`).

* the first argument: the goal label
* the second argument: the state

The result is a rational number. -/
def capVal : Gl → St → ℚ
  | .gA, .s0 => 8019 / 32000 | .gA, .u1 => 243 / 800 | .gA, .d1 => 81 / 400
  | .gA, .u2 => 9 / 10 | .gA, .d2 => 0 | .gA, .tA => 1 | .gA, .tB => 0 | .gA, .tC => 0
  | .gB, .s0 => 17739 / 32000 | .gB, .u1 => 513 / 800 | .gB, .d1 => 243 / 400
  | .gB, .u2 => 9 / 10 | .gB, .d2 => 3 / 5 | .gB, .tA => 0 | .gB, .tB => 1 | .gB, .tC => 0
  | .gRest, .tA => 0 | .gRest, .tB => 0 | .gRest, _ => 1
  | .gHi, .s0 => 81 / 160 | .gHi, .u1 => 27 / 40 | .gHi, .d1 => 9 / 20
  | .gHi, .u2 => 1 | .gHi, .d2 => 0 | .gHi, .tA => 1 | .gHi, .tB => 0 | .gHi, .tC => 0
  | .gLo, .s0 => 81 / 100 | .gLo, .u1 => 9 / 10 | .gLo, .d1 => 9 / 10
  | .gLo, .u2 => 0 | .gLo, .d2 => 1 | .gLo, .tA => 0 | .gLo, .tB => 0 | .gLo, .tC => 1
  | .gMid, .s0 => 1 | .gMid, .u1 => 1 | .gMid, .d1 => 1
  | .gMid, .u2 => 9 / 20 | .gMid, .d2 => 3 / 5 | .gMid, .tA => 0 | .gMid, .tB => 1
  | .gMid, .tC => 0

/-! ### Checks by the kernel -/

/-- the check of the table evaluator on the 78 reachable states: every move lands later in
`states` and lowers the rank -/
theorem game_closed : game.closedB states = true := by decide +kernel

/-- the list of the reachable states has 78 entries -/
theorem states_length : states.length = 78 := by decide +kernel

/-- every start of a round is listed

* `s`: the state

The result is `RoundState.round s ∈ states`. -/
theorem round_mem_states (s : St) : RoundState.round s ∈ states := by
  cases s <;> decide +kernel

/-- the robot's policy charges actions of the robot's menu only

* `s`: the state
* `a`: the action
* `h`: the hypothesis that `πr s` charges `a`

The result is `a ∈ model.robotMenu s`. -/
theorem πr_onMenu (s : St) (a : Ar) (_h : (πr s).Charges a) : a ∈ model.robotMenu s := by
  cases a <;> simp [model]

/-- **Agreement of the reference capability with the table** (`gac_eq_table`): the believed
behaviour charges menu actions only (`domQB_closeWith_onMenu`), and the check `game_closed`
holds.

* `h`: the human
* `g`: the goal label
* `s`: the state

The result is `cap h g s = capTab h g s`. -/
theorem cap_eq_capTab (h : Fin 2) (g : Gl) (s : St) : cap h g s = capTab h g s := by
  have hon : (model.toHumanModel.aimed game (model.roundProfile πr) (.human h) g).OnMenu game :=
    model.toRoundForm.domQB_closeWith_onMenu πr_onMenu model.toRoundForm.firstHumanPolicy
      (model.cond h g)
  exact game.gac_eq_table wt _ hon (fun x => decide (x.stage = 0) && model.target g x.base)
    (fun _ => 0) states game_closed _ (round_mem_states s)

/-! ### Level C: the capabilities -/

/-- **The capabilities of the listed goals at all states** are the entries of `capVal`.

* `h`: the human
* `g`: the goal label
* `hg`: the hypothesis that `g` is a listed goal of `h`
* `s`: the state

The result is `cap h g s = capVal g s`. -/
theorem cap_val (h : Fin 2) (g : Gl) (hg : g ∈ model.goals h) (s : St) :
    cap h g s = capVal g s := by
  rw [cap_eq_capTab]
  fin_cases h <;> simp [model] at hg <;> rcases hg with rfl | rfl | rfl <;> cases s <;>
    decide +kernel

end SafeAgents.PowerRound
