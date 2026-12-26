import Trial.Examples.PowerPolicyModel
import Trial.Examples.PowerRoundPaper

/-!
# Trial: a worked example in which the robot's policy solves the paper's equation (5)

The exact values of the levels C, I, P and L, of the robot's action values and of its policy, on
the model of `Trial/Examples/PowerPolicyModel.lean`, whose docstring describes it and says how
to read the numbers.  The parameters lie in the paper's range (`notes/normalisation.md`,
Section 1): `ζ = 2`, `ξ = η = ρ = 1`, `β_r = 1`, `γ_h = γ_r = 1/2`.

Main results: `cap_val` (the capabilities), `countPower_h0`, `countPower_h1` (`2^(I_h)`),
`countAggregate_all` (`2^(−P)`), `countLongTerm_all` (`2^(−L)`), `countAction_all` (`2^(−Q_r)`),
`policy_solves` (equation (5)), `bellman_eq7` (equation (7)).  Every value was computed outside
Lean first, in exact fractions, by a program written from the equations; the same program gives
the values of `Trial/Examples/PowerRound.lean`.  The values are proved by kernel evaluation
(`decide +kernel`); no `sorry`.
-/

namespace SafeAgents.PowerPolicy

open SafeAgents PowerCount
open SafeAgents.PowerRound (St Ar Ah Gl unif aim allStates)

/-- The image of the form as an event game form (`RoundForm.toGame`).  It has no parameters. -/
abbrev game : EventGameForm model.toRoundForm.sig (RoundState St Ar Ah) ℚ :=
  model.toRoundForm.toGame

/-- **The weight of a move for the humans**: the factor `γ_h = 1/2` for the duration 1 of a
landing, and 1 for a sub-move, which takes no time.  It has no parameters; the result is a
scalar for each move of `game`. -/
def wt : Move model.toRoundForm.sig (RoundState St Ar Ah) → ℚ :=
  game.weight (WaitLaw.discount 0 fun _ => 1 / 2)

/-- The states of `game` reachable from the start of round 1, by rank: the list the table
evaluator fills.  It has no parameters. -/
def states : List (RoundState St Ar Ah) := game.reachableStates (.round .s0)

/-- **The capability `C_h^g(s)` of the example**, equation (1): the library's reference
definition `HumanModel.cap` at the image of the model, with the weight `wt`, the profile of `πr`
and the continuation 0, at the start of a round in `s`.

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

/-- **The table of the capabilities** of the listed goals, as exact rationals.

* the first argument: the goal label
* the second argument: the state

The result is a rational number. -/
def capVal : Gl → St → ℚ
  | .gA, .s0 => 25293632814025 / 454401456318608 | .gA, .u1 => 7 / 72 | .gA, .d1 => 1 / 8
  | .gA, .u2 => 1 / 2 | .gA, .d2 => 0 | .gA, .tA => 1 | .gA, .tB => 0 | .gA, .tC => 0
  | .gB, .s0 => 3 / 32 | .gB, .u1 => 25 / 144 | .gB, .d1 => 3 / 16 | .gB, .u2 => 1 / 2
  | .gB, .d2 => 1 / 4 | .gB, .tA => 0 | .gB, .tB => 1 | .gB, .tC => 0
  | .gHi, .s0 => 75104283890603 / 340801092238956 | .gHi, .u1 => 7 / 27 | .gHi, .d1 => 1 / 2
  | .gHi, .u2 => 1 | .gHi, .d2 => 0 | .gHi, .tA => 1 | .gHi, .tB => 0 | .gHi, .tC => 0
  | .gLo, .s0 => 79763971199435 / 340801092238956 | .gLo, .u1 => 10 / 27 | .gLo, .d1 => 1 / 2
  | .gLo, .u2 => 0 | .gLo, .d2 => 1 | .gLo, .tA => 0 | .gLo, .tB => 0 | .gLo, .tC => 1
  | .gMid, .s0 => 1 | .gMid, .u1 => 1 | .gMid, .d1 => 1 | .gMid, .u2 => 1 / 4
  | .gMid, .d2 => 1 / 4 | .gMid, .tA => 0 | .gMid, .tB => 1 | .gMid, .tC => 0
  | .gRest, .tA => 0 | .gRest, .tB => 0 | .gRest, _ => 1

/-! ### Level C: the capabilities -/

/-- the check of the table evaluator on the reachable states: every move lands later in `states`
and lowers the rank -/
theorem game_closed : game.closedB states = true := by decide +kernel

/-- every start of a round is listed

* `s`: the state

The result is `RoundState.round s ∈ states`. -/
theorem round_mem_states (s : St) : RoundState.round s ∈ states := by
  cases s <;> decide +kernel

/-- **Agreement of the reference capability with the table** (`gac_eq_table`).

* `h`: the human
* `g`: the goal label
* `s`: the state

The result is `cap h g s = capTab h g s`. -/
theorem cap_eq_capTab (h : Fin 2) (g : Gl) (s : St) : cap h g s = capTab h g s := by
  have hon : (model.toHumanModel.aimed game (model.roundProfile πr) (.human h) g).OnMenu game :=
    model.toRoundForm.domQB_closeWith_onMenu (fun s => (πr_isPolicy s).2)
      model.toRoundForm.firstHumanPolicy (model.cond h g)
  exact game.gac_eq_table wt _ hon (fun x => decide (x.stage = 0) && model.target g x.base)
    (fun _ => 0) states game_closed _ (round_mem_states s)

/-- **The capabilities of the listed goals at all states** are the entries of `capVal`.

* `h`: the human
* `g`: the goal label
* `hg`: the hypothesis that `g` is a listed goal of `h`
* `s`: the state

The result is `cap h g s = capVal g s`. -/
theorem cap_val (h : Fin 2) (g : Gl) (hg : g ∈ model.goals h) (s : St) :
    cap h g s = capVal g s := by
  rw [cap_eq_capTab]
  fin_cases h <;> simp [model, PowerRound.model] at hg <;> rcases hg with rfl | rfl | rfl <;>
    cases s <;> decide +kernel

/-- `cap_val` in the form the congruence lemmas of the count-level quantities read.

* `h`: the human
* `g`: the goal label -/
theorem cap_val' :
    ∀ h : Fin 2, ∀ g ∈ model.goals h, ∀ s, cap h g s = (fun _ => capVal) h g s :=
  cap_val

/-! ### Levels I, P and L at the count level, for `ζ = 2`, `ξ = η = ρ = 1`, `γ_r = 1/2` -/

/-- **`2^(I_0(s)) = Σ_g C^2` of human 0**, equation (2), at the eight states (in the order of
`allStates`: `s0, u1, d1, u2, d2, tA, tB, tC`). -/
theorem countPower_h0 :
    allStates.map (countPower model cap 2 0) =
       [835740891991064233334037781277 / 825922734017887257152028230656, 21557 / 20736,
        269 / 256, 3 / 2, 17 / 16, 1, 1, 1] := by
  rw [countPower_congr model cap_val' 2]
  decide +kernel

/-- **`2^(I_1(s)) = Σ_g C^2` of human 1**, equation (2), at the eight states (in the order of
`allStates`). -/
theorem countPower_h1 :
    allStates.map (countPower model cap 2 1) =
       [64074164515744990494009996385 / 58072692235632697768501984968, 878 / 729, 3 / 2, 17 / 16,
        17 / 16, 1, 1, 1] := by
  rw [countPower_congr model cap_val' 2]
  decide +kernel

/-- **`2^(−P(s)) = Σ_h 2^(−I_h(s))`**, equation (3) with `ξ = 1` and both humans counted, at the
eight states (in the order of `allStates`). -/
theorem countAggregate_all :
    allStates.map (countAggregate model cap 2 1 [0, 1]) =
       [101454032746086220643043648694407369336600206640469632022696 /
          53549399405970914616566261721261926953979353056104190683645,
        33921261 / 18927046, 1306 / 807, 82 / 51, 32 / 17, 2, 2, 2] := by
  rw [countAggregate_congr model cap_val' 2 1]
  decide +kernel

/-- **`2^(−L(s))`**, equation (4) with `ρ = η = 1` and `γ_r = 1/2`, under the robot's policy
`πr`, at the eight states (in the order of `allStates`). -/
theorem countLongTerm_all :
    allStates.map (countLongTerm model πr cap 2 1 1 [0, 1] (1 / 2)) =
       [71215053258595177853456541411238860850370805569805179709408788417041561244992 /
          20863962444046746524104768859975042268048509356399000784339857948919183559315,
        27626387101 / 8687514114, 41032 / 13719, 133 / 51, 49 / 17, 2, 2, 2] := by
  rw [countLongTerm_congr model πr cap_val' 2 1 1]
  decide +kernel

/-! ### The robot's action values and its policy -/

/-- **The robot's action values `2^(−Q_r(s, a_r))`** at the five states that are not terminal
(rows `s0, u1, d1, u2, d2`; in each row the action `L`, then `R`).  At `s0` and at `u1` the two
values differ: the robot's action matters there. -/
theorem countAction_all :
    [St.s0, .u1, .d1, .u2, .d2].map (fun s =>
        [Ar.L, Ar.R].map (countAction model πr cap 2 1 1 [0, 1] (1 / 2) s)) =
      [[14421029093417 / 4673882593332, 41032 / 13719],
        [91 / 34, 49 / 17],
        [140 / 51, 140 / 51],
        [2, 2],
        [2, 2]] := by
  rw [countAction_congr model πr cap_val' 2 1 1]
  decide +kernel

/-- **The robot's policy solves the paper's equation (5)** at every state that is not terminal,
for `β_r = 1`: the probability that `πr` gives to an action is its power-law weight
`(E 2^(−L(s′)))^(−β_r)`, normalised over the menu, where `L` and the capabilities inside it are
those under `πr` itself.

* `s`: the state
* `hs`: the hypothesis that `s` is not terminal
* `ar`: the robot's action

The result is `(πr s).weight ar = powerLawWeight … s ar`. -/
theorem policy_solves (s : St) (hs : model.terminal s = false) (ar : Ar) :
    (πr s).weight ar = powerLawWeight model πr cap 2 1 1 [0, 1] (1 / 2) 1 s ar := by
  unfold powerLawWeight
  rw [countAction_congr model πr cap_val' 2 1 1]
  revert hs
  cases s <;> cases ar <;> decide +kernel

/-- **The paper's Bellman equation (7) on the example**, at every state:
`−2^(−L(s)) = −2^(−ηP(s)) + 1(s ∉ 𝒮^⊤) γ_r E(−2^(−L(s′)))`, with `s′` drawn by the step law under
`πr` and the joint law of the humans.

* `s`: the state

The result is that equation at `s`. -/
theorem bellman_eq7 (s : St) :
    -countLongTerm model πr cap 2 1 1 [0, 1] (1 / 2) s =
      -countAggregate model cap 2 1 [0, 1] s ^ 1 +
        (if model.terminal s then 0 else
          1 / 2 * (model.toRoundForm.stepLaw πr model.joint s).expect fun s' =>
            -countLongTerm model πr cap 2 1 1 [0, 1] (1 / 2) s') := by
  rw [countLongTerm_congr model πr cap_val' 2 1 1, countAggregate_congr model cap_val' 2 1]
  cases s <;> decide +kernel

end SafeAgents.PowerPolicy
