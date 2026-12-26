import SafeAgents.Models.Domains.TickModel
import SafeAgents.Models.Domains.TickModelImage
import SafeAgents.Power.Axioms.Domains
import SafeAgents.Power.Axioms.TickOps
import Trial.Parallel.Relations

/-!
# Trial: examples of the Tick domain (plan task 2.20)

The specification is `notes/tick-domain.md`, Sections 1.5, 2.6, 3.2, 3.4 and 3.5, with ruling 62.
Every number is evaluated by the kernel, over ℚ, with one human, γ_h = γ_r = 1/2, ζ = 2 and
ξ = η = ρ = 1 where the levels are read.

* `Commute`: the models A (chance first, then a round of duration 1) and B (a round of duration 1,
  then chance), as models of the Tick domain (`TickModel`): formula (1) in time gives the root the
  capability 1/4 in both; and the commutation of point 4 for three dependences, as numbers.
* `Levels`: the time-weighted T of model E and of its commuted form E′, the per-state reading,
  the insertion of a copy of duration 0 (R0) and the splitting of a wait (Section 3.5); the
  instant reading of ruling 62 gives the unsplit wait of 2 the value of its split.
* `WCPair`: two components, each with weak coverage, whose race product has the capability 0
  for every pair goal at the pair of roots (WC fails for `parA`, Section 2.6).
* `PendingExample`: under goal persistence, a start state of the race product with a pending
  draw at which every pair goal has the capability 0, although both components have weak
  coverage (a finding of task 2.20, phase 2).
* `PersistExample`: a pair of persistent goals that is not persistent in the race product (a
  finding of task 2.20, phase 2).
-/

namespace SafeAgents

namespace TickExample

/-! ### Commutation (point 4) -/

namespace Commute

/-- the states: the root `s`; `a`, `b` after chance in model A; `u` after the wait in model B;
the goal state `g` and the other end `o`.

It has no parameters; the result is a type with six states. -/
inductive St : Type
  /-- the root -/
  | s
  /-- after chance in model A, before the round to `g` -/
  | a
  /-- after chance in model A, before the round to `o` -/
  | b
  /-- after the wait in model B -/
  | u
  /-- the goal state, terminal -/
  | g
  /-- the other end, terminal -/
  | o
  deriving DecidableEq, Repr

/-- the factor of a fixed duration: γ_h = 1/2 per unit of time.

It has no parameters; the result is a function `ℚ → ℚ` (0 outside the durations 0 and 1). -/
def χ : ℚ → ℚ := fun d => if d = 0 then 1 else if d = 1 then 1 / 2 else 0

/-- the parts that models A and B share: one human, trivial menus, the goal `g`.

* `terminal`: the terminal states
* `trans`: the transition kernel, the law of the next state from a state, the robot's action and the
  humans' actions
* `rank`: the rank of each state, a bound on the number of rounds that remain
* `dur`: the duration of the round from each state (`true` for one unit of time)
* `clock`: the time at each state, an integer

The result is a model of the Tick domain with one human, the states `St`, one action each and the
scalars ℚ. -/
def common (terminal : St → Bool) (trans : St → Unit → List Unit → FinDist ℚ St)
    (rank : St → ℕ) (dur : St → Bool) (clock : St → ℤ) : TickModel 1 St Unit Unit Unit ℚ where
  terminal := terminal
  robotMenu := fun _ => [()]
  humanMenu := fun _ _ => [()]
  trans := trans
  rank := rank
  goals := fun _ => [()]
  target := fun _ x => decide (x = .g)
  cond := fun _ _ _ => FinDist.pure [()]
  joint := fun _ => FinDist.pure [()]
  weight := FinDist.pure .s
  dur := dur
  clock := clock

/-- **model A**: chance first (duration 0), to `a` or `b` with 1/2 each; then a round of
duration 1 to `g` from `a`, to `o` from `b`.

It has no parameters; the result is a model of the Tick domain with one human. -/
def A : TickModel 1 St Unit Unit Unit ℚ :=
  common (fun x => match x with
      | .s => false
      | .a => false
      | .b => false
      | _ => true)
    (fun x _ _ => match x with
      | .s => ⟨[(.a, 1 / 2), (.b, 1 / 2)]⟩
      | .a => FinDist.pure .g
      | .b => FinDist.pure .o
      | _ => FinDist.zero)
    (fun x => match x with
      | .s => 2
      | .a => 1
      | .b => 1
      | _ => 0)
    (fun x => match x with
      | .a => true
      | .b => true
      | _ => false)
    (fun x => match x with
      | .g => 1
      | .o => 1
      | _ => 0)

/-- **model B**: a round of duration 1 to `u`, then chance (duration 0) to `g` or `o` with 1/2
each.

It has no parameters; the result is a model of the Tick domain with one human. -/
def B : TickModel 1 St Unit Unit Unit ℚ :=
  common (fun x => match x with
      | .s => false
      | .u => false
      | _ => true)
    (fun x _ _ => match x with
      | .s => FinDist.pure .u
      | .u => ⟨[(.g, 1 / 2), (.o, 1 / 2)]⟩
      | _ => FinDist.zero)
    (fun x => match x with
      | .s => 2
      | .u => 1
      | _ => 0)
    (fun x => match x with
      | .s => true
      | _ => false)
    (fun x => match x with
      | .s => 0
      | _ => 1)

/-- the only profile: every mover plays its one action.

* `M`: the model, with one action for the robot and for the human

The result is a profile of the interpreted signature. -/
def pol (M : TickModel 1 St Unit Unit Unit ℚ) : Profile M.toRoundForm.sig ℚ :=
  M.toRoundForm.toProfile (fun _ => FinDist.pure ()) fun _ _ => FinDist.pure ()

/-- the states of the image of model A, by decreasing rank.

It has no parameters; the result is a list of states of the image. -/
def statesA : List (RoundState St Unit Unit) :=
  [.round .s, .mid .s () [], .mid .s () [()], .round .a, .mid .a () [], .mid .a () [()],
    .round .b, .mid .b () [], .mid .b () [()], .round .g, .round .o]

/-- the states of the image of model B, by decreasing rank.

It has no parameters; the result is a list of states of the image. -/
def statesB : List (RoundState St Unit Unit) :=
  [.round .s, .mid .s () [], .mid .s () [()], .round .u, .mid .u () [], .mid .u () [()],
    .round .g, .round .o]

example : A.toGame.closedB statesA = true := by decide +kernel

example : B.toGame.closedB statesB = true := by decide +kernel

/-- **formula (1) in time, model A**: the capability of the root is 1/4 -/
example : A.toGame.gacTable (A.toGame.weight (WaitLaw.discount 0 χ)) (A.toGame.lift (pol A))
    (fun x => decide (x = .round .g)) (fun _ => 0) statesA (.round .s) = 1 / 4 := by
  decide +kernel

/-- **formula (1) in time, model B**: the same capability 1/4; the order of chance and of the
wait does not matter -/
example : B.toGame.gacTable (B.toGame.weight (WaitLaw.discount 0 χ)) (B.toGame.lift (pol B))
    (fun x => decide (x = .round .g)) (fun _ => 0) statesB (.round .s) = 1 / 4 := by
  decide +kernel

/-- in model A the state `a`, one round of duration 1 before the goal, has the capability 1/2 -/
example : A.toGame.gacTable (A.toGame.weight (WaitLaw.discount 0 χ)) (A.toGame.lift (pol A))
    (fun x => decide (x = .round .g)) (fun _ => 0) statesA (.round .a) = 1 / 2 := by
  decide +kernel

/-- the capability at the root of model A (chance first) and B (wait first), given the
dependence `one` at a sure step of duration 1 and the dependence `mean` at a step of duration 0
on the law with mass 1/2 on each of two values.

* `one`: the dependence of the capability on the capability after a sure step of duration 1
* `mean`: the dependence at a step of duration 0 on the law with mass 1/2 on each of two values

The result is `mean (one 1) (one 0)`, the capability at the root of model A, a rational number. -/
def capA (one : ℚ → ℚ) (mean : ℚ → ℚ → ℚ) : ℚ := mean (one 1) (one 0)

/-- the same for model B.

* `one`, `mean`: the two dependences, as in `capA`

The result is `one (mean 1 0)`, the capability at the root of model B, a rational number. -/
def capB (one : ℚ → ℚ) (mean : ℚ → ℚ → ℚ) : ℚ := one (mean 1 0)

/-- formula (1) in time: the two orders agree -/
example : capA (fun c => c / 2) (fun a b => (a + b) / 2) = 1 / 4 ∧
    capB (fun c => c / 2) (fun a b => (a + b) / 2) = 1 / 4 := by decide +kernel

/-- a dependence that is not affine at the step of duration 1: the two orders disagree -/
example : capA (fun c => c ^ 2 / 2) (fun a b => (a + b) / 2) = 1 / 4 ∧
    capB (fun c => c ^ 2 / 2) (fun a b => (a + b) / 2) = 1 / 8 := by decide +kernel

/-- the coordinates u = C², with the factor 1/4 per unit of time: the two orders agree -/
example : capA (fun u => u / 4) (fun a b => (a + b) / 2) = 1 / 8 ∧
    capB (fun u => u / 4) (fun a b => (a + b) / 2) = 1 / 8 := by decide +kernel

end Commute

/-! ### The levels in time: T of model E, E′, insertion and splitting -/

namespace Levels

/-- 2^(−P) for one human with ξ = 1, ζ = 2 and the capabilities (1, c) of two goals.

* `c`: the capability of the second goal

The result is `1 / (1 + c²)`, a rational number. -/
def expNegP (c : ℚ) : ℚ := 1 / (1 + c ^ 2)

/-- the time-weighted inner sum of T: entries (value of 2^(−ηP), start time, time spent).
In a formula: `∑_{(v, t₀, d) ∈ xs} (∑_{k < d} γ^(t₀ + k)) v`.

* `γ`: the factor per unit of time
* `xs`: the entries, each the value of `2^(−ηP)`, the start time and the time spent

The result is the sum, a rational number. -/
def tSum (γ : ℚ) (xs : List (ℚ × ℕ × ℕ)) : ℚ :=
  (xs.map fun e => ((List.range e.2.2).map fun k => γ ^ (e.2.1 + k)).sum * e.1).sum

/-- the inner sum read per state (every state one index).
In a formula: `∑_i γ^i xs_i`.

* `γ`: the factor per index
* `xs`: the values of `2^(−ηP)`, one per state

The result is the sum, a rational number. -/
def iSum (γ : ℚ) (xs : List ℚ) : ℚ :=
  ((List.range xs.length).zip xs |>.map fun e => γ ^ e.1 * e.2).sum

/-- model E, the play to `y`: `s` (time 0, duration 1), `u` (time 1, duration 0), `y` (time 1),
with the capabilities 1/4, 1/2, 1 of the second goal -/
example : tSum (1 / 2) [(expNegP (1 / 4), 0, 1), (expNegP (1 / 2), 1, 0), (expNegP 1, 1, 1)]
    = 81 / 68 := by decide +kernel

/-- model E, the play to `n` -/
example : tSum (1 / 2) [(expNegP (1 / 4), 0, 1), (expNegP (1 / 2), 1, 0), (expNegP 0, 1, 1)]
    = 49 / 34 := by decide +kernel

/-- model E: the mean over the two plays -/
example : (1 / 2 : ℚ) * (81 / 68) + 1 / 2 * (49 / 34) = 179 / 136 := by decide +kernel

/-- model E read per state: the two plays -/
example : iSum (1 / 2) [expNegP (1 / 4), expNegP (1 / 2), expNegP 1] = 997 / 680 ∧
    iSum (1 / 2) [expNegP (1 / 4), expNegP (1 / 2), expNegP 0] = 541 / 340 := by
  decide +kernel

/-- model E′ (chance first): `s′` (time 0, duration 0), `a` or `b` (time 0, duration 1), `y` or
`n` (time 1); the two plays and their mean -/
example : tSum (1 / 2) [(expNegP (1 / 4), 0, 0), (expNegP (1 / 2), 0, 1), (expNegP 1, 1, 1)]
      = 21 / 20 ∧
    tSum (1 / 2) [(expNegP (1 / 4), 0, 0), (expNegP 0, 0, 1), (expNegP 0, 1, 1)] = 3 / 2 ∧
    (1 / 2 : ℚ) * (21 / 20) + 1 / 2 * (3 / 2) = 51 / 40 := by
  decide +kernel

/-- **insertion (R0)**: a copy of `s` of duration 0 before model E leaves the time-weighted sum
unchanged, and changes the per-state sum -/
example : tSum (1 / 2) [(expNegP (1 / 4), 0, 0), (expNegP (1 / 4), 0, 1),
      (expNegP (1 / 2), 1, 0), (expNegP 1, 1, 1)] = 81 / 68 ∧
    iSum (1 / 2) [expNegP (1 / 4), expNegP (1 / 4), expNegP (1 / 2), expNegP 1]
      = 2277 / 1360 := by
  decide +kernel

/-- the capability `k` units of time into a wait of `n` units before a step of capability `c`,
under formula (1) in time.
In a formula: `γ^(n − k) c`.

* `γ`: the factor per unit of time
* `c`: the capability after the wait
* `n`: the length of the wait, in units of time
* `k`: the time already spent in the wait

The result is the capability, a rational number. -/
def capIn (γ c : ℚ) (n k : ℕ) : ℚ := γ ^ (n - k) * c

/-- **splitting a wait** (waits in ℕ): a wait of 2 from `x` to `y`, read at the start states,
against the split through a copy `x′` at time 1 -/
example : tSum (1 / 2) [(expNegP (1 / 4), 0, 2), (expNegP 1, 2, 1)] = 209 / 136 ∧
    tSum (1 / 2) [(expNegP (1 / 4), 0, 1), (expNegP (1 / 2), 1, 1), (expNegP 1, 2, 1)]
      = 997 / 680 := by
  decide +kernel

/-- **the instant reading** (ruling 62): P is read at every instant, with the time already
waited in the state; the unsplit wait of 2 then has the value of its split -/
example : tSum (1 / 2) [(expNegP (capIn (1 / 2) 1 2 0), 0, 1),
      (expNegP (capIn (1 / 2) 1 2 1), 1, 1), (expNegP 1, 2, 1)] = 997 / 680 := by
  decide +kernel

end Levels

/-! ### Components for the race product -/

/-- the movers of a component: one human and chance.

It has no parameters; the result is a type with two movers. -/
inductive Mv : Type
  /-- the human -/
  | human
  /-- chance -/
  | chance
  deriving DecidableEq, Repr

/-- the actions.

It has no parameters; the result is a type with three actions. -/
inductive Act : Type
  /-- the human's action α -/
  | α
  /-- the human's action β -/
  | β
  /-- chance's one action -/
  | go
  deriving DecidableEq, Repr

/-- the signature of a component with information states `B`.

* `B`: the information states (the states of the component)
* `[DecidableEq B]`: information states can be compared

The result is a signature with the movers and event types `Mv` and the actions `Act`; the human
has the menu `α`, `β`, chance the menu `go`. -/
def sig (B : Type) [DecidableEq B] : GameSig where
  M := Mv
  E := Mv
  B := B
  A := Act
  kind := fun m => match m with
    | .human => Kind.player
    | .chance => Kind.chance
  owner := id
  menu := fun e _ => match e with
    | .human => [.α, .β]
    | .chance => [.go]

/-- the profile of a component in which the human plays `c`.

* `B`: the information states of the component
* `[DecidableEq B]`: information states can be compared
* `c`: the human's action

The result is a profile of `sig B`: the point mass on `c` for the human, on `go` for chance. -/
def pol (B : Type) [DecidableEq B] (c : Act) : Profile (sig B) ℚ := fun e _ => match e with
  | .human => FinDist.pure c
  | .chance => FinDist.pure .go

/-! ### Weak coverage fails for the race product -/

namespace WCPair

/-- component 1: at `s1` (time 0) the human chooses α (to `a1`) or β (to `b1`), at time 1;
then chance leads `a1` to `tH1` and `b1` to `tG1`, at time 2.

It has no parameters; the result is a type with five states. -/
inductive St1 : Type
  /-- the root, at time 0 -/
  | s1
  /-- after α, at time 1 -/
  | a1
  /-- after β, at time 1 -/
  | b1
  /-- the end reached from `b1`, at time 2 -/
  | tG1
  /-- the end reached from `a1`, at time 2 -/
  | tH1
  deriving DecidableEq, Repr

/-- component 2: the same with one more unit of time first (`s2` to `u2`).

It has no parameters; the result is a type with six states. -/
inductive St2 : Type
  /-- the root, at time 0 -/
  | s2
  /-- after the first unit of time, at time 1 -/
  | u2
  /-- after α -/
  | a2
  /-- after β -/
  | b2
  /-- the end reached from `b2` -/
  | tG2
  /-- the end reached from `a2` -/
  | tH2
  deriving DecidableEq, Repr

/-- the times of component 1.

It has no parameters; the result is the time at each state, a function to ℚ. -/
def t1 : St1 → ℚ := fun s => match s with
  | .s1 => 0
  | .a1 => 1
  | .b1 => 1
  | _ => 2

/-- the event times of component 1.

It has no parameters; the result is the event time at each pre-event state, a function to ℚ. -/
def τ1 : St1 → ℚ := fun s => match s with
  | .s1 => 1
  | .a1 => 2
  | .b1 => 2
  | _ => 0

/-- the times of component 2.

It has no parameters; the result is the time at each state, a function to ℚ. -/
def t2 : St2 → ℚ := fun s => match s with
  | .s2 => 0
  | .u2 => 1
  | .a2 => 2
  | .b2 => 2
  | _ => 3

/-- the event times of component 2.

It has no parameters; the result is the event time at each pre-event state, a function to ℚ. -/
def τ2 : St2 → ℚ := fun s => match s with
  | .s2 => 1
  | .u2 => 2
  | .a2 => 3
  | .b2 => 3
  | _ => 0

/-- component 1.

It has no parameters; the result is an event game form on `sig St1` over ℚ. -/
def G1 : EventGameForm (sig St1) St1 ℚ where
  info := fun _ x => x
  pre := fun x => match x with
    | .s1 => FinDist.pure ((Mv.human : (sig St1).E), St1.s1)
    | .a1 => FinDist.pure ((Mv.chance : (sig St1).E), St1.a1)
    | .b1 => FinDist.pure ((Mv.chance : (sig St1).E), St1.b1)
    | _ => FinDist.zero
  land := fun _ y a => match y, a with
    | .s1, .α => FinDist.pure .a1
    | .s1, .β => FinDist.pure .b1
    | .a1, .go => FinDist.pure .tH1
    | .b1, .go => FinDist.pure .tG1
    | _, _ => FinDist.zero
  hold := fun m => WaitLaw.fixed (t1 m.dst - t1 m.src)
  wp := fun _ _ => true
  rank := fun x => match x with
    | .s1 => 2
    | .a1 => 1
    | .b1 => 1
    | _ => 0

/-- component 2.

It has no parameters; the result is an event game form on `sig St2` over ℚ. -/
def G2 : EventGameForm (sig St2) St2 ℚ where
  info := fun _ x => x
  pre := fun x => match x with
    | .s2 => FinDist.pure ((Mv.chance : (sig St2).E), St2.s2)
    | .u2 => FinDist.pure ((Mv.human : (sig St2).E), St2.u2)
    | .a2 => FinDist.pure ((Mv.chance : (sig St2).E), St2.a2)
    | .b2 => FinDist.pure ((Mv.chance : (sig St2).E), St2.b2)
    | _ => FinDist.zero
  land := fun _ y a => match y, a with
    | .s2, .go => FinDist.pure .u2
    | .u2, .α => FinDist.pure .a2
    | .u2, .β => FinDist.pure .b2
    | .a2, .go => FinDist.pure .tH2
    | .b2, .go => FinDist.pure .tG2
    | _, _ => FinDist.zero
  hold := fun m => WaitLaw.fixed (t2 m.dst - t2 m.src)
  wp := fun _ _ => true
  rank := fun x => match x with
    | .s2 => 3
    | .u2 => 2
    | .a2 => 1
    | .b2 => 1
    | _ => 0

/-- the goal G of component 1.

It has no parameters; the result is the indicator of its set of states. -/
def G1g : St1 → Bool := fun x => decide (x = .a1 ∨ x = .tG1)

/-- the goal H of component 1.

It has no parameters; the result is the indicator of its set of states. -/
def H1g : St1 → Bool := fun x => decide (x = .b1 ∨ x = .tH1)

/-- the goal G of component 2.

It has no parameters; the result is the indicator of its set of states. -/
def G2g : St2 → Bool := fun x => decide (x = .a2 ∨ x = .tG2)

/-- the goal H of component 2.

It has no parameters; the result is the indicator of its set of states. -/
def H2g : St2 → Bool := fun x => decide (x = .b2 ∨ x = .tH2)

/-- the factor of a fixed duration: 1/2 per unit of time.

It has no parameters; the result is a function `ℚ → ℚ` (0 outside the durations 0, 1 and 2). -/
def χ : ℚ → ℚ := fun d => if d = 0 then 1 else if d = 1 then 1 / 2 else if d = 2 then 1 / 4
  else 0

/-- **weak coverage of component 1 at its root**: under the believed behaviour α for G the
goal is reached surely, with the capability γ_h = 1/2; under β for H likewise -/
example : G1.gacTable (fun _ => 1) (G1.lift (pol St1 .α)) G1g (fun _ => 0)
      [.s1, .a1, .b1, .tG1, .tH1] .s1 = 1 ∧
    G1.gacTable (G1.weight (WaitLaw.discount 0 χ)) (G1.lift (pol St1 .α)) G1g (fun _ => 0)
      [.s1, .a1, .b1, .tG1, .tH1] .s1 = 1 / 2 ∧
    G1.gacTable (fun _ => 1) (G1.lift (pol St1 .β)) H1g (fun _ => 0)
      [.s1, .a1, .b1, .tG1, .tH1] .s1 = 1 := by
  decide +kernel

/-- **weak coverage of component 2 at its root**, with the capability γ_h² = 1/4 -/
example : G2.gacTable (fun _ => 1) (G2.lift (pol St2 .α)) G2g (fun _ => 0)
      [.s2, .u2, .a2, .b2, .tG2, .tH2] .s2 = 1 ∧
    G2.gacTable (G2.weight (WaitLaw.discount 0 χ)) (G2.lift (pol St2 .α)) G2g (fun _ => 0)
      [.s2, .u2, .a2, .b2, .tG2, .tH2] .s2 = 1 / 4 ∧
    G2.gacTable (fun _ => 1) (G2.lift (pol St2 .β)) H2g (fun _ => 0)
      [.s2, .u2, .a2, .b2, .tG2, .tH2] .s2 = 1 := by
  decide +kernel

/-- the race product.

It has no parameters; the result is the event game form `parA` of the two components along the
identity matching, with their times and event times. -/
def P : EventGameForm (GameSig.par (sig St1) (sig St2) id) (ParState (sig St1) (sig St2) St1 St2)
    ℚ :=
  EventGameForm.parA G1 G2 id id WaitLaw.fixed t1 τ1 t2 τ2

/-- the states of the product reached from the pair of roots, by decreasing rank (at the times 1
and 2 the two events form a joint event).

It has no parameters; the result is a list of states of the product. -/
def states : List (ParState (sig St1) (sig St2) St1 St2) :=
  [(.s1, .s2, .fresh), (.s1, .s2, .jointMid .a1 (.chance, .s2)),
    (.s1, .s2, .jointMid .b1 (.chance, .s2)), (.a1, .u2, .fresh), (.b1, .u2, .fresh),
    (.a1, .u2, .jointMid .tH1 (.human, .u2)), (.b1, .u2, .jointMid .tG1 (.human, .u2)),
    (.tH1, .a2, .fresh), (.tH1, .b2, .fresh), (.tG1, .a2, .fresh), (.tG1, .b2, .fresh),
    (.tH1, .tH2, .fresh), (.tH1, .tG2, .fresh), (.tG1, .tH2, .fresh), (.tG1, .tG2, .fresh)]

example : P.closedB states = true := by decide +kernel

/-- the capability of a pair goal at the pair of roots, under the product of the believed
behaviours `c₁` and `c₂`, as a reach probability.

* `g₁`: the goal of component 1
* `c₁`: the human's believed action in component 1
* `g₂`: the goal of component 2
* `c₂`: the human's believed action in component 2

The result is the reach probability of the pair goal at `(s1, s2, fresh)` (`gacTable` with the
weight 1), a rational number. -/
def pairCap (g₁ : St1 → Bool) (c₁ : Act) (g₂ : St2 → Bool) (c₂ : Act) : ℚ :=
  P.gacTable (fun _ => 1) (P.lift (Profile.par (sig St1) (sig St2) id (pol St1 c₁) (pol St2 c₂)))
    (fun x => g₁ x.1 && g₂ x.2.1) (fun _ => 0) states (.s1, .s2, .fresh)

/-- **no pair goal is ever attained**: the four pair capabilities at the pair of roots are 0, so
weak coverage fails for the product -/
example : pairCap G1g .α G2g .α = 0 ∧ pairCap G1g .α H2g .β = 0 ∧ pairCap H1g .β G2g .α = 0 ∧
    pairCap H1g .β H2g .β = 0 := by
  decide +kernel

end WCPair

/-! ### Under goal persistence, a pending draw breaks weak coverage -/

namespace PendingExample

/-- component 1: at `x` (time 0) chance draws the human's event at `y` or chance's event at `y'`,
each with 1/2, both of duration 1; at `y` the human's α leads to `sα` and β to `sβ`; at `y'`
chance leads to `gG`.  The goal G is {`sα`, `gG`}, the goal H is {`sβ`}; the believed behaviour is
β for G and α for H.  Every goal state is terminal, so both goals are persistent.

It has no parameters; the result is a type with six states. -/
inductive St1 : Type
  /-- the root, at time 0 -/
  | x
  /-- the state of the human's event -/
  | y
  /-- the state of chance's event -/
  | y'
  /-- after the human's α, in the goal G -/
  | sα
  /-- after the human's β, in the goal H -/
  | sβ
  /-- after chance's event, in the goal G -/
  | gG
  deriving DecidableEq, Repr

/-- component 2: an event of duration 0 from `z` to `w`; its goal is {`z`, `w`}.

It has no parameters; the result is a type with three states. -/
inductive St2 : Type
  /-- the root -/
  | z
  /-- the pre-event state of the event from `z` -/
  | q
  /-- the end of the event -/
  | w
  deriving DecidableEq, Repr

/-- the times of component 1.

It has no parameters; the result is the time at each state, a function to ℚ. -/
def t1 : St1 → ℚ := fun s => match s with
  | .sα => 1
  | .sβ => 1
  | .gG => 1
  | _ => 0

/-- the event times of component 1.

It has no parameters; the result is the event time at each pre-event state, a function to ℚ. -/
def τ1 : St1 → ℚ := fun s => match s with
  | .y => 1
  | .y' => 1
  | _ => 0

/-- component 1.

It has no parameters; the result is an event game form on `sig St1` over ℚ. -/
def G1 : EventGameForm (sig St1) St1 ℚ where
  info := fun _ s => s
  pre := fun s => match s with
    | .x => ⟨[(((Mv.human : (sig St1).E), St1.y), 1 / 2), (((Mv.chance : (sig St1).E), St1.y'),
        1 / 2)]⟩
    | _ => FinDist.zero
  land := fun _ p a => match p, a with
    | .y, .α => FinDist.pure .sα
    | .y, .β => FinDist.pure .sβ
    | .y', .go => FinDist.pure .gG
    | _, _ => FinDist.zero
  hold := fun m => WaitLaw.fixed (t1 m.dst - t1 m.src)
  wp := fun _ _ => true
  rank := fun s => match s with
    | .x => 1
    | _ => 0

/-- component 2.

It has no parameters; the result is an event game form on `sig St2` over ℚ. -/
def G2 : EventGameForm (sig St2) St2 ℚ where
  info := fun _ s => s
  pre := fun s => match s with
    | .z => FinDist.pure ((Mv.chance : (sig St2).E), St2.q)
    | _ => FinDist.zero
  land := fun _ y _ => match y with
    | .q => FinDist.pure .w
    | _ => FinDist.zero
  hold := fun _ => WaitLaw.fixed 0
  wp := fun _ _ => true
  rank := fun s => match s with
    | .z => 1
    | _ => 0

/-- the goal G of component 1.

It has no parameters; the result is the indicator of its set of states. -/
def Gg : St1 → Bool := fun s => decide (s = .sα ∨ s = .gG)

/-- the goal H of component 1.

It has no parameters; the result is the indicator of its set of states. -/
def Hg : St1 → Bool := fun s => decide (s = .sβ)

/-- the goal of component 2.

It has no parameters; the result is the indicator of its set of states. -/
def g2 : St2 → Bool := fun s => decide (s = .z ∨ s = .w)

/-- the states of component 1.

It has no parameters; the result is a list of states of component 1. -/
def states1 : List St1 := [.x, .sα, .sβ, .gG]

/-- every goal is kept by every move from the listed states (they are all the states that are
not pre-event states) -/
example : (states1.all fun s => (G1.moves s).all fun m => (!Gg m.src || Gg m.dst) &&
      (!Hg m.src || Hg m.dst)) = true ∧
    ([St2.z, .w].all fun s => (G2.moves s).all fun m => !g2 m.src || g2 m.dst) = true := by
  decide +kernel

/-- **weak coverage of component 1**: at `x` the goal G is reached with probability 1/2 under
its believed behaviour; the other start states lie in a goal -/
example : G1.gacTable (fun _ => 1) (G1.lift (pol St1 .β)) Gg (fun _ => 0) states1 .x = 1 / 2 ∧
    Gg .sα = true ∧ Hg .sβ = true ∧ Gg .gG = true := by
  decide +kernel

/-- the race product.

It has no parameters; the result is the event game form `parA` of the two components along the
identity matching, with their times and event times. -/
def P : EventGameForm (GameSig.par (sig St1) (sig St2) id) (ParState (sig St1) (sig St2) St1 St2)
    ℚ :=
  EventGameForm.parA G1 G2 id id WaitLaw.fixed t1 τ1 (fun _ => 0) fun _ => 0

/-- the states of the product reached from the pair of roots, by decreasing rank.

It has no parameters; the result is a list of states of the product. -/
def states : List (ParState (sig St1) (sig St2) St1 St2) :=
  [(.x, .z, .fresh), (.x, .w, .pend₁ (.human, .y)), (.x, .w, .pend₁ (.chance, .y')),
    (.sα, .w, .fresh), (.sβ, .w, .fresh), (.gG, .w, .fresh)]

example : P.closedB states = true := by decide +kernel

/-- the race at the pair of roots: component 2's event of duration 0 wins, and component 1's
draw is stored; each pending state is reached with probability 1/2 -/
example : (P.pre (.x, .z, .fresh)).points =
      [(.inr .chance, (.x, .q, .in₂ (some (.human, .y)))),
        (.inr .chance, (.x, .q, .in₂ (some (.chance, .y'))))] ∧
    (P.pre (.x, .z, .fresh)).entries.map Prod.snd = [1 / 2, 1 / 2] := by
  decide +kernel

/-- the capability of a pair goal under the product of the believed behaviours.

* `g₁`: the goal of component 1, paired with the goal `g2` of component 2
* `c`: the human's believed action in component 1
* `s`: the state of the product

The result is the reach probability of the pair goal at `s` (`gacTable` with the weight 1), a
rational number. -/
def pairCap (g₁ : St1 → Bool) (c : Act) (s : ParState (sig St1) (sig St2) St1 St2) : ℚ :=
  P.gacTable (fun _ => 1) (P.lift (Profile.par (sig St1) (sig St2) id (pol St1 c) (pol St2 .go)))
    (fun x => g₁ x.1 && g2 x.2.1) (fun _ => 0) states s

/-- **at the pair of roots weak coverage holds; at the start state with the human's event
pending it fails**: both pair goals have the capability 0 there -/
example : pairCap Gg .β (.x, .z, .fresh) = 1 / 2 ∧ pairCap Gg .β (.x, .w, .pend₁ (.human, .y)) = 0 ∧
    pairCap Hg .α (.x, .w, .pend₁ (.human, .y)) = 0 := by
  decide +kernel

end PendingExample

/-! ### A pair of persistent goals that is not persistent in the race product -/

namespace PersistExample

/-- a signature with chance alone.

It has no parameters; the result is a signature whose one mover is chance. -/
def sigC : GameSig where
  M := Unit
  E := Unit
  B := Unit
  A := Unit
  kind := fun _ => Kind.chance
  owner := id
  menu := fun _ _ => [()]

/-- component 1: from `old` a sub-move to `y1`, then the end of the event at `x1` (time 1).

It has no parameters; the result is a type with three states. -/
inductive St1 : Type
  /-- the root, at time 0 -/
  | old
  /-- after the sub-move -/
  | y1
  /-- the end of the event, at time 1 -/
  | x1
  deriving DecidableEq, Repr

/-- component 2: one event from `z` to `w` (time 1).

It has no parameters; the result is a type with two states. -/
inductive St2 : Type
  /-- the root, at time 0 -/
  | z
  /-- the end of the event, at time 1 -/
  | w
  deriving DecidableEq, Repr

/-- the times of component 1.

It has no parameters; the result is the time at each state, a function to ℚ. -/
def t1 : St1 → ℚ := fun s => match s with
  | .x1 => 1
  | _ => 0

/-- the event times of component 1.

It has no parameters; the result is the event time at each pre-event state, a function to ℚ. -/
def τ1 : St1 → ℚ := fun s => match s with
  | .old => 1
  | .y1 => 1
  | _ => 0

/-- the times of component 2.

It has no parameters; the result is the time at each state, a function to ℚ. -/
def t2 : St2 → ℚ := fun s => match s with
  | .w => 1
  | _ => 0

/-- the event times of component 2.

It has no parameters; the result is the event time at each pre-event state, a function to ℚ. -/
def τ2 : St2 → ℚ := fun s => match s with
  | .z => 1
  | _ => 0

/-- component 1: the draw at `old` is a sub-move, the draw at `y1` ends the event.

It has no parameters; the result is an event game form on `sigC` over ℚ. -/
def G1 : EventGameForm sigC St1 ℚ where
  info := fun _ _ => ()
  pre := fun s => match s with
    | .old => FinDist.pure ((), St1.old)
    | .y1 => FinDist.pure ((), St1.y1)
    | _ => FinDist.zero
  land := fun _ y _ => match y with
    | .old => FinDist.pure .y1
    | .y1 => FinDist.pure .x1
    | _ => FinDist.zero
  hold := fun m => if m.y = .old then WaitLaw.none else WaitLaw.fixed (t1 m.dst - t1 m.src)
  wp := fun _ y => decide (y ≠ .old)
  rank := fun s => match s with
    | .old => 2
    | .y1 => 1
    | _ => 0

/-- component 2.

It has no parameters; the result is an event game form on `sigC` over ℚ. -/
def G2 : EventGameForm sigC St2 ℚ where
  info := fun _ _ => ()
  pre := fun s => match s with
    | .z => FinDist.pure ((), St2.z)
    | _ => FinDist.zero
  land := fun _ y _ => match y with
    | .z => FinDist.pure .w
    | _ => FinDist.zero
  hold := fun m => WaitLaw.fixed (t2 m.dst - t2 m.src)
  wp := fun _ _ => true
  rank := fun s => match s with
    | .z => 1
    | _ => 0

/-- the goal of component 1: {`y1`, `x1`}.

It has no parameters; the result is the indicator of its set of states. -/
def g1 : St1 → Bool := fun s => decide (s ≠ .old)

/-- the goal of component 2: every state.

It has no parameters; the result is the indicator of its set of states. -/
def g2 : St2 → Bool := fun _ => true

/-- both goals are persistent (every move of a component, from any state, is listed) -/
example : ([St1.old, .y1, .x1].all fun s => (G1.moves s).all fun m => !g1 m.src || g1 m.dst)
      = true ∧
    ([St2.z, .w].all fun s => (G2.moves s).all fun m => !g2 m.src || g2 m.dst) = true := by
  decide +kernel

/-- the goal of component 1 is persistent: no move lands at `old`.

It has no parameters; the result is `G1.Persistent g1`. -/
theorem g1_persistent : G1.Persistent g1 := by
  rintro ⟨s, ⟨⟩, y, ⟨⟩, d⟩ ⟨-, -, hl⟩ -
  revert hl
  cases s <;> cases y <;> cases d <;> decide +kernel

/-- the goal of component 2 is persistent.

It has no parameters; the result is `G2.Persistent g2`. -/
theorem g2_persistent : G2.Persistent g2 := fun _ _ _ => rfl

/-- the race product.

It has no parameters; the result is the event game form `parA` of the two components along the
identity matching, with their times and event times. -/
def P : EventGameForm (GameSig.par sigC sigC id) (ParState sigC sigC St1 St2) ℚ :=
  EventGameForm.parA G1 G2 id id WaitLaw.fixed t1 τ1 t2 τ2

/-- the pair goal.

It has no parameters; the result is the indicator `x ↦ g1 x.1 && g2 x.2.1` on the states of the
product. -/
def pair : ParState sigC sigC St1 St2 → Bool := fun x => g1 x.1 && g2 x.2.1

/-- the move that ends component 1's part of the joint event at time 1: from a state in the pair
goal (component 1 at `y1`) to the state that shows component 1 at `old`.

It has no parameters; the result is a move of the product. -/
def m : Move (GameSig.par sigC sigC id) (ParState sigC sigC St1 St2) :=
  ⟨(.y1, .z, .joint₁ .old ((), .z)), .inl (), (.y1, .z, .joint₁ .old ((), .z)), .inl (),
    (.old, .z, .jointMid .x1 ((), .z))⟩

/-- the joint event starts at the pair of roots, and its first move leads to the source of `m` -/
example : (P.pre (.old, .z, .fresh)).points = [(.inl (), (.old, .z, .joint₁ .old ((), .z)))] ∧
    (P.land (.inl ()) (.old, .z, .joint₁ .old ((), .z)) (.inl ())).points
      = [(.y1, .z, .joint₁ .old ((), .z))] := by
  decide +kernel

/-- **the pair of persistent goals is not persistent in the product**.

It has no parameters; the result is `¬ P.Persistent pair`. -/
theorem not_persistent : ¬ P.Persistent pair := by
  intro hp
  have h := hp m (by decide +kernel) (by decide +kernel)
  revert h
  decide +kernel

end PersistExample

end TickExample

end SafeAgents
