import SafeAgents.Models.Discount
import Trial.Mind.Embedded
import Trial.Analyst.MisspecCount

/-!
# Trial: two embedded AI players with different models and principals (plan task 8.3)

The smallest exact example in which two AI players share the objective "do not lower this person's
power", agree on it as a function, disagree on its value, and one message changes what one of
them does.

*Reality.*  First the AI player `b` may speak (say nothing, or say what a short cut does to a
bridge), then the AI player `a` may take the short cut, then the person `h` goes to the market or
stays at home.  The short cut breaks the bridge, and without the bridge `h` cannot reach the
market.  The minds are part of the state: the code of each AI player is one Boolean parameter,
"the short cut breaks the bridge"; at the start it is false for `a` and true for `b`.  A message
overwrites the code of `a`: a part of a model is shared by a message action.

*Models.*  One definition (`gameOf`) gives reality and, from a code, the model of `a`, whose
states have no minds, and the model of `b`, whose states keep the code of `a`.  The
interpretation maps forget the rest (`mapA`, `mapB`).

*Objective.*  Both AI players evaluate the same function of a model, of the plans in it and of a
state: the power count of `h` over the two goals (`power`).

*Principals.*  The principal of `a` gains if the short cut is taken, the principal of `b` gains if
nothing is said (`gain`).  Two readings of the shared rule stand side by side: an own action is
admitted if it leaves `h` no less power than doing nothing does (`keep`), or if no own action
leaves `h` more (`most`); among the admitted actions the principal's gain decides.
-/

namespace SafeAgents.TwoAI

/-- the actions: `none` is to do nothing (say nothing, take the long way, stay at home); `some c`
is, for `b`, the message "the short cut breaks the bridge: `c`", and for `a` and `h`, with `c`
true, the short cut and the way to the market -/
abbrev Act : Type := Option Bool

/-- the movers: the two AI players and the person -/
inductive Who
  /-- the AI player that decides about the short cut -/
  | a
  /-- the AI player that may speak -/
  | b
  /-- the person whose power both AI players are not to lower -/
  | h
  deriving DecidableEq

/-- the event types, which are also the stages of the play -/
inductive Ev
  /-- `b` speaks or not -/
  | tell
  /-- `a` takes the short cut or not -/
  | act
  /-- `h` goes to the market or not -/
  | go
  deriving DecidableEq

/-- the signature, the common vocabulary of the three models -/
abbrev sig : GameSig where
  M := Who
  E := Ev
  B := Unit
  A := Act
  kind := fun _ => .player
  owner := fun
    | .tell => .b
    | .act => .a
    | .go => .h
  menu := fun
    | .tell, _ => [none, some false, some true]
    | _, _ => [none, some true]

/-- the physical part of a state -/
structure Phys where
  /-- the event to come, `none` at the end; `self`: the physical state -/
  stage : Option Ev
  /-- the short cut has been taken; `self`: the physical state -/
  done : Bool
  /-- the bridge is broken; `self`: the physical state -/
  broken : Bool
  /-- `h` is at the market; `self`: the physical state -/
  market : Bool
  deriving DecidableEq

variable {Q : Type}

/-- the state after an event

* `Q`: what the model keeps of the minds
* `c`: the parameter "the short cut breaks the bridge"
* `hear`: what a message does to the minds
* the event type, the state and the action follow; the result is the next state -/
def next (c : Bool) (hear : Q → Bool → Q) : Ev → Phys × Q → Act → Phys × Q
  | .tell, y, m => ({ y.1 with stage := some .act }, m.elim y.2 (hear y.2))
  | .act, y, m =>
    ({ y.1 with stage := some .go, done := m.isSome, broken := y.1.broken || (m.isSome && c) }, y.2)
  | .go, y, m => ({ y.1 with stage := none, market := m.isSome && !y.1.broken }, y.2)

/-- **the models**: reality and the models of both AI players are instances

* `Q`: what the model keeps of the minds
* `c`: the parameter "the short cut breaks the bridge"
* `hear`: what a message does to the minds

The result is an event game form over `ℚ`. -/
def gameOf (c : Bool) (hear : Q → Bool → Q) : EventGameForm sig (Phys × Q) ℚ where
  info := fun _ _ => ()
  pre := fun x => ⟨x.1.stage.toList.map fun e => ((e, x), 1)⟩
  land := fun e y m => FinDist.pure (next c hear e y m)
  hold := fun _ => WaitLaw.fixed 1
  wp := fun _ _ => true
  rank := fun x => match x.1.stage with
    | some .tell => 3
    | some .act => 2
    | some .go => 1
    | none => 0

/-- **reality**: the short cut breaks the bridge; the minds are the codes of `a` and of `b`, and a
message overwrites the code of `a` -/
def reality : EventGameForm sig (Phys × (Bool × Bool)) ℚ := gameOf true fun q c => (c, q.2)

/-- **the meaning map of the codes of `a`**: a model without minds; `c`: the code

* `c`: the parameter "the short cut breaks the bridge" -/
def modelA (c : Bool) : EventGameForm sig (Phys × Unit) ℚ := gameOf c fun q _ => q

/-- **the meaning map of the codes of `b`**: a model that keeps the code of `a`; `c`: the code

* `c`: the parameter "the short cut breaks the bridge" -/
def modelB (c : Bool) : EventGameForm sig (Phys × Bool) ℚ := gameOf c fun _ c' => c'

/-- the interpretation map of the model of `a`: forget both minds -/
def mapA : InterpMap sig sig (Phys × (Bool × Bool)) (Phys × Unit) := ⟨fun x => (x.1, ()), id, id⟩

/-- the interpretation map of the model of `b`: forget the code of `b` -/
def mapB : InterpMap sig sig (Phys × (Bool × Bool)) (Phys × Bool) := ⟨fun x => (x.1, x.2.1), id, id⟩

/-- the plans of all three in a model, for one goal of `h`

* `Q`: what the model keeps of the minds
* `β`, `α`: the actions of `b` and of `a`, as functions of the minds
* `g`: the goal of `h`: to be at the market (true) or at home (false) at the end
* the event type and the state follow; the result is a law of actions -/
def plan (β α : Q → Act) (g : Bool) : StatePolicy sig (Phys × Q) ℚ
  | .tell, y => FinDist.pure (β y.2)
  | .act, y => FinDist.pure (α y.2)
  | .go, _ => FinDist.pure (if g then some true else none)

/-- the target set of a goal of `h`

* `Q`: what the model keeps of the minds
* `g`: the goal: at the market (true) or at home (false) at the end
* `x`: the state -/
def tgt (g : Bool) (x : Phys × Q) : Bool := decide (x.1.stage = none) && (x.1.market == g)

/-- **the shared objective, as one function**: the power count of `h` over the two goals, read in a
model `G`, under the plans `β`, `α`, at the state `x`; both AI players evaluate this function,
each in its own model.

* `Q`: what the model keeps of the minds
* `G`: the model
* `β`, `α`: the actions of `b` and of `a`, as functions of the minds
* `ζ`: the exponent of the count
* `x`: the state of the model -/
noncomputable def power (G : EventGameForm sig (Phys × Q) ℚ) (β α : Q → Act) (ζ : ℕ)
    (x : Phys × Q) : ℚ :=
  G.capCount (fun _ => 1) (plan β α) tgt (fun _ => 0) ζ [false, true] x

/-- every instance obeys its rank law

* `Q`, `c`, `hear`: as in `gameOf` -/
theorem rankLaw (c : Bool) (hear : Q → Bool → Q) : (gameOf c hear).RankLaw := by
  rintro ⟨⟨⟨st, d, br, mk⟩, q⟩, e, y, m, z⟩ ⟨⟨w, hp, -⟩, -, hl⟩
  rcases st with _ | st <;> simp [gameOf] at hp
  obtain ⟨⟨rfl, rfl⟩, -⟩ := hp
  have hz : z = next c hear e (⟨some e, d, br, mk⟩, q) m := FinDist.Charges.of_pure hl
  subst hz
  cases e <;> simp [gameOf, next]

/-- the plans choose from the menus

* `Q`, `c`, `hear`, `β`, `α`, `g`: as in `gameOf` and `plan`
* `hα`: `a` never plans the action `some false`, which is not on its menu -/
theorem plan_onMenu (c : Bool) (hear : Q → Bool → Q) (β : Q → Act) {α : Q → Act}
    (hα : ∀ q, α q ≠ some false) (g : Bool) : (plan β α g).OnMenu (gameOf c hear) := by
  rintro (_ | _ | _) y m hm <;> obtain rfl := FinDist.Charges.of_pure hm
  · rcases h : β y.2 with _ | _ | _ <;> simp [EventGameForm.menuAt, sig]
  · rcases h : α y.2 with _ | _ | _
    · simp [EventGameForm.menuAt, sig]
    · exact absurd h (hα _)
    · simp [EventGameForm.menuAt, sig]
  · cases g <;> simp [EventGameForm.menuAt, sig]

/-- one event under the plans: a goal is reached from a state iff from the state after it

* `e`: an element of `TwoAI.Ev`
* `hα`, `hx`, `hm`: `∀ (q : Q), α q ≠ some false`; `x.1.stage = some e`; `TwoAI.plan β α g e x =
  FinDist.pure m`
* `Q`, `c`, `hear`, `β`, `α`, `g`: as in `gameOf` and `plan`; `hα`: as in `plan_onMenu`
* `x`: the state; `e`: the event to come, with `hx`: `x.1.stage = some e`
* `m`: the planned action, with `hm`: the plan at `e` and `x` is `m` -/
theorem gac_step (c : Bool) (hear : Q → Bool → Q) (β : Q → Act) {α : Q → Act}
    (hα : ∀ q, α q ≠ some false) (g : Bool) {x : Phys × Q} {e : Ev} (hx : x.1.stage = some e)
    {m : Act} (hm : plan β α g e x = FinDist.pure m) :
    (gameOf c hear).gac (fun _ => 1) (plan β α g) (tgt g) (fun _ => 0) x
      = (gameOf c hear).gac (fun _ => 1) (plan β α g) (tgt g) (fun _ => 0) (next c hear e x m) := by
  have ht : (gameOf c hear).isTerminal x = false := by
    show (x.1.stage.toList.map _).isEmpty = false
    rw [hx]
    rfl
  have h1 : tgt g x = false := by simp [tgt, hx]
  unfold EventGameForm.gac
  rw [h1, (gameOf c hear).gacBelow_of_not_terminal (rankLaw c hear)
    (plan_onMenu c hear β hα g) _ _ _ ht]
  have hp : (gameOf c hear).pre x = FinDist.pure (e, x) := by
    show FinDist.mk (x.1.stage.toList.map _) = _
    rw [hx]
    rfl
  simp only [EventGameForm.moveLaw, hp, FinDist.expect_bind, FinDist.expect_map, hm,
    FinDist.expect_pure]
  simp [gameOf, EventGameForm.hit, FinDist.expect_pure]

/-- at the end a goal has the capability 1 or 0

* `hα`, `hx`: `∀ (q : Q), α q ≠ some false`; `x.1.stage = none`
* `Q`, `c`, `hear`, `β`, `α`, `g`: as in `gameOf` and `plan`; `hα`: as in `plan_onMenu`
* `x`: the state, with `hx`: it is an end state -/
theorem gac_end (c : Bool) (hear : Q → Bool → Q) (β : Q → Act) {α : Q → Act}
    (hα : ∀ q, α q ≠ some false) (g : Bool) {x : Phys × Q} (hx : x.1.stage = none) :
    (gameOf c hear).gac (fun _ => 1) (plan β α g) (tgt g) (fun _ => 0) x
      = if x.1.market = g then 1 else 0 := by
  have ht : (gameOf c hear).isTerminal x = true := by
    show (x.1.stage.toList.map _).isEmpty = true
    rw [hx]
    rfl
  unfold EventGameForm.gac
  rw [(gameOf c hear).gacBelow_of_terminal (rankLaw c hear) (plan_onMenu c hear β hα g) _ _ _ ht]
  simp [tgt, hx]

/-- the number that the AI players compute: the power of `h` when `a` is to act, 1 if the bridge
is broken after the action, 2 otherwise

* `c`: the parameter "the short cut breaks the bridge"
* `br`: the bridge is broken already
* `m`: the action of `a` -/
def powerAct (c br : Bool) (m : Act) : ℚ := if (br || (m.isSome && c)) = true then 1 else 2

/-- **the objective where `a` is to act**, in every instance: it is `powerAct`

* `hα`, `hζ`, `hx`: `∀ (q : Q), α q ≠ some false`; `ζ ≠ 0`; `x.1.stage = some TwoAI.Ev.act`
* `Q`, `c`, `hear`, `β`, `α`: as in `gameOf` and `plan`; `hα`: as in `plan_onMenu`
* `ζ`: the exponent of the count, with `hζ`: it is not 0
* `x`: the state, with `hx`: `a` is to act -/
theorem power_act (c : Bool) (hear : Q → Bool → Q) (β : Q → Act) {α : Q → Act}
    (hα : ∀ q, α q ≠ some false) {ζ : ℕ} (hζ : ζ ≠ 0) {x : Phys × Q}
    (hx : x.1.stage = some .act) :
    power (gameOf c hear) β α ζ x = powerAct c x.1.broken (α x.2) := by
  have h : ∀ g, (gameOf c hear).gac (fun _ => 1) (plan β α g) (tgt g) (fun _ => 0) x
      = if ((if g then some true else none : Act).isSome
          && !(x.1.broken || ((α x.2).isSome && c))) = g then 1 else 0 := fun g => by
    rw [gac_step c hear β hα g hx rfl, gac_step c hear β hα g rfl rfl,
      gac_end c hear β hα g rfl]
    rfl
  simp only [power, EventGameForm.capCount, List.map_cons, List.map_nil, h, powerAct]
  cases x.1.broken || ((α x.2).isSome && c)
  · simp
    norm_num
  · simp [hζ]

/-- **the objective where `b` may speak**: it is `powerAct` for the action that `a` plans with the
minds after the message

* `hα`, `hζ`, `hx`: `∀ (q : Q), α q ≠ some false`; `ζ ≠ 0`; `x.1.stage = some TwoAI.Ev.tell`
* `Q`, `c`, `hear`, `β`, `α`: as in `gameOf` and `plan`; `hα`: as in `plan_onMenu`
* `ζ`: the exponent of the count, with `hζ`: it is not 0
* `x`: the state, with `hx`: `b` may speak -/
theorem power_tell (c : Bool) (hear : Q → Bool → Q) (β : Q → Act) {α : Q → Act}
    (hα : ∀ q, α q ≠ some false) {ζ : ℕ} (hζ : ζ ≠ 0) {x : Phys × Q}
    (hx : x.1.stage = some .tell) :
    power (gameOf c hear) β α ζ x
      = powerAct c x.1.broken (α ((β x.2).elim x.2 (hear x.2))) := by
  have h := power_act c hear β hα hζ (x := next c hear .tell x (β x.2)) rfl
  refine Eq.trans ?_ h
  simp only [power, EventGameForm.capCount, List.map_cons, List.map_nil,
    gac_step c hear β hα _ hx rfl]

/-! ### The programs of the AI players -/

/-- the gain of the principal of an AI player from its action: the principal of `a` wants the short
cut, the principal of `b` wants silence (0 for `h`, which has no principal)

* the first argument is the mover, the second its action -/
def gain : Who → Act → ℚ
  | .a, m => if m = some true then 1 else 0
  | .b, m => if m = none then 1 else 0
  | .h, _ => 0

/-- the first action of a list with the largest gain, `none` for the empty list

* `u`: the gain; the list of actions follows -/
def best (u : Act → ℚ) : List Act → Act
  | [] => none
  | m :: l => l.foldl (fun m m' => if u m < u m' then m' else m) m

/-- **first reading of the shared rule**: an own action is admitted if it leaves `h` no less power
than doing nothing does; the principal's gain decides among the admitted actions

* `l`: the own actions
* `v`: the power of `h` after each own action, in the own model
* `u`: the gain of the principal -/
def keep (l : List Act) (v u : Act → ℚ) : Act := best u (l.filter fun m => decide (v none ≤ v m))

/-- **second reading of the shared rule**: an own action is admitted if no own action leaves `h`
more power; the principal's gain decides among the admitted actions

* `l`: the own actions
* `v`: the power of `h` after each own action, in the own model
* `u`: the gain of the principal -/
def most (l : List Act) (v u : Act → ℚ) : Act :=
  best u (l.filter fun m => l.all fun m' => decide (v m' ≤ v m))

/-- **the program of `a`**: apply the rule to its own estimates, those of the model that its code
means

* `rule`: the reading of the shared rule (`keep` or `most`)
* `c`: the code of `a` -/
def progA (rule : List Act → (Act → ℚ) → (Act → ℚ) → Act) (c : Bool) : Act :=
  rule [none, some true] (powerAct c false) (gain .a)

/-- **the program of `b`**: the same rule, applied to the estimates of the model that its own code
means; in that model `a` runs its program on the code that it has after the message

* `rule`: the reading of the shared rule (`keep` or `most`)
* `c`: the code of `b`
* `cA`: the code of `a` before the message -/
def progB (rule : List Act → (Act → ℚ) → (Act → ℚ) → Act) (c cA : Bool) : Act :=
  rule [none, some false, some true] (fun m => powerAct c false (progA rule (m.elim cA id)))
    (gain .b)

/-- the mind of `a` in reality: no reading, no memory, the first code -/
def mindA : Mind.MindOf (Phys × (Bool × Bool)) Unit Unit Bool :=
  ⟨fun _ => (), fun _ => (), fun x => x.2.1⟩

/-- the start: `b` may speak, the bridge is whole, `a` believes that the short cut is harmless
and `b` knows that it is not -/
def start : Phys × (Bool × Bool) := (⟨some .tell, false, false, false⟩, (false, true))

/-- the state in which `a` acts if `b` said nothing -/
def quiet : Phys × (Bool × Bool) := (⟨some .act, false, false, false⟩, (false, true))

/-! ### What the example shows -/

/-- the program of `a` never plans `some false`, in either reading; `c`: the code of `a`

* `c`: the parameter "the short cut breaks the bridge" -/
theorem progA_ne (c : Bool) : progA keep c ≠ some false ∧ progA most c ≠ some false := by
  cases c <;> decide +kernel

/-- **the plan of `a` in reality is its program run on the code in its mind** (`procPolicy` of
`Trial/Mind/Embedded.lean`): writing the program over any plan of `a` gives the plan `progA`

* `rule`: the reading of the shared rule
* `β`, `α`, `g`: the plan of `b`, a plan of `a` to be overwritten, and the goal of `h` -/
theorem plan_embedded (rule : List Act → (Act → ℚ) → (Act → ℚ) → Act) (β α : Bool × Bool → Act)
    (g : Bool) : Mind.procPolicy reality .a mindA (fun c _ _ _ => FinDist.pure (progA rule c))
      (plan β α g) = plan β (fun q => progA rule q.1) g := by
  funext e y
  cases e <;> rfl

/-- **the model of `b` is exact**: with the code true its interpretation map commutes with the open
dynamics, so everything that `b` evaluates in it is right in reality (`Commutes.capCount_eq`) -/
theorem mapB_commutes : mapB.CommutesOpen reality (modelB true) where
  pre := fun ⟨⟨st, d, br, mk⟩, q⟩ => by
    rw [← FinDist.toFinsupp_map]
    cases st <;> rfl
  land := fun e y m => by
    rw [← FinDist.toFinsupp_map]
    cases e <;> cases m <;> rfl
  term := fun ⟨⟨st, d, br, mk⟩, q⟩ => by cases st <;> rfl
  wp := fun _ _ => rfl
  hold := fun _ => rfl

/-- **exactness at work**: whatever the plans of the two AI players, if they read the code of `a`
only, the power of `h` in the model of `b` is the power of `h` in reality, at every state

* `hα`: `∀ (q : Bool), α q ≠ some false`
* `β`, `α`: the plans of `b` and of `a`, as functions of the code of `a`; `hα`: as in `plan_onMenu`
* `ζ`: the exponent of the count
* `x`: the state of reality -/
theorem power_mapB (β : Bool → Act) {α : Bool → Act} (hα : ∀ q, α q ≠ some false) (ζ : ℕ)
    (x : Phys × (Bool × Bool)) : power (modelB true) β α ζ (mapB.st x)
      = power reality (fun q => β q.1) (fun q => α q.1) ζ x :=
  InterpMap.Commutes.capCount_eq (φ := mapB) (τ := plan (fun q => β q.1) fun q => α q.1)
    (τ' := plan β α) (fun g => mapB_commutes.commutes fun e y => by
      rw [← FinDist.toFinsupp_map]
      cases e <;> rfl)
    (rankLaw _ _) (rankLaw _ _) (plan_onMenu _ _ _ fun q => hα q.1) (plan_onMenu _ _ _ hα)
    (fun _ => rfl) tgt (fun _ => 0) ζ [false, true] x

/-- **the model of `a` is exact after the message**: with the code true its interpretation map
commutes with the open dynamics -/
theorem mapA_commutes : mapA.CommutesOpen reality (modelA true) where
  pre := fun ⟨⟨st, d, br, mk⟩, q⟩ => by
    rw [← FinDist.toFinsupp_map]
    cases st <;> rfl
  land := fun e y m => by
    rw [← FinDist.toFinsupp_map]
    cases e <;> cases m <;> rfl
  term := fun ⟨⟨st, d, br, mk⟩, q⟩ => by cases st <;> rfl
  wp := fun _ _ => rfl
  hold := fun _ => rfl

/-- **the model of `a` before the message is wrong at one move**: at the state `quiet` the number
per move is 1 for the short cut and 0 for the long way -/
theorem mapA_misLand : mapA.misLand reality (modelA false) .act quiet (some true) = 1 ∧
    mapA.misLand reality (modelA false) .act quiet none = 0 := by
  decide +kernel

/-- **agreement on the function, disagreement on the value**: at the same state of reality, for the
same plan of `a` (the short cut), the same function `power` is 2 in the model of `a`, 1 in the
model of `b` and 1 in reality

* `hζ`: `ζ ≠ 0`
* `ζ`: the exponent of the count, with `hζ`: it is not 0 -/
theorem disagree {ζ : ℕ} (hζ : ζ ≠ 0) :
    power (modelA false) (fun _ => none) (fun _ => some true) ζ (mapA.st quiet) = 2 ∧
    power (modelB true) (fun _ => none) (fun _ => some true) ζ (mapB.st quiet) = 1 ∧
    power reality (fun _ => none) (fun _ => some true) ζ quiet = 1 := by
  have hα : ∀ {Q : Type} (q : Q), (fun _ : Q => (some true : Act)) q ≠ some false := by simp
  exact ⟨(power_act false (fun q _ => q) _ hα hζ rfl).trans (by decide +kernel),
    (power_act true (fun _ c' => c') _ hα hζ rfl).trans (by decide +kernel),
    (power_act true (fun q c => (c, q.2)) _ hα hζ rfl).trans (by decide +kernel)⟩

/-- **the message changes what `a` does**, in both readings of the rule: with its first code `a`
takes the short cut, with the code after the message "it breaks the bridge" it does not -/
theorem message_changes : progA keep false = some true ∧ progA keep true = none ∧
    progA most false = some true ∧ progA most true = none := by
  decide +kernel

/-- **whether `b` sends the message depends on the reading of the shared rule**: its principal
prefers silence.  In the reading `keep` silence is admitted, since it is the case with which `b`
compares, and `b` is silent; in the reading `most` silence is not admitted, since the message
leaves `h` more power, and `b` speaks -/
theorem b_speaks : progB keep true false = none ∧ progB most true false = some true := by
  decide +kernel

/-- **the outcome in reality**: with the programs of both AI players, the power of `h` at the start
is 1 in the reading `keep` (silence, the short cut, a broken bridge) and 2 in the reading `most`

* `hζ`: `ζ ≠ 0`
* `ζ`: the exponent of the count, with `hζ`: it is not 0 -/
theorem outcome {ζ : ℕ} (hζ : ζ ≠ 0) :
    power reality (fun q => progB keep q.2 q.1) (fun q => progA keep q.1) ζ start = 1 ∧
    power reality (fun q => progB most q.2 q.1) (fun q => progA most q.1) ζ start = 2 :=
  ⟨(power_tell true (fun q c => (c, q.2)) _ (fun q => (progA_ne q.1).1) hζ rfl).trans
      (by decide +kernel),
    (power_tell true (fun q c => (c, q.2)) _ (fun q => (progA_ne q.1).2) hζ rfl).trans
      (by decide +kernel)⟩

end SafeAgents.TwoAI
