import SafeAgents.Models.Domains.Parallel.TickProduct
import SafeAgents.Models.Domains.TickModel
import SafeAgents.Power.Axioms.Common
import SafeAgents.Power.Axioms.Domains
import SafeAgents.Power.Axioms.Objects

/-!
# The readings of the axioms on the Tick domain

The readings are predicates on the general objects (`GACObject`, `IPObject`, `PPObject`, `TPObject`,
`LPObject`) over the situations of the Tick domain (`TickSit`): a model with the witnesses of
`IsTick`, and the robot's profile, which is the robot's planned policy (ruling 63; the other bases
are in `SafeAgents/Power/Axioms/Bases.lean`). A situation is admissible (`TickSit.Adm`) if the
clauses of `IsTick` hold, the profile is a policy and weak coverage holds under it. The discount
rule is the object's own (ruling 57). The claims and the statements not yet proved are trial
statements.

Moved from `Trial/Power/TickReadings.lean` in Phase A, step 1 (`notes/phase-a-move.md`), with names,
statements, proofs and documentation comments unchanged. Specification: `notes/tick-domain.md`,
Sections 1.4, 3 and 4, with rulings 56, 59, 62 and 63.
-/

namespace SafeAgents

/-! ### The situations of the Tick domain -/

/-- **a situation of the Tick domain**: a world model and a record of listed state-set goals,
with the witnesses of `IsTick` (the robot, the counted humans, the start states, the time and the
event times), and the robot's profile, its planned policy (ruling 63).  Mathematically a pair of
a model of the Tick domain, given with its witnesses, and a profile; it is admissible (`Adm`)
when the witnesses satisfy `IsTick` and the profile is a policy with weak coverage.

* `K`: the scalars, the type of the weights of the laws and of the values

The result is the type of such situations; its fields are below. -/
structure TickSit (K : Type) where
  /-- the signature: the movers, event types, information states and actions -/
  S : GameSig
  /-- the states -/
  X : Type
  /-- the goal labels -/
  Γ : Type
  /-- states can be compared (the race product needs it) -/
  decX : DecidableEq X
  /-- the world model -/
  W : WorldModel S X K
  /-- the record of the humans: their listed state-set goals (labels `Γ`) and believed
  behaviour -/
  H : HumanModel S (GoalSet Γ Γ X K) Γ X K
  /-- the robot -/
  r : S.M
  /-- the counted humans -/
  humans : List S.M
  /-- the start states, as a test on the states -/
  start : X → Bool
  /-- the time in the state, an integer -/
  t : X → ℤ
  /-- the event times, the time of the event pending at each pre-event state -/
  τ : X → ℤ
  /-- the robot's planned profile -/
  π : Profile S K

attribute [instance] TickSit.decX

/-- the set of states of a reach goal; a goal of another kind has none.

* `X`: the states (implicit)

The result maps a goal meaning to its set of target states, as a test `X → Bool`. -/
def Meaning.reachTarget {X : Type} : Meaning X → X → Bool
  | .reach t => t
  | .waypoints _ => fun _ => false

namespace EventGameForm

variable {S : GameSig} {X K D : Type}

/-- **the start states along a history** from `x`: `x` and the landing states of the moves that
end an event.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the waiting laws (implicit)
* `G`: the event game form
* `x`: the state the history starts from
* `hist`: the history, a list of moves

The result is the list of the start states visited, `x` first. -/
def startSeq (G : EventGameForm S X K D) (x : X) (hist : List (Move S X)) : List X :=
  x :: (hist.filter fun m => G.wp m.e m.y).map Move.dst

/-- **the hitting time** of a target along a history from `x`: the time, counted from that of
`x`, of the first start state in the target; `none` if there is none.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the waiting laws (implicit)
* `G`: the event game form
* `t`: the time at the states
* `g`: the target, a set of states
* `x`: the state the history starts from
* `hist`: the history

The result is `some (t y − t x)` for the first start state `y` in `g`, or `none`. -/
def hitTime (G : EventGameForm S X K D) (t : X → ℤ) (g : X → Bool) (x : X)
    (hist : List (Move S X)) : Option ℤ :=
  ((G.startSeq x hist).find? g).map fun y => t y - t x

end EventGameForm

namespace TickSit

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- **an admissible situation, with weak coverage at the states `wc`**: the clauses of the Tick
domain, a profile that is a policy, and weak coverage under it at the states `wc`.

* `K`, `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars, an ordered field
  (implicit)
* `σ`: the situation
* `wc`: the states at which weak coverage is asked

The result is the proposition that `σ` is admissible with weak coverage at `wc`. -/
def AdmAt (σ : TickSit K) (wc : σ.X → Bool) : Prop :=
  IsTick σ.W σ.H σ.r σ.humans σ.start σ.t σ.τ ∧ σ.π.IsPolicy ∧
    WeakCoverage σ.W σ.H σ.π σ.humans wc

/-- **an admissible situation**: the clauses of the Tick domain, a profile that is a policy, and
weak coverage under it at the start states (`AdmAt` at `σ.start`).

* `K`, `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars, an ordered field
  (implicit)
* `σ`: the situation

The result is the proposition that `σ` is admissible. -/
def Adm (σ : TickSit K) : Prop := σ.AdmAt σ.start

/-- the set of states of the goal `g` of `h` (none if `g` is not a reach goal).

* `K`, `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars (implicit)
* `σ`: the situation
* `h`: the human
* `g`: the goal label

The result is the set of target states, as a test on the states. -/
def target (σ : TickSit K) (h : σ.S.M) (g : σ.Γ) : σ.X → Bool :=
  ((σ.H.goals h).meaning g).reachTarget

/-- the goal `g` is a goal of the counted human `h`.

* `K`, `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars (implicit)
* `σ`: the situation
* `h`: the human
* `g`: the goal label

The result is the proposition that `h` is counted and `g` is in the goal set of `h`. -/
def IsGoal (σ : TickSit K) (h : σ.S.M) (g : σ.Γ) : Prop :=
  h ∈ σ.humans ∧ (σ.H.goals h).carrier g

/-- **the law of the histories** from `x` under the robot's profile and the believed behaviour
of the humans when `h` pursues `g`.

* `K`, `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars (implicit)
* `σ`: the situation
* `h`: the human whose goal is pursued
* `g`: the goal
* `x`: the state the histories start from

The result is a finite law (weighted list) on the histories from `x`. -/
def law (σ : TickSit K) (h : σ.S.M) (g : σ.Γ) (x : σ.X) : FinDist K (List (Move σ.S σ.X)) :=
  σ.W.pathLawFrom (σ.H.aimed σ.W.toEventGameForm σ.π h g) x

/-- **the law of the hitting time** of the goal `g` of `h` from `x`: the image of `law` under
`hitTime`.

* `K`, `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars (implicit)
* `σ`: the situation
* `h`: the human
* `g`: the goal
* `x`: the start state

The result is a finite law on `Option ℤ` (`none`: the goal is not hit). -/
def hitTimeLaw (σ : TickSit K) (h : σ.S.M) (g : σ.Γ) (x : σ.X) : FinDist K (Option ℤ) :=
  (σ.law h g x).map (σ.W.hitTime σ.t (σ.target h g) x)

/-- **the law of the next start state** from `x` when `h` pursues `g`: the landing state of the
first move that ends an event (`x` itself if there is none).

* `K`, `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars (implicit)
* `σ`: the situation
* `h`: the human
* `g`: the goal
* `x`: the start state

The result is a finite law on the states. -/
def nextLaw (σ : TickSit K) (h : σ.S.M) (g : σ.Γ) (x : σ.X) : FinDist K σ.X :=
  (σ.law h g x).map fun hist => ((hist.find? fun m => σ.W.wp m.e m.y).map Move.dst).getD x

/-- **the duration of the event from a start state**: every draw at `x` has the duration `d`
(its event time minus the time of `x`).

* `K`, `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars (implicit)
* `σ`: the situation
* `x`: the state
* `d`: the duration, an integer

The result is the proposition that the event from `x` has the duration `d`. -/
def EventDuration (σ : TickSit K) (x : σ.X) (d : ℤ) : Prop :=
  ∀ p, (σ.W.pre x).Charges p → σ.τ p.2 - σ.t x = d

/-- **the goal is attained surely at the present time**: the hitting time is 0 on every history
that the law charges.

* `K`, `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars (implicit)
* `σ`: the situation
* `h`: the human
* `g`: the goal
* `x`: the state

The result is the proposition that the law of the hitting time charges `some 0` only. -/
def AttainedNow (σ : TickSit K) (h : σ.S.M) (g : σ.Γ) (x : σ.X) : Prop :=
  ∀ o, (σ.hitTimeLaw h g x).Charges o → o = some 0

/-- the capability of an object in the situation: `C.val` at the situation's world model, record
and profile.

* `K`, `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars (implicit)
* `σ`: the situation
* `C`: the capability object (level C)
* `h`: the human
* `g`: the goal
* `x`: the state

The result is the capability `C_h^g(x)`, a scalar. -/
def capv (σ : TickSit K) (C : GACObject K) (h : σ.S.M) (g : σ.Γ) (x : σ.X) :
    K :=
  C.val σ.W σ.H σ.π h g x

/-- the individual power of an object in the situation.

* `K`, `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars (implicit)
* `σ`: the situation
* `I`: the individual power object (level I)
* `h`: the human
* `x`: the state

The result is `I_h(x)`, a scalar. -/
def ipv (σ : TickSit K) (I : IPObject K) (h : σ.S.M) (x : σ.X) : K :=
  I.val σ.W σ.H σ.π h x

/-- the present aggregate power of an object in the situation, over the counted humans (the
record's `relevant`).

* `K`, `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars (implicit)
* `σ`: the situation
* `P`: the aggregate object (level P)
* `x`: the state

The result is `P(x)`, a scalar. -/
def ppv (σ : TickSit K) (P : PPObject K) (x : σ.X) : K :=
  P.val σ.W σ.H σ.π σ.H.relevant x

/-- the trajectory-specific aggregate power of an object along a history.

* `K`, `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars (implicit)
* `σ`: the situation
* `T`: the trajectory-specific object (level T)
* `x`: the state the history starts from
* `hist`: the history

The result is `T` along `hist` from `x`, a scalar. -/
def tpv (σ : TickSit K) (T : TPObject K) (x : σ.X)
    (hist : List (Move σ.S σ.X)) : K :=
  T.val σ.W σ.H σ.π σ.H.relevant x hist

/-- the long-term aggregate power of an object; the paths are generated by the same profile.

* `K`, `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars (implicit)
* `σ`: the situation
* `L`: the long-term object (level L)
* `x`: the state

The result is `L(x)`, a scalar. -/
def lpv (σ : TickSit K) (L : LPObject K) (x : σ.X) : K :=
  L.val σ.W σ.H σ.π σ.π σ.H.relevant x

/-- `hist` is a play from the start state `x`: a history that ends at a terminal state.

* `K`, `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars (implicit)
* `σ`: the situation
* `x`: the state the play starts from
* `hist`: the moves of the play

The result is the proposition that `x` is a start state and `hist` a history from it that ends
at a terminal state. -/
def IsPlay (σ : TickSit K) (x : σ.X) (hist : List (Move σ.S σ.X)) : Prop :=
  σ.start x = true ∧ σ.W.IsHistory x hist ∧
    σ.W.isTerminal (EventGameForm.endState x hist) = true

open Classical in
/-- **the start states on the plays from `x`**: the states at which T and L, along the plays
from `x`, read P.

* `K`, `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars (implicit)
* `σ`: the situation
* `x`: the state the plays start from

The result is the set of those states, as a test (classical, not computable). -/
noncomputable def playStarts (σ : TickSit K) (x : σ.X) : σ.X → Bool := fun y =>
  decide (∃ hist, σ.IsPlay x hist ∧ y ∈ σ.W.startSeq x hist)

/-- **the race product of two situations** along a matching: the product of `TickProduct.lean`
with its witnesses (`parStart`, `parTime`, `parEventTime`) and the product profile.  The robot
and the counted humans are those of the first situation; the goal labels are pairs.

* `K`, `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars (implicit)
* `σ₁`, `σ₂`: the two situations
* `μ`: the matching of the movers of the first with those of the second
* `κ`: the way back, from the movers of the second to those of the first

The result is a situation on the product states `ParState`. -/
def par (σ₁ σ₂ : TickSit K) (μ : σ₁.S.M → σ₂.S.M) (κ : σ₂.S.M → σ₁.S.M) : TickSit K where
  S := GameSig.par σ₁.S σ₂.S κ
  X := ParState σ₁.S σ₂.S σ₁.X σ₂.X
  Γ := σ₁.Γ × σ₂.Γ
  decX := inferInstance
  W := σ₁.W.parZ σ₂.W μ κ σ₁.t σ₁.τ σ₂.t σ₂.τ
  H := HumanModel.par μ κ σ₁.H σ₂.H
  r := σ₁.r
  humans := σ₁.humans
  start := parStart
  t := parTime σ₁.t σ₂.t
  τ := parEventTime σ₁.t σ₁.τ σ₂.t σ₂.τ
  π := Profile.par σ₁.S σ₂.S κ σ₁.π σ₂.π

/-- **an admissible race product** (`notes/semi-markov-domain.md`, Sections 10 and 11.5): the
clauses of the Tick domain at the witnesses of the product, the product profile a policy, and weak
coverage at the start states with no pending draw and both components at start states
(`parFreshStart`), where the closure gives it under goal persistence
(`parA_weak_of_persistent`); not at every start state of the product (`TickSit.Adm` of the
product), where it can fail (`TickExample.PendingExample`).

* `K`, `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars (implicit)
* `σ₁`, `σ₂`: the two situations
* `μ`, `κ`: the matching of movers and its way back

The result is the proposition that the race product is admissible in this sense. -/
def ParAdm (σ₁ σ₂ : TickSit K) (μ : σ₁.S.M → σ₂.S.M) (κ : σ₂.S.M → σ₁.S.M) : Prop :=
  (σ₁.par σ₂ μ κ).AdmAt (parFreshStart σ₁.start σ₂.start)

end TickSit

/-- **a model of the type `TickModel` as a situation**, with the witnesses of `toWorld_isTick`
and the profile of the robot's policy `πr` (the humans' part `πh` is not read by the objects,
which evaluate the humans by the record).

* `K`: the scalars (implicit)
* `[Field K]`, `[DecidableEq K]`: the operations of the scalars, and decidable equality of them
* `n`, `St`, `Ar`, `Ah`, `Γ`: the number of humans, the states, the robot's and the humans'
  actions, and the goal labels of the model (implicit)
* `[DecidableEq St]`, `[DecidableEq Ar]`, `[DecidableEq Ah]`: decidable equality of them
* `M`: the model of the type `TickModel`
* `πr`: the robot's policy
* `πh`: the humans' policies (carried in the profile, not read by the objects)

The result is a situation of the Tick domain on the states `RoundState St Ar Ah`. -/
def TickModel.sit {K : Type} [Field K] [DecidableEq K] {n : ℕ} {St Ar Ah Γ : Type}
    [DecidableEq St] [DecidableEq Ar] [DecidableEq Ah] (M : TickModel n St Ar Ah Γ K)
    (πr : St → FinDist K Ar) (πh : Fin n → St → FinDist K Ah) : TickSit K where
  S := M.toRoundForm.sig
  X := RoundState St Ar Ah
  Γ := Γ
  decX := inferInstance
  W := M.toWorld
  H := M.toHumanModel
  r := RoundMover.robot
  humans := (List.finRange n).map RoundMover.human
  start := fun x => x.stage == 0
  t := M.time
  τ := M.eventTime
  π := M.toRoundForm.toProfile πr πh

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-! ### Level C -/

/-- **the recursion step of the capability for a duration, as far as the Tick domain realises
it**: in some admissible situation, for a goal of a counted human, at a start state outside the
goal that is not terminal and whose event has the duration `d`, the law of the capability at the
next start state is `ℓ` and the capability is `c`.

* `K`, `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars, an ordered field
  (implicit)
* `C`: the capability object (level C)
* `d`: the duration of the event
* `ℓ`: the law of the capability at the next start state, a finite measure on the scalars
* `c`: the capability at the state

The result is the proposition that some admissible situation realises `(d, ℓ, c)`. -/
def TickGACStep (C : GACObject K) (d : ℤ) (ℓ : Meas K K) (c : K) : Prop :=
  ∃ (σ : TickSit K) (h : σ.S.M) (g : σ.Γ) (x : σ.X), σ.Adm ∧ σ.IsGoal h g ∧
    σ.start x = true ∧ σ.target h g x = false ∧ σ.W.isTerminal x = false ∧
    σ.EventDuration x d ∧ valueLaw (σ.nextLaw h g x) (σ.capv C h g) = ℓ ∧
    σ.capv C h g x = c

/-- **(C1c) on the Tick domain**: the capability depends only on the law of the hitting time,
counted in units of time, in any two situations: for goals `g₁`, `g₂` of counted humans `h₁`,
`h₂` at start states `x₁`, `x₂` of admissible situations `σ₁`, `σ₂`, equal laws of the hitting
time give equal capabilities.

* `K`, `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars, an ordered field
  (implicit)
* `C`: the capability object (level C) that the axiom constrains

The result is the proposition that `C` meets (C1c) on the Tick domain. -/
def AxiomC1cTick (C : GACObject K) : Prop :=
  ∀ (σ₁ : TickSit K) (h₁ : σ₁.S.M) (g₁ : σ₁.Γ) (x₁ : σ₁.X) (σ₂ : TickSit K) (h₂ : σ₂.S.M)
    (g₂ : σ₂.Γ) (x₂ : σ₂.X), σ₁.Adm → σ₂.Adm → σ₁.IsGoal h₁ g₁ → σ₂.IsGoal h₂ g₂ →
    σ₁.start x₁ = true → σ₂.start x₂ = true →
    (σ₁.hitTimeLaw h₁ g₁ x₁).toFinsupp = (σ₂.hitTimeLaw h₂ g₂ x₂).toFinsupp →
    σ₁.capv C h₁ g₁ x₁ = σ₂.capv C h₂ g₂ x₂

/-- **(C2a) on the Tick domain**: the capability is 0 exactly where the goal is reached with
probability 0 (the capability with the weight 1), at the start states, for the goals of the
counted humans, in every admissible situation.

* `K`, `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars, an ordered field
  (implicit)
* `C`: the capability object (level C) that the axiom constrains

The result is the proposition that `C` meets (C2a) on the Tick domain. -/
def AxiomC2aTick (C : GACObject K) : Prop :=
  ∀ (σ : TickSit K) (h : σ.S.M) (g : σ.Γ) (x : σ.X), σ.Adm → σ.IsGoal h g →
    σ.start x = true →
    (σ.capv C h g x = 0 ↔
      ¬ 0 < σ.H.cap σ.W.toEventGameForm (fun _ => 1) σ.π h (fun _ _ => 0) g x)

/-- **(C3) read at states**: in the goal the capability is 1, outside it below 1 (at the start
states, for the goals of the counted humans, in every admissible situation).

* `K`, `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars, an ordered field
  (implicit)
* `C`: the capability object (level C) that the axiom constrains

The result is the proposition that `C` meets (C3) at states on the Tick domain. -/
def AxiomC3Tick (C : GACObject K) : Prop :=
  ∀ (σ : TickSit K) (h : σ.S.M) (g : σ.Γ) (x : σ.X), σ.Adm → σ.IsGoal h g →
    σ.start x = true →
    (σ.target h g x = true → σ.capv C h g x = 1) ∧
    (σ.target h g x = false → σ.capv C h g x < 1)

/-- **(C3-t), (C3) read in time**: the capability is 1 where the goal is attained surely at the
present time, and below 1 elsewhere (at the start states, for the goals of the counted humans,
in every admissible situation).

* `K`, `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars, an ordered field
  (implicit)
* `C`: the capability object (level C) that the axiom constrains

The result is the proposition that `C` meets (C3-t). -/
def AxiomC3t (C : GACObject K) : Prop :=
  ∀ (σ : TickSit K) (h : σ.S.M) (g : σ.Γ) (x : σ.X), σ.Adm → σ.IsGoal h g →
    σ.start x = true →
    (σ.AttainedNow h g x → σ.capv C h g x = 1) ∧
    (¬ σ.AttainedNow h g x → σ.capv C h g x < 1)

/-- **(C4a) on the Tick domain**: one dependence on the law of the next capability for all
situations, whatever the duration of the event: two realised steps (`TickGACStep`) with the
same law `ℓ`, of durations `d` and `d'`, have the same capability.

* `K`, `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars, an ordered field
  (implicit)
* `C`: the capability object (level C) that the axiom constrains

The result is the proposition that `C` meets (C4a) on the Tick domain. -/
def AxiomC4aTick (C : GACObject K) : Prop :=
  ∀ (d d' : ℤ) (ℓ : Meas K K) (c c' : K), TickGACStep C d ℓ c → TickGACStep C d' ℓ c' →
    c = c'

/-- **(C4-t)**: one dependence on the law of the next capability for each duration: two realised
steps with the same duration `d` and law `ℓ` have the same capability.

* `K`, `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars, an ordered field
  (implicit)
* `C`: the capability object (level C) that the axiom constrains

The result is the proposition that `C` meets (C4-t). -/
def AxiomC4t (C : GACObject K) : Prop :=
  ∀ (d : ℤ) (ℓ : Meas K K) (c c' : K), TickGACStep C d ℓ c → TickGACStep C d ℓ c' → c = c'

/-- **(C5a) on the Tick domain**, for each duration: the dependence is strictly increasing (one
shift of mass upwards, `RaisesLaw`) and continuous for the Lévy distance (`NearLaw`), on the
realised steps of duration `d`.

* `K`, `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars, an ordered field
  (implicit)
* `C`: the capability object (level C) that the axiom constrains

The result is the proposition that `C` meets (C5a) on the Tick domain. -/
def AxiomC5aTick (C : GACObject K) : Prop :=
  ∀ d : ℤ,
    (∀ (ℓ ℓ' : Meas K K) (c c' : K), TickGACStep C d ℓ c → TickGACStep C d ℓ' c' →
      RaisesLaw ℓ ℓ' → c < c') ∧
    (∀ (ℓ : Meas K K) (c : K), TickGACStep C d ℓ c → ∀ ε : K, 0 < ε → ∃ δ : K, 0 < δ ∧
      ∀ (ℓ' : Meas K K) (c' : K), TickGACStep C d ℓ' c' → NearLaw δ ℓ ℓ' → |c' - c| < ε)

/-- **the form of (M4)**: a continuous strictly increasing `f` on `[0, 1]` with `f 0 = 0`,
`f 1 = 1`, and `0 < a < 1` with `f (C(x)) = E a^(τ_g − t(x))` (no hit counts 0) at every start
state of every admissible situation: a strictly increasing transform of formula (1) in time.
Here `τ_g − t(x)` is the hitting time of the goal, and the expectation is over its law
(`hitTimeLaw`).

* `C`: the capability object (level C) over ℝ whose form is claimed

The result is the proposition that `C` has this form for some `f` and `a`. -/
def TickGACForm (C : GACObject ℝ) : Prop :=
  ∃ (f : ℝ → ℝ) (a : ℝ), ContinuousOn f (Set.Icc 0 1) ∧ StrictMonoOn f (Set.Icc 0 1) ∧
    f 0 = 0 ∧ f 1 = 1 ∧ 0 < a ∧ a < 1 ∧
    ∀ (σ : TickSit ℝ) (h : σ.S.M) (g : σ.Γ) (x : σ.X), σ.Adm → σ.IsGoal h g →
      σ.start x = true →
      f (σ.capv C h g x) = (σ.hitTimeLaw h g x).expect fun o => match o with
        | some k => a ^ k.toNat
        | none => 0

/-! ### Level I -/

/-- **individual power against the profile of capabilities, as far as the Tick domain realises
it**: in some admissible situation, a counted human with the listed goals `goals` has at some
start state the multiset `m` of capabilities and the individual power `v`.

* `K`, `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars, an ordered field
  (implicit)
* `C`: the capability object (level C)
* `I`: the individual power object (level I)
* `m`: the profile of capabilities, a multiset of scalars
* `v`: the individual power

The result is the proposition that some admissible situation realises the pair `(m, v)`. -/
def TickIPAt (C : GACObject K) (I : IPObject K) (m : Multiset K) (v : K) :
    Prop :=
  ∃ (σ : TickSit K) (h : σ.S.M) (x : σ.X) (goals : List σ.Γ) (tg : σ.Γ → σ.X → Bool)
    (vol : σ.Γ → K), σ.Adm ∧ h ∈ σ.humans ∧ σ.H.goals h = GoalSet.listed goals tg vol ∧
    goals.Nodup ∧ σ.start x = true ∧
    ((goals.map fun g => σ.capv C h g x : List K) : Multiset K) = m ∧ σ.ipv I h x = v

/-- **(I1a) on the Tick domain**: equal realised profiles give equal power (`TickIPAt`).

* `K`, `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars, an ordered field
  (implicit)
* `C`: the capability object (level C)
* `I`: the individual power object (level I) that the axiom constrains

The result is the proposition that `I` meets (I1a) on the Tick domain. -/
def AxiomI1aTick (C : GACObject K) (I : IPObject K) : Prop :=
  ∀ (m : Multiset K) (v v' : K), TickIPAt C I m v → TickIPAt C I m v' → v = v'

/-- **(I2a) on the Tick domain**: strictly increasing in one entry, continuous jointly in all
entries, at every realised profile (the values fill `[0, 1]`, Section 3.3); the nearness of two
profiles is `NearProfile`.

* `K`, `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars, an ordered field
  (implicit)
* `C`: the capability object (level C)
* `I`: the individual power object (level I) that the axiom constrains

The result is the proposition that `I` meets (I2a) on the Tick domain. -/
def AxiomI2aTick (C : GACObject K) (I : IPObject K) : Prop :=
  (∀ (r : Multiset K) (x y v w : K), TickIPAt C I (x ::ₘ r) v → TickIPAt C I (y ::ₘ r) w →
    x < y → v < w) ∧
  (∀ (m : Multiset K) (v : K), TickIPAt C I m v → ∀ ε : K, 0 < ε → ∃ δ : K, 0 < δ ∧
    ∀ (m' : Multiset K) (v' : K), TickIPAt C I m' v' → NearProfile δ m m' → |v' - v| < ε)

/-- **(I4b) on the Tick domain**: one more entry 0 does not change the power (on realised
profiles).

* `K`, `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars, an ordered field
  (implicit)
* `C`: the capability object (level C)
* `I`: the individual power object (level I) that the axiom constrains

The result is the proposition that `I` meets (I4b) on the Tick domain. -/
def AxiomI4bTick (C : GACObject K) (I : IPObject K) : Prop :=
  ∀ (m : Multiset K) (v v' : K), TickIPAt C I m v → TickIPAt C I (0 ::ₘ m) v' → v = v'

/-- **(I5a) on the Tick domain**: moving capability from a less attainable goal to a more
attainable one increases power: for `x < y` and `δ > 0`, the realised profile
`{x − δ, y + δ} + r` has more power than `{x, y} + r`.

* `K`, `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars, an ordered field
  (implicit)
* `C`: the capability object (level C)
* `I`: the individual power object (level I) that the axiom constrains

The result is the proposition that `I` meets (I5a) on the Tick domain. -/
def AxiomI5aTick (C : GACObject K) (I : IPObject K) : Prop :=
  ∀ (r : Multiset K) (x y δ v₁ v₂ : K), x < y → 0 < δ →
    TickIPAt C I (x ::ₘ y ::ₘ r) v₁ → TickIPAt C I ((x - δ) ::ₘ (y + δ) ::ₘ r) v₂ → v₁ < v₂

/-- **(I6a) on the Tick domain**, on states: every capability of `h` at `x₁` is `γ` times that at
`x₂`, likewise at `x₁'` and `x₂'`; then the order of the powers at `x₂`, `x₂'` is kept at `x₁`,
`x₁'`.  Under weak coverage the premise is realised (a new state from which `x₂` is reached after
a random wait).  Inside: `σ`, `σ'` are admissible situations, `h`, `h'` counted humans, and
`γ ∈ (0, 1)` the factor.

* `K`, `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars, an ordered field
  (implicit)
* `C`: the capability object (level C)
* `I`: the individual power object (level I) that the axiom constrains

The result is the proposition that `I` meets (I6a) on the Tick domain. -/
def AxiomI6aTick (C : GACObject K) (I : IPObject K) : Prop :=
  ∀ (σ : TickSit K) (h : σ.S.M) (x₁ x₂ : σ.X) (σ' : TickSit K) (h' : σ'.S.M) (x₁' x₂' : σ'.X)
    (γ : K), σ.Adm → σ'.Adm → h ∈ σ.humans → h' ∈ σ'.humans → 0 < γ → γ < 1 →
    (∀ g, (σ.H.goals h).carrier g → σ.capv C h g x₁ = γ * σ.capv C h g x₂) →
    (∀ g, (σ'.H.goals h').carrier g → σ'.capv C h' g x₁' = γ * σ'.capv C h' g x₂') →
    σ.ipv I h x₂ < σ'.ipv I h' x₂' → σ.ipv I h x₁ < σ'.ipv I h' x₁'

/-- **(I6n) on the Tick domain**: the scaling acts on the entries below 1 only: for realised
profiles `k · {1} + x` and `k' · {1} + x'` (`x`, `x'` with entries below 1) and their scalings
`k · {1} + γ x`, `k' · {1} + γ x'` by `γ ∈ (0, 1)`, the order of the powers is kept.

* `K`, `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars, an ordered field
  (implicit)
* `C`: the capability object (level C)
* `I`: the individual power object (level I) that the axiom constrains

The result is the proposition that `I` meets (I6n) on the Tick domain. -/
def AxiomI6nTick (C : GACObject K) (I : IPObject K) : Prop :=
  ∀ (k k' : ℕ) (x x' : Multiset K) (γ v v' w w' : K), 0 < γ → γ < 1 →
    (∀ a ∈ x, a < 1) → (∀ a ∈ x', a < 1) →
    TickIPAt C I (Multiset.replicate k 1 + x) v →
    TickIPAt C I (Multiset.replicate k' 1 + x') v' →
    TickIPAt C I (Multiset.replicate k 1 + x.map fun a => γ * a) w →
    TickIPAt C I (Multiset.replicate k' 1 + x'.map fun a => γ * a) w' →
    v < v' → w < w'

/-- **scaled profiles are realised**: with a realised profile, every scaling of it by a factor in
`(0, 1)` is realised (under weak coverage, by a delay with a random wait, Section 2.4).

* `K`, `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars, an ordered field
  (implicit)
* `C`: the capability object (level C)
* `I`: the individual power object (level I)

The result is the proposition that the realised profiles are closed under these scalings. -/
def ScaledRealised (C : GACObject K) (I : IPObject K) : Prop :=
  ∀ (m : Multiset K) (v γ : K), TickIPAt C I m v → 0 < γ → γ < 1 →
    ∃ w, TickIPAt C I (m.map fun a => γ * a) w

/-- **the additive form (A-I)** on the Tick domain: `I = F (Σ f(C))` on realised profiles, with
`f` continuous on `[0, 1]`, `f 0 = 0`, and `F` continuous and strictly increasing on the positive
reals (corrected 15 December 2026, ruling 100: the moved text asked `StrictMono F` on the whole
line).

* `C`: the capability object (level C) over ℝ
* `I`: the individual power object (level I) over ℝ, whose form is claimed
* `f`: the inner function, applied to each capability
* `F`: the outer function, applied to the sum

The result is the proposition that `I` has the additive form with these `f` and `F`. -/
def TickIPSumForm (C : GACObject ℝ) (I : IPObject ℝ) (f F : ℝ → ℝ) : Prop :=
  ContinuousOn f (Set.Icc 0 1) ∧ f 0 = 0 ∧ ContinuousOn F (Set.Ioi 0) ∧
    StrictMonoOn F (Set.Ioi 0) ∧
    ∀ (m : Multiset ℝ) (v : ℝ), TickIPAt C I m v → v = F (m.map f).sum

/-! ### Level P -/

/-- **present aggregate power against the profile of individual powers, as far as the Tick
domain realises it**: in some admissible situation with counted humans, at some start state,
the multiset of the individual powers of the counted humans is `m` and the aggregate is `v`.

* `K`, `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars, an ordered field
  (implicit)
* `I`: the individual power object (level I)
* `P`: the aggregate object (level P)
* `m`: the profile of individual powers, a multiset
* `v`: the aggregate

The result is the proposition that some admissible situation realises `(m, v)`. -/
def TickPPAt (I : IPObject K) (P : PPObject K) (m : Multiset K) (v : K) : Prop :=
  ∃ (σ : TickSit K) (x : σ.X), σ.Adm ∧ σ.humans ≠ [] ∧ σ.start x = true ∧
    ((σ.humans.map fun h => σ.ipv I h x : List K) : Multiset K) = m ∧ σ.ppv P x = v

/-- **(P5a) on the Tick domain**, on states: every capability of every counted human is `γ`
times; the order of the aggregates is kept.  Inside: `σ`, `σ'` are admissible situations with
counted humans, the capabilities at `x₁` are `γ` times those at `x₂` (and at `x₁'` those at
`x₂'`), `γ ∈ (0, 1)`.

* `K`, `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars, an ordered field
  (implicit)
* `C`: the capability object (level C)
* `P`: the aggregate object (level P) that the axiom constrains

The result is the proposition that `P` meets (P5a) on the Tick domain. -/
def AxiomP5aTick (C : GACObject K) (P : PPObject K) : Prop :=
  ∀ (σ : TickSit K) (x₁ x₂ : σ.X) (σ' : TickSit K) (x₁' x₂' : σ'.X) (γ : K),
    σ.Adm → σ'.Adm → σ.humans ≠ [] → σ'.humans ≠ [] → 0 < γ → γ < 1 →
    (∀ h ∈ σ.humans, ∀ g, (σ.H.goals h).carrier g →
      σ.capv C h g x₁ = γ * σ.capv C h g x₂) →
    (∀ h ∈ σ'.humans, ∀ g, (σ'.H.goals h).carrier g →
      σ'.capv C h g x₁' = γ * σ'.capv C h g x₂') →
    σ.ppv P x₂ < σ'.ppv P x₂' → σ.ppv P x₁ < σ'.ppv P x₁'

/-- **the additive form (A-P)** on the Tick domain: `P = F^P (Σ f^P(I_h))` on realised profiles,
with `f^P` continuous on the line (the individual powers range over it) and `F^P` strictly
increasing on the set of the sums that the realised profiles give.  The EMPO paper's `P` has it
with `f x = −2^(−ξ x)` and `F y = −ld(−y)` on the negative sums.  Corrected 15 December 2026
(standing rule, `HANDOVER.md`, Section 7; the same slip as ruling 100): the moved text asked
`StrictMono F` on the whole line and nothing of `f`; the paper's `F`, unbounded as `y → 0⁻`, is
not strictly increasing on the whole line.

* `I`: the individual power object (level I) over ℝ
* `P`: the aggregate object (level P) over ℝ, whose form is claimed
* `f`: the inner function, applied to each individual power
* `F`: the outer function, applied to the sum

The result is the proposition that `P` has the additive form with these `f` and `F`. -/
def TickPPSumForm (I : IPObject ℝ) (P : PPObject ℝ) (f F : ℝ → ℝ) : Prop :=
  Continuous f ∧
    StrictMonoOn F {y | ∃ (m : Multiset ℝ) (v : ℝ), TickPPAt I P m v ∧ (m.map f).sum = y} ∧
    ∀ (m : Multiset ℝ) (v : ℝ), TickPPAt I P m v → v = F (m.map f).sum

/-! ### (I7-Z), (PE3) and (P8-Z) on the Tick domain -/

/-- the start states of the race product at which component 2 is decided at once at `r` (its one
event has duration 0 and lands at terminal states) and component 1's next event has duration 1,
at the same time: the states of the proviso of (PE2).

* `K`, `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars (implicit)
* `σ₁`, `σ₂`: the two situations
* `x₁`: the start state of the first
* `r`: the start state of the second, at which it is decided at once

The result is the proposition that `(x₁, r)` is such a pair. -/
def DecidedPair (σ₁ σ₂ : TickSit K) (x₁ : σ₁.X) (r : σ₂.X) : Prop :=
  σ₁.start x₁ = true ∧ σ₂.start r = true ∧ σ₁.t x₁ = σ₂.t r ∧ σ₁.EventDuration x₁ 1 ∧
    σ₂.EventDuration r 0 ∧ σ₂.W.isTerminal r = false ∧
    ∀ m, σ₂.W.IsMove m → m.src = r → σ₂.W.isTerminal m.dst = true

/-- **(I7-Z) on the Tick domain**: on an admissible race product (`ParAdm`) with a component
decided at once, at the states of the proviso, the individual powers add: for admissible
`σ₁`, `σ₂`, the matching `μ`, `κ`, a counted human `h` of `σ₁` and a `DecidedPair` `(x₁, r)`,
`I_h` at `(x₁, r, fresh)` in the product is `I_h(x₁) + I_{μ h}(r)`.

* `K`, `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars, an ordered field
  (implicit)
* `I`: the individual power object (level I) that the axiom constrains

The result is the proposition that `I` meets (I7-Z) on the Tick domain. -/
def AxiomI7Z (I : IPObject K) : Prop :=
  ∀ (σ₁ σ₂ : TickSit K) (μ : σ₁.S.M → σ₂.S.M) (κ : σ₂.S.M → σ₁.S.M) (h : σ₁.S.M) (x₁ : σ₁.X)
    (r : σ₂.X), σ₁.Adm → σ₂.Adm → σ₁.ParAdm σ₂ μ κ → h ∈ σ₁.humans → DecidedPair σ₁ σ₂ x₁ r →
    (σ₁.par σ₂ μ κ).ipv I h (x₁, r, .fresh) = σ₁.ipv I h x₁ + σ₂.ipv I (μ h) r

/-- **(P8-Z) on the Tick domain**: with one counted human, on the same products, the aggregates
add: with `σ₁.humans = [h]`, `P` at `(x₁, r, fresh)` in the product is `P(x₁) + P(r)`.

* `K`, `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars, an ordered field
  (implicit)
* `P`: the aggregate object (level P) that the axiom constrains

The result is the proposition that `P` meets (P8-Z) on the Tick domain. -/
def AxiomP8Z (P : PPObject K) : Prop :=
  ∀ (σ₁ σ₂ : TickSit K) (μ : σ₁.S.M → σ₂.S.M) (κ : σ₂.S.M → σ₁.S.M) (h : σ₁.S.M) (x₁ : σ₁.X)
    (r : σ₂.X), σ₁.Adm → σ₂.Adm → σ₁.ParAdm σ₂ μ κ → σ₁.humans = [h] →
    DecidedPair σ₁ σ₂ x₁ r →
    (σ₁.par σ₂ μ κ).ppv P (x₁, r, .fresh) = σ₁.ppv P x₁ + σ₂.ppv P r

/-! ### Levels T and L, weighted by time -/

/-- **the values at the start states of a play with their durations**: the duration of a start
state is the time to the next one; the last (terminal) state counts one unit.

* `K`, `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars (implicit)
* `X`: the states (implicit)
* `v`: the value read at each state (for example P)
* `t`: the time at the states

The result maps a list of start states to the list of pairs (value, duration). -/
def tickPairs {X : Type} (v : X → K) (t : X → ℤ) : List X → List (K × ℕ)
  | [] => []
  | [x] => [(v x, 1)]
  | x :: y :: l => (v x, (t y - t x).toNat) :: tickPairs v t (y :: l)

/-- **the tick sequence**: each value repeated once for each unit of time of its state; a state
of duration 0 contributes nothing.

* `K`, `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars (implicit)
* `ps`: the pairs (value, duration)

The result is the list of the values, each repeated as often as its duration. -/
def ticks (ps : List (K × ℕ)) : List K := ps.flatMap fun p => List.replicate p.2 p.1

/-- **the values of P at the ticks of a play** (the instant reading of ruling 62, with waits of
0 or 1).

* `K`, `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars (implicit)
* `P`: the aggregate object (level P)
* `σ`: the situation
* `x`: the state the play starts from
* `hist`: the moves of the play

The result is the tick sequence of the values of P at the start states of the play. -/
def tickSeq (P : PPObject K) (σ : TickSit K) (x : σ.X)
    (hist : List (Move σ.S σ.X)) : List K :=
  ticks (tickPairs (σ.ppv P) σ.t (σ.W.startSeq x hist))

/-- **trajectory-specific power against the pairs (value of P, duration), as far as the Tick
domain realises it**: some play of some admissible situation with counted humans has the pairs
`ps` and the value `v` of T.

* `K`, `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars (implicit)
* `P`: the aggregate object (level P)
* `T`: the trajectory-specific object (level T)
* `ps`: the pairs (value of P, duration) along the play
* `v`: the value of T along the play

The result is the proposition that some play of some admissible situation realises `(ps, v)`. -/
def TickTPAtW (P : PPObject K) (T : TPObject K) (ps : List (K × ℕ)) (v : K) : Prop :=
  ∃ (σ : TickSit K) (x : σ.X) (hist : List (Move σ.S σ.X)), σ.Adm ∧ σ.humans ≠ [] ∧
    σ.IsPlay x hist ∧ tickPairs (σ.ppv P) σ.t (σ.W.startSeq x hist) = ps ∧
    σ.tpv T x hist = v

/-- the same against the tick sequence: some realised pairs `ps` (`TickTPAtW`) have the tick
sequence `xs` and the value `v` of T.

* `K`, `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars (implicit)
* `P`: the aggregate object (level P)
* `T`: the trajectory-specific object (level T)
* `xs`: the tick sequence of the values of P
* `v`: the value of T

The result is the proposition that `(xs, v)` is realised. -/
def TickTPAt (P : PPObject K) (T : TPObject K) (xs : List K) (v : K) :
    Prop :=
  ∃ ps, TickTPAtW P T ps v ∧ ticks ps = xs

/-- **(T1-w)**: T is one function of the pairs (value of P, duration): equal realised pairs give
equal values of T.

* `K`, `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars (implicit)
* `P`: the aggregate object (level P)
* `T`: the trajectory-specific object (level T) that the axiom constrains

The result is the proposition that `T` meets (T1-w). -/
def AxiomT1w (P : PPObject K) (T : TPObject K) : Prop :=
  ∀ (ps : List (K × ℕ)) (v v' : K), TickTPAtW P T ps v → TickTPAtW P T ps v' → v = v'

/-- **(T0-w)**: a state of duration 0 contributes nothing: removing a pair `(x, 0)` from
realised pairs leaves the value of T unchanged.

* `K`, `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars (implicit)
* `P`: the aggregate object (level P)
* `T`: the trajectory-specific object (level T) that the axiom constrains

The result is the proposition that `T` meets (T0-w). -/
def AxiomT0w (P : PPObject K) (T : TPObject K) : Prop :=
  ∀ (a b : List (K × ℕ)) (x v v' : K), TickTPAtW P T (a ++ (x, 0) :: b) v →
    TickTPAtW P T (a ++ b) v' → v = v'

/-- **(T2-w)**: strictly increasing in one tick value, continuous jointly in the tick values
(nearness of sequences `NearList`), on realised tick sequences.

* `K`, `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars (implicit)
* `P`: the aggregate object (level P)
* `T`: the trajectory-specific object (level T) that the axiom constrains

The result is the proposition that `T` meets (T2-w). -/
def AxiomT2w (P : PPObject K) (T : TPObject K) : Prop :=
  (∀ (a b : List K) (x y v w : K), TickTPAt P T (a ++ x :: b) v →
    TickTPAt P T (a ++ y :: b) w → x < y → v < w) ∧
  (∀ (xs : List K) (v : K), TickTPAt P T xs v → ∀ ε : K, 0 < ε → ∃ δ : K, 0 < δ ∧
    ∀ (ys : List K) (v' : K), TickTPAt P T ys v' → NearList δ xs ys → |v' - v| < ε)

/-- **(T3-w)**: a common value at the same tick (the same time) can be replaced in both: with
`a`, `a'` of the same length, the order of T at `a ++ z :: b` and `a' ++ z :: b'` is that at
`a ++ z' :: b` and `a' ++ z' :: b'`.

* `K`, `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars (implicit)
* `P`: the aggregate object (level P)
* `T`: the trajectory-specific object (level T) that the axiom constrains

The result is the proposition that `T` meets (T3-w). -/
def AxiomT3w (P : PPObject K) (T : TPObject K) : Prop :=
  ∀ (a b a' b' : List K) (z z' v w v' w' : K), a.length = a'.length →
    TickTPAt P T (a ++ z :: b) v → TickTPAt P T (a' ++ z :: b') w →
    TickTPAt P T (a ++ z' :: b) v' → TickTPAt P T (a' ++ z' :: b') w' →
    (v < w ↔ v' < w')

/-- **(T4-w)**: a final tick with a value that grows without bound changes T less and less: for
every `ε > 0` there is a bound `B` above which appending a tick `y` changes T by less than `ε`.

* `K`, `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars (implicit)
* `P`: the aggregate object (level P)
* `T`: the trajectory-specific object (level T) that the axiom constrains

The result is the proposition that `T` meets (T4-w). -/
def AxiomT4w (P : PPObject K) (T : TPObject K) : Prop :=
  ∀ (xs : List K) (v : K), TickTPAt P T xs v → ∀ ε : K, 0 < ε → ∃ B : K,
    ∀ (y v' : K), TickTPAt P T (xs ++ [y]) v' → B < y → |v' - v| < ε

/-- **(T5-w)**: prepending a tick keeps the order: the order of T at `xs` and `ys` is that at
`z :: xs` and `z :: ys`.

* `K`, `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars (implicit)
* `P`: the aggregate object (level P)
* `T`: the trajectory-specific object (level T) that the axiom constrains

The result is the proposition that `T` meets (T5-w). -/
def AxiomT5w (P : PPObject K) (T : TPObject K) : Prop :=
  ∀ (xs ys : List K) (z a b a' b' : K), TickTPAt P T xs a → TickTPAt P T ys b →
    TickTPAt P T (z :: xs) a' → TickTPAt P T (z :: ys) b' → (a < b ↔ a' < b')

/-- **(T6-w)**: moving power to the first tick increases T: for `x < y`, T at `y :: x :: zs`
exceeds T at `x :: y :: zs`.

* `K`, `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars (implicit)
* `P`: the aggregate object (level P)
* `T`: the trajectory-specific object (level T) that the axiom constrains

The result is the proposition that `T` meets (T6-w). -/
def AxiomT6w (P : PPObject K) (T : TPObject K) : Prop :=
  ∀ (zs : List K) (x y a b : K), x < y →
    TickTPAt P T (x :: y :: zs) a → TickTPAt P T (y :: x :: zs) b → a < b

/-- **(T7-w)**: shifting every tick value by `δ < 0` keeps the order (strict, from the
unshifted to the shifted sequences).

* `K`, `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars (implicit)
* `P`: the aggregate object (level P)
* `T`: the trajectory-specific object (level T) that the axiom constrains

The result is the proposition that `T` meets (T7-w). -/
def AxiomT7w (P : PPObject K) (T : TPObject K) : Prop :=
  ∀ (xs ys : List K) (δ a b a' b' : K), δ < 0 → TickTPAt P T xs a → TickTPAt P T ys b →
    TickTPAt P T (xs.map fun x => x + δ) a' → TickTPAt P T (ys.map fun x => x + δ) b' →
    a < b → a' < b'

/-- **one unit of time at a state**: every play from `x` ends at the time of `x` plus 1, after
any events of duration 0 (the reading of "one-shot" of ruling 56).

* `K`, `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars (implicit)
* `σ`: the situation
* `x`: the state

The result is the proposition that every play from `x` lasts one unit of time. -/
def OneUnitAt (σ : TickSit K) (x : σ.X) : Prop :=
  ∀ hist, σ.IsPlay x hist → σ.t (EventGameForm.endState x hist) = σ.t x + 1

/-- the moves of component 1 in a history of the race product, as moves of component 1 (the end
of its part of a joint event lands at the state stored in the phase).

* `S₁`, `S₂`: the signatures of the two components (implicit)
* `X₁`, `X₂`: their states (implicit)
* `κ`: the way back of the matching, from the movers of the second to those of the first
  (implicit)
* `hist`: a history of the race product

The result is the list of the moves of component 1 in `hist`. -/
def parHist₁ {S₁ S₂ : GameSig} {X₁ X₂ : Type} {κ : S₂.M → S₁.M}
    (hist : List (Move (GameSig.par S₁ S₂ κ) (ParState S₁ S₂ X₁ X₂))) : List (Move S₁ X₁) :=
  hist.filterMap fun m => match m.e, m.a with
    | .inl e, .inl a => some ⟨m.src.1, e, m.y.1, a, match m.dst.2.2 with
        | .jointMid new _ => new
        | _ => m.dst.1⟩
    | _, _ => none

/-- the moves of component 2 in a history of the race product.

* `S₁`, `S₂`: the signatures of the two components (implicit)
* `X₁`, `X₂`: their states (implicit)
* `κ`: the way back of the matching (implicit)
* `hist`: a history of the race product

The result is the list of the moves of component 2 in `hist`. -/
def parHist₂ {S₁ S₂ : GameSig} {X₁ X₂ : Type} {κ : S₂.M → S₁.M}
    (hist : List (Move (GameSig.par S₁ S₂ κ) (ParState S₁ S₂ X₁ X₂))) : List (Move S₂ X₂) :=
  hist.filterMap fun m => match m.e, m.a with
    | .inr e, .inr a => some ⟨m.src.2.1, e, m.y.2.1, a, m.dst.2.1⟩
    | _, _ => none

/-- **(T8-w)**: with one counted human, two components of one unit of time at their states, at
the same time, and an admissible race product with weak coverage at the start states of its plays
from the pair: T of a play of the product is the sum of T of the two component plays
(`parHist₁`, `parHist₂`).

* `K`, `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars (implicit)
* `T`: the trajectory-specific object (level T) that the axiom constrains

The result is the proposition that `T` meets (T8-w). -/
def AxiomT8w (T : TPObject K) : Prop :=
  ∀ (σ₁ σ₂ : TickSit K) (μ : σ₁.S.M → σ₂.S.M) (κ : σ₂.S.M → σ₁.S.M) (h : σ₁.S.M) (x₁ : σ₁.X)
    (x₂ : σ₂.X) (hist : List (Move (σ₁.par σ₂ μ κ).S (σ₁.par σ₂ μ κ).X)),
    σ₁.Adm → σ₂.Adm → σ₁.ParAdm σ₂ μ κ →
    WeakCoverage (σ₁.par σ₂ μ κ).W (σ₁.par σ₂ μ κ).H (σ₁.par σ₂ μ κ).π σ₁.humans
      ((σ₁.par σ₂ μ κ).playStarts (x₁, x₂, .fresh)) → σ₁.humans = [h] → σ₂.humans = [μ h] →
    OneUnitAt σ₁ x₁ → OneUnitAt σ₂ x₂ → σ₁.t x₁ = σ₂.t x₂ →
    (σ₁.par σ₂ μ κ).IsPlay (x₁, x₂, .fresh) hist →
    (σ₁.par σ₂ μ κ).tpv T (x₁, x₂, .fresh) hist
      = σ₁.tpv T x₁ (parHist₁ hist) + σ₂.tpv T x₂ (parHist₂ hist)

/-- **(L5-w)**: under the conditions of (T8-w), L at the pair of states is the sum of L at the
two states.

* `K`, `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars (implicit)
* `L`: the long-term object (level L) that the axiom constrains

The result is the proposition that `L` meets (L5-w). -/
def AxiomL5w (L : LPObject K) : Prop :=
  ∀ (σ₁ σ₂ : TickSit K) (μ : σ₁.S.M → σ₂.S.M) (κ : σ₂.S.M → σ₁.S.M) (h : σ₁.S.M) (x₁ : σ₁.X)
    (x₂ : σ₂.X), σ₁.Adm → σ₂.Adm → σ₁.ParAdm σ₂ μ κ →
    WeakCoverage (σ₁.par σ₂ μ κ).W (σ₁.par σ₂ μ κ).H (σ₁.par σ₂ μ κ).π σ₁.humans
      ((σ₁.par σ₂ μ κ).playStarts (x₁, x₂, .fresh)) → σ₁.humans = [h] →
    σ₂.humans = [μ h] → OneUnitAt σ₁ x₁ → OneUnitAt σ₂ x₂ → σ₁.t x₁ = σ₂.t x₂ →
    (σ₁.par σ₂ μ κ).lpv L (x₁, x₂, .fresh) = σ₁.lpv L x₁ + σ₂.lpv L x₂

/-! ### Time refinement -/

/-- the humans' policies transported to the model with inserted copies: the single action `ah`
at an inserted round, the old policy elsewhere.

* `K`: the scalars (implicit)
* `[One K]`: the weight 1 of the point mass
* `n`, `St`, `Ah`: the number of humans, the states and the humans' actions (implicit)
* `A`: the states before which a copy is inserted
* `πh`: the humans' policies on the old model
* `ah`: the single action of the humans at an inserted round

The result is the humans' policies on the states `St × Bool` of the refined model. -/
def TickModel.insertHumanPolicy {K : Type} [One K] {n : ℕ} {St Ah : Type} (A : St → Bool)
    (πh : Fin n → St → FinDist K Ah) (ah : Ah) : Fin n → St × Bool → FinDist K Ah :=
  fun h x => if TickModel.refined A x then FinDist.pure ah else πh h x.1

/-- **(R0), the candidate axiom of time refinement, for the insertion** (ruling 62): in the model
with a copy of duration 0 inserted before the states `A`, with the transported policies, the
capability, individual power and aggregate at a state and at its copy are those at the state in
the original, and so is L at the state.  The part at level T is not stated (see the choices).
Inside: `M` is the model, `A` the states before which the copy is inserted, `ar`, `ah` the single
actions at the copies, and `πr`, `πh` the policies; `(s, b)` is a state of the refined model.

* `K`, `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars, an ordered field
  (implicit)
* `[DecidableEq K]`: decidable equality of the scalars, which `TickModel.sit` needs
* `C`, `I`, `P`, `L`: the objects of the levels C, I, P and L that the axiom constrains

The result is the proposition that the four objects meet (R0). -/
def AxiomR0 [DecidableEq K] (C : GACObject K) (I : IPObject K) (P : PPObject K) (L : LPObject K)
    : Prop :=
  ∀ {n : ℕ} {St Ar Ah Γ : Type} [DecidableEq St] [DecidableEq Ar] [DecidableEq Ah]
    (M : TickModel n St Ar Ah Γ K) (A : St → Bool) (ar : Ar) (ah : Ah)
    (πr : St → FinDist K Ar) (πh : Fin n → St → FinDist K Ah),
    let πh' := TickModel.insertHumanPolicy A πh ah
    (M.sit πr πh).Adm → ((M.insertCopy A ar ah).sit (TickModel.insertPolicy A πr ar) πh').Adm →
    ∀ (s : St) (b : Bool),
      (∀ (h : Fin n) (g : Γ),
        ((M.insertCopy A ar ah).sit (TickModel.insertPolicy A πr ar) πh').capv C
            (RoundMover.human h) g (RoundState.round (s, b))
          = (M.sit πr πh).capv C (RoundMover.human h) g (RoundState.round s)) ∧
      (∀ h : Fin n,
        ((M.insertCopy A ar ah).sit (TickModel.insertPolicy A πr ar) πh').ipv I
            (RoundMover.human h) (RoundState.round (s, b))
          = (M.sit πr πh).ipv I (RoundMover.human h) (RoundState.round s)) ∧
      ((M.insertCopy A ar ah).sit (TickModel.insertPolicy A πr ar) πh').ppv P
          (RoundState.round (s, b))
        = (M.sit πr πh).ppv P (RoundState.round s) ∧
      ((M.insertCopy A ar ah).sit (TickModel.insertPolicy A πr ar) πh').lpv L
          (RoundState.round (s, false))
        = (M.sit πr πh).lpv L (RoundState.round s)

omit [IsStrictOrderedRing K] in
/-- **(M11) at level C: splitting a wait raises the capability inside it**.  With `ψ` the
dependence at a sure event of duration 1, strictly increasing and with `ψ 1 < 1` (the strict
part of (C3-t)), a goal attained surely at the end of a wait of 2 has the capability `ψ (ψ 1)`
at the start of the wait and `ψ 1` at the copy inserted one unit into it; the first is smaller.
With (I2), (P2) and (T2) the tick values inside the wait rise, so T changes: the reading by
start states conflicts with splitting, which the instant reading of ruling 62 avoids.

* `K`, `[Field K]`, `[LinearOrder K]`: the scalars, a linearly ordered field (implicit)
* `ψ`: the dependence at a sure event of duration 1
* `hψ`: `ψ` is strictly increasing
* `h1`: `ψ 1 < 1`

The result is `ψ (ψ 1) < ψ 1`. -/
theorem FindingSplitConflict (ψ : K → K) (hψ : StrictMono ψ) (h1 : ψ 1 < 1) :
    ψ (ψ 1) < ψ 1 :=
  hψ h1

end SafeAgents
