import SafeAgents.Models.Domains.SemiMarkovModel
import SafeAgents.Power.Axioms.Parallel
import SafeAgents.Power.Axioms.TickReadings

/-!
# The readings of the axioms on the SemiMarkov domain

The readings are predicates on the general objects, as on the Tick domain, over two kinds of
situations: those of the SemiMarkov domain (`SemiMarkovSit`: a model with the witnesses of
`IsSemiMarkov` and the robot's profile) and the timed ones (`TimedSit`: with the time in the state
and the event times, in the scalars, and `EventGameForm.Timed` in the admissibility). Weak coverage
is asked at given states (`AdmAt`), at the start states of a member (`Adm`) and at `parFreshStart`
for a race product (`ParAdm`). The objects stay at the finite family of laws (ruling 85 (a)). The
paper's formulas on this layer, the claims and the statements not yet proved are trial statements.

Moved from `Trial/Power/SemiMarkovReadings.lean` in Phase A, step 1 (`notes/phase-a-move.md`), with
names, statements, proofs and documentation comments unchanged. Specification:
`notes/semi-markov-domain.md`, Sections 6, 8.4, 11.4 and 11.5, with rulings 84 and 85.
-/

namespace SafeAgents

/-! ### The situations -/

/-- **a situation of the SemiMarkov domain**: a world model and a record of listed state-set
goals, with the witnesses of `IsSemiMarkov` (the robot, the counted humans, the start states), and
the robot's profile.
Mathematically a pair of a model of the SemiMarkov domain, given with its witnesses, and a
profile; admissible (`Adm`) when `IsSemiMarkov` holds, the profile is a policy and weak coverage
holds.

* `K`: the scalars, the type of the weights of the laws and of the values

The result is the type of such situations; its fields are below. -/
structure SemiMarkovSit (K : Type) where
  /-- the signature -/
  S : GameSig
  /-- the states -/
  X : Type
  /-- the goal labels -/
  Γ : Type
  /-- states can be compared -/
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
  /-- the robot's planned profile -/
  π : Profile S K

attribute [instance] SemiMarkovSit.decX

/-- **a timed situation**: a situation of the SemiMarkov domain with the time in the state and the
event times, in the scalars.
The time and the event times are scalars (real durations of any law, 0 included), unlike the
integers of `TickSit`.

* `K`: the scalars

The result is the type of timed situations; its fields are those of `SemiMarkovSit` and below. -/
structure TimedSit (K : Type) extends SemiMarkovSit K where
  /-- the time in the state, a scalar -/
  t : X → K
  /-- the event times, the time of the event pending at each pre-event state -/
  τ : X → K

namespace EventGameForm

variable {S : GameSig} {X K D : Type}

/-- **the hitting time** of a target along a history from `x`, in the scalars: the time, counted
from that of `x`, of the first start state in the target; `none` if there is none.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the waiting laws (implicit)
* `[Sub K]`: the subtraction of times
* `G`: the event game form
* `t`: the time at the states
* `g`: the target, a set of states
* `x`: the state the history starts from
* `hist`: the history

The result is `some (t y − t x)` for the first start state `y` in `g`, or `none`. -/
def hitTimeIn [Sub K] (G : EventGameForm S X K D) (t : X → K) (g : X → Bool) (x : X)
    (hist : List (Move S X)) : Option K :=
  ((G.startSeq x hist).find? g).map fun y => t y - t x

end EventGameForm

namespace SemiMarkovSit

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- **an admissible situation, with weak coverage at the states `wc`**.
`IsSemiMarkov` at the witnesses, a profile that is a policy, and weak coverage under it at the
states `wc`.

* `K`, `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars, an ordered field
  (implicit)
* `σ`: the situation
* `wc`: the states at which weak coverage is asked

The result is the proposition that `σ` is admissible with weak coverage at `wc`. -/
def AdmAt (σ : SemiMarkovSit K) (wc : σ.X → Bool) : Prop :=
  IsSemiMarkov σ.W σ.H σ.r σ.humans σ.start ∧ σ.π.IsPolicy ∧
    WeakCoverage σ.W σ.H σ.π σ.humans wc

/-- **an admissible situation**: weak coverage at the start states.

* `K`, `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars, an ordered field
  (implicit)
* `σ`: the situation

The result is the proposition that `σ` is admissible (`AdmAt` at `σ.start`). -/
def Adm (σ : SemiMarkovSit K) : Prop := σ.AdmAt σ.start

/-- **unit weights**: the counted players stand for one human each (the paper's readings).

* `K`, `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars, an ordered field
  (implicit)
* `σ`: the situation

The result is the proposition that the record has unit weights (`UnitWeights`). -/
def Unit (σ : SemiMarkovSit K) : Prop := σ.H.UnitWeights

/-- the set of states of the goal `g` of `h`.

* `K`, `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars, an ordered field
  (implicit)
* `σ`: the situation
* `h`: the human
* `g`: the goal label

The result is the set of target states (none if `g` is not a reach goal), as a test. -/
def target (σ : SemiMarkovSit K) (h : σ.S.M) (g : σ.Γ) : σ.X → Bool :=
  ((σ.H.goals h).meaning g).reachTarget

/-- the goal `g` is a goal of the counted human `h`.

* `K`, `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars, an ordered field
  (implicit)
* `σ`: the situation
* `h`: the human
* `g`: the goal label

The result is the proposition that `h` is counted and `g` is in the goal set of `h`. -/
def IsGoal (σ : SemiMarkovSit K) (h : σ.S.M) (g : σ.Γ) : Prop :=
  h ∈ σ.humans ∧ (σ.H.goals h).carrier g

/-- the law of the histories from `x` when `h` pursues `g`.
Under the robot's profile and the behaviour that the record assigns to `h` pursuing `g`.

* `K`, `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars, an ordered field
  (implicit)
* `σ`: the situation
* `h`: the human whose goal is pursued
* `g`: the goal
* `x`: the state the histories start from

The result is a finite law (weighted list) on the histories from `x`. -/
def law (σ : SemiMarkovSit K) (h : σ.S.M) (g : σ.Γ) (x : σ.X) :
    FinDist K (List (Move σ.S σ.X)) :=
  σ.W.pathLawFrom (σ.H.aimed σ.W.toEventGameForm σ.π h g) x

/-- the law of the histories from `x` when nobody's goal is conditioned on.

* `K`, `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars, an ordered field
  (implicit)
* `σ`: the situation
* `x`: the state the histories start from

The result is a finite law on the histories from `x`. -/
def plainLaw (σ : SemiMarkovSit K) (x : σ.X) : FinDist K (List (Move σ.S σ.X)) :=
  σ.W.pathLawFrom (σ.H.plain σ.W.toEventGameForm σ.π) x

/-- the capability of an object in the situation.

* `K`, `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars, an ordered field
  (implicit)
* `σ`: the situation
* `C`: the capability object (level C)
* `h`: the human
* `g`: the goal
* `x`: the state

The result is the capability `C_h^g(x)`, a scalar. -/
def capv (σ : SemiMarkovSit K) (C : GACObject K) (h : σ.S.M) (g : σ.Γ) (x : σ.X) : K :=
  C.val σ.W σ.H σ.π h g x

/-- the individual power of an object in the situation.

* `K`, `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars, an ordered field
  (implicit)
* `σ`: the situation
* `I`: the individual power object (level I)
* `h`: the human
* `x`: the state

The result is `I_h(x)`, a scalar. -/
def ipv (σ : SemiMarkovSit K) (I : IPObject K) (h : σ.S.M) (x : σ.X) : K :=
  I.val σ.W σ.H σ.π h x

/-- the present aggregate power of an object, over the counted humans.

* `K`, `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars, an ordered field
  (implicit)
* `σ`: the situation
* `P`: the aggregate object (level P)
* `x`: the state

The result is `P(x)`, a scalar. -/
def ppv (σ : SemiMarkovSit K) (P : PPObject K) (x : σ.X) : K :=
  P.val σ.W σ.H σ.π σ.H.relevant x

/-- the trajectory-specific aggregate power of an object along a history.

* `K`, `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars, an ordered field
  (implicit)
* `σ`: the situation
* `T`: the trajectory-specific object (level T)
* `x`: the state the history starts from
* `hist`: the history

The result is `T` along `hist` from `x`, a scalar. -/
def tpv (σ : SemiMarkovSit K) (T : TPObject K) (x : σ.X) (hist : List (Move σ.S σ.X)) : K :=
  T.val σ.W σ.H σ.π σ.H.relevant x hist

/-- the long-term aggregate power of an object; the paths are generated by the same profile.

* `K`, `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars, an ordered field
  (implicit)
* `σ`: the situation
* `L`: the long-term object (level L)
* `x`: the state

The result is `L(x)`, a scalar. -/
def lpv (σ : SemiMarkovSit K) (L : LPObject K) (x : σ.X) : K :=
  L.val σ.W σ.H σ.π σ.π σ.H.relevant x

/-- `hist` is a play from the start state `x`.
A history that ends at a terminal state.

* `K`, `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars, an ordered field
  (implicit)
* `σ`: the situation
* `x`: the state the play starts from
* `hist`: the moves of the play

The result is the proposition that `x` is a start state and `hist` a history from it that ends
at a terminal state. -/
def IsPlay (σ : SemiMarkovSit K) (x : σ.X) (hist : List (Move σ.S σ.X)) : Prop :=
  σ.start x = true ∧ σ.W.IsHistory x hist ∧
    σ.W.isTerminal (EventGameForm.endState x hist) = true

open Classical in
/-- the start states on the plays from `x`.
The states at which T and L, along the plays from `x`, read P.

* `K`, `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars, an ordered field
  (implicit)
* `σ`: the situation
* `x`: the state the plays start from

The result is the set of those states, as a test (classical, not computable). -/
noncomputable def playStarts (σ : SemiMarkovSit K) (x : σ.X) : σ.X → Bool := fun y =>
  decide (∃ hist, σ.IsPlay x hist ∧ y ∈ σ.W.startSeq x hist)

end SemiMarkovSit

namespace TimedSit

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- **an admissible timed situation, with weak coverage at the states `wc`**: admissible as a
situation of the SemiMarkov domain, and timed.

* `K`, `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars, an ordered field
  (implicit)
* `σ`: the timed situation
* `wc`: the states at which weak coverage is asked

The result is the proposition that `σ` is admissible with weak coverage at `wc` and timed
(`Timed` with fixed waits, the times `σ.t` and `σ.τ`). -/
def AdmAt (σ : TimedSit K) (wc : σ.X → Bool) : Prop :=
  σ.toSemiMarkovSit.AdmAt wc ∧ σ.W.toEventGameForm.Timed WaitLaw.fixed σ.t σ.τ

/-- **an admissible timed situation**: weak coverage at the start states.

* `K`, `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars, an ordered field
  (implicit)
* `σ`: the timed situation

The result is the proposition that `σ` is admissible. -/
def Adm (σ : TimedSit K) : Prop := σ.AdmAt σ.start

/-- the law of the hitting time of the goal `g` of `h` from `x`.
The image of `law` under `hitTimeIn`.

* `K`, `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars, an ordered field
  (implicit)
* `σ`: the timed situation
* `h`: the human
* `g`: the goal
* `x`: the start state

The result is a finite law on `Option K` (`none`: the goal is not hit). -/
def hitTimeLaw (σ : TimedSit K) (h : σ.S.M) (g : σ.Γ) (x : σ.X) : FinDist K (Option K) :=
  (σ.law h g x).map (σ.W.hitTimeIn σ.t (σ.target h g) x)

/-- the law of the next start state from `x` when `h` pursues `g`.
The landing state of the first move that ends an event (`x` itself if there is none).

* `K`, `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars, an ordered field
  (implicit)
* `σ`: the timed situation
* `h`: the human
* `g`: the goal
* `x`: the start state

The result is a finite law on the states. -/
def nextLaw (σ : TimedSit K) (h : σ.S.M) (g : σ.Γ) (x : σ.X) : FinDist K σ.X :=
  (σ.law h g x).map fun hist => ((hist.find? fun m => σ.W.wp m.e m.y).map Move.dst).getD x

/-- the event from a start state has the duration `d`.
Every draw at `x` has the event time `t x + d`.

* `K`, `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars, an ordered field
  (implicit)
* `σ`: the timed situation
* `x`: the state
* `d`: the duration, a scalar

The result is the proposition that the event from `x` has the duration `d`. -/
def EventDuration (σ : TimedSit K) (x : σ.X) (d : K) : Prop :=
  ∀ p, (σ.W.pre x).Charges p → σ.τ p.2 - σ.t x = d

/-- the goal is attained surely at the present time.
The law of the hitting time charges `some 0` only.

* `K`, `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars, an ordered field
  (implicit)
* `σ`: the timed situation
* `h`: the human
* `g`: the goal
* `x`: the state

The result is a proposition. -/
def AttainedNow (σ : TimedSit K) (h : σ.S.M) (g : σ.Γ) (x : σ.X) : Prop :=
  ∀ o, (σ.hitTimeLaw h g x).Charges o → o = some 0

/-- **the race product of two timed situations** along a matching, with the witnesses
`parStart`, `parTime`, `parEventTime` and the product profile.
The robot and the counted humans are those of the first situation; the goal labels are pairs.

* `K`, `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars, an ordered field
  (implicit)
* `σ₁`, `σ₂`: the two timed situations
* `μ`: the matching of the movers of the first with those of the second
* `κ`: the way back, from the movers of the second to those of the first

The result is a timed situation on the product states `ParState`. -/
def par (σ₁ σ₂ : TimedSit K) (μ : σ₁.S.M → σ₂.S.M) (κ : σ₂.S.M → σ₁.S.M) : TimedSit K where
  S := GameSig.par σ₁.S σ₂.S κ
  X := ParState σ₁.S σ₂.S σ₁.X σ₂.X
  Γ := σ₁.Γ × σ₂.Γ
  decX := inferInstance
  W := σ₁.W.par σ₂.W μ κ σ₁.t σ₁.τ σ₂.t σ₂.τ
  H := HumanModel.par μ κ σ₁.H σ₂.H
  r := σ₁.r
  humans := σ₁.humans
  start := parStart
  π := Profile.par σ₁.S σ₂.S κ σ₁.π σ₂.π
  t := parTime σ₁.t σ₂.t
  τ := parEventTime σ₁.t σ₁.τ σ₂.t σ₂.τ

/-- **an admissible race product**: weak coverage at `parFreshStart`.

* `K`, `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars, an ordered field
  (implicit)
* `σ₁`, `σ₂`: the two timed situations
* `μ`, `κ`: the matching of movers and its way back

The result is the proposition that the race product is admissible with weak coverage at the
fresh pairs of start states. -/
def ParAdm (σ₁ σ₂ : TimedSit K) (μ : σ₁.S.M → σ₂.S.M) (κ : σ₂.S.M → σ₁.S.M) : Prop :=
  (σ₁.par σ₂ μ κ).AdmAt (parFreshStart σ₁.start σ₂.start)

/-- **the law of the start states with their times** along the plays from `x`, when nobody's
goal is conditioned on.

* `K`, `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars, an ordered field
  (implicit)
* `σ`: the timed situation
* `x`: the state the plays start from

The result is a finite law on the lists of (start state, time). -/
def startTimesLaw (σ : TimedSit K) (x : σ.X) : FinDist K (List (σ.X × K)) :=
  (σ.plainLaw x).map fun hist => (σ.W.startSeq x hist).map fun y => (y, σ.t y)

/-- **`σ'` splits waits of `σ`**: the states of `σ` are states of `σ'` along `ι`, with their
times; the other states of `σ'` (`new`) lie inside the waits of `σ`; and the law of the start
states with their times along the plays from `ι x`, the new states left out, is that from `x`
carried along `ι`.

* `K`, `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars, an ordered field
  (implicit)
* `σ`: the timed situation whose waits are split
* `σ'`: the timed situation with the split waits
* `ι`: the map of the states of `σ` to those of `σ'`
* `new`: the states of `σ'` that are not images (inside the waits)

The result is the proposition that `σ'` splits waits of `σ` along `ι`. -/
def SplitOf (σ σ' : TimedSit K) (ι : σ.X → σ'.X) (new : σ'.X → Bool) : Prop :=
  (∀ x, σ'.t (ι x) = σ.t x) ∧ (∀ x, new (ι x) = false) ∧
  (∀ x, σ.start x = true → σ'.start (ι x) = true) ∧
  ∀ x, σ.start x = true →
    ((σ'.startTimesLaw (ι x)).map fun l => l.filter fun p => !new p.1).toFinsupp
      = ((σ.startTimesLaw x).map fun l => l.map fun p => (ι p.1, p.2)).toFinsupp

end TimedSit

/-- **a model of the type `SemiMarkovModel` as a situation**, with the witnesses of
`toWorld_isSemiMarkov` and the profile of the robot's policy.
The humans' policies `πh` are carried in the profile and not read by the objects.

* `K`: the scalars (implicit)
* `[Field K]`, `[DecidableEq K]`: the operations of the scalars, and decidable equality of them
* `n`, `St`, `Ar`, `Ah`, `Γ`: the number of humans, the states, the robot's and the humans'
  actions, and the goal labels of the model (implicit)
* `[DecidableEq St]`, `[DecidableEq Ar]`, `[DecidableEq Ah]`: decidable equality of them
* `M`: the model of the type `SemiMarkovModel`
* `πr`: the robot's policy
* `πh`: the humans' policies

The result is a situation of the SemiMarkov domain on the states `RoundState St Ar Ah`. -/
def SemiMarkovModel.sit {K : Type} [Field K] [DecidableEq K] {n : ℕ} {St Ar Ah Γ : Type}
    [DecidableEq St] [DecidableEq Ar] [DecidableEq Ah] (M : SemiMarkovModel n St Ar Ah Γ K)
    (πr : St → FinDist K Ar) (πh : Fin n → St → FinDist K Ah) : SemiMarkovSit K where
  S := M.toRoundForm.sig
  X := RoundState St Ar Ah
  Γ := Γ
  decX := inferInstance
  W := M.toWorld
  H := M.toHumanModel
  r := RoundMover.robot
  humans := (List.finRange n).map RoundMover.human
  start := fun x => x.stage == 0
  π := M.toRoundForm.toProfile πr πh

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-! ### Level C -/

/-- **the recursion step of the capability for a duration `d`**, as far as the timed part of the
domain realises it.
In some admissible timed situation, for a goal of a counted human, at a start state outside the
goal that is not terminal and whose event has the duration `d`, the law of the capability at the
next start state is `ℓ` and the capability is `c`.

* `K`, `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars, an ordered field
  (implicit)
* `C`: the capability object (level C)
* `d`: the duration of the event, a scalar
* `ℓ`: the law of the capability at the next start state, a finite measure on the scalars
* `c`: the capability at the state

The result is the proposition that some admissible timed situation realises `(d, ℓ, c)`. -/
def SMGACStep (C : GACObject K) (d : K) (ℓ : Meas K K) (c : K) : Prop :=
  ∃ (σ : TimedSit K) (h : σ.S.M) (g : σ.Γ) (x : σ.X), σ.Adm ∧ σ.IsGoal h g ∧
    σ.start x = true ∧ σ.target h g x = false ∧ σ.W.isTerminal x = false ∧
    σ.EventDuration x d ∧ valueLaw (σ.nextLaw h g x) (σ.capv C h g) = ℓ ∧
    σ.capv C h g x = c

/-- **(C1c) on the timed part**: the capability depends only on the law of the hitting time.
For goals of counted humans at start states of two admissible timed situations, equal laws of
the hitting time give equal capabilities.

* `K`, `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars, an ordered field
  (implicit)
* `C`: the capability object (level C) that the axiom constrains

The result is the proposition that `C` meets (C1c) on the timed part. -/
def AxiomC1cSM (C : GACObject K) : Prop :=
  ∀ (σ₁ : TimedSit K) (h₁ : σ₁.S.M) (g₁ : σ₁.Γ) (x₁ : σ₁.X) (σ₂ : TimedSit K) (h₂ : σ₂.S.M)
    (g₂ : σ₂.Γ) (x₂ : σ₂.X), σ₁.Adm → σ₂.Adm → σ₁.IsGoal h₁ g₁ → σ₂.IsGoal h₂ g₂ →
    σ₁.start x₁ = true → σ₂.start x₂ = true →
    (σ₁.hitTimeLaw h₁ g₁ x₁).toFinsupp = (σ₂.hitTimeLaw h₂ g₂ x₂).toFinsupp →
    σ₁.capv C h₁ g₁ x₁ = σ₂.capv C h₂ g₂ x₂

/-- **(C2a)**: the capability is 0 exactly where the goal is reached with probability 0.
At the start states, for the goals of the counted humans, in every admissible situation; the
probability is the capability with the weight 1.

* `K`, `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars, an ordered field
  (implicit)
* `C`: the capability object (level C) that the axiom constrains

The result is the proposition that `C` meets (C2a) on the SemiMarkov domain. -/
def AxiomC2aSM (C : GACObject K) : Prop :=
  ∀ (σ : SemiMarkovSit K) (h : σ.S.M) (g : σ.Γ) (x : σ.X), σ.Adm → σ.IsGoal h g →
    σ.start x = true →
    (σ.capv C h g x = 0 ↔
      ¬ 0 < σ.H.cap σ.W.toEventGameForm (fun _ => 1) σ.π h (fun _ _ => 0) g x)

/-- **(C3) read at states**: in the goal the capability is 1, outside it below 1.
At the start states, for the goals of the counted humans, in every admissible situation.

* `K`, `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars, an ordered field
  (implicit)
* `C`: the capability object (level C) that the axiom constrains

The result is the proposition that `C` meets (C3) at states on the SemiMarkov domain. -/
def AxiomC3SM (C : GACObject K) : Prop :=
  ∀ (σ : SemiMarkovSit K) (h : σ.S.M) (g : σ.Γ) (x : σ.X), σ.Adm → σ.IsGoal h g →
    σ.start x = true →
    (σ.target h g x = true → σ.capv C h g x = 1) ∧
    (σ.target h g x = false → σ.capv C h g x < 1)

/-- **(C3-t), (C3) read in time**: 1 where the goal is attained surely now, below 1 elsewhere.
At the start states, for the goals of the counted humans, in every admissible timed situation.

* `K`, `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars, an ordered field
  (implicit)
* `C`: the capability object (level C) that the axiom constrains

The result is the proposition that `C` meets (C3-t) on the timed part. -/
def AxiomC3tSM (C : GACObject K) : Prop :=
  ∀ (σ : TimedSit K) (h : σ.S.M) (g : σ.Γ) (x : σ.X), σ.Adm → σ.IsGoal h g →
    σ.start x = true →
    (σ.AttainedNow h g x → σ.capv C h g x = 1) ∧
    (¬ σ.AttainedNow h g x → σ.capv C h g x < 1)

/-- **(C4a)**: one dependence on the law of the next capability, whatever the duration.
Two realised steps (`SMGACStep`) with the same law `ℓ`, of durations `d` and `d'`, have the
same capability.

* `K`, `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars, an ordered field
  (implicit)
* `C`: the capability object (level C) that the axiom constrains

The result is the proposition that `C` meets (C4a) on the timed part. -/
def AxiomC4aSM (C : GACObject K) : Prop :=
  ∀ (d d' : K) (ℓ : Meas K K) (c c' : K), SMGACStep C d ℓ c → SMGACStep C d' ℓ c' → c = c'

/-- **(C4-t)**: one dependence for each duration.
Two realised steps with the same duration `d` and law `ℓ` have the same capability.

* `K`, `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars, an ordered field
  (implicit)
* `C`: the capability object (level C) that the axiom constrains

The result is the proposition that `C` meets (C4-t) on the timed part. -/
def AxiomC4tSM (C : GACObject K) : Prop :=
  ∀ (d : K) (ℓ : Meas K K) (c c' : K), SMGACStep C d ℓ c → SMGACStep C d ℓ c' → c = c'

/-- **(C5a)**, for each duration: strictly increasing and continuous for the Lévy distance.
Strictly increasing for one shift of mass upwards (`RaisesLaw`), continuous for `NearLaw`, on
the realised steps of duration `d`.

* `K`, `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars, an ordered field
  (implicit)
* `C`: the capability object (level C) that the axiom constrains

The result is the proposition that `C` meets (C5a) on the timed part. -/
def AxiomC5aSM (C : GACObject K) : Prop :=
  ∀ d : K,
    (∀ (ℓ ℓ' : Meas K K) (c c' : K), SMGACStep C d ℓ c → SMGACStep C d ℓ' c' →
      RaisesLaw ℓ ℓ' → c < c') ∧
    (∀ (ℓ : Meas K K) (c : K), SMGACStep C d ℓ c → ∀ ε : K, 0 < ε → ∃ δ : K, 0 < δ ∧
      ∀ (ℓ' : Meas K K) (c' : K), SMGACStep C d ℓ' c' → NearLaw δ ℓ ℓ' → |c' - c| < ε)

/-- **the form of (S4)**: `f (C(x)) = E a^(τ_g − t(x))` with a real exponent (no hit counts 0).
Here `f` is continuous and strictly increasing on `[0, 1]` with `f 0 = 0`, `f 1 = 1`, and
`0 < a < 1`, at every start state of every admissible timed situation; the expectation is over
the law of the hitting time (`hitTimeLaw`).

* `C`: the capability object (level C) over ℝ whose form is claimed

The result is the proposition that `C` has this form for some `f` and `a`. -/
def SMGACForm (C : GACObject ℝ) : Prop :=
  ∃ (f : ℝ → ℝ) (a : ℝ), ContinuousOn f (Set.Icc 0 1) ∧ StrictMonoOn f (Set.Icc 0 1) ∧
    f 0 = 0 ∧ f 1 = 1 ∧ 0 < a ∧ a < 1 ∧
    ∀ (σ : TimedSit ℝ) (h : σ.S.M) (g : σ.Γ) (x : σ.X), σ.Adm → σ.IsGoal h g →
      σ.start x = true →
      f (σ.capv C h g x) = (σ.hitTimeLaw h g x).expect fun o => match o with
        | some k => Real.rpow a k
        | none => 0

/-! ### Level I -/

/-- **individual power against the profile of capabilities**, as far as the domain realises it.
In some admissible situation, a counted human with the listed goals `goals` has at some start
state the multiset `m` of capabilities and the individual power `v`.

* `K`, `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars, an ordered field
  (implicit)
* `C`: the capability object (level C)
* `I`: the individual power object (level I)
* `m`: the profile of capabilities, a multiset of scalars
* `v`: the individual power

The result is the proposition that some admissible situation realises the pair `(m, v)`. -/
def SMIPAt (C : GACObject K) (I : IPObject K) (m : Multiset K) (v : K) : Prop :=
  ∃ (σ : SemiMarkovSit K) (h : σ.S.M) (x : σ.X) (goals : List σ.Γ) (tg : σ.Γ → σ.X → Bool)
    (vol : σ.Γ → K), σ.Adm ∧ h ∈ σ.humans ∧ σ.H.goals h = GoalSet.listed goals tg vol ∧
    goals.Nodup ∧ σ.start x = true ∧
    ((goals.map fun g => σ.capv C h g x : List K) : Multiset K) = m ∧ σ.ipv I h x = v

/-- **(I1a)**: equal realised profiles give equal power.

* `K`, `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars, an ordered field
  (implicit)
* `C`: the capability object (level C)
* `I`: the individual power object (level I) that the axiom constrains

The result is the proposition that `I` meets (I1a) on the SemiMarkov domain. -/
def AxiomI1aSM (C : GACObject K) (I : IPObject K) : Prop :=
  ∀ (m : Multiset K) (v v' : K), SMIPAt C I m v → SMIPAt C I m v' → v = v'

/-- **(I2a)**: strictly increasing in one entry, continuous jointly.
On realised profiles (`SMIPAt`); nearness of profiles is `NearProfile`.

* `K`, `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars, an ordered field
  (implicit)
* `C`: the capability object (level C)
* `I`: the individual power object (level I) that the axiom constrains

The result is the proposition that `I` meets (I2a) on the SemiMarkov domain. -/
def AxiomI2aSM (C : GACObject K) (I : IPObject K) : Prop :=
  (∀ (r : Multiset K) (x y v w : K), SMIPAt C I (x ::ₘ r) v → SMIPAt C I (y ::ₘ r) w →
    x < y → v < w) ∧
  (∀ (m : Multiset K) (v : K), SMIPAt C I m v → ∀ ε : K, 0 < ε → ∃ δ : K, 0 < δ ∧
    ∀ (m' : Multiset K) (v' : K), SMIPAt C I m' v' → NearProfile δ m m' → |v' - v| < ε)

/-- **(I4b)**: one more entry 0 does not change the power.

* `K`, `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars, an ordered field
  (implicit)
* `C`: the capability object (level C)
* `I`: the individual power object (level I) that the axiom constrains

The result is the proposition that `I` meets (I4b) on the SemiMarkov domain. -/
def AxiomI4bSM (C : GACObject K) (I : IPObject K) : Prop :=
  ∀ (m : Multiset K) (v v' : K), SMIPAt C I m v → SMIPAt C I (0 ::ₘ m) v' → v = v'

/-- **(I5a)**: moving capability to a more attainable goal increases power.
For `x < y` and `δ > 0`, the realised profile `{x − δ, y + δ} + r` has more power than
`{x, y} + r`.

* `K`, `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars, an ordered field
  (implicit)
* `C`: the capability object (level C)
* `I`: the individual power object (level I) that the axiom constrains

The result is the proposition that `I` meets (I5a) on the SemiMarkov domain. -/
def AxiomI5aSM (C : GACObject K) (I : IPObject K) : Prop :=
  ∀ (r : Multiset K) (x y δ v₁ v₂ : K), x < y → 0 < δ →
    SMIPAt C I (x ::ₘ y ::ₘ r) v₁ → SMIPAt C I ((x - δ) ::ₘ (y + δ) ::ₘ r) v₂ → v₁ < v₂

/-- **(I6a)**, on states: every capability scaled by `γ` keeps the order of the powers.
If every capability of `h` at `x₁` is `γ` times that at `x₂` (`γ ∈ (0, 1)`), likewise at
`x₁'`, `x₂'` in `σ'`, the order of the powers at `x₂`, `x₂'` is kept at `x₁`, `x₁'`.

* `K`, `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars, an ordered field
  (implicit)
* `C`: the capability object (level C)
* `I`: the individual power object (level I) that the axiom constrains

The result is the proposition that `I` meets (I6a) on the SemiMarkov domain. -/
def AxiomI6aSM (C : GACObject K) (I : IPObject K) : Prop :=
  ∀ (σ : SemiMarkovSit K) (h : σ.S.M) (x₁ x₂ : σ.X) (σ' : SemiMarkovSit K) (h' : σ'.S.M)
    (x₁' x₂' : σ'.X) (γ : K), σ.Adm → σ'.Adm → h ∈ σ.humans → h' ∈ σ'.humans → 0 < γ → γ < 1 →
    (∀ g, (σ.H.goals h).carrier g → σ.capv C h g x₁ = γ * σ.capv C h g x₂) →
    (∀ g, (σ'.H.goals h').carrier g → σ'.capv C h' g x₁' = γ * σ'.capv C h' g x₂') →
    σ.ipv I h x₂ < σ'.ipv I h' x₂' → σ.ipv I h x₁ < σ'.ipv I h' x₁'

/-- **(I6n)**: the scaling acts on the entries below 1 only.
As `AxiomI6nTick`, on the profiles that `SMIPAt` realises.

* `K`, `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars, an ordered field
  (implicit)
* `C`: the capability object (level C)
* `I`: the individual power object (level I) that the axiom constrains

The result is the proposition that `I` meets (I6n) on the SemiMarkov domain. -/
def AxiomI6nSM (C : GACObject K) (I : IPObject K) : Prop :=
  ∀ (k k' : ℕ) (x x' : Multiset K) (γ v v' w w' : K), 0 < γ → γ < 1 →
    (∀ a ∈ x, a < 1) → (∀ a ∈ x', a < 1) →
    SMIPAt C I (Multiset.replicate k 1 + x) v →
    SMIPAt C I (Multiset.replicate k' 1 + x') v' →
    SMIPAt C I (Multiset.replicate k 1 + x.map fun a => γ * a) w →
    SMIPAt C I (Multiset.replicate k' 1 + x'.map fun a => γ * a) w' →
    v < v' → w < w'

/-- scaled profiles are realised.
With a realised profile, every scaling of it by a factor in `(0, 1)` is realised.

* `K`, `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars, an ordered field
  (implicit)
* `C`: the capability object (level C)
* `I`: the individual power object (level I)

The result is the proposition that the realised profiles are closed under these scalings. -/
def ScaledRealisedSM (C : GACObject K) (I : IPObject K) : Prop :=
  ∀ (m : Multiset K) (v γ : K), SMIPAt C I m v → 0 < γ → γ < 1 →
    ∃ w, SMIPAt C I (m.map fun a => γ * a) w

/-- the additive form (A-I) on the domain: `f` continuous on `[0, 1]`, `f 0 = 0`, and `F`
continuous and strictly increasing on the positive reals (corrected 15 December 2026, ruling 100:
the moved text asked `StrictMono F` on the whole line).
That is `I = F (Σ f(C))` on realised profiles.

* `C`: the capability object (level C) over ℝ
* `I`: the individual power object (level I) over ℝ, whose form is claimed
* `f`: the inner function, applied to each capability
* `F`: the outer function, applied to the sum

The result is the proposition that `I` has the additive form with these `f` and `F`. -/
def SMIPSumForm (C : GACObject ℝ) (I : IPObject ℝ) (f F : ℝ → ℝ) : Prop :=
  ContinuousOn f (Set.Icc 0 1) ∧ f 0 = 0 ∧ ContinuousOn F (Set.Ioi 0) ∧
    StrictMonoOn F (Set.Ioi 0) ∧
    ∀ (m : Multiset ℝ) (v : ℝ), SMIPAt C I m v → v = F (m.map f).sum

/-- **(I6d) on the domain**: a sure wait of every duration `d ≥ 0` keeps the order of the
powers (`AxiomI6D` of the general layer on `semiMarkovDomain`).

* `K`, `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars, an ordered field
  (implicit)
* `I`: the individual power object (level I) that the axiom constrains

The result is the proposition `AxiomI6D I (semiMarkovDomain K)`. -/
def AxiomI6dSM (I : IPObject K) : Prop := AxiomI6D I (semiMarkovDomain K)

/-! ### Level P (unit weights) -/

/-- **present aggregate power against the profile of individual powers**, in situations with unit
weights.
In some admissible situation with unit weights and counted humans, at some start state, the
multiset of the individual powers of the counted humans is `m` and the aggregate is `v`.

* `K`, `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars, an ordered field
  (implicit)
* `I`: the individual power object (level I)
* `P`: the aggregate object (level P)
* `m`: the profile of individual powers, a multiset
* `v`: the aggregate

The result is the proposition that some such situation realises `(m, v)`. -/
def SMPPAt (I : IPObject K) (P : PPObject K) (m : Multiset K) (v : K) : Prop :=
  ∃ (σ : SemiMarkovSit K) (x : σ.X), σ.Adm ∧ σ.Unit ∧ σ.humans ≠ [] ∧ σ.start x = true ∧
    ((σ.humans.map fun h => σ.ipv I h x : List K) : Multiset K) = m ∧ σ.ppv P x = v

/-- **(P5a)**, on states, with unit weights.
Every capability of every counted human at `x₁` is `γ` times that at `x₂` (`γ ∈ (0, 1)`),
likewise in `σ'`; then the order of the aggregates at `x₂`, `x₂'` is kept at `x₁`, `x₁'`.

* `K`, `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars, an ordered field
  (implicit)
* `C`: the capability object (level C)
* `P`: the aggregate object (level P) that the axiom constrains

The result is the proposition that `P` meets (P5a) on the SemiMarkov domain. -/
def AxiomP5aSM (C : GACObject K) (P : PPObject K) : Prop :=
  ∀ (σ : SemiMarkovSit K) (x₁ x₂ : σ.X) (σ' : SemiMarkovSit K) (x₁' x₂' : σ'.X) (γ : K),
    σ.Adm → σ'.Adm → σ.Unit → σ'.Unit → σ.humans ≠ [] → σ'.humans ≠ [] → 0 < γ → γ < 1 →
    (∀ h ∈ σ.humans, ∀ g, (σ.H.goals h).carrier g →
      σ.capv C h g x₁ = γ * σ.capv C h g x₂) →
    (∀ h ∈ σ'.humans, ∀ g, (σ'.H.goals h).carrier g →
      σ'.capv C h g x₁' = γ * σ'.capv C h g x₂') →
    σ.ppv P x₂ < σ'.ppv P x₂' → σ.ppv P x₁ < σ'.ppv P x₁'

/-- the additive form (A-P) on the domain: `P = F (∑_h f(I_h))` on realised profiles, with `f`
continuous on the line (the individual powers range over it) and `F` strictly increasing on the
set of the sums that the realised profiles give.  The EMPO paper's `P` has it with
`f x = −2^(−ξ x)` and `F y = −ld(−y)` on the negative sums.  Corrected 15 December 2026 (standing
rule, `HANDOVER.md`, Section 7; the same slip as ruling 100): the moved text asked `StrictMono F`
on the whole line and nothing of `f`; the paper's `F`, unbounded as `y → 0⁻`, is not
strictly increasing on the whole line.

* `I`: the individual power object (level I) over ℝ
* `P`: the aggregate object (level P) over ℝ, whose form is claimed
* `f`: the inner function, applied to each individual power
* `F`: the outer function, applied to the sum

The result is the proposition that `P` has the additive form with these `f` and `F`. -/
def SMPPSumForm (I : IPObject ℝ) (P : PPObject ℝ) (f F : ℝ → ℝ) : Prop :=
  Continuous f ∧
    StrictMonoOn F {y | ∃ (m : Multiset ℝ) (v : ℝ), SMPPAt I P m v ∧ (m.map f).sum = y} ∧
    ∀ (m : Multiset ℝ) (v : ℝ), SMPPAt I P m v → v = F (m.map f).sum

/-! ### (I7-Z), (PE3) and (P8-Z) on the timed part -/

/-- the states of the proviso of (PE2): component 2 decided at once at `r`, component 1's next
event of a positive duration `d`, at the same time.
Component 2's event at `r` has duration 0 and lands at terminal states.

* `K`, `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars, an ordered field
  (implicit)
* `σ₁`, `σ₂`: the two timed situations
* `x₁`: the start state of the first
* `r`: the start state of the second, at which it is decided at once
* `d`: the positive duration of the next event of the first

The result is the proposition that `(x₁, r)` is such a pair. -/
def DecidedPairSM (σ₁ σ₂ : TimedSit K) (x₁ : σ₁.X) (r : σ₂.X) (d : K) : Prop :=
  0 < d ∧ σ₁.start x₁ = true ∧ σ₂.start r = true ∧ σ₁.t x₁ = σ₂.t r ∧
    σ₁.EventDuration x₁ d ∧ σ₂.EventDuration r 0 ∧ σ₂.W.isTerminal r = false ∧
    ∀ m, σ₂.W.IsMove m → m.src = r → σ₂.W.isTerminal m.dst = true

/-- **(I7-Z) on the timed part**: on an admissible race product, at the states of the proviso, the
individual powers add.
For admissible `σ₁`, `σ₂`, the matching `μ`, `κ`, a counted human `h` of `σ₁` and a pair
`DecidedPairSM σ₁ σ₂ x₁ r d`, `I_h` at `(x₁, r, fresh)` in the product is `I_h(x₁) + I_{μ h}(r)`.

* `K`, `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars, an ordered field
  (implicit)
* `I`: the individual power object (level I) that the axiom constrains

The result is the proposition that `I` meets (I7-Z) on the timed part. -/
def AxiomI7ZSM (I : IPObject K) : Prop :=
  ∀ (σ₁ σ₂ : TimedSit K) (μ : σ₁.S.M → σ₂.S.M) (κ : σ₂.S.M → σ₁.S.M) (h : σ₁.S.M) (x₁ : σ₁.X)
    (r : σ₂.X) (d : K), σ₁.Adm → σ₂.Adm → σ₁.ParAdm σ₂ μ κ → h ∈ σ₁.humans →
    DecidedPairSM σ₁ σ₂ x₁ r d →
    (σ₁.par σ₂ μ κ).ipv I h (x₁, r, .fresh) = σ₁.ipv I h x₁ + σ₂.ipv I (μ h) r

/-- **(P8-Z) on the timed part**: with one counted human and unit weights the aggregates add.
With `σ₁.humans = [h]`, `P` at `(x₁, r, fresh)` in the product is `P(x₁) + P(r)`.

* `K`, `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars, an ordered field
  (implicit)
* `P`: the aggregate object (level P) that the axiom constrains

The result is the proposition that `P` meets (P8-Z) on the timed part. -/
def AxiomP8ZSM (P : PPObject K) : Prop :=
  ∀ (σ₁ σ₂ : TimedSit K) (μ : σ₁.S.M → σ₂.S.M) (κ : σ₂.S.M → σ₁.S.M) (h : σ₁.S.M) (x₁ : σ₁.X)
    (r : σ₂.X) (d : K), σ₁.Adm → σ₂.Adm → σ₁.ParAdm σ₂ μ κ → σ₁.Unit → σ₂.Unit →
    σ₁.humans = [h] → DecidedPairSM σ₁ σ₂ x₁ r d →
    (σ₁.par σ₂ μ κ).ppv P (x₁, r, .fresh) = σ₁.ppv P x₁ + σ₂.ppv P r

/-! ### Levels T and L: the per-event reading -/

/-- **the values at the start states of a play with the durations of their events**: the
duration of a start state is the time to the next one; the last (terminal) state counts one unit.

* `K`, `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars, an ordered field
  (implicit)
* `X`: the states (implicit)
* `v`: the value read at each state (for example P)
* `t`: the time at the states

The result maps a list of start states to the list of pairs (value, duration). -/
def eventPairs {X : Type} (v t : X → K) : List X → List (K × K)
  | [] => []
  | [x] => [(v x, 1)]
  | x :: y :: l => (v x, t y - t x) :: eventPairs v t (y :: l)

/-- **trajectory-specific power against the event pairs**, as far as the timed part with unit
weights realises it.
Some play of some admissible timed situation with unit weights and counted humans has the event
pairs `ps` and the value `v` of T.

* `K`, `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars, an ordered field
  (implicit)
* `P`: the aggregate object (level P)
* `T`: the trajectory-specific object (level T)
* `ps`: the pairs (value of P, duration) along the play
* `v`: the value of T

The result is the proposition that `(ps, v)` is realised. -/
def SMTPAtEv (P : PPObject K) (T : TPObject K) (ps : List (K × K)) (v : K) : Prop :=
  ∃ (σ : TimedSit K) (x : σ.X) (hist : List (Move σ.S σ.X)), σ.Adm ∧ σ.Unit ∧
    σ.humans ≠ [] ∧ σ.IsPlay x hist ∧ eventPairs (σ.ppv P) σ.t (σ.W.startSeq x hist) = ps ∧
    σ.tpv T x hist = v

/-- **(T1-w), per event**: T is one function of the event pairs.
Equal realised event pairs give equal values of T.

* `K`, `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars, an ordered field
  (implicit)
* `P`: the aggregate object (level P)
* `T`: the trajectory-specific object (level T) that the axiom constrains

The result is the proposition that `T` meets (T1-w) per event. -/
def AxiomT1wEv (P : PPObject K) (T : TPObject K) : Prop :=
  ∀ (ps : List (K × K)) (v v' : K), SMTPAtEv P T ps v → SMTPAtEv P T ps v' → v = v'

/-- **(T0-w), per event**: a state of duration 0 contributes nothing.
Removing a pair `(x, 0)` from realised pairs leaves the value of T unchanged.

* `K`, `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars, an ordered field
  (implicit)
* `P`: the aggregate object (level P)
* `T`: the trajectory-specific object (level T) that the axiom constrains

The result is the proposition that `T` meets (T0-w) per event. -/
def AxiomT0wEv (P : PPObject K) (T : TPObject K) : Prop :=
  ∀ (a b : List (K × K)) (x v v' : K), SMTPAtEv P T (a ++ (x, 0) :: b) v →
    SMTPAtEv P T (a ++ b) v' → v = v'

/-- **the merge, per event**: two consecutive pairs with one value and durations `d`, `d'` count
as one pair of duration `d + d'`.

* `K`, `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars, an ordered field
  (implicit)
* `P`: the aggregate object (level P)
* `T`: the trajectory-specific object (level T) that the axiom constrains

The result is the proposition that `T` meets the merge, per event. -/
def AxiomTMergeEv (P : PPObject K) (T : TPObject K) : Prop :=
  ∀ (a b : List (K × K)) (x d d' v v' : K), 0 ≤ d → 0 ≤ d' →
    SMTPAtEv P T (a ++ (x, d) :: (x, d') :: b) v → SMTPAtEv P T (a ++ (x, d + d') :: b) v' →
    v = v'

/-- **one event at a state**: every play from `x` has one event (the reading of "one-shot").

* `K`, `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars, an ordered field
  (implicit)
* `σ`: the timed situation
* `x`: the state

The result is the proposition that every play from `x` has exactly one move that ends an event. -/
def OneEventAt (σ : TimedSit K) (x : σ.X) : Prop :=
  ∀ hist, σ.IsPlay x hist → ((hist.filter fun m => σ.W.wp m.e m.y).length = 1)

/-- **(T8-w), per event**: with one counted human, unit weights, two components of one event at
their states at the same time, and an admissible race product with weak coverage at the start
states of its plays from the pair, T of a play of the product is the sum.
With `parHist₁`, `parHist₂` the parts of the play of the components.

* `K`, `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars, an ordered field
  (implicit)
* `T`: the trajectory-specific object (level T) that the axiom constrains

The result is the proposition that `T` meets (T8-w) per event. -/
def AxiomT8wEv (T : TPObject K) : Prop :=
  ∀ (σ₁ σ₂ : TimedSit K) (μ : σ₁.S.M → σ₂.S.M) (κ : σ₂.S.M → σ₁.S.M) (h : σ₁.S.M) (x₁ : σ₁.X)
    (x₂ : σ₂.X) (hist : List (Move (σ₁.par σ₂ μ κ).S (σ₁.par σ₂ μ κ).X)),
    σ₁.Adm → σ₂.Adm → σ₁.ParAdm σ₂ μ κ → σ₁.Unit → σ₂.Unit →
    WeakCoverage (σ₁.par σ₂ μ κ).W (σ₁.par σ₂ μ κ).H (σ₁.par σ₂ μ κ).π σ₁.humans
      ((σ₁.par σ₂ μ κ).playStarts (x₁, x₂, .fresh)) → σ₁.humans = [h] → σ₂.humans = [μ h] →
    OneEventAt σ₁ x₁ → OneEventAt σ₂ x₂ → σ₁.t x₁ = σ₂.t x₂ →
    (σ₁.par σ₂ μ κ).IsPlay (x₁, x₂, .fresh) hist →
    (σ₁.par σ₂ μ κ).tpv T (x₁, x₂, .fresh) hist
      = σ₁.tpv T x₁ (parHist₁ hist) + σ₂.tpv T x₂ (parHist₂ hist)

/-- **(L5-w), for L read on the per-event reading of T**: under the conditions of `AxiomT8wEv`,
L at the pair is the sum.

* `K`, `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars, an ordered field
  (implicit)
* `L`: the long-term object (level L) that the axiom constrains

The result is the proposition that `L` meets (L5-w) on the per-event reading. -/
def AxiomL5wEv (L : LPObject K) : Prop :=
  ∀ (σ₁ σ₂ : TimedSit K) (μ : σ₁.S.M → σ₂.S.M) (κ : σ₂.S.M → σ₁.S.M) (h : σ₁.S.M) (x₁ : σ₁.X)
    (x₂ : σ₂.X), σ₁.Adm → σ₂.Adm → σ₁.ParAdm σ₂ μ κ → σ₁.Unit → σ₂.Unit →
    WeakCoverage (σ₁.par σ₂ μ κ).W (σ₁.par σ₂ μ κ).H (σ₁.par σ₂ μ κ).π σ₁.humans
      ((σ₁.par σ₂ μ κ).playStarts (x₁, x₂, .fresh)) → σ₁.humans = [h] →
    σ₂.humans = [μ h] → OneEventAt σ₁ x₁ → OneEventAt σ₂ x₂ → σ₁.t x₁ = σ₂.t x₂ →
    (σ₁.par σ₂ μ κ).lpv L (x₁, x₂, .fresh) = σ₁.lpv L x₁ + σ₂.lpv L x₂

omit [IsStrictOrderedRing K] in
/-- **(M11) on the domain: splitting a wait raises the capability inside it**.  With `ψ` the
dependence at a sure event of a duration `d > 0`, strictly increasing and with `ψ 1 < 1` (the
strict part of (C3-t)), the start of a wait of `2d` has `ψ (ψ 1)` and the copy at its age `d` has
`ψ 1`: the split changes the start-state values, so it changes T per event.

* `K`, `[Field K]`, `[LinearOrder K]`: the scalars, a linearly ordered field (implicit)
* `ψ`: the dependence at a sure event of duration `d`
* `hψ`: `ψ` is strictly increasing
* `h1`: `ψ 1 < 1`

The result is `ψ (ψ 1) < ψ 1`. -/
theorem FindingSplitConflictSM (ψ : K → K) (hψ : StrictMono ψ) (h1 : ψ 1 < 1) :
    ψ (ψ 1) < ψ 1 :=
  hψ h1

/-! ### Levels T and L: the instant reading, and the insertion -/

/-- **(R0) for the split of a wait, at level T, under the instant reading**: if `σ'` splits waits
of `σ` and both are admissible with unit weights, the law of T over the plays from a start state
`x` is that over the plays from its image.
The laws are compared as finite measures (`toFinsupp`), under the plain law of the histories.

* `K`, `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars, an ordered field
  (implicit)
* `T`: the trajectory-specific object (level T) that the axiom constrains

The result is the proposition that `T` meets (R0) for the split, under the instant reading. -/
def AxiomR0SplitInst (T : TPObject K) : Prop :=
  ∀ (σ σ' : TimedSit K) (ι : σ.X → σ'.X) (new : σ'.X → Bool), σ.Adm → σ'.Adm → σ.Unit →
    σ'.Unit → σ.SplitOf σ' ι new → ∀ x, σ.start x = true →
      ((σ'.plainLaw (ι x)).map (σ'.tpv T (ι x))).toFinsupp
        = ((σ.plainLaw x).map (σ.tpv T x)).toFinsupp

/-- **(R0) for the split of a wait, at level L, for L read on the instant reading of T**.
If `σ'` splits waits of `σ`, both admissible with unit weights, L at the image `ι x` of a start
state `x` is L at `x`.

* `K`, `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars, an ordered field
  (implicit)
* `L`: the long-term object (level L) that the axiom constrains

The result is the proposition that `L` meets (R0) for the split. -/
def AxiomL0SplitInst (L : LPObject K) : Prop :=
  ∀ (σ σ' : TimedSit K) (ι : σ.X → σ'.X) (new : σ'.X → Bool), σ.Adm → σ'.Adm → σ.Unit →
    σ'.Unit → σ.SplitOf σ' ι new → ∀ x, σ.start x = true → σ'.lpv L (ι x) = σ.lpv L x

/-- **(R0) for the insertion** (`SemiMarkovModel.insertCopy`): the capability, individual power
and aggregate at a state and at its copy are those at the state, and so is L at the state.
Inside: `M` is the model, `A` the states before which the copy is inserted, `ar`, `ah` the
single actions at the copies, `πr`, `πh` the policies; `(s, b)` is a state of the refined model.

* `K`, `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars, an ordered field
  (implicit)
* `[DecidableEq K]`: decidable equality of the scalars, which `SemiMarkovModel.sit` needs
* `C`, `I`, `P`, `L`: the objects of the levels C, I, P and L that the axiom constrains

The result is the proposition that the four objects meet (R0) for the insertion. -/
def AxiomR0SM [DecidableEq K] (C : GACObject K) (I : IPObject K) (P : PPObject K)
    (L : LPObject K) : Prop :=
  ∀ {n : ℕ} {St Ar Ah Γ : Type} [DecidableEq St] [DecidableEq Ar] [DecidableEq Ah]
    (M : SemiMarkovModel n St Ar Ah Γ K) (A : St → Bool) (ar : Ar) (ah : Ah)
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

end SafeAgents
