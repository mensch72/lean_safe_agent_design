import Trial.Power.Axioms.Common
import Trial.Parallel.TickProduct
import Trial.Power.TickModel

/-!
# Trial: the readings of part (e) on the Tick domain (plan task 2.20)

The specification is `notes/tick-domain.md`, Sections 1.4, 3 and 4, with rulings 56, 59, 62 and
63.  The readings are predicates on the general objects of `Trial/Power/Objects.lean`
(`GACObject`, `IPObject`, `PPObject`, `TPObject`, `LPObject`), over the situations of the Tick
domain (`TickSit`): a model with the witnesses of `IsTick`, and the robot's profile.  The profile
is the robot's planned policy, the basis of the readings under ruling 63; the other bases are
stated in `Trial/Power/Bases.lean`, not here.  A situation is admissible (`TickSit.Adm`) if the
clauses of `IsTick` hold, the profile is a policy and weak coverage holds under it.  The discount
rule is the object's own (ruling 57).

*14 December 2026, rulings 57 and 58* (`notes/model-design.md`, Section 8.1a).  The family of
discount rules that the readings fixed (`RuleFamily`, one rule for each signature and type of
states) is gone: the rule is a part of each object, and every reading and claim lost its argument
`ρ`; they say the same.  The record's weights (ruling 58), which P, T and L may read, are 1 on
the Tick domain: `IsTick` repeats the record clauses of `IsRound`, which now include unit weights
(`unitWeights`), so every reading here is the paper's unweighted reading; the weighted forms are
those of `Trial/Power/Axioms/Weighted.lean`.

*14 December 2026, the finding of `notes/semi-markov-domain.md`, Section 10, item 1* (fixed as
its Section 11.5 says).  `TickSit.par` has the start states `parStart`, so the admissibility of a
product (`(σ₁.par σ₂ μ κ).Adm`) asked weak coverage at every start state of the product, with a
pending draw or with a component inside an event, reachable or not, where the closure gives none
(`parA_weak_of_persistent` gives it at `parFreshStart`; `TickExample.PendingExample` fails at a
pending start state).  Now `TickSit.AdmAt σ wc` asks weak coverage at the states `wc`;
`TickSit.Adm σ` is `σ.AdmAt σ.start`, as before; and `TickSit.ParAdm` is the admissibility of a
product with weak coverage at `parFreshStart`.  **The scope changed** of `AxiomI7Z` and `AxiomP8Z`
(the hypothesis `(σ₁.par σ₂ μ κ).Adm` became `σ₁.ParAdm σ₂ μ κ`) and of `AxiomT8w` and `AxiomL5w`
(the same, and weak coverage of the product at the start states of its plays from the pair,
`playStarts`, where T and L read P): they speak of more products, those that (M13) uses.  The
claims `TickZ2` and `TickP8Z`, which take `AxiomI7Z` and `AxiomP8Z` as hypotheses, change with
them.  No other reading changed.

The helpers for laws and sequences of values (`valueLaw`, `RaisesLaw`, `NearLaw`, `NearList`,
`NearProfile`) are those of `Trial/Power/Axioms/Common.lean`.  Every reading is a predicate of its
own (ruling 46); a claim whose argument in the specification is a sketch or cites a theorem is
stated as a proposition (as the first theorems of part (e) are); a claim argued by hand in full is
a theorem, without proof.

## What is here

* The situations: `TickSit` (`AdmAt`, `Adm`, `target`, `law`, `capv`, `ipv`, `ppv`, `tpv`,
  `lpv`, `playStarts`), `TickSit.par` (the race product of two situations) and `TickSit.ParAdm`
  (its admissibility), `TickModel.sit`.
* Level C: `EventGameForm.startSeq`, `EventGameForm.hitTime`, `TickSit.hitTimeLaw`,
  `TickSit.EventDuration`, `TickSit.nextLaw`, `TickSit.AttainedNow`, `TickGACStep`;
  `AxiomC1cTick`, `AxiomC2aTick`, `AxiomC3Tick` (at states), `AxiomC3t` (in time),
  `AxiomC4aTick` (one dependence), `AxiomC4t` (one for each duration), `AxiomC5aTick`,
  `TickGACForm`; `FindingC3StatesC1c` (M2), `FindingC4aC3t` (M3), `TickFirstTheoremGAC` (M4).
* Level I and P: `TickIPAt`, `AxiomI1aTick`, `AxiomI2aTick`, `AxiomI4bTick`, `AxiomI5aTick`,
  `AxiomI6aTick`, `AxiomI6nTick`, `ScaledRealised`, `TickIPSumForm`, `AxiomI7Z`; `TickPPAt`,
  `AxiomP5aTick`, `TickPPSumForm`, `AxiomP8Z`; `FindingI6nI2aTick` (M7), `FindingI6aPowerWC`,
  `FindingP5aExpWC` (M8), `TickZ2`, `TickP8Z` (M13).
* Level T and L: `tickPairs`, `ticks`, `tickSeq`, `TickTPAtW`, `TickTPAt`; `AxiomT0w`,
  `AxiomT1w`, `AxiomT2w` … `AxiomT7w`, `OneUnitAt`, `parHist₁`, `parHist₂`, `AxiomT8w`,
  `AxiomL5w`.
* Refinement: `TickModel.insertHumanPolicy` (the humans' policies transported), `AxiomR0`
  (insertion, ruling 62), `FindingSplitConflict` (M11, at level C).

## Statements

* Proved: `FindingSplitConflict` (a strictly increasing dependence with `ψ 1 < 1` puts the copy
  inside a wait above the start of the wait).
* Stated, without proof: `FindingC3StatesC1c`, `FindingC4aC3t`.
* Stated as propositions (claims whose argument is a sketch or cites a theorem):
  `TickFirstTheoremGAC`, `FindingI6nI2aTick`, `FindingI6aPowerWC`, `FindingP5aExpWC`, `TickZ2`,
  `TickP8Z`.

## Choices to revisit

* The readings are on the general objects with the situations of `IsTick`, so that the race
  product (`TickSit.par`) is available for (T8-w), (L5-w), (I7-Z) and (P8-Z); the operations on
  the type `TickModel` enter through `TickModel.sit`.
* The discount rule is the object's (ruling 57); no reading ties it to the situation.
* The Tick domain asks unit weights (ruling 58, through `IsTick.unitWeights`); a Tick domain
  with weights, for coarse models, is not defined.
* The counted humans are the record's `relevant` (the list `humans` of `IsTick`), not empty where
  an aggregate is read.
* The duration of the last state of a play (a terminal state) is one unit of time.
* (R0) is stated at the levels C, I, P (at the state and its copy) and L (at the state); its part
  at level T needs the image of a play of the original in the refined model, which is not defined.
* (M11) is stated at level C, as the inequality of the dependence that it rests on; the variant
  with waits in ℕ is not a domain of the trial.
-/

namespace SafeAgents

/-! ### The situations of the Tick domain -/

/-- **a situation of the Tick domain**: a world model and a record of listed state-set goals,
with the witnesses of `IsTick` (the robot, the counted humans, the start states, the time and the
event times), and the robot's profile, its planned policy (ruling 63) -/
structure TickSit (K : Type) where
  /-- the signature -/
  S : GameSig
  /-- the states -/
  X : Type
  /-- the goal labels -/
  Γ : Type
  /-- states can be compared (the race product needs it) -/
  decX : DecidableEq X
  /-- the world model -/
  W : WorldModel S X K
  /-- the record -/
  H : HumanModel S (GoalSet Γ Γ X K) Γ X K
  /-- the robot -/
  r : S.M
  /-- the counted humans -/
  humans : List S.M
  /-- the start states -/
  start : X → Bool
  /-- the time in the state -/
  t : X → ℤ
  /-- the event times -/
  τ : X → ℤ
  /-- the robot's planned profile -/
  π : Profile S K

attribute [instance] TickSit.decX

/-- the set of states of a reach goal; a goal of another kind has none -/
def Meaning.reachTarget {X : Type} : Meaning X → X → Bool
  | .reach t => t
  | .waypoints _ => fun _ => false

namespace EventGameForm

variable {S : GameSig} {X K D : Type}

/-- **the start states along a history** from `x`: `x` and the landing states of the moves that
end an event -/
def startSeq (G : EventGameForm S X K D) (x : X) (hist : List (Move S X)) : List X :=
  x :: (hist.filter fun m => G.wp m.e m.y).map Move.dst

/-- **the hitting time** of a target along a history from `x`: the time, counted from that of
`x`, of the first start state in the target; `none` if there is none -/
def hitTime (G : EventGameForm S X K D) (t : X → ℤ) (g : X → Bool) (x : X)
    (hist : List (Move S X)) : Option ℤ :=
  ((G.startSeq x hist).find? g).map fun y => t y - t x

end EventGameForm

namespace TickSit

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- **an admissible situation, with weak coverage at the states `wc`**: the clauses of the Tick
domain, a profile that is a policy, and weak coverage under it at the states `wc` -/
def AdmAt (σ : TickSit K) (wc : σ.X → Bool) : Prop :=
  IsTick σ.W σ.H σ.r σ.humans σ.start σ.t σ.τ ∧ σ.π.IsPolicy ∧
    WeakCoverage σ.W σ.H σ.π σ.humans wc

/-- **an admissible situation**: the clauses of the Tick domain, a profile that is a policy, and
weak coverage under it at the start states -/
def Adm (σ : TickSit K) : Prop := σ.AdmAt σ.start

/-- the set of states of the goal `g` of `h` -/
def target (σ : TickSit K) (h : σ.S.M) (g : σ.Γ) : σ.X → Bool :=
  ((σ.H.goals h).meaning g).reachTarget

/-- the goal `g` is a goal of the counted human `h` -/
def IsGoal (σ : TickSit K) (h : σ.S.M) (g : σ.Γ) : Prop :=
  h ∈ σ.humans ∧ (σ.H.goals h).carrier g

/-- **the law of the histories** from `x` under the robot's profile and the believed behaviour
of the humans when `h` pursues `g` -/
def law (σ : TickSit K) (h : σ.S.M) (g : σ.Γ) (x : σ.X) : FinDist K (List (Move σ.S σ.X)) :=
  σ.W.pathLawFrom (σ.H.aimed σ.W.toEventGameForm σ.π h g) x

/-- **the law of the hitting time** of the goal `g` of `h` from `x` -/
def hitTimeLaw (σ : TickSit K) (h : σ.S.M) (g : σ.Γ) (x : σ.X) : FinDist K (Option ℤ) :=
  (σ.law h g x).map (σ.W.hitTime σ.t (σ.target h g) x)

/-- **the law of the next start state** from `x` when `h` pursues `g` -/
def nextLaw (σ : TickSit K) (h : σ.S.M) (g : σ.Γ) (x : σ.X) : FinDist K σ.X :=
  (σ.law h g x).map fun hist => ((hist.find? fun m => σ.W.wp m.e m.y).map Move.dst).getD x

/-- **the duration of the event from a start state**: every draw at `x` has the duration `d` -/
def EventDuration (σ : TickSit K) (x : σ.X) (d : ℤ) : Prop :=
  ∀ p, (σ.W.pre x).Charges p → σ.τ p.2 - σ.t x = d

/-- **the goal is attained surely at the present time**: the hitting time is 0 on every history
that the law charges -/
def AttainedNow (σ : TickSit K) (h : σ.S.M) (g : σ.Γ) (x : σ.X) : Prop :=
  ∀ o, (σ.hitTimeLaw h g x).Charges o → o = some 0

/-- the capability of an object in the situation -/
def capv (σ : TickSit K) (C : GACObject K) (h : σ.S.M) (g : σ.Γ) (x : σ.X) :
    K :=
  C.val σ.W σ.H σ.π h g x

/-- the individual power of an object in the situation -/
def ipv (σ : TickSit K) (I : IPObject K) (h : σ.S.M) (x : σ.X) : K :=
  I.val σ.W σ.H σ.π h x

/-- the present aggregate power of an object in the situation, over the counted humans -/
def ppv (σ : TickSit K) (P : PPObject K) (x : σ.X) : K :=
  P.val σ.W σ.H σ.π σ.H.relevant x

/-- the trajectory-specific aggregate power of an object along a history -/
def tpv (σ : TickSit K) (T : TPObject K) (x : σ.X)
    (hist : List (Move σ.S σ.X)) : K :=
  T.val σ.W σ.H σ.π σ.H.relevant x hist

/-- the long-term aggregate power of an object; the paths are generated by the same profile -/
def lpv (σ : TickSit K) (L : LPObject K) (x : σ.X) : K :=
  L.val σ.W σ.H σ.π σ.π σ.H.relevant x

/-- `hist` is a play from the start state `x`: a history that ends at a terminal state -/
def IsPlay (σ : TickSit K) (x : σ.X) (hist : List (Move σ.S σ.X)) : Prop :=
  σ.start x = true ∧ σ.W.IsHistory x hist ∧
    σ.W.isTerminal (EventGameForm.endState x hist) = true

open Classical in
/-- **the start states on the plays from `x`**: the states at which T and L, along the plays
from `x`, read P -/
noncomputable def playStarts (σ : TickSit K) (x : σ.X) : σ.X → Bool := fun y =>
  decide (∃ hist, σ.IsPlay x hist ∧ y ∈ σ.W.startSeq x hist)

/-- **the race product of two situations** along a matching: the product of `TickProduct.lean`
with its witnesses (`parStart`, `parTime`, `parEventTime`) and the product profile -/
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
product), where it can fail (`TickExample.PendingExample`) -/
def ParAdm (σ₁ σ₂ : TickSit K) (μ : σ₁.S.M → σ₂.S.M) (κ : σ₂.S.M → σ₁.S.M) : Prop :=
  (σ₁.par σ₂ μ κ).AdmAt (parFreshStart σ₁.start σ₂.start)

end TickSit

/-- **a model of the type `TickModel` as a situation**, with the witnesses of `toWorld_isTick`
and the profile of the robot's policy `πr` (the humans' part `πh` is not read by the objects,
which evaluate the humans by the record) -/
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
next start state is `ℓ` and the capability is `c` -/
def TickGACStep (C : GACObject K) (d : ℤ) (ℓ : Meas K K) (c : K) : Prop :=
  ∃ (σ : TickSit K) (h : σ.S.M) (g : σ.Γ) (x : σ.X), σ.Adm ∧ σ.IsGoal h g ∧
    σ.start x = true ∧ σ.target h g x = false ∧ σ.W.isTerminal x = false ∧
    σ.EventDuration x d ∧ valueLaw (σ.nextLaw h g x) (σ.capv C h g) = ℓ ∧
    σ.capv C h g x = c

/-- **(C1c) on the Tick domain**: the capability depends only on the law of the hitting time,
counted in units of time, in any two situations -/
def AxiomC1cTick (C : GACObject K) : Prop :=
  ∀ (σ₁ : TickSit K) (h₁ : σ₁.S.M) (g₁ : σ₁.Γ) (x₁ : σ₁.X) (σ₂ : TickSit K) (h₂ : σ₂.S.M)
    (g₂ : σ₂.Γ) (x₂ : σ₂.X), σ₁.Adm → σ₂.Adm → σ₁.IsGoal h₁ g₁ → σ₂.IsGoal h₂ g₂ →
    σ₁.start x₁ = true → σ₂.start x₂ = true →
    (σ₁.hitTimeLaw h₁ g₁ x₁).toFinsupp = (σ₂.hitTimeLaw h₂ g₂ x₂).toFinsupp →
    σ₁.capv C h₁ g₁ x₁ = σ₂.capv C h₂ g₂ x₂

/-- **(C2a) on the Tick domain**: the capability is 0 exactly where the goal is reached with
probability 0 (the capability with the weight 1) -/
def AxiomC2aTick (C : GACObject K) : Prop :=
  ∀ (σ : TickSit K) (h : σ.S.M) (g : σ.Γ) (x : σ.X), σ.Adm → σ.IsGoal h g →
    σ.start x = true →
    (σ.capv C h g x = 0 ↔
      ¬ 0 < σ.H.cap σ.W.toEventGameForm (fun _ => 1) σ.π h (fun _ _ => 0) g x)

/-- **(C3) read at states**: in the goal the capability is 1, outside it below 1 -/
def AxiomC3Tick (C : GACObject K) : Prop :=
  ∀ (σ : TickSit K) (h : σ.S.M) (g : σ.Γ) (x : σ.X), σ.Adm → σ.IsGoal h g →
    σ.start x = true →
    (σ.target h g x = true → σ.capv C h g x = 1) ∧
    (σ.target h g x = false → σ.capv C h g x < 1)

/-- **(C3-t), (C3) read in time**: the capability is 1 where the goal is attained surely at the
present time, and below 1 elsewhere -/
def AxiomC3t (C : GACObject K) : Prop :=
  ∀ (σ : TickSit K) (h : σ.S.M) (g : σ.Γ) (x : σ.X), σ.Adm → σ.IsGoal h g →
    σ.start x = true →
    (σ.AttainedNow h g x → σ.capv C h g x = 1) ∧
    (¬ σ.AttainedNow h g x → σ.capv C h g x < 1)

/-- **(C4a) on the Tick domain**: one dependence on the law of the next capability for all
situations, whatever the duration of the event -/
def AxiomC4aTick (C : GACObject K) : Prop :=
  ∀ (d d' : ℤ) (ℓ : Meas K K) (c c' : K), TickGACStep C d ℓ c → TickGACStep C d' ℓ c' →
    c = c'

/-- **(C4-t)**: one dependence on the law of the next capability for each duration -/
def AxiomC4t (C : GACObject K) : Prop :=
  ∀ (d : ℤ) (ℓ : Meas K K) (c c' : K), TickGACStep C d ℓ c → TickGACStep C d ℓ c' → c = c'

/-- **(C5a) on the Tick domain**, for each duration: the dependence is strictly increasing (one
shift of mass upwards) and continuous for the Lévy distance -/
def AxiomC5aTick (C : GACObject K) : Prop :=
  ∀ d : ℤ,
    (∀ (ℓ ℓ' : Meas K K) (c c' : K), TickGACStep C d ℓ c → TickGACStep C d ℓ' c' →
      RaisesLaw ℓ ℓ' → c < c') ∧
    (∀ (ℓ : Meas K K) (c : K), TickGACStep C d ℓ c → ∀ ε : K, 0 < ε → ∃ δ : K, 0 < δ ∧
      ∀ (ℓ' : Meas K K) (c' : K), TickGACStep C d ℓ' c' → NearLaw δ ℓ ℓ' → |c' - c| < ε)

/-- **the form of (M4)**: a continuous strictly increasing `f` on `[0, 1]` with `f 0 = 0`,
`f 1 = 1`, and `0 < a < 1` with `f (C(x)) = E a^(τ_g − t(x))` (no hit counts 0) at every start
state of every admissible situation: a strictly increasing transform of formula (1) in time -/
def TickGACForm (C : GACObject ℝ) : Prop :=
  ∃ (f : ℝ → ℝ) (a : ℝ), ContinuousOn f (Set.Icc 0 1) ∧ StrictMonoOn f (Set.Icc 0 1) ∧
    f 0 = 0 ∧ f 1 = 1 ∧ 0 < a ∧ a < 1 ∧
    ∀ (σ : TickSit ℝ) (h : σ.S.M) (g : σ.Γ) (x : σ.X), σ.Adm → σ.IsGoal h g →
      σ.start x = true →
      f (σ.capv C h g x) = (σ.hitTimeLaw h g x).expect fun o => match o with
        | some k => a ^ k.toNat
        | none => 0

/-- **(M2): (C1c) and the strict part of (C3) read at states conflict on the Tick domain**.  A
start state outside the goal whose one event, of duration 0, leads into the goal has the hitting
time 0, as a state in the goal has. -/
theorem FindingC3StatesC1c (C : GACObject K) :
    AxiomC1cTick C → ¬ AxiomC3Tick C := by
  sorry

/-- **(M3): (C4a), one dependence for all durations, conflicts with (C3-t)**.  A state with a
sure event of duration 0 and a state with a sure event of duration 1 to the same state of
capability 1 have the same law of the next capability. -/
theorem FindingC4aC3t (C : GACObject K) :
    AxiomC4aTick C → ¬ AxiomC3t C := by
  sorry

/-- **(M4), the first theorem at level C on the Tick domain**, as a claim: (C1c), (C2a), (C3-t),
(C4-t) and (C5a) give the form `TickGACForm`.  The argument of the specification is a sketch and
cites the theorem on quasi-arithmetic means. -/
def TickFirstTheoremGAC : Prop :=
  ∀ (C : GACObject ℝ), AxiomC1cTick C → AxiomC2aTick C →
    AxiomC3t C → AxiomC4t C → AxiomC5aTick C → TickGACForm C

/-! ### Level I -/

/-- **individual power against the profile of capabilities, as far as the Tick domain realises
it**: in some admissible situation, a counted human with the listed goals `goals` has at some
start state the multiset `m` of capabilities and the individual power `v` -/
def TickIPAt (C : GACObject K) (I : IPObject K) (m : Multiset K) (v : K) :
    Prop :=
  ∃ (σ : TickSit K) (h : σ.S.M) (x : σ.X) (goals : List σ.Γ) (tg : σ.Γ → σ.X → Bool)
    (vol : σ.Γ → K), σ.Adm ∧ h ∈ σ.humans ∧ σ.H.goals h = GoalSet.listed goals tg vol ∧
    goals.Nodup ∧ σ.start x = true ∧
    ((goals.map fun g => σ.capv C h g x : List K) : Multiset K) = m ∧ σ.ipv I h x = v

/-- **(I1a) on the Tick domain**: equal realised profiles give equal power -/
def AxiomI1aTick (C : GACObject K) (I : IPObject K) : Prop :=
  ∀ (m : Multiset K) (v v' : K), TickIPAt C I m v → TickIPAt C I m v' → v = v'

/-- **(I2a) on the Tick domain**: strictly increasing in one entry, continuous jointly in all
entries, at every realised profile (the values fill `[0, 1]`, Section 3.3) -/
def AxiomI2aTick (C : GACObject K) (I : IPObject K) : Prop :=
  (∀ (r : Multiset K) (x y v w : K), TickIPAt C I (x ::ₘ r) v → TickIPAt C I (y ::ₘ r) w →
    x < y → v < w) ∧
  (∀ (m : Multiset K) (v : K), TickIPAt C I m v → ∀ ε : K, 0 < ε → ∃ δ : K, 0 < δ ∧
    ∀ (m' : Multiset K) (v' : K), TickIPAt C I m' v' → NearProfile δ m m' → |v' - v| < ε)

/-- **(I4b) on the Tick domain**: one more entry 0 does not change the power -/
def AxiomI4bTick (C : GACObject K) (I : IPObject K) : Prop :=
  ∀ (m : Multiset K) (v v' : K), TickIPAt C I m v → TickIPAt C I (0 ::ₘ m) v' → v = v'

/-- **(I5a) on the Tick domain**: moving capability from a less attainable goal to a more
attainable one increases power -/
def AxiomI5aTick (C : GACObject K) (I : IPObject K) : Prop :=
  ∀ (r : Multiset K) (x y δ v₁ v₂ : K), x < y → 0 < δ →
    TickIPAt C I (x ::ₘ y ::ₘ r) v₁ → TickIPAt C I ((x - δ) ::ₘ (y + δ) ::ₘ r) v₂ → v₁ < v₂

/-- **(I6a) on the Tick domain**, on states: every capability of `h` at `x₁` is `γ` times that at
`x₂`, likewise at `x₁'` and `x₂'`; then the order of the powers at `x₂`, `x₂'` is kept at `x₁`,
`x₁'`.  Under weak coverage the premise is realised (a new state from which `x₂` is reached after
a random wait). -/
def AxiomI6aTick (C : GACObject K) (I : IPObject K) : Prop :=
  ∀ (σ : TickSit K) (h : σ.S.M) (x₁ x₂ : σ.X) (σ' : TickSit K) (h' : σ'.S.M) (x₁' x₂' : σ'.X)
    (γ : K), σ.Adm → σ'.Adm → h ∈ σ.humans → h' ∈ σ'.humans → 0 < γ → γ < 1 →
    (∀ g, (σ.H.goals h).carrier g → σ.capv C h g x₁ = γ * σ.capv C h g x₂) →
    (∀ g, (σ'.H.goals h').carrier g → σ'.capv C h' g x₁' = γ * σ'.capv C h' g x₂') →
    σ.ipv I h x₂ < σ'.ipv I h' x₂' → σ.ipv I h x₁ < σ'.ipv I h' x₁'

/-- **(I6n) on the Tick domain**: the scaling acts on the entries below 1 only -/
def AxiomI6nTick (C : GACObject K) (I : IPObject K) : Prop :=
  ∀ (k k' : ℕ) (x x' : Multiset K) (γ v v' w w' : K), 0 < γ → γ < 1 →
    (∀ a ∈ x, a < 1) → (∀ a ∈ x', a < 1) →
    TickIPAt C I (Multiset.replicate k 1 + x) v →
    TickIPAt C I (Multiset.replicate k' 1 + x') v' →
    TickIPAt C I (Multiset.replicate k 1 + x.map fun a => γ * a) w →
    TickIPAt C I (Multiset.replicate k' 1 + x'.map fun a => γ * a) w' →
    v < v' → w < w'

/-- **scaled profiles are realised**: with a realised profile, every scaling of it by a factor in
`(0, 1)` is realised (under weak coverage, by a delay with a random wait, Section 2.4) -/
def ScaledRealised (C : GACObject K) (I : IPObject K) : Prop :=
  ∀ (m : Multiset K) (v γ : K), TickIPAt C I m v → 0 < γ → γ < 1 →
    ∃ w, TickIPAt C I (m.map fun a => γ * a) w

/-- **the additive form (A-I)** on the Tick domain: `I = F (Σ f(C))` on realised profiles, with
`f` continuous on `[0, 1]`, `f 0 = 0`, and `F` strictly increasing -/
def TickIPSumForm (C : GACObject ℝ) (I : IPObject ℝ) (f F : ℝ → ℝ) : Prop :=
  ContinuousOn f (Set.Icc 0 1) ∧ f 0 = 0 ∧ StrictMono F ∧
    ∀ (m : Multiset ℝ) (v : ℝ), TickIPAt C I m v → v = F (m.map f).sum

/-- **(M7): (I6n) conflicts with (I2a) on the Tick domain**, as a claim: with (I1a), (I4b) and
scaled profiles realised, and the profiles `(1, y, y)` for `y` in `(0, 1)`, `(1, 1, 1)` and
`(1, 1)` realised, no individual power satisfies (I2a) and (I6n).  The argument of the
specification is a sketch of the lexicographic form. -/
def FindingI6nI2aTick : Prop :=
  ∀ (C : GACObject ℝ) (I : IPObject ℝ), AxiomI1aTick C I →
    AxiomI4bTick C I → ScaledRealised C I →
    (∀ y : ℝ, 0 < y → y < 1 → ∃ v, TickIPAt C I {1, y, y} v) →
    (∃ v, TickIPAt C I {1, 1, 1} v) → (∃ v, TickIPAt C I {1, 1} v) →
    ¬ (AxiomI2aTick C I ∧ AxiomI6nTick C I)

/-- **(M8) at level I: under weak coverage (I6a) with (A-I) gives the power form**, as a claim:
the inner function is `α x^ζ` on `[0, 1]`.  The argument cites the scaling theorem. -/
def FindingI6aPowerWC : Prop :=
  ∀ (C : GACObject ℝ) (I : IPObject ℝ) (f F : ℝ → ℝ),
    TickIPSumForm C I f F → AxiomI6aTick C I → ScaledRealised C I →
    (∀ y : ℝ, 0 < y → y ≤ 1 → ∃ v, TickIPAt C I {y} v) →
    ∃ α ζ : ℝ, 0 < ζ ∧ ∀ x ∈ Set.Icc (0 : ℝ) 1, f x = α * x ^ ζ

/-! ### Level P -/

/-- **present aggregate power against the profile of individual powers, as far as the Tick
domain realises it**: in some admissible situation with counted humans, at some start state -/
def TickPPAt (I : IPObject K) (P : PPObject K) (m : Multiset K) (v : K) : Prop :=
  ∃ (σ : TickSit K) (x : σ.X), σ.Adm ∧ σ.humans ≠ [] ∧ σ.start x = true ∧
    ((σ.humans.map fun h => σ.ipv I h x : List K) : Multiset K) = m ∧ σ.ppv P x = v

/-- **(P5a) on the Tick domain**, on states: every capability of every counted human is `γ`
times; the order of the aggregates is kept -/
def AxiomP5aTick (C : GACObject K) (P : PPObject K) : Prop :=
  ∀ (σ : TickSit K) (x₁ x₂ : σ.X) (σ' : TickSit K) (x₁' x₂' : σ'.X) (γ : K),
    σ.Adm → σ'.Adm → σ.humans ≠ [] → σ'.humans ≠ [] → 0 < γ → γ < 1 →
    (∀ h ∈ σ.humans, ∀ g, (σ.H.goals h).carrier g →
      σ.capv C h g x₁ = γ * σ.capv C h g x₂) →
    (∀ h ∈ σ'.humans, ∀ g, (σ'.H.goals h).carrier g →
      σ'.capv C h g x₁' = γ * σ'.capv C h g x₂') →
    σ.ppv P x₂ < σ'.ppv P x₂' → σ.ppv P x₁ < σ'.ppv P x₁'

/-- **the additive form (A-P)** on the Tick domain: `P = F^P (Σ f^P(I_h))` on realised profiles,
with `F^P` strictly increasing -/
def TickPPSumForm (I : IPObject ℝ) (P : PPObject ℝ) (f F : ℝ → ℝ) : Prop :=
  StrictMono F ∧ ∀ (m : Multiset ℝ) (v : ℝ), TickPPAt I P m v → v = F (m.map f).sum

/-- **(M8) at level P: under weak coverage (P5a) with (A-P) leaves `f^P` affine or
exponential**, as a claim; the argument cites the translation theorem.  The range of the
individual powers is the whole line under weak coverage, and the shifts are realised. -/
def FindingP5aExpWC : Prop :=
  ∀ (C : GACObject ℝ) (I : IPObject ℝ) (P : PPObject ℝ) (f F : ℝ → ℝ),
    TickPPSumForm I P f F → AxiomP5aTick C P →
    (∀ (m : Multiset ℝ) (v δ : ℝ), TickPPAt I P m v → δ < 0 →
      ∃ w, TickPPAt I P (m.map fun a => a + δ) w) →
    ∃ a b r : ℝ, a ≠ 0 ∧ ((∀ x, f x = a * x + b) ∨ ∀ x, f x = a * Real.exp (r * x) + b)

/-! ### (I7-Z), (PE3) and (P8-Z) on the Tick domain -/

/-- the start states of the race product at which component 2 is decided at once at `r` (its one
event has duration 0 and lands at terminal states) and component 1's next event has duration 1,
at the same time: the states of the proviso of (PE2) -/
def DecidedPair (σ₁ σ₂ : TickSit K) (x₁ : σ₁.X) (r : σ₂.X) : Prop :=
  σ₁.start x₁ = true ∧ σ₂.start r = true ∧ σ₁.t x₁ = σ₂.t r ∧ σ₁.EventDuration x₁ 1 ∧
    σ₂.EventDuration r 0 ∧ σ₂.W.isTerminal r = false ∧
    ∀ m, σ₂.W.IsMove m → m.src = r → σ₂.W.isTerminal m.dst = true

/-- **(I7-Z) on the Tick domain**: on an admissible race product (`ParAdm`) with a component
decided at once, at the states of the proviso, the individual powers add -/
def AxiomI7Z (I : IPObject K) : Prop :=
  ∀ (σ₁ σ₂ : TickSit K) (μ : σ₁.S.M → σ₂.S.M) (κ : σ₂.S.M → σ₁.S.M) (h : σ₁.S.M) (x₁ : σ₁.X)
    (r : σ₂.X), σ₁.Adm → σ₂.Adm → σ₁.ParAdm σ₂ μ κ → h ∈ σ₁.humans → DecidedPair σ₁ σ₂ x₁ r →
    (σ₁.par σ₂ μ κ).ipv I h (x₁, r, .fresh) = σ₁.ipv I h x₁ + σ₂.ipv I (μ h) r

/-- **(P8-Z) on the Tick domain**: with one counted human, on the same products, the aggregates
add -/
def AxiomP8Z (P : PPObject K) : Prop :=
  ∀ (σ₁ σ₂ : TickSit K) (μ : σ₁.S.M → σ₂.S.M) (κ : σ₂.S.M → σ₁.S.M) (h : σ₁.S.M) (x₁ : σ₁.X)
    (r : σ₂.X), σ₁.Adm → σ₂.Adm → σ₁.ParAdm σ₂ μ κ → σ₁.humans = [h] →
    DecidedPair σ₁ σ₂ x₁ r →
    (σ₁.par σ₂ μ κ).ppv P (x₁, r, .fresh) = σ₁.ppv P x₁ + σ₂.ppv P r

/-- **(M13), (PE3) on the Tick domain**, as a claim: (A-I) with (I7-Z) and (I5a) give
`I = λ ld Σ C^ζ` with `ζ > 1` on every realised profile.  The argument (the change of step 2:
the inner function is first multiplicative on `(0, γ_h]`) is by hand. -/
def TickZ2 : Prop :=
  ∀ (C : GACObject ℝ) (I : IPObject ℝ) (f F : ℝ → ℝ),
    TickIPSumForm C I f F → AxiomI7Z I → AxiomI5aTick C I →
    ∃ lam ζ : ℝ, 0 < lam ∧ 1 < ζ ∧ ∀ (m : Multiset ℝ) (v : ℝ), TickIPAt C I m v →
      v = lam * Real.logb 2 (m.map fun a => a ^ ζ).sum

/-- **(M13), (P8-Z) on the Tick domain**, as a claim: with one counted human, if the aggregate is
a function of the individual power and (P8-Z) holds, the aggregate is `μ I`; under weak coverage
the individual powers fill the whole line -/
def TickP8Z : Prop :=
  ∀ (I : IPObject ℝ) (P : PPObject ℝ) (Ψ : ℝ → ℝ),
    (∀ (σ : TickSit ℝ) (h : σ.S.M) (x : σ.X), σ.Adm → σ.humans = [h] → σ.start x = true →
      σ.ppv P x = Ψ (σ.ipv I h x)) →
    AxiomI7Z I → AxiomP8Z P → ContinuousOn Ψ Set.univ →
    ∃ μ : ℝ, ∀ (σ : TickSit ℝ) (h : σ.S.M) (x : σ.X), σ.Adm → σ.humans = [h] →
      σ.start x = true → σ.ppv P x = μ * σ.ipv I h x

/-! ### Levels T and L, weighted by time -/

/-- **the values at the start states of a play with their durations**: the duration of a start
state is the time to the next one; the last (terminal) state counts one unit -/
def tickPairs {X : Type} (v : X → K) (t : X → ℤ) : List X → List (K × ℕ)
  | [] => []
  | [x] => [(v x, 1)]
  | x :: y :: l => (v x, (t y - t x).toNat) :: tickPairs v t (y :: l)

/-- **the tick sequence**: each value repeated once for each unit of time of its state; a state
of duration 0 contributes nothing -/
def ticks (ps : List (K × ℕ)) : List K := ps.flatMap fun p => List.replicate p.2 p.1

/-- **the values of P at the ticks of a play** (the instant reading of ruling 62, with waits of
0 or 1) -/
def tickSeq (P : PPObject K) (σ : TickSit K) (x : σ.X)
    (hist : List (Move σ.S σ.X)) : List K :=
  ticks (tickPairs (σ.ppv P) σ.t (σ.W.startSeq x hist))

/-- **trajectory-specific power against the pairs (value of P, duration), as far as the Tick
domain realises it**: some play of some admissible situation with counted humans has the pairs
`ps` and the value `v` of T -/
def TickTPAtW (P : PPObject K) (T : TPObject K) (ps : List (K × ℕ)) (v : K) : Prop :=
  ∃ (σ : TickSit K) (x : σ.X) (hist : List (Move σ.S σ.X)), σ.Adm ∧ σ.humans ≠ [] ∧
    σ.IsPlay x hist ∧ tickPairs (σ.ppv P) σ.t (σ.W.startSeq x hist) = ps ∧
    σ.tpv T x hist = v

/-- the same against the tick sequence -/
def TickTPAt (P : PPObject K) (T : TPObject K) (xs : List K) (v : K) :
    Prop :=
  ∃ ps, TickTPAtW P T ps v ∧ ticks ps = xs

/-- **(T1-w)**: T is one function of the pairs (value of P, duration) -/
def AxiomT1w (P : PPObject K) (T : TPObject K) : Prop :=
  ∀ (ps : List (K × ℕ)) (v v' : K), TickTPAtW P T ps v → TickTPAtW P T ps v' → v = v'

/-- **(T0-w)**: a state of duration 0 contributes nothing -/
def AxiomT0w (P : PPObject K) (T : TPObject K) : Prop :=
  ∀ (a b : List (K × ℕ)) (x v v' : K), TickTPAtW P T (a ++ (x, 0) :: b) v →
    TickTPAtW P T (a ++ b) v' → v = v'

/-- **(T2-w)**: strictly increasing in one tick value, continuous jointly in the tick values -/
def AxiomT2w (P : PPObject K) (T : TPObject K) : Prop :=
  (∀ (a b : List K) (x y v w : K), TickTPAt P T (a ++ x :: b) v →
    TickTPAt P T (a ++ y :: b) w → x < y → v < w) ∧
  (∀ (xs : List K) (v : K), TickTPAt P T xs v → ∀ ε : K, 0 < ε → ∃ δ : K, 0 < δ ∧
    ∀ (ys : List K) (v' : K), TickTPAt P T ys v' → NearList δ xs ys → |v' - v| < ε)

/-- **(T3-w)**: a common value at the same tick (the same time) can be replaced in both -/
def AxiomT3w (P : PPObject K) (T : TPObject K) : Prop :=
  ∀ (a b a' b' : List K) (z z' v w v' w' : K), a.length = a'.length →
    TickTPAt P T (a ++ z :: b) v → TickTPAt P T (a' ++ z :: b') w →
    TickTPAt P T (a ++ z' :: b) v' → TickTPAt P T (a' ++ z' :: b') w' →
    (v < w ↔ v' < w')

/-- **(T4-w)**: a final tick with a value that grows without bound changes T less and less -/
def AxiomT4w (P : PPObject K) (T : TPObject K) : Prop :=
  ∀ (xs : List K) (v : K), TickTPAt P T xs v → ∀ ε : K, 0 < ε → ∃ B : K,
    ∀ (y v' : K), TickTPAt P T (xs ++ [y]) v' → B < y → |v' - v| < ε

/-- **(T5-w)**: prepending a tick keeps the order -/
def AxiomT5w (P : PPObject K) (T : TPObject K) : Prop :=
  ∀ (xs ys : List K) (z a b a' b' : K), TickTPAt P T xs a → TickTPAt P T ys b →
    TickTPAt P T (z :: xs) a' → TickTPAt P T (z :: ys) b' → (a < b ↔ a' < b')

/-- **(T6-w)**: moving power to the first tick increases T -/
def AxiomT6w (P : PPObject K) (T : TPObject K) : Prop :=
  ∀ (zs : List K) (x y a b : K), x < y →
    TickTPAt P T (x :: y :: zs) a → TickTPAt P T (y :: x :: zs) b → a < b

/-- **(T7-w)**: shifting every tick value by `δ < 0` keeps the order -/
def AxiomT7w (P : PPObject K) (T : TPObject K) : Prop :=
  ∀ (xs ys : List K) (δ a b a' b' : K), δ < 0 → TickTPAt P T xs a → TickTPAt P T ys b →
    TickTPAt P T (xs.map fun x => x + δ) a' → TickTPAt P T (ys.map fun x => x + δ) b' →
    a < b → a' < b'

/-- **one unit of time at a state**: every play from `x` ends at the time of `x` plus 1, after
any events of duration 0 (the reading of "one-shot" of ruling 56) -/
def OneUnitAt (σ : TickSit K) (x : σ.X) : Prop :=
  ∀ hist, σ.IsPlay x hist → σ.t (EventGameForm.endState x hist) = σ.t x + 1

/-- the moves of component 1 in a history of the race product, as moves of component 1 (the end
of its part of a joint event lands at the state stored in the phase) -/
def parHist₁ {S₁ S₂ : GameSig} {X₁ X₂ : Type} {κ : S₂.M → S₁.M}
    (hist : List (Move (GameSig.par S₁ S₂ κ) (ParState S₁ S₂ X₁ X₂))) : List (Move S₁ X₁) :=
  hist.filterMap fun m => match m.e, m.a with
    | .inl e, .inl a => some ⟨m.src.1, e, m.y.1, a, match m.dst.2.2 with
        | .jointMid new _ => new
        | _ => m.dst.1⟩
    | _, _ => none

/-- the moves of component 2 in a history of the race product -/
def parHist₂ {S₁ S₂ : GameSig} {X₁ X₂ : Type} {κ : S₂.M → S₁.M}
    (hist : List (Move (GameSig.par S₁ S₂ κ) (ParState S₁ S₂ X₁ X₂))) : List (Move S₂ X₂) :=
  hist.filterMap fun m => match m.e, m.a with
    | .inr e, .inr a => some ⟨m.src.2.1, e, m.y.2.1, a, m.dst.2.1⟩
    | _, _ => none

/-- **(T8-w)**: with one counted human, two components of one unit of time at their states, at
the same time, and an admissible race product with weak coverage at the start states of its plays
from the pair: T of a play of the product is the sum of T of the two component plays -/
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

/-- **(L5-w)**: under the conditions of (T8-w), L at the pair of states is the sum -/
def AxiomL5w (L : LPObject K) : Prop :=
  ∀ (σ₁ σ₂ : TickSit K) (μ : σ₁.S.M → σ₂.S.M) (κ : σ₂.S.M → σ₁.S.M) (h : σ₁.S.M) (x₁ : σ₁.X)
    (x₂ : σ₂.X), σ₁.Adm → σ₂.Adm → σ₁.ParAdm σ₂ μ κ →
    WeakCoverage (σ₁.par σ₂ μ κ).W (σ₁.par σ₂ μ κ).H (σ₁.par σ₂ μ κ).π σ₁.humans
      ((σ₁.par σ₂ μ κ).playStarts (x₁, x₂, .fresh)) → σ₁.humans = [h] →
    σ₂.humans = [μ h] → OneUnitAt σ₁ x₁ → OneUnitAt σ₂ x₂ → σ₁.t x₁ = σ₂.t x₂ →
    (σ₁.par σ₂ μ κ).lpv L (x₁, x₂, .fresh) = σ₁.lpv L x₁ + σ₂.lpv L x₂

/-! ### Time refinement -/

/-- the humans' policies transported to the model with inserted copies: the single action `ah`
at an inserted round, the old policy elsewhere -/
def TickModel.insertHumanPolicy {K : Type} [One K] {n : ℕ} {St Ah : Type} (A : St → Bool)
    (πh : Fin n → St → FinDist K Ah) (ah : Ah) : Fin n → St × Bool → FinDist K Ah :=
  fun h x => if TickModel.refined A x then FinDist.pure ah else πh h x.1

/-- **(R0), the candidate axiom of time refinement, for the insertion** (ruling 62): in the model
with a copy of duration 0 inserted before the states `A`, with the transported policies, the
capability, individual power and aggregate at a state and at its copy are those at the state in
the original, and so is L at the state.  The part at level T is not stated (see the choices). -/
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
start states conflicts with splitting, which the instant reading of ruling 62 avoids. -/
theorem FindingSplitConflict (ψ : K → K) (hψ : StrictMono ψ) (h1 : ψ 1 < 1) :
    ψ (ψ 1) < ψ 1 :=
  hψ h1

end SafeAgents
