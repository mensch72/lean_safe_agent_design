import Trial.Power.SemiMarkovModel
import Trial.Power.TickReadings
import Trial.Parallel.SemiMarkovProduct
import Trial.Power.Axioms.Parallel

/-!
# Trial: the readings of part (e) on the SemiMarkov domain (plan tasks 2.20 and 2.1 (b))

The specification is `notes/semi-markov-domain.md`, Sections 6, 8.4, 11.4 and 11.5, with rulings
84 and 85.  The readings are predicates on the general objects of `Trial/Power/Objects.lean`, as
on the Tick domain (`Trial/Power/TickReadings.lean`), over two kinds of situations: those of the
SemiMarkov domain (`SemiMarkovSit`: a model with the witnesses of `IsSemiMarkov` and the robot's
profile) and the timed ones (`TimedSit`: with the time in the state and the event times, in the
scalars, and `EventGameForm.Timed` in the admissibility).  The readings that read times are on
`TimedSit`; the others on `SemiMarkovSit`.  Weak coverage is asked at given states
(`AdmAt`), at the start states of a member (`Adm`) and at `parFreshStart` for a race product
(`ParAdm`), as on the Tick domain since the fix of 14 December 2026.  The objects stay at the
finite family of laws (ruling 85 (a)).

**Unit weights** (ruling 85 (b)).  The SemiMarkov domain asks positive weights; the unweighted
readings of the levels P, T and L (the paper's) ask unit weights of the situations they read
(`SemiMarkovSit.Unit`); the weighted forms are those of `Trial/Power/Axioms/Weighted.lean`.

**Two readings of T** (ruling 85 (c)).  The per-event reading (suffix `Ev`) reads the pairs of
the value of P at a start state and the duration of its event (`eventPairs`); the instant reading
(suffix `Inst`) reads P at the instant states inside the waits.  Every axiom of the levels T and
L says which reading it is stated for; L reads T, so its axioms take the suffix of the reading of
T that they read.

## What is here

* The situations: `SemiMarkovSit` (`AdmAt`, `Adm`, `Unit`, `target`, `IsGoal`, `law`,
  `plainLaw`, `capv`, `ipv`, `ppv`, `tpv`, `lpv`, `IsPlay`, `playStarts`), `TimedSit` (`AdmAt`,
  `Adm`, `hitTimeLaw`, `nextLaw`, `EventDuration`, `AttainedNow`, `par`, `ParAdm`,
  `startTimesLaw`, `SplitOf`); `EventGameForm.hitTimeIn` (the hitting time in the scalars).
* Level C: `SMGACStep`, `AxiomC1cSM`, `AxiomC2aSM`, `AxiomC3SM`, `AxiomC3tSM`, `AxiomC4aSM`,
  `AxiomC4tSM`, `AxiomC5aSM`, `SMGACForm` (with `Real.rpow`); `FindingC3StatesC1cSM`,
  `FindingC4aC3tSM`, `SMFirstTheoremGAC` (the claim (S4)).
* Levels I and P: `SMIPAt`, `AxiomI1aSM`, `AxiomI2aSM`, `AxiomI4bSM`, `AxiomI5aSM`,
  `AxiomI6aSM`, `AxiomI6nSM`, `ScaledRealisedSM`, `SMIPSumForm`, `FindingI6nI2aSM`,
  `FindingI6aPowerSM`, `AxiomI6dSM` (a sure wait of every duration, `AxiomI6D` on
  `semiMarkovDomain`), `FindingI6dPowerSM` (the claim (S5)); `SMPPAt`, `AxiomP5aSM`,
  `SMPPSumForm`, `FindingP5aExpSM`.
* Products: `DecidedPairSM`, `AxiomI7ZSM`, `AxiomP8ZSM`, `SMZ2`, `SMP8Z`.
* Levels T and L, per event: `eventPairs`, `SMTPAtEv`; `AxiomT1wEv`, `AxiomT0wEv`,
  `AxiomTMergeEv`, `OneEventAt`, `AxiomT8wEv`, `AxiomL5wEv`; instant: `AxiomR0SplitInst`,
  `AxiomL0SplitInst`.  The readings (T2) to (T8) and (L5) on paths of P under the instant reading
  are not stated (the specification, Section 6.3, an open item).
* Refinement: `AxiomR0SM` (the insertion of `SemiMarkovModel.insertCopy`, at the levels C, I, P
  and L), `FindingSplitConflictSM` (M11).
* The concrete forms, over ℝ (`SMConcrete`): `smC`, `smIP`, `aggr`, `smPP`, `evFold`, `tv`,
  `smTPEv`, `fixedDur?`, `instCap`, `instP`, `expWeight`, `instTerm`, `smTPInst`, `smLP`: the
  paper's formulas on the general layer, the durations read from the laws through weights on laws
  (Section 11.4 of the specification).

## Statements

* Proved: `FindingSplitConflictSM`.
* Stated, without proof: `FindingC3StatesC1cSM`, `FindingC4aC3tSM`.
* Stated as propositions: `SMFirstTheoremGAC`, `FindingI6nI2aSM`, `FindingI6aPowerSM`,
  `FindingI6dPowerSM`, `FindingP5aExpSM`, `SMZ2`, `SMP8Z`.

## Choices to revisit

* `AxiomR0SplitInst` is stated on the laws of T and of the start states over the plays
  (`TimedSit.SplitOf`), since the image of a play in the model with a split wait is not defined.
* (C1c) is read on timed situations; the reading without time through the Laplace transform (the
  specification, Section 6.1) is not stated.
* `smTPInst` reads a wait as instants only where its law is one fixed piece; another law (a
  clock) contributes its per-event term.
-/

namespace SafeAgents

/-! ### The situations -/

/-- **a situation of the SemiMarkov domain**: a world model and a record of listed state-set
goals, with the witnesses of `IsSemiMarkov` (the robot, the counted humans, the start states), and
the robot's profile -/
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
  /-- the record -/
  H : HumanModel S (GoalSet Γ Γ X K) Γ X K
  /-- the robot -/
  r : S.M
  /-- the counted humans -/
  humans : List S.M
  /-- the start states -/
  start : X → Bool
  /-- the robot's planned profile -/
  π : Profile S K

attribute [instance] SemiMarkovSit.decX

/-- **a timed situation**: a situation of the SemiMarkov domain with the time in the state and the
event times, in the scalars -/
structure TimedSit (K : Type) extends SemiMarkovSit K where
  /-- the time in the state -/
  t : X → K
  /-- the event times -/
  τ : X → K

namespace EventGameForm

variable {S : GameSig} {X K D : Type}

/-- **the hitting time** of a target along a history from `x`, in the scalars: the time, counted
from that of `x`, of the first start state in the target; `none` if there is none -/
def hitTimeIn [Sub K] (G : EventGameForm S X K D) (t : X → K) (g : X → Bool) (x : X)
    (hist : List (Move S X)) : Option K :=
  ((G.startSeq x hist).find? g).map fun y => t y - t x

end EventGameForm

namespace SemiMarkovSit

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- **an admissible situation, with weak coverage at the states `wc`** -/
def AdmAt (σ : SemiMarkovSit K) (wc : σ.X → Bool) : Prop :=
  IsSemiMarkov σ.W σ.H σ.r σ.humans σ.start ∧ σ.π.IsPolicy ∧
    WeakCoverage σ.W σ.H σ.π σ.humans wc

/-- **an admissible situation**: weak coverage at the start states -/
def Adm (σ : SemiMarkovSit K) : Prop := σ.AdmAt σ.start

/-- **unit weights**: the counted players stand for one human each (the paper's readings) -/
def Unit (σ : SemiMarkovSit K) : Prop := σ.H.UnitWeights

/-- the set of states of the goal `g` of `h` -/
def target (σ : SemiMarkovSit K) (h : σ.S.M) (g : σ.Γ) : σ.X → Bool :=
  ((σ.H.goals h).meaning g).reachTarget

/-- the goal `g` is a goal of the counted human `h` -/
def IsGoal (σ : SemiMarkovSit K) (h : σ.S.M) (g : σ.Γ) : Prop :=
  h ∈ σ.humans ∧ (σ.H.goals h).carrier g

/-- the law of the histories from `x` when `h` pursues `g` -/
def law (σ : SemiMarkovSit K) (h : σ.S.M) (g : σ.Γ) (x : σ.X) :
    FinDist K (List (Move σ.S σ.X)) :=
  σ.W.pathLawFrom (σ.H.aimed σ.W.toEventGameForm σ.π h g) x

/-- the law of the histories from `x` when nobody's goal is conditioned on -/
def plainLaw (σ : SemiMarkovSit K) (x : σ.X) : FinDist K (List (Move σ.S σ.X)) :=
  σ.W.pathLawFrom (σ.H.plain σ.W.toEventGameForm σ.π) x

/-- the capability of an object in the situation -/
def capv (σ : SemiMarkovSit K) (C : GACObject K) (h : σ.S.M) (g : σ.Γ) (x : σ.X) : K :=
  C.val σ.W σ.H σ.π h g x

/-- the individual power of an object in the situation -/
def ipv (σ : SemiMarkovSit K) (I : IPObject K) (h : σ.S.M) (x : σ.X) : K :=
  I.val σ.W σ.H σ.π h x

/-- the present aggregate power of an object, over the counted humans -/
def ppv (σ : SemiMarkovSit K) (P : PPObject K) (x : σ.X) : K :=
  P.val σ.W σ.H σ.π σ.H.relevant x

/-- the trajectory-specific aggregate power of an object along a history -/
def tpv (σ : SemiMarkovSit K) (T : TPObject K) (x : σ.X) (hist : List (Move σ.S σ.X)) : K :=
  T.val σ.W σ.H σ.π σ.H.relevant x hist

/-- the long-term aggregate power of an object; the paths are generated by the same profile -/
def lpv (σ : SemiMarkovSit K) (L : LPObject K) (x : σ.X) : K :=
  L.val σ.W σ.H σ.π σ.π σ.H.relevant x

/-- `hist` is a play from the start state `x` -/
def IsPlay (σ : SemiMarkovSit K) (x : σ.X) (hist : List (Move σ.S σ.X)) : Prop :=
  σ.start x = true ∧ σ.W.IsHistory x hist ∧
    σ.W.isTerminal (EventGameForm.endState x hist) = true

open Classical in
/-- the start states on the plays from `x` -/
noncomputable def playStarts (σ : SemiMarkovSit K) (x : σ.X) : σ.X → Bool := fun y =>
  decide (∃ hist, σ.IsPlay x hist ∧ y ∈ σ.W.startSeq x hist)

end SemiMarkovSit

namespace TimedSit

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- **an admissible timed situation, with weak coverage at the states `wc`**: admissible as a
situation of the SemiMarkov domain, and timed -/
def AdmAt (σ : TimedSit K) (wc : σ.X → Bool) : Prop :=
  σ.toSemiMarkovSit.AdmAt wc ∧ σ.W.toEventGameForm.Timed WaitLaw.fixed σ.t σ.τ

/-- **an admissible timed situation**: weak coverage at the start states -/
def Adm (σ : TimedSit K) : Prop := σ.AdmAt σ.start

/-- the law of the hitting time of the goal `g` of `h` from `x` -/
def hitTimeLaw (σ : TimedSit K) (h : σ.S.M) (g : σ.Γ) (x : σ.X) : FinDist K (Option K) :=
  (σ.law h g x).map (σ.W.hitTimeIn σ.t (σ.target h g) x)

/-- the law of the next start state from `x` when `h` pursues `g` -/
def nextLaw (σ : TimedSit K) (h : σ.S.M) (g : σ.Γ) (x : σ.X) : FinDist K σ.X :=
  (σ.law h g x).map fun hist => ((hist.find? fun m => σ.W.wp m.e m.y).map Move.dst).getD x

/-- the event from a start state has the duration `d` -/
def EventDuration (σ : TimedSit K) (x : σ.X) (d : K) : Prop :=
  ∀ p, (σ.W.pre x).Charges p → σ.τ p.2 - σ.t x = d

/-- the goal is attained surely at the present time -/
def AttainedNow (σ : TimedSit K) (h : σ.S.M) (g : σ.Γ) (x : σ.X) : Prop :=
  ∀ o, (σ.hitTimeLaw h g x).Charges o → o = some 0

/-- **the race product of two timed situations** along a matching, with the witnesses
`parStart`, `parTime`, `parEventTime` and the product profile -/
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

/-- **an admissible race product**: weak coverage at `parFreshStart` -/
def ParAdm (σ₁ σ₂ : TimedSit K) (μ : σ₁.S.M → σ₂.S.M) (κ : σ₂.S.M → σ₁.S.M) : Prop :=
  (σ₁.par σ₂ μ κ).AdmAt (parFreshStart σ₁.start σ₂.start)

/-- **the law of the start states with their times** along the plays from `x`, when nobody's
goal is conditioned on -/
def startTimesLaw (σ : TimedSit K) (x : σ.X) : FinDist K (List (σ.X × K)) :=
  (σ.plainLaw x).map fun hist => (σ.W.startSeq x hist).map fun y => (y, σ.t y)

/-- **`σ'` splits waits of `σ`**: the states of `σ` are states of `σ'` along `ι`, with their
times; the other states of `σ'` (`new`) lie inside the waits of `σ`; and the law of the start
states with their times along the plays from `ι x`, the new states left out, is that from `x`
carried along `ι` -/
def SplitOf (σ σ' : TimedSit K) (ι : σ.X → σ'.X) (new : σ'.X → Bool) : Prop :=
  (∀ x, σ'.t (ι x) = σ.t x) ∧ (∀ x, new (ι x) = false) ∧
  (∀ x, σ.start x = true → σ'.start (ι x) = true) ∧
  ∀ x, σ.start x = true →
    ((σ'.startTimesLaw (ι x)).map fun l => l.filter fun p => !new p.1).toFinsupp
      = ((σ.startTimesLaw x).map fun l => l.map fun p => (ι p.1, p.2)).toFinsupp

end TimedSit

/-- **a model of the type `SemiMarkovModel` as a situation**, with the witnesses of
`toWorld_isSemiMarkov` and the profile of the robot's policy -/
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
domain realises it -/
def SMGACStep (C : GACObject K) (d : K) (ℓ : Meas K K) (c : K) : Prop :=
  ∃ (σ : TimedSit K) (h : σ.S.M) (g : σ.Γ) (x : σ.X), σ.Adm ∧ σ.IsGoal h g ∧
    σ.start x = true ∧ σ.target h g x = false ∧ σ.W.isTerminal x = false ∧
    σ.EventDuration x d ∧ valueLaw (σ.nextLaw h g x) (σ.capv C h g) = ℓ ∧
    σ.capv C h g x = c

/-- **(C1c) on the timed part**: the capability depends only on the law of the hitting time -/
def AxiomC1cSM (C : GACObject K) : Prop :=
  ∀ (σ₁ : TimedSit K) (h₁ : σ₁.S.M) (g₁ : σ₁.Γ) (x₁ : σ₁.X) (σ₂ : TimedSit K) (h₂ : σ₂.S.M)
    (g₂ : σ₂.Γ) (x₂ : σ₂.X), σ₁.Adm → σ₂.Adm → σ₁.IsGoal h₁ g₁ → σ₂.IsGoal h₂ g₂ →
    σ₁.start x₁ = true → σ₂.start x₂ = true →
    (σ₁.hitTimeLaw h₁ g₁ x₁).toFinsupp = (σ₂.hitTimeLaw h₂ g₂ x₂).toFinsupp →
    σ₁.capv C h₁ g₁ x₁ = σ₂.capv C h₂ g₂ x₂

/-- **(C2a)**: the capability is 0 exactly where the goal is reached with probability 0 -/
def AxiomC2aSM (C : GACObject K) : Prop :=
  ∀ (σ : SemiMarkovSit K) (h : σ.S.M) (g : σ.Γ) (x : σ.X), σ.Adm → σ.IsGoal h g →
    σ.start x = true →
    (σ.capv C h g x = 0 ↔
      ¬ 0 < σ.H.cap σ.W.toEventGameForm (fun _ => 1) σ.π h (fun _ _ => 0) g x)

/-- **(C3) read at states**: in the goal the capability is 1, outside it below 1 -/
def AxiomC3SM (C : GACObject K) : Prop :=
  ∀ (σ : SemiMarkovSit K) (h : σ.S.M) (g : σ.Γ) (x : σ.X), σ.Adm → σ.IsGoal h g →
    σ.start x = true →
    (σ.target h g x = true → σ.capv C h g x = 1) ∧
    (σ.target h g x = false → σ.capv C h g x < 1)

/-- **(C3-t), (C3) read in time**: 1 where the goal is attained surely now, below 1 elsewhere -/
def AxiomC3tSM (C : GACObject K) : Prop :=
  ∀ (σ : TimedSit K) (h : σ.S.M) (g : σ.Γ) (x : σ.X), σ.Adm → σ.IsGoal h g →
    σ.start x = true →
    (σ.AttainedNow h g x → σ.capv C h g x = 1) ∧
    (¬ σ.AttainedNow h g x → σ.capv C h g x < 1)

/-- **(C4a)**: one dependence on the law of the next capability, whatever the duration -/
def AxiomC4aSM (C : GACObject K) : Prop :=
  ∀ (d d' : K) (ℓ : Meas K K) (c c' : K), SMGACStep C d ℓ c → SMGACStep C d' ℓ c' → c = c'

/-- **(C4-t)**: one dependence for each duration -/
def AxiomC4tSM (C : GACObject K) : Prop :=
  ∀ (d : K) (ℓ : Meas K K) (c c' : K), SMGACStep C d ℓ c → SMGACStep C d ℓ c' → c = c'

/-- **(C5a)**, for each duration: strictly increasing and continuous for the Lévy distance -/
def AxiomC5aSM (C : GACObject K) : Prop :=
  ∀ d : K,
    (∀ (ℓ ℓ' : Meas K K) (c c' : K), SMGACStep C d ℓ c → SMGACStep C d ℓ' c' →
      RaisesLaw ℓ ℓ' → c < c') ∧
    (∀ (ℓ : Meas K K) (c : K), SMGACStep C d ℓ c → ∀ ε : K, 0 < ε → ∃ δ : K, 0 < δ ∧
      ∀ (ℓ' : Meas K K) (c' : K), SMGACStep C d ℓ' c' → NearLaw δ ℓ ℓ' → |c' - c| < ε)

/-- **the form of (S4)**: `f (C(x)) = E a^(τ_g − t(x))` with a real exponent (no hit counts 0) -/
def SMGACForm (C : GACObject ℝ) : Prop :=
  ∃ (f : ℝ → ℝ) (a : ℝ), ContinuousOn f (Set.Icc 0 1) ∧ StrictMonoOn f (Set.Icc 0 1) ∧
    f 0 = 0 ∧ f 1 = 1 ∧ 0 < a ∧ a < 1 ∧
    ∀ (σ : TimedSit ℝ) (h : σ.S.M) (g : σ.Γ) (x : σ.X), σ.Adm → σ.IsGoal h g →
      σ.start x = true →
      f (σ.capv C h g x) = (σ.hitTimeLaw h g x).expect fun o => match o with
        | some k => Real.rpow a k
        | none => 0

/-- **(M2) on the timed part**: (C1c) and the strict part of (C3) read at states conflict -/
theorem FindingC3StatesC1cSM (C : GACObject K) :
    AxiomC1cSM C → ¬ AxiomC3SM C := by
  sorry

/-- **(M3) on the timed part**: (C4a) conflicts with (C3-t) -/
theorem FindingC4aC3tSM (C : GACObject K) :
    AxiomC4aSM C → ¬ AxiomC3tSM C := by
  sorry

/-- **(S4), the first theorem at level C on the timed part**, as a claim; it needs the events of
every duration that the domain has -/
def SMFirstTheoremGAC : Prop :=
  ∀ (C : GACObject ℝ), AxiomC1cSM C → AxiomC2aSM C → AxiomC3tSM C → AxiomC4tSM C →
    AxiomC5aSM C → SMGACForm C

/-! ### Level I -/

/-- **individual power against the profile of capabilities**, as far as the domain realises it -/
def SMIPAt (C : GACObject K) (I : IPObject K) (m : Multiset K) (v : K) : Prop :=
  ∃ (σ : SemiMarkovSit K) (h : σ.S.M) (x : σ.X) (goals : List σ.Γ) (tg : σ.Γ → σ.X → Bool)
    (vol : σ.Γ → K), σ.Adm ∧ h ∈ σ.humans ∧ σ.H.goals h = GoalSet.listed goals tg vol ∧
    goals.Nodup ∧ σ.start x = true ∧
    ((goals.map fun g => σ.capv C h g x : List K) : Multiset K) = m ∧ σ.ipv I h x = v

/-- **(I1a)**: equal realised profiles give equal power -/
def AxiomI1aSM (C : GACObject K) (I : IPObject K) : Prop :=
  ∀ (m : Multiset K) (v v' : K), SMIPAt C I m v → SMIPAt C I m v' → v = v'

/-- **(I2a)**: strictly increasing in one entry, continuous jointly -/
def AxiomI2aSM (C : GACObject K) (I : IPObject K) : Prop :=
  (∀ (r : Multiset K) (x y v w : K), SMIPAt C I (x ::ₘ r) v → SMIPAt C I (y ::ₘ r) w →
    x < y → v < w) ∧
  (∀ (m : Multiset K) (v : K), SMIPAt C I m v → ∀ ε : K, 0 < ε → ∃ δ : K, 0 < δ ∧
    ∀ (m' : Multiset K) (v' : K), SMIPAt C I m' v' → NearProfile δ m m' → |v' - v| < ε)

/-- **(I4b)**: one more entry 0 does not change the power -/
def AxiomI4bSM (C : GACObject K) (I : IPObject K) : Prop :=
  ∀ (m : Multiset K) (v v' : K), SMIPAt C I m v → SMIPAt C I (0 ::ₘ m) v' → v = v'

/-- **(I5a)**: moving capability to a more attainable goal increases power -/
def AxiomI5aSM (C : GACObject K) (I : IPObject K) : Prop :=
  ∀ (r : Multiset K) (x y δ v₁ v₂ : K), x < y → 0 < δ →
    SMIPAt C I (x ::ₘ y ::ₘ r) v₁ → SMIPAt C I ((x - δ) ::ₘ (y + δ) ::ₘ r) v₂ → v₁ < v₂

/-- **(I6a)**, on states: every capability scaled by `γ` keeps the order of the powers -/
def AxiomI6aSM (C : GACObject K) (I : IPObject K) : Prop :=
  ∀ (σ : SemiMarkovSit K) (h : σ.S.M) (x₁ x₂ : σ.X) (σ' : SemiMarkovSit K) (h' : σ'.S.M)
    (x₁' x₂' : σ'.X) (γ : K), σ.Adm → σ'.Adm → h ∈ σ.humans → h' ∈ σ'.humans → 0 < γ → γ < 1 →
    (∀ g, (σ.H.goals h).carrier g → σ.capv C h g x₁ = γ * σ.capv C h g x₂) →
    (∀ g, (σ'.H.goals h').carrier g → σ'.capv C h' g x₁' = γ * σ'.capv C h' g x₂') →
    σ.ipv I h x₂ < σ'.ipv I h' x₂' → σ.ipv I h x₁ < σ'.ipv I h' x₁'

/-- **(I6n)**: the scaling acts on the entries below 1 only -/
def AxiomI6nSM (C : GACObject K) (I : IPObject K) : Prop :=
  ∀ (k k' : ℕ) (x x' : Multiset K) (γ v v' w w' : K), 0 < γ → γ < 1 →
    (∀ a ∈ x, a < 1) → (∀ a ∈ x', a < 1) →
    SMIPAt C I (Multiset.replicate k 1 + x) v →
    SMIPAt C I (Multiset.replicate k' 1 + x') v' →
    SMIPAt C I (Multiset.replicate k 1 + x.map fun a => γ * a) w →
    SMIPAt C I (Multiset.replicate k' 1 + x'.map fun a => γ * a) w' →
    v < v' → w < w'

/-- scaled profiles are realised -/
def ScaledRealisedSM (C : GACObject K) (I : IPObject K) : Prop :=
  ∀ (m : Multiset K) (v γ : K), SMIPAt C I m v → 0 < γ → γ < 1 →
    ∃ w, SMIPAt C I (m.map fun a => γ * a) w

/-- the additive form (A-I) on the domain -/
def SMIPSumForm (C : GACObject ℝ) (I : IPObject ℝ) (f F : ℝ → ℝ) : Prop :=
  ContinuousOn f (Set.Icc 0 1) ∧ f 0 = 0 ∧ StrictMono F ∧
    ∀ (m : Multiset ℝ) (v : ℝ), SMIPAt C I m v → v = F (m.map f).sum

/-- **(M7) on the domain**, as a claim: (I6n) conflicts with (I2a) -/
def FindingI6nI2aSM : Prop :=
  ∀ (C : GACObject ℝ) (I : IPObject ℝ), AxiomI1aSM C I → AxiomI4bSM C I →
    ScaledRealisedSM C I →
    (∀ y : ℝ, 0 < y → y < 1 → ∃ v, SMIPAt C I {1, y, y} v) →
    (∃ v, SMIPAt C I {1, 1, 1} v) → (∃ v, SMIPAt C I {1, 1} v) →
    ¬ (AxiomI2aSM C I ∧ AxiomI6nSM C I)

/-- **(M8) at level I on the domain**, as a claim: (I6a) with (A-I) gives the power form -/
def FindingI6aPowerSM : Prop :=
  ∀ (C : GACObject ℝ) (I : IPObject ℝ) (f F : ℝ → ℝ),
    SMIPSumForm C I f F → AxiomI6aSM C I → ScaledRealisedSM C I →
    (∀ y : ℝ, 0 < y → y ≤ 1 → ∃ v, SMIPAt C I {y} v) →
    ∃ α ζ : ℝ, 0 < ζ ∧ ∀ x ∈ Set.Icc (0 : ℝ) 1, f x = α * x ^ ζ

/-- **(I6d) on the domain**: a sure wait of every duration `d ≥ 0` keeps the order of the
powers (`AxiomI6D` of the general layer on `semiMarkovDomain`) -/
def AxiomI6dSM (I : IPObject K) : Prop := AxiomI6D I (semiMarkovDomain K)

/-- **(S5)**, as a claim: with (A-I), (I6d) and the sure waits of every duration whose factors
fill `(0, 1]`, the inner function is a power -/
def FindingI6dPowerSM : Prop :=
  ∀ (C : GACObject ℝ) (I : IPObject ℝ) (f F : ℝ → ℝ),
    SMIPSumForm C I f F → AxiomI6dSM I →
    (∀ y : ℝ, 0 < y → y ≤ 1 → ∃ v, SMIPAt C I {y} v) →
    ∃ α ζ : ℝ, 0 < ζ ∧ ∀ x ∈ Set.Icc (0 : ℝ) 1, f x = α * x ^ ζ

/-! ### Level P (unit weights) -/

/-- **present aggregate power against the profile of individual powers**, in situations with unit
weights -/
def SMPPAt (I : IPObject K) (P : PPObject K) (m : Multiset K) (v : K) : Prop :=
  ∃ (σ : SemiMarkovSit K) (x : σ.X), σ.Adm ∧ σ.Unit ∧ σ.humans ≠ [] ∧ σ.start x = true ∧
    ((σ.humans.map fun h => σ.ipv I h x : List K) : Multiset K) = m ∧ σ.ppv P x = v

/-- **(P5a)**, on states, with unit weights -/
def AxiomP5aSM (C : GACObject K) (P : PPObject K) : Prop :=
  ∀ (σ : SemiMarkovSit K) (x₁ x₂ : σ.X) (σ' : SemiMarkovSit K) (x₁' x₂' : σ'.X) (γ : K),
    σ.Adm → σ'.Adm → σ.Unit → σ'.Unit → σ.humans ≠ [] → σ'.humans ≠ [] → 0 < γ → γ < 1 →
    (∀ h ∈ σ.humans, ∀ g, (σ.H.goals h).carrier g →
      σ.capv C h g x₁ = γ * σ.capv C h g x₂) →
    (∀ h ∈ σ'.humans, ∀ g, (σ'.H.goals h).carrier g →
      σ'.capv C h g x₁' = γ * σ'.capv C h g x₂') →
    σ.ppv P x₂ < σ'.ppv P x₂' → σ.ppv P x₁ < σ'.ppv P x₁'

/-- the additive form (A-P) on the domain -/
def SMPPSumForm (I : IPObject ℝ) (P : PPObject ℝ) (f F : ℝ → ℝ) : Prop :=
  StrictMono F ∧ ∀ (m : Multiset ℝ) (v : ℝ), SMPPAt I P m v → v = F (m.map f).sum

/-- **(M8) at level P on the domain**, as a claim -/
def FindingP5aExpSM : Prop :=
  ∀ (C : GACObject ℝ) (I : IPObject ℝ) (P : PPObject ℝ) (f F : ℝ → ℝ),
    SMPPSumForm I P f F → AxiomP5aSM C P →
    (∀ (m : Multiset ℝ) (v δ : ℝ), SMPPAt I P m v → δ < 0 →
      ∃ w, SMPPAt I P (m.map fun a => a + δ) w) →
    ∃ a b r : ℝ, a ≠ 0 ∧ ((∀ x, f x = a * x + b) ∨ ∀ x, f x = a * Real.exp (r * x) + b)

/-! ### (I7-Z), (PE3) and (P8-Z) on the timed part -/

/-- the states of the proviso of (PE2): component 2 decided at once at `r`, component 1's next
event of a positive duration `d`, at the same time -/
def DecidedPairSM (σ₁ σ₂ : TimedSit K) (x₁ : σ₁.X) (r : σ₂.X) (d : K) : Prop :=
  0 < d ∧ σ₁.start x₁ = true ∧ σ₂.start r = true ∧ σ₁.t x₁ = σ₂.t r ∧
    σ₁.EventDuration x₁ d ∧ σ₂.EventDuration r 0 ∧ σ₂.W.isTerminal r = false ∧
    ∀ m, σ₂.W.IsMove m → m.src = r → σ₂.W.isTerminal m.dst = true

/-- **(I7-Z) on the timed part**: on an admissible race product, at the states of the proviso, the
individual powers add -/
def AxiomI7ZSM (I : IPObject K) : Prop :=
  ∀ (σ₁ σ₂ : TimedSit K) (μ : σ₁.S.M → σ₂.S.M) (κ : σ₂.S.M → σ₁.S.M) (h : σ₁.S.M) (x₁ : σ₁.X)
    (r : σ₂.X) (d : K), σ₁.Adm → σ₂.Adm → σ₁.ParAdm σ₂ μ κ → h ∈ σ₁.humans →
    DecidedPairSM σ₁ σ₂ x₁ r d →
    (σ₁.par σ₂ μ κ).ipv I h (x₁, r, .fresh) = σ₁.ipv I h x₁ + σ₂.ipv I (μ h) r

/-- **(P8-Z) on the timed part**: with one counted human and unit weights the aggregates add -/
def AxiomP8ZSM (P : PPObject K) : Prop :=
  ∀ (σ₁ σ₂ : TimedSit K) (μ : σ₁.S.M → σ₂.S.M) (κ : σ₂.S.M → σ₁.S.M) (h : σ₁.S.M) (x₁ : σ₁.X)
    (r : σ₂.X) (d : K), σ₁.Adm → σ₂.Adm → σ₁.ParAdm σ₂ μ κ → σ₁.Unit → σ₂.Unit →
    σ₁.humans = [h] → DecidedPairSM σ₁ σ₂ x₁ r d →
    (σ₁.par σ₂ μ κ).ppv P (x₁, r, .fresh) = σ₁.ppv P x₁ + σ₂.ppv P r

/-- **(M13), (PE3) on the domain**, as a claim -/
def SMZ2 : Prop :=
  ∀ (C : GACObject ℝ) (I : IPObject ℝ) (f F : ℝ → ℝ),
    SMIPSumForm C I f F → AxiomI7ZSM I → AxiomI5aSM C I →
    ∃ lam ζ : ℝ, 0 < lam ∧ 1 < ζ ∧ ∀ (m : Multiset ℝ) (v : ℝ), SMIPAt C I m v →
      v = lam * Real.logb 2 (m.map fun a => a ^ ζ).sum

/-- **(M13), (P8-Z) on the domain**, as a claim -/
def SMP8Z : Prop :=
  ∀ (I : IPObject ℝ) (P : PPObject ℝ) (Ψ : ℝ → ℝ),
    (∀ (σ : SemiMarkovSit ℝ) (h : σ.S.M) (x : σ.X), σ.Adm → σ.Unit → σ.humans = [h] →
      σ.start x = true → σ.ppv P x = Ψ (σ.ipv I h x)) →
    AxiomI7ZSM I → AxiomP8ZSM P → ContinuousOn Ψ Set.univ →
    ∃ μ : ℝ, ∀ (σ : SemiMarkovSit ℝ) (h : σ.S.M) (x : σ.X), σ.Adm → σ.Unit →
      σ.humans = [h] → σ.start x = true → σ.ppv P x = μ * σ.ipv I h x

/-! ### Levels T and L: the per-event reading -/

/-- **the values at the start states of a play with the durations of their events**: the
duration of a start state is the time to the next one; the last (terminal) state counts one unit -/
def eventPairs {X : Type} (v t : X → K) : List X → List (K × K)
  | [] => []
  | [x] => [(v x, 1)]
  | x :: y :: l => (v x, t y - t x) :: eventPairs v t (y :: l)

/-- **trajectory-specific power against the event pairs**, as far as the timed part with unit
weights realises it -/
def SMTPAtEv (P : PPObject K) (T : TPObject K) (ps : List (K × K)) (v : K) : Prop :=
  ∃ (σ : TimedSit K) (x : σ.X) (hist : List (Move σ.S σ.X)), σ.Adm ∧ σ.Unit ∧
    σ.humans ≠ [] ∧ σ.IsPlay x hist ∧ eventPairs (σ.ppv P) σ.t (σ.W.startSeq x hist) = ps ∧
    σ.tpv T x hist = v

/-- **(T1-w), per event**: T is one function of the event pairs -/
def AxiomT1wEv (P : PPObject K) (T : TPObject K) : Prop :=
  ∀ (ps : List (K × K)) (v v' : K), SMTPAtEv P T ps v → SMTPAtEv P T ps v' → v = v'

/-- **(T0-w), per event**: a state of duration 0 contributes nothing -/
def AxiomT0wEv (P : PPObject K) (T : TPObject K) : Prop :=
  ∀ (a b : List (K × K)) (x v v' : K), SMTPAtEv P T (a ++ (x, 0) :: b) v →
    SMTPAtEv P T (a ++ b) v' → v = v'

/-- **the merge, per event**: two consecutive pairs with one value and durations `d`, `d'` count
as one pair of duration `d + d'` -/
def AxiomTMergeEv (P : PPObject K) (T : TPObject K) : Prop :=
  ∀ (a b : List (K × K)) (x d d' v v' : K), 0 ≤ d → 0 ≤ d' →
    SMTPAtEv P T (a ++ (x, d) :: (x, d') :: b) v → SMTPAtEv P T (a ++ (x, d + d') :: b) v' →
    v = v'

/-- **one event at a state**: every play from `x` has one event (the reading of "one-shot") -/
def OneEventAt (σ : TimedSit K) (x : σ.X) : Prop :=
  ∀ hist, σ.IsPlay x hist → ((hist.filter fun m => σ.W.wp m.e m.y).length = 1)

/-- **(T8-w), per event**: with one counted human, unit weights, two components of one event at
their states at the same time, and an admissible race product with weak coverage at the start
states of its plays from the pair, T of a play of the product is the sum -/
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
L at the pair is the sum -/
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
`ψ 1`: the split changes the start-state values, so it changes T per event. -/
theorem FindingSplitConflictSM (ψ : K → K) (hψ : StrictMono ψ) (h1 : ψ 1 < 1) :
    ψ (ψ 1) < ψ 1 :=
  hψ h1

/-! ### Levels T and L: the instant reading, and the insertion -/

/-- **(R0) for the split of a wait, at level T, under the instant reading**: if `σ'` splits waits
of `σ` and both are admissible with unit weights, the law of T over the plays from a start state
`x` is that over the plays from its image -/
def AxiomR0SplitInst (T : TPObject K) : Prop :=
  ∀ (σ σ' : TimedSit K) (ι : σ.X → σ'.X) (new : σ'.X → Bool), σ.Adm → σ'.Adm → σ.Unit →
    σ'.Unit → σ.SplitOf σ' ι new → ∀ x, σ.start x = true →
      ((σ'.plainLaw (ι x)).map (σ'.tpv T (ι x))).toFinsupp
        = ((σ.plainLaw x).map (σ.tpv T x)).toFinsupp

/-- **(R0) for the split of a wait, at level L, for L read on the instant reading of T** -/
def AxiomL0SplitInst (L : LPObject K) : Prop :=
  ∀ (σ σ' : TimedSit K) (ι : σ.X → σ'.X) (new : σ'.X → Bool), σ.Adm → σ'.Adm → σ.Unit →
    σ'.Unit → σ.SplitOf σ' ι new → ∀ x, σ.start x = true → σ'.lpv L (ι x) = σ.lpv L x

/-- **(R0) for the insertion** (`SemiMarkovModel.insertCopy`): the capability, individual power
and aggregate at a state and at its copy are those at the state, and so is L at the state -/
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

/-! ### The concrete forms, over ℝ -/

namespace SMConcrete

variable {S : GameSig} {Γ X : Type}

/-- **the capability** (formula (1) in time): with the weight `δ` on the laws of the waits -/
noncomputable def smC (δ : WaitLaw ℝ → ℝ) (W : WorldModel S X ℝ)
    (H : HumanModel S (GoalSet Γ Γ X ℝ) Γ X ℝ) (π : Profile S ℝ) (h : S.M) (g : Γ) (x : X) : ℝ :=
  H.cap W.toEventGameForm (W.weight δ) π h (fun _ _ => 0) g x

/-- **individual power** (formula (2)): `ld Σ_g C^ζ` over the listed goals `gl h` -/
noncomputable def smIP (δ : WaitLaw ℝ → ℝ) (ζ : ℝ) (gl : S.M → List Γ) (W : WorldModel S X ℝ)
    (H : HumanModel S (GoalSet Γ Γ X ℝ) Γ X ℝ) (π : Profile S ℝ) (h : S.M) (x : X) : ℝ :=
  Real.logb 2 ((gl h).map fun g => smC δ W H π h g x ^ ζ).sum

/-- the aggregate of individual powers: `−ld Σ_h 2^(−ξ I_h)` -/
noncomputable def aggr (ξ : ℝ) (who : List S.M) (ip : S.M → ℝ) : ℝ :=
  -Real.logb 2 ((who.map fun h => (2 : ℝ) ^ (-(ξ * ip h))).sum)

/-- **present aggregate power** (formula (3)), unweighted -/
noncomputable def smPP (δ : WaitLaw ℝ → ℝ) (ζ ξ : ℝ) (gl : S.M → List Γ) (W : WorldModel S X ℝ)
    (H : HumanModel S (GoalSet Γ Γ X ℝ) Γ X ℝ) (π : Profile S ℝ) (who : X → List S.M) (x : X) :
    ℝ :=
  aggr ξ (who x) fun h => smIP δ ζ gl W H π h x

/-- **the sum over the events of a play**: along the moves that end the events (`ms`), from the
start state `x`, each event adds its term and discounts what follows by its weight; the last
start state adds `last` -/
noncomputable def evFold (w : Move S X → ℝ) (term : X → Move S X → ℝ) (last : X → ℝ) :
    X → List (Move S X) → ℝ
  | x, [] => last x
  | x, m :: ms => term x m + w m * evFold w term last m.dst ms

/-- the value of a start state in T: `2^(−η P)` -/
noncomputable def tv (δ : WaitLaw ℝ → ℝ) (ζ ξ η : ℝ) (gl : S.M → List Γ) (W : WorldModel S X ℝ)
    (H : HumanModel S (GoalSet Γ Γ X ℝ) Γ X ℝ) (π : Profile S ℝ) (who : X → List S.M) (y : X) :
    ℝ :=
  (2 : ℝ) ^ (-(η * smPP δ ζ ξ gl W H π who y))

/-- **trajectory-specific power, per event**: `−ld Σ_k (Π_(j<k) δ(ℓ_j)) [ℓ_k] 2^(−η P(s_k))`
with `[ℓ] = (1 − δ(ℓ)) / (1 − δ(fixed 1))` and `[1]` for the last state; on the Round domain the
paper's (4) -/
noncomputable def smTPEv (δ : WaitLaw ℝ → ℝ) (ζ ξ : ℝ) (δr : WaitLaw ℝ → ℝ) (η : ℝ)
    (gl : S.M → List Γ) (W : WorldModel S X ℝ) (H : HumanModel S (GoalSet Γ Γ X ℝ) Γ X ℝ)
    (π : Profile S ℝ) (who : X → List S.M) (x : X) (hist : List (Move S X)) : ℝ :=
  -Real.logb 2 (evFold (fun m => δr (W.hold m))
    (fun y m => (1 - δr (W.hold m)) / (1 - δr (WaitLaw.fixed 1)) * tv δ ζ ξ η gl W H π who y)
    (tv δ ζ ξ η gl W H π who) x (hist.filter fun m => W.wp m.e m.y))

/-- the duration of a law that is one fixed piece -/
def fixedDur? (l : WaitLaw ℝ) : Option ℝ :=
  match l.entries with
  | [([WaitPiece.fixed d], _)] => some d
  | _ => none

/-- **the capability at an instant state** of age `u` inside the wait of the move `m` of a fixed
duration `d`, after the event's actions: the factor `δ (fixed (d − u))` of the rest of the wait
times the expectation over the landing of 1 in the goal and the capability elsewhere -/
noncomputable def instCap (δ : WaitLaw ℝ → ℝ) (W : WorldModel S X ℝ)
    (H : HumanModel S (GoalSet Γ Γ X ℝ) Γ X ℝ) (π : Profile S ℝ) (h : S.M) (g : Γ)
    (m : Move S X) (d u : ℝ) : ℝ :=
  δ (WaitLaw.fixed (d - u)) * (W.land m.e m.y m.a).expect fun x' =>
    if ((H.goals h).meaning g).reachTarget x' then 1 else smC δ W H π h g x'

/-- P at the instant state of age `u` inside the wait of `m` of duration `d` -/
noncomputable def instP (δ : WaitLaw ℝ → ℝ) (ζ ξ : ℝ) (gl : S.M → List Γ) (W : WorldModel S X ℝ)
    (H : HumanModel S (GoalSet Γ Γ X ℝ) Γ X ℝ) (π : Profile S ℝ) (who : X → List S.M)
    (m : Move S X) (d u : ℝ) : ℝ :=
  aggr ξ (who m.y) fun h => Real.logb 2 ((gl h).map fun g => instCap δ W H π h g m d u ^ ζ).sum

/-- the weight of the robot for the rate `ω`: `e^(−ω d)` for a fixed duration `d` -/
noncomputable def expWeight (ω : ℝ) : WaitLaw ℝ → ℝ :=
  WaitLaw.discount ω fun d => Real.exp (-(ω * d))

/-- **the term of an event under the instant reading**: P integrated over the instants of a wait
of a fixed duration `d` with the factor `e^(−ω u)`, normalised by `ω / (1 − e^(−ω))`; a wait
whose law is not one fixed piece contributes its per-event term -/
noncomputable def instTerm (δ : WaitLaw ℝ → ℝ) (ζ ξ ω η : ℝ) (gl : S.M → List Γ)
    (W : WorldModel S X ℝ) (H : HumanModel S (GoalSet Γ Γ X ℝ) Γ X ℝ) (π : Profile S ℝ)
    (who : X → List S.M) (y : X) (m : Move S X) : ℝ :=
  match fixedDur? (W.hold m) with
  | some d => ω / (1 - Real.exp (-ω)) *
      ∫ u in (0 : ℝ)..d, Real.exp (-(ω * u)) * (2 : ℝ) ^ (-(η * instP δ ζ ξ gl W H π who m d u))
  | none => (1 - expWeight ω (W.hold m)) / (1 - Real.exp (-ω)) * tv δ ζ ξ η gl W H π who y

/-- **trajectory-specific power, instant reading** (ruling 62): the instant states are those after
the event's actions; the last state counts one unit -/
noncomputable def smTPInst (δ : WaitLaw ℝ → ℝ) (ζ ξ ω η : ℝ) (gl : S.M → List Γ)
    (W : WorldModel S X ℝ) (H : HumanModel S (GoalSet Γ Γ X ℝ) Γ X ℝ) (π : Profile S ℝ)
    (who : X → List S.M) (x : X) (hist : List (Move S X)) : ℝ :=
  -Real.logb 2 (evFold (fun m => expWeight ω (W.hold m)) (instTerm δ ζ ξ ω η gl W H π who)
    (tv δ ζ ξ η gl W H π who) x (hist.filter fun m => W.wp m.e m.y))

/-- **long-term power**: `−ld E 2^(−ρ T)` over the paths under the robot's policy and the believed
behaviour without a goal, for either reading of T -/
noncomputable def smLP (ρ : ℝ) (tp : X → List (Move S X) → ℝ) (W : WorldModel S X ℝ)
    (H : HumanModel S (GoalSet Γ Γ X ℝ) Γ X ℝ) (π : Profile S ℝ) (x : X) : ℝ :=
  -Real.logb 2 ((W.pathLawFrom (H.plain W.toEventGameForm π) x).expect fun hist =>
    (2 : ℝ) ^ (-(ρ * tp x hist)))

end SMConcrete

end SafeAgents
