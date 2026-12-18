import Trial.Power.SemiMarkovReadings
import SafeAgents.Power.Axioms.LevelCDead
import SafeAgents.Power.Axioms.LevelCRt

/-!
# Trial: the selection of the level-C form on the SemiMarkov and Tick domains (ruling 101)

Statements for the user's review (plan rule 37): the open ones are proofs with `sorry` and claims
`def … : Prop`.  The specification is `notes/phase-a-level-c-selection.md`.

Status: no capability object meets (C1c), (C2a) and (C5a) on the Tick domain, nor on the timed
part of the SemiMarkov domain (`not_axiomsC1cC2aC5aTick`, `not_axiomsC1cC2aC5aSM`, in
`SafeAgents/Power/Axioms/LevelCDead.lean`): the domains allow an event that ends at a terminal
state outside the start states, which `nextLaw` reads as staying at the state where the event
began.  So the 25 claims with these three among their hypotheses hold emptily, each proved by the
theorem of its name with a lower-case first letter (`smFirstTheoremGACPow`, …,
`tickP8ZCDtr`), and `FindingCDtTickNotPow` is false (`not_findingCDtTickNotPow`).
`FindingCRtOneSM` and `FindingCRtOneTick` are proved (`findingCRtOneSM`, `findingCRtOneTick`),
from the split of the law of the hitting time at the first event
(`SafeAgents/Power/Axioms/LevelCRt.lean`).  The verdicts are proved where they assert that an
axiom is met: `selCPaper_verdictSM`, `selCPaper_verdictTick`, `selCPaper_verdictCDtr` and
`selCCandPow_verdictCDtr` in full, the other six on the timed part and the Tick domain in their
positive parts (`selCCandPow_axiomCDtSM`, …, `selCCandLogPer_axiomCDtTick`); at start states
`selCPaper` is `E e^(−ω τ)` (`TimedSit.selCPaper_capv`, `TickSit.selCPaper_capv`).  Open:
`FindingCDtrCDtTick`, the statements on the operations and the parts of the verdicts that assert
that an axiom fails (all of `selCCandNonPow_verdictCDtr` and `selCCandLogPer_verdictCDtr`).

Ruling 101 asks for candidate axioms that select the function `f` of the level-C forms
`SMGACForm` and `TickGACForm`, the claims that they select it, a verdict matrix of candidates, and
the nine statements of the levels I and P that assume `SMGACPowForm` or `TickGACPowForm`
restated with (CD-t) in place of the assumed form.

## What is here

* The operations, as relations inside one situation, as the level-C axioms read them:
  `TimedSit.SureWait`, `TimedSit.FailRisk`, `TickSit.SureWait`, `TickSit.FailRisk`.  They are
  realised by operations on the models: `TickModel.delay` and `SemiMarkovModel.delay` (a sure
  wait), and the new `TickModel.failRisk` and `SemiMarkovModel.failRisk` (a risk of failure),
  read as timed situations by `TickModel.sit` and the new `SemiMarkovModel.timedSit`; the
  statements that they do not lead out of the domain and realise the relations carry `sorry`.
* The axioms: (CD-t) `AxiomCDtSM`, `AxiomCDtTick`; (CF-t) `AxiomCFtSM`, `AxiomCFtTick`; (CR-t)
  `AxiomCRtSM`, `AxiomCRtTick`, and read in one situation `AxiomCRtOneSM`, `AxiomCRtOneTick`
  (with `axiomCRtOneSM_of_axiomCRtSM`, `axiomCRtOneTick_of_axiomCRtTick`, proved).
* The form with `f = id`: `SMGACIdForm`, `TickGACIdForm`.
* The claims: `SMFirstTheoremGACPow`, `SMFirstTheoremGACId`, `FindingCRtSM`,
  `TickFirstTheoremGACPow` (expected to fail; it holds emptily), `TickFirstTheoremGACId`,
  `FindingCRtTick`, `FindingCRtOneSM`, `FindingCRtOneTick`; the counter-model
  `FindingCDtTickNotPow` (false: `not_findingCDtTickNotPow`).
* Ruling 104, on the Tick domain: the wait of a random duration `TickSit.RandWait`, realised by
  `TickModel.randWait` (from `TickModel.shiftCopy`, `delay` and `failRisk`; `randWaitPolicy`,
  `randWait_sit_adm`, `randWait_randWait`); the axiom (CD-tr) `AxiomCDtrTick`; the claims
  `TickFirstTheoremGACPowRand` and `FindingCDtrCDtTick`; the verdicts `…_verdictCDtr`; the four
  Tick statements restated with (CD-tr) (suffix `CDtr`), beside those with (CD-t) (suffix `CDt`);
  no axiom replaces another: the verdicts and the claims relate them.
* The candidates: `selCPaper` (`f = id`), `selCCandPow` (a power), `selCCandNonPow` (`f` not a
  power), `selCCandLogPer` (`f` not a power, log-periodic); the verdicts `…_verdictSM`,
  `…_verdictTick`.  Read on the laws of the hitting time: `TimedSit.selCPaper_capv`,
  `TickSit.selCPaper_capv`; an axiom met by a function `F` of `selCPaper`:
  `axiomCDtSM_of_selCPaper`, `axiomCDtTick_of_selCPaper`, `axiomCRtSM_of_selCPaper`,
  `axiomCRtTick_of_selCPaper`, `axiomCDtrTick_of_selCPaper`; the positive parts of the verdicts
  (`selCPaper_axiomCDtSM`, …, `selCCandLogPer_axiomCDtTick`).
* The nine statements restated (suffix `CDt`): `FindingI6aPowerSMCDt`, `FindingI6dPowerSMCDt`,
  `SMZ2CDt`, `FindingP5aExpSMCDt`, `SMP8ZCDt`, `FindingI6aPowerWCCDt`, `TickZ2CDt`,
  `FindingP5aExpWCCDt`, `TickP8ZCDt`.
* Ruling 105: the five SemiMarkov statements stated a second time with (CF-t) (suffix `CFt`):
  `FindingI6aPowerSMCFt`, `FindingI6dPowerSMCFt`, `SMZ2CFt`, `FindingP5aExpSMCFt`, `SMP8ZCFt`.
-/

namespace SafeAgents

/-! ### The operations, as relations inside a situation -/

namespace TimedSit

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- **a sure wait of duration `d` before `x`**: `x₀` is a start state outside the goal `g` of `h`,
not terminal, whose event has the duration `d` and whose next start state is `x` for sure.
Then the hitting time from `x₀` is `d` plus that from `x` [by hand]; `SemiMarkovModel.delay`
realises the relation (`SemiMarkovModel.delay_sureWait`).

* `K`, `[Field K]`: the scalars, a field (implicit)
* `σ`: the timed situation
* `h`: the human
* `g`: the goal
* `x₀`: the state with the wait
* `x`: the state after the wait
* `d`: the duration of the wait, a scalar

The result is the proposition that `x₀` is a sure wait of duration `d` before `x` for `g`. -/
def SureWait (σ : TimedSit K) (h : σ.S.M) (g : σ.Γ) (x₀ x : σ.X) (d : K) : Prop :=
  σ.start x₀ = true ∧ σ.start x = true ∧ σ.target h g x₀ = false ∧
    σ.W.isTerminal x₀ = false ∧ σ.EventDuration x₀ d ∧
    ∀ y, (σ.nextLaw h g x₀).Charges y → y = x

/-- **an independent risk `1 − p` of failure before `x`**: `x₀` is a start state outside the goal
`g` of `h`, not terminal, whose event has the duration 0 and whose next start state is `x` with
probability `p` and else a terminal state `z` outside the goal.  Then the law of the hitting time
from `x₀` is `p` times that from `x` and `1 − p` on `none` [by hand];
`SemiMarkovModel.failRisk` realises the relation (`SemiMarkovModel.failRisk_failRisk`).

* `K`, `[Field K]`: the scalars, a field (implicit)
* `σ`: the timed situation
* `h`: the human
* `g`: the goal
* `x₀`: the state with the risk
* `x`: the state reached without failure
* `p`: the probability of no failure

The result is the proposition that `x₀` puts a risk `1 − p` of failure before `x` for `g`. -/
def FailRisk (σ : TimedSit K) (h : σ.S.M) (g : σ.Γ) (x₀ x : σ.X) (p : K) : Prop :=
  σ.start x₀ = true ∧ σ.start x = true ∧ σ.target h g x₀ = false ∧
    σ.W.isTerminal x₀ = false ∧ σ.EventDuration x₀ 0 ∧
    ∃ z, z ≠ x ∧ σ.W.isTerminal z = true ∧ σ.target h g z = false ∧
      (σ.nextLaw h g x₀).toFinsupp = Finsupp.single x p + Finsupp.single z (1 - p)

end TimedSit

namespace TickSit

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- **a sure wait of duration `d` before `x` on the Tick domain**: as `TimedSit.SureWait`, with an
integer duration (0 or 1 in an admissible situation, the durations the domain allows);
`TickModel.delay` realises it (`TickModel.delay_sureWait`).

* `K`, `[Field K]`: the scalars, a field (implicit)
* `σ`: the situation of the Tick domain
* `h`: the human
* `g`: the goal
* `x₀`: the state with the wait
* `x`: the state after the wait
* `d`: the duration of the wait, an integer

The result is the proposition that `x₀` is a sure wait of duration `d` before `x` for `g`. -/
def SureWait (σ : TickSit K) (h : σ.S.M) (g : σ.Γ) (x₀ x : σ.X) (d : ℤ) : Prop :=
  σ.start x₀ = true ∧ σ.start x = true ∧ σ.target h g x₀ = false ∧
    σ.W.isTerminal x₀ = false ∧ σ.EventDuration x₀ d ∧
    ∀ y, (σ.nextLaw h g x₀).Charges y → y = x

/-- **an independent risk `1 − p` of failure before `x` on the Tick domain**: as
`TimedSit.FailRisk`, the event of the risk of duration 0; `TickModel.failRisk` realises it
(`TickModel.failRisk_failRisk`).

* `K`, `[Field K]`: the scalars, a field (implicit)
* `σ`: the situation of the Tick domain
* `h`: the human
* `g`: the goal
* `x₀`: the state with the risk
* `x`: the state reached without failure
* `p`: the probability of no failure

The result is the proposition that `x₀` puts a risk `1 − p` of failure before `x` for `g`. -/
def FailRisk (σ : TickSit K) (h : σ.S.M) (g : σ.Γ) (x₀ x : σ.X) (p : K) : Prop :=
  σ.start x₀ = true ∧ σ.start x = true ∧ σ.target h g x₀ = false ∧
    σ.W.isTerminal x₀ = false ∧ σ.EventDuration x₀ 0 ∧
    ∃ z, z ≠ x ∧ σ.W.isTerminal z = true ∧ σ.target h g z = false ∧
      (σ.nextLaw h g x₀).toFinsupp = Finsupp.single x p + Finsupp.single z (1 - p)

end TickSit

/-! ### The operations on the models, and that they stay in the domain -/

/-- **a model of the type `SemiMarkovModel` with a clock as a timed situation**: the situation
`SemiMarkovModel.sit` with the time `clock` of the state at which the round began and the event
time `clock + dur` of that state, as `TickModel.sit` has them.

* `K`: the scalars (implicit)
* `[Field K]`, `[DecidableEq K]`: the operations of the scalars, and decidable equality of them
* `n`, `St`, `Ar`, `Ah`, `Γ`: the number of humans, the states, the robot's and the humans'
  actions, and the goal labels of the model (implicit)
* `[DecidableEq St]`, `[DecidableEq Ar]`, `[DecidableEq Ah]`: decidable equality of them
* `M`: the model of the type `SemiMarkovModel`
* `dur`: the duration of the round from each state (as in `SemiMarkovModel.HasClock`)
* `clock`: the time at each state
* `πr`: the robot's policy
* `πh`: the humans' policies

The result is a timed situation on the states `RoundState St Ar Ah`. -/
def SemiMarkovModel.timedSit {K : Type} [Field K] [DecidableEq K] {n : ℕ} {St Ar Ah Γ : Type}
    [DecidableEq St] [DecidableEq Ar] [DecidableEq Ah] (M : SemiMarkovModel n St Ar Ah Γ K)
    (dur clock : St → K) (πr : St → FinDist K Ar) (πh : Fin n → St → FinDist K Ah) :
    TimedSit K :=
  { M.sit πr πh with
    t := fun x => clock x.base
    τ := fun y => clock y.base + dur y.base }

namespace TickModel

variable {n : ℕ} {St Ar Ah Γ K : Type}

/-- **an independent risk `1 − p` of failure before the state `s₀`**: the delay of duration 0
before `s₀` (`TickModel.delay`), whose new state leads to `s₀` with probability `p` and to the
state `z` (meant terminal, at the time of `s₀`) with probability `1 − p`.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `K`: the number of humans, the states, the robot's and the
  humans' actions, the goal labels and the scalars (implicit)
* `[Ring K]`: the weights `p` and `1 − p`
* `M`: the model
* `s₀`: the state reached without failure
* `z`: the state of failure
* `p`: the probability of no failure
* `ar`: the robot's single action at the new state
* `ah`: each human's single action at the new state

The result is a model on the states `Option St` (`none` the new state). -/
def failRisk [Ring K] (M : TickModel n St Ar Ah Γ K) (s₀ z : St) (p : K) (ar : Ar) (ah : Ah) :
    TickModel n (Option St) Ar Ah Γ K :=
  { M.delay s₀ ar ah false with
    trans := fun x a as =>
      match x with
      | none => ⟨[(some s₀, p), (some z, 1 - p)]⟩
      | some s => (M.trans s a as).map some
    rank := fun
      | none => max (M.rank s₀) (M.rank z) + 1
      | some s => M.rank s }

variable [DecidableEq St] [DecidableEq Ar] [DecidableEq Ah]

/-- **a delay does not lead out of the Tick domain**: if the situation of `M` is admissible, so
is that of the delay before `s₀`, with the single actions at the new state.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `K`: the number of humans, the states, the robot's and the
  humans' actions, the goal labels and the scalars (implicit)
* `[DecidableEq St]`, `[DecidableEq Ar]`, `[DecidableEq Ah]`: decidable equality of them
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`, `[DecidableEq K]`: an ordered field
  with decidable equality
* `M`: the model
* `πr`: the robot's policy
* `πh`: the humans' policies
* `s₀`: the state before which the delay is put
* `ar`, `ah`: the single actions at the new state
* `d`: the duration of the delay (`true` for one unit of time)
* `hM`: the situation of `M` is admissible

The result is that the situation of `M.delay s₀ ar ah d` is admissible. -/
theorem delay_sit_adm [Field K] [LinearOrder K] [IsStrictOrderedRing K] [DecidableEq K]
    (M : TickModel n St Ar Ah Γ K) (πr : St → FinDist K Ar) (πh : Fin n → St → FinDist K Ah)
    (s₀ : St) (ar : Ar) (ah : Ah) (d : Bool) (hM : (M.sit πr πh).Adm) :
    ((M.delay s₀ ar ah d).sit (delayPolicy πr ar)
      fun i => RoundModel.delayPolicy (πh i) ah).Adm := by
  sorry

/-- **a delay realises a sure wait**: in the situation of the delay before `s₀`, the new state is
a sure wait of its duration before `s₀` for every goal, and the law of the hitting time at `s₀` is
that in the situation of `M`.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `K`: the number of humans, the states, the robot's and the
  humans' actions, the goal labels and the scalars (implicit)
* `[DecidableEq St]`, `[DecidableEq Ar]`, `[DecidableEq Ah]`: decidable equality of them
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`, `[DecidableEq K]`: an ordered field
  with decidable equality
* `M`: the model
* `πr`: the robot's policy
* `πh`: the humans' policies
* `s₀`: the state before which the delay is put
* `ar`, `ah`: the single actions at the new state
* `d`: the duration of the delay (`true` for one unit of time)
* `h`: the human
* `g`: the goal

The result is `SureWait` at the new state before `s₀` with the duration `1` or `0`, and the
equality of the two laws of the hitting time at `s₀`. -/
theorem delay_sureWait [Field K] [LinearOrder K] [IsStrictOrderedRing K] [DecidableEq K]
    (M : TickModel n St Ar Ah Γ K) (πr : St → FinDist K Ar) (πh : Fin n → St → FinDist K Ah)
    (s₀ : St) (ar : Ar) (ah : Ah) (d : Bool) (h : RoundMover n) (g : Γ) :
    ((M.delay s₀ ar ah d).sit (delayPolicy πr ar)
        fun i => RoundModel.delayPolicy (πh i) ah).SureWait h g (.round none) (.round (some s₀))
      (if d then 1 else 0) ∧
    (((M.delay s₀ ar ah d).sit (delayPolicy πr ar)
        fun i => RoundModel.delayPolicy (πh i) ah).hitTimeLaw h g (.round (some s₀))).toFinsupp
      = ((M.sit πr πh).hitTimeLaw h g (.round s₀)).toFinsupp := by
  sorry

/-- **a risk of failure does not lead out of the Tick domain**: if the situation of `M` is
admissible, `z` is terminal at the time of `s₀` and `0 < p ≤ 1`, the situation of
`M.failRisk s₀ z p ar ah` is admissible.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `K`: the number of humans, the states, the robot's and the
  humans' actions, the goal labels and the scalars (implicit)
* `[DecidableEq St]`, `[DecidableEq Ar]`, `[DecidableEq Ah]`: decidable equality of them
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`, `[DecidableEq K]`: an ordered field
  with decidable equality
* `M`: the model
* `πr`: the robot's policy
* `πh`: the humans' policies
* `s₀`: the state reached without failure
* `z`: the state of failure
* `p`: the probability of no failure
* `ar`, `ah`: the single actions at the new state
* `hM`: the situation of `M` is admissible
* `hz`: `z` is terminal
* `hzt`: `z` has the time of `s₀`
* `hp`: `0 < p`
* `hp1`: `p ≤ 1`

The result is that the situation of `M.failRisk s₀ z p ar ah` is admissible. -/
theorem failRisk_sit_adm [Field K] [LinearOrder K] [IsStrictOrderedRing K] [DecidableEq K]
    (M : TickModel n St Ar Ah Γ K) (πr : St → FinDist K Ar) (πh : Fin n → St → FinDist K Ah)
    (s₀ z : St) (p : K) (ar : Ar) (ah : Ah) (hM : (M.sit πr πh).Adm) (hz : M.terminal z = true)
    (hzt : M.clock z = M.clock s₀) (hp : 0 < p) (hp1 : p ≤ 1) :
    ((M.failRisk s₀ z p ar ah).sit (delayPolicy πr ar)
      fun i => RoundModel.delayPolicy (πh i) ah).Adm := by
  sorry

/-- **a risk of failure realises `FailRisk`**: in the situation of `M.failRisk s₀ z p ar ah`, the
new state puts the risk `1 − p` of failure before `s₀` for every goal that does not contain the
terminal state `z ≠ s₀`, and the law of the hitting time at `s₀` is that in the situation of `M`.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `K`: the number of humans, the states, the robot's and the
  humans' actions, the goal labels and the scalars (implicit)
* `[DecidableEq St]`, `[DecidableEq Ar]`, `[DecidableEq Ah]`: decidable equality of them
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`, `[DecidableEq K]`: an ordered field
  with decidable equality
* `M`: the model
* `πr`: the robot's policy
* `πh`: the humans' policies
* `s₀`: the state reached without failure
* `z`: the state of failure
* `p`: the probability of no failure
* `ar`, `ah`: the single actions at the new state
* `h`: the human
* `g`: the goal
* `hz`: `z` is terminal
* `hzs`: `z ≠ s₀`
* `hzg`: `z` is not in the goal `g`

The result is `FailRisk` at the new state before `s₀` with `p`, and the equality of the two laws
of the hitting time at `s₀`. -/
theorem failRisk_failRisk [Field K] [LinearOrder K] [IsStrictOrderedRing K] [DecidableEq K]
    (M : TickModel n St Ar Ah Γ K) (πr : St → FinDist K Ar) (πh : Fin n → St → FinDist K Ah)
    (s₀ z : St) (p : K) (ar : Ar) (ah : Ah) (h : RoundMover n) (g : Γ)
    (hz : M.terminal z = true) (hzs : z ≠ s₀) (hzg : M.target g z = false) :
    ((M.failRisk s₀ z p ar ah).sit (delayPolicy πr ar)
        fun i => RoundModel.delayPolicy (πh i) ah).FailRisk h g (.round none) (.round (some s₀))
      p ∧
    (((M.failRisk s₀ z p ar ah).sit (delayPolicy πr ar)
        fun i => RoundModel.delayPolicy (πh i) ah).hitTimeLaw h g (.round (some s₀))).toFinsupp
      = ((M.sit πr πh).hitTimeLaw h g (.round s₀)).toFinsupp := by
  sorry

end TickModel

namespace SemiMarkovModel

variable {n : ℕ} {St Ar Ah Γ K : Type}

/-- **an independent risk `1 − p` of failure before the state `s₀`**: the delay of duration 0
before `s₀` (`SemiMarkovModel.delay` with the wait `WaitLaw.fixed 0`), whose new state leads to
`s₀` with probability `p` and to the state `z` (meant terminal, at the time of `s₀`) with
probability `1 − p`.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `K`: the number of humans, the states, the robot's and the
  humans' actions, the goal labels and the scalars (implicit)
* `[Ring K]`: the weights `p` and `1 − p`
* `M`: the model
* `s₀`: the state reached without failure
* `z`: the state of failure
* `p`: the probability of no failure
* `ar`: the robot's single action at the new state
* `ah`: each human's single action at the new state

The result is a model on the states `Option St` (`none` the new state). -/
def failRisk [Ring K] (M : SemiMarkovModel n St Ar Ah Γ K) (s₀ z : St) (p : K) (ar : Ar)
    (ah : Ah) : SemiMarkovModel n (Option St) Ar Ah Γ K :=
  { M.delay s₀ ar ah (WaitLaw.fixed 0) with
    trans := fun x a as =>
      match x with
      | none => ⟨[(some s₀, p), (some z, 1 - p)]⟩
      | some s => (M.trans s a as).map some
    rank := fun
      | none => max (M.rank s₀) (M.rank z) + 1
      | some s => M.rank s }

variable [DecidableEq St] [DecidableEq Ar] [DecidableEq Ah]

/-- **a delay does not lead out of the SemiMarkov domain**: if `M` has the clock `dur`, `clock`
and its timed situation is admissible, so is that of the delay of the fixed duration `d ≥ 0`
before `s₀`, whose new state has the duration `d` and the time of `s₀` less `d`.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `K`: the number of humans, the states, the robot's and the
  humans' actions, the goal labels and the scalars (implicit)
* `[DecidableEq St]`, `[DecidableEq Ar]`, `[DecidableEq Ah]`: decidable equality of them
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`, `[DecidableEq K]`: an ordered field
  with decidable equality
* `M`: the model
* `dur`, `clock`: the duration of the round from each state and the time at each state
* `πr`: the robot's policy
* `πh`: the humans' policies
* `s₀`: the state before which the delay is put
* `ar`, `ah`: the single actions at the new state
* `d`: the duration of the delay
* `hc`: `M` has the clock `dur`, `clock`
* `hM`: the timed situation of `M` is admissible
* `hd`: `0 ≤ d`

The result is that the timed situation of `M.delay s₀ ar ah (WaitLaw.fixed d)` is admissible. -/
theorem delay_timedSit_adm [Field K] [LinearOrder K] [IsStrictOrderedRing K] [DecidableEq K]
    (M : SemiMarkovModel n St Ar Ah Γ K) (dur clock : St → K) (πr : St → FinDist K Ar)
    (πh : Fin n → St → FinDist K Ah) (s₀ : St) (ar : Ar) (ah : Ah) (d : K)
    (hc : M.HasClock dur clock) (hM : (M.timedSit dur clock πr πh).Adm) (hd : 0 ≤ d) :
    ((M.delay s₀ ar ah (WaitLaw.fixed d)).timedSit (fun o => o.elim d dur)
      (fun o => o.elim (clock s₀ - d) clock) (RoundModel.delayPolicy πr ar)
      fun i => RoundModel.delayPolicy (πh i) ah).Adm := by
  sorry

/-- **a delay realises a sure wait**: in the timed situation of the delay of duration `d` before
`s₀`, the new state is a sure wait of duration `d` before `s₀` for every goal, and the law of the
hitting time at `s₀` is that in the timed situation of `M`.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `K`: the number of humans, the states, the robot's and the
  humans' actions, the goal labels and the scalars (implicit)
* `[DecidableEq St]`, `[DecidableEq Ar]`, `[DecidableEq Ah]`: decidable equality of them
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`, `[DecidableEq K]`: an ordered field
  with decidable equality
* `M`: the model
* `dur`, `clock`: the duration of the round from each state and the time at each state
* `πr`: the robot's policy
* `πh`: the humans' policies
* `s₀`: the state before which the delay is put
* `ar`, `ah`: the single actions at the new state
* `d`: the duration of the delay
* `h`: the human
* `g`: the goal
* `hc`: `M` has the clock `dur`, `clock`

The result is `SureWait` at the new state before `s₀` with the duration `d`, and the equality of
the two laws of the hitting time at `s₀`. -/
theorem delay_sureWait [Field K] [LinearOrder K] [IsStrictOrderedRing K] [DecidableEq K]
    (M : SemiMarkovModel n St Ar Ah Γ K) (dur clock : St → K) (πr : St → FinDist K Ar)
    (πh : Fin n → St → FinDist K Ah) (s₀ : St) (ar : Ar) (ah : Ah) (d : K) (h : RoundMover n)
    (g : Γ) (hc : M.HasClock dur clock) :
    ((M.delay s₀ ar ah (WaitLaw.fixed d)).timedSit (fun o => o.elim d dur)
        (fun o => o.elim (clock s₀ - d) clock) (RoundModel.delayPolicy πr ar)
        fun i => RoundModel.delayPolicy (πh i) ah).SureWait h g (.round none)
      (.round (some s₀)) d ∧
    (((M.delay s₀ ar ah (WaitLaw.fixed d)).timedSit (fun o => o.elim d dur)
        (fun o => o.elim (clock s₀ - d) clock) (RoundModel.delayPolicy πr ar)
        fun i => RoundModel.delayPolicy (πh i) ah).hitTimeLaw h g (.round (some s₀))).toFinsupp
      = ((M.timedSit dur clock πr πh).hitTimeLaw h g (.round s₀)).toFinsupp := by
  sorry

/-- **a risk of failure does not lead out of the SemiMarkov domain**: if `M` has the clock `dur`,
`clock`, its timed situation is admissible, `z` is terminal at the time of `s₀` and `0 < p ≤ 1`,
the timed situation of `M.failRisk s₀ z p ar ah` is admissible, its new state with the duration 0
and the time of `s₀`.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `K`: the number of humans, the states, the robot's and the
  humans' actions, the goal labels and the scalars (implicit)
* `[DecidableEq St]`, `[DecidableEq Ar]`, `[DecidableEq Ah]`: decidable equality of them
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`, `[DecidableEq K]`: an ordered field
  with decidable equality
* `M`: the model
* `dur`, `clock`: the duration of the round from each state and the time at each state
* `πr`: the robot's policy
* `πh`: the humans' policies
* `s₀`: the state reached without failure
* `z`: the state of failure
* `p`: the probability of no failure
* `ar`, `ah`: the single actions at the new state
* `hc`: `M` has the clock `dur`, `clock`
* `hM`: the timed situation of `M` is admissible
* `hz`: `z` is terminal
* `hzt`: `z` has the time of `s₀`
* `hp`: `0 < p`
* `hp1`: `p ≤ 1`

The result is that the timed situation of `M.failRisk s₀ z p ar ah` is admissible. -/
theorem failRisk_timedSit_adm [Field K] [LinearOrder K] [IsStrictOrderedRing K] [DecidableEq K]
    (M : SemiMarkovModel n St Ar Ah Γ K) (dur clock : St → K) (πr : St → FinDist K Ar)
    (πh : Fin n → St → FinDist K Ah) (s₀ z : St) (p : K) (ar : Ar) (ah : Ah)
    (hc : M.HasClock dur clock) (hM : (M.timedSit dur clock πr πh).Adm)
    (hz : M.terminal z = true) (hzt : clock z = clock s₀) (hp : 0 < p) (hp1 : p ≤ 1) :
    ((M.failRisk s₀ z p ar ah).timedSit (fun o => o.elim 0 dur) (fun o => o.elim (clock s₀) clock)
      (RoundModel.delayPolicy πr ar) fun i => RoundModel.delayPolicy (πh i) ah).Adm := by
  sorry

/-- **a risk of failure realises `FailRisk`**: in the timed situation of `M.failRisk s₀ z p ar ah`,
the new state puts the risk `1 − p` of failure before `s₀` for every goal that does not contain
the terminal state `z ≠ s₀`, and the law of the hitting time at `s₀` is that in the timed situation
of `M`.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `K`: the number of humans, the states, the robot's and the
  humans' actions, the goal labels and the scalars (implicit)
* `[DecidableEq St]`, `[DecidableEq Ar]`, `[DecidableEq Ah]`: decidable equality of them
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`, `[DecidableEq K]`: an ordered field
  with decidable equality
* `M`: the model
* `dur`, `clock`: the duration of the round from each state and the time at each state
* `πr`: the robot's policy
* `πh`: the humans' policies
* `s₀`: the state reached without failure
* `z`: the state of failure
* `p`: the probability of no failure
* `ar`, `ah`: the single actions at the new state
* `h`: the human
* `g`: the goal
* `hc`: `M` has the clock `dur`, `clock`
* `hz`: `z` is terminal
* `hzs`: `z ≠ s₀`
* `hzg`: `z` is not in the goal `g`

The result is `FailRisk` at the new state before `s₀` with `p`, and the equality of the two laws
of the hitting time at `s₀`. -/
theorem failRisk_failRisk [Field K] [LinearOrder K] [IsStrictOrderedRing K] [DecidableEq K]
    (M : SemiMarkovModel n St Ar Ah Γ K) (dur clock : St → K) (πr : St → FinDist K Ar)
    (πh : Fin n → St → FinDist K Ah) (s₀ z : St) (p : K) (ar : Ar) (ah : Ah) (h : RoundMover n)
    (g : Γ) (hc : M.HasClock dur clock) (hz : M.terminal z = true) (hzs : z ≠ s₀)
    (hzg : M.target g z = false) :
    ((M.failRisk s₀ z p ar ah).timedSit (fun o => o.elim 0 dur)
        (fun o => o.elim (clock s₀) clock) (RoundModel.delayPolicy πr ar)
        fun i => RoundModel.delayPolicy (πh i) ah).FailRisk h g (.round none)
      (.round (some s₀)) p ∧
    (((M.failRisk s₀ z p ar ah).timedSit (fun o => o.elim 0 dur)
        (fun o => o.elim (clock s₀) clock) (RoundModel.delayPolicy πr ar)
        fun i => RoundModel.delayPolicy (πh i) ah).hitTimeLaw h g (.round (some s₀))).toFinsupp
      = ((M.timedSit dur clock πr πh).hitTimeLaw h g (.round s₀)).toFinsupp := by
  sorry

end SemiMarkovModel


variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-! ### The axioms (CD-t), (CF-t) and (CR-t) -/

/-- **(CD-t), consistent delay in time, on the timed part**: a sure wait of duration `d` before a
state multiplies the capability by a factor `φ d` that depends on `d` only.
In a formula: there is `φ` with `C_h^g(x₀) = φ(d) C_h^g(x)` whenever `x₀` is a sure wait of
duration `d` before `x` (`TimedSit.SureWait`) for a goal `g` of a counted human `h` of an
admissible timed situation.

* `K`, `[Field K]`, `[LinearOrder K]`: the scalars, a field with a linear order (implicit)
* `C`: the capability object (level C) that the axiom constrains

The result is the proposition that `C` meets (CD-t) on the timed part. -/
def AxiomCDtSM (C : GACObject K) : Prop :=
  ∃ φ : K → K, ∀ (σ : TimedSit K) (h : σ.S.M) (g : σ.Γ) (x₀ x : σ.X) (d : K), σ.Adm →
    σ.IsGoal h g → σ.SureWait h g x₀ x d → σ.capv C h g x₀ = φ d * σ.capv C h g x

/-- **(CF-t), failure scaling in time, on the timed part**: an independent risk `1 − p` of
failure at the start multiplies the capability by `p`.
In a formula: `C_h^g(x₀) = p C_h^g(x)` whenever `x₀` puts the risk `1 − p` of failure before `x`
(`TimedSit.FailRisk`) for a goal `g` of a counted human `h` of an admissible timed situation.

* `K`, `[Field K]`, `[LinearOrder K]`: the scalars, a field with a linear order (implicit)
* `C`: the capability object (level C) that the axiom constrains

The result is the proposition that `C` meets (CF-t) on the timed part. -/
def AxiomCFtSM (C : GACObject K) : Prop :=
  ∀ (σ : TimedSit K) (h : σ.S.M) (g : σ.Γ) (x₀ x : σ.X) (p : K), σ.Adm → σ.IsGoal h g →
    σ.FailRisk h g x₀ x p → σ.capv C h g x₀ = p * σ.capv C h g x

/-- **(CR-t), timing of risk in time, on the timed part**: a risk `1 − p` of failure at the end of
a sure wait of duration `d` or at its start gives the same capability, when the states reached
after both have the same capability.
In a formula: if `x₀` waits `d` before `x₁` and `x₁` puts the risk `1 − p` before `x` in `σ₁`, and
`y₀` puts the risk `1 − p` before `y₁` and `y₁` waits `d` before `y` in `σ₂`, then
`C(x) = C(y)` gives `C(x₀) = C(y₀)` (goals of counted humans, admissible timed situations).

* `K`, `[Field K]`, `[LinearOrder K]`: the scalars, a field with a linear order (implicit)
* `C`: the capability object (level C) that the axiom constrains

The result is the proposition that `C` meets (CR-t) on the timed part. -/
def AxiomCRtSM (C : GACObject K) : Prop :=
  ∀ (σ₁ : TimedSit K) (h₁ : σ₁.S.M) (g₁ : σ₁.Γ) (x₀ x₁ x : σ₁.X) (σ₂ : TimedSit K)
    (h₂ : σ₂.S.M) (g₂ : σ₂.Γ) (y₀ y₁ y : σ₂.X) (d p : K), σ₁.Adm → σ₂.Adm →
    σ₁.IsGoal h₁ g₁ → σ₂.IsGoal h₂ g₂ → σ₁.SureWait h₁ g₁ x₀ x₁ d → σ₁.FailRisk h₁ g₁ x₁ x p →
    σ₂.FailRisk h₂ g₂ y₀ y₁ p → σ₂.SureWait h₂ g₂ y₁ y d →
    σ₁.capv C h₁ g₁ x = σ₂.capv C h₂ g₂ y → σ₁.capv C h₁ g₁ x₀ = σ₂.capv C h₂ g₂ y₀

/-- **(CD-t) on the Tick domain**: a sure wait of duration `d` (0 or 1, the durations the domain
allows) before a state multiplies the capability by a factor `φ d` that depends on `d` only.
In a formula: there is `φ` with `C_h^g(x₀) = φ(d) C_h^g(x)` whenever `x₀` is a sure wait of
duration `d` before `x` (`TickSit.SureWait`) for a goal `g` of a counted human `h` of an
admissible situation.

* `K`, `[Field K]`, `[LinearOrder K]`: the scalars, a field with a linear order (implicit)
* `C`: the capability object (level C) that the axiom constrains

The result is the proposition that `C` meets (CD-t) on the Tick domain. -/
def AxiomCDtTick (C : GACObject K) : Prop :=
  ∃ φ : ℤ → K, ∀ (σ : TickSit K) (h : σ.S.M) (g : σ.Γ) (x₀ x : σ.X) (d : ℤ), σ.Adm →
    σ.IsGoal h g → σ.SureWait h g x₀ x d → σ.capv C h g x₀ = φ d * σ.capv C h g x

/-- **(CF-t) on the Tick domain**: an independent risk `1 − p` of failure at the start (an event
of duration 0) multiplies the capability by `p`.
In a formula: `C_h^g(x₀) = p C_h^g(x)` whenever `x₀` puts the risk `1 − p` of failure before `x`
(`TickSit.FailRisk`) for a goal `g` of a counted human `h` of an admissible situation.

* `K`, `[Field K]`, `[LinearOrder K]`: the scalars, a field with a linear order (implicit)
* `C`: the capability object (level C) that the axiom constrains

The result is the proposition that `C` meets (CF-t) on the Tick domain. -/
def AxiomCFtTick (C : GACObject K) : Prop :=
  ∀ (σ : TickSit K) (h : σ.S.M) (g : σ.Γ) (x₀ x : σ.X) (p : K), σ.Adm → σ.IsGoal h g →
    σ.FailRisk h g x₀ x p → σ.capv C h g x₀ = p * σ.capv C h g x

/-- **(CR-t) on the Tick domain**: as `AxiomCRtSM`, with integer durations.
In a formula: if `x₀` waits `d` before `x₁` and `x₁` puts the risk `1 − p` before `x` in `σ₁`, and
`y₀` puts the risk `1 − p` before `y₁` and `y₁` waits `d` before `y` in `σ₂`, then
`C(x) = C(y)` gives `C(x₀) = C(y₀)` (goals of counted humans, admissible situations).

* `K`, `[Field K]`, `[LinearOrder K]`: the scalars, a field with a linear order (implicit)
* `C`: the capability object (level C) that the axiom constrains

The result is the proposition that `C` meets (CR-t) on the Tick domain. -/
def AxiomCRtTick (C : GACObject K) : Prop :=
  ∀ (σ₁ : TickSit K) (h₁ : σ₁.S.M) (g₁ : σ₁.Γ) (x₀ x₁ x : σ₁.X) (σ₂ : TickSit K)
    (h₂ : σ₂.S.M) (g₂ : σ₂.Γ) (y₀ y₁ y : σ₂.X) (d : ℤ) (p : K), σ₁.Adm → σ₂.Adm →
    σ₁.IsGoal h₁ g₁ → σ₂.IsGoal h₂ g₂ → σ₁.SureWait h₁ g₁ x₀ x₁ d → σ₁.FailRisk h₁ g₁ x₁ x p →
    σ₂.FailRisk h₂ g₂ y₀ y₁ p → σ₂.SureWait h₂ g₂ y₁ y d →
    σ₁.capv C h₁ g₁ x = σ₂.capv C h₂ g₂ y → σ₁.capv C h₁ g₁ x₀ = σ₂.capv C h₂ g₂ y₀

/-- **(CR-t), read in one situation, on the timed part**: a risk `1 − p` of failure at the end of
a sure wait of duration `d` or at its start, before the same state, gives the same capability.
The second reading of (CR) "timing of risk" beside `AxiomCRtSM`, which compares two situations;
both are candidate axioms.
In a formula: if `x₀` waits `d` before `x₁` and `x₁` puts the risk `1 − p` before `x`, and `y₀`
puts the risk `1 − p` before `y₁` and `y₁` waits `d` before the same `x`, all in `σ`, then
`C(x₀) = C(y₀)` (goals of counted humans, admissible timed situations).

* `K`, `[Field K]`, `[LinearOrder K]`: the scalars, a field with a linear order (implicit)
* `C`: the capability object (level C) that the axiom constrains

The result is the proposition that `C` meets (CR-t) read in one situation on the timed part. -/
def AxiomCRtOneSM (C : GACObject K) : Prop :=
  ∀ (σ : TimedSit K) (h : σ.S.M) (g : σ.Γ) (x₀ x₁ y₀ y₁ x : σ.X) (d p : K), σ.Adm →
    σ.IsGoal h g → σ.SureWait h g x₀ x₁ d → σ.FailRisk h g x₁ x p →
    σ.FailRisk h g y₀ y₁ p → σ.SureWait h g y₁ x d → σ.capv C h g x₀ = σ.capv C h g y₀

/-- **(CR-t), read in one situation, on the Tick domain**: as `AxiomCRtOneSM`, with integer
durations; beside `AxiomCRtTick`.
In a formula: if `x₀` waits `d` before `x₁` and `x₁` puts the risk `1 − p` before `x`, and `y₀`
puts the risk `1 − p` before `y₁` and `y₁` waits `d` before the same `x`, all in `σ`, then
`C(x₀) = C(y₀)` (goals of counted humans, admissible situations).

* `K`, `[Field K]`, `[LinearOrder K]`: the scalars, a field with a linear order (implicit)
* `C`: the capability object (level C) that the axiom constrains

The result is the proposition that `C` meets (CR-t) read in one situation on the Tick domain. -/
def AxiomCRtOneTick (C : GACObject K) : Prop :=
  ∀ (σ : TickSit K) (h : σ.S.M) (g : σ.Γ) (x₀ x₁ y₀ y₁ x : σ.X) (d : ℤ) (p : K), σ.Adm →
    σ.IsGoal h g → σ.SureWait h g x₀ x₁ d → σ.FailRisk h g x₁ x p →
    σ.FailRisk h g y₀ y₁ p → σ.SureWait h g y₁ x d → σ.capv C h g x₀ = σ.capv C h g y₀

omit [IsStrictOrderedRing K] in
/-- **the reading in two situations gives that in one**, on the timed part: take `σ₂ = σ₁` and
`y = x`, so that the hypothesis `C(x) = C(y)` holds by reflexivity.

* `K`, `[Field K]`, `[LinearOrder K]`: the scalars, a field with a linear order (implicit)
* `C`: the capability object (implicit)
* `hC`: `C` meets (CR-t) in the reading with two situations (`AxiomCRtSM`)

The result is that `C` meets (CR-t) read in one situation (`AxiomCRtOneSM`). -/
theorem axiomCRtOneSM_of_axiomCRtSM {C : GACObject K} (hC : AxiomCRtSM C) :
    AxiomCRtOneSM C := by
  intro σ h g x₀ x₁ y₀ y₁ x d p hA hG hw hr hr' hw'
  exact hC σ h g x₀ x₁ x σ h g y₀ y₁ x d p hA hA hG hG hw hr hr' hw' rfl

omit [IsStrictOrderedRing K] in
/-- **the reading in two situations gives that in one**, on the Tick domain: as
`axiomCRtOneSM_of_axiomCRtSM`.

* `K`, `[Field K]`, `[LinearOrder K]`: the scalars, a field with a linear order (implicit)
* `C`: the capability object (implicit)
* `hC`: `C` meets (CR-t) in the reading with two situations (`AxiomCRtTick`)

The result is that `C` meets (CR-t) read in one situation (`AxiomCRtOneTick`). -/
theorem axiomCRtOneTick_of_axiomCRtTick {C : GACObject K} (hC : AxiomCRtTick C) :
    AxiomCRtOneTick C := by
  intro σ h g x₀ x₁ y₀ y₁ x d p hA hG hw hr hr' hw'
  exact hC σ h g x₀ x₁ x σ h g y₀ y₁ x d p hA hA hG hG hw hr hr' hw' rfl

/-! ### The form with `f = id` -/

/-- **the form of (S4) with `f = id`**: the capability is formula (1) in time, `C = E a^(τ_g − t)`
with `0 < a < 1`, at every start state of every admissible timed situation; the EMPO paper's
capability with `γ_h = a`, and `SMGACPowForm` with `s = 1`.
In a formula: there is `a ∈ (0, 1)` with `C_h^g(x) = E[a^(τ_g − t(x))]` for every admissible timed
situation `σ`, every goal `g` of a counted human `h` (`IsGoal`) and every start state `x`; the
expectation is over the law of the hitting time (`hitTimeLaw`), no hit counting 0.

* `C`: the capability object on the general layer over ℝ, whose form is claimed

The result is the proposition that `C` has this form for some `a`. -/
def SMGACIdForm (C : GACObject ℝ) : Prop :=
  ∃ a : ℝ, 0 < a ∧ a < 1 ∧
    ∀ (σ : TimedSit ℝ) (h : σ.S.M) (g : σ.Γ) (x : σ.X), σ.Adm → σ.IsGoal h g →
      σ.start x = true →
      σ.capv C h g x = (σ.hitTimeLaw h g x).expect fun o => match o with
        | some k => Real.rpow a k
        | none => 0

/-- **the form of (M4) with `f = id`**: the capability is formula (1) in time, `C = E a^(τ_g − t)`
with `0 < a < 1`, at every start state of every admissible situation of the Tick domain; the
EMPO paper's capability with `γ_h = a`, and `TickGACPowForm` with `s = 1`.
In a formula: there is `a ∈ (0, 1)` with `C_h^g(x) = E[a^(τ_g − t(x))]` for every admissible
situation `σ` of the Tick domain, every goal `g` of a counted human `h` and every start state `x`;
the hitting time is an integer number of units, no hit counting 0.

* `C`: the capability object on the general layer over ℝ, whose form is claimed

The result is the proposition that `C` has this form for some `a`. -/
def TickGACIdForm (C : GACObject ℝ) : Prop :=
  ∃ a : ℝ, 0 < a ∧ a < 1 ∧
    ∀ (σ : TickSit ℝ) (h : σ.S.M) (g : σ.Γ) (x : σ.X), σ.Adm → σ.IsGoal h g →
      σ.start x = true →
      σ.capv C h g x = (σ.hitTimeLaw h g x).expect fun o => match o with
        | some k => a ^ k.toNat
        | none => 0

/-! ### The claims -/

/-- **the level C with (CD-t) gives the power form on the timed part**, as a claim (ruling 101).
Status [holds emptily, proved in Lean: `smFirstTheoremGACPow`; no capability object meets (C1c),
(C2a) and (C5a) on the timed part, `not_axiomsC1cC2aC5aSM`].  The argument by hand
(`notes/phase-a-level-c-selection.md`, Section 3): (i) `SMFirstTheoremGAC` gives `f`, `a` with
`f(C) = E a^τ`; the values of `C` lie in `[0, 1]` (`C ≤ 1` by (C3-t); `C ≥ 0` by (C2a), (C5a) and
the intermediate value theorem on mixtures of steps of duration 0 [a sketch]), so `C = f⁻¹(E a^τ)`.
(ii) At a sure wait of duration `d` the hitting time is shifted by `d`: `f(C(x₀)) = a^d f(C(x))`.
(iii) With `x` in the goal (`C(x) = 1`, realised by `SemiMarkovModel.delay_sureWait`),
`f(φ d) = a^d`; `φ` maps `[0, ∞)` onto `(0, 1]`.  (iv) The values `C(x)` before a wait fill `[0, 1]`
(a delay keeps the law at `x`), so `f(v u) = f(v) f(u)` for `v ∈ (0, 1]`, `u ∈ [0, 1]`.  (v)
`G = log₂ ∘ f` on `(0, 1]`, with `G x = −G(1/x)` for `x > 1`, is strictly increasing and turns
products into sums on `(0, ∞)`; Q3 gives `G = λ log₂` with `λ > 0`, so `f u = u^λ` and
`C = (E a^τ)^(1/λ)`.

The claim has no parameters; inside it, the named hypotheses Q1 for lotteries
(`QuasiArithRepLottery`) and Q3 (`AdditiveOuter`), which `SMFirstTheoremGAC` takes, come first;
then for every capability object `C` over ℝ the readings (C1c), (C2a), (C3-t), (C4-t), (C5a)
(`AxiomC1cSM`, `AxiomC2aSM`, `AxiomC3tSM`, `AxiomC4tSM`, `AxiomC5aSM`) and (CD-t)
(`AxiomCDtSM`).  Its conclusion is `SMGACPowForm C`. -/
def SMFirstTheoremGACPow : Prop :=
  QuasiArithRepLottery → AdditiveOuter →
  ∀ (C : GACObject ℝ), AxiomC1cSM C → AxiomC2aSM C → AxiomC3tSM C → AxiomC4tSM C →
    AxiomC5aSM C → AxiomCDtSM C → SMGACPowForm C

/-- **`SMFirstTheoremGACPow` holds emptily** [proved]: no capability object meets its hypotheses
(C1c), (C2a) and (C5a) on the timed part (`not_axiomsC1cC2aC5aSM`); the other hypotheses are not
used.

It has no parameters; the result is the claim `SMFirstTheoremGACPow`. -/
theorem smFirstTheoremGACPow : SMFirstTheoremGACPow := by
  intro _ _ C
  intros
  exact (not_axiomsC1cC2aC5aSM ⟨C, ‹_›, ‹_›, ‹_›⟩).elim

/-- **the level C with (CF-t) gives `f = id` on the timed part**, as a claim (ruling 101).  Status
[holds emptily, proved in Lean: `smFirstTheoremGACId`; no capability object meets (C1c), (C2a) and
(C5a) on the timed part, `not_axiomsC1cC2aC5aSM`].  The argument by hand
(`notes/phase-a-level-c-selection.md`, Section 3): (i) as in `SMFirstTheoremGACPow`.  (ii) At a risk
`1 − p` of failure before `x`, the law of the hitting time is `p` times that at `x`, with `1 − p` on
`none`: `f(C(x₀)) = p f(C(x))`.  (iii) With `x` in the goal (realised by
`SemiMarkovModel.failRisk_failRisk`), (CF-t) gives `f p = p` for `p ∈ (0, 1]`; with `f 0 = 0`,
`f = id` on `[0, 1]` and `C = E a^τ`.  Q3 enters only through `SMFirstTheoremGAC`.

The claim has no parameters; inside it, the named hypotheses Q1 for lotteries
(`QuasiArithRepLottery`) and Q3 (`AdditiveOuter`) come first; then for every capability object
`C` over ℝ the readings (C1c), (C2a), (C3-t), (C4-t), (C5a) on the timed part and (CF-t)
(`AxiomCFtSM`).  Its conclusion is `SMGACIdForm C`. -/
def SMFirstTheoremGACId : Prop :=
  QuasiArithRepLottery → AdditiveOuter →
  ∀ (C : GACObject ℝ), AxiomC1cSM C → AxiomC2aSM C → AxiomC3tSM C → AxiomC4tSM C →
    AxiomC5aSM C → AxiomCFtSM C → SMGACIdForm C

/-- **`SMFirstTheoremGACId` holds emptily** [proved]: no capability object meets its hypotheses
(C1c), (C2a) and (C5a) on the timed part (`not_axiomsC1cC2aC5aSM`); the other hypotheses are not
used.

It has no parameters; the result is the claim `SMFirstTheoremGACId`. -/
theorem smFirstTheoremGACId : SMFirstTheoremGACId := by
  intro _ _ C
  intros
  exact (not_axiomsC1cC2aC5aSM ⟨C, ‹_›, ‹_›, ‹_›⟩).elim

/-- **(CR-t) follows from the level C on the timed part**, as a claim (ruling 101).  Status [holds
emptily, proved in Lean: `findingCRtSM`; no capability object meets (C1c), (C2a) and (C5a) on the
timed part, `not_axiomsC1cC2aC5aSM`].  The argument by hand: by (i) of `SMFirstTheoremGACPow`,
`f(C(x₀)) = a^d p f(C(x))` and `f(C(y₀)) = p a^d f(C(y))`, and `f` is injective on `[0, 1]`.  (CR-t)
does not follow from (C1c) alone (a function of the law of the hitting time need not be injective,
nor respect the shift and the mixture); read with one state in place of `x` and `y` in one situation
it does, the two laws of the hitting time being equal.

The claim has no parameters; inside it, the named hypotheses Q1 for lotteries
(`QuasiArithRepLottery`) and Q3 (`AdditiveOuter`) come first; then for every capability object
`C` over ℝ the readings (C1c), (C2a), (C3-t), (C4-t), (C5a) on the timed part.  Its conclusion is
(CR-t), `AxiomCRtSM C`. -/
def FindingCRtSM : Prop :=
  QuasiArithRepLottery → AdditiveOuter →
  ∀ (C : GACObject ℝ), AxiomC1cSM C → AxiomC2aSM C → AxiomC3tSM C → AxiomC4tSM C →
    AxiomC5aSM C → AxiomCRtSM C

/-- **`FindingCRtSM` holds emptily** [proved]: no capability object meets its hypotheses (C1c),
(C2a) and (C5a) on the timed part (`not_axiomsC1cC2aC5aSM`); the other hypotheses are not used.

It has no parameters; the result is the claim `FindingCRtSM`. -/
theorem findingCRtSM : FindingCRtSM := by
  intro _ _ C
  intros
  exact (not_axiomsC1cC2aC5aSM ⟨C, ‹_›, ‹_›, ‹_›⟩).elim

/-- **the level C with (CD-t) gives the power form on the Tick domain**, as a claim (ruling 101).
Status [holds emptily, proved in Lean: `tickFirstTheoremGACPow`; no capability object meets (C1c),
(C2a) and (C5a) on the Tick domain, `not_axiomsC1cC2aC5aTick`].  It was expected to fail [by hand]
(`notes/phase-a-level-c-selection.md`, Section 3): the durations 0 and 1 give only `f(φ u) = a f(u)`
with `φ = φ 1` (step (iii) of `SMFirstTheoremGACPow` needs the waits of every real duration), which
a log-periodic `f` meets; the counter-model meant for it, `FindingCDtTickNotPow`, is false
(`not_findingCDtTickNotPow`) for the same reason. The claim with (CD-tr) (ruling 104) is
`TickFirstTheoremGACPowRand`; both claims stay, as both axioms do.

The claim has no parameters; inside it, the named hypothesis Q1 for lotteries
(`QuasiArithRepLottery`), which `TickFirstTheoremGAC` takes, comes first; then for every
capability object `C` over ℝ the readings (C1c), (C2a), (C3-t), (C4-t), (C5a) on the Tick domain
(`AxiomC1cTick`, `AxiomC2aTick`, `AxiomC3t`, `AxiomC4t`, `AxiomC5aTick`) and (CD-t)
(`AxiomCDtTick`).  Its conclusion is `TickGACPowForm C`. -/
def TickFirstTheoremGACPow : Prop :=
  QuasiArithRepLottery →
  ∀ (C : GACObject ℝ), AxiomC1cTick C → AxiomC2aTick C → AxiomC3t C → AxiomC4t C →
    AxiomC5aTick C → AxiomCDtTick C → TickGACPowForm C

/-- **`TickFirstTheoremGACPow` holds emptily** [proved]: no capability object meets its hypotheses
(C1c), (C2a) and (C5a) on the Tick domain (`not_axiomsC1cC2aC5aTick`); the other hypotheses are not
used.

It has no parameters; the result is the claim `TickFirstTheoremGACPow`. -/
theorem tickFirstTheoremGACPow : TickFirstTheoremGACPow := by
  intro _ C
  intros
  exact (not_axiomsC1cC2aC5aTick ⟨C, ‹_›, ‹_›, ‹_›⟩).elim

/-- **the level C with (CF-t) gives `f = id` on the Tick domain**, as a claim (ruling 101).  Status
[holds emptily, proved in Lean: `tickFirstTheoremGACId`; no capability object meets (C1c), (C2a) and
(C5a) on the Tick domain, `not_axiomsC1cC2aC5aTick`].  The argument by hand is that of
`SMFirstTheoremGACId`, with `TickFirstTheoremGAC` for step (i) and `TickModel.failRisk_failRisk` for
the risks; the event of the risk has the duration 0, which the domain allows.

The claim has no parameters; inside it, the named hypothesis Q1 for lotteries
(`QuasiArithRepLottery`) comes first; then for every capability object `C` over ℝ the readings
(C1c), (C2a), (C3-t), (C4-t), (C5a) on the Tick domain and (CF-t) (`AxiomCFtTick`).  Its
conclusion is `TickGACIdForm C`. -/
def TickFirstTheoremGACId : Prop :=
  QuasiArithRepLottery →
  ∀ (C : GACObject ℝ), AxiomC1cTick C → AxiomC2aTick C → AxiomC3t C → AxiomC4t C →
    AxiomC5aTick C → AxiomCFtTick C → TickGACIdForm C

/-- **`TickFirstTheoremGACId` holds emptily** [proved]: no capability object meets its hypotheses
(C1c), (C2a) and (C5a) on the Tick domain (`not_axiomsC1cC2aC5aTick`); the other hypotheses are not
used.

It has no parameters; the result is the claim `TickFirstTheoremGACId`. -/
theorem tickFirstTheoremGACId : TickFirstTheoremGACId := by
  intro _ C
  intros
  exact (not_axiomsC1cC2aC5aTick ⟨C, ‹_›, ‹_›, ‹_›⟩).elim

/-- **(CR-t) follows from the level C on the Tick domain**, as a claim (ruling 101).  Status [holds
emptily, proved in Lean: `findingCRtTick`; no capability object meets (C1c), (C2a) and (C5a) on the
Tick domain, `not_axiomsC1cC2aC5aTick`].  The argument by hand is that of `FindingCRtSM`, with
`TickFirstTheoremGAC`.

The claim has no parameters; inside it, the named hypothesis Q1 for lotteries
(`QuasiArithRepLottery`) comes first; then for every capability object `C` over ℝ the readings
(C1c), (C2a), (C3-t), (C4-t), (C5a) on the Tick domain.  Its conclusion is (CR-t),
`AxiomCRtTick C`. -/
def FindingCRtTick : Prop :=
  QuasiArithRepLottery →
  ∀ (C : GACObject ℝ), AxiomC1cTick C → AxiomC2aTick C → AxiomC3t C → AxiomC4t C →
    AxiomC5aTick C → AxiomCRtTick C

/-- **`FindingCRtTick` holds emptily** [proved]: no capability object meets its hypotheses (C1c),
(C2a) and (C5a) on the Tick domain (`not_axiomsC1cC2aC5aTick`); the other hypotheses are not used.

It has no parameters; the result is the claim `FindingCRtTick`. -/
theorem findingCRtTick : FindingCRtTick := by
  intro _ C
  intros
  exact (not_axiomsC1cC2aC5aTick ⟨C, ‹_›, ‹_›, ‹_›⟩).elim

/-- **(CR-t) read in one situation follows from (C1c) on the timed part**, as a claim.  Status
[proved in Lean: `findingCRtOneSM`].  By hand: both `x₀` and `y₀` have the law of the hitting
time `p` times that from `x` shifted by `d`, with `1 − p` on `none` (`TimedSit.SureWait`,
`TimedSit.FailRisk`), so (C1c) gives equal capabilities.  So, unlike the reading with two
situations, this reading selects nothing beyond (C1c).

The claim has no parameters; inside it, for every capability object `C` over ℝ, the hypothesis is
(C1c) on the timed part (`AxiomC1cSM`).  Its conclusion is `AxiomCRtOneSM C`. -/
def FindingCRtOneSM : Prop :=
  ∀ (C : GACObject ℝ), AxiomC1cSM C → AxiomCRtOneSM C

/-- **(CR-t) read in one situation follows from (C1c) on the Tick domain**, as a claim.  Status
[proved in Lean: `findingCRtOneTick`]; the argument is that of `FindingCRtOneSM`.

The claim has no parameters; inside it, for every capability object `C` over ℝ, the hypothesis is
(C1c) on the Tick domain (`AxiomC1cTick`).  Its conclusion is `AxiomCRtOneTick C`. -/
def FindingCRtOneTick : Prop :=
  ∀ (C : GACObject ℝ), AxiomC1cTick C → AxiomCRtOneTick C

/-- **`FindingCRtOneSM` holds** [proved]: by the split of the hitting time at the first event,
`x₀` (a sure wait of `d` before a risk `1 − p` before `x`) and `y₀` (the risk before the wait)
both have the law of the hitting time `p` times that from `x` shifted by `d`, with `1 − p` on
`none` (`TimedSit.levelCRt_sureWait`, `TimedSit.levelCRt_failRisk`), also where an event ends at
a terminal state outside the start states; (C1c) then gives equal capabilities.

It has no parameters; the result is the claim `FindingCRtOneSM`. -/
theorem findingCRtOneSM : FindingCRtOneSM := by
  intro C hC σ h g x₀ x₁ y₀ y₁ x d p hA hg hw hr hr' hw'
  obtain ⟨hs₀, -, hT₀, -, hd₀, hv₀⟩ := hw
  obtain ⟨-, -, hT₁, hnt₁, hd₁, z, -, hz, hTz, hN⟩ := hr
  obtain ⟨hs₀', -, hT₀', hnt₀', hd₀', z', -, hz', hTz', hN'⟩ := hr'
  obtain ⟨-, -, hT₁', -, hd₁', hv₁'⟩ := hw'
  refine hC σ h g x₀ σ h g y₀ hA hA hg hg hs₀ hs₀' ?_
  rw [FinDist.toFinsupp, FinDist.toFinsupp, σ.levelCRt_sureWait hA hg hT₀ hd₀ hv₀,
    σ.levelCRt_failRisk hA hg hT₁ hnt₁ hd₁ hz hTz hN,
    σ.levelCRt_failRisk hA hg hT₀' hnt₀' hd₀' hz' hTz' hN',
    σ.levelCRt_sureWait hA hg hT₁' hd₁' hv₁']
  simp

/-- **`FindingCRtOneTick` holds** [proved]: the argument of `findingCRtOneSM`, with
`TickSit.levelCRt_sureWait` and `TickSit.levelCRt_failRisk`.

It has no parameters; the result is the claim `FindingCRtOneTick`. -/
theorem findingCRtOneTick : FindingCRtOneTick := by
  intro C hC σ h g x₀ x₁ y₀ y₁ x d p hA hg hw hr hr' hw'
  obtain ⟨hs₀, -, hT₀, -, hd₀, hv₀⟩ := hw
  obtain ⟨-, -, hT₁, hnt₁, hd₁, z, -, hz, hTz, hN⟩ := hr
  obtain ⟨hs₀', -, hT₀', hnt₀', hd₀', z', -, hz', hTz', hN'⟩ := hr'
  obtain ⟨-, -, hT₁', -, hd₁', hv₁'⟩ := hw'
  refine hC σ h g x₀ σ h g y₀ hA hA hg hg hs₀ hs₀' ?_
  rw [FinDist.toFinsupp, FinDist.toFinsupp, σ.levelCRt_sureWait hA hg hT₀ hd₀ hv₀,
    σ.levelCRt_failRisk hA hg hT₁ hnt₁ hd₁ hz hTz hN,
    σ.levelCRt_failRisk hA hg hT₀' hnt₀' hd₀' hz' hTz' hN',
    σ.levelCRt_sureWait hA hg hT₁' hd₁' hv₁']
  simp

/-! ### The candidates and their verdicts -/

/-- **the candidate with `f = id`**: the EMPO paper's capability (`paperGAC`) with the rate `ω`
for the robot and every human, at every state.  On an admissible timed situation it is
`E e^(−ω (τ_g − t))`, formula (1) in time with `a = e^(−ω)`, at the start states [proved in Lean:
`TimedSit.selCPaper_capv`, `TickSit.selCPaper_capv`].

* `ω`: the rate of discount per unit of time

The result is a capability object over ℝ. -/
noncomputable def selCPaper (ω : ℝ) : GACObject ℝ :=
  paperGAC (RuleFamily.paper (Discount.ofRate ω) (Discount.ofRate ω))

/-- **the candidate with `f` a power**: the `s`-th power of `selCPaper ω`, the form
`SMGACPowForm` (`TickGACPowForm`) with the exponent `s` and `a = e^(−ω)` [by hand].

* `ω`: the rate of discount per unit of time
* `s`: the exponent

The result is a capability object over ℝ, with the rule of `selCPaper ω`. -/
noncomputable def selCCandPow (ω s : ℝ) : GACObject ℝ where
  rule := (selCPaper ω).rule
  val := fun {_ _ _ _} W H π h g x => (selCPaper ω).val W H π h g x ^ s

/-- the inverse on `[0, 1]` of `g x = (x + x²) / 2`: `(√(1 + 8 y) − 1) / 2`.

* `y`: the value of `g`

The result is a real number, in `[0, 1]` for `y ∈ [0, 1]`. -/
noncomputable def selCGInv (y : ℝ) : ℝ := (Real.sqrt (1 + 8 * y) - 1) / 2

/-- **a candidate with `f` not a power**: `g⁻¹` of `selCPaper ω` for `g x = (x + x²) / 2`, the
counter-model of `notes/phase-a-gac-ip.md`, Section 12, item 2: it has `SMGACForm` and
`TickGACForm` with `f = g` [by hand].

* `ω`: the rate of discount per unit of time

The result is a capability object over ℝ, with the rule of `selCPaper ω`. -/
noncomputable def selCCandNonPow (ω : ℝ) : GACObject ℝ where
  rule := (selCPaper ω).rule
  val := fun {_ _ _ _} W H π h g x => selCGInv ((selCPaper ω).val W H π h g x)

/-- a log-periodic function on `[0, 1]`: `ψ v = v (1 + ε sin(2π ln v / ω))` with
`ε = ω / (2 (ω + 2π))`.  For `ω > 0` it is continuous and strictly increasing on `[0, 1]`
(`ψ' ≥ 1 − ε (1 + 2π/ω) > 0`), `ψ 0 = 0`, `ψ 1 = 1`, `ψ(e^(−ω) v) = e^(−ω) ψ(v)`, and it is no
power [by hand].  Proved in Lean: it is injective on `[0, ∞)` (`selCLogPer_injOn`) and
`ψ(e^(−ω d) v) = e^(−ω d) ψ(v)` for every integer `d` and `v ≥ 0` (`selCLogPer_shift`).

* `ω`: the rate of discount per unit of time, the period of `ψ` in `ln v`
* `v`: the argument

The result is a real number. -/
noncomputable def selCLogPer (ω v : ℝ) : ℝ :=
  v * (1 + ω / (2 * (ω + 2 * Real.pi)) * Real.sin (2 * Real.pi * Real.log v / ω))

/-- **a candidate with `f` not a power that meets (CD-t) on the Tick domain**: `ψ` of
`selCPaper ω` for the log-periodic `ψ = selCLogPer ω`.  It has `TickGACForm` with `f = ψ⁻¹`; a
wait of one unit multiplies `E a^τ` by `a = e^(−ω)` and so the capability by `a` [by hand].

* `ω`: the rate of discount per unit of time

The result is a capability object over ℝ, with the rule of `selCPaper ω`. -/
noncomputable def selCCandLogPer (ω : ℝ) : GACObject ℝ where
  rule := (selCPaper ω).rule
  val := fun {_ _ _ _} W H π h g x => selCLogPer ω ((selCPaper ω).val W H π h g x)

/-! ### The candidates on the laws of the hitting time -/

/-- **`selCPaper` is `levelCEndGAC` at a state where no move inside an event lands**: there both
are the capability with the discount of the hold as the weight.

* `ω`: the rate of discount
* `S`: the signature (implicit)
* `Γ`, `X`: the goal labels and the states (implicit)
* `W`: the world model over ℝ
* `H`: the record
* `π`: the robot's profile
* `h`: the human
* `g`: the goal
* `x`: the state (implicit)
* `hx`: no move inside an event lands at `x`

The result is `(selCPaper ω).val W H π h g x = (levelCEndGAC ω).val W H π h g x`. -/
theorem selCPaper_val_eq_levelCEnd (ω : ℝ) {S : GameSig} {Γ X : Type} (W : WorldModel S X ℝ)
    (H : HumanModel S (GoalSet Γ Γ X ℝ) Γ X ℝ) (π : Profile S ℝ) (h : S.M) (g : Γ) {x : X}
    (hx : ¬ ∃ m, W.IsMove m ∧ W.wp m.e m.y = false ∧ m.dst = x) :
    (selCPaper ω).val W H π h g x = (levelCEndGAC ω).val W H π h g x := by
  simp only [selCPaper, paperGAC, levelCEndGAC, hx, ↓reduceIte]
  rfl

/-- **`selCPaper` is `E e^(−ω τ)` at a start state of the timed part** [proved]: for a goal of a
counted human of an admissible timed situation, with `τ` the hitting time and `e^(−ω τ)` read as
0 where the goal is not hit (from `levelCEnd_capv_hitTime`).

* `σ`: the timed situation over ℝ
* `ω`: the rate of discount
* `hA`: `σ` is admissible
* `h`: the human (implicit)
* `g`: the goal (implicit)
* `hg`: `g` is a goal of the counted human `h`
* `x`: the state (implicit)
* `hx`: `x` is a start state

The result is `σ.capv (selCPaper ω) h g x = E[e^(−ω τ)]` under `σ.hitTimeLaw h g x`. -/
theorem TimedSit.selCPaper_capv (σ : TimedSit ℝ) (ω : ℝ) (hA : σ.Adm) {h : σ.S.M} {g : σ.Γ}
    (hg : σ.IsGoal h g) {x : σ.X} (hx : σ.start x = true) :
    σ.capv (selCPaper ω) h g x =
      (σ.hitTimeLaw h g x).expect fun o => (o.map (expFactor ω)).getD 0 := by
  rw [← σ.levelCEnd_capv_hitTime ω hA hg hx]
  exact selCPaper_val_eq_levelCEnd ω σ.W σ.H σ.π h g
    (levelCEnd_not_sub_of_start σ.W hA.1.1.starts hx)

/-- **`selCPaper` is `E e^(−ω τ)` at a start state of the Tick domain** [proved]: as
`TimedSit.selCPaper_capv`, with integer times.

* `σ`: the situation of the Tick domain over ℝ
* `ω`: the rate of discount
* `hA`: `σ` is admissible
* `h`: the human (implicit)
* `g`: the goal (implicit)
* `hg`: `g` is a goal of the counted human `h`
* `x`: the state (implicit)
* `hx`: `x` is a start state

The result is `σ.capv (selCPaper ω) h g x = E[e^(−ω τ)]` under `σ.hitTimeLaw h g x`. -/
theorem TickSit.selCPaper_capv (σ : TickSit ℝ) (ω : ℝ) (hA : σ.Adm) {h : σ.S.M} {g : σ.Γ}
    (hg : σ.IsGoal h g) {x : σ.X} (hx : σ.start x = true) :
    σ.capv (selCPaper ω) h g x =
      (σ.hitTimeLaw h g x).expect fun o => (o.map fun k : ℤ => expFactor ω k).getD 0 := by
  rw [← σ.levelCEnd_capv_hitTime ω hA hg hx]
  exact selCPaper_val_eq_levelCEnd ω σ.W σ.H σ.π h g
    (levelCEnd_not_sub_of_start σ.W hA.1.starts hx)

/-- **(CD-t) on the timed part for a function of `selCPaper`** [proved]: if the capability of `C`
is `F` of that of `selCPaper ω` and `F (e^(−ω d) c) = φ d · F c` for `c ≥ 0`, then `C` meets
(CD-t) with the factor `φ`; a sure wait of duration `d` multiplies `selCPaper ω` by `e^(−ω d)`
(`TimedSit.levelCRt_disc_sureWait`).

* `ω`: the rate of discount
* `C`: the capability object
* `F`: the function of the capability of `selCPaper ω`
* `φ`: the factor, by the duration of the wait
* `hC`: in every timed situation the capability of `C` is `F` of that of `selCPaper ω`
* `hF`: `F (expFactor ω d * c) = φ d * F c` for every duration `d` and every `c ≥ 0`

The result is `AxiomCDtSM C`. -/
theorem axiomCDtSM_of_selCPaper (ω : ℝ) (C : GACObject ℝ) (F φ : ℝ → ℝ)
    (hC : ∀ (σ : TimedSit ℝ) (h : σ.S.M) (g : σ.Γ) (x : σ.X),
      σ.capv C h g x = F (σ.capv (selCPaper ω) h g x))
    (hF : ∀ d c, 0 ≤ c → F (expFactor ω d * c) = φ d * F c) : AxiomCDtSM C := by
  refine ⟨φ, fun σ h g x₀ x d hA hg hw => ?_⟩
  obtain ⟨hs₀, hs, hT₀, -, hd, hv⟩ := hw
  rw [hC, hC, σ.selCPaper_capv ω hA hg hs₀, σ.selCPaper_capv ω hA hg hs,
    σ.levelCRt_disc_sureWait ω hA hg hT₀ hd hv]
  exact hF d _ (σ.levelCRt_disc_nonneg ω hA hg x)

/-- **(CD-t) on the Tick domain for a function of `selCPaper`** [proved]: as
`axiomCDtSM_of_selCPaper`, with integer durations (`TickSit.levelCRt_disc_sureWait`).

* `ω`: the rate of discount
* `C`: the capability object
* `F`: the function of the capability of `selCPaper ω`
* `φ`: the factor, by the duration of the wait
* `hC`: in every situation of the Tick domain the capability of `C` is `F` of that of
  `selCPaper ω`
* `hF`: `F (expFactor ω d * c) = φ d * F c` for every integer `d` and every `c ≥ 0`

The result is `AxiomCDtTick C`. -/
theorem axiomCDtTick_of_selCPaper (ω : ℝ) (C : GACObject ℝ) (F : ℝ → ℝ) (φ : ℤ → ℝ)
    (hC : ∀ (σ : TickSit ℝ) (h : σ.S.M) (g : σ.Γ) (x : σ.X),
      σ.capv C h g x = F (σ.capv (selCPaper ω) h g x))
    (hF : ∀ (d : ℤ) c, 0 ≤ c → F (expFactor ω d * c) = φ d * F c) : AxiomCDtTick C := by
  refine ⟨φ, fun σ h g x₀ x d hA hg hw => ?_⟩
  obtain ⟨hs₀, hs, hT₀, -, hd, hv⟩ := hw
  rw [hC, hC, σ.selCPaper_capv ω hA hg hs₀, σ.selCPaper_capv ω hA hg hs,
    σ.levelCRt_disc_sureWait ω hA hg hT₀ hd hv]
  exact hF d _ (σ.levelCRt_disc_nonneg ω hA hg x)

/-- **`selCPaper` meets (CF-t) on the timed part** [proved]: a risk `1 − p` of failure
multiplies `E e^(−ω τ)` by `p` (`TimedSit.levelCRt_disc_failRisk`).

* `ω`: the rate of discount

The result is `AxiomCFtSM (selCPaper ω)`. -/
theorem selCPaper_axiomCFtSM (ω : ℝ) : AxiomCFtSM (selCPaper ω) := by
  intro σ h g x₀ x p hA hg hr
  obtain ⟨hs₀, hs, hT₀, hnt, hd, z, -, hz, hTz, hN⟩ := hr
  rw [σ.selCPaper_capv ω hA hg hs₀, σ.selCPaper_capv ω hA hg hs,
    σ.levelCRt_disc_failRisk ω hA hg hT₀ hnt hd hz hTz hN]

/-- **`selCPaper` meets (CF-t) on the Tick domain** [proved]: as `selCPaper_axiomCFtSM`
(`TickSit.levelCRt_disc_failRisk`).

* `ω`: the rate of discount

The result is `AxiomCFtTick (selCPaper ω)`. -/
theorem selCPaper_axiomCFtTick (ω : ℝ) : AxiomCFtTick (selCPaper ω) := by
  intro σ h g x₀ x p hA hg hr
  obtain ⟨hs₀, hs, hT₀, hnt, hd, z, -, hz, hTz, hN⟩ := hr
  rw [σ.selCPaper_capv ω hA hg hs₀, σ.selCPaper_capv ω hA hg hs,
    σ.levelCRt_disc_failRisk ω hA hg hT₀ hnt hd hz hTz hN]

/-- **(CR-t) on the timed part for an injective function of `selCPaper`** [proved]: if the
capability of `C` is `F` of that of `selCPaper ω` and `F` is injective on `[0, ∞)`, then `C`
meets (CR-t): `C(x) = C(y)` gives equal values `c` of `selCPaper ω` at `x` and `y`, and both
`x₀` and `y₀` have the value `p e^(−ω d) c`.

* `ω`: the rate of discount
* `C`: the capability object
* `F`: the function of the capability of `selCPaper ω`
* `hC`: in every timed situation the capability of `C` is `F` of that of `selCPaper ω`
* `hinj`: `F` is injective on `[0, ∞)`

The result is `AxiomCRtSM C`. -/
theorem axiomCRtSM_of_selCPaper (ω : ℝ) (C : GACObject ℝ) (F : ℝ → ℝ)
    (hC : ∀ (σ : TimedSit ℝ) (h : σ.S.M) (g : σ.Γ) (x : σ.X),
      σ.capv C h g x = F (σ.capv (selCPaper ω) h g x))
    (hinj : ∀ a b, 0 ≤ a → 0 ≤ b → F a = F b → a = b) : AxiomCRtSM C := by
  intro σ₁ h₁ g₁ x₀ x₁ x σ₂ h₂ g₂ y₀ y₁ y d p hA₁ hA₂ hg₁ hg₂ hw₁ hr₁ hr₂ hw₂ hxy
  obtain ⟨hs₀, -, hT₀, -, hd₀, hv₀⟩ := hw₁
  obtain ⟨-, hs, hT₁, hnt₁, hd₁, z, -, hz, hTz, hN⟩ := hr₁
  obtain ⟨hs₀', -, hT₀', hnt₀', hd₀', z', -, hz', hTz', hN'⟩ := hr₂
  obtain ⟨-, hs', hT₁', -, hd₁', hv₁'⟩ := hw₂
  rw [hC, hC, σ₁.selCPaper_capv ω hA₁ hg₁ hs, σ₂.selCPaper_capv ω hA₂ hg₂ hs'] at hxy
  have hc := hinj _ _ (σ₁.levelCRt_disc_nonneg ω hA₁ hg₁ x)
    (σ₂.levelCRt_disc_nonneg ω hA₂ hg₂ y) hxy
  rw [hC, hC, σ₁.selCPaper_capv ω hA₁ hg₁ hs₀, σ₂.selCPaper_capv ω hA₂ hg₂ hs₀',
    σ₁.levelCRt_disc_sureWait ω hA₁ hg₁ hT₀ hd₀ hv₀,
    σ₁.levelCRt_disc_failRisk ω hA₁ hg₁ hT₁ hnt₁ hd₁ hz hTz hN,
    σ₂.levelCRt_disc_failRisk ω hA₂ hg₂ hT₀' hnt₀' hd₀' hz' hTz' hN',
    σ₂.levelCRt_disc_sureWait ω hA₂ hg₂ hT₁' hd₁' hv₁', hc]
  congr 1
  ring

/-- **(CR-t) on the Tick domain for an injective function of `selCPaper`** [proved]: as
`axiomCRtSM_of_selCPaper`, with integer durations.

* `ω`: the rate of discount
* `C`: the capability object
* `F`: the function of the capability of `selCPaper ω`
* `hC`: in every situation of the Tick domain the capability of `C` is `F` of that of
  `selCPaper ω`
* `hinj`: `F` is injective on `[0, ∞)`

The result is `AxiomCRtTick C`. -/
theorem axiomCRtTick_of_selCPaper (ω : ℝ) (C : GACObject ℝ) (F : ℝ → ℝ)
    (hC : ∀ (σ : TickSit ℝ) (h : σ.S.M) (g : σ.Γ) (x : σ.X),
      σ.capv C h g x = F (σ.capv (selCPaper ω) h g x))
    (hinj : ∀ a b, 0 ≤ a → 0 ≤ b → F a = F b → a = b) : AxiomCRtTick C := by
  intro σ₁ h₁ g₁ x₀ x₁ x σ₂ h₂ g₂ y₀ y₁ y d p hA₁ hA₂ hg₁ hg₂ hw₁ hr₁ hr₂ hw₂ hxy
  obtain ⟨hs₀, -, hT₀, -, hd₀, hv₀⟩ := hw₁
  obtain ⟨-, hs, hT₁, hnt₁, hd₁, z, -, hz, hTz, hN⟩ := hr₁
  obtain ⟨hs₀', -, hT₀', hnt₀', hd₀', z', -, hz', hTz', hN'⟩ := hr₂
  obtain ⟨-, hs', hT₁', -, hd₁', hv₁'⟩ := hw₂
  rw [hC, hC, σ₁.selCPaper_capv ω hA₁ hg₁ hs, σ₂.selCPaper_capv ω hA₂ hg₂ hs'] at hxy
  have hc := hinj _ _ (σ₁.levelCRt_disc_nonneg ω hA₁ hg₁ x)
    (σ₂.levelCRt_disc_nonneg ω hA₂ hg₂ y) hxy
  rw [hC, hC, σ₁.selCPaper_capv ω hA₁ hg₁ hs₀, σ₂.selCPaper_capv ω hA₂ hg₂ hs₀',
    σ₁.levelCRt_disc_sureWait ω hA₁ hg₁ hT₀ hd₀ hv₀,
    σ₁.levelCRt_disc_failRisk ω hA₁ hg₁ hT₁ hnt₁ hd₁ hz hTz hN,
    σ₂.levelCRt_disc_failRisk ω hA₂ hg₂ hT₀' hnt₀' hd₀' hz' hTz' hN',
    σ₂.levelCRt_disc_sureWait ω hA₂ hg₂ hT₁' hd₁' hv₁', hc]
  congr 1
  ring

/-- A power with a nonzero exponent is injective on `[0, ∞)`.

* `s`: the exponent (implicit)
* `hs`: `s ≠ 0`
* `a`, `b`: the two arguments (implicit)
* `ha`: `0 ≤ a`
* `hb`: `0 ≤ b`
* `hab`: `a ^ s = b ^ s`

The result is `a = b`. -/
theorem selCRpow_inj {s : ℝ} (hs : s ≠ 0) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a ^ s = b ^ s) : a = b := by
  rw [← Real.rpow_rpow_inv ha hs, hab, Real.rpow_rpow_inv hb hs]

/-- `selCGInv` is injective on `[0, ∞)`.

* `a`, `b`: the two arguments (implicit)
* `ha`: `0 ≤ a`
* `hb`: `0 ≤ b`
* `hab`: `selCGInv a = selCGInv b`

The result is `a = b`. -/
theorem selCGInv_inj {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : selCGInv a = selCGInv b) :
    a = b := by
  unfold selCGInv at hab
  have h : Real.sqrt (1 + 8 * a) = Real.sqrt (1 + 8 * b) := by linarith
  rw [Real.sqrt_inj (by linarith) (by linarith)] at h
  linarith

/-- `selCLogPer ω 0 = 0`.

* `ω`: the rate of discount

The result is `selCLogPer ω 0 = 0`. -/
theorem selCLogPer_zero (ω : ℝ) : selCLogPer ω 0 = 0 := by
  simp [selCLogPer]

/-- **`selCLogPer` commutes with the factor of a wait of an integer duration**:
`ψ(e^(−ω d) c) = e^(−ω d) ψ(c)` for `c ≥ 0`, as `sin` has the period `2π`.

* `ω`: the rate of discount
* `hω`: `ω ≠ 0`
* `d`: the duration, an integer
* `c`: the argument (implicit)
* `hc`: `0 ≤ c`

The result is `selCLogPer ω (expFactor ω d * c) = expFactor ω d * selCLogPer ω c`. -/
theorem selCLogPer_shift (ω : ℝ) (hω : ω ≠ 0) (d : ℤ) {c : ℝ} (hc : 0 ≤ c) :
    selCLogPer ω (expFactor ω d * c) = expFactor ω d * selCLogPer ω c := by
  rcases hc.eq_or_lt with rfl | hc
  · simp [selCLogPer]
  · have hlog : Real.log (expFactor ω d * c) = -(ω * d) + Real.log c := by
      rw [Real.log_mul (expFactor_pos ω d).ne' hc.ne', expFactor, Real.log_exp]
    have harg : 2 * Real.pi * Real.log (expFactor ω d * c) / ω =
        2 * Real.pi * Real.log c / ω - d * (2 * Real.pi) := by
      rw [hlog]
      field_simp
      ring
    simp only [selCLogPer, harg, Real.sin_sub_int_mul_two_pi]
    ring

/-- **The derivative of `selCLogPer` on `(0, ∞)`**: `ψ'(v) = 1 + ε sin θ + ε cos θ · 2π / ω`, with
`ε = ω / (2 (ω + 2π))` and `θ = 2π ln v / ω`.

* `ω`: the rate of discount
* `v`: the point (implicit)
* `hv`: `0 < v`

The result is `HasDerivAt (selCLogPer ω) (1 + ε sin θ + ε cos θ · (2π / ω)) v`. -/
theorem selCLogPer_hasDerivAt (ω : ℝ) {v : ℝ} (hv : 0 < v) :
    HasDerivAt (selCLogPer ω)
      ((1 + ω / (2 * (ω + 2 * Real.pi)) * Real.sin (2 * Real.pi * Real.log v / ω)) +
        ω / (2 * (ω + 2 * Real.pi)) * Real.cos (2 * Real.pi * Real.log v / ω) *
          (2 * Real.pi / ω)) v := by
  have hlog : HasDerivAt Real.log v⁻¹ v := Real.hasDerivAt_log hv.ne'
  have hθ := (hlog.const_mul (2 * Real.pi)).div_const ω
  have hs := (hθ.sin.const_mul (ω / (2 * (ω + 2 * Real.pi)))).const_add 1
  have hf := (hasDerivAt_id v).mul hs
  refine hf.congr_deriv ?_
  simp only [id]
  field_simp

/-- **The derivative of `selCLogPer` is at least `1/2`**: `ε (1 + 2π / ω) = 1/2`.

* `ω`: the rate of discount
* `hω`: `0 < ω`
* `v`: the point

The result is `1/2 ≤ 1 + ε sin θ + ε cos θ · (2π / ω)` at `θ = 2π ln v / ω`. -/
theorem selCLogPer_deriv_ge (ω : ℝ) (hω : 0 < ω) (v : ℝ) :
    1 / 2 ≤ (1 + ω / (2 * (ω + 2 * Real.pi)) * Real.sin (2 * Real.pi * Real.log v / ω)) +
        ω / (2 * (ω + 2 * Real.pi)) * Real.cos (2 * Real.pi * Real.log v / ω) *
          (2 * Real.pi / ω) := by
  set θ := 2 * Real.pi * Real.log v / ω
  have hpi := Real.pi_pos
  have hε : 0 ≤ ω / (2 * (ω + 2 * Real.pi)) := by positivity
  have hκ : 0 ≤ 2 * Real.pi / ω := by positivity
  have hsum : ω / (2 * (ω + 2 * Real.pi)) * (1 + 2 * Real.pi / ω) = 1 / 2 := by
    field_simp
  have hs := Real.neg_one_le_sin θ
  have hc := Real.neg_one_le_cos θ
  have h1 : -(ω / (2 * (ω + 2 * Real.pi))) ≤ ω / (2 * (ω + 2 * Real.pi)) * Real.sin θ := by
    nlinarith
  have h2 : -(ω / (2 * (ω + 2 * Real.pi)) * (2 * Real.pi / ω)) ≤
      ω / (2 * (ω + 2 * Real.pi)) * Real.cos θ * (2 * Real.pi / ω) := by
    have := mul_le_mul_of_nonneg_left hc (mul_nonneg hε hκ)
    nlinarith
  nlinarith

/-- `selCLogPer` is positive on `(0, ∞)`: `ε < 1`.

* `ω`: the rate of discount
* `hω`: `0 < ω`
* `v`: the point (implicit)
* `hv`: `0 < v`

The result is `0 < selCLogPer ω v`. -/
theorem selCLogPer_pos (ω : ℝ) (hω : 0 < ω) {v : ℝ} (hv : 0 < v) : 0 < selCLogPer ω v := by
  have hpi := Real.pi_pos
  have hε : ω / (2 * (ω + 2 * Real.pi)) < 1 := by
    rw [div_lt_one (by positivity)]
    linarith
  have hε0 : 0 ≤ ω / (2 * (ω + 2 * Real.pi)) := by positivity
  have hs := Real.neg_one_le_sin (2 * Real.pi * Real.log v / ω)
  unfold selCLogPer
  apply mul_pos hv
  nlinarith

/-- `selCLogPer` is strictly increasing on `(0, ∞)`: its derivative is at least `1/2` there.

* `ω`: the rate of discount
* `hω`: `0 < ω`

The result is `StrictMonoOn (selCLogPer ω) (Set.Ioi 0)`. -/
theorem selCLogPer_strictMonoOn (ω : ℝ) (hω : 0 < ω) :
    StrictMonoOn (selCLogPer ω) (Set.Ioi 0) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioi 0)
  · exact fun v hv => (selCLogPer_hasDerivAt ω hv).continuousAt.continuousWithinAt
  · intro v hv
    rw [interior_Ioi] at hv
    rw [(selCLogPer_hasDerivAt ω hv).deriv]
    linarith [selCLogPer_deriv_ge ω hω v]

/-- `selCLogPer` is injective on `[0, ∞)`.

* `ω`: the rate of discount
* `hω`: `0 < ω`
* `a`, `b`: the two arguments (implicit)
* `ha`: `0 ≤ a`
* `hb`: `0 ≤ b`
* `hab`: `selCLogPer ω a = selCLogPer ω b`

The result is `a = b`. -/
theorem selCLogPer_injOn (ω : ℝ) (hω : 0 < ω) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : selCLogPer ω a = selCLogPer ω b) : a = b := by
  rcases ha.eq_or_lt with rfl | ha
  · rcases hb.eq_or_lt with rfl | hb
    · rfl
    · rw [selCLogPer_zero] at hab
      exact absurd hab (selCLogPer_pos ω hω hb).ne
  · rcases hb.eq_or_lt with rfl | hb
    · rw [selCLogPer_zero] at hab
      exact absurd hab (selCLogPer_pos ω hω ha).ne'
    · exact (selCLogPer_strictMonoOn ω hω).injOn ha hb hab

/-! ### The positive parts of the verdicts -/

/-- **`selCPaper` meets (CD-t) on the timed part** [proved], with the factor `e^(−ω d)`.

* `ω`: the rate of discount

The result is `AxiomCDtSM (selCPaper ω)`. -/
theorem selCPaper_axiomCDtSM (ω : ℝ) : AxiomCDtSM (selCPaper ω) :=
  axiomCDtSM_of_selCPaper ω _ id (expFactor ω) (fun _ _ _ _ => rfl) fun _ _ _ => rfl

/-- **`selCPaper` meets (CR-t) on the timed part** [proved].

* `ω`: the rate of discount

The result is `AxiomCRtSM (selCPaper ω)`. -/
theorem selCPaper_axiomCRtSM (ω : ℝ) : AxiomCRtSM (selCPaper ω) :=
  axiomCRtSM_of_selCPaper ω _ id (fun _ _ _ _ => rfl) fun _ _ _ _ h => h

/-- **`selCPaper` meets (CD-t) on the Tick domain** [proved], with the factor `e^(−ω d)`.

* `ω`: the rate of discount

The result is `AxiomCDtTick (selCPaper ω)`. -/
theorem selCPaper_axiomCDtTick (ω : ℝ) : AxiomCDtTick (selCPaper ω) :=
  axiomCDtTick_of_selCPaper ω _ id (fun d => expFactor ω d) (fun _ _ _ _ => rfl)
    fun _ _ _ => rfl

/-- **`selCPaper` meets (CR-t) on the Tick domain** [proved].

* `ω`: the rate of discount

The result is `AxiomCRtTick (selCPaper ω)`. -/
theorem selCPaper_axiomCRtTick (ω : ℝ) : AxiomCRtTick (selCPaper ω) :=
  axiomCRtTick_of_selCPaper ω _ id (fun _ _ _ _ => rfl) fun _ _ _ _ h => h

/-- **a power meets (CD-t) on the timed part** [proved], with the factor `e^(−ω s d)`.

* `ω`: the rate of discount
* `s`: the exponent

The result is `AxiomCDtSM (selCCandPow ω s)`. -/
theorem selCCandPow_axiomCDtSM (ω s : ℝ) : AxiomCDtSM (selCCandPow ω s) :=
  axiomCDtSM_of_selCPaper ω _ (· ^ s) (fun d => expFactor ω d ^ s) (fun _ _ _ _ => rfl)
    fun d _ hc => Real.mul_rpow (expFactor_pos ω d).le hc

/-- **a power with a nonzero exponent meets (CR-t) on the timed part** [proved].

* `ω`: the rate of discount
* `s`: the exponent
* `hs`: `s ≠ 0`

The result is `AxiomCRtSM (selCCandPow ω s)`. -/
theorem selCCandPow_axiomCRtSM (ω s : ℝ) (hs : s ≠ 0) : AxiomCRtSM (selCCandPow ω s) :=
  axiomCRtSM_of_selCPaper ω _ (· ^ s) (fun _ _ _ _ => rfl)
    fun _ _ ha hb h => selCRpow_inj hs ha hb h

/-- **a power meets (CD-t) on the Tick domain** [proved], with the factor `e^(−ω s d)`.

* `ω`: the rate of discount
* `s`: the exponent

The result is `AxiomCDtTick (selCCandPow ω s)`. -/
theorem selCCandPow_axiomCDtTick (ω s : ℝ) : AxiomCDtTick (selCCandPow ω s) :=
  axiomCDtTick_of_selCPaper ω _ (· ^ s) (fun d => expFactor ω d ^ s) (fun _ _ _ _ => rfl)
    fun d _ hc => Real.mul_rpow (expFactor_pos ω d).le hc

/-- **a power with a nonzero exponent meets (CR-t) on the Tick domain** [proved].

* `ω`: the rate of discount
* `s`: the exponent
* `hs`: `s ≠ 0`

The result is `AxiomCRtTick (selCCandPow ω s)`. -/
theorem selCCandPow_axiomCRtTick (ω s : ℝ) (hs : s ≠ 0) : AxiomCRtTick (selCCandPow ω s) :=
  axiomCRtTick_of_selCPaper ω _ (· ^ s) (fun _ _ _ _ => rfl)
    fun _ _ ha hb h => selCRpow_inj hs ha hb h

/-- **`g⁻¹` meets (CR-t) on the timed part** [proved]: `selCGInv` is injective on `[0, ∞)`.

* `ω`: the rate of discount

The result is `AxiomCRtSM (selCCandNonPow ω)`. -/
theorem selCCandNonPow_axiomCRtSM (ω : ℝ) : AxiomCRtSM (selCCandNonPow ω) :=
  axiomCRtSM_of_selCPaper ω _ selCGInv (fun _ _ _ _ => rfl)
    fun _ _ ha hb h => selCGInv_inj ha hb h

/-- **`g⁻¹` meets (CR-t) on the Tick domain** [proved].

* `ω`: the rate of discount

The result is `AxiomCRtTick (selCCandNonPow ω)`. -/
theorem selCCandNonPow_axiomCRtTick (ω : ℝ) : AxiomCRtTick (selCCandNonPow ω) :=
  axiomCRtTick_of_selCPaper ω _ selCGInv (fun _ _ _ _ => rfl)
    fun _ _ ha hb h => selCGInv_inj ha hb h

/-- **the log-periodic candidate meets (CR-t) on the timed part** [proved]: `selCLogPer ω` is
injective on `[0, ∞)`.

* `ω`: the rate of discount
* `hω`: `0 < ω`

The result is `AxiomCRtSM (selCCandLogPer ω)`. -/
theorem selCCandLogPer_axiomCRtSM (ω : ℝ) (hω : 0 < ω) : AxiomCRtSM (selCCandLogPer ω) :=
  axiomCRtSM_of_selCPaper ω _ (selCLogPer ω) (fun _ _ _ _ => rfl)
    fun _ _ ha hb h => selCLogPer_injOn ω hω ha hb h

/-- **the log-periodic candidate meets (CR-t) on the Tick domain** [proved].

* `ω`: the rate of discount
* `hω`: `0 < ω`

The result is `AxiomCRtTick (selCCandLogPer ω)`. -/
theorem selCCandLogPer_axiomCRtTick (ω : ℝ) (hω : 0 < ω) : AxiomCRtTick (selCCandLogPer ω) :=
  axiomCRtTick_of_selCPaper ω _ (selCLogPer ω) (fun _ _ _ _ => rfl)
    fun _ _ ha hb h => selCLogPer_injOn ω hω ha hb h

/-- **the log-periodic candidate meets (CD-t) on the Tick domain** [proved], with the factor
`e^(−ω d)` (`selCLogPer_shift`).

* `ω`: the rate of discount
* `hω`: `ω ≠ 0`

The result is `AxiomCDtTick (selCCandLogPer ω)`. -/
theorem selCCandLogPer_axiomCDtTick (ω : ℝ) (hω : ω ≠ 0) : AxiomCDtTick (selCCandLogPer ω) :=
  axiomCDtTick_of_selCPaper ω _ (selCLogPer ω) (fun d => expFactor ω d) (fun _ _ _ _ => rfl)
    fun d _ hc => selCLogPer_shift ω hω d hc

/-! ### The verdicts -/

/-- **the verdicts of the candidate `f = id` on the timed part**: it meets (CD-t) (the factor
`e^(−ω d)`), (CF-t) and (CR-t).  Status [proved in Lean]; `0 < ω` is not needed.

* `ω`: the rate of discount
* `hω`: `0 < ω`

The result is the conjunction of the three verdicts. -/
theorem selCPaper_verdictSM (ω : ℝ) (hω : 0 < ω) :
    AxiomCDtSM (selCPaper ω) ∧ AxiomCFtSM (selCPaper ω) ∧ AxiomCRtSM (selCPaper ω) := by
  have _ := hω
  exact ⟨selCPaper_axiomCDtSM ω, selCPaper_axiomCFtSM ω, selCPaper_axiomCRtSM ω⟩

/-- **the verdicts of a power `s ≠ 1` on the timed part**: it meets (CD-t) (the factor
`e^(−ω s d)`) and (CR-t), and fails (CF-t) (a risk `1 − p` multiplies it by `p^s`) [by hand].
Status [the positive parts proved in Lean: `selCCandPow_axiomCDtSM`, `selCCandPow_axiomCRtSM`;
the failure of (CF-t) open].

* `ω`: the rate of discount
* `s`: the exponent
* `hω`: `0 < ω`
* `hs`: `0 < s`
* `hs1`: `s ≠ 1`

The result is the conjunction of the three verdicts. -/
theorem selCCandPow_verdictSM (ω s : ℝ) (hω : 0 < ω) (hs : 0 < s) (hs1 : s ≠ 1) :
    AxiomCDtSM (selCCandPow ω s) ∧ ¬ AxiomCFtSM (selCCandPow ω s) ∧
      AxiomCRtSM (selCCandPow ω s) := by
  refine ⟨selCCandPow_axiomCDtSM ω s, ?_, selCCandPow_axiomCRtSM ω s hs.ne'⟩
  sorry

/-- **the verdicts of `g⁻¹` on the timed part**: it fails (CD-t) (the ratio
`g⁻¹(a^d c) / g⁻¹(c)` is `g⁻¹(a^d)` at `c = 1` and tends to `a^d` as `c → 0`) and (CF-t), and meets
(CR-t) [by hand].  Status [the positive part proved in Lean: `selCCandNonPow_axiomCRtSM`; the
failures of (CD-t) and (CF-t) open].

* `ω`: the rate of discount
* `hω`: `0 < ω`

The result is the conjunction of the three verdicts. -/
theorem selCCandNonPow_verdictSM (ω : ℝ) (hω : 0 < ω) :
    ¬ AxiomCDtSM (selCCandNonPow ω) ∧ ¬ AxiomCFtSM (selCCandNonPow ω) ∧
      AxiomCRtSM (selCCandNonPow ω) := by
  refine ⟨?_, ?_, selCCandNonPow_axiomCRtSM ω⟩
  · sorry
  · sorry

/-- **the verdicts of the log-periodic candidate on the timed part**: it fails (CD-t) (a wait of
a duration `d` that is not an integer shifts the phase of `ψ`) and (CF-t), and meets (CR-t)
[by hand].  Status [the positive part proved in Lean: `selCCandLogPer_axiomCRtSM`; the failures
of (CD-t) and (CF-t) open].

* `ω`: the rate of discount
* `hω`: `0 < ω`

The result is the conjunction of the three verdicts. -/
theorem selCCandLogPer_verdictSM (ω : ℝ) (hω : 0 < ω) :
    ¬ AxiomCDtSM (selCCandLogPer ω) ∧ ¬ AxiomCFtSM (selCCandLogPer ω) ∧
      AxiomCRtSM (selCCandLogPer ω) := by
  refine ⟨?_, ?_, selCCandLogPer_axiomCRtSM ω hω⟩
  · sorry
  · sorry

/-- **the verdicts of the candidate `f = id` on the Tick domain**: it meets (CD-t), (CF-t) and
(CR-t).  Status [proved in Lean]; `0 < ω` is not needed.

* `ω`: the rate of discount
* `hω`: `0 < ω`

The result is the conjunction of the three verdicts. -/
theorem selCPaper_verdictTick (ω : ℝ) (hω : 0 < ω) :
    AxiomCDtTick (selCPaper ω) ∧ AxiomCFtTick (selCPaper ω) ∧ AxiomCRtTick (selCPaper ω) := by
  have _ := hω
  exact ⟨selCPaper_axiomCDtTick ω, selCPaper_axiomCFtTick ω, selCPaper_axiomCRtTick ω⟩

/-- **the verdicts of a power `s ≠ 1` on the Tick domain**: it meets (CD-t) and (CR-t), and fails
(CF-t) [by hand].  Status [the positive parts proved in Lean: `selCCandPow_axiomCDtTick`,
`selCCandPow_axiomCRtTick`; the failure of (CF-t) open].

* `ω`: the rate of discount
* `s`: the exponent
* `hω`: `0 < ω`
* `hs`: `0 < s`
* `hs1`: `s ≠ 1`

The result is the conjunction of the three verdicts. -/
theorem selCCandPow_verdictTick (ω s : ℝ) (hω : 0 < ω) (hs : 0 < s) (hs1 : s ≠ 1) :
    AxiomCDtTick (selCCandPow ω s) ∧ ¬ AxiomCFtTick (selCCandPow ω s) ∧
      AxiomCRtTick (selCCandPow ω s) := by
  refine ⟨selCCandPow_axiomCDtTick ω s, ?_, selCCandPow_axiomCRtTick ω s hs.ne'⟩
  sorry

/-- **the verdicts of `g⁻¹` on the Tick domain**: it fails (CD-t) (already at the waits of one
unit: `g(a u) = a g(u)` for all `u` would need `a = a²`) and (CF-t), and meets (CR-t) [by hand].
Status [the positive part proved in Lean: `selCCandNonPow_axiomCRtTick`; the failures of (CD-t)
and (CF-t) open].

* `ω`: the rate of discount
* `hω`: `0 < ω`

The result is the conjunction of the three verdicts. -/
theorem selCCandNonPow_verdictTick (ω : ℝ) (hω : 0 < ω) :
    ¬ AxiomCDtTick (selCCandNonPow ω) ∧ ¬ AxiomCFtTick (selCCandNonPow ω) ∧
      AxiomCRtTick (selCCandNonPow ω) := by
  refine ⟨?_, ?_, selCCandNonPow_axiomCRtTick ω⟩
  · sorry
  · sorry

/-- **the verdicts of the log-periodic candidate on the Tick domain**: it meets (CD-t) (the factor
`e^(−ω)` for a wait of one unit, 1 for a wait of 0) and (CR-t), and fails (CF-t) [by hand].
Status [the positive parts proved in Lean: `selCCandLogPer_axiomCDtTick`,
`selCCandLogPer_axiomCRtTick`; the failure of (CF-t) open].

* `ω`: the rate of discount
* `hω`: `0 < ω`

The result is the conjunction of the three verdicts. -/
theorem selCCandLogPer_verdictTick (ω : ℝ) (hω : 0 < ω) :
    AxiomCDtTick (selCCandLogPer ω) ∧ ¬ AxiomCFtTick (selCCandLogPer ω) ∧
      AxiomCRtTick (selCCandLogPer ω) := by
  refine ⟨selCCandLogPer_axiomCDtTick ω hω.ne', ?_, selCCandLogPer_axiomCRtTick ω hω⟩
  sorry

/-- **(CD-t) does not select the power form on the Tick domain**: the log-periodic candidate meets
the level C on the Tick domain and (CD-t) and has not the form `TickGACPowForm`, so that
`TickFirstTheoremGACPow` fails wherever Q1 holds [by hand].  With `C = ψ(E a^τ)` and laws of the
hitting time that hit at time 0 with probability `q` and never else, `C = ψ(q)`, which no power
`q^s` is.  Status [false as stated: disproved in Lean, `not_findingCDtTickNotPow`; the
conjunction asks (C1c), (C2a) and (C5a) on the Tick domain of one capability object, which none
meets, `not_axiomsC1cC2aC5aTick`].

Since wave 10 it is stated as a proposition (`def … : Prop`) beside its disproof, as every false
claim is; before, it was a theorem left with `sorry`. The statement is unchanged.

* `ω`: the rate of discount
* `_hω`: `0 < ω` (unused by the conjunction)

The result is the proposition: the conjunction of the readings (C1c), (C2a), (C3-t), (C4-t), (C5a)
and (CD-t) of `selCCandLogPer ω` on the Tick domain and the negation of `TickGACPowForm`. -/
def FindingCDtTickNotPow (ω : ℝ) (_hω : 0 < ω) : Prop :=
    AxiomC1cTick (selCCandLogPer ω) ∧ AxiomC2aTick (selCCandLogPer ω) ∧
      AxiomC3t (selCCandLogPer ω) ∧ AxiomC4t (selCCandLogPer ω) ∧
      AxiomC5aTick (selCCandLogPer ω) ∧ AxiomCDtTick (selCCandLogPer ω) ∧
      ¬ TickGACPowForm (selCCandLogPer ω)

/-- **`FindingCDtTickNotPow` is false** [proved]: its conjunction asks (C1c), (C2a) and (C5a) on
the Tick domain of one capability object, `selCCandLogPer ω`, and no capability object meets
them (`not_axiomsC1cC2aC5aTick`).  The hypothesis `0 < ω` of the statement is not needed.

* `ω`: the rate of discount

The result is the negation of the conjunction that `FindingCDtTickNotPow` states. -/
theorem not_findingCDtTickNotPow (ω : ℝ) :
    ¬ (AxiomC1cTick (selCCandLogPer ω) ∧ AxiomC2aTick (selCCandLogPer ω) ∧
      AxiomC3t (selCCandLogPer ω) ∧ AxiomC4t (selCCandLogPer ω) ∧
      AxiomC5aTick (selCCandLogPer ω) ∧ AxiomCDtTick (selCCandLogPer ω) ∧
      ¬ TickGACPowForm (selCCandLogPer ω)) :=
  fun ⟨h1, h2, _, _, h5, _⟩ => not_axiomsC1cC2aC5aTick ⟨_, h1, h2, h5⟩

/-! ### The nine statements restated with (CD-t) (ruling 101) -/

/-- **`FindingI6aPowerSM` restated by ruling 101**: the level C as its axioms on the timed part with
(CD-t), in place of `SMGACPowForm`; the named hypotheses Q1 and Q3, which the route through
`SMFirstTheoremGACPow` takes, come first (rule 8a); nothing else changes.  Status [holds emptily,
proved in Lean: `findingI6aPowerSMCDt`; no capability object meets (C1c), (C2a) and (C5a) on the
timed part, `not_axiomsC1cC2aC5aSM`].  By hand, it follows from `FindingI6aPowerSM` and
`SMFirstTheoremGACPow` [by hand].

The claim has no parameters; inside it, `QuasiArithRepLottery` and `AdditiveOuter` come first,
then for every capability object `C`, individual power `I` and functions `f`, `F` over ℝ the
hypotheses are: (C1c), (C2a), (C3-t), (C4-t), (C5a) and (CD-t) on the timed part, the sum form
(A-I) (`SMIPSumForm C I f F`), (I6a) (`AxiomI6aSM`), the scaled profiles are realised, and every
profile `{y}` with `y ∈ (0, 1]` is realised.  Its conclusion: there are `α` and `ζ > 0` with
`f x = α x^ζ` on `[0, 1]`. -/
def FindingI6aPowerSMCDt : Prop :=
  QuasiArithRepLottery → AdditiveOuter →
  ∀ (C : GACObject ℝ) (I : IPObject ℝ) (f F : ℝ → ℝ), AxiomC1cSM C → AxiomC2aSM C →
    AxiomC3tSM C → AxiomC4tSM C → AxiomC5aSM C → AxiomCDtSM C →
    SMIPSumForm C I f F → AxiomI6aSM C I → ScaledRealisedSM C I →
    (∀ y : ℝ, 0 < y → y ≤ 1 → ∃ v, SMIPAt C I {y} v) →
    ∃ α ζ : ℝ, 0 < ζ ∧ ∀ x ∈ Set.Icc (0 : ℝ) 1, f x = α * x ^ ζ

/-- **`FindingI6aPowerSMCDt` holds emptily** [proved]: no capability object meets its hypotheses
(C1c), (C2a) and (C5a) on the timed part (`not_axiomsC1cC2aC5aSM`); the other hypotheses are not
used.

It has no parameters; the result is the claim `FindingI6aPowerSMCDt`. -/
theorem findingI6aPowerSMCDt : FindingI6aPowerSMCDt := by
  intro _ _ C
  intros
  exact (not_axiomsC1cC2aC5aSM ⟨C, ‹_›, ‹_›, ‹_›⟩).elim

/-- **`FindingI6dPowerSM` restated by ruling 101**: the level C as its axioms on the timed part with
(CD-t), in place of `SMGACPowForm`; Q1 and Q3 come first (rule 8a); nothing else changes. Status
[holds emptily, proved in Lean: `findingI6dPowerSMCDt`; no capability object meets (C1c), (C2a) and
(C5a) on the timed part, `not_axiomsC1cC2aC5aSM`].  By hand, it follows from `FindingI6dPowerSM` and
`SMFirstTheoremGACPow` [by hand].

The claim has no parameters; inside it, `QuasiArithRepLottery` and `AdditiveOuter` come first,
then for every `C`, `I`, `f`, `F` over ℝ the hypotheses are: (C1c), (C2a), (C3-t), (C4-t), (C5a)
and (CD-t) on the timed part, the sum form `SMIPSumForm C I f F`, (I6d) (`AxiomI6dSM I`), and
every profile `{y}` with `y ∈ (0, 1]` is realised.  Its conclusion: there are `α` and `ζ > 0`
with `f x = α x^ζ` on `[0, 1]`. -/
def FindingI6dPowerSMCDt : Prop :=
  QuasiArithRepLottery → AdditiveOuter →
  ∀ (C : GACObject ℝ) (I : IPObject ℝ) (f F : ℝ → ℝ), AxiomC1cSM C → AxiomC2aSM C →
    AxiomC3tSM C → AxiomC4tSM C → AxiomC5aSM C → AxiomCDtSM C →
    SMIPSumForm C I f F → AxiomI6dSM I →
    (∀ y : ℝ, 0 < y → y ≤ 1 → ∃ v, SMIPAt C I {y} v) →
    ∃ α ζ : ℝ, 0 < ζ ∧ ∀ x ∈ Set.Icc (0 : ℝ) 1, f x = α * x ^ ζ

/-- **`FindingI6dPowerSMCDt` holds emptily** [proved]: no capability object meets its hypotheses
(C1c), (C2a) and (C5a) on the timed part (`not_axiomsC1cC2aC5aSM`); the other hypotheses are not
used.

It has no parameters; the result is the claim `FindingI6dPowerSMCDt`. -/
theorem findingI6dPowerSMCDt : FindingI6dPowerSMCDt := by
  intro _ _ C
  intros
  exact (not_axiomsC1cC2aC5aSM ⟨C, ‹_›, ‹_›, ‹_›⟩).elim

/-- **`SMZ2` restated by ruling 101**: the level C as its axioms on the timed part with (CD-t), in
place of `SMGACPowForm`; Q1 comes before Q3 (rule 8a); nothing else changes.  Status [holds emptily,
proved in Lean: `smZ2CDt`; no capability object meets (C1c), (C2a) and (C5a) on the timed part,
`not_axiomsC1cC2aC5aSM`].  By hand, it follows from `SMZ2` and `SMFirstTheoremGACPow` [by hand].

The claim has no parameters; inside it, `QuasiArithRepLottery` and `AdditiveOuter` come first,
then for every `C`, `I`, `f`, `F` over ℝ: (C1c), (C2a), (C3-t), (C4-t), (C5a) and (CD-t) on the
timed part, the sum form (`SMIPSumForm`), the sum form at the pairs (`SMIPSumFormPar`), (I7-Z)
(`AxiomI7ZSM I`) and (I5a) (`AxiomI5aSM C I`).  Its conclusion is formula (2): there are `λ > 0`
and `ζ > 1` with `v = λ log₂ ∑_{a ∈ m} a^ζ` for every realised pair `(m, v)`. -/
def SMZ2CDt : Prop :=
  QuasiArithRepLottery → AdditiveOuter →
  ∀ (C : GACObject ℝ) (I : IPObject ℝ) (f F : ℝ → ℝ), AxiomC1cSM C → AxiomC2aSM C →
    AxiomC3tSM C → AxiomC4tSM C → AxiomC5aSM C → AxiomCDtSM C →
    SMIPSumForm C I f F → SMIPSumFormPar C I f F → AxiomI7ZSM I → AxiomI5aSM C I →
    ∃ lam ζ : ℝ, 0 < lam ∧ 1 < ζ ∧ ∀ (m : Multiset ℝ) (v : ℝ), SMIPAt C I m v →
      v = lam * Real.logb 2 (m.map fun a => a ^ ζ).sum

/-- **`SMZ2CDt` holds emptily** [proved]: no capability object meets its hypotheses (C1c), (C2a) and
(C5a) on the timed part (`not_axiomsC1cC2aC5aSM`); the other hypotheses are not used.

It has no parameters; the result is the claim `SMZ2CDt`. -/
theorem smZ2CDt : SMZ2CDt := by
  intro _ _ C
  intros
  exact (not_axiomsC1cC2aC5aSM ⟨C, ‹_›, ‹_›, ‹_›⟩).elim

/-- **`FindingP5aExpSM` restated by ruling 101**: the level C as its axioms on the timed part with
(CD-t), in place of `SMGACPowForm`; Q1 and Q3 come first (rule 8a); nothing else changes.  Status
[holds emptily, proved in Lean: `findingP5aExpSMCDt`; no capability object meets (C1c), (C2a) and
(C5a) on the timed part, `not_axiomsC1cC2aC5aSM`].  By hand, it follows from `FindingP5aExpSM` and
`SMFirstTheoremGACPow` [by hand].

The claim has no parameters; inside it, `QuasiArithRepLottery` and `AdditiveOuter` come first,
then for every `C`, `I`, aggregate `P` and functions `f`, `F` over ℝ the hypotheses are: (C1c),
(C2a), (C3-t), (C4-t), (C5a) and (CD-t) on the timed part, `SMIPPaperForm C I`, the sum form
(A-P) (`SMPPSumForm I P f F`), (P5a) (`AxiomP5aSM C P`), and the realised profiles of individual
powers are closed under shifts by every `δ < 0`.  Its conclusion: `f` is affine or exponential,
`f x = a x + b` or `f x = a e^(r x) + b`, for some `a ≠ 0`, `b`, `r`. -/
def FindingP5aExpSMCDt : Prop :=
  QuasiArithRepLottery → AdditiveOuter →
  ∀ (C : GACObject ℝ) (I : IPObject ℝ) (P : PPObject ℝ) (f F : ℝ → ℝ), AxiomC1cSM C →
    AxiomC2aSM C → AxiomC3tSM C → AxiomC4tSM C → AxiomC5aSM C → AxiomCDtSM C →
    SMIPPaperForm C I → SMPPSumForm I P f F → AxiomP5aSM C P →
    (∀ (m : Multiset ℝ) (v δ : ℝ), SMPPAt I P m v → δ < 0 →
      ∃ w, SMPPAt I P (m.map fun a => a + δ) w) →
    ∃ a b r : ℝ, a ≠ 0 ∧ ((∀ x, f x = a * x + b) ∨ ∀ x, f x = a * Real.exp (r * x) + b)

/-- **`FindingP5aExpSMCDt` holds emptily** [proved]: no capability object meets its hypotheses
(C1c), (C2a) and (C5a) on the timed part (`not_axiomsC1cC2aC5aSM`); the other hypotheses are not
used.

It has no parameters; the result is the claim `FindingP5aExpSMCDt`. -/
theorem findingP5aExpSMCDt : FindingP5aExpSMCDt := by
  intro _ _ C
  intros
  exact (not_axiomsC1cC2aC5aSM ⟨C, ‹_›, ‹_›, ‹_›⟩).elim

/-- **`SMP8Z` restated by ruling 101**: the level C as its axioms on the timed part with (CD-t), in
place of `SMGACPowForm`; Q1 and Q3 come first (rule 8a); nothing else changes.  Status [holds
emptily, proved in Lean: `smP8ZCDt`; no capability object meets (C1c), (C2a) and (C5a) on the timed
part, `not_axiomsC1cC2aC5aSM`].  By hand, it follows from `SMP8Z` and `SMFirstTheoremGACPow` [by
hand].

The claim has no parameters; inside it, `QuasiArithRepLottery` and `AdditiveOuter` come first,
then for every `C`, `I`, `P` and `Ψ : ℝ → ℝ` the hypotheses are: (C1c), (C2a), (C3-t), (C4-t),
(C5a) and (CD-t) on the timed part, `SMIPPaperForm C I`, `P(x) = Ψ(I_h(x))` at every start state
`x` of every admissible situation with unit weights and the single counted human `h`, the same at
the pairs of the race products (`SMPPOfIPPar I P Ψ`), (I7-Z), (P8-Z) and `Ψ` continuous.  Its
conclusion: there is `μ` with `P(x) = μ I_h(x)` at all those states. -/
def SMP8ZCDt : Prop :=
  QuasiArithRepLottery → AdditiveOuter →
  ∀ (C : GACObject ℝ) (I : IPObject ℝ) (P : PPObject ℝ) (Ψ : ℝ → ℝ), AxiomC1cSM C →
    AxiomC2aSM C → AxiomC3tSM C → AxiomC4tSM C → AxiomC5aSM C → AxiomCDtSM C →
    SMIPPaperForm C I →
    (∀ (σ : SemiMarkovSit ℝ) (h : σ.S.M) (x : σ.X), σ.Adm → σ.Unit → σ.humans = [h] →
      σ.start x = true → σ.ppv P x = Ψ (σ.ipv I h x)) → SMPPOfIPPar I P Ψ →
    AxiomI7ZSM I → AxiomP8ZSM P → ContinuousOn Ψ Set.univ →
    ∃ μ : ℝ, ∀ (σ : SemiMarkovSit ℝ) (h : σ.S.M) (x : σ.X), σ.Adm → σ.Unit →
      σ.humans = [h] → σ.start x = true → σ.ppv P x = μ * σ.ipv I h x

/-- **`SMP8ZCDt` holds emptily** [proved]: no capability object meets its hypotheses (C1c), (C2a)
and (C5a) on the timed part (`not_axiomsC1cC2aC5aSM`); the other hypotheses are not used.

It has no parameters; the result is the claim `SMP8ZCDt`. -/
theorem smP8ZCDt : SMP8ZCDt := by
  intro _ _ C
  intros
  exact (not_axiomsC1cC2aC5aSM ⟨C, ‹_›, ‹_›, ‹_›⟩).elim

/-! ### The five SemiMarkov statements restated with (CF-t) (ruling 105) -/

/-- **`FindingI6aPowerSM` restated with (CF-t) (ruling 105)**: the level C as its axioms on the
timed part with (CF-t), in place of `SMGACPowForm`; the named hypotheses Q1 and Q3, which the route
through `SMFirstTheoremGACId` takes, come first (rule 8a); nothing else changes. Status [holds
emptily, proved in Lean: `findingI6aPowerSMCFt`; no capability object meets (C1c), (C2a) and (C5a)
on the timed part, `not_axiomsC1cC2aC5aSM`].  By hand, it follows from `FindingI6aPowerSM` and
`SMFirstTheoremGACId` [by hand]: `SMGACIdForm` is `SMGACPowForm` with `s = 1`.

The claim has no parameters; inside it, `QuasiArithRepLottery` and `AdditiveOuter` come first,
then for every capability object `C`, individual power `I` and functions `f`, `F` over ℝ the
hypotheses are: (C1c), (C2a), (C3-t), (C4-t), (C5a) and (CF-t) on the timed part, the sum form
(A-I) (`SMIPSumForm C I f F`), (I6a) (`AxiomI6aSM`), the scaled profiles are realised, and every
profile `{y}` with `y ∈ (0, 1]` is realised.  Its conclusion: there are `α` and `ζ > 0` with
`f x = α x^ζ` on `[0, 1]`. -/
def FindingI6aPowerSMCFt : Prop :=
  QuasiArithRepLottery → AdditiveOuter →
  ∀ (C : GACObject ℝ) (I : IPObject ℝ) (f F : ℝ → ℝ), AxiomC1cSM C → AxiomC2aSM C →
    AxiomC3tSM C → AxiomC4tSM C → AxiomC5aSM C → AxiomCFtSM C →
    SMIPSumForm C I f F → AxiomI6aSM C I → ScaledRealisedSM C I →
    (∀ y : ℝ, 0 < y → y ≤ 1 → ∃ v, SMIPAt C I {y} v) →
    ∃ α ζ : ℝ, 0 < ζ ∧ ∀ x ∈ Set.Icc (0 : ℝ) 1, f x = α * x ^ ζ

/-- **`FindingI6aPowerSMCFt` holds emptily** [proved]: no capability object meets its hypotheses
(C1c), (C2a) and (C5a) on the timed part (`not_axiomsC1cC2aC5aSM`); the other hypotheses are not
used.

It has no parameters; the result is the claim `FindingI6aPowerSMCFt`. -/
theorem findingI6aPowerSMCFt : FindingI6aPowerSMCFt := by
  intro _ _ C
  intros
  exact (not_axiomsC1cC2aC5aSM ⟨C, ‹_›, ‹_›, ‹_›⟩).elim

/-- **`FindingI6dPowerSM` restated with (CF-t) (ruling 105)**: the level C as its axioms on the
timed part with (CF-t), in place of `SMGACPowForm`; Q1 and Q3 come first (rule 8a); nothing else
changes. Status [holds emptily, proved in Lean: `findingI6dPowerSMCFt`; no capability object meets
(C1c), (C2a) and (C5a) on the timed part, `not_axiomsC1cC2aC5aSM`].  By hand, it follows from
`FindingI6dPowerSM` and `SMFirstTheoremGACId` [by hand]: `SMGACIdForm` is `SMGACPowForm` with
`s = 1`.

The claim has no parameters; inside it, `QuasiArithRepLottery` and `AdditiveOuter` come first,
then for every `C`, `I`, `f`, `F` over ℝ the hypotheses are: (C1c), (C2a), (C3-t), (C4-t), (C5a)
and (CF-t) on the timed part, the sum form `SMIPSumForm C I f F`, (I6d) (`AxiomI6dSM I`), and
every profile `{y}` with `y ∈ (0, 1]` is realised.  Its conclusion: there are `α` and `ζ > 0`
with `f x = α x^ζ` on `[0, 1]`. -/
def FindingI6dPowerSMCFt : Prop :=
  QuasiArithRepLottery → AdditiveOuter →
  ∀ (C : GACObject ℝ) (I : IPObject ℝ) (f F : ℝ → ℝ), AxiomC1cSM C → AxiomC2aSM C →
    AxiomC3tSM C → AxiomC4tSM C → AxiomC5aSM C → AxiomCFtSM C →
    SMIPSumForm C I f F → AxiomI6dSM I →
    (∀ y : ℝ, 0 < y → y ≤ 1 → ∃ v, SMIPAt C I {y} v) →
    ∃ α ζ : ℝ, 0 < ζ ∧ ∀ x ∈ Set.Icc (0 : ℝ) 1, f x = α * x ^ ζ

/-- **`FindingI6dPowerSMCFt` holds emptily** [proved]: no capability object meets its hypotheses
(C1c), (C2a) and (C5a) on the timed part (`not_axiomsC1cC2aC5aSM`); the other hypotheses are not
used.

It has no parameters; the result is the claim `FindingI6dPowerSMCFt`. -/
theorem findingI6dPowerSMCFt : FindingI6dPowerSMCFt := by
  intro _ _ C
  intros
  exact (not_axiomsC1cC2aC5aSM ⟨C, ‹_›, ‹_›, ‹_›⟩).elim

/-- **`SMZ2` restated with (CF-t) (ruling 105)**: the level C as its axioms on the timed part with
(CF-t), in place of `SMGACPowForm`; Q1 comes before Q3 (rule 8a); nothing else changes. Status
[holds emptily, proved in Lean: `smZ2CFt`; no capability object meets (C1c), (C2a) and (C5a) on the
timed part, `not_axiomsC1cC2aC5aSM`].  By hand, it follows from `SMZ2` and `SMFirstTheoremGACId` [by
hand]: `SMGACIdForm` is `SMGACPowForm` with `s = 1`.

The claim has no parameters; inside it, `QuasiArithRepLottery` and `AdditiveOuter` come first,
then for every `C`, `I`, `f`, `F` over ℝ: (C1c), (C2a), (C3-t), (C4-t), (C5a) and (CF-t) on the
timed part, the sum form (`SMIPSumForm`), the sum form at the pairs (`SMIPSumFormPar`), (I7-Z)
(`AxiomI7ZSM I`) and (I5a) (`AxiomI5aSM C I`).  Its conclusion is formula (2): there are `λ > 0`
and `ζ > 1` with `v = λ log₂ ∑_{a ∈ m} a^ζ` for every realised pair `(m, v)`. -/
def SMZ2CFt : Prop :=
  QuasiArithRepLottery → AdditiveOuter →
  ∀ (C : GACObject ℝ) (I : IPObject ℝ) (f F : ℝ → ℝ), AxiomC1cSM C → AxiomC2aSM C →
    AxiomC3tSM C → AxiomC4tSM C → AxiomC5aSM C → AxiomCFtSM C →
    SMIPSumForm C I f F → SMIPSumFormPar C I f F → AxiomI7ZSM I → AxiomI5aSM C I →
    ∃ lam ζ : ℝ, 0 < lam ∧ 1 < ζ ∧ ∀ (m : Multiset ℝ) (v : ℝ), SMIPAt C I m v →
      v = lam * Real.logb 2 (m.map fun a => a ^ ζ).sum

/-- **`SMZ2CFt` holds emptily** [proved]: no capability object meets its hypotheses (C1c), (C2a) and
(C5a) on the timed part (`not_axiomsC1cC2aC5aSM`); the other hypotheses are not used.

It has no parameters; the result is the claim `SMZ2CFt`. -/
theorem smZ2CFt : SMZ2CFt := by
  intro _ _ C
  intros
  exact (not_axiomsC1cC2aC5aSM ⟨C, ‹_›, ‹_›, ‹_›⟩).elim

/-- **`FindingP5aExpSM` restated with (CF-t) (ruling 105)**: the level C as its axioms on the timed
part with (CF-t), in place of `SMGACPowForm`; Q1 and Q3 come first (rule 8a); nothing else changes.
Status [holds emptily, proved in Lean: `findingP5aExpSMCFt`; no capability object meets (C1c), (C2a)
and (C5a) on the timed part, `not_axiomsC1cC2aC5aSM`].  By hand, it follows from `FindingP5aExpSM`
and `SMFirstTheoremGACId` [by hand]: `SMGACIdForm` is `SMGACPowForm` with `s = 1`.

The claim has no parameters; inside it, `QuasiArithRepLottery` and `AdditiveOuter` come first,
then for every `C`, `I`, aggregate `P` and functions `f`, `F` over ℝ the hypotheses are: (C1c),
(C2a), (C3-t), (C4-t), (C5a) and (CF-t) on the timed part, `SMIPPaperForm C I`, the sum form
(A-P) (`SMPPSumForm I P f F`), (P5a) (`AxiomP5aSM C P`), and the realised profiles of individual
powers are closed under shifts by every `δ < 0`.  Its conclusion: `f` is affine or exponential,
`f x = a x + b` or `f x = a e^(r x) + b`, for some `a ≠ 0`, `b`, `r`. -/
def FindingP5aExpSMCFt : Prop :=
  QuasiArithRepLottery → AdditiveOuter →
  ∀ (C : GACObject ℝ) (I : IPObject ℝ) (P : PPObject ℝ) (f F : ℝ → ℝ), AxiomC1cSM C →
    AxiomC2aSM C → AxiomC3tSM C → AxiomC4tSM C → AxiomC5aSM C → AxiomCFtSM C →
    SMIPPaperForm C I → SMPPSumForm I P f F → AxiomP5aSM C P →
    (∀ (m : Multiset ℝ) (v δ : ℝ), SMPPAt I P m v → δ < 0 →
      ∃ w, SMPPAt I P (m.map fun a => a + δ) w) →
    ∃ a b r : ℝ, a ≠ 0 ∧ ((∀ x, f x = a * x + b) ∨ ∀ x, f x = a * Real.exp (r * x) + b)

/-- **`FindingP5aExpSMCFt` holds emptily** [proved]: no capability object meets its hypotheses
(C1c), (C2a) and (C5a) on the timed part (`not_axiomsC1cC2aC5aSM`); the other hypotheses are not
used.

It has no parameters; the result is the claim `FindingP5aExpSMCFt`. -/
theorem findingP5aExpSMCFt : FindingP5aExpSMCFt := by
  intro _ _ C
  intros
  exact (not_axiomsC1cC2aC5aSM ⟨C, ‹_›, ‹_›, ‹_›⟩).elim

/-- **`SMP8Z` restated with (CF-t) (ruling 105)**: the level C as its axioms on the timed part with
(CF-t), in place of `SMGACPowForm`; Q1 and Q3 come first (rule 8a); nothing else changes. Status
[holds emptily, proved in Lean: `smP8ZCFt`; no capability object meets (C1c), (C2a) and (C5a) on the
timed part, `not_axiomsC1cC2aC5aSM`].  By hand, it follows from `SMP8Z` and `SMFirstTheoremGACId`
[by hand]: `SMGACIdForm` is `SMGACPowForm` with `s = 1`.

The claim has no parameters; inside it, `QuasiArithRepLottery` and `AdditiveOuter` come first,
then for every `C`, `I`, `P` and `Ψ : ℝ → ℝ` the hypotheses are: (C1c), (C2a), (C3-t), (C4-t),
(C5a) and (CF-t) on the timed part, `SMIPPaperForm C I`, `P(x) = Ψ(I_h(x))` at every start state
`x` of every admissible situation with unit weights and the single counted human `h`, the same at
the pairs of the race products (`SMPPOfIPPar I P Ψ`), (I7-Z), (P8-Z) and `Ψ` continuous.  Its
conclusion: there is `μ` with `P(x) = μ I_h(x)` at all those states. -/
def SMP8ZCFt : Prop :=
  QuasiArithRepLottery → AdditiveOuter →
  ∀ (C : GACObject ℝ) (I : IPObject ℝ) (P : PPObject ℝ) (Ψ : ℝ → ℝ), AxiomC1cSM C →
    AxiomC2aSM C → AxiomC3tSM C → AxiomC4tSM C → AxiomC5aSM C → AxiomCFtSM C →
    SMIPPaperForm C I →
    (∀ (σ : SemiMarkovSit ℝ) (h : σ.S.M) (x : σ.X), σ.Adm → σ.Unit → σ.humans = [h] →
      σ.start x = true → σ.ppv P x = Ψ (σ.ipv I h x)) → SMPPOfIPPar I P Ψ →
    AxiomI7ZSM I → AxiomP8ZSM P → ContinuousOn Ψ Set.univ →
    ∃ μ : ℝ, ∀ (σ : SemiMarkovSit ℝ) (h : σ.S.M) (x : σ.X), σ.Adm → σ.Unit →
      σ.humans = [h] → σ.start x = true → σ.ppv P x = μ * σ.ipv I h x

/-- **`SMP8ZCFt` holds emptily** [proved]: no capability object meets its hypotheses (C1c), (C2a)
and (C5a) on the timed part (`not_axiomsC1cC2aC5aSM`); the other hypotheses are not used.

It has no parameters; the result is the claim `SMP8ZCFt`. -/
theorem smP8ZCFt : SMP8ZCFt := by
  intro _ _ C
  intros
  exact (not_axiomsC1cC2aC5aSM ⟨C, ‹_›, ‹_›, ‹_›⟩).elim

/-- **`FindingI6aPowerWC` restated by ruling 101** (the same with (CD-tr): `FindingI6aPowerWCCDtr`,
ruling 104): the level C as its axioms on the Tick domain with (CD-t), in place of `TickGACPowForm`;
Q1, which `TickFirstTheoremGAC` takes, comes first (rule 8a); nothing else changes.  Status [holds
emptily, proved in Lean: `findingI6aPowerWCCDt`; no capability object meets (C1c), (C2a) and (C5a)
on the Tick domain, `not_axiomsC1cC2aC5aTick`].

The claim has no parameters; inside it, `QuasiArithRepLottery` comes first, then for every `C`,
`I`, `f`, `F` over ℝ the hypotheses are: (C1c), (C2a), (C3-t), (C4-t), (C5a) and (CD-t) on the
Tick domain, the sum form `TickIPSumForm C I f F`, (I6a) (`AxiomI6aTick`), `ScaledRealised`, and
every profile `{y}` with `y ∈ (0, 1]` is realised.  Its conclusion: there are `α` and `ζ > 0`
with `f x = α x^ζ` on `[0, 1]`. -/
def FindingI6aPowerWCCDt : Prop :=
  QuasiArithRepLottery →
  ∀ (C : GACObject ℝ) (I : IPObject ℝ) (f F : ℝ → ℝ), AxiomC1cTick C → AxiomC2aTick C →
    AxiomC3t C → AxiomC4t C → AxiomC5aTick C → AxiomCDtTick C →
    TickIPSumForm C I f F → AxiomI6aTick C I → ScaledRealised C I →
    (∀ y : ℝ, 0 < y → y ≤ 1 → ∃ v, TickIPAt C I {y} v) →
    ∃ α ζ : ℝ, 0 < ζ ∧ ∀ x ∈ Set.Icc (0 : ℝ) 1, f x = α * x ^ ζ

/-- **`FindingI6aPowerWCCDt` holds emptily** [proved]: no capability object meets its hypotheses
(C1c), (C2a) and (C5a) on the Tick domain (`not_axiomsC1cC2aC5aTick`); the other hypotheses are not
used.

It has no parameters; the result is the claim `FindingI6aPowerWCCDt`. -/
theorem findingI6aPowerWCCDt : FindingI6aPowerWCCDt := by
  intro _ C
  intros
  exact (not_axiomsC1cC2aC5aTick ⟨C, ‹_›, ‹_›, ‹_›⟩).elim

/-- **`TickZ2` restated by ruling 101** (the same with (CD-tr): `TickZ2CDtr`, ruling 104): the level
C as its axioms on the Tick domain with (CD-t), in place of `TickGACPowForm`; Q1 comes before Q3
(rule 8a); nothing else changes. Status [holds emptily, proved in Lean: `tickZ2CDt`; no capability
object meets (C1c), (C2a) and (C5a) on the Tick domain, `not_axiomsC1cC2aC5aTick`].  It was expected
to fail [a sketch]: with the log-periodic `C = ψ(c)` of `FindingCDtTickNotPow`,
`I = λ ld ∑ (ψ⁻¹ C)^ζ` meets (I7-Z) at the pairs (the values `c` multiply there), while its
conclusion asks `λ' ld ∑ C^ζ'`.

The claim has no parameters; inside it, `QuasiArithRepLottery` and `AdditiveOuter` come first,
then for every `C`, `I`, `f`, `F` over ℝ: (C1c), (C2a), (C3-t), (C4-t), (C5a) and (CD-t) on the
Tick domain, the sum form (`TickIPSumForm`), the sum form at the pairs (`TickIPSumFormPar`),
(I7-Z) (`AxiomI7Z I`) and (I5a) (`AxiomI5aTick C I`).  Its conclusion is formula (2): there are
`λ > 0` and `ζ > 1` with `v = λ log₂ ∑_{a ∈ m} a^ζ` for every realised pair `(m, v)`. -/
def TickZ2CDt : Prop :=
  QuasiArithRepLottery → AdditiveOuter →
  ∀ (C : GACObject ℝ) (I : IPObject ℝ) (f F : ℝ → ℝ), AxiomC1cTick C → AxiomC2aTick C →
    AxiomC3t C → AxiomC4t C → AxiomC5aTick C → AxiomCDtTick C →
    TickIPSumForm C I f F → TickIPSumFormPar C I f F → AxiomI7Z I → AxiomI5aTick C I →
    ∃ lam ζ : ℝ, 0 < lam ∧ 1 < ζ ∧ ∀ (m : Multiset ℝ) (v : ℝ), TickIPAt C I m v →
      v = lam * Real.logb 2 (m.map fun a => a ^ ζ).sum

/-- **`TickZ2CDt` holds emptily** [proved]: no capability object meets its hypotheses (C1c), (C2a)
and (C5a) on the Tick domain (`not_axiomsC1cC2aC5aTick`); the other hypotheses are not used.

It has no parameters; the result is the claim `TickZ2CDt`. -/
theorem tickZ2CDt : TickZ2CDt := by
  intro _ _ C
  intros
  exact (not_axiomsC1cC2aC5aTick ⟨C, ‹_›, ‹_›, ‹_›⟩).elim

/-- **`FindingP5aExpWC` restated by ruling 101** (the same with (CD-tr): `FindingP5aExpWCCDtr`,
ruling 104): the level C as its axioms on the Tick domain with (CD-t), in place of `TickGACPowForm`;
Q1 comes first (rule 8a); nothing else changes.  Status [holds emptily, proved in Lean:
`findingP5aExpWCCDt`; no capability object meets (C1c), (C2a) and (C5a) on the Tick domain,
`not_axiomsC1cC2aC5aTick`].

The claim has no parameters; inside it, `QuasiArithRepLottery` comes first, then for every `C`,
`I`, aggregate `P` and functions `f`, `F` over ℝ the hypotheses are: (C1c), (C2a), (C3-t),
(C4-t), (C5a) and (CD-t) on the Tick domain, `TickIPPaperForm C I`, the sum form (A-P)
(`TickPPSumForm I P f F`), (P5a) (`AxiomP5aTick C P`), and the realised profiles of individual
powers are closed under shifts by every `δ < 0`.  Its conclusion: `f` is affine or exponential,
`f x = a x + b` or `f x = a e^(r x) + b`, for some `a ≠ 0`, `b`, `r`. -/
def FindingP5aExpWCCDt : Prop :=
  QuasiArithRepLottery →
  ∀ (C : GACObject ℝ) (I : IPObject ℝ) (P : PPObject ℝ) (f F : ℝ → ℝ), AxiomC1cTick C →
    AxiomC2aTick C → AxiomC3t C → AxiomC4t C → AxiomC5aTick C → AxiomCDtTick C →
    TickIPPaperForm C I → TickPPSumForm I P f F → AxiomP5aTick C P →
    (∀ (m : Multiset ℝ) (v δ : ℝ), TickPPAt I P m v → δ < 0 →
      ∃ w, TickPPAt I P (m.map fun a => a + δ) w) →
    ∃ a b r : ℝ, a ≠ 0 ∧ ((∀ x, f x = a * x + b) ∨ ∀ x, f x = a * Real.exp (r * x) + b)

/-- **`FindingP5aExpWCCDt` holds emptily** [proved]: no capability object meets its hypotheses
(C1c), (C2a) and (C5a) on the Tick domain (`not_axiomsC1cC2aC5aTick`); the other hypotheses are not
used.

It has no parameters; the result is the claim `FindingP5aExpWCCDt`. -/
theorem findingP5aExpWCCDt : FindingP5aExpWCCDt := by
  intro _ C
  intros
  exact (not_axiomsC1cC2aC5aTick ⟨C, ‹_›, ‹_›, ‹_›⟩).elim

/-- **`TickP8Z` restated by ruling 101** (the same with (CD-tr): `TickP8ZCDtr`, ruling 104): the
level C as its axioms on the Tick domain with (CD-t), in place of `TickGACPowForm`; Q1 comes first
(rule 8a); nothing else changes. Status [holds emptily, proved in Lean: `tickP8ZCDt`; no capability
object meets (C1c), (C2a) and (C5a) on the Tick domain, `not_axiomsC1cC2aC5aTick`].

The claim has no parameters; inside it, `QuasiArithRepLottery` comes first, then for every `C`,
`I`, `P` and `Ψ : ℝ → ℝ` the hypotheses are: (C1c), (C2a), (C3-t), (C4-t), (C5a) and (CD-t) on the
Tick domain, `TickIPPaperForm C I`, `P(x) = Ψ(I_h(x))` at every start state `x` of every
admissible situation with the single counted human `h`, the same at the pairs of the race
products (`TickPPOfIPPar I P Ψ`), (I7-Z), (P8-Z) and `Ψ` continuous.  Its conclusion: there is
`μ` with `P(x) = μ I_h(x)` at all those states. -/
def TickP8ZCDt : Prop :=
  QuasiArithRepLottery →
  ∀ (C : GACObject ℝ) (I : IPObject ℝ) (P : PPObject ℝ) (Ψ : ℝ → ℝ), AxiomC1cTick C →
    AxiomC2aTick C → AxiomC3t C → AxiomC4t C → AxiomC5aTick C → AxiomCDtTick C →
    TickIPPaperForm C I →
    (∀ (σ : TickSit ℝ) (h : σ.S.M) (x : σ.X), σ.Adm → σ.humans = [h] → σ.start x = true →
      σ.ppv P x = Ψ (σ.ipv I h x)) → TickPPOfIPPar I P Ψ →
    AxiomI7Z I → AxiomP8Z P → ContinuousOn Ψ Set.univ →
    ∃ μ : ℝ, ∀ (σ : TickSit ℝ) (h : σ.S.M) (x : σ.X), σ.Adm → σ.humans = [h] →
      σ.start x = true → σ.ppv P x = μ * σ.ipv I h x

/-- **`TickP8ZCDt` holds emptily** [proved]: no capability object meets its hypotheses (C1c), (C2a)
and (C5a) on the Tick domain (`not_axiomsC1cC2aC5aTick`); the other hypotheses are not used.

It has no parameters; the result is the claim `TickP8ZCDt`. -/
theorem tickP8ZCDt : TickP8ZCDt := by
  intro _ C
  intros
  exact (not_axiomsC1cC2aC5aTick ⟨C, ‹_›, ‹_›, ‹_›⟩).elim

/-! ### A wait of a random duration on the Tick domain (ruling 104) -/

namespace TickSit

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- **a wait of a random duration before `x` on the Tick domain** (ruling 104): `x₀` is a start
state outside the goal `g` of `h`, not terminal, whose event has the duration 0 and leads by
chance to a state `w` with probability `q` and to `x` with probability `1 − q`; `w` is a sure wait
of one unit before a state `x'` with the law of the hitting time of `x`.  The wait is 1 with
probability `q` and 0 else, independent of the rest; `x'` is a copy of `x` one unit later, since
the time is in the state.  The law of the hitting time from `x₀` is `(1 − q) L + q L(· − 1)`, `L`
that from `x` [by hand]; `TickModel.randWait` realises the relation
(`TickModel.randWait_randWait`).

* `K`, `[Field K]`: the scalars, a field (implicit)
* `σ`: the situation of the Tick domain
* `h`: the human
* `g`: the goal
* `x₀`: the state with the random wait
* `x`: the state reached at once
* `q`: the probability of the wait of one unit

The result is the proposition that `x₀` puts a wait of law `q` before `x` for `g`. -/
def RandWait (σ : TickSit K) (h : σ.S.M) (g : σ.Γ) (x₀ x : σ.X) (q : K) : Prop :=
  σ.start x₀ = true ∧ σ.start x = true ∧ σ.target h g x₀ = false ∧
    σ.W.isTerminal x₀ = false ∧ σ.EventDuration x₀ 0 ∧
    ∃ w x', w ≠ x ∧ σ.SureWait h g w x' 1 ∧
      (σ.hitTimeLaw h g x').toFinsupp = (σ.hitTimeLaw h g x).toFinsupp ∧
      (σ.nextLaw h g x₀).toFinsupp = Finsupp.single w q + Finsupp.single x (1 - q)

end TickSit

namespace TickModel

variable {n : ℕ} {St Ar Ah Γ K : Type}

/-- **two copies of a model, the second one unit of time later**: the states `(s, false)` keep
the time of `s`, the states `(s, true)` have it plus 1; every law is that of `s`, within each
copy.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `K`: the number of humans, the states, the robot's and the
  humans' actions, the goal labels and the scalars (implicit)
* `M`: the model

The result is a model on the states `St × Bool`. -/
def shiftCopy (M : TickModel n St Ar Ah Γ K) : TickModel n (St × Bool) Ar Ah Γ K where
  terminal := fun x => M.terminal x.1
  robotMenu := fun x => M.robotMenu x.1
  humanMenu := fun h x => M.humanMenu h x.1
  trans := fun x a as => (M.trans x.1 a as).map fun s => (s, x.2)
  rank := fun x => M.rank x.1
  goals := M.goals
  target := fun g x => M.target g x.1
  cond := fun h g x => M.cond h g x.1
  joint := fun x => M.joint x.1
  weight := ⟨(M.weight.entries.map fun e => ((e.1, false), e.2)) ++
    M.weight.entries.map fun e => ((e.1, true), e.2)⟩
  dur := fun x => M.dur x.1
  clock := fun x => M.clock x.1 + if x.2 then 1 else 0

/-- **a wait of a random duration before the state `s₀`** (ruling 104): in `M.shiftCopy`, a delay
of one unit before `(s₀, true)` (`TickModel.delay`), and before it a step of duration 0 to that
delay with probability `q` and to `(s₀, false)` with probability `1 − q` (`TickModel.failRisk`).

* `n`, `St`, `Ar`, `Ah`, `Γ`, `K`: the number of humans, the states, the robot's and the
  humans' actions, the goal labels and the scalars (implicit)
* `[Ring K]`: the weights `q` and `1 − q`
* `M`: the model
* `s₀`: the state before which the wait is put
* `q`: the probability of the wait of one unit
* `ar`: the robot's single action at the new states
* `ah`: each human's single action at the new states

The result is a model on the states `Option (Option (St × Bool))`: `none` the step of the
chance, `some none` the delay. -/
def randWait [Ring K] (M : TickModel n St Ar Ah Γ K) (s₀ : St) (q : K) (ar : Ar) (ah : Ah) :
    TickModel n (Option (Option (St × Bool))) Ar Ah Γ K :=
  (M.shiftCopy.delay (s₀, true) ar ah true).failRisk none (some (s₀, false)) q ar ah

variable [DecidableEq St] [DecidableEq Ar] [DecidableEq Ah]

/-- a player's policy on `M.randWait`: `πr` on both copies and the single action `ar` at the two
new states (for the robot and, entry by entry, for the humans).

* `St`, `K`, `A`: the states, the scalars and the player's actions (implicit)
* `[One K]`: the weight 1 of the point masses
* `πr`: the player's policy on the states of `M`
* `ar`: the player's action at the new states

The result is a policy on `Option (Option (St × Bool))`. -/
def randWaitPolicy {A : Type} [One K] (πr : St → FinDist K A) (ar : A) :
    Option (Option (St × Bool)) → FinDist K A :=
  RoundModel.delayPolicy (RoundModel.delayPolicy (fun x => πr x.1) ar) ar

/-- **a wait of a random duration does not lead out of the Tick domain**: if the situation of `M`
is admissible and `0 ≤ q ≤ 1`, so is that of `M.randWait s₀ q ar ah`.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `K`: the number of humans, the states, the robot's and the
  humans' actions, the goal labels and the scalars (implicit)
* `[DecidableEq St]`, `[DecidableEq Ar]`, `[DecidableEq Ah]`: decidable equality of them
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`, `[DecidableEq K]`: an ordered field
  with decidable equality
* `M`: the model
* `πr`: the robot's policy
* `πh`: the humans' policies
* `s₀`: the state before which the wait is put
* `q`: the probability of the wait of one unit
* `ar`, `ah`: the single actions at the new states
* `hM`: the situation of `M` is admissible
* `hq`: `0 ≤ q`
* `hq1`: `q ≤ 1`

The result is that the situation of `M.randWait s₀ q ar ah` is admissible. -/
theorem randWait_sit_adm [Field K] [LinearOrder K] [IsStrictOrderedRing K] [DecidableEq K]
    (M : TickModel n St Ar Ah Γ K) (πr : St → FinDist K Ar) (πh : Fin n → St → FinDist K Ah)
    (s₀ : St) (q : K) (ar : Ar) (ah : Ah) (hM : (M.sit πr πh).Adm) (hq : 0 ≤ q) (hq1 : q ≤ 1) :
    ((M.randWait s₀ q ar ah).sit (randWaitPolicy πr ar)
      fun i => randWaitPolicy (πh i) ah).Adm := by
  sorry

/-- **a wait of a random duration realises `RandWait`**: in the situation of
`M.randWait s₀ q ar ah`, the new state `none` puts the wait of law `q` before `(s₀, false)` for
every goal, and the law of the hitting time at `(s₀, false)` is that at `s₀` in the situation of
`M`.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `K`: the number of humans, the states, the robot's and the
  humans' actions, the goal labels and the scalars (implicit)
* `[DecidableEq St]`, `[DecidableEq Ar]`, `[DecidableEq Ah]`: decidable equality of them
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`, `[DecidableEq K]`: an ordered field
  with decidable equality
* `M`: the model
* `πr`: the robot's policy
* `πh`: the humans' policies
* `s₀`: the state before which the wait is put
* `q`: the probability of the wait of one unit
* `ar`, `ah`: the single actions at the new states
* `h`: the human
* `g`: the goal

The result is `RandWait` at the new state before `(s₀, false)` with `q`, and the equality of the
two laws of the hitting time. -/
theorem randWait_randWait [Field K] [LinearOrder K] [IsStrictOrderedRing K] [DecidableEq K]
    (M : TickModel n St Ar Ah Γ K) (πr : St → FinDist K Ar) (πh : Fin n → St → FinDist K Ah)
    (s₀ : St) (q : K) (ar : Ar) (ah : Ah) (h : RoundMover n) (g : Γ) :
    ((M.randWait s₀ q ar ah).sit (randWaitPolicy πr ar)
        fun i => randWaitPolicy (πh i) ah).RandWait h g (.round none)
      (.round (some (some (s₀, false)))) q ∧
    (((M.randWait s₀ q ar ah).sit (randWaitPolicy πr ar)
        fun i => randWaitPolicy (πh i) ah).hitTimeLaw h g
          (.round (some (some (s₀, false))))).toFinsupp
      = ((M.sit πr πh).hitTimeLaw h g (.round s₀)).toFinsupp := by
  sorry

end TickModel

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- **(CD-tr), consistent delay for waits of a random duration, on the Tick domain** (ruling
104): a wait of one unit with probability `q`, none else, independent of the rest, multiplies the
capability by a factor `φ q` that depends only on the law of the wait.
In a formula: there is `φ` with `C_h^g(x₀) = φ(q) C_h^g(x)` whenever `x₀` puts the wait of law `q`
before `x` (`TickSit.RandWait`) for a goal `g` of a counted human `h` of an admissible situation.

* `K`, `[Field K]`, `[LinearOrder K]`: the scalars, a field with a linear order (implicit)
* `C`: the capability object (level C) that the axiom constrains

The result is the proposition that `C` meets (CD-tr) on the Tick domain. -/
def AxiomCDtrTick (C : GACObject K) : Prop :=
  ∃ φ : K → K, ∀ (σ : TickSit K) (h : σ.S.M) (g : σ.Γ) (x₀ x : σ.X) (q : K), σ.Adm →
    σ.IsGoal h g → σ.RandWait h g x₀ x q → σ.capv C h g x₀ = φ q * σ.capv C h g x

/-- **the level C with (CD-tr) gives the power form on the Tick domain**, as a claim (ruling 104).
Status [holds emptily, proved in Lean: `tickFirstTheoremGACPowRand`; no capability object meets
(C1c), (C2a) and (C5a) on the Tick domain, `not_axiomsC1cC2aC5aTick`].  The argument by hand
(`notes/phase-a-level-c-selection.md`, Section 7): (i) as in `SMFirstTheoremGACPow`, with
`TickFirstTheoremGAC`: `C = f⁻¹(c)`, `c = E a^τ` [a sketch].  (ii) At a wait of law `q`,
`c(x₀) = m(q) c(x)` with `m(q) = 1 − q (1 − a)`, so `f(C(x₀)) = m(q) f(C(x))`.  (iii) With `x` in
the goal (realised by `TickModel.randWait_randWait`), `f(φ q) = m(q)`; `m` maps `[0, 1]` onto
`[a, 1]`, so the factors `φ q` fill `[b, 1]`, `b = f⁻¹(a) ∈ (0, 1)`.  (iv) The values `C(x)` before
such waits fill `[0, 1]` ((M6)), so `f(v u) = f(v) f(u)` for `v ∈ [b, 1]`, `u ∈ [0, 1]`.  (v) Every
`v ∈ (0, 1]` is `w^k` with `w = v^(1/k) ∈ [b, 1]`, and induction gives `f(w^k u) = f(w)^k f(u)` and
`f(w^k) = f(w)^k`, so `f(v u) = f(v) f(u)` on `(0, 1] × [0, 1]`.  (vi) As step (v) of
`SMFirstTheoremGACPow`, Q3 gives `f u = u^λ`, `λ > 0`, and `C = c^(1/λ)`.

The claim has no parameters; inside it, the named hypotheses Q1 for lotteries
(`QuasiArithRepLottery`), which `TickFirstTheoremGAC` takes, and Q3 (`AdditiveOuter`), for step
(vi), come first; then for every capability object `C` over ℝ the readings (C1c), (C2a), (C3-t),
(C4-t), (C5a) on the Tick domain and (CD-tr) (`AxiomCDtrTick`).  Its conclusion is
`TickGACPowForm C`. -/
def TickFirstTheoremGACPowRand : Prop :=
  QuasiArithRepLottery → AdditiveOuter →
  ∀ (C : GACObject ℝ), AxiomC1cTick C → AxiomC2aTick C → AxiomC3t C → AxiomC4t C →
    AxiomC5aTick C → AxiomCDtrTick C → TickGACPowForm C

/-- **`TickFirstTheoremGACPowRand` holds emptily** [proved]: no capability object meets its
hypotheses (C1c), (C2a) and (C5a) on the Tick domain (`not_axiomsC1cC2aC5aTick`); the other
hypotheses are not used.

It has no parameters; the result is the claim `TickFirstTheoremGACPowRand`. -/
theorem tickFirstTheoremGACPowRand : TickFirstTheoremGACPowRand := by
  intro _ _ C
  intros
  exact (not_axiomsC1cC2aC5aTick ⟨C, ‹_›, ‹_›, ‹_›⟩).elim

/-- **(CD-tr) gives (CD-t) on the Tick domain**, as a claim (ruling 104), under (C1c).  Open; by
hand: a sure wait of duration 0 keeps the law of the hitting time, so the factor is 1 by (C1c);
one of a unit has the law of the hitting time of the wait of law `q = 1` before a state with the
law of `x` (realised by `TickModel.randWait_randWait`, every law of a hitting time being
realised [a sketch]), so its factor is `φ 1` by (C1c); in an admissible situation the durations
are 0 or 1.  The converse fails under the level C: `selCCandLogPer` meets (CD-t) and not (CD-tr)
(`selCCandLogPer_verdictCDtr`).  So under (C1c) (CD-tr) is strictly stronger than (CD-t) on the
Tick domain; both stay as candidate axioms, with their verdicts.

The claim has no parameters; inside it, for every capability object `C` over ℝ, the hypotheses
are (C1c) on the Tick domain (`AxiomC1cTick`) and (CD-tr) (`AxiomCDtrTick`).  Its conclusion is
(CD-t), `AxiomCDtTick C`. -/
def FindingCDtrCDtTick : Prop :=
  ∀ (C : GACObject ℝ), AxiomC1cTick C → AxiomCDtrTick C → AxiomCDtTick C

/-- **(CD-tr) for a function of `selCPaper`** [proved]: if the capability of `C` is `F` of that
of `selCPaper ω`, `F (m(q) c) = φ q · F c` for `q ≤ 1` and `c ≥ 0` with `m(q) = 1 − q (1 − e^(−ω))`,
and `F 0 = 0`, then `C` meets (CD-tr) with the factor `φ`.  By the split at the first event, a
wait of law `q` before `x` multiplies `E e^(−ω τ)` by `m(q)`: the wait of one unit (from `w`)
gives `e^(−ω)`, the wait of none goes on to `x` directly; `w ≠ x₀` (their events have the
durations 1 and 0) and `q ≤ 1` (the weight `1 − q` of `x`).  Where `x = x₀` the split gives
`(1 − q e^(−ω)) c(x₀) = 0`, so `c(x₀) = 0`, and `F 0 = 0` closes the case.

* `ω`: the rate of discount
* `hω`: `0 < ω`
* `C`: the capability object
* `F`: the function of the capability of `selCPaper ω`
* `φ`: the factor, by the probability of the wait
* `hC`: in every situation of the Tick domain the capability of `C` is `F` of that of
  `selCPaper ω`
* `hF`: `F ((1 − q (1 − expFactor ω 1)) c) = φ q * F c` for every `q ≤ 1` and every `c ≥ 0`
* `hF0`: `F 0 = 0`

The result is `AxiomCDtrTick C`. -/
theorem axiomCDtrTick_of_selCPaper (ω : ℝ) (hω : 0 < ω) (C : GACObject ℝ) (F φ : ℝ → ℝ)
    (hC : ∀ (σ : TickSit ℝ) (h : σ.S.M) (g : σ.Γ) (x : σ.X),
      σ.capv C h g x = F (σ.capv (selCPaper ω) h g x))
    (hF : ∀ q c, q ≤ 1 → 0 ≤ c → F ((1 - q * (1 - expFactor ω 1)) * c) = φ q * F c)
    (hF0 : F 0 = 0) : AxiomCDtrTick C := by
  refine ⟨φ, fun σ h g x₀ x q hA hg hR => ?_⟩
  obtain ⟨hs₀, hs, hT₀, hnt₀, hd₀, w, x', hwx, hW, hx'x, hN⟩ := hR
  obtain ⟨hsw, -, hTw, -, hdw, hvw⟩ := hW
  have hσ := (TickSit.levelCEnd_goal hA hg x₀).2.2
  set φω : Option ℤ → ℝ := fun o => (o.map fun k : ℤ => expFactor ω k).getD 0 with hφω
  -- `w ≠ x₀`: their events have the durations 1 and 0
  have hwx₀ : w ≠ x₀ := by
    rintro rfl
    obtain ⟨m, hm, hms⟩ := σ.W.exists_move hA.1.gameWF hσ hnt₀
    have hp : (σ.W.pre w).Charges (m.e, m.y) := hms ▸ hm.1
    have h0 := hd₀ _ hp
    have h1 := hdw _ hp
    omega
  -- `q ≤ 1`: the weight of `x` is `1 − q`
  have hq : q ≤ 1 := by
    have hP := (σ.W.pathLaw_isProb hA.1.gameWF _ hσ (σ.W.rank x₀) x₀).map
      (fun hist => ((hist.find? fun m => σ.W.wp m.e m.y).map Move.dst).getD x₀)
    have h0 : 0 ≤ (σ.nextLaw h g x₀).toFinsupp x := (Meas.nonNeg_iff _).1 hP.1.toFinsupp x
    rw [hN] at h0
    simp [hwx] at h0
    linarith
  -- the value at `w`
  have hcw : (σ.hitTimeLaw h g w).expect φω =
      expFactor ω 1 * (σ.hitTimeLaw h g x).expect φω := by
    rw [σ.levelCRt_disc_sureWait ω hA hg hTw hdw hvw, ← FinDist.expect_toFinsupp, hx'x,
      FinDist.expect_toFinsupp]
    simp [hφω]
  -- the split at `x₀`
  have hsplit := σ.levelCRt_split hA hg hT₀ hd₀ φω
  rw [← FinDist.expect_toFinsupp (σ.nextLaw h g x₀), hN, Meas.expect_add,
    levelCRt_meas_expect_single, levelCRt_meas_expect_single] at hsplit
  simp only [add_zero, Option.map_id', hwx₀, ↓reduceIte, smul_eq_mul, hcw] at hsplit
  rw [hC, hC, σ.selCPaper_capv ω hA hg hs₀, σ.selCPaper_capv ω hA hg hs]
  have hc := σ.levelCRt_disc_nonneg ω hA hg x
  by_cases hxx : x = x₀
  · subst hxx
    simp only [↓reduceIte, hφω, Option.map_none, Option.getD_none, mul_zero, add_zero]
      at hsplit
    have hlt : q * expFactor ω 1 < 1 := by
      have he : expFactor ω 1 < 1 := by
        unfold expFactor
        exact Real.exp_lt_one_iff.2 (by linarith)
      have he0 := expFactor_pos ω 1
      nlinarith
    have h0 : (σ.hitTimeLaw h g x).expect φω = 0 := by
      have : (1 - q * expFactor ω 1) * (σ.hitTimeLaw h g x).expect φω = 0 := by
        linear_combination hsplit
      rcases mul_eq_zero.1 this with h | h
      · linarith
      · exact h
    rw [h0, hF0, mul_zero]
  · simp only [hxx, ↓reduceIte] at hsplit
    rw [hsplit, ← hF q _ hq hc]
    congr 1
    ring

/-- **the verdict of the candidate `f = id` against (CD-tr)**: it meets it, with the factor
`1 − q (1 − e^(−ω))`.  Status [proved in Lean].

* `ω`: the rate of discount
* `hω`: `0 < ω`

The result is `AxiomCDtrTick (selCPaper ω)`. -/
theorem selCPaper_verdictCDtr (ω : ℝ) (hω : 0 < ω) : AxiomCDtrTick (selCPaper ω) :=
  axiomCDtrTick_of_selCPaper ω hω _ id (fun q => 1 - q * (1 - expFactor ω 1))
    (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl) rfl

/-- **the verdict of a power against (CD-tr)**: it meets it, with the factor
`(1 − q (1 − e^(−ω)))^s`.  Status [proved in Lean].

* `ω`: the rate of discount
* `s`: the exponent
* `hω`: `0 < ω`
* `hs`: `0 < s`

The result is `AxiomCDtrTick (selCCandPow ω s)`. -/
theorem selCCandPow_verdictCDtr (ω s : ℝ) (hω : 0 < ω) (hs : 0 < s) :
    AxiomCDtrTick (selCCandPow ω s) := by
  refine axiomCDtrTick_of_selCPaper ω hω _ (· ^ s) (fun q => (1 - q * (1 - expFactor ω 1)) ^ s)
    (fun _ _ _ _ => rfl) (fun q c hq hc => Real.mul_rpow ?_ hc) (Real.zero_rpow hs.ne')
  have he0 := expFactor_pos ω 1
  have he : expFactor ω 1 < 1 := by
    unfold expFactor
    exact Real.exp_lt_one_iff.2 (by linarith)
  nlinarith

/-- **the verdict of `g⁻¹` against (CD-tr)**: it fails it, already at `q = 1`, where the wait has
the law of a sure wait of one unit (`selCCandNonPow_verdictTick`) [by hand].

* `ω`: the rate of discount
* `hω`: `0 < ω`

The result is `¬ AxiomCDtrTick (selCCandNonPow ω)`. -/
theorem selCCandNonPow_verdictCDtr (ω : ℝ) (hω : 0 < ω) : ¬ AxiomCDtrTick (selCCandNonPow ω) := by
  sorry

/-- **the verdict of the log-periodic candidate against (CD-tr)**: it fails it [by hand].  With
`c = 1` the axiom forces `φ q = ψ(m(q))`, and then `ψ(m c) = ψ(m) ψ(c)` for every factor
`m = 1 − q (1 − a)` in `[a, 1]`; `ψ` is multiplicative only along the powers of `a`: with
`θ(v) = 2π ln v / ω` and `θ(m) = θ(c) = −π/2`, `ψ(m c) = m c` while
`ψ(m) ψ(c) = m c (1 − ε)²`.

* `ω`: the rate of discount
* `hω`: `0 < ω`

The result is `¬ AxiomCDtrTick (selCCandLogPer ω)`. -/
theorem selCCandLogPer_verdictCDtr (ω : ℝ) (hω : 0 < ω) : ¬ AxiomCDtrTick (selCCandLogPer ω) := by
  sorry

/-! ### The four Tick statements restated with (CD-tr) (ruling 104) -/

/-- **`FindingI6aPowerWC` restated by ruling 104**: the level C as its axioms on the Tick domain
with (CD-tr), in place of `TickGACPowForm`; Q1 and Q3, which `TickFirstTheoremGACPowRand` takes,
come first (rule 8a); nothing else changes. It stands beside `FindingI6aPowerWCCDt`, the same with
(CD-t). Status [holds emptily, proved in Lean: `findingI6aPowerWCCDtr`; no capability object meets
(C1c), (C2a) and (C5a) on the Tick domain, `not_axiomsC1cC2aC5aTick`].  By hand, it follows from
`FindingI6aPowerWC` and `TickFirstTheoremGACPowRand` [by hand].

The claim has no parameters; inside it, `QuasiArithRepLottery` and `AdditiveOuter` come first,
then for every `C`, `I`, `f`, `F` over ℝ the hypotheses are: (C1c), (C2a), (C3-t), (C4-t), (C5a)
and (CD-tr) on the Tick domain, the sum form `TickIPSumForm C I f F`, (I6a) (`AxiomI6aTick`),
`ScaledRealised`, and every profile `{y}` with `y ∈ (0, 1]` is realised.  Its conclusion: there
are `α` and `ζ > 0` with `f x = α x^ζ` on `[0, 1]`. -/
def FindingI6aPowerWCCDtr : Prop :=
  QuasiArithRepLottery → AdditiveOuter →
  ∀ (C : GACObject ℝ) (I : IPObject ℝ) (f F : ℝ → ℝ), AxiomC1cTick C → AxiomC2aTick C →
    AxiomC3t C → AxiomC4t C → AxiomC5aTick C → AxiomCDtrTick C →
    TickIPSumForm C I f F → AxiomI6aTick C I → ScaledRealised C I →
    (∀ y : ℝ, 0 < y → y ≤ 1 → ∃ v, TickIPAt C I {y} v) →
    ∃ α ζ : ℝ, 0 < ζ ∧ ∀ x ∈ Set.Icc (0 : ℝ) 1, f x = α * x ^ ζ

/-- **`FindingI6aPowerWCCDtr` holds emptily** [proved]: no capability object meets its hypotheses
(C1c), (C2a) and (C5a) on the Tick domain (`not_axiomsC1cC2aC5aTick`); the other hypotheses are not
used.

It has no parameters; the result is the claim `FindingI6aPowerWCCDtr`. -/
theorem findingI6aPowerWCCDtr : FindingI6aPowerWCCDtr := by
  intro _ _ C
  intros
  exact (not_axiomsC1cC2aC5aTick ⟨C, ‹_›, ‹_›, ‹_›⟩).elim

/-- **`TickZ2` restated by ruling 104**: the level C as its axioms on the Tick domain with (CD-tr),
in place of `TickGACPowForm`; Q1 comes before Q3 (rule 8a); nothing else changes. It stands beside
`TickZ2CDt`, the same with (CD-t). Status [holds emptily, proved in Lean: `tickZ2CDtr`; no
capability object meets (C1c), (C2a) and (C5a) on the Tick domain, `not_axiomsC1cC2aC5aTick`].  By
hand, it follows from `TickZ2` and `TickFirstTheoremGACPowRand` [by hand].

The claim has no parameters; inside it, `QuasiArithRepLottery` and `AdditiveOuter` come first,
then for every `C`, `I`, `f`, `F` over ℝ: (C1c), (C2a), (C3-t), (C4-t), (C5a) and (CD-tr) on the
Tick domain, the sum form (`TickIPSumForm`), the sum form at the pairs (`TickIPSumFormPar`),
(I7-Z) (`AxiomI7Z I`) and (I5a) (`AxiomI5aTick C I`).  Its conclusion is formula (2): there are
`λ > 0` and `ζ > 1` with `v = λ log₂ ∑_{a ∈ m} a^ζ` for every realised pair `(m, v)`. -/
def TickZ2CDtr : Prop :=
  QuasiArithRepLottery → AdditiveOuter →
  ∀ (C : GACObject ℝ) (I : IPObject ℝ) (f F : ℝ → ℝ), AxiomC1cTick C → AxiomC2aTick C →
    AxiomC3t C → AxiomC4t C → AxiomC5aTick C → AxiomCDtrTick C →
    TickIPSumForm C I f F → TickIPSumFormPar C I f F → AxiomI7Z I → AxiomI5aTick C I →
    ∃ lam ζ : ℝ, 0 < lam ∧ 1 < ζ ∧ ∀ (m : Multiset ℝ) (v : ℝ), TickIPAt C I m v →
      v = lam * Real.logb 2 (m.map fun a => a ^ ζ).sum

/-- **`TickZ2CDtr` holds emptily** [proved]: no capability object meets its hypotheses (C1c), (C2a)
and (C5a) on the Tick domain (`not_axiomsC1cC2aC5aTick`); the other hypotheses are not used.

It has no parameters; the result is the claim `TickZ2CDtr`. -/
theorem tickZ2CDtr : TickZ2CDtr := by
  intro _ _ C
  intros
  exact (not_axiomsC1cC2aC5aTick ⟨C, ‹_›, ‹_›, ‹_›⟩).elim

/-- **`FindingP5aExpWC` restated by ruling 104**: the level C as its axioms on the Tick domain with
(CD-tr), in place of `TickGACPowForm`; Q1 and Q3 come first (rule 8a); nothing else changes. It
stands beside `FindingP5aExpWCCDt`, the same with (CD-t). Status [holds emptily, proved in Lean:
`findingP5aExpWCCDtr`; no capability object meets (C1c), (C2a) and (C5a) on the Tick domain,
`not_axiomsC1cC2aC5aTick`].  By hand, it follows from `FindingP5aExpWC` and
`TickFirstTheoremGACPowRand` [by hand].

The claim has no parameters; inside it, `QuasiArithRepLottery` and `AdditiveOuter` come first,
then for every `C`, `I`, aggregate `P` and functions `f`, `F` over ℝ the hypotheses are: (C1c),
(C2a), (C3-t), (C4-t), (C5a) and (CD-tr) on the Tick domain, `TickIPPaperForm C I`, the sum form
(A-P) (`TickPPSumForm I P f F`), (P5a) (`AxiomP5aTick C P`), and the realised profiles of
individual powers are closed under shifts by every `δ < 0`.  Its conclusion: `f` is affine or
exponential, `f x = a x + b` or `f x = a e^(r x) + b`, for some `a ≠ 0`, `b`, `r`. -/
def FindingP5aExpWCCDtr : Prop :=
  QuasiArithRepLottery → AdditiveOuter →
  ∀ (C : GACObject ℝ) (I : IPObject ℝ) (P : PPObject ℝ) (f F : ℝ → ℝ), AxiomC1cTick C →
    AxiomC2aTick C → AxiomC3t C → AxiomC4t C → AxiomC5aTick C → AxiomCDtrTick C →
    TickIPPaperForm C I → TickPPSumForm I P f F → AxiomP5aTick C P →
    (∀ (m : Multiset ℝ) (v δ : ℝ), TickPPAt I P m v → δ < 0 →
      ∃ w, TickPPAt I P (m.map fun a => a + δ) w) →
    ∃ a b r : ℝ, a ≠ 0 ∧ ((∀ x, f x = a * x + b) ∨ ∀ x, f x = a * Real.exp (r * x) + b)

/-- **`FindingP5aExpWCCDtr` holds emptily** [proved]: no capability object meets its hypotheses
(C1c), (C2a) and (C5a) on the Tick domain (`not_axiomsC1cC2aC5aTick`); the other hypotheses are not
used.

It has no parameters; the result is the claim `FindingP5aExpWCCDtr`. -/
theorem findingP5aExpWCCDtr : FindingP5aExpWCCDtr := by
  intro _ _ C
  intros
  exact (not_axiomsC1cC2aC5aTick ⟨C, ‹_›, ‹_›, ‹_›⟩).elim

/-- **`TickP8Z` restated by ruling 104**: the level C as its axioms on the Tick domain with (CD-tr),
in place of `TickGACPowForm`; Q1 and Q3 come first (rule 8a); nothing else changes. It stands beside
`TickP8ZCDt`, the same with (CD-t). Status [holds emptily, proved in Lean: `tickP8ZCDtr`; no
capability object meets (C1c), (C2a) and (C5a) on the Tick domain, `not_axiomsC1cC2aC5aTick`].  By
hand, it follows from `TickP8Z` and `TickFirstTheoremGACPowRand` [by hand].

The claim has no parameters; inside it, `QuasiArithRepLottery` and `AdditiveOuter` come first,
then for every `C`, `I`, `P` and `Ψ : ℝ → ℝ` the hypotheses are: (C1c), (C2a), (C3-t), (C4-t),
(C5a) and (CD-tr) on the Tick domain, `TickIPPaperForm C I`, `P(x) = Ψ(I_h(x))` at every start
state `x` of every admissible situation with the single counted human `h`, the same at the pairs
of the race products (`TickPPOfIPPar I P Ψ`), (I7-Z), (P8-Z) and `Ψ` continuous.  Its
conclusion: there is `μ` with `P(x) = μ I_h(x)` at all those states. -/
def TickP8ZCDtr : Prop :=
  QuasiArithRepLottery → AdditiveOuter →
  ∀ (C : GACObject ℝ) (I : IPObject ℝ) (P : PPObject ℝ) (Ψ : ℝ → ℝ), AxiomC1cTick C →
    AxiomC2aTick C → AxiomC3t C → AxiomC4t C → AxiomC5aTick C → AxiomCDtrTick C →
    TickIPPaperForm C I →
    (∀ (σ : TickSit ℝ) (h : σ.S.M) (x : σ.X), σ.Adm → σ.humans = [h] → σ.start x = true →
      σ.ppv P x = Ψ (σ.ipv I h x)) → TickPPOfIPPar I P Ψ →
    AxiomI7Z I → AxiomP8Z P → ContinuousOn Ψ Set.univ →
    ∃ μ : ℝ, ∀ (σ : TickSit ℝ) (h : σ.S.M) (x : σ.X), σ.Adm → σ.humans = [h] →
      σ.start x = true → σ.ppv P x = μ * σ.ipv I h x

/-- **`TickP8ZCDtr` holds emptily** [proved]: no capability object meets its hypotheses (C1c), (C2a)
and (C5a) on the Tick domain (`not_axiomsC1cC2aC5aTick`); the other hypotheses are not used.

It has no parameters; the result is the claim `TickP8ZCDtr`. -/
theorem tickP8ZCDtr : TickP8ZCDtr := by
  intro _ _ C
  intros
  exact (not_axiomsC1cC2aC5aTick ⟨C, ‹_›, ‹_›, ‹_›⟩).elim

end SafeAgents
