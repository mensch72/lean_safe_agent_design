import Trial.Power.SemiMarkovReadings

/-!
# Trial: the selection of the level-C form on the SemiMarkov and Tick domains (ruling 101)

Statements only, for the user's review (plan rule 37); every proof is `sorry` and every claim a
`def … : Prop`.  The specification is `notes/phase-a-level-c-selection.md`.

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
  `AxiomCRtSM`, `AxiomCRtTick`.
* The form with `f = id`: `SMGACIdForm`, `TickGACIdForm`.
* The claims: `SMFirstTheoremGACPow`, `SMFirstTheoremGACId`, `FindingCRtSM`,
  `TickFirstTheoremGACPow` (expected to fail), `TickFirstTheoremGACId`, `FindingCRtTick`; the
  counter-model `FindingCDtTickNotPow`.
* The candidates: `selCPaper` (`f = id`), `selCCandPow` (a power), `selCCandNonPow` (`f` not a
  power), `selCCandLogPer` (`f` not a power, log-periodic); the verdicts `…_verdictSM`,
  `…_verdictTick`.
* The nine statements restated (suffix `CDt`): `FindingI6aPowerSMCDt`, `FindingI6dPowerSMCDt`,
  `SMZ2CDt`, `FindingP5aExpSMCDt`, `SMP8ZCDt`, `FindingI6aPowerWCCDt`, `TickZ2CDt`,
  `FindingP5aExpWCCDt`, `TickP8ZCDt`.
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
Open; the argument is by hand (`notes/phase-a-level-c-selection.md`, Section 3):
(i) `SMFirstTheoremGAC` gives `f`, `a` with `f(C) = E a^τ`; the values of `C` lie in `[0, 1]`
(`C ≤ 1` by (C3-t); `C ≥ 0` by (C2a), (C5a) and the intermediate value theorem on mixtures of
steps of duration 0 [a sketch]), so `C = f⁻¹(E a^τ)`.  (ii) At a sure wait of duration `d` the
hitting time is shifted by `d`: `f(C(x₀)) = a^d f(C(x))`.  (iii) With `x` in the goal
(`C(x) = 1`, realised by `SemiMarkovModel.delay_sureWait`), `f(φ d) = a^d`; `φ` maps `[0, ∞)`
onto `(0, 1]`.  (iv) The values `C(x)` before a wait fill `[0, 1]` (a delay keeps the law at
`x`), so `f(v u) = f(v) f(u)` for `v ∈ (0, 1]`, `u ∈ [0, 1]`.  (v) `G = log₂ ∘ f` on `(0, 1]`,
with `G x = −G(1/x)` for `x > 1`, is strictly increasing and turns products into sums on
`(0, ∞)`; Q3 gives `G = λ log₂` with `λ > 0`, so `f u = u^λ` and `C = (E a^τ)^(1/λ)`.

The claim has no parameters; inside it, the named hypotheses Q1 for lotteries
(`QuasiArithRepLottery`) and Q3 (`AdditiveOuter`), which `SMFirstTheoremGAC` takes, come first;
then for every capability object `C` over ℝ the readings (C1c), (C2a), (C3-t), (C4-t), (C5a)
(`AxiomC1cSM`, `AxiomC2aSM`, `AxiomC3tSM`, `AxiomC4tSM`, `AxiomC5aSM`) and (CD-t)
(`AxiomCDtSM`).  Its conclusion is `SMGACPowForm C`. -/
def SMFirstTheoremGACPow : Prop :=
  QuasiArithRepLottery → AdditiveOuter →
  ∀ (C : GACObject ℝ), AxiomC1cSM C → AxiomC2aSM C → AxiomC3tSM C → AxiomC4tSM C →
    AxiomC5aSM C → AxiomCDtSM C → SMGACPowForm C

/-- **the level C with (CF-t) gives `f = id` on the timed part**, as a claim (ruling 101).  Open;
the argument is by hand (`notes/phase-a-level-c-selection.md`, Section 3): (i) as in
`SMFirstTheoremGACPow`.  (ii) At a risk `1 − p` of failure before `x`, the law of the hitting time
is `p` times that at `x`, with `1 − p` on `none`: `f(C(x₀)) = p f(C(x))`.  (iii) With `x` in the
goal (realised by `SemiMarkovModel.failRisk_failRisk`), (CF-t) gives `f p = p` for `p ∈ (0, 1]`;
with `f 0 = 0`, `f = id` on `[0, 1]` and `C = E a^τ`.  Q3 enters only through
`SMFirstTheoremGAC`.

The claim has no parameters; inside it, the named hypotheses Q1 for lotteries
(`QuasiArithRepLottery`) and Q3 (`AdditiveOuter`) come first; then for every capability object
`C` over ℝ the readings (C1c), (C2a), (C3-t), (C4-t), (C5a) on the timed part and (CF-t)
(`AxiomCFtSM`).  Its conclusion is `SMGACIdForm C`. -/
def SMFirstTheoremGACId : Prop :=
  QuasiArithRepLottery → AdditiveOuter →
  ∀ (C : GACObject ℝ), AxiomC1cSM C → AxiomC2aSM C → AxiomC3tSM C → AxiomC4tSM C →
    AxiomC5aSM C → AxiomCFtSM C → SMGACIdForm C

/-- **(CR-t) follows from the level C on the timed part**, as a claim (ruling 101).  Open; the
argument is by hand: by (i) of `SMFirstTheoremGACPow`, `f(C(x₀)) = a^d p f(C(x))` and
`f(C(y₀)) = p a^d f(C(y))`, and `f` is injective on `[0, 1]`.  (CR-t) does not follow from (C1c)
alone (a function of the law of the hitting time need not be injective, nor respect the shift
and the mixture); read with one state in place of `x` and `y` in one situation it does, the two
laws of the hitting time being equal.

The claim has no parameters; inside it, the named hypotheses Q1 for lotteries
(`QuasiArithRepLottery`) and Q3 (`AdditiveOuter`) come first; then for every capability object
`C` over ℝ the readings (C1c), (C2a), (C3-t), (C4-t), (C5a) on the timed part.  Its conclusion is
(CR-t), `AxiomCRtSM C`. -/
def FindingCRtSM : Prop :=
  QuasiArithRepLottery → AdditiveOuter →
  ∀ (C : GACObject ℝ), AxiomC1cSM C → AxiomC2aSM C → AxiomC3tSM C → AxiomC4tSM C →
    AxiomC5aSM C → AxiomCRtSM C

/-- **the level C with (CD-t) gives the power form on the Tick domain**, as a claim (ruling 101).
**Expected to fail** [by hand] (`notes/phase-a-level-c-selection.md`, Section 3): the durations
0 and 1 give only `f(φ u) = a f(u)` with `φ = φ 1` (step (iii) of `SMFirstTheoremGACPow` needs
the waits of every real duration), which a log-periodic `f` meets; `FindingCDtTickNotPow` states
the counter-model, so that the claim fails wherever Q1 holds.

The claim has no parameters; inside it, the named hypothesis Q1 for lotteries
(`QuasiArithRepLottery`), which `TickFirstTheoremGAC` takes, comes first; then for every
capability object `C` over ℝ the readings (C1c), (C2a), (C3-t), (C4-t), (C5a) on the Tick domain
(`AxiomC1cTick`, `AxiomC2aTick`, `AxiomC3t`, `AxiomC4t`, `AxiomC5aTick`) and (CD-t)
(`AxiomCDtTick`).  Its conclusion is `TickGACPowForm C`. -/
def TickFirstTheoremGACPow : Prop :=
  QuasiArithRepLottery →
  ∀ (C : GACObject ℝ), AxiomC1cTick C → AxiomC2aTick C → AxiomC3t C → AxiomC4t C →
    AxiomC5aTick C → AxiomCDtTick C → TickGACPowForm C

/-- **the level C with (CF-t) gives `f = id` on the Tick domain**, as a claim (ruling 101).  Open;
the argument is that of `SMFirstTheoremGACId` [by hand], with `TickFirstTheoremGAC` for step (i)
and `TickModel.failRisk_failRisk` for the risks; the event of the risk has the duration 0, which
the domain allows.

The claim has no parameters; inside it, the named hypothesis Q1 for lotteries
(`QuasiArithRepLottery`) comes first; then for every capability object `C` over ℝ the readings
(C1c), (C2a), (C3-t), (C4-t), (C5a) on the Tick domain and (CF-t) (`AxiomCFtTick`).  Its
conclusion is `TickGACIdForm C`. -/
def TickFirstTheoremGACId : Prop :=
  QuasiArithRepLottery →
  ∀ (C : GACObject ℝ), AxiomC1cTick C → AxiomC2aTick C → AxiomC3t C → AxiomC4t C →
    AxiomC5aTick C → AxiomCFtTick C → TickGACIdForm C

/-- **(CR-t) follows from the level C on the Tick domain**, as a claim (ruling 101).  Open; the
argument is that of `FindingCRtSM` [by hand], with `TickFirstTheoremGAC`.

The claim has no parameters; inside it, the named hypothesis Q1 for lotteries
(`QuasiArithRepLottery`) comes first; then for every capability object `C` over ℝ the readings
(C1c), (C2a), (C3-t), (C4-t), (C5a) on the Tick domain.  Its conclusion is (CR-t),
`AxiomCRtTick C`. -/
def FindingCRtTick : Prop :=
  QuasiArithRepLottery →
  ∀ (C : GACObject ℝ), AxiomC1cTick C → AxiomC2aTick C → AxiomC3t C → AxiomC4t C →
    AxiomC5aTick C → AxiomCRtTick C

/-! ### The candidates and their verdicts -/

/-- **the candidate with `f = id`**: the EMPO paper's capability (`paperGAC`) with the rate `ω`
for the robot and every human, at every state.  On an admissible timed situation it is
`E e^(−ω (τ_g − t))`, formula (1) in time with `a = e^(−ω)` [by hand].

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
power [by hand].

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

/-- **the verdicts of the candidate `f = id` on the timed part**: it meets (CD-t) (the factor
`e^(−ω d)`), (CF-t) and (CR-t) [by hand].

* `ω`: the rate of discount
* `hω`: `0 < ω`

The result is the conjunction of the three verdicts. -/
theorem selCPaper_verdictSM (ω : ℝ) (hω : 0 < ω) :
    AxiomCDtSM (selCPaper ω) ∧ AxiomCFtSM (selCPaper ω) ∧ AxiomCRtSM (selCPaper ω) := by
  sorry

/-- **the verdicts of a power `s ≠ 1` on the timed part**: it meets (CD-t) (the factor
`e^(−ω s d)`) and (CR-t), and fails (CF-t) (a risk `1 − p` multiplies it by `p^s`) [by hand].

* `ω`: the rate of discount
* `s`: the exponent
* `hω`: `0 < ω`
* `hs`: `0 < s`
* `hs1`: `s ≠ 1`

The result is the conjunction of the three verdicts. -/
theorem selCCandPow_verdictSM (ω s : ℝ) (hω : 0 < ω) (hs : 0 < s) (hs1 : s ≠ 1) :
    AxiomCDtSM (selCCandPow ω s) ∧ ¬ AxiomCFtSM (selCCandPow ω s) ∧
      AxiomCRtSM (selCCandPow ω s) := by
  sorry

/-- **the verdicts of `g⁻¹` on the timed part**: it fails (CD-t) (the ratio
`g⁻¹(a^d c) / g⁻¹(c)` is `g⁻¹(a^d)` at `c = 1` and tends to `a^d` as `c → 0`) and (CF-t), and meets
(CR-t) [by hand].

* `ω`: the rate of discount
* `hω`: `0 < ω`

The result is the conjunction of the three verdicts. -/
theorem selCCandNonPow_verdictSM (ω : ℝ) (hω : 0 < ω) :
    ¬ AxiomCDtSM (selCCandNonPow ω) ∧ ¬ AxiomCFtSM (selCCandNonPow ω) ∧
      AxiomCRtSM (selCCandNonPow ω) := by
  sorry

/-- **the verdicts of the log-periodic candidate on the timed part**: it fails (CD-t) (a wait of
a duration `d` that is not an integer shifts the phase of `ψ`) and (CF-t), and meets (CR-t)
[by hand].

* `ω`: the rate of discount
* `hω`: `0 < ω`

The result is the conjunction of the three verdicts. -/
theorem selCCandLogPer_verdictSM (ω : ℝ) (hω : 0 < ω) :
    ¬ AxiomCDtSM (selCCandLogPer ω) ∧ ¬ AxiomCFtSM (selCCandLogPer ω) ∧
      AxiomCRtSM (selCCandLogPer ω) := by
  sorry

/-- **the verdicts of the candidate `f = id` on the Tick domain**: it meets (CD-t), (CF-t) and
(CR-t) [by hand].

* `ω`: the rate of discount
* `hω`: `0 < ω`

The result is the conjunction of the three verdicts. -/
theorem selCPaper_verdictTick (ω : ℝ) (hω : 0 < ω) :
    AxiomCDtTick (selCPaper ω) ∧ AxiomCFtTick (selCPaper ω) ∧ AxiomCRtTick (selCPaper ω) := by
  sorry

/-- **the verdicts of a power `s ≠ 1` on the Tick domain**: it meets (CD-t) and (CR-t), and fails
(CF-t) [by hand].

* `ω`: the rate of discount
* `s`: the exponent
* `hω`: `0 < ω`
* `hs`: `0 < s`
* `hs1`: `s ≠ 1`

The result is the conjunction of the three verdicts. -/
theorem selCCandPow_verdictTick (ω s : ℝ) (hω : 0 < ω) (hs : 0 < s) (hs1 : s ≠ 1) :
    AxiomCDtTick (selCCandPow ω s) ∧ ¬ AxiomCFtTick (selCCandPow ω s) ∧
      AxiomCRtTick (selCCandPow ω s) := by
  sorry

/-- **the verdicts of `g⁻¹` on the Tick domain**: it fails (CD-t) (already at the waits of one
unit: `g(a u) = a g(u)` for all `u` would need `a = a²`) and (CF-t), and meets (CR-t) [by hand].

* `ω`: the rate of discount
* `hω`: `0 < ω`

The result is the conjunction of the three verdicts. -/
theorem selCCandNonPow_verdictTick (ω : ℝ) (hω : 0 < ω) :
    ¬ AxiomCDtTick (selCCandNonPow ω) ∧ ¬ AxiomCFtTick (selCCandNonPow ω) ∧
      AxiomCRtTick (selCCandNonPow ω) := by
  sorry

/-- **the verdicts of the log-periodic candidate on the Tick domain**: it meets (CD-t) (the factor
`e^(−ω)` for a wait of one unit, 1 for a wait of 0) and (CR-t), and fails (CF-t) [by hand].

* `ω`: the rate of discount
* `hω`: `0 < ω`

The result is the conjunction of the three verdicts. -/
theorem selCCandLogPer_verdictTick (ω : ℝ) (hω : 0 < ω) :
    AxiomCDtTick (selCCandLogPer ω) ∧ ¬ AxiomCFtTick (selCCandLogPer ω) ∧
      AxiomCRtTick (selCCandLogPer ω) := by
  sorry

/-- **(CD-t) does not select the power form on the Tick domain**: the log-periodic candidate meets
the level C on the Tick domain and (CD-t) and has not the form `TickGACPowForm`, so that
`TickFirstTheoremGACPow` fails wherever Q1 holds [by hand].  With `C = ψ(E a^τ)` and laws of the
hitting time that hit at time 0 with probability `q` and never else, `C = ψ(q)`, which no power
`q^s` is.

* `ω`: the rate of discount
* `hω`: `0 < ω`

The result is the conjunction of the readings (C1c), (C2a), (C3-t), (C4-t), (C5a) and (CD-t) of
`selCCandLogPer ω` on the Tick domain and the negation of `TickGACPowForm`. -/
theorem FindingCDtTickNotPow (ω : ℝ) (hω : 0 < ω) :
    AxiomC1cTick (selCCandLogPer ω) ∧ AxiomC2aTick (selCCandLogPer ω) ∧
      AxiomC3t (selCCandLogPer ω) ∧ AxiomC4t (selCCandLogPer ω) ∧
      AxiomC5aTick (selCCandLogPer ω) ∧ AxiomCDtTick (selCCandLogPer ω) ∧
      ¬ TickGACPowForm (selCCandLogPer ω) := by
  sorry

/-! ### The nine statements restated with (CD-t) (ruling 101) -/

/-- **`FindingI6aPowerSM` restated by ruling 101**: the level C as its axioms on the timed part
with (CD-t), in place of `SMGACPowForm`; the named hypotheses Q1 and Q3, which the route through
`SMFirstTheoremGACPow` takes, come first (rule 8a); nothing else changes.  Open; it follows from
`FindingI6aPowerSM` and `SMFirstTheoremGACPow` [by hand].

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

/-- **`FindingI6dPowerSM` restated by ruling 101**: the level C as its axioms on the timed part
with (CD-t), in place of `SMGACPowForm`; Q1 and Q3 come first (rule 8a); nothing else changes.
Open; it follows from `FindingI6dPowerSM` and `SMFirstTheoremGACPow` [by hand].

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

/-- **`SMZ2` restated by ruling 101**: the level C as its axioms on the timed part with (CD-t),
in place of `SMGACPowForm`; Q1 comes before Q3 (rule 8a); nothing else changes.  Open; it follows
from `SMZ2` and `SMFirstTheoremGACPow` [by hand].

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

/-- **`FindingP5aExpSM` restated by ruling 101**: the level C as its axioms on the timed part with
(CD-t), in place of `SMGACPowForm`; Q1 and Q3 come first (rule 8a); nothing else changes.  Open;
it follows from `FindingP5aExpSM` and `SMFirstTheoremGACPow` [by hand].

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

/-- **`SMP8Z` restated by ruling 101**: the level C as its axioms on the timed part with (CD-t),
in place of `SMGACPowForm`; Q1 and Q3 come first (rule 8a); nothing else changes.  Open; it
follows from `SMP8Z` and `SMFirstTheoremGACPow` [by hand].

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

/-- **`FindingI6aPowerWC` restated by ruling 101**: the level C as its axioms on the Tick domain
with (CD-t), in place of `TickGACPowForm`; Q1, which `TickFirstTheoremGAC` takes, comes first
(rule 8a); nothing else changes.  Open, and possibly false: `TickFirstTheoremGACPow` is expected
to fail (`FindingCDtTickNotPow`), so the route through `FindingI6aPowerWC` is closed [a sketch].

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

/-- **`TickZ2` restated by ruling 101**: the level C as its axioms on the Tick domain with
(CD-t), in place of `TickGACPowForm`; Q1 comes before Q3 (rule 8a); nothing else changes.  Open,
and expected to fail [a sketch]: with the log-periodic `C = ψ(c)` of `FindingCDtTickNotPow`,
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

/-- **`FindingP5aExpWC` restated by ruling 101**: the level C as its axioms on the Tick domain
with (CD-t), in place of `TickGACPowForm`; Q1 comes first (rule 8a); nothing else changes.  Open,
and possibly false: the route through `FindingP5aExpWC` is closed (`FindingCDtTickNotPow`)
[a sketch].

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

/-- **`TickP8Z` restated by ruling 101**: the level C as its axioms on the Tick domain with
(CD-t), in place of `TickGACPowForm`; Q1 comes first (rule 8a); nothing else changes.  Open, and
possibly false: the route through `TickP8Z` is closed (`FindingCDtTickNotPow`) [a sketch].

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

end SafeAgents
