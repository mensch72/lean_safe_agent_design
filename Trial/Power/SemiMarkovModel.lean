import SafeAgents.Models.Domains.SemiMarkovModel
import SafeAgents.Power.Axioms.Common
import SafeAgents.Power.Axioms.Objects
import Trial.Power.TickModel

/-!
# Trial: the SemiMarkov domain as a type, and the operations that change states (plan tasks 2.20

Phase A, step 1 (`notes/phase-a-move.md`) moved the definitions and the proved theorems of this
file, unchanged, to `SafeAgents/Models/Domains/SemiMarkovModel.lean`. What stays here: the theorems
whose proofs are left as `sorry`.
and 2.1 (b))

The specification is `notes/semi-markov-domain.md`, Sections 8.2 and 11.5.  As for the Tick
domain (`Trial/Power/TickModel.lean`), the operations that add a human or a state are written on
a type: `SemiMarkovModel` extends `RoundModel` by the law of the wait of every round, read at the
state before the landing of chance (which records the state at which the round began, the robot's
action and the humans' actions) and the landing.  Its interpretation is the image of
`RoundForm.toGame` in which the landing of chance has that law.

## What is here

* `SemiMarkovModel`, its interpretation `toGame`, `toWorld`, `toHumanModel`; the laws
  `SemiMarkovModel.WF` (those of `RoundModel.WF` without coverage, and well-formed laws of the
  waits); `HasClock` (fixed durations and a clock that counts them: the timed variant).
* `ofRound` (every wait of duration 1) and `ofTick` (the wait of the duration of the round of a
  model of the Tick domain), whose interpretations are those of `RoundForm.toGame` and
  `TickModel.toGame`.
* The operations: `addHuman` (a bystander); `delay` (a new state in no goal before a given state,
  whose round waits with a given law); `insertCopy` (the time refinement (R0): an event of
  duration 0 before each start state with `A`, to a copy of the state).

## Statements

* Proved: `toGame_hold_waypoint`, `toGame_hold_sub`, `ofRound_toGame`, `ofRound_wf`,
  `ofTick_toGame`, `ofTick_wf`, `ofTick_hasClock`, `delay_wf`, `insertCopy_wf` (the laws are
  kept; the laws of the round structure are those of `TickModel.delay_wf` and
  `TickModel.insertCopy_wf`, read through a model of the Tick domain with no time,
  `toTick0`), `insertCopy_target` (the copy rule).
* Stated, without proof (`sorry`), as their counterparts on the Tick domain:
  `toWorld_isSemiMarkov` (the image is in the SemiMarkov domain; it rests on the statements of the
  Round domain `RoundForm.toGame_wf` and `RoundModel.toHumanModel_wf`), `toWorld_timed` (with a
  clock the image is timed), `addHuman_weak`, `delay_weak`, `insertCopy_weak`, `delay_cap` (the
  delay multiplies the capabilities by the weight of its law) and `insertCopy_cap`.

## Choices to revisit

* `wait` reads the state before the landing of chance and the landing (the specification's
  `St → Ar → List Ah → St → WaitLaw K` read through that state), so that `ofRound` and `ofTick`
  have the interpretations of `RoundForm.toGame` and `TickModel.toGame` as they stand.
* The split of a wait (`splitWait` of the specification, Section 8.2) is not written: its states
  must record the actions of the round whose wait is split (`St × Option (Ar × List Ah)`); an
  open item of phase 2.
-/

namespace SafeAgents

namespace SemiMarkovModel

variable {n : ℕ} {St Ar Ah Γ K : Type}

variable [DecidableEq St] [DecidableEq Ar] [DecidableEq Ah]

/-- **the image lies in the SemiMarkov domain**: the witnesses are the robot, the humans in their
order and the states of stage 0 -/
theorem toWorld_isSemiMarkov [Field K] [LinearOrder K] [IsStrictOrderedRing K] [DecidableEq K]
    (M : SemiMarkovModel n St Ar Ah Γ K) (hM : M.WF) :
    IsSemiMarkov M.toWorld M.toHumanModel RoundMover.robot
      ((List.finRange n).map RoundMover.human) fun x => x.stage == 0 := by
  sorry

/-- **with a clock the image is timed**: the time of a state is the clock at the state at which
its round began, the event time the clock there plus the duration -/
theorem toWorld_timed [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (M : SemiMarkovModel n St Ar Ah Γ K) (hM : M.WF) {dur clock : St → K}
    (hc : M.HasClock dur clock) :
    M.toWorld.toEventGameForm.Timed WaitLaw.fixed (fun x => clock x.base)
      fun y => clock y.base + dur y.base := by
  sorry

/-! ### Adding a human -/

/-- **adding a human keeps weak coverage**, under the hypotheses of `TickModel.addHuman_weak` -/
theorem addHuman_weak {Γ' : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [DecidableEq K] (M : SemiMarkovModel n St Ar Ah Γ K) (hM : M.WF) {menu : St → List Ah}
    {goals' : List Γ'} {target' : Γ' → St → Bool}
    {cond' : Fin (n + 1) → Γ ⊕ Γ' → St → FinDist K (List Ah)}
    {joint' : St → FinDist K (List Ah)} {M' : SemiMarkovModel (n + 1) St Ar Ah (Γ ⊕ Γ') K}
    (hM' : M' = M.addHuman menu goals' target' cond' joint') (hM'wf : M'.WF)
    {πr : St → FinDist K Ar} (hr : IsPolicy M.robotMenu πr) (πh : Fin n → St → FinDist K Ah)
    (πh' : Fin (n + 1) → St → FinDist K Ah)
    (hmarg : ∀ (h : Fin n), ∀ g ∈ M.goals h, ∀ s, M.terminal s = false →
      ((cond' h.castSucc (Sum.inl g) s).map (List.take n)).toFinsupp = (M.cond h g s).toFinsupp)
    (hw : WeakCoverage M.toWorld M.toHumanModel (M.toRoundForm.toProfile πr πh)
      ((List.finRange n).map RoundMover.human) fun x => x.stage == 0)
    (hnew : ∀ x : RoundState St Ar Ah, x.stage = 0 → ∃ g ∈ goals',
      0 < M'.toHumanModel.cap M'.toWorld.toEventGameForm (fun _ => 1)
        (M'.toRoundForm.toProfile πr πh') (RoundMover.human (Fin.last n)) (fun _ _ => 0)
        (Sum.inr g) x) :
    WeakCoverage M'.toWorld M'.toHumanModel (M'.toRoundForm.toProfile πr πh')
      ((List.finRange (n + 1)).map RoundMover.human) fun x => x.stage == 0 := by
  sorry

/-! ### A delay -/

/-- **a delay keeps weak coverage**, as `TickModel.delay_weak` -/
theorem delay_weak [Field K] [LinearOrder K] [IsStrictOrderedRing K] [DecidableEq K]
    (M : SemiMarkovModel n St Ar Ah Γ K) (hM : M.WF) (s₀ : St) (ar : Ar) (ah : Ah) (l : WaitLaw K)
    {πr : St → FinDist K Ar} (hr : IsPolicy M.robotMenu πr) (πh : Fin n → St → FinDist K Ah)
    (πh' : Fin n → Option St → FinDist K Ah)
    (hw : WeakCoverage M.toWorld M.toHumanModel (M.toRoundForm.toProfile πr πh)
      ((List.finRange n).map RoundMover.human) fun x => x.stage == 0) :
    WeakCoverage (M.delay s₀ ar ah l).toWorld (M.delay s₀ ar ah l).toHumanModel
      ((M.delay s₀ ar ah l).toRoundForm.toProfile (TickModel.delayPolicy πr ar) πh')
      ((List.finRange n).map RoundMover.human) fun x => x.stage == 0 := by
  sorry

/-- **the capabilities after a delay**: with a weight under which no wait weighs 1, the capability
of every goal at the new state is the weight of the law of the delay times the capability at
`s₀`; at the old states it is the old capability -/
theorem delay_cap [Field K] [LinearOrder K] [IsStrictOrderedRing K] [DecidableEq K]
    (M : SemiMarkovModel n St Ar Ah Γ K) (hM : M.WF) (s₀ : St) (ar : Ar) (ah : Ah) (l : WaitLaw K)
    {πr : St → FinDist K Ar} (hr : IsPolicy M.robotMenu πr) (πh : Fin n → St → FinDist K Ah)
    (πh' : Fin n → Option St → FinDist K Ah) (δ : WaitLaw K → K) (hδ : δ WaitLaw.none = 1)
    (h : Fin n) (g : Γ) (s : St) :
    (M.delay s₀ ar ah l).toHumanModel.cap (M.delay s₀ ar ah l).toWorld.toEventGameForm
        ((M.delay s₀ ar ah l).toWorld.weight δ)
        ((M.delay s₀ ar ah l).toRoundForm.toProfile (TickModel.delayPolicy πr ar) πh')
        (RoundMover.human h) (fun _ _ => 0) g (RoundState.round none)
      = δ l * M.toHumanModel.cap M.toWorld.toEventGameForm (M.toWorld.weight δ)
          (M.toRoundForm.toProfile πr πh) (RoundMover.human h) (fun _ _ => 0) g
          (RoundState.round s₀) ∧
    (M.delay s₀ ar ah l).toHumanModel.cap (M.delay s₀ ar ah l).toWorld.toEventGameForm
        ((M.delay s₀ ar ah l).toWorld.weight δ)
        ((M.delay s₀ ar ah l).toRoundForm.toProfile (TickModel.delayPolicy πr ar) πh')
        (RoundMover.human h) (fun _ _ => 0) g (RoundState.round (some s))
      = M.toHumanModel.cap M.toWorld.toEventGameForm (M.toWorld.weight δ)
          (M.toRoundForm.toProfile πr πh) (RoundMover.human h) (fun _ _ => 0) g
          (RoundState.round s) := by
  sorry

/-! ### The time refinement: inserting a copy -/

/-- **inserting copies keeps weak coverage**, with the transported robot policy -/
theorem insertCopy_weak [Field K] [LinearOrder K] [IsStrictOrderedRing K] [DecidableEq K]
    (M : SemiMarkovModel n St Ar Ah Γ K) (hM : M.WF) (A : St → Bool) (ar : Ar) (ah : Ah)
    {πr : St → FinDist K Ar} (hr : IsPolicy M.robotMenu πr) (πh : Fin n → St → FinDist K Ah)
    (πh' : Fin n → St × Bool → FinDist K Ah)
    (hw : WeakCoverage M.toWorld M.toHumanModel (M.toRoundForm.toProfile πr πh)
      ((List.finRange n).map RoundMover.human) fun x => x.stage == 0) :
    WeakCoverage (M.insertCopy A ar ah).toWorld (M.insertCopy A ar ah).toHumanModel
      ((M.insertCopy A ar ah).toRoundForm.toProfile (TickModel.insertPolicy A πr ar) πh')
      ((List.finRange n).map RoundMover.human) fun x => x.stage == 0 := by
  sorry

/-- **(R0) at the level of capabilities**: with a weight under which no wait and the wait of
duration 0 weigh 1, the capability of every goal at the original and at the copy of a state
equals the old capability at the state -/
theorem insertCopy_cap [Field K] [LinearOrder K] [IsStrictOrderedRing K] [DecidableEq K]
    (M : SemiMarkovModel n St Ar Ah Γ K) (hM : M.WF) (A : St → Bool) (ar : Ar) (ah : Ah)
    {πr : St → FinDist K Ar} (hr : IsPolicy M.robotMenu πr) (πh : Fin n → St → FinDist K Ah)
    (πh' : Fin n → St × Bool → FinDist K Ah) (δ : WaitLaw K → K) (hδ : δ WaitLaw.none = 1)
    (hδ0 : δ (WaitLaw.fixed 0) = 1) (h : Fin n) (g : Γ) (s : St) (b : Bool) :
    (M.insertCopy A ar ah).toHumanModel.cap (M.insertCopy A ar ah).toWorld.toEventGameForm
        ((M.insertCopy A ar ah).toWorld.weight δ)
        ((M.insertCopy A ar ah).toRoundForm.toProfile (TickModel.insertPolicy A πr ar) πh')
        (RoundMover.human h) (fun _ _ => 0) g (RoundState.round (s, b))
      = M.toHumanModel.cap M.toWorld.toEventGameForm (M.toWorld.weight δ)
          (M.toRoundForm.toProfile πr πh) (RoundMover.human h) (fun _ _ => 0) g
          (RoundState.round s) := by
  sorry

end SemiMarkovModel

end SafeAgents
