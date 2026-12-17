import SafeAgents.Models.Domains.TickModel
import SafeAgents.Power.Axioms.Domains
import Trial.Parallel.Relations

/-!
# Trial: the Tick domain as a type, and the operations that change states (plan task 2.20)

Phase A, step 1 (`notes/phase-a-move.md`) moved the definitions and the proved theorems of this
file, unchanged, to `SafeAgents/Models/Domains/TickModel.lean`. What stays here: the theorems whose
proofs are left as `sorry`.

The specification is `notes/tick-domain.md`, Sections 1.2, 2.6 and 3.5.  The general layer has no
operation that adds a human, a state or a copy of a state, so these operations are written on a
type, as for the Round domain (`Trial/Power/Operations.lean`): `TickModel` extends `RoundModel` by
the duration of the round that starts at each state (0 or 1 units of time) and the time at each
state.  Its interpretation is the image of `RoundForm.toGame` in which the landing of chance has the
fixed duration of its round.

## What is here

* `TickModel`, `TickModel.durZ`, `TickModel.time`, `TickModel.eventTime`; the interpretation
  `TickModel.toGame`, `toWorld`, `toHumanModel`; the laws `TickModel.WF` (those of `RoundModel.WF`
  without coverage, and the law of the clock); `TickModel.ofRound` (a model of the Round domain
  with a horizon: every duration 1, the time minus the horizon).
* The operations: `addHuman` (a bystander, as `RoundModel.addHuman`); `delay` (a new state in no
  goal before a given state, with an event of duration 0 or 1; on the Round domain it leads out,
  `RoundModel.delay_not_wf`); `insertCopy` (the time refinement (R0): before each start state with
  `A`, an event of duration 0 with one outcome, to a copy of the state that has its round, its
  time and its goal membership), with the transported robot policies `delayPolicy`,
  `insertPolicy`.

## Statements

* Proved: `toGame_hold_waypoint`, `toGame_hold_sub`, `ofRound_toGame` (on a model of the Round
  domain the interpretation is that of `RoundForm.toGame`), `ofRound_wf`, `delay_wf`,
  `insertCopy_wf` (the laws are kept); `insertCopy_target` (the copy rule).
* Stated, without proof (`sorry`): `toWorld_isTick` (the image satisfies the clauses of the Tick
  domain; it rests on `RoundForm.toGame_wf` and `RoundModel.toHumanModel_wf`, which are statements
  of the Round domain); `addHuman_weak`, `delay_weak`, `insertCopy_weak` (weak coverage is kept);
  `delay_cap` and `insertCopy_cap` (the capabilities under formula (1) in time: the delay
  multiplies them by the factor of its duration, the insertion leaves them unchanged).  The proofs
  of the last five need the correspondence between a round of the image and a step of the model
  (`RoundForm.toGame_nextWaypointAt`, a statement of the Round domain) and a transfer of the
  capability along the embedding of the old states; neither is in the library.
* *14 December 2026, ruling 58*: `IsTick` has the clause `unitWeights`, which the image meets
  (`RoundModel.toHumanModel_unitWeights`); `toWorld_isTick` keeps its form.

## Choices to revisit

* `dur : St → Bool` (true: one unit of time), not a law; the duration is a function of the state
  at which the round starts.
* `insertCopy` takes the actions of the inserted round as arguments, as `RoundModel.delay` does;
  the original of a state is `(s, false)`, its copy `(s, true)`; the copy of a state that is not
  refined is a state that no play reaches.
* The new state of a delay and the copies get no weight of their own: the weight of a delay is
  that of `RoundModel.delay` (the new state with the weight 1), that of a refinement the old weight
  on the originals.
-/

namespace SafeAgents

namespace TickModel

variable {n : ℕ} {St Ar Ah Γ K : Type}

variable [DecidableEq St] [DecidableEq Ar] [DecidableEq Ah]

/-- **the image lies in the Tick domain** (statement 3 of the Round domain, for this type): the
witnesses are the robot, the humans in their order, the states of stage 0, the time of the state
at which a round began and the time at which it ends.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `K`: the number of humans, the states, the robot's and the humans'
  actions, the goal labels and the scalars
* `[DecidableEq St]`, `[DecidableEq Ar]`, `[DecidableEq Ah]`: decidable equality of states and
  actions, which the interpreted signature needs
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: `K` is an ordered field
* `[DecidableEq K]`: decidable equality of the scalars, which the record `toHumanModel` needs
* `M`: the model of the Tick domain (as a type)
* `hM`: the laws of `M` (`M.WF`)

The result is `IsTick` of the image (`M.toWorld`, `M.toHumanModel`), with the robot, the humans
in their order, the start states of stage 0, the time `M.time` and the event time `M.eventTime`. -/
theorem toWorld_isTick [Field K] [LinearOrder K] [IsStrictOrderedRing K] [DecidableEq K]
    (M : TickModel n St Ar Ah Γ K) (hM : M.WF) :
    IsTick M.toWorld M.toHumanModel RoundMover.robot ((List.finRange n).map RoundMover.human)
      (fun x => x.stage == 0) M.time M.eventTime := by
  sorry

/-! ### Adding a human -/

/-- **adding a human keeps weak coverage** if the new human satisfies it and the old humans'
believed laws keep their marginals (the law of the old humans' actions under the new joint law
for an old goal is the old law).

* `n`, `St`, `Ar`, `Ah`, `Γ`, `K`: the number of humans, the states, the robot's and the humans'
  actions, the goal labels and the scalars
* `[DecidableEq St]`, `[DecidableEq Ar]`, `[DecidableEq Ah]`: decidable equality of states and
  actions, which the interpreted signature needs
* `Γ'`: the goal labels of the new human
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: `K` is an ordered field
* `[DecidableEq K]`: decidable equality of the scalars, which the record `toHumanModel` needs
* `M`: the model with `n` humans
* `hM`: the laws of `M` (`M.WF`)
* `menu`: the new human's menu at each state
* `goals'`: the new human's goal labels
* `target'`: the set of states of each new goal label
* `cond'`: the joint law of the `n + 1` humans' actions while a human has a goal (old or new)
* `joint'`: the joint law of the `n + 1` humans' actions when no goal is conditioned on
* `M'`: the model with the new human
* `hM'`: `M'` is `M.addHuman menu goals' target' cond' joint'`
* `hM'wf`: the laws of `M'`
* `πr`: the robot's policy, a finite law of its action at each state
* `hr`: `πr` is a policy on the robot's menu (`IsPolicy M.robotMenu πr`)
* `πh`: the policy of each human at each state of `M`, the humans' part of the profile
  `toProfile πr πh`; the capability does not read it: the humans are believed players and
  follow the record's laws (`HumanModel.aimed`, `EventGameForm.closeWith`)
* `πh'`: the policy of each of the `n + 1` humans in `M'`
* `hmarg`: the old marginals are kept: for every old human `h`, goal `g` of `h` and state `s` that
  is not terminal, the law of the first `n` actions under `cond' h (inl g) s` is `M.cond h g s`
* `hw`: weak coverage of `M` under `πr` and `πh`: at every state of stage 0 (the start of a round)
  every human has a goal with a positive capability (weight 1, continuation 0)
* `hnew`: the new human (`Fin.last n`) satisfies it in `M'`: at every state of stage 0 some new goal
  has a positive capability (weight 1, continuation 0)

The result is weak coverage of `M'` under `πr` and `πh'` for all `n + 1` humans at the states of
stage 0. -/
theorem addHuman_weak {Γ' : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [DecidableEq K] (M : TickModel n St Ar Ah Γ K) (hM : M.WF) {menu : St → List Ah}
    {goals' : List Γ'} {target' : Γ' → St → Bool}
    {cond' : Fin (n + 1) → Γ ⊕ Γ' → St → FinDist K (List Ah)}
    {joint' : St → FinDist K (List Ah)} {M' : TickModel (n + 1) St Ar Ah (Γ ⊕ Γ') K}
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

/-- **a delay keeps weak coverage**: at the new state every goal that has a positive reach
probability at `s₀` has the same one (the round has one outcome); at the old states nothing
changes.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `K`: the number of humans, the states, the robot's and the humans'
  actions, the goal labels and the scalars
* `[DecidableEq St]`, `[DecidableEq Ar]`, `[DecidableEq Ah]`: decidable equality of states and
  actions, which the interpreted signature needs
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: `K` is an ordered field
* `[DecidableEq K]`: decidable equality of the scalars, which the record `toHumanModel` needs
* `M`: the model of the Tick domain (as a type)
* `hM`: the laws of `M` (`M.WF`)
* `s₀`: the state before which the delay is put
* `ar`: the robot's single action at the new state
* `ah`: each human's single action at the new state
* `d`: the duration of the new round (`true` for one unit of time)
* `πr`: the robot's policy, a finite law of its action at each state
* `hr`: `πr` is a policy on the robot's menu (`IsPolicy M.robotMenu πr`)
* `πh`: the policy of each human at each state of `M`, the humans' part of the profile
  `toProfile πr πh`; the capability does not read it: the humans are believed players and
  follow the record's laws (`HumanModel.aimed`, `EventGameForm.closeWith`)
* `πh'`: the policy of each human on the states `Option St` of the delayed model
* `hw`: weak coverage of `M` under `πr` and `πh`: at every state of stage 0 (the start of a round)
  every human has a goal with a positive capability (weight 1, continuation 0)

The result is weak coverage of `M.delay s₀ ar ah d` under the robot's policy `delayPolicy πr ar`
(the point mass on `ar` at the new state, `πr` elsewhere) and `πh'`, at the states of stage 0. -/
theorem delay_weak [Field K] [LinearOrder K] [IsStrictOrderedRing K] [DecidableEq K]
    (M : TickModel n St Ar Ah Γ K) (hM : M.WF) (s₀ : St) (ar : Ar) (ah : Ah) (d : Bool)
    {πr : St → FinDist K Ar} (hr : IsPolicy M.robotMenu πr) (πh : Fin n → St → FinDist K Ah)
    (πh' : Fin n → Option St → FinDist K Ah)
    (hw : WeakCoverage M.toWorld M.toHumanModel (M.toRoundForm.toProfile πr πh)
      ((List.finRange n).map RoundMover.human) fun x => x.stage == 0) :
    WeakCoverage (M.delay s₀ ar ah d).toWorld (M.delay s₀ ar ah d).toHumanModel
      ((M.delay s₀ ar ah d).toRoundForm.toProfile (delayPolicy πr ar) πh')
      ((List.finRange n).map RoundMover.human) fun x => x.stage == 0 := by
  sorry

/-- **the capabilities after a delay** (formula (1) in time): with a weight under which no wait
weighs 1, the capability of every goal at the new state is the weight of the duration of its
round times the capability at `s₀`; at the old states it is the old capability.
In a formula, with `C` the capability (`HumanModel.cap`, weight `toWorld.weight δ`, continuation 0)
of `M` under `πr`, `πh`, and `C'` that of the delayed model under `delayPolicy πr ar`, `πh'`:
`C'_h^g(none) = δ(…) · C_h^g(s₀)` and `C'_h^g(some s) = C_h^g(s)`, at the starts of rounds.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `K`: the number of humans, the states, the robot's and the humans'
  actions, the goal labels and the scalars
* `[DecidableEq St]`, `[DecidableEq Ar]`, `[DecidableEq Ah]`: decidable equality of states and
  actions, which the interpreted signature needs
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: `K` is an ordered field
* `[DecidableEq K]`: decidable equality of the scalars, which the record `toHumanModel` needs
* `M`: the model of the Tick domain (as a type)
* `hM`: the laws of `M` (`M.WF`)
* `s₀`: the state before which the delay is put
* `ar`: the robot's single action at the new state
* `ah`: each human's single action at the new state
* `d`: the duration of the new round (`true` for one unit of time)
* `πr`: the robot's policy, a finite law of its action at each state
* `hr`: `πr` is a policy on the robot's menu (`IsPolicy M.robotMenu πr`)
* `πh`: the policy of each human at each state of `M`, the humans' part of the profile
  `toProfile πr πh`; the capability does not read it: the humans are believed players and
  follow the record's laws (`HumanModel.aimed`, `EventGameForm.closeWith`)
* `πh'`: the policy of each human on the states `Option St` of the delayed model
* `δ`: the discount weight of a law of waiting time; a move weighs `δ` of the law of its wait
  (`toWorld.weight δ`)
* `hδ`: no wait weighs 1, `δ WaitLaw.none = 1`
* `h`: the human
* `g`: the goal label
* `s`: a state of `M`

The result is the conjunction of the two equations: at the start of the round at the new state
`none`, the new capability is `δ (WaitLaw.fixed (if d then 1 else 0))`, the weight of the
duration of the new round, times the old one at the start of the round at `s₀`; at `some s` it is
the old one at `s`. -/
theorem delay_cap [Field K] [LinearOrder K] [IsStrictOrderedRing K] [DecidableEq K]
    (M : TickModel n St Ar Ah Γ K) (hM : M.WF) (s₀ : St) (ar : Ar) (ah : Ah) (d : Bool)
    {πr : St → FinDist K Ar} (hr : IsPolicy M.robotMenu πr) (πh : Fin n → St → FinDist K Ah)
    (πh' : Fin n → Option St → FinDist K Ah) (δ : WaitLaw K → K) (hδ : δ WaitLaw.none = 1)
    (h : Fin n) (g : Γ) (s : St) :
    (M.delay s₀ ar ah d).toHumanModel.cap (M.delay s₀ ar ah d).toWorld.toEventGameForm
        ((M.delay s₀ ar ah d).toWorld.weight δ)
        ((M.delay s₀ ar ah d).toRoundForm.toProfile (delayPolicy πr ar) πh') (RoundMover.human h)
        (fun _ _ => 0) g (RoundState.round none)
      = δ (WaitLaw.fixed (if d then 1 else 0)) *
        M.toHumanModel.cap M.toWorld.toEventGameForm (M.toWorld.weight δ)
          (M.toRoundForm.toProfile πr πh) (RoundMover.human h) (fun _ _ => 0) g
          (RoundState.round s₀) ∧
    (M.delay s₀ ar ah d).toHumanModel.cap (M.delay s₀ ar ah d).toWorld.toEventGameForm
        ((M.delay s₀ ar ah d).toWorld.weight δ)
        ((M.delay s₀ ar ah d).toRoundForm.toProfile (delayPolicy πr ar) πh') (RoundMover.human h)
        (fun _ _ => 0) g (RoundState.round (some s))
      = M.toHumanModel.cap M.toWorld.toEventGameForm (M.toWorld.weight δ)
          (M.toRoundForm.toProfile πr πh) (RoundMover.human h) (fun _ _ => 0) g
          (RoundState.round s) := by
  sorry

/-! ### The time refinement: inserting a copy -/

/-- **inserting copies keeps weak coverage**, with the transported robot policy.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `K`: the number of humans, the states, the robot's and the humans'
  actions, the goal labels and the scalars
* `[DecidableEq St]`, `[DecidableEq Ar]`, `[DecidableEq Ah]`: decidable equality of states and
  actions, which the interpreted signature needs
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: `K` is an ordered field
* `[DecidableEq K]`: decidable equality of the scalars, which the record `toHumanModel` needs
* `M`: the model of the Tick domain (as a type)
* `hM`: the laws of `M` (`M.WF`)
* `A`: the states to refine (a copy is inserted before each start state `s` with `A s`)
* `ar`: the robot's single action at an inserted round
* `ah`: each human's single action at an inserted round
* `πr`: the robot's policy, a finite law of its action at each state
* `hr`: `πr` is a policy on the robot's menu (`IsPolicy M.robotMenu πr`)
* `πh`: the policy of each human at each state of `M`, the humans' part of the profile
  `toProfile πr πh`; the capability does not read it: the humans are believed players and
  follow the record's laws (`HumanModel.aimed`, `EventGameForm.closeWith`)
* `πh'`: the policy of each human on the states `St × Bool` of the refined model
* `hw`: weak coverage of `M` under `πr` and `πh`: at every state of stage 0 (the start of a round)
  every human has a goal with a positive capability (weight 1, continuation 0)

The result is weak coverage of `M.insertCopy A ar ah` under the robot's policy `insertPolicy A πr
ar` (the single action `ar` at an inserted round) and `πh'`, at the states of stage 0. -/
theorem insertCopy_weak [Field K] [LinearOrder K] [IsStrictOrderedRing K] [DecidableEq K]
    (M : TickModel n St Ar Ah Γ K) (hM : M.WF) (A : St → Bool) (ar : Ar) (ah : Ah)
    {πr : St → FinDist K Ar} (hr : IsPolicy M.robotMenu πr) (πh : Fin n → St → FinDist K Ah)
    (πh' : Fin n → St × Bool → FinDist K Ah)
    (hw : WeakCoverage M.toWorld M.toHumanModel (M.toRoundForm.toProfile πr πh)
      ((List.finRange n).map RoundMover.human) fun x => x.stage == 0) :
    WeakCoverage (M.insertCopy A ar ah).toWorld (M.insertCopy A ar ah).toHumanModel
      ((M.insertCopy A ar ah).toRoundForm.toProfile (insertPolicy A πr ar) πh')
      ((List.finRange n).map RoundMover.human) fun x => x.stage == 0 := by
  sorry

/-- **(R0) at the level of capabilities, for formula (1) in time** (`notes/tick-domain.md`,
(M10)): with a weight under which no wait and the wait of duration 0 weigh 1, the capability of
every goal at the original and at the copy of a state equals the old capability at the state.
In a formula, with `C` and `C'` the capabilities (weight `toWorld.weight δ`, continuation 0) of `M`
under `πr`, `πh` and of the refined model under `insertPolicy A πr ar`, `πh'`: `C'_h^g((s, b)) =
C_h^g(s)` at the starts of rounds, for `b` false (the original) and true (the copy).

* `n`, `St`, `Ar`, `Ah`, `Γ`, `K`: the number of humans, the states, the robot's and the humans'
  actions, the goal labels and the scalars
* `[DecidableEq St]`, `[DecidableEq Ar]`, `[DecidableEq Ah]`: decidable equality of states and
  actions, which the interpreted signature needs
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: `K` is an ordered field
* `[DecidableEq K]`: decidable equality of the scalars, which the record `toHumanModel` needs
* `M`: the model of the Tick domain (as a type)
* `hM`: the laws of `M` (`M.WF`)
* `A`: the states to refine (a copy is inserted before each start state `s` with `A s`)
* `ar`: the robot's single action at an inserted round
* `ah`: each human's single action at an inserted round
* `πr`: the robot's policy, a finite law of its action at each state
* `hr`: `πr` is a policy on the robot's menu (`IsPolicy M.robotMenu πr`)
* `πh`: the policy of each human at each state of `M`, the humans' part of the profile
  `toProfile πr πh`; the capability does not read it: the humans are believed players and
  follow the record's laws (`HumanModel.aimed`, `EventGameForm.closeWith`)
* `πh'`: the policy of each human on the states `St × Bool` of the refined model
* `δ`: the discount weight of a law of waiting time; a move weighs `δ` of the law of its wait
  (`toWorld.weight δ`)
* `hδ`: no wait weighs 1, `δ WaitLaw.none = 1`
* `hδ0`: the wait of duration 0 weighs 1, `δ (WaitLaw.fixed 0) = 1`
* `h`: the human
* `g`: the goal label
* `s`: a state of `M`
* `b`: the copy flag (`false` the original of `s`, `true` its copy)

The result is that equation. -/
theorem insertCopy_cap [Field K] [LinearOrder K] [IsStrictOrderedRing K] [DecidableEq K]
    (M : TickModel n St Ar Ah Γ K) (hM : M.WF) (A : St → Bool) (ar : Ar) (ah : Ah)
    {πr : St → FinDist K Ar} (hr : IsPolicy M.robotMenu πr) (πh : Fin n → St → FinDist K Ah)
    (πh' : Fin n → St × Bool → FinDist K Ah) (δ : WaitLaw K → K) (hδ : δ WaitLaw.none = 1)
    (hδ0 : δ (WaitLaw.fixed 0) = 1) (h : Fin n) (g : Γ) (s : St) (b : Bool) :
    (M.insertCopy A ar ah).toHumanModel.cap (M.insertCopy A ar ah).toWorld.toEventGameForm
        ((M.insertCopy A ar ah).toWorld.weight δ)
        ((M.insertCopy A ar ah).toRoundForm.toProfile (insertPolicy A πr ar) πh')
        (RoundMover.human h) (fun _ _ => 0) g (RoundState.round (s, b))
      = M.toHumanModel.cap M.toWorld.toEventGameForm (M.toWorld.weight δ)
          (M.toRoundForm.toProfile πr πh) (RoundMover.human h) (fun _ _ => 0) g
          (RoundState.round s) := by
  sorry

end TickModel

end SafeAgents
