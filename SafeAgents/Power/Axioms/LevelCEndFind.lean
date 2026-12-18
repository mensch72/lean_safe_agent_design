import SafeAgents.Power.Axioms.LevelCEnd
import SafeAgents.Power.Axioms.TickFindingsC

/-!
# Level C read at the end of the event: (C4a) conflicts with (C3-t)

With the next start state read at the end of the event (`TickSit.nextLawEnd`,
`TimedSit.nextLawEnd`, `SafeAgents/Power/Axioms/LevelCEnd.lean`), (C4a) read on the steps
`TickGACStepEnd` (`AxiomC4aTickEnd`) still conflicts with (C3-t) (`AxiomC3t`): `findingC4aC3tEnd`
proves the claim `FindingC4aC3tEnd`, (M3) read at the end of the event; the same on the timed part
of the SemiMarkov domain (`findingC4aC3tSMEnd`, `FindingC4aC3tSMEnd`).  The two claims were stated
in `Trial/Power/LevelCEnd.lean` (wave 9) and moved here with their statements unchanged.

The counter-situation is that of (M3) for the first reading (`FindingC4aC3t`,
`SafeAgents/Power/Axioms/TickFindingsC.lean`), `domQBTimeC.sit`, over any ordered field, with two
durations: the start state `a0` (time 0) has a sure event of duration 0 into the state `b` (time
0), the start state `a1` (time `-1`) a sure event of duration 1 into `b`; `b` is terminal and the
goal `toB` is `{b}`.  Both events end at a start state (`LevelCEndFind.sit_eventsEndAtStart`), where
the two readings of the next start state agree (`TickSit.valueLaw_nextLawEnd`).  The steps at `a0`
and at `a1` read at the end of the event have the same law of the next capability (that of `b`) and
the durations 0 and 1, so (C4a) read so gives them one value; (C3-t) asks 1 at `a0`, where the goal
is attained now (the hitting time is 0), and below 1 at `a1`, where it is not (the hitting time is
1).  The same in the timed reading `domQBTimeC.timed`.  The situation lies in the Tick domain
(`LevelCEndFind.sit_adm`, from the timed reading, `domQBTimeC.timed_adm`).
-/

namespace SafeAgents

namespace LevelCEndFind

open domQBTimeC

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- **The moves of the counter-situation**: the event at `a0` into `b` and that at `a1`.

* `K`, `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars, an ordered field
  (implicit)
* `m`: the move

The result is that `m` is a move of `world K` exactly if it is one of the two. -/
private theorem isMove_iff (m : Move sig St) : (world K).IsMove m ↔
    (m = ⟨St.a0, (), St.a0, (), St.b⟩ ∨ m = ⟨St.a1, (), St.a1, (), St.b⟩) := by
  obtain ⟨src, e, y', a, dst⟩ := m
  cases a
  cases e
  cases src <;> cases y' <;> cases dst <;>
    simp [EventGameForm.IsMove, world, FinDist.Charges, FinDist.pure, FinDist.zero,
      EventGameForm.menuAt, sig]

/-- **The events that start in the counter-situation**.

* `K`, `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars, an ordered field
  (implicit)
* `s`: the state
* `p`: the event type and the state at its start

The result is that the law of the events at `s` charges `p` exactly if `s` is `a0` or `a1` and
`p` is the event at `s`. -/
private theorem pre_charges_iff (s : St) (p : Unit × St) : ((world K).pre s).Charges p ↔
    (s = St.a0 ∧ p = ((), St.a0)) ∨ (s = St.a1 ∧ p = ((), St.a1)) := by
  obtain ⟨e, y'⟩ := p
  cases e
  cases s <;> cases y' <;> simp [world, FinDist.Charges, FinDist.zero]

/-- **The counter-situation is admissible**: it lies in the Tick domain.  The clauses of the
SemiMarkov domain and the timed clauses are those of the timed reading (`domQBTimeC.timed_adm`);
the weights are 1, and the moves wait 0 or 1 units of time.

* `K`, `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars, an ordered field
  (implicit)

The result is that `domQBTimeC.sit K` is admissible. -/
theorem sit_adm : (sit K).Adm := by
  obtain ⟨⟨hSM, hP, hW⟩, ⟨hT, hE⟩⟩ := timed_adm (K := K)
  refine ⟨?_, hP, hW⟩
  exact
    { gameWF := hSM.gameWF
      dataWF := hSM.dataWF
      flat := hSM.flat
      unitWeights := fun _ _ _ => rfl
      robot := hSM.robot
      relevant_eq := hSM.relevant_eq
      listed := hSM.listed
      reach := hSM.reach
      starts := hSM.starts
      time := hT
      unit := fun m hm _ => by rcases (isMove_iff m).1 hm with rfl | rfl <;> simp [sit, clock]
      sub := hSM.sub
      events := hE }

/-- **The goal `toB` is a goal of the counted human**.

* `K`, `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars, an ordered field
  (implicit)

The result is that `toB` is a goal of `human` in `sit K`. -/
private theorem isGoal : (sit K).IsGoal Mv.human Gl.toB :=
  ⟨List.mem_singleton.2 rfl, by simp [sit, record, GoalSet.listed]⟩

/-- **The law of the histories from `a0`**: the one move into `b`, surely.

* `K`, `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars, an ordered field
  (implicit)
* `h`: the human
* `g`: the goal

The result is that the law of the histories from `a0` is the move from `a0` into `b` with the
weight `1 * (1 * 1) * 1`. -/
private theorem law_a0 (h : Mv) (g : Gl) :
    (sit K).law h g St.a0 = ⟨[([⟨St.a0, (), St.a0, (), St.b⟩], 1 * (1 * 1) * 1)]⟩ := by
  simp only [TickSit.law, sit, EventGameForm.pathLawFrom, world,
    EventGameForm.pathLaw, EventGameForm.moveLaw, EventGameForm.isTerminal]
  rfl

/-- **The law of the histories from `a1`**: the one move into `b`, surely.

* `K`, `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars, an ordered field
  (implicit)
* `h`: the human
* `g`: the goal

The result is that the law of the histories from `a1` is the move from `a1` into `b` with the
weight `1 * (1 * 1) * 1`. -/
private theorem law_a1 (h : Mv) (g : Gl) :
    (sit K).law h g St.a1 = ⟨[([⟨St.a1, (), St.a1, (), St.b⟩], 1 * (1 * 1) * 1)]⟩ := by
  simp only [TickSit.law, sit, EventGameForm.pathLawFrom, world,
    EventGameForm.pathLaw, EventGameForm.moveLaw, EventGameForm.isTerminal]
  rfl

/-- **The law of the histories from `b`**: the empty history, surely.

* `K`, `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars, an ordered field
  (implicit)
* `h`: the human
* `g`: the goal

The result is that the law of the histories from `b` is the point mass at the empty history. -/
private theorem law_b (h : Mv) (g : Gl) : (sit K).law h g St.b = FinDist.pure [] := by
  simp only [TickSit.law, sit, EventGameForm.pathLawFrom, world, EventGameForm.pathLaw]

/-- **Every event of the counter-situation ends at a start state**: the domain clause
`TickSit.EventsEndAtStart`, under which the two readings of the next start state agree.

* `K`, `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars, an ordered field
  (implicit)

The result is `(sit K).EventsEndAtStart`. -/
theorem sit_eventsEndAtStart : (sit K).EventsEndAtStart := by
  intro (h : Mv) (g : Gl) (x : St) _ (hist : List (Move sig St)) hc hw
  have hwp : ∀ m : Move sig St, (sit K).W.wp m.e m.y = true := fun _ => rfl
  cases x with
  | a0 =>
    have hc' : ((sit K).law h g St.a0).Charges hist := hc
    rw [law_a0] at hc'
    obtain ⟨w, hw', -⟩ := hc'
    simp at hw'
    rw [(Prod.mk.inj hw').1] at hw
    exact absurd ((hwp _).symm.trans (hw _ (List.mem_singleton.2 rfl))) (by decide)
  | a1 =>
    have hc' : ((sit K).law h g St.a1).Charges hist := hc
    rw [law_a1] at hc'
    obtain ⟨w, hw', -⟩ := hc'
    simp at hw'
    rw [(Prod.mk.inj hw').1] at hw
    exact absurd ((hwp _).symm.trans (hw _ (List.mem_singleton.2 rfl))) (by decide)
  | b =>
    have hc' : ((sit K).law h g St.b).Charges hist := hc
    rw [law_b] at hc'
    obtain ⟨w, hw', -⟩ := hc'
    simp [FinDist.pure] at hw'
    exact (Prod.mk.inj hw').1

/-- **The hitting time of `toB` from `a0` is 0**.

* `K`, `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars, an ordered field
  (implicit)

The result is that the law of the hitting time from `a0` is 0 with the weight `1 * (1 * 1) * 1`.
-/
private theorem hitTimeLaw_a0 :
    (sit K).hitTimeLaw Mv.human Gl.toB St.a0 = ⟨[(some 0, 1 * (1 * 1) * 1)]⟩ := by
  simp only [TickSit.hitTimeLaw, law_a0, FinDist.map]
  rfl

/-- **The hitting time of `toB` from `a1` is 1**.

* `K`, `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars, an ordered field
  (implicit)

The result is that the law of the hitting time from `a1` is 1 with the weight `1 * (1 * 1) * 1`.
-/
private theorem hitTimeLaw_a1 :
    (sit K).hitTimeLaw Mv.human Gl.toB St.a1 = ⟨[(some 1, 1 * (1 * 1) * 1)]⟩ := by
  simp only [TickSit.hitTimeLaw, law_a1, FinDist.map]
  rfl

/-- **The goal `toB` is attained now at `a0`**.

* `K`, `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars, an ordered field
  (implicit)

The result is that `toB` is attained now at `a0` in `sit K`. -/
private theorem attained_a0 : (sit K).AttainedNow Mv.human Gl.toB St.a0 := by
  intro o ho
  rw [hitTimeLaw_a0] at ho
  obtain ⟨w, hw, -⟩ := ho
  simp at hw
  exact hw.1

/-- **The goal `toB` is not attained now at `a1`**.

* `K`, `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars, an ordered field
  (implicit)

The result is that `toB` is not attained now at `a1` in `sit K`. -/
private theorem not_attained_a1 : ¬ (sit K).AttainedNow Mv.human Gl.toB St.a1 := by
  intro h
  have := h (some 1) (by rw [hitTimeLaw_a1]; exact ⟨_, List.mem_singleton.2 rfl, by norm_num⟩)
  simp at this

/-- **`a1` and `a0` have the same law of the next value, read at the end of the event**: both
events end at `b`.

* `K`, `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars, an ordered field
  (implicit)
* `v`: the values of the states

The result is that the laws of `v` at the state where the event ends, from `a1` and from `a0`,
are equal. -/
private theorem nextLawEnd_eq (v : St → K) :
    valueLaw ((sit K).nextLawEnd Mv.human Gl.toB St.a1) v =
      valueLaw ((sit K).nextLawEnd Mv.human Gl.toB St.a0) v := by
  simp only [TickSit.nextLawEnd, law_a0, law_a1, FinDist.map]
  rfl

/-- **The events of the counter-situation take `τ − t`**: 0 at `a0`, 1 at `a1`.

* `K`, `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars, an ordered field
  (implicit)
* `s`: the state

The result is that every event at `s` has the duration `τ s − t s`. -/
private theorem evDur (s : St) : (sit K).EventDuration s ((sit K).τ s - (sit K).t s) := by
  intro p hp
  rcases (pre_charges_iff s p).1 hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl

/-- **The law of the histories of the timed reading is that of `sit`**.

* `K`, `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars, an ordered field
  (implicit)
* `h`: the human
* `g`: the goal
* `x`: the state

The result is that the laws of the histories from `x` in `timed K` and in `sit K` are equal. -/
private theorem timed_law (h : Mv) (g : Gl) (x : St) :
    (timed K).law h g x = (sit K).law h g x := rfl

/-- **Every event of the timed reading ends at a start state**: `TimedSit.EventsEndAtStart`.

* `K`, `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars, an ordered field
  (implicit)

The result is `(timed K).EventsEndAtStart`. -/
theorem timed_eventsEndAtStart : (timed K).EventsEndAtStart := by
  intro h g x hx hist hc hw
  exact sit_eventsEndAtStart (K := K) h g x hx hist hc hw

/-- **The hitting time of `toB` from `a0` in the timed reading is 0**.

* `K`, `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars, an ordered field
  (implicit)

The result is that the law of the hitting time from `a0` is `0 − 0` with the weight
`1 * (1 * 1) * 1`. -/
private theorem timed_hitTimeLaw_a0 : (timed K).hitTimeLaw Mv.human Gl.toB St.a0 =
    ⟨[(some ((0 : ℤ) - (0 : ℤ) : K), 1 * (1 * 1) * 1)]⟩ := by
  simp only [TimedSit.hitTimeLaw, timed_law, law_a0, FinDist.map]
  rfl

/-- **The hitting time of `toB` from `a1` in the timed reading is 1**.

* `K`, `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars, an ordered field
  (implicit)

The result is that the law of the hitting time from `a1` is `0 − (−1)` with the weight
`1 * (1 * 1) * 1`. -/
private theorem timed_hitTimeLaw_a1 : (timed K).hitTimeLaw Mv.human Gl.toB St.a1 =
    ⟨[(some ((0 : ℤ) - (-1 : ℤ) : K), 1 * (1 * 1) * 1)]⟩ := by
  simp only [TimedSit.hitTimeLaw, timed_law, law_a1, FinDist.map]
  rfl

/-- **The goal `toB` is attained now at `a0` in the timed reading**.

* `K`, `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars, an ordered field
  (implicit)

The result is that `toB` is attained now at `a0` in `timed K`. -/
private theorem timed_attained_a0 : (timed K).AttainedNow Mv.human Gl.toB St.a0 := by
  intro o ho
  rw [timed_hitTimeLaw_a0] at ho
  obtain ⟨w, hw, -⟩ := ho
  simp at hw
  simp [hw.1]

/-- **The goal `toB` is not attained now at `a1` in the timed reading**.

* `K`, `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars, an ordered field
  (implicit)

The result is that `toB` is not attained now at `a1` in `timed K`. -/
private theorem timed_not_attained_a1 : ¬ (timed K).AttainedNow Mv.human Gl.toB St.a1 := by
  intro h
  have := h _ (by rw [timed_hitTimeLaw_a1]; exact ⟨_, List.mem_singleton.2 rfl, by norm_num⟩)
  simp at this

/-- **`a1` and `a0` have the same law of the next value in the timed reading, read at the end of
the event**.

* `K`, `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars, an ordered field
  (implicit)
* `v`: the values of the states

The result is that the laws of `v` at the state where the event ends, from `a1` and from `a0`,
are equal. -/
private theorem timed_nextLawEnd_eq (v : St → K) :
    valueLaw ((timed K).nextLawEnd Mv.human Gl.toB St.a1) v =
      valueLaw ((timed K).nextLawEnd Mv.human Gl.toB St.a0) v := by
  simp only [TimedSit.nextLawEnd, timed_law, law_a0, law_a1, FinDist.map]
  rfl

/-- **The events of the timed reading take `τ − t`**.

* `K`, `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars, an ordered field
  (implicit)
* `s`: the state

The result is that every event at `s` has the duration `τ s − t s` in `timed K`. -/
private theorem timed_evDur (s : St) :
    (timed K).EventDuration s ((timed K).τ s - (timed K).t s) := by
  intro p hp
  rcases (pre_charges_iff s p).1 hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl

/-- **The steps at `a0` and at `a1`, of the durations 0 and 1, read at the end of the event on
the Tick domain**.

* `K`, `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars, an ordered field
  (implicit)
* `C`: the capability object

The result is that the capabilities at `a0` and at `a1` are steps `TickGACStepEnd` of `C` of the
durations 0 and 1 with the law of the next capability from `a0`. -/
private theorem tickStepsEnd (C : GACObject K) :
    TickGACStepEnd C 0 (valueLaw ((sit K).nextLawEnd Mv.human Gl.toB St.a0)
      ((sit K).capv C Mv.human Gl.toB)) ((sit K).capv C Mv.human Gl.toB St.a0) ∧
    TickGACStepEnd C 1 (valueLaw ((sit K).nextLawEnd Mv.human Gl.toB St.a0)
      ((sit K).capv C Mv.human Gl.toB)) ((sit K).capv C Mv.human Gl.toB St.a1) :=
  ⟨⟨sit K, Mv.human, Gl.toB, St.a0, sit_adm, isGoal, rfl, rfl, rfl, evDur St.a0, rfl, rfl⟩,
    ⟨sit K, Mv.human, Gl.toB, St.a1, sit_adm, isGoal, rfl, rfl, rfl, evDur St.a1,
      nextLawEnd_eq _, rfl⟩⟩

/-- **The steps at `a0` and at `a1` read at the end of the event on the timed part**.

* `K`, `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars, an ordered field
  (implicit)
* `C`: the capability object

The result is that the capabilities at `a0` and at `a1` in `timed K` are steps `SMGACStepEnd` of
`C` of the durations `τ − t` with the law of the next capability from `a0`. -/
private theorem timedStepsEnd (C : GACObject K) :
    SMGACStepEnd C ((timed K).τ St.a0 - (timed K).t St.a0)
      (valueLaw ((timed K).nextLawEnd Mv.human Gl.toB St.a0) ((timed K).capv C Mv.human Gl.toB))
      ((timed K).capv C Mv.human Gl.toB St.a0) ∧
    SMGACStepEnd C ((timed K).τ St.a1 - (timed K).t St.a1)
      (valueLaw ((timed K).nextLawEnd Mv.human Gl.toB St.a0) ((timed K).capv C Mv.human Gl.toB))
      ((timed K).capv C Mv.human Gl.toB St.a1) :=
  ⟨⟨timed K, Mv.human, Gl.toB, St.a0, timed_adm, isGoal, rfl, rfl, rfl, timed_evDur St.a0, rfl,
      rfl⟩,
    ⟨timed K, Mv.human, Gl.toB, St.a1, timed_adm, isGoal, rfl, rfl, rfl, timed_evDur St.a1,
      timed_nextLawEnd_eq _, rfl⟩⟩

/-- **The capability at `a0` is 1 and that at `a1` below 1 under (C3-t)**, on the Tick domain.

* `K`, `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars, an ordered field
  (implicit)
* `C`: the capability object
* `h3`: `C` meets (C3-t) (`AxiomC3t`)

The result is `C(a0) = 1` and `C(a1) < 1` for the goal `toB` in `sit K`. -/
private theorem c3t_values {C : GACObject K} (h3 : AxiomC3t C) :
    (sit K).capv C Mv.human Gl.toB St.a0 = 1 ∧ (sit K).capv C Mv.human Gl.toB St.a1 < 1 :=
  ⟨(h3 (sit K) Mv.human Gl.toB St.a0 sit_adm isGoal rfl).1 attained_a0,
    (h3 (sit K) Mv.human Gl.toB St.a1 sit_adm isGoal rfl).2 not_attained_a1⟩

/-- **The capability at `a0` is 1 and that at `a1` below 1 under (C3-t)**, on the timed part.

* `K`, `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars, an ordered field
  (implicit)
* `C`: the capability object
* `h3`: `C` meets (C3-t) on the timed part (`AxiomC3tSM`)

The result is `C(a0) = 1` and `C(a1) < 1` for the goal `toB` in `timed K`. -/
private theorem c3tSM_values {C : GACObject K} (h3 : AxiomC3tSM C) :
    (timed K).capv C Mv.human Gl.toB St.a0 = 1 ∧ (timed K).capv C Mv.human Gl.toB St.a1 < 1 :=
  ⟨(h3 (timed K) Mv.human Gl.toB St.a0 timed_adm isGoal rfl).1 timed_attained_a0,
    (h3 (timed K) Mv.human Gl.toB St.a1 timed_adm isGoal rfl).2 timed_not_attained_a1⟩

end LevelCEndFind

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- **(M3) with the steps read at the end of the event**: (C4a) read on the steps
`TickGACStepEnd` (`AxiomC4aTickEnd`) conflicts with (C3-t), as `FindingC4aC3t` states for
`AxiomC4aTick`.  Status [proved: `findingC4aC3tEnd`].  By hand, the argument of `FindingC4aC3t`: a
state with a sure event of duration 0 and a state with a sure event of duration 1 to the same state
of capability 1 have the same law of the next capability; both events end at a start state, where
the two readings agree (`TickSit.valueLaw_nextLawEnd`).

* `K`, `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars, an ordered field
  (implicit)

The claim is that every capability object `C` over `K` that meets `AxiomC4aTickEnd` fails
(C3-t) (`AxiomC3t`). -/
def FindingC4aC3tEnd : Prop :=
  ∀ C : GACObject K, AxiomC4aTickEnd C → ¬ AxiomC3t C

/-- **(M3) on the timed part with the steps read at the end of the event**: (C4a) read on the
steps `SMGACStepEnd` (`AxiomC4aSMEnd`) conflicts with (C3-t), as `FindingC4aC3tSM` states for
`AxiomC4aSM`.  Status [proved: `findingC4aC3tSMEnd`].  By hand, the argument of `FindingC4aC3t`,
with the durations 0 and 1; both events end at a start state, where the two readings agree
(`TimedSit.valueLaw_nextLawEnd`).

* `K`, `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars, an ordered field
  (implicit)

The claim is that every capability object `C` over `K` that meets `AxiomC4aSMEnd` fails (C3-t)
(`AxiomC3tSM`). -/
def FindingC4aC3tSMEnd : Prop :=
  ∀ C : GACObject K, AxiomC4aSMEnd C → ¬ AxiomC3tSM C

open LevelCEndFind in
/-- **(M3) read at the end of the event holds on the Tick domain** [proved]: in the
counter-situation `domQBTimeC.sit` the steps at `a0` and at `a1`, of the durations 0 and 1,
have the same law of the next capability (`TickGACStepEnd`), so (C4a) read at the end of the
event gives them one capability, which (C3-t) asks to be 1 at `a0` and below 1 at `a1`.

* `K`, `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars, an ordered field
  (implicit)

The result is the claim `FindingC4aC3tEnd` over `K`. -/
theorem findingC4aC3tEnd : FindingC4aC3tEnd (K := K) := by
  intro C h4 h3
  have e := h4 _ _ _ _ _ (tickStepsEnd C).1 (tickStepsEnd C).2
  obtain ⟨c0, c1⟩ := c3t_values h3
  rw [← e, c0] at c1
  exact lt_irrefl _ c1

open LevelCEndFind in
/-- **(M3) read at the end of the event holds on the timed part** [proved]: as
`findingC4aC3tEnd`, in the timed reading `domQBTimeC.timed` of the counter-situation.

* `K`, `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars, an ordered field
  (implicit)

The result is the claim `FindingC4aC3tSMEnd` over `K`. -/
theorem findingC4aC3tSMEnd : FindingC4aC3tSMEnd (K := K) := by
  intro C h4 h3
  have e := h4 _ _ _ _ _ (timedStepsEnd C).1 (timedStepsEnd C).2
  obtain ⟨c0, c1⟩ := c3tSM_values h3
  rw [← e, c0] at c1
  exact lt_irrefl _ c1

end SafeAgents
