import SafeAgents.Power.Axioms.SemiMarkovReadings

/-!
# Level C: the next start state read at the end of the event

A second reading of the next start state on the Tick domain and on the timed part of the
SemiMarkov domain, beside `TickSit.nextLaw` and `TimedSit.nextLaw` (`DECISIONS.md`, wave 9).
These read a history whose event ends, by a sub-move, at a terminal state that is not a start
state as staying at the state where the event began; with that reading no capability object meets
(C1c), (C2a) and (C5a) (`not_axiomsC1cC2aC5aTick`, `not_axiomsC1cC2aC5aSM`,
`SafeAgents/Power/Axioms/LevelCDead.lean`). The second reading, `TickSit.nextLawEnd` and
`TimedSit.nextLawEnd`, takes the landing state of the first move that ends an event, and for a
history without such a move its last state (`EventGameForm.eventEnd`). The step readings of the
level C and the axioms that read them are restated with it, with the suffix `End`
(`TickGACStepEnd`, `AxiomC4aTickEnd`, `AxiomC4tEnd`, `AxiomC5aTickEnd`; `SMGACStepEnd`,
`AxiomC4aSMEnd`, `AxiomC4tSMEnd`, `AxiomC5aSMEnd`). The old readings stand beside the new ones
(ruling 109).  With the second reading (C1c), (C2a), (C3-t), (C4-t) and (C5a) are met together
(`exists_axiomsC1cC2aC3tC4tC5aEnd_Tick`, `exists_axiomsC1cC2aC3tC4tC5aEnd_SM`, in
`SafeAgents/Power/Axioms/LevelCEndSat.lean`).

Where every event ends at a start state (`TickSit.EndsAtStart`, `TimedSit.EndsAtStart`: every
charged history without a move that ends an event is empty) the two readings agree
(`TickSit.valueLaw_nextLawEnd`, `TimedSit.valueLaw_nextLawEnd`), and on a domain whose situations
all meet that clause so do the step readings (`tickGACStepEnd_iff`, `smGACStepEnd_iff`).
-/

namespace SafeAgents

namespace EventGameForm

variable {S : GameSig} {X K D : Type}

/-- **the state where the first event of a history ends**: the landing state of the first move
that ends an event; for a history without such a move, its last state (the terminal state where
the history ends; `x` if the history is empty).

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the waiting laws (implicit)
* `G`: the event game form
* `x`: the state the history starts from
* `hist`: the history

The result is that state. -/
def eventEnd (G : EventGameForm S X K D) (x : X) (hist : List (Move S X)) : X :=
  ((hist.find? fun m => G.wp m.e m.y).map Move.dst).getD (endState x hist)

end EventGameForm

/-- The images of a law under two maps that agree at its charged points have the same
denotation.

* `K`, `α`, `β`: the scalars, the points and the values (implicit)
* `[Semiring K]`: the scalars form a semiring
* `d`: the finite law
* `f`, `f'`: the two maps
* `h`: they agree at every point that `d` charges

The result is `(d.map f).toFinsupp = (d.map f').toFinsupp`. -/
theorem levelCEnd_toFinsupp_map_congr {K α β : Type} [Semiring K] (d : FinDist K α)
    (f f' : α → β) (h : ∀ a, d.Charges a → f a = f' a) :
    (d.map f).toFinsupp = (d.map f').toFinsupp := by
  rw [FinDist.toFinsupp, FinDist.toFinsupp, FinDist.expect_map, FinDist.expect_map]
  exact FinDist.expect_congr _ _ _ fun p hp hw => by rw [h p.1 ⟨p.2, hp, hw⟩]

namespace TickSit

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- **the law of the next start state, read at the end of the event**, from `x` when `h` pursues
`g`: the image of the law of the histories under `eventEnd`, the landing state of the first move
that ends an event, and for a history without one the terminal state where it ends.  Beside
`nextLaw`, which reads such a history as staying at `x`.

* `K`, `[Field K]`: the scalars, a field (implicit)
* `σ`: the situation
* `h`: the human
* `g`: the goal
* `x`: the start state

The result is a finite law on the states. -/
def nextLawEnd (σ : TickSit K) (h : σ.S.M) (g : σ.Γ) (x : σ.X) : FinDist K σ.X :=
  (σ.law h g x).map (σ.W.eventEnd x)

/-- **every event from `x` ends at a start state**, for `h` pursuing `g`: every charged history
from `x` without a move that ends an event is empty.

* `K`, `[Field K]`: the scalars, a field (implicit)
* `σ`: the situation
* `h`: the human
* `g`: the goal
* `x`: the state

The result is that proposition. -/
def EndsAtStart (σ : TickSit K) (h : σ.S.M) (g : σ.Γ) (x : σ.X) : Prop :=
  ∀ hist, (σ.law h g x).Charges hist → (∀ m ∈ hist, σ.W.wp m.e m.y = false) → hist = []

/-- **the domain clause "every event ends at a start state"** for a situation: `EndsAtStart` at
every start state, for every human and goal.

* `K`, `[Field K]`: the scalars, a field (implicit)
* `σ`: the situation

The result is that proposition. -/
def EventsEndAtStart (σ : TickSit K) : Prop :=
  ∀ h g x, σ.start x = true → σ.EndsAtStart h g x

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- **The two readings of the next start state agree where every event ends at a start state**.

* `K`, `[Field K]`: the scalars, a field (implicit)
* `σ`: the situation
* `h`: the human
* `g`: the goal
* `x`: the state
* `hE`: every event from `x` ends at a start state

The result is `(σ.nextLawEnd h g x).toFinsupp = (σ.nextLaw h g x).toFinsupp`. -/
theorem nextLawEnd_toFinsupp (σ : TickSit K) (h : σ.S.M) (g : σ.Γ) (x : σ.X)
    (hE : σ.EndsAtStart h g x) : (σ.nextLawEnd h g x).toFinsupp = (σ.nextLaw h g x).toFinsupp := by
  refine levelCEnd_toFinsupp_map_congr _ _ _ fun hist hc => ?_
  simp only [EventGameForm.eventEnd]
  cases hf : hist.find? (fun m => σ.W.wp m.e m.y) with
  | some m => rfl
  | none =>
    have h0 : hist = [] := hE hist hc fun m hm => by
      simpa using List.find?_eq_none.1 hf m hm
    subst h0
    rfl

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- **The two readings give the same law of a value where every event ends at a start state**.

* `K`, `[Field K]`: the scalars, a field (implicit)
* `σ`: the situation
* `h`: the human
* `g`: the goal
* `x`: the state
* `hE`: every event from `x` ends at a start state
* `v`: the value at each state

The result is `valueLaw (σ.nextLawEnd h g x) v = valueLaw (σ.nextLaw h g x) v`. -/
theorem valueLaw_nextLawEnd (σ : TickSit K) (h : σ.S.M) (g : σ.Γ) (x : σ.X)
    (hE : σ.EndsAtStart h g x) (v : σ.X → K) :
    valueLaw (σ.nextLawEnd h g x) v = valueLaw (σ.nextLaw h g x) v := by
  rw [valueLaw, valueLaw, FinDist.toFinsupp_map, FinDist.toFinsupp_map,
    nextLawEnd_toFinsupp σ h g x hE]

end TickSit

namespace TimedSit

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- **the law of the next start state, read at the end of the event**, from `x` when `h` pursues
`g`: the image of the law of the histories under `eventEnd`, the landing state of the first move
that ends an event, and for a history without one the terminal state where it ends.  Beside
`nextLaw`, which reads such a history as staying at `x`.

* `K`, `[Field K]`: the scalars, a field (implicit)
* `σ`: the timed situation
* `h`: the human
* `g`: the goal
* `x`: the start state

The result is a finite law on the states. -/
def nextLawEnd (σ : TimedSit K) (h : σ.S.M) (g : σ.Γ) (x : σ.X) : FinDist K σ.X :=
  (σ.law h g x).map (σ.W.eventEnd x)

/-- **every event from `x` ends at a start state**, for `h` pursuing `g`: every charged history
from `x` without a move that ends an event is empty.

* `K`, `[Field K]`: the scalars, a field (implicit)
* `σ`: the timed situation
* `h`: the human
* `g`: the goal
* `x`: the state

The result is that proposition. -/
def EndsAtStart (σ : TimedSit K) (h : σ.S.M) (g : σ.Γ) (x : σ.X) : Prop :=
  ∀ hist, (σ.law h g x).Charges hist → (∀ m ∈ hist, σ.W.wp m.e m.y = false) → hist = []

/-- **the domain clause "every event ends at a start state"** for a timed situation:
`EndsAtStart` at every start state, for every human and goal.

* `K`, `[Field K]`: the scalars, a field (implicit)
* `σ`: the timed situation

The result is that proposition. -/
def EventsEndAtStart (σ : TimedSit K) : Prop :=
  ∀ h g x, σ.start x = true → σ.EndsAtStart h g x

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- **The two readings of the next start state agree where every event ends at a start state**.

* `K`, `[Field K]`: the scalars, a field (implicit)
* `σ`: the timed situation
* `h`: the human
* `g`: the goal
* `x`: the state
* `hE`: every event from `x` ends at a start state

The result is `(σ.nextLawEnd h g x).toFinsupp = (σ.nextLaw h g x).toFinsupp`. -/
theorem nextLawEnd_toFinsupp (σ : TimedSit K) (h : σ.S.M) (g : σ.Γ) (x : σ.X)
    (hE : σ.EndsAtStart h g x) : (σ.nextLawEnd h g x).toFinsupp = (σ.nextLaw h g x).toFinsupp := by
  refine levelCEnd_toFinsupp_map_congr _ _ _ fun hist hc => ?_
  simp only [EventGameForm.eventEnd]
  cases hf : hist.find? (fun m => σ.W.wp m.e m.y) with
  | some m => rfl
  | none =>
    have h0 : hist = [] := hE hist hc fun m hm => by
      simpa using List.find?_eq_none.1 hf m hm
    subst h0
    rfl

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- **The two readings give the same law of a value where every event ends at a start state**.

* `K`, `[Field K]`: the scalars, a field (implicit)
* `σ`: the timed situation
* `h`: the human
* `g`: the goal
* `x`: the state
* `hE`: every event from `x` ends at a start state
* `v`: the value at each state

The result is `valueLaw (σ.nextLawEnd h g x) v = valueLaw (σ.nextLaw h g x) v`. -/
theorem valueLaw_nextLawEnd (σ : TimedSit K) (h : σ.S.M) (g : σ.Γ) (x : σ.X)
    (hE : σ.EndsAtStart h g x) (v : σ.X → K) :
    valueLaw (σ.nextLawEnd h g x) v = valueLaw (σ.nextLaw h g x) v := by
  rw [valueLaw, valueLaw, FinDist.toFinsupp_map, FinDist.toFinsupp_map,
    nextLawEnd_toFinsupp σ h g x hE]

end TimedSit

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-! ### The step readings and the axioms that read them, on the Tick domain -/

/-- **the recursion step of the capability for a duration, with the next start state read at
the end of the event**: as `TickGACStep`, with `nextLawEnd` in place of `nextLaw`.  In some
admissible situation, for a goal of a counted human, at a start state outside the goal that is
not terminal and whose event has the duration `d`, the law of the capability at the state where
the event ends is `ℓ` and the capability is `c`.

* `K`, `[Field K]`, `[LinearOrder K]`: the scalars, a field with a linear order (implicit)
* `C`: the capability object (level C)
* `d`: the duration of the event
* `ℓ`: the law of the capability at the state where the event ends, a finite measure on the
  scalars
* `c`: the capability at the state

The result is the proposition that some admissible situation realises `(d, ℓ, c)`. -/
def TickGACStepEnd (C : GACObject K) (d : ℤ) (ℓ : Meas K K) (c : K) : Prop :=
  ∃ (σ : TickSit K) (h : σ.S.M) (g : σ.Γ) (x : σ.X), σ.Adm ∧ σ.IsGoal h g ∧
    σ.start x = true ∧ σ.target h g x = false ∧ σ.W.isTerminal x = false ∧
    σ.EventDuration x d ∧ valueLaw (σ.nextLawEnd h g x) (σ.capv C h g) = ℓ ∧
    σ.capv C h g x = c

/-- **(C4a) on the Tick domain, read at the end of the event**: as `AxiomC4aTick`, on the steps
`TickGACStepEnd`: two realised steps with the same law `ℓ`, of durations `d` and `d'`, have the
same capability.

* `K`, `[Field K]`, `[LinearOrder K]`: the scalars, a field with a linear order (implicit)
* `C`: the capability object (level C) that the axiom constrains

The result is the proposition that `C` meets this reading of (C4a) on the Tick domain. -/
def AxiomC4aTickEnd (C : GACObject K) : Prop :=
  ∀ (d d' : ℤ) (ℓ : Meas K K) (c c' : K), TickGACStepEnd C d ℓ c → TickGACStepEnd C d' ℓ c' →
    c = c'

/-- **(C4-t), read at the end of the event**: as `AxiomC4t`, on the steps `TickGACStepEnd`: two
realised steps with the same duration `d` and law `ℓ` have the same capability.

* `K`, `[Field K]`, `[LinearOrder K]`: the scalars, a field with a linear order (implicit)
* `C`: the capability object (level C) that the axiom constrains

The result is the proposition that `C` meets this reading of (C4-t). -/
def AxiomC4tEnd (C : GACObject K) : Prop :=
  ∀ (d : ℤ) (ℓ : Meas K K) (c c' : K), TickGACStepEnd C d ℓ c → TickGACStepEnd C d ℓ c' →
    c = c'

/-- **(C5a) on the Tick domain, read at the end of the event**, for each duration: as
`AxiomC5aTick`, on the steps `TickGACStepEnd`: the dependence is strictly increasing (one shift
of mass upwards, `RaisesLaw`) and continuous for the Lévy distance (`NearLaw`), on the realised
steps of duration `d`.

* `K`, `[Field K]`, `[LinearOrder K]`: the scalars, a field with a linear order (implicit)
* `C`: the capability object (level C) that the axiom constrains

The result is the proposition that `C` meets this reading of (C5a) on the Tick domain. -/
def AxiomC5aTickEnd (C : GACObject K) : Prop :=
  ∀ d : ℤ,
    (∀ (ℓ ℓ' : Meas K K) (c c' : K), TickGACStepEnd C d ℓ c → TickGACStepEnd C d ℓ' c' →
      RaisesLaw ℓ ℓ' → c < c') ∧
    (∀ (ℓ : Meas K K) (c : K), TickGACStepEnd C d ℓ c → ∀ ε : K, 0 < ε → ∃ δ : K, 0 < δ ∧
      ∀ (ℓ' : Meas K K) (c' : K), TickGACStepEnd C d ℓ' c' → NearLaw δ ℓ ℓ' → |c' - c| < ε)

omit [IsStrictOrderedRing K] in
/-- **On a domain where every event ends at a start state the two step readings agree**: if
every admissible situation meets `TickSit.EventsEndAtStart`, the steps `TickGACStepEnd` are the
steps `TickGACStep`.

* `K`, `[Field K]`, `[LinearOrder K]`: the scalars, a field with a linear order (implicit)
* `C`: the capability object (level C)
* `d`: the duration
* `ℓ`: the law of the next capability
* `c`: the capability
* `hD`: every admissible situation meets the clause

The result is `TickGACStepEnd C d ℓ c ↔ TickGACStep C d ℓ c`. -/
theorem tickGACStepEnd_iff (C : GACObject K) (d : ℤ) (ℓ : Meas K K) (c : K)
    (hD : ∀ σ : TickSit K, σ.Adm → σ.EventsEndAtStart) :
    TickGACStepEnd C d ℓ c ↔ TickGACStep C d ℓ c := by
  constructor
  · rintro ⟨σ, h, g, x, hA, hG, hs, ht, hte, hd, hl, hc⟩
    exact ⟨σ, h, g, x, hA, hG, hs, ht, hte, hd,
      (σ.valueLaw_nextLawEnd h g x (hD σ hA h g x hs) _).symm.trans hl, hc⟩
  · rintro ⟨σ, h, g, x, hA, hG, hs, ht, hte, hd, hl, hc⟩
    exact ⟨σ, h, g, x, hA, hG, hs, ht, hte, hd,
      (σ.valueLaw_nextLawEnd h g x (hD σ hA h g x hs) _).trans hl, hc⟩

/-! ### The step readings and the axioms that read them, on the timed part -/

/-- **the recursion step of the capability for a duration `d`, with the next start state read
at the end of the event**: as `SMGACStep`, with `nextLawEnd` in place of `nextLaw`.  In some
admissible timed situation, for a goal of a counted human, at a start state outside the goal that
is not terminal and whose event has the duration `d`, the law of the capability at the state where
the event ends is `ℓ` and the capability is `c`.

* `K`, `[Field K]`, `[LinearOrder K]`: the scalars, a field with a linear order (implicit)
* `C`: the capability object (level C)
* `d`: the duration of the event, a scalar
* `ℓ`: the law of the capability at the state where the event ends, a finite measure on the
  scalars
* `c`: the capability at the state

The result is the proposition that some admissible timed situation realises `(d, ℓ, c)`. -/
def SMGACStepEnd (C : GACObject K) (d : K) (ℓ : Meas K K) (c : K) : Prop :=
  ∃ (σ : TimedSit K) (h : σ.S.M) (g : σ.Γ) (x : σ.X), σ.Adm ∧ σ.IsGoal h g ∧
    σ.start x = true ∧ σ.target h g x = false ∧ σ.W.isTerminal x = false ∧
    σ.EventDuration x d ∧ valueLaw (σ.nextLawEnd h g x) (σ.capv C h g) = ℓ ∧
    σ.capv C h g x = c

/-- **(C4a) on the timed part, read at the end of the event**: as `AxiomC4aSM`, on the steps
`SMGACStepEnd`: two realised steps with the same law `ℓ`, of durations `d` and `d'`, have the same
capability.

* `K`, `[Field K]`, `[LinearOrder K]`: the scalars, a field with a linear order (implicit)
* `C`: the capability object (level C) that the axiom constrains

The result is the proposition that `C` meets this reading of (C4a) on the timed part. -/
def AxiomC4aSMEnd (C : GACObject K) : Prop :=
  ∀ (d d' : K) (ℓ : Meas K K) (c c' : K), SMGACStepEnd C d ℓ c → SMGACStepEnd C d' ℓ c' →
    c = c'

/-- **(C4-t) on the timed part, read at the end of the event**: as `AxiomC4tSM`, on the steps
`SMGACStepEnd`: two realised steps with the same duration `d` and law `ℓ` have the same
capability.

* `K`, `[Field K]`, `[LinearOrder K]`: the scalars, a field with a linear order (implicit)
* `C`: the capability object (level C) that the axiom constrains

The result is the proposition that `C` meets this reading of (C4-t) on the timed part. -/
def AxiomC4tSMEnd (C : GACObject K) : Prop :=
  ∀ (d : K) (ℓ : Meas K K) (c c' : K), SMGACStepEnd C d ℓ c → SMGACStepEnd C d ℓ c' → c = c'

/-- **(C5a) on the timed part, read at the end of the event**, for each duration: as
`AxiomC5aSM`, on the steps `SMGACStepEnd`: strictly increasing for one shift of mass upwards
(`RaisesLaw`), continuous for the Lévy distance (`NearLaw`), on the realised steps of duration
`d`.

* `K`, `[Field K]`, `[LinearOrder K]`: the scalars, a field with a linear order (implicit)
* `C`: the capability object (level C) that the axiom constrains

The result is the proposition that `C` meets this reading of (C5a) on the timed part. -/
def AxiomC5aSMEnd (C : GACObject K) : Prop :=
  ∀ d : K,
    (∀ (ℓ ℓ' : Meas K K) (c c' : K), SMGACStepEnd C d ℓ c → SMGACStepEnd C d ℓ' c' →
      RaisesLaw ℓ ℓ' → c < c') ∧
    (∀ (ℓ : Meas K K) (c : K), SMGACStepEnd C d ℓ c → ∀ ε : K, 0 < ε → ∃ δ : K, 0 < δ ∧
      ∀ (ℓ' : Meas K K) (c' : K), SMGACStepEnd C d ℓ' c' → NearLaw δ ℓ ℓ' → |c' - c| < ε)

omit [IsStrictOrderedRing K] in
/-- **On a domain where every event ends at a start state the two step readings agree**, on the
timed part: if every admissible timed situation meets `TimedSit.EventsEndAtStart`, the steps
`SMGACStepEnd` are the steps `SMGACStep`.

* `K`, `[Field K]`, `[LinearOrder K]`: the scalars, a field with a linear order (implicit)
* `C`: the capability object (level C)
* `d`: the duration
* `ℓ`: the law of the next capability
* `c`: the capability
* `hD`: every admissible timed situation meets the clause

The result is `SMGACStepEnd C d ℓ c ↔ SMGACStep C d ℓ c`. -/
theorem smGACStepEnd_iff (C : GACObject K) (d : K) (ℓ : Meas K K) (c : K)
    (hD : ∀ σ : TimedSit K, σ.Adm → σ.EventsEndAtStart) :
    SMGACStepEnd C d ℓ c ↔ SMGACStep C d ℓ c := by
  constructor
  · rintro ⟨σ, h, g, x, hA, hG, hs, ht, hte, hd, hl, hc⟩
    exact ⟨σ, h, g, x, hA, hG, hs, ht, hte, hd,
      (σ.valueLaw_nextLawEnd h g x (hD σ hA h g x hs) _).symm.trans hl, hc⟩
  · rintro ⟨σ, h, g, x, hA, hG, hs, ht, hte, hd, hl, hc⟩
    exact ⟨σ, h, g, x, hA, hG, hs, ht, hte, hd,
      (σ.valueLaw_nextLawEnd h g x (hD σ hA h g x hs) _).trans hl, hc⟩

end SafeAgents
