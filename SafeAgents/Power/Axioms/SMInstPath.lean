import SafeAgents.Power.Axioms.SMInstStep
import SafeAgents.Power.Axioms.SMFirstTEv
import SafeAgents.Power.Axioms.SMEvChainPlay

/-!
# The instant path of a play and the step path of its event pairs

`notes/phase-a-g-semimarkov.md`, Section 3.6. On a play whose state is constant between events
the path of P that the splits expose (`InstPath`) should be the step path of its event pairs
(`stepPath`). This file makes that exact.

* **What the instant path asks** (`TimedSit.instPath_stepPath_iff`): for an admissible situation
  and a play with the event pairs `qs ++ [(y, 1)]`, the instant path is the step path
  `stepPath qs y` if and only if
  - every age before the end is exposed by some split (`TimedSit.StepExposed`),
  - every split shows, at each age, P at the last start state of the play at or before that
    age (`TimedSit.StepConstant`, the state constant between events), and
  - P at the end state of the play is `y`, the value at its last start state.
  The end state of a play can lie inside its last event, at the time of the last start state
  (`TimedSit.time_endState`), and need not be a start state.
* **The claim of the note** (`SMInstPathStepClaim`, with the constancy only): false
  (`not_smInstPathStepClaim`). The chain `SMEvChain.sit` of length 0 ends its play at `z`, which
  is not a start state, and an aggregate that tells the terminal states apart has 0 at `x 0` and
  1 at `z`.
* **With the end state** (`SMInstPathStepEndClaim`): equivalent to the exposure of every age of
  every play of an admissible situation by some split (`SMSplitExposure`,
  `smInstPathStepEndClaim_iff`), which needs a construction of splits of waits; open, so both
  claims and the equivalence are in `Trial/Power/SMInstClaims.lean`.
* **With the end state and the exposure** (`SMInstPathStepExposed`): proved
  (`smInstPathStepExposed`).

An instant path is unique (`TimedSit.instPath_unique`).
-/

namespace SafeAgents

open Set

/-! ### Lists -/

/-- **A list with an element of a property has a last such element**: `l = a ++ w :: b` with
`Q w` and no element of `b` in `Q`.

* `α`: the elements (implicit)
* `Q`: the property
* `l`: the list
* `h`: some element of `l` has the property

The result is that decomposition. -/
theorem exists_last_decomp {α : Type} (Q : α → Prop) :
    ∀ l : List α, (∃ z ∈ l, Q z) → ∃ (a b : List α) (w : α), l = a ++ w :: b ∧ Q w ∧
      ∀ z ∈ b, ¬ Q z
  | [], h => by simp at h
  | v :: l, h => by
    classical
    by_cases hl : ∃ z ∈ l, Q z
    · obtain ⟨a, b, w, rfl, hw, hb⟩ := exists_last_decomp Q l hl
      exact ⟨v :: a, b, w, rfl, hw, hb⟩
    · obtain ⟨z, hz, hq⟩ := h
      rcases List.mem_cons.1 hz with rfl | hz
      · exact ⟨[], l, z, rfl, hq, fun z' hz' hq' => hl ⟨z', hz', hq'⟩⟩
      · exact (hl ⟨z, hz, hq⟩).elim

/-- **Along a list whose times do not fall, the head has the least time.**

* `X`: the states (implicit)
* `t`: the times (implicit)
* `v`: the head
* `l`: the rest
* `h`: the times do not fall along `v :: l`

The result is `t v ≤ t w` for every `w` of `v :: l`. -/
theorem evTimeMono_head_le {X : Type} {t : X → ℝ} :
    ∀ (v : X) (l : List X), EvTimeMono t (v :: l) → ∀ w ∈ v :: l, t v ≤ t w
  | v, [], _, w, hw => by rw [List.mem_singleton.1 hw]
  | v, v' :: l, h, w, hw => by
    rcases List.mem_cons.1 hw with rfl | hw
    · exact le_rfl
    · exact h.1.trans (evTimeMono_head_le v' l h.2 w hw)

/-- **The event pairs of a list with a last element `w`** end with `(f w, 1)`.

* `X`: the states (implicit)
* `f`, `t`: the values and the times
* `a`: the list before `w`
* `w`: the last element

The result is `eventPairs f t (a ++ [w]) = qs ++ [(f w, 1)]` for some `qs`. -/
theorem eventPairs_append_singleton {X : Type} (f t : X → ℝ) :
    ∀ (a : List X) (w : X), ∃ qs, eventPairs f t (a ++ [w]) = qs ++ [(f w, 1)]
  | [], w => ⟨[], rfl⟩
  | [v], w => ⟨[(f v, t w - t v)], rfl⟩
  | v :: v' :: a, w => by
    obtain ⟨qs, hq⟩ := eventPairs_append_singleton f t (v' :: a) w
    refine ⟨(f v, t v' - t v) :: qs, ?_⟩
    rw [List.cons_append, List.cons_append, eventPairs, ← List.cons_append, hq]
    rfl

/-- **The event pairs of a list that is not empty are not empty.**

* `X`: the states (implicit)
* `f`, `t`: the values and the times
* `v`: the head
* `l`: the rest

The result is `eventPairs f t (v :: l) ≠ []`. -/
theorem eventPairs_cons_ne_nil {X : Type} (f t : X → ℝ) (v : X) (l : List X) :
    eventPairs f t (v :: l) ≠ [] := by
  cases l <;> simp [eventPairs]

/-- **A step path is 0 before the start.**

* `qs`: the segments
* `y`: the last value
* `u`: the age (implicit)
* `hu`: `u < 0`

The result is `stepPath qs y u = 0`. -/
theorem stepPath_neg (qs : List (ℝ × ℝ)) (y : ℝ) {u : ℝ} (hu : u < 0) : stepPath qs y u = 0 := by
  cases qs with
  | nil => simp [stepPath, hu]
  | cons p qs => simp [stepPath, prefixPath, hu]

/-- **The step path of the event pairs at a time**: along a list of states whose times do not
fall, with the event pairs `qs ++ [(y, 1)]`, the step path at the age `s − t v` is `f` at the
last state `w` of the list whose time is at most `s`.

* `X`: the states (implicit)
* `f`, `t`: the values and the times
* `l`: the list after the head
* `v`: the head
* `qs`: the segments
* `y`: the last value
* `hm`: the times do not fall along `v :: l`
* `he`: `eventPairs f t (v :: l) = qs ++ [(y, 1)]`
* `s`: the time
* `a`, `b`, `w`: the decomposition `v :: l = a ++ w :: b`
* `hl`: that decomposition
* `hw`: `t w ≤ s`
* `hb`: every element of `b` has a time after `s`

The result is `stepPath qs y (s − t v) = f w`. -/
theorem stepPath_eventPairs {X : Type} (f t : X → ℝ) :
    ∀ (l : List X) (v : X) (qs : List (ℝ × ℝ)) (y : ℝ), EvTimeMono t (v :: l) →
      eventPairs f t (v :: l) = qs ++ [(y, 1)] → ∀ (s : ℝ) (a b : List X) (w : X),
      v :: l = a ++ w :: b → t w ≤ s → (∀ z ∈ b, s < t z) → stepPath qs y (s - t v) = f w
  | [], v, qs, y, _, he, s, a, b, w, hl, hw, _ => by
    have hq : qs = [] ∧ (y, (1 : ℝ)) = (f v, 1) := by
      rcases qs with _ | ⟨q, qs⟩
      · exact ⟨rfl, (List.cons.inj he.symm).1⟩
      · have := congrArg List.length he
        simp [eventPairs] at this
    obtain ⟨rfl, hy⟩ := hq
    have hy' : y = f v := (Prod.mk.inj hy).1
    rcases a with _ | ⟨a₀, a⟩
    · obtain ⟨rfl, rfl⟩ := List.cons.inj hl
      have : ¬ s - t v < 0 := by linarith
      simp [stepPath, this, hy']
    · have := congrArg List.length hl
      simp at this
  | v' :: l, v, qs, y, hm, he, s, a, b, w, hl, hw, hb => by
    rcases qs with _ | ⟨q, qs⟩
    · exact (eventPairs_cons_ne_nil f t v' l (List.cons.inj he).2).elim
    obtain ⟨rfl, he'⟩ := List.cons.inj he
    rcases a with _ | ⟨a₀, a⟩
    · obtain ⟨rfl, rfl⟩ := List.cons.inj hl
      have h1 : s < t v' := hb v' List.mem_cons_self
      have h0 : ¬ s - t v < 0 := by linarith
      have h2 : s - t v < t v' - t v := by linarith
      simp [stepPath, prefixPath, h0, h2]
    · obtain ⟨rfl, hl'⟩ := List.cons.inj hl
      have hwm : w ∈ v' :: l := by rw [hl']; simp
      have h1 : t v' ≤ s := (evTimeMono_head_le v' l hm.2 w hwm).trans hw
      have h0 : ¬ s - t v < 0 := by linarith [hm.1]
      have h2 : ¬ s - t v < t v' - t v := by linarith
      have ih := stepPath_eventPairs f t l v' qs y hm.2 he' s a b w hl' hw hb
      simp only [stepPath, prefixPath, h0, h2, ↓reduceIte]
      rw [show s - t v - (t v' - t v) = s - t v' by ring]
      exact ih

namespace TimedSit

/-! ### The end state and the splits -/

/-- **The end state of a history has the time of its last start state**: the time changes only
at waypoint moves (`Timed`), and every waypoint move lands at a start state of the sequence.

* `σ`: the timed situation over ℝ
* `hT`: the world of `σ` is timed
* `x`: the start of the history
* `hist`: the history
* `hh`: it is a history

The result is `startSeq x hist = a ++ [w]` with `t (endState x hist) = t w`, for some `a`, `w`. -/
theorem time_endState (σ : TimedSit ℝ)
    (hT : σ.W.toEventGameForm.Timed WaitLaw.fixed σ.t σ.τ) :
    ∀ (x : σ.X) (hist : List (Move σ.S σ.X)), σ.W.IsHistory x hist →
      ∃ (a : List σ.X) (w : σ.X), σ.W.startSeq x hist = a ++ [w] ∧
        σ.t (EventGameForm.endState x hist) = σ.t w
  | x, [], _ => ⟨[], x, rfl, rfl⟩
  | x, m :: h, hh => by
    obtain ⟨hsrc, hm, hh'⟩ := hh
    obtain ⟨a, w, ha, hw⟩ := time_endState σ hT m.dst h hh'
    rw [EventGameForm.endState_cons]
    simp only [EventGameForm.startSeq] at ha ⊢
    cases hwp : σ.W.wp m.e m.y
    · have ht : σ.t m.dst = σ.t m.src := (hT.time m hm).2 hwp
      simp only [List.filter_cons, hwp, Bool.false_eq_true, ↓reduceIte]
      rcases a with _ | ⟨a₀, a⟩
      · obtain ⟨rfl, hr⟩ := List.cons.inj ha
        refine ⟨[], x, by rw [hr]; rfl, ?_⟩
        rw [hw, ht, hsrc]
      · obtain ⟨-, hr⟩ := List.cons.inj ha
        exact ⟨x :: a, w, by rw [hr]; rfl, hw⟩
    · simp only [List.filter_cons, hwp, ↓reduceIte, List.map_cons]
      exact ⟨x :: a, w, by rw [ha]; rfl, hw⟩

/-- **an age exposed by a split**: some admissible split `σ'` of waits of `σ` with unit weights
has a play from `ι x` whose start states, the new ones left out, are the images of those of
`hist`, and a start state at the age `u` after which all start states are later (`InstValue`
without the value of P).

* `σ`: the timed situation over ℝ
* `x`: the start state of the play
* `hist`: the play
* `u`: the age

The result is that proposition. -/
def SplitExposes (σ : TimedSit ℝ) (x : σ.X) (hist : List (Move σ.S σ.X)) (u : ℝ) : Prop :=
  ∃ (σ' : TimedSit ℝ) (ι : σ.X → σ'.X) (new : σ'.X → Bool) (hist' : List (Move σ'.S σ'.X))
    (a b : List σ'.X) (y : σ'.X),
    σ'.Adm ∧ σ'.Unit ∧ σ.SplitOf σ' ι new ∧ σ'.IsPlay (ι x) hist' ∧
    (σ'.W.startSeq (ι x) hist').filter (fun z => !new z) = (σ.W.startSeq x hist).map ι ∧
    σ'.W.startSeq (ι x) hist' = a ++ y :: b ∧ σ'.t y - σ.t x = u ∧
    ∀ z ∈ b, u < σ'.t z - σ.t x

/-- **A value at an age exists exactly when the age is exposed.**

* `P`: the aggregate object over ℝ
* `σ`: the timed situation over ℝ
* `x`: the start state of the play
* `hist`: the play
* `u`: the age

The result is `(∃ p₀, InstValue P σ x hist u p₀) ↔ σ.SplitExposes x hist u`. -/
theorem exists_instValue_iff (P : PPObject ℝ) (σ : TimedSit ℝ) (x : σ.X)
    (hist : List (Move σ.S σ.X)) (u : ℝ) :
    (∃ p₀, InstValue P σ x hist u p₀) ↔ σ.SplitExposes x hist u := by
  constructor
  · rintro ⟨p₀, σ', ι, new, hist', a, b, y, h1, h2, h3, h4, h5, h6, h7, h8, -⟩
    exact ⟨σ', ι, new, hist', a, b, y, h1, h2, h3, h4, h5, h6, h7, h8⟩
  · rintro ⟨σ', ι, new, hist', a, b, y, h1, h2, h3, h4, h5, h6, h7, h8⟩
    exact ⟨σ'.ppv P y, σ', ι, new, hist', a, b, y, h1, h2, h3, h4, h5, h6, h7, h8, rfl⟩

/-- **every age before the end of a play is exposed** by some split.

* `σ`: the timed situation over ℝ
* `x`: the start state of the play
* `hist`: the play

The result is that proposition. -/
def StepExposed (σ : TimedSit ℝ) (x : σ.X) (hist : List (Move σ.S σ.X)) : Prop :=
  ∀ u, 0 ≤ u → u < σ.t (EventGameForm.endState x hist) - σ.t x → σ.SplitExposes x hist u

/-- **the state is constant between events, as the splits show it**: every value that a split
exposes at an age before the end is P at the last start state of the play at or before that age.

* `P`: the aggregate object over ℝ
* `σ`: the timed situation over ℝ
* `x`: the start state of the play
* `hist`: the play

The result is that proposition. -/
def StepConstant (P : PPObject ℝ) (σ : TimedSit ℝ) (x : σ.X) (hist : List (Move σ.S σ.X)) :
    Prop :=
  ∀ u p₀, 0 ≤ u → u < σ.t (EventGameForm.endState x hist) - σ.t x →
    InstValue P σ x hist u p₀ →
    ∃ (a b : List σ.X) (w : σ.X), σ.W.startSeq x hist = a ++ w :: b ∧ σ.t w - σ.t x ≤ u ∧
      (∀ z ∈ b, u < σ.t z - σ.t x) ∧ p₀ = σ.ppv P w

/-! ### The instant path of a step play -/

/-- **An instant path is unique.**

* `P`: the aggregate object over ℝ
* `σ`: the timed situation over ℝ
* `x`: the start state of the play
* `hist`: the play
* `p`, `q`: two paths (implicit)
* `hp`, `hq`: both are the instant path of the play

The result is `p = q`. -/
theorem instPath_unique (P : PPObject ℝ) (σ : TimedSit ℝ) (x : σ.X)
    (hist : List (Move σ.S σ.X)) {p q : ℝ → ℝ} (hp : InstPath P σ x hist p)
    (hq : InstPath P σ x hist q) : p = q := by
  funext u
  by_cases h0 : u < 0
  · rw [hp.1 u h0, hq.1 u h0]
  by_cases hD : u < σ.t (EventGameForm.endState x hist) - σ.t x
  · obtain ⟨p₀, hv⟩ := (hp.2.1 u (not_lt.1 h0) hD).1
    rw [(hp.2.1 u (not_lt.1 h0) hD).2 p₀ hv, (hq.2.1 u (not_lt.1 h0) hD).2 p₀ hv]
  · rw [hp.2.2 u (not_lt.1 hD), hq.2.2 u (not_lt.1 hD)]

/-- **The instant path of a play is the step path of its event pairs exactly when** every age
before the end is exposed, the splits show the values of the last start states, and P at the end
state is the value `y` at the last start state.

* `P`: the aggregate object over ℝ
* `σ`: the timed situation over ℝ
* `hA`: `σ` is admissible
* `x`: the start state of the play
* `hist`: the play
* `hp`: it is a play
* `qs`: the segments
* `y`: the last value
* `he`: the event pairs of the play are `qs ++ [(y, 1)]`

The result is `InstPath P σ x hist (stepPath qs y)` if and only if
`σ.StepExposed x hist ∧ σ.StepConstant P x hist ∧ σ.ppv P (endState x hist) = y`. -/
theorem instPath_stepPath_iff (P : PPObject ℝ) (σ : TimedSit ℝ) (hA : σ.Adm) (x : σ.X)
    (hist : List (Move σ.S σ.X)) (hp : σ.IsPlay x hist) (qs : List (ℝ × ℝ)) (y : ℝ)
    (he : eventPairs (σ.ppv P) σ.t (σ.W.startSeq x hist) = qs ++ [(y, 1)]) :
    InstPath P σ x hist (stepPath qs y) ↔
      σ.StepExposed x hist ∧ σ.StepConstant P x hist ∧
        σ.ppv P (EventGameForm.endState x hist) = y := by
  have hm := startSeq_timeMono hA.2 x hist hp.2.1
  have hl : σ.W.startSeq x hist = x :: (hist.filter fun m => σ.W.wp m.e m.y).map Move.dst := rfl
  obtain ⟨a₀, w₀, ha₀, hw₀⟩ := σ.time_endState hA.2 x hist hp.2.1
  have hy : y = σ.ppv P w₀ := by
    obtain ⟨qs', hq'⟩ := eventPairs_append_singleton (σ.ppv P) σ.t a₀ w₀
    rw [← ha₀, he] at hq'
    exact (Prod.mk.inj (List.cons.inj (List.append_inj' hq' rfl).2).1).1
  rw [hl] at hm he ha₀
  have core := stepPath_eventPairs (σ.ppv P) σ.t _ x qs y hm he
  have hend : ∀ u, σ.t (EventGameForm.endState x hist) - σ.t x ≤ u → stepPath qs y u = y := by
    intro u hu
    rw [show u = (σ.t x + u) - σ.t x by ring, core (σ.t x + u) a₀ [] w₀ ha₀ (by linarith)
      (by simp), hy]
  constructor
  · intro hI
    refine ⟨fun u hu hD => (exists_instValue_iff P σ x hist u).1 (hI.2.1 u hu hD).1,
      fun u p₀ hu hD hv => ?_, ?_⟩
    · obtain ⟨a, b, w, hd, hw, hb⟩ := exists_last_decomp (fun z => σ.t z - σ.t x ≤ u) _
        ⟨x, List.mem_cons_self, by simpa using hu⟩
      refine ⟨a, b, w, hl.trans hd, hw, fun z hz => not_le.1 (hb z hz), ?_⟩
      rw [← (hI.2.1 u hu hD).2 p₀ hv, show u = (σ.t x + u) - σ.t x by ring]
      exact core (σ.t x + u) a b w hd (by linarith) fun z hz => by
        have := not_le.1 (hb z hz); linarith
    · rw [← hI.2.2 _ le_rfl, hend _ le_rfl]
  · rintro ⟨hE, hC, hP⟩
    refine ⟨fun u hu => stepPath_neg qs y hu, fun u hu hD =>
      ⟨(exists_instValue_iff P σ x hist u).2 (hE u hu hD), fun p₀ hv => ?_⟩,
      fun u hu => by rw [hend u hu, hP]⟩
    obtain ⟨a, b, w, hd, hw, hb, rfl⟩ := hC u p₀ hu hD hv
    rw [hl] at hd
    rw [show u = (σ.t x + u) - σ.t x by ring]
    exact core (σ.t x + u) a b w hd (by linarith) fun z hz => by
      have := hb z hz; linarith

end TimedSit

/-! ### The claims -/

/-- **the instant path of a play whose state is constant between events is the step path of
its event pairs** (`notes/phase-a-g-semimarkov.md`, Section 3.6, "on a step path (the state
constant between events)"), with the constancy read on the splits (`TimedSit.StepConstant`).
**Status**: [disproved] (`not_smInstPathStepClaim`): the end state of a play need not be a
start state.

The claim has no parameters. Inside it: for every aggregate `P`, admissible timed situation `σ`
over ℝ and play from `x` with the event pairs `qs ++ [(y, 1)]` on which the splits show the
values of the last start states, the instant path is `stepPath qs y`.

The result is that proposition. -/
def SMInstPathStepClaim : Prop :=
  ∀ (P : PPObject ℝ) (σ : TimedSit ℝ) (x : σ.X) (hist : List (Move σ.S σ.X))
    (qs : List (ℝ × ℝ)) (y : ℝ), σ.Adm → σ.IsPlay x hist →
    eventPairs (σ.ppv P) σ.t (σ.W.startSeq x hist) = qs ++ [(y, 1)] →
    σ.StepConstant P x hist → InstPath P σ x hist (stepPath qs y)

/-- **the claim with P at the end state and the exposure** (the repair of
`SMInstPathStepClaim` that holds): as `SMInstPathStepEndClaim`, with every age before the end
exposed by some split. **Status**: [proved] (`smInstPathStepExposed`).

The claim has no parameters; the result is that proposition. -/
def SMInstPathStepExposed : Prop :=
  ∀ (P : PPObject ℝ) (σ : TimedSit ℝ) (x : σ.X) (hist : List (Move σ.S σ.X))
    (qs : List (ℝ × ℝ)) (y : ℝ), σ.Adm → σ.IsPlay x hist →
    eventPairs (σ.ppv P) σ.t (σ.W.startSeq x hist) = qs ++ [(y, 1)] →
    σ.StepExposed x hist → σ.StepConstant P x hist →
    σ.ppv P (EventGameForm.endState x hist) = y → InstPath P σ x hist (stepPath qs y)

/-- **`SMInstPathStepExposed` holds** [proved]: `TimedSit.instPath_stepPath_iff`.

It has no parameters; the result is the claim `SMInstPathStepExposed`. -/
theorem smInstPathStepExposed : SMInstPathStepExposed :=
  fun P σ x hist qs y hA hp he hE hC hP =>
    (σ.instPath_stepPath_iff P hA x hist hp qs y he).2 ⟨hE, hC, hP⟩

/-- **the aggregate 0**, for every model.

It has no parameters; the result is the aggregate object over ℝ. -/
noncomputable def zeroPP : PPObject ℝ where
  rule := RuleFamily.paper (Discount.ofRate 1) (Discount.ofRate 1)
  val := fun _ _ _ _ _ => 0

/-- **the aggregate that tells the terminal states apart**: 1 at a terminal state, 0 elsewhere.

It has no parameters; the result is the aggregate object over ℝ. -/
noncomputable def terminalPP : PPObject ℝ where
  rule := RuleFamily.paper (Discount.ofRate 1) (Discount.ofRate 1)
  val := fun {_ _ _ _} W _ _ _ x => if W.isTerminal x = true then 1 else 0

/-- **`SMInstPathStepClaim` fails** [disproved]: the chain `SMEvChain.sit` of length 0 with the
durations 0 has the play `x 0 → z`, whose one start state is `x 0` and whose end state `z` is
terminal and not a start state. Its duration is 0, so the constancy holds trivially; with
`terminalPP` the event pairs are `[(0, 1)]`, and the instant path would be 0 from the start on,
while at the end state it must be `terminalPP` at `z`, which is 1.

It has no parameters; the result is `¬ SMInstPathStepClaim`. -/
theorem not_smInstPathStepClaim : ¬ SMInstPathStepClaim := by
  intro h
  let s : SMEvChain.Spec := ⟨0, fun _ => 0, fun _ => 0⟩
  have hs : s.WF := ⟨fun _ => le_rfl, fun _ => le_rfl⟩
  let σ := SMEvChain.sit s 1
  have hA : σ.Adm := SMEvChain.sit_adm hs one_pos
  have hp : σ.IsPlay (SMEvChain.St.x 0) (SMEvChain.chainHist 0 0) :=
    SMEvChain.isPlay_chainHist s 1
  have hss : σ.W.startSeq (SMEvChain.St.x 0) (SMEvChain.chainHist 0 0)
      = [SMEvChain.St.x 0] := SMEvChain.startSeq_chainHist s 0 0
  have hx : σ.ppv terminalPP (SMEvChain.St.x 0) = 0 := by
    show (if (SMEvChain.world s).isTerminal (SMEvChain.St.x 0) = true then (1 : ℝ) else 0) = 0
    simp [EventGameForm.isTerminal, SMEvChain.world, FinDist.pure, s]
  have hz : σ.ppv terminalPP SMEvChain.St.z = 1 := by
    show (if (SMEvChain.world s).isTerminal SMEvChain.St.z = true then (1 : ℝ) else 0) = 1
    simp [EventGameForm.isTerminal, SMEvChain.world, FinDist.zero]
  have he : eventPairs (σ.ppv terminalPP) σ.t
      (σ.W.startSeq (SMEvChain.St.x 0) (SMEvChain.chainHist 0 0)) = [] ++ [(0, 1)] := by
    rw [hss, eventPairs, hx]
    rfl
  have hend : EventGameForm.endState (SMEvChain.St.x 0) (SMEvChain.chainHist 0 0)
      = SMEvChain.St.z := SMEvChain.endState_chainHist 0 0
  have hD : σ.t (EventGameForm.endState (SMEvChain.St.x 0) (SMEvChain.chainHist 0 0))
      - σ.t (SMEvChain.St.x 0) = 0 := by
    rw [hend]
    show s.T 0 - s.T 0 = 0
    exact sub_self _
  have hC : σ.StepConstant terminalPP (SMEvChain.St.x 0) (SMEvChain.chainHist 0 0) :=
    fun u _ hu hD' _ => absurd hD' (by rw [hD]; exact not_lt.2 hu)
  have hI := h terminalPP σ _ _ [] 0 hA hp he hC
  have := hI.2.2 0 (by rw [hD])
  rw [hend, hz] at this
  simp [stepPath] at this

end SafeAgents
