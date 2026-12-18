import SafeAgents.Models.Domains.Parallel.TickProduct
import SafeAgents.Models.Domains.Parallel.ProductProof

/-!
# The parallel products on the Tick domain: proofs

Proofs of statements on the race product `parA` stated in the trial of the parallel products on
the Tick domain, with the statements unchanged, and the lemmas they use.

* `parA_eventPersistent`: a pair of persistent goals is kept by the events of the product from its
  start states.  The proof is an invariant of the moves of the product (`parSGT_inv`): both
  component states shown are in their goals, and so is component 1's state stored in the phase.
  Every move of the product keeps it, whatever the phase; at the start states it is the pair goal.
* `parA_eventTimes`: the product has event times, the time `parTime` and the event time
  `parEventTime`, if the components have.  With `parA_timeInState` it gives that the product of
  timed forms is timed.
* `parA_unit_of_history`: with integer times, along every history of the product from a start
  state, a move that ends an event lasts 0 or 1 units if the components' moves do.  The proof is
  an invariant of the times stored in a joint event (`parSGT_timeInv`).  At a state that no start
  state reaches the clause can fail, which is why the product is not a member of the Tick domain
  in general.

Specification: `notes/tick-domain.md`, Sections 1.3 and 2.6, and `notes/parallel-evolution.md`.
-/

namespace SafeAgents

variable {S₁ S₂ : GameSig} {Γ₁ Γ₂ X₁ X₂ K : Type}

namespace EventGameForm

section Invariant

variable {D : Type} [Ring K] [LinearOrder K] [DecidableEq X₁] [DecidableEq X₂]
  {G₁ : EventGameForm S₁ X₁ K D} {G₂ : EventGameForm S₂ X₂ K D} {t₁ τ₁ : X₁ → K} {τ₂ : X₂ → K}

/-- **The invariant of a pair of persistent goals** along the moves of the race product: both
component states shown are in their goals, and so is component 1's state stored in the phase (its
state before the instant during `joint₁`, its landing during `jointMid` and `joint₂`).

* `S₁`, `S₂`, `X₁`, `X₂`: the signatures and the states of the two components
* `g₁`, `g₂`: the goals of the two components, sets of states as indicators
* `x`: the product state

The result is a proposition. -/
private def parSGT_inv (g₁ : X₁ → Bool) (g₂ : X₂ → Bool) (x : ParState S₁ S₂ X₁ X₂) : Prop :=
  g₁ x.1 = true ∧ g₂ x.2.1 = true ∧
    match x.2.2 with
    | .joint₁ old _ => g₁ old = true
    | .jointMid new _ => g₁ new = true
    | .joint₂ new => g₁ new = true
    | _ => True

/-- A draw of the product whose pre-event state is in component 1's part of a joint event stores
as component 1's state before the instant either the source's component 1 state (a tie of the
race) or the state already stored in the source's phase.

* `S₁`, `S₂`, `X₁`, `X₂`, `K`, `D`: the signatures, the component states, the scalars and the
  laws of waiting times
* `[Ring K]`, `[LinearOrder K]`, `[DecidableEq X₁]`, `[DecidableEq X₂]`: as in `parPre`
* `G₁`, `G₂`: the two forms
* `t₁`, `τ₁`: the times and event times of component 1
* `τ₂`: the event times of component 2
* `x`: the product state
* `e`: the event type of the draw
* `y₁`, `y₂`: the component states of the pre-event state
* `old`: the stored state of component 1 before the instant
* `p₂`: the stored draw of component 2
* `h`: the hypothesis that `parPre` charges the draw at `x`

The result is `old = x.1 ∨ x.2.2 = .joint₁ old p₂`. -/
private theorem parSGT_pre_joint₁ {x : ParState S₁ S₂ X₁ X₂} {e : S₁.E ⊕ S₂.E} {y₁ : X₁}
    {y₂ : X₂} {old : X₁} {p₂ : S₂.E × X₂}
    (h : (parPre G₁ G₂ t₁ τ₁ τ₂ x).Charges (e, (y₁, y₂, .joint₁ old p₂))) :
    old = x.1 ∨ x.2.2 = .joint₁ old p₂ := by
  obtain ⟨x₁, x₂, φ⟩ := x
  cases φ with
  | in₁ q =>
    obtain ⟨a, -, ha⟩ := FinDist.charges_map_iff.1 h
    simp at ha
  | in₂ q =>
    obtain ⟨a, -, ha⟩ := FinDist.charges_map_iff.1 h
    simp at ha
  | joint₁ old' p₂' =>
    simp only [parPre] at h
    split_ifs at h
    · obtain ⟨a, -, ha⟩ := FinDist.charges_map_iff.1 h
      simp only [Prod.mk.injEq, ParPhase.joint₁.injEq] at ha
      obtain ⟨-, -, -, rfl, rfl⟩ := ha
      exact Or.inr rfl
    · exact absurd h (FinDist.not_charges_zero _)
  | jointMid new p =>
    simp only [parPre] at h
    split_ifs at h
    · have ha := FinDist.Charges.of_pure h
      simp at ha
    · exact absurd h (FinDist.not_charges_zero _)
  | joint₂ new =>
    simp only [parPre] at h
    split_ifs at h
    · obtain ⟨a, -, ha⟩ := FinDist.charges_map_iff.1 h
      simp at ha
    · exact absurd h (FinDist.not_charges_zero _)
  | fresh =>
    rcases FinDist.race_charges h with ⟨a, q, ha⟩ | ⟨b, q, ha⟩ | ⟨a, b, ha⟩ <;>
      simp at ha
    exact Or.inl ha.2.2.2.1
  | pend₁ p =>
    rcases FinDist.race_charges h with ⟨a, q, ha⟩ | ⟨b, q, ha⟩ | ⟨a, b, ha⟩ <;>
      simp at ha
    exact Or.inl ha.2.2.2.1
  | pend₂ p =>
    rcases FinDist.race_charges h with ⟨a, q, ha⟩ | ⟨b, q, ha⟩ | ⟨a, b, ha⟩ <;>
      simp at ha
    exact Or.inl ha.2.2.2.1

/-- A draw of the product whose pre-event state is in component 2's part of a joint event comes
from a source whose phase stores the same landing of component 1 (`jointMid` or `joint₂`).

* `S₁`, `S₂`, `X₁`, `X₂`, `K`, `D`: the signatures, the component states, the scalars and the
  laws of waiting times
* `[Ring K]`, `[LinearOrder K]`, `[DecidableEq X₁]`, `[DecidableEq X₂]`: as in `parPre`
* `G₁`, `G₂`: the two forms
* `t₁`, `τ₁`: the times and event times of component 1
* `τ₂`: the event times of component 2
* `x`: the product state
* `e`: the event type of the draw
* `y₁`, `y₂`: the component states of the pre-event state
* `new`: the stored landing of component 1
* `h`: the hypothesis that `parPre` charges the draw at `x`

The result is `(∃ p, x.2.2 = .jointMid new p) ∨ x.2.2 = .joint₂ new`. -/
private theorem parSGT_pre_joint₂ {x : ParState S₁ S₂ X₁ X₂} {e : S₁.E ⊕ S₂.E} {y₁ : X₁}
    {y₂ : X₂} {new : X₁}
    (h : (parPre G₁ G₂ t₁ τ₁ τ₂ x).Charges (e, (y₁, y₂, .joint₂ new))) :
    (∃ p, x.2.2 = .jointMid new p) ∨ x.2.2 = .joint₂ new := by
  obtain ⟨x₁, x₂, φ⟩ := x
  cases φ with
  | in₁ q =>
    obtain ⟨a, -, ha⟩ := FinDist.charges_map_iff.1 h
    simp at ha
  | in₂ q =>
    obtain ⟨a, -, ha⟩ := FinDist.charges_map_iff.1 h
    simp at ha
  | joint₁ old' p₂' =>
    simp only [parPre] at h
    split_ifs at h
    · obtain ⟨a, -, ha⟩ := FinDist.charges_map_iff.1 h
      simp at ha
    · exact absurd h (FinDist.not_charges_zero _)
  | jointMid new' p =>
    simp only [parPre] at h
    split_ifs at h
    · have ha := FinDist.Charges.of_pure h
      simp only [Prod.mk.injEq, ParPhase.joint₂.injEq] at ha
      obtain ⟨-, -, -, rfl⟩ := ha
      exact Or.inl ⟨p, rfl⟩
    · exact absurd h (FinDist.not_charges_zero _)
  | joint₂ new' =>
    simp only [parPre] at h
    split_ifs at h
    · obtain ⟨a, -, ha⟩ := FinDist.charges_map_iff.1 h
      simp only [Prod.mk.injEq, ParPhase.joint₂.injEq] at ha
      obtain ⟨-, -, -, rfl⟩ := ha
      exact Or.inr rfl
    · exact absurd h (FinDist.not_charges_zero _)
  | fresh =>
    rcases FinDist.race_charges h with ⟨a, q, ha⟩ | ⟨b, q, ha⟩ | ⟨a, b, ha⟩ <;>
      simp at ha
  | pend₁ p =>
    rcases FinDist.race_charges h with ⟨a, q, ha⟩ | ⟨b, q, ha⟩ | ⟨a, b, ha⟩ <;>
      simp at ha
  | pend₂ p =>
    rcases FinDist.race_charges h with ⟨a, q, ha⟩ | ⟨b, q, ha⟩ | ⟨a, b, ha⟩ <;>
      simp at ha

variable [NoWait D] {μ : S₁.M → S₂.M} {κ : S₂.M → S₁.M} {fixed : K → D} {t₂ : X₂ → K}

omit [DecidableEq X₁] [DecidableEq X₂] in
/-- The stored state of component 1 in a phase `joint₁` of a state of the invariant is in the
goal.

* `S₁`, `S₂`, `X₁`, `X₂`: the signatures and the states of the two components
* `g₁`, `g₂`: the goals of the two components
* `x`: the product state
* `old`: the stored state of component 1 before the instant
* `p`: the stored draw of component 2
* `hx`: `x` satisfies the invariant `parSGT_inv g₁ g₂`
* `hφ`: the phase of `x` is `joint₁ old p`

The result is `g₁ old = true`. -/
private theorem parSGT_inv_old {g₁ : X₁ → Bool} {g₂ : X₂ → Bool} {x : ParState S₁ S₂ X₁ X₂}
    {old : X₁} {p : S₂.E × X₂} (hx : parSGT_inv g₁ g₂ x) (hφ : x.2.2 = .joint₁ old p) :
    g₁ old = true := by
  obtain ⟨x₁, x₂, φ⟩ := x
  obtain ⟨-, -, h⟩ := hx
  subst hφ
  exact h

omit [DecidableEq X₁] [DecidableEq X₂] in
/-- The stored landing of component 1 in a phase `jointMid` or `joint₂` of a state of the
invariant is in the goal.

* `S₁`, `S₂`, `X₁`, `X₂`: the signatures and the states of the two components
* `g₁`, `g₂`: the goals of the two components
* `x`: the product state
* `new`: the stored landing of component 1
* `hx`: `x` satisfies the invariant `parSGT_inv g₁ g₂`
* `hφ`: the phase of `x` is `jointMid new p` for some `p`, or `joint₂ new`

The result is `g₁ new = true`. -/
private theorem parSGT_inv_new {g₁ : X₁ → Bool} {g₂ : X₂ → Bool} {x : ParState S₁ S₂ X₁ X₂}
    {new : X₁} (hx : parSGT_inv g₁ g₂ x)
    (hφ : (∃ p, x.2.2 = .jointMid new p) ∨ x.2.2 = .joint₂ new) : g₁ new = true := by
  obtain ⟨x₁, x₂, φ⟩ := x
  obtain ⟨-, -, h⟩ := hx
  rcases hφ with ⟨p, hφ⟩ | hφ <;> subst hφ <;> exact h

/-- **Every move of the race product keeps the invariant** of a pair of persistent goals.

* `S₁`, `S₂`, `X₁`, `X₂`, `K`, `D`: the signatures, the component states, the scalars and the
  laws of waiting times
* `[Ring K]`, `[LinearOrder K]`, `[DecidableEq X₁]`, `[DecidableEq X₂]`, `[NoWait D]`: as in
  `parA`
* `G₁`, `G₂`, `μ`, `κ`, `fixed`, `t₁`, `τ₁`, `t₂`, `τ₂`: the data of `parA`
* `hm`: every owner of a draw of `G₂` is matched back to itself (`ParMatched`)
* `g₁`, `g₂`: the goals of the two components
* `hp₁`, `hp₂`: `g₁` is persistent in `G₁`, `g₂` in `G₂`
* `m`: a move of the product
* `h`: `m` is a move of `G₁.parA G₂ μ κ fixed t₁ τ₁ t₂ τ₂`
* `hs`: its source satisfies the invariant

The result is that its landing state satisfies the invariant. -/
private theorem parSGT_inv_move (hm : ParMatched G₂ μ κ) {g₁ : X₁ → Bool} {g₂ : X₂ → Bool}
    (hp₁ : G₁.Persistent g₁) (hp₂ : G₂.Persistent g₂)
    {m : Move (GameSig.par S₁ S₂ κ) (ParState S₁ S₂ X₁ X₂)}
    (h : (G₁.parA G₂ μ κ fixed t₁ τ₁ t₂ τ₂).IsMove m) (hs : parSGT_inv g₁ g₂ m.src) :
    parSGT_inv g₁ g₂ m.dst := by
  obtain ⟨src, e, y, a, dst⟩ := m
  have hpre : (parPre G₁ G₂ t₁ τ₁ τ₂ src).Charges (e, y) := h.1
  rcases parA_isMove_cases hm h with
    ⟨x₁, x₂, e₁, y₁, a₁, x₁', q, hmv, rfl, rfl, -, -, rfl, rfl, rfl, rfl⟩ |
    ⟨x₁, x₂, e₂, y₂, a₂, x₂', q, hmv, rfl, rfl, -, -, rfl, rfl, rfl, rfl⟩ |
    ⟨x₁, x₂, old, p₂, e₁, y₁, a₁, x₁', hmv, rfl, rfl, -, -, -, -, rfl, rfl, rfl, rfl⟩ |
    ⟨x₁, x₂, new, e₂, y₂, a₂, x₂', hmv, rfl, rfl, -, -, -, rfl, rfl, rfl, rfl⟩
  · have h₁ : g₁ x₁' = true := hp₁ _ hmv hs.1
    split <;> cases q <;> exact ⟨h₁, hs.2.1, trivial⟩
  · have h₂ : g₂ x₂' = true := hp₂ _ hmv hs.2.1
    split <;> cases q <;> exact ⟨hs.1, h₂, trivial⟩
  · have h₁ : g₁ x₁' = true := hp₁ _ hmv hs.1
    have hold : g₁ old = true := by
      rcases parSGT_pre_joint₁ hpre with hold | hφ
      · exact hold ▸ hs.1
      · exact parSGT_inv_old hs hφ
    split
    · exact ⟨hold, hs.2.1, h₁⟩
    · exact ⟨h₁, hs.2.1, hold⟩
  · have h₂ : g₂ x₂' = true := hp₂ _ hmv hs.2.1
    have hnew : g₁ new = true := parSGT_inv_new hs (parSGT_pre_joint₂ hpre)
    split
    · exact ⟨hnew, h₂, trivial⟩
    · exact ⟨hs.1, h₂, hnew⟩

/-- Along a history of the race product from a state of the invariant, every move lands at a
state of the invariant.  Stated for every history `l` from every state `x`.

* `S₁`, `S₂`, `X₁`, `X₂`, `K`, `D`: the signatures, the component states, the scalars and the
  laws of waiting times
* `[Ring K]`, `[LinearOrder K]`, `[DecidableEq X₁]`, `[DecidableEq X₂]`, `[NoWait D]`: as in
  `parA`
* `G₁`, `G₂`, `μ`, `κ`, `fixed`, `t₁`, `τ₁`, `t₂`, `τ₂`: the data of `parA`
* `hm`: every owner of a draw of `G₂` is matched back to itself (`ParMatched`)
* `g₁`, `g₂`: the goals of the two components
* `hp₁`, `hp₂`: `g₁` is persistent in `G₁`, `g₂` in `G₂`
* `l`: the history, under the hypotheses (unnamed) that it is a history of the product from `x`
  and that `x` satisfies the invariant
* `x`: the start state of the history

The result is that every move of `l` lands at a state of the invariant. -/
private theorem parSGT_inv_history (hm : ParMatched G₂ μ κ) {g₁ : X₁ → Bool} {g₂ : X₂ → Bool}
    (hp₁ : G₁.Persistent g₁) (hp₂ : G₂.Persistent g₂) :
    ∀ (l : List (Move (GameSig.par S₁ S₂ κ) (ParState S₁ S₂ X₁ X₂))) (x : ParState S₁ S₂ X₁ X₂),
      (G₁.parA G₂ μ κ fixed t₁ τ₁ t₂ τ₂).IsHistory x l → parSGT_inv g₁ g₂ x →
        ∀ m ∈ l, parSGT_inv g₁ g₂ m.dst
  | [], _, _, _ => fun _ hm => absurd hm List.not_mem_nil
  | m' :: l, x, ⟨hs, hm', hl⟩, hx => by
      have hd := parSGT_inv_move hm hp₁ hp₂ hm' (hs ▸ hx)
      intro m hmem
      rcases List.mem_cons.1 hmem with rfl | hmem
      · exact hd
      · exact parSGT_inv_history hm hp₁ hp₂ l m'.dst hl hd m hmem

end Invariant

/-! ### Goal persistence in the race product -/

section PairGoals

variable {D : Type} [Ring K] [LinearOrder K] [DecidableEq X₁] [DecidableEq X₂] [NoWait D]
  {G₁ : EventGameForm S₁ X₁ K D} {G₂ : EventGameForm S₂ X₂ K D} {μ : S₁.M → S₂.M}
  {κ : S₂.M → S₁.M} {fixed : K → D} {t₁ τ₁ : X₁ → K} {t₂ τ₂ : X₂ → K}

/-- **pair goals of persistent goals are kept by the events of the product** from its start
states.  They are not persistent in the strong sense (`TickExample.PersistExample`): inside a
joint event the first component is shown at its state before the instant.

* `S₁`, `S₂`, `X₁`, `X₂`: the signatures and the states of the two components
* `K`, `D`: the scalars and the laws of waiting times
* `[Ring K]`, `[LinearOrder K]`: the times are subtracted and compared (the race)
* `[DecidableEq X₁]`, `[DecidableEq X₂]`: component states are compared (pending draws)
* `[NoWait D]`: the law of no wait in `D`
* `G₁`, `G₂`: the forms of the two components
* `μ`: the match in `S₂` of each mover of the product
* `κ`: the owner in the product of each mover of `S₂`
* `fixed`: the law in `D` of a fixed duration
* `t₁`, `τ₁`: the times and event times of component 1
* `t₂`, `τ₂`: the times and event times of component 2
* `hm`: every owner of a draw of `G₂` is matched back to itself (`ParMatched`)
* `g₁`, `g₂`: the goals of the two components, sets of states as indicators
* `hp₁`, `hp₂`: `g₁` is persistent in `G₁`, `g₂` in `G₂` (`Persistent`)

The result is `EventPersistent parStart (fun x => g₁ x.1 && g₂ x.2.1)` for the form
`G₁.parA G₂ μ κ fixed t₁ τ₁ t₂ τ₂` (proved). -/
theorem parA_eventPersistent (hm : ParMatched G₂ μ κ) {g₁ : X₁ → Bool} {g₂ : X₂ → Bool}
    (hp₁ : G₁.Persistent g₁) (hp₂ : G₂.Persistent g₂) :
    (G₁.parA G₂ μ κ fixed t₁ τ₁ t₂ τ₂).EventPersistent parStart
      (fun x => g₁ x.1 && g₂ x.2.1) := by
  intro x hx hg l m hl _ _
  have hinv : parSGT_inv g₁ g₂ x := by
    obtain ⟨x₁, x₂, φ⟩ := x
    simp only [Bool.and_eq_true] at hg
    refine ⟨hg.1, hg.2, ?_⟩
    cases φ <;> simp_all [parStart, ParPhase.isStart]
  have hd := parSGT_inv_history hm hp₁ hp₂ (l ++ [m]) x hl hinv m (by simp)
  simp [hd.1, hd.2.1]

end PairGoals

/-! ### The event times of the race product -/

section EventTimes

variable {D : Type} [Ring K] [LinearOrder K] [DecidableEq X₁] [DecidableEq X₂]
  {G₁ : EventGameForm S₁ X₁ K D} {G₂ : EventGameForm S₂ X₂ K D} {t₁ τ₁ : X₁ → K} {τ₂ : X₂ → K}

omit [DecidableEq X₂] in
/-- A draw of component 1's race law is a draw of its pre-event kernel.

* `S₁`, `S₂`, `X₁`, `X₂`, `K`, `D`: the signatures, the component states, the scalars and the
  laws of waiting times
* `[Ring K]`, `[LinearOrder K]`, `[DecidableEq X₁]`: as in `parLaw₁`
* `G₁`: the first form
* `x`: the product state
* `p`: the draw
* `h`: `parLaw₁ G₁ x` charges `p`

The result is that `G₁.pre x.1` charges `p`. -/
private theorem parSGT_law₁_charges {x : ParState S₁ S₂ X₁ X₂} {p : S₁.E × X₁}
    (h : (parLaw₁ G₁ x).Charges p) : (G₁.pre x.1).Charges p := by
  obtain ⟨x₁, x₂, φ⟩ := x
  cases φ <;> simp only [parLaw₁] at h <;> try exact h
  split_ifs at h with hc
  · rwa [FinDist.Charges.of_pure h]
  · exact absurd h (FinDist.not_charges_zero _)

omit [DecidableEq X₁] in
/-- A draw of component 2's race law is a draw of its pre-event kernel.

* `S₁`, `S₂`, `X₁`, `X₂`, `K`, `D`: as in `parLaw₂`
* `[Ring K]`, `[LinearOrder K]`, `[DecidableEq X₂]`: as in `parLaw₂`
* `G₂`: the second form
* `x`: the product state
* `p`: the draw
* `h`: `parLaw₂ G₂ x` charges `p`

The result is that `G₂.pre x.2.1` charges `p`. -/
private theorem parSGT_law₂_charges {x : ParState S₁ S₂ X₁ X₂} {p : S₂.E × X₂}
    (h : (parLaw₂ G₂ x).Charges p) : (G₂.pre x.2.1).Charges p := by
  obtain ⟨x₁, x₂, φ⟩ := x
  cases φ <;> simp only [parLaw₂] at h <;> try exact h
  split_ifs at h with hc
  · rwa [FinDist.Charges.of_pure h]
  · exact absurd h (FinDist.not_charges_zero _)

variable {t₂ : X₂ → K}

/-- **No draw of the race product has an event time before the time of its source**, with the
time `parTime` and the event time `parEventTime`, if no draw of a component has.

* `S₁`, `S₂`, `X₁`, `X₂`, `K`, `D`: the signatures, the component states, the scalars and the
  laws of waiting times
* `[Ring K]`, `[LinearOrder K]`, `[DecidableEq X₁]`, `[DecidableEq X₂]`: as in `parPre`
* `G₁`, `G₂`: the two forms
* `t₁`, `τ₁`: the times and event times of component 1
* `t₂`, `τ₂`: the times and event times of component 2
* `he₁`, `he₂`: no draw of `G₁`, of `G₂`, has an event time before the time of its source
* `x`: the product state
* `p`: a draw
* `hp`: `parPre G₁ G₂ t₁ τ₁ τ₂ x` charges `p`

The result is `parTime t₁ t₂ x ≤ parEventTime t₁ τ₁ t₂ τ₂ p.2`. -/
private theorem parSGT_not_past (he₁ : ∀ x p, (G₁.pre x).Charges p → t₁ x ≤ τ₁ p.2)
    (he₂ : ∀ x p, (G₂.pre x).Charges p → t₂ x ≤ τ₂ p.2) (x : ParState S₁ S₂ X₁ X₂)
    (p : (S₁.E ⊕ S₂.E) × ParState S₁ S₂ X₁ X₂) (hp : (parPre G₁ G₂ t₁ τ₁ τ₂ x).Charges p) :
    parTime t₁ t₂ x ≤ parEventTime t₁ τ₁ t₂ τ₂ p.2 := by
  obtain ⟨x₁, x₂, φ⟩ := x
  have race : ∀ φ : ParPhase S₁.E X₁ S₂.E X₂, φ.isStart = true →
      (FinDist.race (parLaw₁ G₁ (x₁, x₂, φ)) (parLaw₂ G₂ (x₁, x₂, φ)) (fun p => τ₁ p.2)
        (fun p => τ₂ p.2) (fun p q => (Sum.inl p.1, (p.2, x₂, ParPhase.in₁ q)))
        (fun p q => (Sum.inr p.1, (x₁, p.2, ParPhase.in₂ q)))
        (fun p₁ p₂ => (Sum.inl p₁.1, (p₁.2, x₂, ParPhase.joint₁ x₁ p₂)))).Charges p →
      parTime t₁ t₂ (x₁, x₂, φ) ≤ parEventTime t₁ τ₁ t₂ τ₂ p.2 := by
    intro φ hφ h
    have ht : parTime t₁ t₂ (x₁, x₂, φ) = max (t₁ x₁) (t₂ x₂) := by
      cases φ <;> simp_all [parTime, ParPhase.isStart]
    rw [ht]
    rcases FinDist.race_charges_draws h with ⟨a, q, ha, rfl⟩ | ⟨b, q, hb, rfl⟩ |
      ⟨a, b, ha, hb, rfl⟩
    · exact max_le_max (he₁ x₁ a (parSGT_law₁_charges ha)) le_rfl
    · exact max_le_max le_rfl (he₂ x₂ b (parSGT_law₂_charges hb))
    · exact max_le_max (he₁ x₁ a (parSGT_law₁_charges ha)) (he₂ x₂ b (parSGT_law₂_charges hb))
  cases φ with
  | fresh => exact race .fresh rfl hp
  | pend₁ p₁ => exact race (.pend₁ p₁) rfl hp
  | pend₂ p₂ => exact race (.pend₂ p₂) rfl hp
  | in₁ q =>
    obtain ⟨p', hp', rfl⟩ := FinDist.charges_map_iff.1 hp
    exact max_le_max (he₁ x₁ p' hp') le_rfl
  | in₂ q =>
    obtain ⟨p', hp', rfl⟩ := FinDist.charges_map_iff.1 hp
    exact max_le_max le_rfl (he₂ x₂ p' hp')
  | joint₁ old p₂ =>
    simp only [parPre] at hp
    split_ifs at hp with hg
    · obtain ⟨p', hp', rfl⟩ := FinDist.charges_map_iff.1 hp
      exact max_le_max (hg.2.trans (he₁ x₁ p' hp')) (he₂ x₂ p₂ hg.1)
    · exact absurd hp (FinDist.not_charges_zero _)
  | jointMid new p₂ =>
    simp only [parPre] at hp
    split_ifs at hp with hg
    · rw [FinDist.Charges.of_pure hp]
      exact max_le_max hg.2 (he₂ x₂ p₂ hg.1)
    · exact absurd hp (FinDist.not_charges_zero _)
  | joint₂ new =>
    simp only [parPre] at hp
    split_ifs at hp with hg
    · obtain ⟨p', hp', rfl⟩ := FinDist.charges_map_iff.1 hp
      exact max_le_max hg (he₂ x₂ p' hp')
    · exact absurd hp (FinDist.not_charges_zero _)

variable [NoWait D] {μ : S₁.M → S₂.M} {κ : S₂.M → S₁.M} {fixed : K → D}

/-- **The race product has event times**: the time `parTime` (the later of the two component
times) and the event time `parEventTime` (the winner's, against the other component's time), if
the components have event times.

* `S₁`, `S₂`, `X₁`, `X₂`, `K`, `D`: the signatures, the component states, the scalars and the
  laws of waiting times
* `[Ring K]`, `[LinearOrder K]`, `[DecidableEq X₁]`, `[DecidableEq X₂]`, `[NoWait D]`: as in
  `parA`
* `G₁`, `G₂`, `μ`, `κ`, `fixed`, `t₁`, `τ₁`, `t₂`, `τ₂`: the data of `parA`
* `hm`: every owner of a draw of `G₂` is matched back to itself (`ParMatched`)
* `he₁`, `he₂`: `t₁`, `τ₁` are event times of `G₁`, and `t₂`, `τ₂` of `G₂` (`EventTimes`)

The result is `EventTimes (parTime t₁ t₂) (parEventTime t₁ τ₁ t₂ τ₂)` for the form
`G₁.parA G₂ μ κ fixed t₁ τ₁ t₂ τ₂`. -/
theorem parA_eventTimes (hm : ParMatched G₂ μ κ) (he₁ : G₁.EventTimes t₁ τ₁)
    (he₂ : G₂.EventTimes t₂ τ₂) :
    (G₁.parA G₂ μ κ fixed t₁ τ₁ t₂ τ₂).EventTimes (parTime t₁ t₂)
      (parEventTime t₁ τ₁ t₂ τ₂) := by
  refine ⟨?_, ?_, parSGT_not_past he₁.not_past he₂.not_past⟩
  · rintro ⟨src, e, y, a, dst⟩ hmv hw
    change parWp G₁ G₂ e y = true at hw
    rcases parA_isMove_cases hm hmv with
      ⟨x₁, x₂, e₁, y₁, a₁, x₁', q, hmv₁, rfl, rfl, -, -, rfl, rfl, rfl, rfl⟩ |
      ⟨x₁, x₂, e₂, y₂, a₂, x₂', q, hmv₂, rfl, rfl, -, -, rfl, rfl, rfl, rfl⟩ |
      ⟨x₁, x₂, old, p₂, e₁, y₁, a₁, x₁', hmv₁, rfl, rfl, -, -, -, -, rfl, rfl, rfl, rfl⟩ |
      ⟨x₁, x₂, new, e₂, y₂, a₂, x₂', hmv₂, rfl, rfl, -, -, -, rfl, rfl, rfl, rfl⟩
    · simp only [parWp, ParPhase.isJoint₁, Bool.not_false, Bool.and_true] at hw
      have h := he₁.land_time _ hmv₁ hw
      simp only [hw, ite_true]
      cases q <;> simp [parTime, parEventTime, ParPhase.after₁, h]
    · simp only [parWp] at hw
      have h := he₂.land_time _ hmv₂ hw
      simp only [hw, ite_true]
      cases q <;> simp [parTime, parEventTime, ParPhase.after₂, h]
    · simp [parWp, ParPhase.isJoint₁] at hw
    · simp only [parWp] at hw
      have h := he₂.land_time _ hmv₂ hw
      simp [hw, parTime, parEventTime, h]
  · rintro ⟨src, e, y, a, dst⟩ hmv hw p hp
    change parWp G₁ G₂ e y = false at hw
    change (parPre G₁ G₂ t₁ τ₁ τ₂ dst).Charges p at hp
    rcases parA_isMove_cases hm hmv with
      ⟨x₁, x₂, e₁, y₁, a₁, x₁', q, hmv₁, rfl, rfl, -, -, rfl, rfl, rfl, rfl⟩ |
      ⟨x₁, x₂, e₂, y₂, a₂, x₂', q, hmv₂, rfl, rfl, -, -, rfl, rfl, rfl, rfl⟩ |
      ⟨x₁, x₂, old, p₂, e₁, y₁, a₁, x₁', hmv₁, rfl, rfl, -, -, -, -, rfl, rfl, rfl, rfl⟩ |
      ⟨x₁, x₂, new, e₂, y₂, a₂, x₂', hmv₂, rfl, rfl, -, -, -, rfl, rfl, rfl, rfl⟩
    · simp only [parWp, ParPhase.isJoint₁, Bool.not_false, Bool.and_true] at hw
      simp only [hw, Bool.false_eq_true, ite_false] at hp
      obtain ⟨p', hp', rfl⟩ := FinDist.charges_map_iff.1 hp
      simp [parEventTime, he₁.keep _ hmv₁ hw p' hp']
    · simp only [parWp] at hw
      simp only [hw, Bool.false_eq_true, ite_false] at hp
      obtain ⟨p', hp', rfl⟩ := FinDist.charges_map_iff.1 hp
      simp [parEventTime, he₂.keep _ hmv₂ hw p' hp']
    · by_cases hw₁ : G₁.wp e₁ y₁ = true
      · simp only [hw₁, ite_true, parPre] at hp
        split_ifs at hp with hg
        · rw [FinDist.Charges.of_pure hp]
          simp [parEventTime, he₁.land_time _ hmv₁ hw₁]
        · exact absurd hp (FinDist.not_charges_zero _)
      · simp only [Bool.not_eq_true] at hw₁
        simp only [hw₁, Bool.false_eq_true, ite_false, parPre] at hp
        split_ifs at hp with hg
        · obtain ⟨p', hp', rfl⟩ := FinDist.charges_map_iff.1 hp
          simp [parEventTime, he₁.keep _ hmv₁ hw₁ p' hp']
        · exact absurd hp (FinDist.not_charges_zero _)
    · simp only [parWp] at hw
      simp only [hw, Bool.false_eq_true, ite_false, parPre] at hp
      split_ifs at hp with hg
      · obtain ⟨p', hp', rfl⟩ := FinDist.charges_map_iff.1 hp
        simp [parEventTime, he₂.keep _ hmv₂ hw p' hp']
      · exact absurd hp (FinDist.not_charges_zero _)

end EventTimes


/-! ### Waits of 0 or 1 units of time along the histories of the race product -/

section Unit

/-- The later of two integers, each kept or moved one unit later, is kept or moved one unit
later.

* `a`, `a'`, `b`, `b'`: integers
* `ha`: `a' = a ∨ a' = a + 1`
* `hb`: `b' = b ∨ b' = b + 1`

The result is `max a' b' = max a b ∨ max a' b' = max a b + 1`. -/
private theorem parSGT_max_unit {a a' b b' : ℤ} (ha : a' = a ∨ a' = a + 1)
    (hb : b' = b ∨ b' = b + 1) : max a' b' = max a b ∨ max a' b' = max a b + 1 := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> omega

variable {D : Type} [Ring K] [LinearOrder K] [IsStrictOrderedRing K] [DecidableEq X₁]
  [DecidableEq X₂] [NoWait D] {G₁ : EventGameForm S₁ X₁ K D} {G₂ : EventGameForm S₂ X₂ K D}
  {μ : S₁.M → S₂.M} {κ : S₂.M → S₁.M} {fixed : K → D} {t₁ τ₁ : X₁ → ℤ} {t₂ τ₂ : X₂ → ℤ}

omit [Ring K] [LinearOrder K] [IsStrictOrderedRing K] [DecidableEq X₁] [DecidableEq X₂] in
/-- **The invariant of the times stored in a joint event**: in component 1's part the state shown
is at the time of the stored state before the instant; between and in component 2's part the
stored landing of component 1 is at the time of the state shown or one unit later.

* `S₁`, `S₂`, `X₁`, `X₂`: the signatures and the states of the two components
* `t₁`: the integer times of component 1
* `x`: the product state

The result is a proposition. -/
private def parSGT_timeInv (t₁ : X₁ → ℤ) (x : ParState S₁ S₂ X₁ X₂) : Prop :=
  match x.2.2 with
  | .joint₁ old _ => t₁ x.1 = t₁ old
  | .jointMid new _ => t₁ new = t₁ x.1 ∨ t₁ new = t₁ x.1 + 1
  | .joint₂ new => t₁ new = t₁ x.1 ∨ t₁ new = t₁ x.1 + 1
  | _ => True

omit [DecidableEq X₁] [DecidableEq X₂] in
/-- The time of the product, with the times cast into the scalars, is the cast of the later of the
integer times of the components outside component 1's part of a joint event (the form in which
`parA_isMove_cases` gives it).

* `S₁`, `S₂`, `X₁`, `X₂`, `K`: the signatures, the component states and the scalars
* `[Ring K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: an ordered ring, in which the cast of
  integers is injective and monotone
* `t₁`, `t₂`: the integer times of the two components
* `x`: the product state
* `x₁`, `x₂`: two component states
* `h`: the time of `x`, with the cast times, is the later of the cast times of `x₁` and `x₂`

The result is `parTime t₁ t₂ x = max (t₁ x₁) (t₂ x₂)`. -/
private theorem parSGT_parTime_int {x : ParState S₁ S₂ X₁ X₂} {x₁ : X₁} {x₂ : X₂}
    (h : parTime (fun x => (t₁ x : K)) (fun x => (t₂ x : K)) x
      = max ((t₁ x₁ : ℤ) : K) ((t₂ x₂ : ℤ) : K)) :
    parTime t₁ t₂ x = max (t₁ x₁) (t₂ x₂) := by
  rw [parTime_cast, ← Int.cast_max] at h
  exact_mod_cast h

omit [IsStrictOrderedRing K] in
/-- **Every move of the race product keeps the invariant of the stored times**, if the sub-moves
of component 1 keep its time and its moves that end an event last 0 or 1 units.

* `S₁`, `S₂`, `X₁`, `X₂`, `K`, `D`: the signatures, the component states, the scalars and the
  laws of waiting times
* `[Ring K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`, `[DecidableEq X₁]`,
  `[DecidableEq X₂]`, `[NoWait D]`: as in `parA`, with an ordered ring
* `G₁`, `G₂`, `μ`, `κ`, `fixed`: the data of `parA`
* `t₁`, `τ₁`, `t₂`, `τ₂`: the integer times and event times, cast into the scalars in the product
* `hm`: every owner of a draw of `G₂` is matched back to itself (`ParMatched`)
* `hs₁`: a sub-move of `G₁` keeps the time `t₁`
* `hu₁`: a move of `G₁` that ends an event lasts 0 or 1 units of `t₁`
* `m`: a move of the product
* `h`: `m` is a move of the product with the cast times
* `hs`: its source satisfies the invariant

The result is that its landing state satisfies the invariant. -/
private theorem parSGT_timeInv_move (hm : ParMatched G₂ μ κ)
    (hs₁ : ∀ m, G₁.IsMove m → G₁.wp m.e m.y = false → t₁ m.dst = t₁ m.src)
    (hu₁ : ∀ m, G₁.IsMove m → G₁.wp m.e m.y = true →
      t₁ m.dst = t₁ m.src ∨ t₁ m.dst = t₁ m.src + 1)
    {m : Move (GameSig.par S₁ S₂ κ) (ParState S₁ S₂ X₁ X₂)}
    (h : (G₁.parA G₂ μ κ fixed (fun x => (t₁ x : K)) (fun x => (τ₁ x : K))
      (fun x => (t₂ x : K)) fun x => (τ₂ x : K)).IsMove m)
    (hs : parSGT_timeInv t₁ m.src) : parSGT_timeInv t₁ m.dst := by
  obtain ⟨src, e, y, a, dst⟩ := m
  have hpre : (parPre G₁ G₂ (fun x => (t₁ x : K)) (fun x => (τ₁ x : K)) (fun x => (τ₂ x : K))
      src).Charges (e, y) := h.1
  rcases parA_isMove_cases hm h with
    ⟨x₁, x₂, e₁, y₁, a₁, x₁', q, hmv, rfl, rfl, -, -, rfl, rfl, rfl, rfl⟩ |
    ⟨x₁, x₂, e₂, y₂, a₂, x₂', q, hmv, rfl, rfl, -, -, rfl, rfl, rfl, rfl⟩ |
    ⟨x₁, x₂, old, p₂, e₁, y₁, a₁, x₁', hmv, rfl, rfl, -, -, -, -, rfl, rfl, rfl, rfl⟩ |
    ⟨x₁, x₂, new, e₂, y₂, a₂, x₂', hmv, rfl, rfl, -, -, -, rfl, rfl, rfl, rfl⟩
  · split <;> cases q <;> trivial
  · split <;> cases q <;> trivial
  · have hold : t₁ src.1 = t₁ old := by
      rcases parSGT_pre_joint₁ hpre with hold | hφ
      · rw [hold]
      · obtain ⟨s₁, s₂, φ⟩ := src
        simp only at hφ
        subst hφ
        exact hs
    by_cases hw : G₁.wp e₁ y₁ = true
    · rw [ite_eq_left hw]
      show t₁ x₁' = t₁ old ∨ t₁ x₁' = t₁ old + 1
      rw [← hold]
      exact hu₁ _ hmv hw
    · rw [ite_eq_right hw]
      show t₁ x₁' = t₁ old
      rw [← hold]
      exact hs₁ _ hmv (by simpa using hw)
  · have hnew : t₁ new = t₁ src.1 ∨ t₁ new = t₁ src.1 + 1 := by
      obtain ⟨s₁, s₂, φ⟩ := src
      rcases parSGT_pre_joint₂ hpre with ⟨p, hφ⟩ | hφ <;> simp only at hφ <;> subst hφ <;>
        exact hs
    split
    · trivial
    · exact hnew

/-- **Waits of 0 or 1 units of time along the histories of the race product**: if the sub-moves of
component 1 keep its integer time and the moves of both components that end an event last 0 or 1
units, then along every history of the product from a start state (`parStart`) every move that
ends an event lasts 0 or 1 units of the time `parTime` of the product.  At states that no start
state reaches it can last longer (`not_parAIsTick` in the trial of the products on the Tick
domain).

* `S₁`, `S₂`, `X₁`, `X₂`, `K`, `D`: the signatures, the component states, the scalars and the
  laws of waiting times
* `[Ring K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`, `[DecidableEq X₁]`,
  `[DecidableEq X₂]`, `[NoWait D]`: as in `parA`, with an ordered ring
* `G₁`, `G₂`, `μ`, `κ`, `fixed`: the data of `parA`
* `t₁`, `τ₁`, `t₂`, `τ₂`: the integer times and event times, cast into the scalars in the product
* `hm`: every owner of a draw of `G₂` is matched back to itself (`ParMatched`)
* `hs₁`: a sub-move of `G₁` keeps the time `t₁`
* `hu₁`, `hu₂`: a move of `G₁`, of `G₂`, that ends an event lasts 0 or 1 units of `t₁`, of `t₂`
* `x`: a start state of the product
* `hx`: `parStart x = true`
* `l`: the moves of the history before its last move
* `m`: its last move
* `hl`: `l ++ [m]` is a history of the product from `x`
* `hw`: `m` ends an event of the product

The result is `parTime t₁ t₂ m.dst = parTime t₁ t₂ m.src ∨
parTime t₁ t₂ m.dst = parTime t₁ t₂ m.src + 1`. -/
theorem parA_unit_of_history (hm : ParMatched G₂ μ κ)
    (hs₁ : ∀ m, G₁.IsMove m → G₁.wp m.e m.y = false → t₁ m.dst = t₁ m.src)
    (hu₁ : ∀ m, G₁.IsMove m → G₁.wp m.e m.y = true →
      t₁ m.dst = t₁ m.src ∨ t₁ m.dst = t₁ m.src + 1)
    (hu₂ : ∀ m, G₂.IsMove m → G₂.wp m.e m.y = true →
      t₂ m.dst = t₂ m.src ∨ t₂ m.dst = t₂ m.src + 1)
    (x : ParState S₁ S₂ X₁ X₂) (hx : parStart x = true)
    (l : List (Move (GameSig.par S₁ S₂ κ) (ParState S₁ S₂ X₁ X₂)))
    (m : Move (GameSig.par S₁ S₂ κ) (ParState S₁ S₂ X₁ X₂))
    (hl : (G₁.parA G₂ μ κ fixed (fun x => (t₁ x : K)) (fun x => (τ₁ x : K))
      (fun x => (t₂ x : K)) fun x => (τ₂ x : K)).IsHistory x (l ++ [m]))
    (hw : (G₁.parA G₂ μ κ fixed (fun x => (t₁ x : K)) (fun x => (τ₁ x : K))
      (fun x => (t₂ x : K)) fun x => (τ₂ x : K)).wp m.e m.y = true) :
    parTime t₁ t₂ m.dst = parTime t₁ t₂ m.src ∨
      parTime t₁ t₂ m.dst = parTime t₁ t₂ m.src + 1 := by
  -- the invariant holds at every state of the history
  have inv : ∀ (l : List (Move (GameSig.par S₁ S₂ κ) (ParState S₁ S₂ X₁ X₂)))
      (z : ParState S₁ S₂ X₁ X₂),
      (G₁.parA G₂ μ κ fixed (fun x => (t₁ x : K)) (fun x => (τ₁ x : K))
        (fun x => (t₂ x : K)) fun x => (τ₂ x : K)).IsHistory z l → parSGT_timeInv t₁ z →
      ∀ m ∈ l, (G₁.parA G₂ μ κ fixed (fun x => (t₁ x : K)) (fun x => (τ₁ x : K))
        (fun x => (t₂ x : K)) fun x => (τ₂ x : K)).IsMove m ∧ parSGT_timeInv t₁ m.src := by
    intro l
    induction l with
    | nil => intro _ _ _ m hm; exact absurd hm List.not_mem_nil
    | cons m' l ih =>
      rintro z ⟨hsrc, hm', hl⟩ hz m hmem
      have hz' : parSGT_timeInv t₁ m'.src := hsrc ▸ hz
      rcases List.mem_cons.1 hmem with rfl | hmem
      · exact ⟨hm', hz'⟩
      · exact ih m'.dst hl (parSGT_timeInv_move hm hs₁ hu₁ hm' hz') m hmem
  have hx' : parSGT_timeInv t₁ x := by
    obtain ⟨x₁, x₂, φ⟩ := x
    cases φ <;> simp_all [parStart, ParPhase.isStart, parSGT_timeInv]
  obtain ⟨hmv, hsrc⟩ := inv _ x hl hx' m (by simp)
  obtain ⟨src, e, y, a, dst⟩ := m
  change parWp G₁ G₂ e y = true at hw
  rcases parA_isMove_cases hm hmv with
    ⟨x₁, x₂, e₁, y₁, a₁, x₁', q, hmv₁, rfl, rfl, -, ht, rfl, rfl, rfl, rfl⟩ |
    ⟨x₁, x₂, e₂, y₂, a₂, x₂', q, hmv₂, rfl, rfl, -, ht, rfl, rfl, rfl, rfl⟩ |
    ⟨x₁, x₂, old, p₂, e₁, y₁, a₁, x₁', hmv₁, rfl, rfl, -, -, -, -, rfl, rfl, rfl, rfl⟩ |
    ⟨x₁, x₂, new, e₂, y₂, a₂, x₂', hmv₂, rfl, rfl, -, -, ht, rfl, rfl, rfl, rfl⟩
  · simp only [parWp, ParPhase.isJoint₁, Bool.not_false, Bool.and_true] at hw
    rw [parSGT_parTime_int ht, ite_eq_left hw]
    have h₁ := hu₁ _ hmv₁ hw
    cases q <;>
      simpa [parTime, ParPhase.after₁] using parSGT_max_unit h₁ (Or.inl rfl)
  · simp only [parWp] at hw
    rw [parSGT_parTime_int ht, ite_eq_left hw]
    have h₂ := hu₂ _ hmv₂ hw
    cases q <;>
      simpa [parTime, ParPhase.after₂] using parSGT_max_unit (Or.inl rfl) h₂
  · simp [parWp, ParPhase.isJoint₁] at hw
  · simp only [parWp] at hw
    rw [parSGT_parTime_int ht, ite_eq_left hw]
    have hnew : t₁ new = t₁ src.1 ∨ t₁ new = t₁ src.1 + 1 := by
      have hpre : (parPre G₁ G₂ (fun x => (t₁ x : K)) (fun x => (τ₁ x : K))
          (fun x => (τ₂ x : K)) src).Charges (Sum.inr e₂, (src.1, y₂, .joint₂ new)) := hmv.1
      obtain ⟨s₁, s₂, φ⟩ := src
      rcases parSGT_pre_joint₂ hpre with ⟨p, hφ⟩ | hφ <;> simp only at hφ <;> subst hφ <;>
        exact hsrc
    simpa [parTime] using parSGT_max_unit hnew (hu₂ _ hmv₂ hw)

end Unit

end EventGameForm

end SafeAgents
