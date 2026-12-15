import SafeAgents.Models.Domains.Tick

/-!
# The parallel products on the Tick domain

The race product `parA` of two members of the Tick domain, along a matching that sends the robot to
the robot and the counted humans to the counted humans, with the time `parTime` (the later of the
two component times) and the event time of the winner (`parEventTime`). The synchronous product
with the first component's clock, `EventGameForm.syncProd`, is not in this file but in
`SafeAgents/Models/Domains/Operations.lean`. The statements not yet proved are trial statements.

Moved from `Trial/Parallel/TickProduct.lean` in Phase A, step 1 (`notes/phase-a-move.md`), with
names, statements, proofs and documentation comments unchanged. Specification:
`notes/tick-domain.md`, Sections 1.3 and 2.6.
-/

namespace SafeAgents

variable {S₁ S₂ : GameSig} {Γ₁ Γ₂ X₁ X₂ K : Type}

/-! ### Start states and event times of the product -/

namespace ParPhase

variable {E₁ Y₁ E₂ Y₂ : Type}

/-- The phases at which an event of the product starts: no event is under way (`fresh`, `pend₁`,
`pend₂`).

* `E₁`, `Y₁`, `E₂`, `Y₂`: the event types and states of the two components

The result is a function from phases to Booleans. -/
def isStart : ParPhase E₁ Y₁ E₂ Y₂ → Bool
  | fresh => true
  | pend₁ _ => true
  | pend₂ _ => true
  | _ => false

/-- The phase at which both components draw afresh: `true` exactly at `fresh`.

* `E₁`, `Y₁`, `E₂`, `Y₂`: the event types and states of the two components

The result is a function from phases to Booleans. -/
def isFresh : ParPhase E₁ Y₁ E₂ Y₂ → Bool
  | fresh => true
  | _ => false

end ParPhase

/-- **The start states of the product**: the phases `fresh`, `pend₁`, `pend₂`.

* `S₁`, `S₂`, `X₁`, `X₂`: the signatures and the states of the two components
* `x`: the product state

The result is a Boolean. -/
def parStart (x : ParState S₁ S₂ X₁ X₂) : Bool := x.2.2.isStart

/-- The start states of the product at which no draw is pending and both components are at start
states.

* `S₁`, `S₂`, `X₁`, `X₂`: the signatures and the states of the two components
* `start₁`, `start₂`: the start states of the two components
* `x`: the product state

The result is a Boolean. -/
def parFreshStart (start₁ : X₁ → Bool) (start₂ : X₂ → Bool) (x : ParState S₁ S₂ X₁ X₂) : Bool :=
  start₁ x.1 && start₂ x.2.1 && x.2.2.isFresh

/-- **The event time of a pre-event state of the product**: the winner's event time against the
other component's time; in component 1's part of a joint event the later of the two event times;
in component 2's part the later of component 1's landing time and component 2's event time.

* `S₁`, `S₂`, `X₁`, `X₂`, `K`: the signatures, the component states and the scalars
* `[LinearOrder K]`: the maximum of times
* `t₁`, `τ₁`: the times and event times of component 1
* `t₂`, `τ₂`: the times and event times of component 2
* `y`: the pre-event state of the product

The result is an element of `K`. -/
def parEventTime [LinearOrder K] (t₁ τ₁ : X₁ → K) (t₂ τ₂ : X₂ → K)
    (y : ParState S₁ S₂ X₁ X₂) : K :=
  match y.2.2 with
  | .in₂ _ => max (t₁ y.1) (τ₂ y.2.1)
  | .joint₁ _ p => max (τ₁ y.1) (τ₂ p.2)
  | .jointMid new p => max (t₁ new) (τ₂ p.2)
  | .joint₂ new => max (t₁ new) (τ₂ y.2.1)
  | _ => max (τ₁ y.1) (t₂ y.2.1)

section Cast

variable [Ring K] [LinearOrder K] [IsStrictOrderedRing K]

/-- The time of the product commutes with the cast of integer times.

* `S₁`, `S₂`, `X₁`, `X₂`, `K`: the signatures, the component states and the scalars
* `[Ring K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: an ordered ring, in which the cast
  keeps the order
* `t₁`, `t₂`: the integer times of the two components
* `x`: the product state

The result is the equality of `parTime` of the cast times with the cast of `parTime`. -/
theorem parTime_cast (t₁ : X₁ → ℤ) (t₂ : X₂ → ℤ) (x : ParState S₁ S₂ X₁ X₂) :
    parTime (fun x => (t₁ x : K)) (fun x => (t₂ x : K)) x = ((parTime t₁ t₂ x : ℤ) : K) := by
  obtain ⟨x₁, x₂, φ⟩ := x
  cases φ <;> simp [parTime]

/-- The event time of the product commutes with the cast of integer times.

* `S₁`, `S₂`, `X₁`, `X₂`, `K`: the signatures, the component states and the scalars
* `[Ring K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: an ordered ring
* `t₁`, `τ₁`: the integer times and event times of component 1
* `t₂`, `τ₂`: the integer times and event times of component 2
* `y`: the pre-event state of the product

The result is the equality of `parEventTime` of the cast times with the cast of `parEventTime`. -/
theorem parEventTime_cast (t₁ τ₁ : X₁ → ℤ) (t₂ τ₂ : X₂ → ℤ) (y : ParState S₁ S₂ X₁ X₂) :
    parEventTime (fun x => (t₁ x : K)) (fun x => (τ₁ x : K)) (fun x => (t₂ x : K))
        (fun x => (τ₂ x : K)) y = ((parEventTime t₁ τ₁ t₂ τ₂ y : ℤ) : K) := by
  obtain ⟨y₁, y₂, φ⟩ := y
  cases φ <;> simp [parEventTime]

end Cast

/-- **The parallel product of two world models with integer times**, cast into the scalars.

* `S₁`, `S₂`, `X₁`, `X₂`, `K`: the signatures, the component states and the scalars
* `[Ring K]`, `[LinearOrder K]`, `[DecidableEq X₁]`, `[DecidableEq X₂]`: as in `WorldModel.par`
* `W₁`, `W₂`: the world models of the two components
* `μ`, `κ`: the matching
* `t₁`, `τ₁`: the integer times and event times of component 1
* `t₂`, `τ₂`: the integer times and event times of component 2

The result is `WorldModel.par` with the times cast to `K`. -/
abbrev WorldModel.parZ [Ring K] [LinearOrder K] [DecidableEq X₁] [DecidableEq X₂]
    (W₁ : WorldModel S₁ X₁ K) (W₂ : WorldModel S₂ X₂ K) (μ : S₁.M → S₂.M) (κ : S₂.M → S₁.M)
    (t₁ τ₁ : X₁ → ℤ) (t₂ τ₂ : X₂ → ℤ) :
    WorldModel (GameSig.par S₁ S₂ κ) (ParState S₁ S₂ X₁ X₂) K :=
  W₁.par W₂ μ κ (fun x => (t₁ x : K)) (fun x => (τ₁ x : K)) (fun x => (t₂ x : K))
    fun x => (τ₂ x : K)

/-! ### The draws and the start states of the race product -/

/-- The empty law charges no point.

* `K`: the scalars
* `[Zero K]`: the 0 that "charged" refers to
* `α`: the points
* `a`: a point

The result is `¬ FinDist.zero.Charges a`. -/
theorem FinDist.not_charges_zero [Zero K] {α : Type} (a : α) :
    ¬ (FinDist.zero : FinDist K α).Charges a := by
  rintro ⟨w, hw, -⟩
  simp [FinDist.zero] at hw

/-- **A point charged by a race** is a win of one side or a tie.

* `K`: the scalars
* `[Semiring K]`, `[LinearOrder K]`: the arithmetic of the weights and the order of the times
* `α`, `β`, `γ`: the draws of each law and the outcomes
* `d₁`, `d₂`, `τ₁`, `τ₂`, `win₁`, `win₂`, `tie`: the data of `FinDist.race`
* `c`: an outcome
* `h`: the hypothesis that the race charges `c`

The result is that `c` is `win₁ a q`, `win₂ b q` or `tie a b` for some draws. -/
theorem FinDist.race_charges [Semiring K] [LinearOrder K] {α β γ : Type} {d₁ : FinDist K α}
    {d₂ : FinDist K β} {τ₁ : α → K} {τ₂ : β → K} {win₁ : α → Option β → γ}
    {win₂ : β → Option α → γ} {tie : α → β → γ} {c : γ}
    (h : (FinDist.race d₁ d₂ τ₁ τ₂ win₁ win₂ tie).Charges c) :
    (∃ a q, c = win₁ a q) ∨ (∃ b q, c = win₂ b q) ∨ ∃ a b, c = tie a b := by
  unfold FinDist.race at h
  split_ifs at h
  · obtain ⟨b, -, rfl⟩ := FinDist.charges_map_iff.1 h
    exact Or.inr (Or.inl ⟨b, none, rfl⟩)
  · obtain ⟨a, -, rfl⟩ := FinDist.charges_map_iff.1 h
    exact Or.inl ⟨a, none, rfl⟩
  · obtain ⟨p, -, rfl⟩ := FinDist.charges_map_iff.1 h
    split_ifs
    · exact Or.inl ⟨p.1, some p.2, rfl⟩
    · exact Or.inr (Or.inl ⟨p.2, some p.1, rfl⟩)
    · exact Or.inr (Or.inr ⟨p.1, p.2, rfl⟩)

namespace EventGameForm

section Draws

variable {D : Type} [Ring K] [LinearOrder K] [DecidableEq X₁] [DecidableEq X₂]
  {G₁ : EventGameForm S₁ X₁ K D} {G₂ : EventGameForm S₂ X₂ K D} {t₁ τ₁ : X₁ → K} {τ₂ : X₂ → K}

/-- **The draws of the product are inside events**: a draw of component 1 has a phase `in₁` or
`joint₁`, a draw of component 2 a phase `in₂` or `joint₂`.

* `S₁`, `S₂`, `X₁`, `X₂`, `K`, `D`: the signatures, the component states, the scalars and the
  laws of waiting times
* `[Ring K]`, `[LinearOrder K]`, `[DecidableEq X₁]`, `[DecidableEq X₂]`: as in `parPre`
* `G₁`, `G₂`: the two forms
* `t₁`, `τ₁`: the times and event times of component 1
* `τ₂`: the event times of component 2
* `x`: a product state
* `p`: a draw (event type, pre-event state)
* `h`: the hypothesis that `parPre` charges `p` at `x`

The result is the disjunction of the four cases. -/
theorem parPre_charges {x : ParState S₁ S₂ X₁ X₂}
    {p : (S₁.E ⊕ S₂.E) × ParState S₁ S₂ X₁ X₂} (h : (parPre G₁ G₂ t₁ τ₁ τ₂ x).Charges p) :
    (∃ e q, p.1 = .inl e ∧ p.2.2.2 = .in₁ q) ∨
    (∃ e old p₂, p.1 = .inl e ∧ p.2.2.2 = .joint₁ old p₂) ∨
    (∃ e q, p.1 = .inr e ∧ p.2.2.2 = .in₂ q) ∨
    (∃ e new, p.1 = .inr e ∧ p.2.2.2 = .joint₂ new) := by
  obtain ⟨x₁, x₂, φ⟩ := x
  cases φ with
  | in₁ q =>
    obtain ⟨a, -, rfl⟩ := FinDist.charges_map_iff.1 h
    exact Or.inl ⟨a.1, q, rfl, rfl⟩
  | in₂ q =>
    obtain ⟨a, -, rfl⟩ := FinDist.charges_map_iff.1 h
    exact Or.inr (Or.inr (Or.inl ⟨a.1, q, rfl, rfl⟩))
  | joint₁ old p₂ =>
    simp only [parPre] at h
    split_ifs at h
    · obtain ⟨a, -, rfl⟩ := FinDist.charges_map_iff.1 h
      exact Or.inr (Or.inl ⟨a.1, old, p₂, rfl, rfl⟩)
    · exact absurd h (FinDist.not_charges_zero _)
  | jointMid new p₂ =>
    simp only [parPre] at h
    split_ifs at h
    · rw [FinDist.Charges.of_pure h]
      exact Or.inr (Or.inr (Or.inr ⟨p₂.1, new, rfl, rfl⟩))
    · exact absurd h (FinDist.not_charges_zero _)
  | joint₂ new =>
    simp only [parPre] at h
    split_ifs at h
    · obtain ⟨a, -, rfl⟩ := FinDist.charges_map_iff.1 h
      exact Or.inr (Or.inr (Or.inr ⟨a.1, new, rfl, rfl⟩))
    · exact absurd h (FinDist.not_charges_zero _)
  | fresh =>
    rcases FinDist.race_charges h with ⟨a, q, rfl⟩ | ⟨b, q, rfl⟩ | ⟨a, b, rfl⟩
    · exact Or.inl ⟨a.1, q, rfl, rfl⟩
    · exact Or.inr (Or.inr (Or.inl ⟨b.1, q, rfl, rfl⟩))
    · exact Or.inr (Or.inl ⟨a.1, x₁, b, rfl, rfl⟩)
  | pend₁ p₁ =>
    rcases FinDist.race_charges h with ⟨a, q, rfl⟩ | ⟨b, q, rfl⟩ | ⟨a, b, rfl⟩
    · exact Or.inl ⟨a.1, q, rfl, rfl⟩
    · exact Or.inr (Or.inr (Or.inl ⟨b.1, q, rfl, rfl⟩))
    · exact Or.inr (Or.inl ⟨a.1, x₁, b, rfl, rfl⟩)
  | pend₂ p₂ =>
    rcases FinDist.race_charges h with ⟨a, q, rfl⟩ | ⟨b, q, rfl⟩ | ⟨a, b, rfl⟩
    · exact Or.inl ⟨a.1, q, rfl, rfl⟩
    · exact Or.inr (Or.inr (Or.inl ⟨b.1, q, rfl, rfl⟩))
    · exact Or.inr (Or.inl ⟨a.1, x₁, b, rfl, rfl⟩)

variable [NoWait D] {μ : S₁.M → S₂.M} {κ : S₂.M → S₁.M} {fixed : K → D} {t₂ : X₂ → K}

/-- **The start states of the race product** are the phases `fresh`, `pend₁`, `pend₂`: a move
that ends an event of the product lands at one, a move inside an event does not.

* `S₁`, `S₂`, `X₁`, `X₂`, `K`, `D`: the signatures, the component states, the scalars and the
  laws of waiting times
* `[Ring K]`, `[LinearOrder K]`, `[DecidableEq X₁]`, `[DecidableEq X₂]`: as in `parA`
* `G₁`, `G₂`: the two forms
* `t₁`, `τ₁`: the times and event times of component 1
* `τ₂`: the event times of component 2
* `[NoWait D]`: the law of no wait in `D`
* `μ`, `κ`: the matching
* `fixed`: the law of a fixed duration
* `t₂`: the times of component 2

The result is `StartStates parStart` of `G₁.parA G₂ μ κ fixed t₁ τ₁ t₂ τ₂`. -/
theorem parA_startStates :
    (G₁.parA G₂ μ κ fixed t₁ τ₁ t₂ τ₂).StartStates parStart := by
  have key : ∀ m : Move (GameSig.par S₁ S₂ κ) (ParState S₁ S₂ X₁ X₂),
      (G₁.parA G₂ μ κ fixed t₁ τ₁ t₂ τ₂).IsMove m →
      parStart m.dst = (G₁.parA G₂ μ κ fixed t₁ τ₁ t₂ τ₂).wp m.e m.y := by
    rintro ⟨src, e, ⟨y₁, y₂, φ⟩, a, dst⟩ ⟨hpre, -, hland⟩
    have hp := parPre_charges (G₁ := G₁) (G₂ := G₂) (t₁ := t₁) (τ₁ := τ₁) (τ₂ := τ₂) hpre
    simp only at hp hland ⊢
    rcases hp with ⟨e₁, q, rfl, rfl⟩ | ⟨e₁, old, p₂, rfl, rfl⟩ | ⟨e₂, q, rfl, rfl⟩ |
      ⟨e₂, new, rfl, rfl⟩
    · cases a with
      | inr a => exact absurd hland (FinDist.not_charges_zero _)
      | inl a =>
        obtain ⟨x₁', -, rfl⟩ := FinDist.charges_map_iff.1 hland
        cases hw : G₁.wp e₁ y₁ <;> cases q <;>
          simp [parA, parWp, parStart, ParPhase.isStart, ParPhase.after₁, ParPhase.isJoint₁, hw]
    · cases a with
      | inr a => exact absurd hland (FinDist.not_charges_zero _)
      | inl a =>
        obtain ⟨x₁', -, rfl⟩ := FinDist.charges_map_iff.1 hland
        cases hw : G₁.wp e₁ y₁ <;>
          simp [parA, parWp, parStart, ParPhase.isStart, ParPhase.isJoint₁, hw]
    · cases a with
      | inl a => exact absurd hland (FinDist.not_charges_zero _)
      | inr a =>
        obtain ⟨x₂', -, rfl⟩ := FinDist.charges_map_iff.1 hland
        cases hw : G₂.wp e₂ y₂ <;> cases q <;>
          simp [parA, parWp, parStart, ParPhase.isStart, ParPhase.after₂, hw]
    · cases a with
      | inl a => exact absurd hland (FinDist.not_charges_zero _)
      | inr a =>
        obtain ⟨x₂', -, rfl⟩ := FinDist.charges_map_iff.1 hland
        cases hw : G₂.wp e₂ y₂ <;>
          simp [parA, parWp, parStart, ParPhase.isStart, hw]
  exact ⟨fun m hm hw => (key m hm).trans hw, fun m hm hw => (key m hm).trans hw⟩

end Draws

end EventGameForm

end SafeAgents
