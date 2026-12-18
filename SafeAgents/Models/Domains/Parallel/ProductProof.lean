import SafeAgents.Models.Domains.Parallel.Product

/-!
# The laws of the race product: proofs

The rank law, the time in the state and the well-formedness of the race product `parA`
(`SafeAgents/Models/Domains/Parallel/Product.lean`), stated in `Trial/Parallel/Product.lean` and
moved here with their statements and documentation comments unchanged, except for their status.
The fourth statement of the trial, `WaypointBeforeEnd` of the product from that of the components
and the event times of component 1, is false (`not_parAWaypointBeforeEnd`, in the trial file:
a sub-move of component 1 that goes back in time inside a joint event lands at a terminal state);
the repair beside it, `parA_waypointBeforeEnd_of_timeInState`, asks in addition that the time is
in the state of component 1 (`TimeInState`), so that sub-moves keep the time.

The proofs read the moves of the product through `parA_isMove_cases`: every move of `parA` is a
move of one component, outside a joint event or in one of its two parts, with the rank and the
time of its source those of the parts.  Specification: `notes/parallel-evolution.md`, Sections
2.6 and 10.2; Stage 3, Phase A, wave 11 (helper prefix `parSG`).
-/

namespace SafeAgents

variable {S₁ S₂ : GameSig} {X₁ X₂ K D : Type}

/-- The empty law charges no point (a helper of this file).

* `K`: the scalars
* `[Zero K]`: the 0 that "charged" refers to
* `α`: the points
* `a`: a point

The result is `¬ FinDist.zero.Charges a`. -/
private theorem parSG_not_charges_zero [Zero K] {α : Type} (a : α) :
    ¬ (FinDist.zero : FinDist K α).Charges a := by
  rintro ⟨w, hw, -⟩
  simp [FinDist.zero] at hw

/-- **A point charged by a race** is a win of a charged draw of one side, or a tie of two charged
draws.

* `K`: the scalars
* `[MulZeroClass K]`, `[LinearOrder K]`: the products of the weights and the order of the times
* `α`, `β`, `γ`: the draws of each law and the outcomes
* `d₁`, `d₂`, `τ₁`, `τ₂`, `win₁`, `win₂`, `tie`: the data of `FinDist.race`
* `c`: an outcome
* `h`: the hypothesis that the race charges `c`

The result is that `c` is `win₁ a q` with `d₁` charging `a`, or `win₂ b q` with `d₂` charging
`b`, or `tie a b` with `d₁` charging `a` and `d₂` charging `b`. -/
theorem FinDist.race_charges_draws [MulZeroClass K] [LinearOrder K] {α β γ : Type}
    {d₁ : FinDist K α} {d₂ : FinDist K β} {τ₁ : α → K} {τ₂ : β → K} {win₁ : α → Option β → γ}
    {win₂ : β → Option α → γ} {tie : α → β → γ} {c : γ}
    (h : (FinDist.race d₁ d₂ τ₁ τ₂ win₁ win₂ tie).Charges c) :
    (∃ a q, d₁.Charges a ∧ c = win₁ a q) ∨ (∃ b q, d₂.Charges b ∧ c = win₂ b q) ∨
      ∃ a b, d₁.Charges a ∧ d₂.Charges b ∧ c = tie a b := by
  unfold FinDist.race at h
  split_ifs at h
  · obtain ⟨b, hb, rfl⟩ := FinDist.charges_map_iff.1 h
    exact Or.inr (Or.inl ⟨b, none, hb, rfl⟩)
  · obtain ⟨a, ha, rfl⟩ := FinDist.charges_map_iff.1 h
    exact Or.inl ⟨a, none, ha, rfl⟩
  · obtain ⟨p, hp, rfl⟩ := FinDist.charges_map_iff.1 h
    obtain ⟨ha, hb⟩ := FinDist.Charges.of_prod hp
    split_ifs
    · exact Or.inl ⟨p.1, some p.2, ha, rfl⟩
    · exact Or.inr (Or.inl ⟨p.2, some p.1, hb, rfl⟩)
    · exact Or.inr (Or.inr ⟨p.1, p.2, ha, hb, rfl⟩)

namespace EventGameForm

/-- A well-formed form has at every state a law of draws that is a probability or empty (a helper
of this file).

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times
* `[Semiring K]`, `[PartialOrder K]`, `[WaitWF D]`: as in `WF`
* `G`: the form
* `hG`: `G` is well formed
* `x`: the state

The result is `(G.pre x).IsProb ∨ (G.pre x).entries = []`. -/
private theorem parSG_isProb_or_nil {S : GameSig} {X : Type} [Semiring K] [PartialOrder K]
    [WaitWF D] {G : EventGameForm S X K D} (hG : G.WF) (x : X) :
    (G.pre x).IsProb ∨ (G.pre x).entries = [] := by
  rcases hG.pre_mass x with h | h
  · exact Or.inr (List.isEmpty_iff.1 h)
  · exact Or.inl ⟨hG.pre_nonneg x, h⟩

/-- The image of a law that is a probability or empty is a probability or empty (a helper of this
file).

* `K`: the scalars
* `α`, `β`: the old and the new points
* `[AddMonoid K]`, `[One K]`, `[LE K]`: as in `FinDist.IsProb`
* `d`: the law
* `h`: `d` is a probability or empty
* `g`: the map

The result is `(d.map g).IsProb ∨ (d.map g).entries = []`. -/
private theorem parSG_map_isProb_or_nil [AddMonoid K] [One K] [LE K] {α β : Type}
    {d : FinDist K α} (h : d.IsProb ∨ d.entries = []) (g : α → β) :
    (d.map g).IsProb ∨ (d.map g).entries = [] := by
  rcases h with h | h
  · exact Or.inl (h.map g)
  · exact Or.inr (by simp [FinDist.map, h])

/-- A waypoint move of a form with event times does not go back in time (a helper of this file).

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times
* `[Zero K]`, `[Preorder K]`: the 0 that "charged" refers to, and the order of times
* `G`: the form
* `t`, `τ`: the times and event times
* `he`: `t`, `τ` are event times of `G`
* `x`, `e`, `y`, `a`, `x'`: the move
* `hmv`: it is a move of `G`
* `hw`: it ends an event

The result is `t x ≤ t x'`. -/
private theorem parSG_le_of_wp {S : GameSig} {X : Type} [Zero K] [Preorder K]
    {G : EventGameForm S X K D} {t τ : X → K} (he : EventTimes G t τ) {x : X} {e : S.E} {y : X}
    {a : S.A} {x' : X} (hmv : G.IsMove ⟨x, e, y, a, x'⟩) (hw : G.wp e y = true) : t x ≤ t x' := by
  rw [he.land_time _ hmv hw]
  exact he.not_past _ _ hmv.1

section Moves

variable [Ring K] [LinearOrder K] [DecidableEq X₁] [DecidableEq X₂]
  {G₁ : EventGameForm S₁ X₁ K D} {G₂ : EventGameForm S₂ X₂ K D} {t₁ τ₁ : X₁ → K} {τ₂ : X₂ → K}

omit [DecidableEq X₂] in
/-- A draw of component 1's race law is a draw of its pre-event kernel (a helper of this file).

* `S₁`, `S₂`, `X₁`, `X₂`, `K`, `D`: the signatures, the component states, the scalars and the
  laws of waiting times
* `[Ring K]`, `[LinearOrder K]`, `[DecidableEq X₁]`, `[DecidableEq X₂]`: as in `parLaw₁`
* `G₁`: the first form
* `x`: the product state
* `p`: the draw
* `h`: `parLaw₁ G₁ x` charges `p`

The result is that `G₁.pre x.1` charges `p`. -/
private theorem parSG_law₁_charges {x : ParState S₁ S₂ X₁ X₂} {p : S₁.E × X₁}
    (h : (parLaw₁ G₁ x).Charges p) : (G₁.pre x.1).Charges p := by
  obtain ⟨x₁, x₂, φ⟩ := x
  cases φ <;> simp only [parLaw₁] at h <;> try exact h
  split_ifs at h with hc
  · rwa [FinDist.Charges.of_pure h]
  · exact absurd h (parSG_not_charges_zero _)

omit [DecidableEq X₁] in
/-- A draw of component 2's race law is a draw of its pre-event kernel (a helper of this file).

* `S₁`, `S₂`, `X₁`, `X₂`, `K`, `D`: as in `parLaw₂`
* `[Ring K]`, `[LinearOrder K]`, `[DecidableEq X₁]`, `[DecidableEq X₂]`: as in `parLaw₂`
* `G₂`: the second form
* `x`: the product state
* `p`: the draw
* `h`: `parLaw₂ G₂ x` charges `p`

The result is that `G₂.pre x.2.1` charges `p`. -/
private theorem parSG_law₂_charges {x : ParState S₁ S₂ X₁ X₂} {p : S₂.E × X₂}
    (h : (parLaw₂ G₂ x).Charges p) : (G₂.pre x.2.1).Charges p := by
  obtain ⟨x₁, x₂, φ⟩ := x
  cases φ <;> simp only [parLaw₂] at h <;> try exact h
  split_ifs at h with hc
  · rwa [FinDist.Charges.of_pure h]
  · exact absurd h (parSG_not_charges_zero _)

/-- **The draws of the race product** are draws of the components: a draw `(inl e₁, y)` comes
from a charged draw `(e₁, y.1)` of component 1 at some state, a draw `(inr e₂, y)` from a charged
draw `(e₂, y.2.1)` of component 2 (a helper of this file).

* `S₁`, `S₂`, `X₁`, `X₂`, `K`, `D`: as in `parPre`
* `[Ring K]`, `[LinearOrder K]`, `[DecidableEq X₁]`, `[DecidableEq X₂]`: as in `parPre`
* `G₁`, `G₂`: the two forms
* `t₁`, `τ₁`, `τ₂`: the times and event times of `parPre`
* `x`: the product state
* `p`: the draw
* `h`: `parPre G₁ G₂ t₁ τ₁ τ₂ x` charges `p`

The result is the disjunction of the two cases. -/
private theorem parSG_pre_charges {x : ParState S₁ S₂ X₁ X₂}
    {p : (S₁.E ⊕ S₂.E) × ParState S₁ S₂ X₁ X₂} (h : (parPre G₁ G₂ t₁ τ₁ τ₂ x).Charges p) :
    (∃ e₁ z₁, p.1 = .inl e₁ ∧ (G₁.pre z₁).Charges (e₁, p.2.1)) ∨
      ∃ e₂ z₂, p.1 = .inr e₂ ∧ (G₂.pre z₂).Charges (e₂, p.2.2.1) := by
  obtain ⟨x₁, x₂, φ⟩ := x
  cases φ
  case in₁ q =>
    obtain ⟨c, hc, rfl⟩ := FinDist.charges_map_iff.1 h
    exact Or.inl ⟨c.1, x₁, rfl, hc⟩
  case in₂ q =>
    obtain ⟨c, hc, rfl⟩ := FinDist.charges_map_iff.1 h
    exact Or.inr ⟨c.1, x₂, rfl, hc⟩
  case joint₁ old p₂ =>
    simp only [parPre] at h
    split_ifs at h
    · obtain ⟨c, hc, rfl⟩ := FinDist.charges_map_iff.1 h
      exact Or.inl ⟨c.1, x₁, rfl, hc⟩
    · exact absurd h (parSG_not_charges_zero _)
  case jointMid new p₂ =>
    simp only [parPre] at h
    split_ifs at h with hg
    · rw [FinDist.Charges.of_pure h]
      exact Or.inr ⟨p₂.1, x₂, rfl, hg.1⟩
    · exact absurd h (parSG_not_charges_zero _)
  case joint₂ new =>
    simp only [parPre] at h
    split_ifs at h
    · obtain ⟨c, hc, rfl⟩ := FinDist.charges_map_iff.1 h
      exact Or.inr ⟨c.1, x₂, rfl, hc⟩
    · exact absurd h (parSG_not_charges_zero _)
  all_goals
    simp only [parPre] at h
    rcases FinDist.race_charges_draws h with ⟨c, q, hc, rfl⟩ | ⟨c, q, hc, rfl⟩ |
      ⟨c, c₂, hc, -, rfl⟩
    · exact Or.inl ⟨c.1, x₁, rfl, parSG_law₁_charges hc⟩
    · exact Or.inr ⟨c.1, x₂, rfl, parSG_law₂_charges hc⟩
    · exact Or.inl ⟨c.1, x₁, rfl, parSG_law₁_charges hc⟩

/-- **The law of draws of the race product is a probability or empty**, at every state, when the
components are well formed (a helper of this file).

* `S₁`, `S₂`, `X₁`, `X₂`, `K`, `D`: as in `parPre`
* `[Ring K]`, `[LinearOrder K]`, `[DecidableEq X₁]`, `[DecidableEq X₂]`: as in `parPre`
* `G₁`, `G₂`: the two forms
* `t₁`, `τ₁`, `τ₂`: the times and event times of `parPre`
* `[IsOrderedRing K]`, `[WaitWF D]`: an ordered ring, the well-formedness of laws of waits
* `hG₁`, `hG₂`: the two forms are well formed
* `x`: the product state

The result is that `parPre G₁ G₂ t₁ τ₁ τ₂ x` is a probability or empty. -/
private theorem parSG_parPre_isProb_or_nil [IsOrderedRing K] [WaitWF D] (hG₁ : G₁.WF)
    (hG₂ : G₂.WF) (x : ParState S₁ S₂ X₁ X₂) :
    (parPre G₁ G₂ t₁ τ₁ τ₂ x).IsProb ∨ (parPre G₁ G₂ t₁ τ₁ τ₂ x).entries = [] := by
  obtain ⟨x₁, x₂, φ⟩ := x
  have race : ∀ φ : ParPhase S₁.E X₁ S₂.E X₂,
      (parLaw₁ G₁ (x₁, x₂, φ)).IsProb ∨ (parLaw₁ G₁ (x₁, x₂, φ)).entries = [] →
      (parLaw₂ G₂ (x₁, x₂, φ)).IsProb ∨ (parLaw₂ G₂ (x₁, x₂, φ)).entries = [] →
      (FinDist.race (parLaw₁ G₁ (x₁, x₂, φ)) (parLaw₂ G₂ (x₁, x₂, φ)) (fun p => τ₁ p.2)
        (fun p => τ₂ p.2) (fun p q => (Sum.inl p.1, (p.2, x₂, ParPhase.in₁ q)))
        (fun p q => (Sum.inr p.1, (x₁, p.2, ParPhase.in₂ q)))
        (fun p₁ p₂ => (Sum.inl p₁.1, (p₁.2, x₂, ParPhase.joint₁ x₁ p₂)))).IsProb ∨
      (FinDist.race (parLaw₁ G₁ (x₁, x₂, φ)) (parLaw₂ G₂ (x₁, x₂, φ)) (fun p => τ₁ p.2)
        (fun p => τ₂ p.2) (fun p q => (Sum.inl p.1, (p.2, x₂, ParPhase.in₁ q)))
        (fun p q => (Sum.inr p.1, (x₁, p.2, ParPhase.in₂ q)))
        (fun p₁ p₂ => (Sum.inl p₁.1, (p₁.2, x₂, ParPhase.joint₁ x₁ p₂)))).entries = [] := by
    intro φ h₁ h₂
    by_cases hne : (parLaw₁ G₁ (x₁, x₂, φ)).entries = [] ∧
        (parLaw₂ G₂ (x₁, x₂, φ)).entries = []
    · right
      simp [FinDist.race, FinDist.map, hne.1, hne.2]
    · exact Or.inl (FinDist.race_isProb h₁ h₂ hne _ _ _ _ _)
  have law₁ : ∀ p : S₁.E × X₁,
      (if (G₁.pre x₁).Charges p then FinDist.pure p else FinDist.zero : FinDist K _).IsProb ∨
      (if (G₁.pre x₁).Charges p then FinDist.pure p else FinDist.zero : FinDist K _).entries
        = [] := by
    intro p
    split_ifs
    · exact Or.inl (FinDist.isProb_pure p)
    · exact Or.inr rfl
  have law₂ : ∀ p : S₂.E × X₂,
      (if (G₂.pre x₂).Charges p then FinDist.pure p else FinDist.zero : FinDist K _).IsProb ∨
      (if (G₂.pre x₂).Charges p then FinDist.pure p else FinDist.zero : FinDist K _).entries
        = [] := by
    intro p
    split_ifs
    · exact Or.inl (FinDist.isProb_pure p)
    · exact Or.inr rfl
  cases φ
  case fresh => exact race .fresh (parSG_isProb_or_nil hG₁ x₁) (parSG_isProb_or_nil hG₂ x₂)
  case pend₁ p => exact race (.pend₁ p) (law₁ p) (parSG_isProb_or_nil hG₂ x₂)
  case pend₂ p => exact race (.pend₂ p) (parSG_isProb_or_nil hG₁ x₁) (law₂ p)
  case in₁ q => exact parSG_map_isProb_or_nil (parSG_isProb_or_nil hG₁ x₁) _
  case in₂ q => exact parSG_map_isProb_or_nil (parSG_isProb_or_nil hG₂ x₂) _
  case joint₁ old p₂ =>
    simp only [parPre]
    split_ifs
    · exact parSG_map_isProb_or_nil (parSG_isProb_or_nil hG₁ x₁) _
    · exact Or.inr rfl
  case jointMid new p₂ =>
    simp only [parPre]
    split_ifs
    · exact Or.inl (FinDist.isProb_pure _)
    · exact Or.inr rfl
  case joint₂ new =>
    simp only [parPre]
    split_ifs
    · exact parSG_map_isProb_or_nil (parSG_isProb_or_nil hG₂ x₂) _
    · exact Or.inr rfl

variable [NoWait D] {μ : S₁.M → S₂.M} {κ : S₂.M → S₁.M} {fixed : K → D} {t₂ : X₂ → K}

/-- **The moves of the race product**, in four kinds: a move of component 1 outside a joint
event; a move of component 2 outside a joint event; a move of component 1 in its part of a joint
event (with component 1's state `old` before the instant and component 2's charged draw `p₂`); a
move of component 2 in its part of a joint event (with component 1's landing `new`).  Each is a
move of the component, and the rank and time of the product's source are those of the parts.

* `S₁`, `S₂`, `X₁`, `X₂`, `K`, `D`: the signatures, the component states, the scalars and the
  laws of waiting times
* `[Ring K]`, `[LinearOrder K]`, `[DecidableEq X₁]`, `[DecidableEq X₂]`, `[NoWait D]`: as in
  `parA`
* `G₁`, `G₂`, `μ`, `κ`, `fixed`, `t₁`, `τ₁`, `t₂`, `τ₂`: the data of `parA`
* `hm`: every owner of a draw of `G₂` is matched back to itself (`ParMatched`)
* `src`, `e`, `y`, `a`, `dst`: the source, event type, pre-event state, action and landing
  state of a move
* `h`: `⟨src, e, y, a, dst⟩` is a move of `parA G₁ G₂ μ κ fixed t₁ τ₁ t₂ τ₂`

The result is the disjunction of the four kinds. -/
theorem parA_isMove_cases (hm : ParMatched G₂ μ κ) {src : ParState S₁ S₂ X₁ X₂}
    {e : S₁.E ⊕ S₂.E} {y : ParState S₁ S₂ X₁ X₂} {a : S₁.A ⊕ S₂.A} {dst : ParState S₁ S₂ X₁ X₂}
    (h : (parA G₁ G₂ μ κ fixed t₁ τ₁ t₂ τ₂).IsMove ⟨src, e, y, a, dst⟩) :
    (∃ x₁ x₂ e₁ y₁ a₁ x₁' q, G₁.IsMove ⟨x₁, e₁, y₁, a₁, x₁'⟩ ∧ src.1 = x₁ ∧
      src.2.1 = x₂ ∧ parRank G₁ G₂ src = G₁.rank x₁ + G₂.rank x₂ ∧
      parTime t₁ t₂ src = max (t₁ x₁) (t₂ x₂) ∧ e = .inl e₁ ∧ y = (y₁, x₂, .in₁ q) ∧
      a = .inl a₁ ∧
      dst = if G₁.wp e₁ y₁ then (x₁', x₂, ParPhase.after₁ q) else (x₁', x₂, .in₁ q)) ∨
    (∃ x₁ x₂ e₂ y₂ a₂ x₂' q, G₂.IsMove ⟨x₂, e₂, y₂, a₂, x₂'⟩ ∧ src.1 = x₁ ∧
      src.2.1 = x₂ ∧ parRank G₁ G₂ src = G₁.rank x₁ + G₂.rank x₂ ∧
      parTime t₁ t₂ src = max (t₁ x₁) (t₂ x₂) ∧ e = .inr e₂ ∧ y = (x₁, y₂, .in₂ q) ∧
      a = .inr a₂ ∧
      dst = if G₂.wp e₂ y₂ then (x₁, x₂', ParPhase.after₂ q) else (x₁, x₂', .in₂ q)) ∨
    (∃ x₁ x₂ old p₂ e₁ y₁ a₁ x₁', G₁.IsMove ⟨x₁, e₁, y₁, a₁, x₁'⟩ ∧ src.1 = x₁ ∧
      src.2.1 = x₂ ∧ (G₂.pre x₂).Charges p₂ ∧ t₁ old ≤ t₁ x₁ ∧
      parRank G₁ G₂ src = G₁.rank x₁ + G₂.rank x₂ ∧
      parTime t₁ t₂ src = max (t₁ old) (t₂ x₂) ∧ e = .inl e₁ ∧
      y = (y₁, x₂, .joint₁ old p₂) ∧ a = .inl a₁ ∧
      dst = if G₁.wp e₁ y₁ then (old, x₂, .jointMid x₁' p₂) else (x₁', x₂, .joint₁ old p₂)) ∨
    (∃ x₁ x₂ new e₂ y₂ a₂ x₂', G₂.IsMove ⟨x₂, e₂, y₂, a₂, x₂'⟩ ∧ src.1 = x₁ ∧
      src.2.1 = x₂ ∧ t₁ x₁ ≤ t₁ new ∧ parRank G₁ G₂ src = G₁.rank new + G₂.rank x₂ ∧
      parTime t₁ t₂ src = max (t₁ x₁) (t₂ x₂) ∧ e = .inr e₂ ∧
      y = (x₁, y₂, .joint₂ new) ∧ a = .inr a₂ ∧
      dst = if G₂.wp e₂ y₂ then (new, x₂', .fresh) else (x₁, x₂', .joint₂ new)) := by
  obtain ⟨x₁, x₂, φ⟩ := src
  obtain ⟨hpre, hmenu, hland⟩ := h
  simp only [parA] at hpre hland
  -- the action of a move of component 1, and of component 2
  have act₁ : ∀ e₁ y, a ∈ (parA G₁ G₂ μ κ fixed t₁ τ₁ t₂ τ₂).menuAt (.inl e₁) y →
      ∃ a₁, a = .inl a₁ ∧ a₁ ∈ G₁.menuAt e₁ y.1 := by
    intro e₁ y ha
    simp only [menuAt, infoAt, parA, GameSig.par] at ha
    obtain ⟨a₁, ha₁, rfl⟩ := List.mem_map.1 ha
    exact ⟨a₁, rfl, ha₁⟩
  have act₂ : ∀ z₂ e₂ y, (G₂.pre z₂).Charges (e₂, y.2.1) →
      a ∈ (parA G₁ G₂ μ κ fixed t₁ τ₁ t₂ τ₂).menuAt (.inr e₂) y →
      ∃ a₂, a = .inr a₂ ∧ a₂ ∈ G₂.menuAt e₂ y.2.1 := by
    intro z₂ e₂ y hc ha
    simp only [menuAt, infoAt, parA, GameSig.par] at ha
    obtain ⟨a₂, ha₂, rfl⟩ := List.mem_map.1 ha
    refine ⟨a₂, rfl, ?_⟩
    simp only [menuAt, infoAt]
    rwa [← hm z₂ (e₂, y.2.1) hc]
  -- the four kinds, from the phase of the source
  cases φ
  case in₁ q =>
    simp only [parPre] at hpre
    obtain ⟨p, hp, hpy⟩ := FinDist.charges_map_iff.1 hpre
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpy
    obtain ⟨a₁, rfl, ha₁⟩ := act₁ p.1 _ hmenu
    simp only [parLand] at hland
    obtain ⟨x₁', hx₁', rfl⟩ := FinDist.charges_map_iff.1 hland
    exact Or.inl ⟨x₁, x₂, p.1, p.2, a₁, x₁', q, ⟨hp, ha₁, hx₁'⟩, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl⟩
  case in₂ q =>
    simp only [parPre] at hpre
    obtain ⟨p, hp, hpy⟩ := FinDist.charges_map_iff.1 hpre
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpy
    obtain ⟨a₂, rfl, ha₂⟩ := act₂ x₂ p.1 _ hp hmenu
    simp only [parLand] at hland
    obtain ⟨x₂', hx₂', rfl⟩ := FinDist.charges_map_iff.1 hland
    exact Or.inr (Or.inl ⟨x₁, x₂, p.1, p.2, a₂, x₂', q, ⟨hp, ha₂, hx₂'⟩, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl, rfl⟩)
  case joint₁ old p₂ =>
    simp only [parPre] at hpre
    split_ifs at hpre with hg
    · obtain ⟨p, hp, hpy⟩ := FinDist.charges_map_iff.1 hpre
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpy
      obtain ⟨a₁, rfl, ha₁⟩ := act₁ p.1 _ hmenu
      simp only [parLand] at hland
      obtain ⟨x₁', hx₁', rfl⟩ := FinDist.charges_map_iff.1 hland
      exact Or.inr (Or.inr (Or.inl ⟨x₁, x₂, old, p₂, p.1, p.2, a₁, x₁', ⟨hp, ha₁, hx₁'⟩, rfl,
        rfl, hg.1, hg.2, rfl, rfl, rfl, rfl, rfl, rfl⟩))
    · exact absurd hpre (parSG_not_charges_zero _)
  case jointMid new p₂ =>
    simp only [parPre] at hpre
    split_ifs at hpre with hg
    · have hpy := FinDist.Charges.of_pure hpre
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpy
      obtain ⟨a₂, rfl, ha₂⟩ := act₂ x₂ p₂.1 _ hg.1 hmenu
      simp only [parLand] at hland
      obtain ⟨x₂', hx₂', rfl⟩ := FinDist.charges_map_iff.1 hland
      exact Or.inr (Or.inr (Or.inr ⟨x₁, x₂, new, p₂.1, p₂.2, a₂, x₂', ⟨hg.1, ha₂, hx₂'⟩, rfl,
        rfl, hg.2, rfl, rfl, rfl, rfl, rfl, rfl⟩))
    · exact absurd hpre (parSG_not_charges_zero _)
  case joint₂ new =>
    simp only [parPre] at hpre
    split_ifs at hpre with hg
    · obtain ⟨p, hp, hpy⟩ := FinDist.charges_map_iff.1 hpre
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpy
      obtain ⟨a₂, rfl, ha₂⟩ := act₂ x₂ p.1 _ hp hmenu
      simp only [parLand] at hland
      obtain ⟨x₂', hx₂', rfl⟩ := FinDist.charges_map_iff.1 hland
      exact Or.inr (Or.inr (Or.inr ⟨x₁, x₂, new, p.1, p.2, a₂, x₂', ⟨hp, ha₂, hx₂'⟩, rfl,
        rfl, hg, rfl, rfl, rfl, rfl, rfl, rfl⟩))
    · exact absurd hpre (parSG_not_charges_zero _)
  all_goals
    simp only [parPre] at hpre
    rcases FinDist.race_charges_draws hpre with ⟨p, q, hp, hpy⟩ | ⟨p, q, hp, hpy⟩ |
      ⟨p, p₂, hp, hp₂, hpy⟩
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpy
      have hp' := parSG_law₁_charges hp
      obtain ⟨a₁, rfl, ha₁⟩ := act₁ p.1 _ hmenu
      simp only [parLand] at hland
      obtain ⟨x₁', hx₁', rfl⟩ := FinDist.charges_map_iff.1 hland
      exact Or.inl ⟨x₁, x₂, p.1, p.2, a₁, x₁', q, ⟨hp', ha₁, hx₁'⟩, rfl, rfl, rfl, rfl, rfl,
        rfl, rfl, rfl⟩
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpy
      have hp' := parSG_law₂_charges hp
      obtain ⟨a₂, rfl, ha₂⟩ := act₂ x₂ p.1 _ hp' hmenu
      simp only [parLand] at hland
      obtain ⟨x₂', hx₂', rfl⟩ := FinDist.charges_map_iff.1 hland
      exact Or.inr (Or.inl ⟨x₁, x₂, p.1, p.2, a₂, x₂', q, ⟨hp', ha₂, hx₂'⟩, rfl, rfl, rfl, rfl,
        rfl, rfl, rfl, rfl⟩)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpy
      have hp' := parSG_law₁_charges hp
      have hp₂' := parSG_law₂_charges hp₂
      obtain ⟨a₁, rfl, ha₁⟩ := act₁ p.1 _ hmenu
      simp only [parLand] at hland
      obtain ⟨x₁', hx₁', rfl⟩ := FinDist.charges_map_iff.1 hland
      exact Or.inr (Or.inr (Or.inl ⟨x₁, x₂, x₁, p₂, p.1, p.2, a₁, x₁', ⟨hp', ha₁, hx₁'⟩, rfl,
        rfl, hp₂', le_rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩))

end Moves

section ParA

variable [Ring K] [LinearOrder K] [DecidableEq X₁] [DecidableEq X₂]

variable [NoWait D] (G₁ : EventGameForm S₁ X₁ K D) (G₂ : EventGameForm S₂ X₂ K D)
  (μ : S₁.M → S₂.M) (κ : S₂.M → S₁.M) (fixed : K → D) (t₁ τ₁ : X₁ → K) (t₂ τ₂ : X₂ → K)

/-- **the rank law of the product**, from those of the components; the matching of the second
component's owners makes the product's menus the components' menus

* `S₁`, `S₂`, `X₁`, `X₂`: the signatures and the states of the two components
* `K`, `D`: the scalars and the laws of waiting times
* `[Ring K]`, `[LinearOrder K]`: the times are subtracted and compared (the race)
* `[DecidableEq X₁]`, `[DecidableEq X₂]`: component states are compared (pending draws)
* `[NoWait D]`: the law of no wait in `D`
* `G₁`, `G₂`: the two forms
* `μ`: the match in `S₂` of each mover of the product, whose information it reads there
* `κ`: the owner in the product of each mover of `S₂`
* `fixed`: the law in `D` of a fixed duration
* `t₁`, `τ₁`: the times and event times of component 1
* `t₂`, `τ₂`: the times and event times of component 2
* `hm`: every owner of a draw of `G₂` is matched back to itself (`ParMatched`)
* `h₁`, `h₂`: the rank laws of `G₁` and `G₂`

The result is the rank law of `parA G₁ G₂ μ κ fixed t₁ τ₁ t₂ τ₂` (proved). -/
theorem parA_rankLaw (hm : ParMatched G₂ μ κ) (h₁ : G₁.RankLaw) (h₂ : G₂.RankLaw) :
    (parA G₁ G₂ μ κ fixed t₁ τ₁ t₂ τ₂).RankLaw := by
  rintro ⟨src, e, y, a, dst⟩ hmv
  show parRank G₁ G₂ dst < parRank G₁ G₂ src
  rcases parA_isMove_cases hm hmv with
    ⟨x₁, x₂, e₁, y₁, a₁, x₁', q, hmv₁, -, -, hr, -, -, -, -, rfl⟩ |
    ⟨x₁, x₂, e₂, y₂, a₂, x₂', q, hmv₂, -, -, hr, -, -, -, -, rfl⟩ |
    ⟨x₁, x₂, old, p₂, e₁, y₁, a₁, x₁', hmv₁, -, -, -, -, hr, -, -, -, -, rfl⟩ |
    ⟨x₁, x₂, new, e₂, y₂, a₂, x₂', hmv₂, -, -, -, hr, -, -, -, -, rfl⟩
  · have := h₁ _ hmv₁
    rw [hr]
    split_ifs <;> cases q <;> simp [parRank, ParPhase.after₁] <;> omega
  · have := h₂ _ hmv₂
    rw [hr]
    split_ifs <;> cases q <;> simp [parRank, ParPhase.after₂] <;> omega
  · have := h₁ _ hmv₁
    rw [hr]
    split_ifs <;> simp [parRank] <;> omega
  · have := h₂ _ hmv₂
    rw [hr]
    split_ifs <;> simp [parRank] <;> omega

/-- **the time is in the state of the product**, from the sub-move clauses of the components

* `S₁`, `S₂`, `X₁`, `X₂`: the signatures and the states of the two components
* `K`, `D`: the scalars and the laws of waiting times
* `[Ring K]`, `[LinearOrder K]`: the times are subtracted and compared
* `[DecidableEq X₁]`, `[DecidableEq X₂]`: component states are compared
* `[NoWait D]`: the law of no wait in `D`
* `G₁`, `G₂`: the two forms
* `μ`: the match in `S₂` of each mover of the product
* `κ`: the owner in the product of each mover of `S₂`
* `fixed`: the law in `D` of a fixed duration
* `t₁`, `τ₁`: the times and event times of component 1
* `t₂`, `τ₂`: the times and event times of component 2
* `hm`: every owner of a draw of `G₂` is matched back to itself
* `h₁`, `h₂`: the time is in the states of `G₁` and of `G₂` (`TimeInState`)

The result is `TimeInState fixed (parTime t₁ t₂)` for the product (proved). -/
theorem parA_timeInState (hm : ParMatched G₂ μ κ) (h₁ : G₁.TimeInState fixed t₁)
    (h₂ : G₂.TimeInState fixed t₂) :
    (parA G₁ G₂ μ κ fixed t₁ τ₁ t₂ τ₂).TimeInState fixed (parTime t₁ t₂) := by
  rintro ⟨src, e, y, a, dst⟩ hmv
  refine ⟨fun hw => ite_eq_left hw, fun hw => ?_⟩
  change parWp G₁ G₂ e y = false at hw
  show parTime t₁ t₂ dst = parTime t₁ t₂ src
  rcases parA_isMove_cases hm hmv with
    ⟨x₁, x₂, e₁, y₁, a₁, x₁', q, hmv₁, -, -, -, ht, rfl, rfl, -, rfl⟩ |
    ⟨x₁, x₂, e₂, y₂, a₂, x₂', q, hmv₂, -, -, -, ht, rfl, rfl, -, rfl⟩ |
    ⟨x₁, x₂, old, p₂, e₁, y₁, a₁, x₁', hmv₁, -, -, -, -, -, ht, rfl, rfl, -, rfl⟩ |
    ⟨x₁, x₂, new, e₂, y₂, a₂, x₂', hmv₂, -, -, -, -, ht, rfl, rfl, -, rfl⟩
  · simp only [parWp, ParPhase.isJoint₁, Bool.not_false, Bool.and_true] at hw
    have e₁' : t₁ x₁' = t₁ x₁ := (h₁ _ hmv₁).2 hw
    rw [ht, ite_eq_right (by simp [hw])]
    simp [parTime, e₁']
  · simp only [parWp] at hw
    have e₂' : t₂ x₂' = t₂ x₂ := (h₂ _ hmv₂).2 hw
    rw [ht, ite_eq_right (by simp [hw])]
    simp [parTime, e₂']
  · rw [ht]
    split_ifs <;> rfl
  · simp only [parWp] at hw
    have e₂' : t₂ x₂' = t₂ x₂ := (h₂ _ hmv₂).2 hw
    rw [ht, ite_eq_right (by simp [hw])]
    simp [parTime, e₂']

/-- **No play of the product ends inside an event, with the time in the state of component 1**
(the repair of `ParAWaypointBeforeEnd`, ruling 112): beside the hypotheses of that statement,
the sub-moves of component 1 keep its time (`TimeInState`), so that inside a joint event the
stored time `t₁ old` stays at most the time of component 1, and the guards of the joint event
hold at every state that a move of the product reaches.

* `S₁`, `S₂`, `X₁`, `X₂`: the signatures and the states of the two components
* `K`, `D`: the scalars and the laws of waiting times
* `[Ring K]`, `[LinearOrder K]`: the times are subtracted and compared
* `[DecidableEq X₁]`, `[DecidableEq X₂]`: component states are compared
* `[NoWait D]`: the law of no wait in `D`
* `G₁`, `G₂`: the two forms
* `μ`: the match in `S₂` of each mover of the product
* `κ`: the owner in the product of each mover of `S₂`
* `fixed`: the law in `D` of a fixed duration
* `t₁`, `τ₁`: the times and event times of component 1
* `t₂`, `τ₂`: the times and event times of component 2
* `hm`: every owner of a draw of `G₂` is matched back to itself
* `h₁`, `h₂`: every play of `G₁`, of `G₂`, ends with a waypoint move (`WaypointBeforeEnd`)
* `he₁`: `t₁`, `τ₁` are event times of `G₁` (`EventTimes`)
* `ht₁`: the time is in the states of `G₁` (`TimeInState`)

The result is `WaypointBeforeEnd` for the product. -/
theorem parA_waypointBeforeEnd_of_timeInState (hm : ParMatched G₂ μ κ)
    (h₁ : G₁.WaypointBeforeEnd) (h₂ : G₂.WaypointBeforeEnd) (he₁ : EventTimes G₁ t₁ τ₁)
    (ht₁ : G₁.TimeInState fixed t₁) :
    (parA G₁ G₂ μ κ fixed t₁ τ₁ t₂ τ₂).WaypointBeforeEnd := by
  rintro ⟨src, e, y, a, dst⟩ hmv hterm
  change parWp G₁ G₂ e y = true
  change (parPre G₁ G₂ t₁ τ₁ τ₂ dst).entries.isEmpty = true at hterm
  rcases parA_isMove_cases hm hmv with
    ⟨x₁, x₂, e₁, y₁, a₁, x₁', q, hmv₁, -, -, -, -, rfl, rfl, -, rfl⟩ |
    ⟨x₁, x₂, e₂, y₂, a₂, x₂', q, hmv₂, -, -, -, -, rfl, rfl, -, rfl⟩ |
    ⟨x₁, x₂, old, p₂, e₁, y₁, a₁, x₁', hmv₁, -, -, hp₂, hold, -, -, rfl, rfl, -, rfl⟩ |
    ⟨x₁, x₂, new, e₂, y₂, a₂, x₂', hmv₂, -, -, hnew, -, -, rfl, rfl, -, rfl⟩
  · simp only [parWp, ParPhase.isJoint₁, Bool.not_false, Bool.and_true]
    by_contra hw
    rw [Bool.not_eq_true] at hw
    rw [ite_eq_right (by simp [hw])] at hterm
    simp only [parPre, FinDist.map, List.isEmpty_map] at hterm
    exact absurd (h₁ _ hmv₁ hterm) (by simp [hw])
  · simp only [parWp]
    by_contra hw
    rw [Bool.not_eq_true] at hw
    rw [ite_eq_right (by simp [hw])] at hterm
    simp only [parPre, FinDist.map, List.isEmpty_map] at hterm
    exact absurd (h₂ _ hmv₂ hterm) (by simp [hw])
  · exfalso
    split_ifs at hterm with hw
    · have hle : t₁ old ≤ t₁ x₁' := hold.trans (parSG_le_of_wp he₁ hmv₁ hw)
      simp [parPre, hp₂, hle, FinDist.pure] at hterm
    · rw [Bool.not_eq_true] at hw
      have hle : t₁ old ≤ t₁ x₁' := by rw [(ht₁ _ hmv₁).2 hw]; exact hold
      simp only [parPre, hp₂, hle, and_self, ite_true, FinDist.map, List.isEmpty_map] at hterm
      exact absurd (h₁ _ hmv₁ hterm) (by simp [hw])
  · simp only [parWp]
    by_contra hw
    rw [Bool.not_eq_true] at hw
    rw [ite_eq_right (by simp [hw])] at hterm
    simp only [parPre, hnew, ite_true, FinDist.map, List.isEmpty_map] at hterm
    exact absurd (h₂ _ hmv₂ hterm) (by simp [hw])

/-- **the laws of the product**, from those of the components, the matching, the event times and
the well-formedness of fixed durations that are not negative and of no wait

* `S₁`, `S₂`, `X₁`, `X₂`: the signatures and the states of the two components
* `K`, `D`: the scalars and the laws of waiting times
* `[Ring K]`, `[LinearOrder K]`: the times are subtracted and compared
* `[DecidableEq X₁]`, `[DecidableEq X₂]`: component states are compared
* `[NoWait D]`: the law of no wait in `D`
* `G₁`, `G₂`: the two forms
* `fixed`: the law in `D` of a fixed duration
* `t₁`, `τ₁`: the times and event times of component 1
* `t₂`, `τ₂`: the times and event times of component 2
* `[IsOrderedRing K]`: the order is compatible with the arithmetic
* `[WaitWF D]`: the well-formedness of the laws of waiting times
* `μ`: the match in `S₂` of each mover of the product
* `κ`: the owner in the product of each mover of `S₂`
* `hμ`: `μ` and `κ` are a matching of the movers (`GameSig.IsMatching`)
* `hm`: every owner of a draw of `G₂` is matched back to itself
* `hfix`: the law of every fixed duration `d ≥ 0` is well formed
* `hnone`: the law of no wait is well formed
* `hG₁`, `hG₂`: the two forms are well formed
* `he₁`, `he₂`: `t₁`, `τ₁` and `t₂`, `τ₂` are event times of `G₁` and `G₂`

The result is `(parA G₁ G₂ μ κ fixed t₁ τ₁ t₂ τ₂).WF` (proved). -/
theorem parA_wf [IsOrderedRing K] [WaitWF D] {μ : S₁.M → S₂.M} {κ : S₂.M → S₁.M}
    (hμ : GameSig.IsMatching S₁ S₂ μ κ) (hm : ParMatched G₂ μ κ)
    (hfix : ∀ d, 0 ≤ d → WaitWF.WF (fixed d)) (hnone : WaitWF.WF (NoWait.noWait : D))
    (hG₁ : G₁.WF) (hG₂ : G₂.WF) (he₁ : EventTimes G₁ t₁ τ₁) (he₂ : EventTimes G₂ t₂ τ₂) :
    (parA G₁ G₂ μ κ fixed t₁ τ₁ t₂ τ₂).WF where
  pre_nonneg x := by
    rcases parSG_parPre_isProb_or_nil (t₁ := t₁) (τ₁ := τ₁) (τ₂ := τ₂) hG₁ hG₂ x with h | h
    · exact h.1
    · intro p hp
      change p ∈ (parPre G₁ G₂ t₁ τ₁ τ₂ x).entries at hp
      rw [h] at hp
      cases hp
  pre_mass x := by
    rcases parSG_parPre_isProb_or_nil (t₁ := t₁) (τ₁ := τ₁) (τ₂ := τ₂) hG₁ hG₂ x with h | h
    · exact Or.inr h.2
    · exact Or.inl (List.isEmpty_iff.2 h)
  menu_ok := by
    rintro x ⟨e, y⟩ hp
    rcases parSG_pre_charges hp with ⟨e₁, z₁, he, hc⟩ | ⟨e₂, z₂, he, hc⟩
    · change e = Sum.inl e₁ at he
      subst he
      show (G₁.menuAt e₁ y.1).map Sum.inl ≠ [] ∧ ((G₁.menuAt e₁ y.1).map Sum.inl).Nodup
      exact ⟨by simpa using (hG₁.menu_ok _ _ hc).1, (hG₁.menu_ok _ _ hc).2.map Sum.inl_injective⟩
    · change e = Sum.inr e₂ at he
      subst he
      show (S₂.menu e₂ (G₂.info (μ (κ (S₂.owner e₂))) y.2.1)).map Sum.inr ≠ [] ∧
        ((S₂.menu e₂ (G₂.info (μ (κ (S₂.owner e₂))) y.2.1)).map Sum.inr).Nodup
      rw [hm _ _ hc]
      show (G₂.menuAt e₂ y.2.1).map Sum.inr ≠ [] ∧ ((G₂.menuAt e₂ y.2.1).map Sum.inr).Nodup
      exact ⟨by simpa using (hG₂.menu_ok _ _ hc).1, (hG₂.menu_ok _ _ hc).2.map Sum.inr_injective⟩
  chance_forced := by
    rintro x ⟨e, y⟩ hp
    rcases parSG_pre_charges hp with ⟨e₁, z₁, he, hc⟩ | ⟨e₂, z₂, he, hc⟩
    · change e = Sum.inl e₁ at he
      subst he
      show S₁.kind (S₁.owner e₁) = Kind.chance → ((G₁.menuAt e₁ y.1).map Sum.inl).length = 1
      rw [List.length_map]
      exact hG₁.chance_forced _ _ hc
    · change e = Sum.inr e₂ at he
      subst he
      show S₁.kind (κ (S₂.owner e₂)) = Kind.chance →
        ((S₂.menu e₂ (G₂.info (μ (κ (S₂.owner e₂))) y.2.1)).map Sum.inr).length = 1
      have hk := hμ.kind_eq (κ (S₂.owner e₂))
      rw [hm _ _ hc] at hk ⊢
      rw [List.length_map, ← hk]
      exact hG₂.chance_forced _ _ hc
  land_prob := by
    rintro x ⟨e, ⟨y₁, y₂, φ⟩⟩ hp a ha
    rcases parSG_pre_charges hp with ⟨e₁, z₁, he, hc⟩ | ⟨e₂, z₂, he, hc⟩
    · change e = Sum.inl e₁ at he
      subst he
      change a ∈ (G₁.menuAt e₁ y₁).map Sum.inl at ha
      obtain ⟨a₁, ha₁, rfl⟩ := List.mem_map.1 ha
      exact (hG₁.land_prob _ _ hc a₁ ha₁).map _
    · change e = Sum.inr e₂ at he
      subst he
      change a ∈ (S₂.menu e₂ (G₂.info (μ (κ (S₂.owner e₂))) y₂)).map Sum.inr at ha
      rw [hm _ _ hc] at ha
      obtain ⟨a₂, ha₂, rfl⟩ := List.mem_map.1 ha
      exact (hG₂.land_prob _ _ hc a₂ ha₂).map _
  rank_lt := parA_rankLaw G₁ G₂ μ κ fixed t₁ τ₁ t₂ τ₂ hm hG₁.rank_lt hG₂.rank_lt
  hold_wf := by
    rintro ⟨src, e, y, a, dst⟩ hmv
    show WaitWF.WF (if parWp G₁ G₂ e y = true then
      fixed (parTime t₁ t₂ dst - parTime t₁ t₂ src) else NoWait.noWait)
    split_ifs with hw
    · apply hfix
      rw [sub_nonneg]
      rcases parA_isMove_cases hm hmv with
        ⟨x₁, x₂, e₁, y₁, a₁, x₁', q, hmv₁, -, -, -, ht, rfl, rfl, -, rfl⟩ |
        ⟨x₁, x₂, e₂, y₂, a₂, x₂', q, hmv₂, -, -, -, ht, rfl, rfl, -, rfl⟩ |
        ⟨x₁, x₂, old, p₂, e₁, y₁, a₁, x₁', hmv₁, -, -, -, -, -, ht, rfl, rfl, -, rfl⟩ |
        ⟨x₁, x₂, new, e₂, y₂, a₂, x₂', hmv₂, -, -, hnew, -, ht, rfl, rfl, -, rfl⟩
      · simp only [parWp, ParPhase.isJoint₁, Bool.not_false, Bool.and_true] at hw
        rw [ht, ite_eq_left hw]
        have := parSG_le_of_wp he₁ hmv₁ hw
        cases q <;> exact max_le_max this le_rfl
      · simp only [parWp] at hw
        rw [ht, ite_eq_left hw]
        have := parSG_le_of_wp he₂ hmv₂ hw
        cases q <;> exact max_le_max le_rfl this
      · simp [parWp, ParPhase.isJoint₁] at hw
      · simp only [parWp] at hw
        rw [ht, ite_eq_left hw]
        exact max_le_max hnew (parSG_le_of_wp he₂ hmv₂ hw)
    · exact hnone

end ParA

end EventGameForm

end SafeAgents
