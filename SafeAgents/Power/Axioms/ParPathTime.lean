import SafeAgents.Power.Axioms.ParPathLaw

/-!
# Time invariants for sampling parallel histories

The joint path-law identity is proved in `ParPathLaw`.  Mapping it through `lastWaypointBy` needs
additional phase guards relating component state times to stored event times.  This file develops
those guards and their preservation.
-/

namespace SafeAgents

variable {S₁ S₂ : GameSig} {X₁ X₂ K D : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [DecidableEq X₁] [DecidableEq X₂] [NoWait D] [WaitWF D]

/-- **Time guards used by the sampling proof.**

* `S₁`, `S₂`: the signatures
* `X₁`, `X₂`, `K`, `D`: the states, scalars and waiting laws
* `[Field K]`, `[LinearOrder K]`: the ordered scalars
* `G₁`, `G₂`: the component forms
* `t₁`, `τ₁`, `t₂`, `τ₂`: component state and event times
* the product state (the function argument)

Fresh reachable states have equal times or a terminal component.  Pending and in-event phases
record which event comes next and its relation to the other component's time.  Joint phases record
the common event time. -/
def parTimeGuard (G₁ : EventGameForm S₁ X₁ K D) (G₂ : EventGameForm S₂ X₂ K D)
    (t₁ τ₁ : X₁ → K) (t₂ τ₂ : X₂ → K) : ParState S₁ S₂ X₁ X₂ → Prop
  | (a, b, .fresh) => t₁ a = t₂ b ∨
      (G₁.isTerminal a = true ∧ t₁ a ≤ t₂ b) ∨
      (G₂.isTerminal b = true ∧ t₂ b ≤ t₁ a)
  | (a, b, .pend₁ p) => t₁ a ≤ t₂ b ∧ t₂ b ≤ τ₁ p.2
  | (a, b, .pend₂ q) => t₂ b ≤ t₁ a ∧ t₁ a ≤ τ₂ q.2
  | (a, b, .in₁ q) => (q = none → G₂.isTerminal b = true) ∧
      ∀ p, (G₁.pre a).Charges p → t₂ b ≤ τ₁ p.2 ∧
        ∀ q', q = some q' → τ₁ p.2 ≤ τ₂ q'.2
  | (a, b, .in₂ q) => (q = none → G₁.isTerminal a = true) ∧
      ∀ p, (G₂.pre b).Charges p → t₁ a ≤ τ₂ p.2 ∧
        ∀ p', q = some p' → τ₂ p.2 ≤ τ₁ p'.2
  | (a, b, .joint₁ _ p₂) =>
      ∀ p, (G₁.pre a).Charges p → t₂ b ≤ τ₁ p.2 ∧ τ₁ p.2 = τ₂ p₂.2
  | (_, _, .jointMid new p₂) => t₁ new = τ₂ p₂.2
  | (_, b, .joint₂ new) => ∀ p, (G₂.pre b).Charges p → t₁ new = τ₂ p.2

/-- **The joint path and time invariant used for sampling.**

* `S₁`, `S₂`: the signatures
* `X₁`, `X₂`, `K`, `D`: the states, scalars and waiting laws
* `[Field K]`, `[LinearOrder K]`: the ordered scalars
* `G₁`, `G₂`: the component forms
* `t₁`, `τ₁`, `t₂`, `τ₂`: component state and event times
* `x`: the product state

The result is the conjunction of `parPathInv` and `parTimeGuard`. -/
def parSampleInv (G₁ : EventGameForm S₁ X₁ K D) (G₂ : EventGameForm S₂ X₂ K D)
    (t₁ τ₁ : X₁ → K) (t₂ τ₂ : X₂ → K) (x : ParState S₁ S₂ X₁ X₂) : Prop :=
  parPathInv G₁ G₂ t₁ x ∧ parTimeGuard G₁ G₂ t₁ τ₁ t₂ τ₂ x

omit [IsStrictOrderedRing K] [DecidableEq X₁] [DecidableEq X₂] [NoWait D] [WaitWF D] in
/-- **Equal-time fresh starts satisfy the sampling invariant.**

* `S₁`, `S₂`: the signatures
* `X₁`, `X₂`, `K`, `D`: the states, scalars and waiting laws
* `[Field K]`, `[LinearOrder K]`: the ordered scalars
* `G₁`, `G₂`: the component forms
* `t₁`, `τ₁`, `t₂`, `τ₂`: component state and event times
* `a`, `b`: the component start states
* `hx`: their times agree

The result is `parSampleInv` at `(a, b, fresh)`. -/
theorem parSampleInv_fresh (G₁ : EventGameForm S₁ X₁ K D) (G₂ : EventGameForm S₂ X₂ K D)
    (t₁ τ₁ : X₁ → K) (t₂ τ₂ : X₂ → K) {a : X₁} {b : X₂} (hx : t₁ a = t₂ b) :
    parSampleInv G₁ G₂ t₁ τ₁ t₂ τ₂ (a, b, .fresh) :=
  ⟨parPathInv_fresh G₁ G₂ t₁ a b, Or.inl hx⟩

section RaceOutcomes

variable {S₁ S₂ : GameSig} {X₁ X₂ K D : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [DecidableEq X₁] [DecidableEq X₂] [NoWait D] [WaitWF D]
  (G₁ : EventGameForm S₁ X₁ K D) (G₂ : EventGameForm S₂ X₂ K D)
  (t₁ τ₁ : X₁ → K) (τ₂ : X₂ → K)

omit [IsStrictOrderedRing K] [NoWait D] [WaitWF D] in
/-- **A strict component-1 race win gives the losing draw and the time comparison.**

* `S₁`, `S₂`: the signatures
* `X₁`, `X₂`, `K`, `D`: the states, scalars and waiting laws
* `[Field K]`, `[LinearOrder K]`: the ordered scalars
* `[DecidableEq X₁]`, `[DecidableEq X₂]`: decidable state equality
* `G₁`, `G₂`, `t₁`, `τ₁`, `τ₂`: the component forms and times
* `a`, `b`, `φ`: the component states and race phase
* `hφ`: `φ` is `fresh`, `pend₁`, or `pend₂`
* `e`, `y₁`, `q`: the product event, component-1 pre-event state, and stored draw
* `hpre`: the charged product draw in phase `in₁ (some q)`

The result is that `G₂.pre b` charges `q` and `τ₁ y₁ ≤ τ₂ q.2`. -/
theorem parSG_pre_in₁_some_times {a : X₁} {b : X₂} {φ : ParPhase S₁.E X₁ S₂.E X₂}
    (hφ : φ = .fresh ∨ (∃ p, φ = .pend₁ p) ∨ ∃ p, φ = .pend₂ p)
    {e : S₁.E ⊕ S₂.E} {y₁ : X₁} {q : S₂.E × X₂}
    (hpre : (EventGameForm.parPre G₁ G₂ t₁ τ₁ τ₂ (a, b, φ)).Charges
      (e, (y₁, b, .in₁ (some q)))) :
    (G₂.pre b).Charges q ∧ τ₁ y₁ ≤ τ₂ q.2 := by
  rcases hφ with rfl | ⟨p, rfl⟩ | ⟨p, rfl⟩ <;>
    simp only [EventGameForm.parPre] at hpre <;>
    unfold FinDist.race at hpre <;>
    split_ifs at hpre with hE₁ hE₂
  all_goals
    obtain ⟨b', hb', he⟩ := FinDist.charges_map_iff.1 hpre
    simp at he
  all_goals
    obtain ⟨a', ha', he⟩ := FinDist.charges_map_iff.1 hpre
    simp at he
  all_goals
    obtain ⟨⟨p₁, p₂⟩, hp, he⟩ := FinDist.charges_map_iff.1 hpre
    obtain ⟨hp₁, hp₂⟩ := FinDist.Charges.of_prod hp
    split_ifs at he with hlt hgt
    · simp at he
      obtain ⟨-, hy, hq⟩ := he
      cases hy
      cases hq
      exact ⟨parSG_pr_law₂_charges G₂ hp₂, hlt.le⟩
    · simp at he
    · simp at he

omit [IsStrictOrderedRing K] [NoWait D] [WaitWF D] in
/-- **A strict component-2 race win gives the losing draw and the time comparison.**

* `S₁`, `S₂`: the signatures
* `X₁`, `X₂`, `K`, `D`: the states, scalars and waiting laws
* `[Field K]`, `[LinearOrder K]`: the ordered scalars
* `[DecidableEq X₁]`, `[DecidableEq X₂]`: decidable state equality
* `G₁`, `G₂`, `t₁`, `τ₁`, `τ₂`: the component forms and times
* `a`, `b`, `φ`: the component states and race phase
* `hφ`: `φ` is `fresh`, `pend₁`, or `pend₂`
* `e`, `y₂`, `p`: the product event, component-2 pre-event state, and stored draw
* `hpre`: the charged product draw in phase `in₂ (some p)`

The result is that `G₁.pre a` charges `p` and `τ₂ y₂ ≤ τ₁ p.2`. -/
theorem parSG_pre_in₂_some_times {a : X₁} {b : X₂} {φ : ParPhase S₁.E X₁ S₂.E X₂}
    (hφ : φ = .fresh ∨ (∃ p, φ = .pend₁ p) ∨ ∃ p, φ = .pend₂ p)
    {e : S₁.E ⊕ S₂.E} {y₂ : X₂} {p : S₁.E × X₁}
    (hpre : (EventGameForm.parPre G₁ G₂ t₁ τ₁ τ₂ (a, b, φ)).Charges
      (e, (a, y₂, .in₂ (some p)))) :
    (G₁.pre a).Charges p ∧ τ₂ y₂ ≤ τ₁ p.2 := by
  rcases hφ with rfl | ⟨p₀, rfl⟩ | ⟨p₀, rfl⟩ <;>
    simp only [EventGameForm.parPre] at hpre <;>
    unfold FinDist.race at hpre <;>
    split_ifs at hpre with hE₁ hE₂
  all_goals
    obtain ⟨b', hb', he⟩ := FinDist.charges_map_iff.1 hpre
    simp at he
  all_goals
    obtain ⟨a', ha', he⟩ := FinDist.charges_map_iff.1 hpre
    simp at he
  all_goals
    obtain ⟨⟨p₁, p₂⟩, hp, he⟩ := FinDist.charges_map_iff.1 hpre
    obtain ⟨hp₁, hp₂⟩ := FinDist.Charges.of_prod hp
    split_ifs at he with hlt hgt
    · simp at he
    · simp at he
      obtain ⟨-, hy, hp⟩ := he
      cases hy
      cases hp
      exact ⟨parSG_pr_law₁_charges G₁ hp₁, hgt.le⟩
    · simp at he

omit [IsStrictOrderedRing K] [NoWait D] [WaitWF D] in
/-- **A component-1 outcome with no stored draw has component 2 terminal.**

* `S₁`, `S₂`: the signatures
* `X₁`, `X₂`, `K`, `D`: the states, scalars and waiting laws
* `[Field K]`, `[LinearOrder K]`: the ordered scalars
* `[DecidableEq X₁]`, `[DecidableEq X₂]`: decidable state equality
* `G₁`, `G₂`, `t₁`, `τ₁`, `τ₂`: the component forms and times
* `a`, `b`, `φ`: the component states and race phase
* `hφ`: `φ` is `fresh`, `pend₁`, or `pend₂`
* `hI`: the path invariant at the source
* `e`, `y₁`: the product event and component-1 pre-event state
* `hpre`: the charged product draw in phase `in₁ none`

The result is `G₂.isTerminal b = true`. -/
theorem parSG_pre_in₁_none_terminal {a : X₁} {b : X₂} {φ : ParPhase S₁.E X₁ S₂.E X₂}
    (hφ : φ = .fresh ∨ (∃ p, φ = .pend₁ p) ∨ ∃ p, φ = .pend₂ p)
    (hI : parPathInv G₁ G₂ t₁ (a, b, φ)) {e : S₁.E ⊕ S₂.E} {y₁ : X₁}
    (hpre : (EventGameForm.parPre G₁ G₂ t₁ τ₁ τ₂ (a, b, φ)).Charges
      (e, (y₁, b, .in₁ none))) : G₂.isTerminal b = true := by
  have hd₂ : EventGameForm.parLaw₂ G₂ (a, b, φ) =
      parSGPrOpt G₂ b (parPending₂ (a, b, φ)) := by
    cases φ <;> simp_all [EventGameForm.parLaw₂, parPending₂, parSGPrOpt, parPathInv]
  rcases hφ with rfl | ⟨p, rfl⟩ | ⟨p, rfl⟩ <;>
    simp only [EventGameForm.parPre] at hpre <;>
    unfold FinDist.race at hpre <;>
    split_ifs at hpre with hE₁ hE₂
  all_goals
    first
    | exact (parSG_opt_empty G₂ (by rwa [← hd₂])).2
    | (obtain ⟨b', hb', he⟩ := FinDist.charges_map_iff.1 hpre; (try (try split_ifs at he)) <;> simp at he)

omit [IsStrictOrderedRing K] [NoWait D] [WaitWF D] in
/-- **A component-2 outcome with no stored draw has component 1 terminal.**

* `S₁`, `S₂`: the signatures
* `X₁`, `X₂`, `K`, `D`: the states, scalars and waiting laws
* `[Field K]`, `[LinearOrder K]`: the ordered scalars
* `[DecidableEq X₁]`, `[DecidableEq X₂]`: decidable state equality
* `G₁`, `G₂`, `t₁`, `τ₁`, `τ₂`: the component forms and times
* `a`, `b`, `φ`: the component states and race phase
* `hφ`: `φ` is `fresh`, `pend₁`, or `pend₂`
* `hI`: the path invariant at the source
* `e`, `y₂`: the product event and component-2 pre-event state
* `hpre`: the charged product draw in phase `in₂ none`

The result is `G₁.isTerminal a = true`. -/
theorem parSG_pre_in₂_none_terminal {a : X₁} {b : X₂} {φ : ParPhase S₁.E X₁ S₂.E X₂}
    (hφ : φ = .fresh ∨ (∃ p, φ = .pend₁ p) ∨ ∃ p, φ = .pend₂ p)
    (hI : parPathInv G₁ G₂ t₁ (a, b, φ)) {e : S₁.E ⊕ S₂.E} {y₂ : X₂}
    (hpre : (EventGameForm.parPre G₁ G₂ t₁ τ₁ τ₂ (a, b, φ)).Charges
      (e, (a, y₂, .in₂ none))) : G₁.isTerminal a = true := by
  have hd₁ : EventGameForm.parLaw₁ G₁ (a, b, φ) =
      parSGPrOpt G₁ a (parPending₁ (a, b, φ)) := by
    cases φ <;> simp_all [EventGameForm.parLaw₁, parPending₁, parSGPrOpt, parPathInv]
  rcases hφ with rfl | ⟨p, rfl⟩ | ⟨p, rfl⟩ <;>
    simp only [EventGameForm.parPre] at hpre <;>
    unfold FinDist.race at hpre <;>
    split_ifs at hpre with hE₁ hE₂
  all_goals
    first
    | exact (parSG_opt_empty G₁ (by rwa [← hd₁])).2
    | (obtain ⟨b', hb', he⟩ := FinDist.charges_map_iff.1 hpre; (try split_ifs at he) <;> simp at he)

omit [IsStrictOrderedRing K] [NoWait D] [WaitWF D] in
/-- **The possible source phases of an `in₁` product draw.**

* `S₁`, `S₂`: the signatures
* `X₁`, `X₂`, `K`, `D`: the states, scalars and waiting laws
* `[Field K]`, `[LinearOrder K]`: the ordered scalars
* `[DecidableEq X₁]`, `[DecidableEq X₂]`: decidable state equality
* `G₁`, `G₂`, `t₁`, `τ₁`, `τ₂`: the component forms and times
* `src`: the source product state
* `e`, `y₁`, `q`: the event, component-1 pre-event state, and optional stored draw
* `hpre`: the charged product draw in phase `in₁ q`

The result is `in₁ q`, `fresh`, `pend₁`, or `pend₂` at the source. -/
theorem parSG_pre_in₁_phase {src : ParState S₁ S₂ X₁ X₂} {e : S₁.E ⊕ S₂.E}
    {y₁ : X₁} {q : Option (S₂.E × X₂)}
    (hpre : (EventGameForm.parPre G₁ G₂ t₁ τ₁ τ₂ src).Charges
      (e, (y₁, src.2.1, .in₁ q))) :
    src.2.2 = .in₁ q ∨ src.2.2 = .fresh ∨ (∃ p, src.2.2 = .pend₁ p) ∨
      ∃ p, src.2.2 = .pend₂ p := by
  obtain ⟨a, b, φ⟩ := src
  cases φ with
  | fresh => exact Or.inr (Or.inl rfl)
  | pend₁ p => exact Or.inr (Or.inr (Or.inl ⟨p, rfl⟩))
  | pend₂ p => exact Or.inr (Or.inr (Or.inr ⟨p, rfl⟩))
  | in₁ q₀ =>
    simp only [EventGameForm.parPre] at hpre
    obtain ⟨p, hp, he⟩ := FinDist.charges_map_iff.1 hpre
    simp only [Prod.mk.injEq, ParPhase.in₁.injEq] at he
    obtain ⟨-,-,-,hq⟩ := he
    cases hq
    exact Or.inl rfl
  | in₂ q₀ =>
    obtain ⟨p, hp, he⟩ := FinDist.charges_map_iff.1 hpre
    simp at he
  | joint₁ old p₂ =>
    simp only [EventGameForm.parPre] at hpre
    split_ifs at hpre with hg
    · obtain ⟨p, hp, he⟩ := FinDist.charges_map_iff.1 hpre
      simp at he
    · exact absurd hpre (FinDist.not_charges_zero _)
  | jointMid new p₂ =>
    simp only [EventGameForm.parPre] at hpre
    split_ifs at hpre with hg
    · have he := FinDist.Charges.of_pure hpre
      simp at he
    · exact absurd hpre (FinDist.not_charges_zero _)
  | joint₂ new =>
    simp only [EventGameForm.parPre] at hpre
    split_ifs at hpre with hg
    · obtain ⟨p, hp, he⟩ := FinDist.charges_map_iff.1 hpre
      simp at he
    · exact absurd hpre (FinDist.not_charges_zero _)

omit [IsStrictOrderedRing K] [NoWait D] [WaitWF D] in
/-- **The possible source phases of an `in₂` product draw.**

* `S₁`, `S₂`: the signatures
* `X₁`, `X₂`, `K`, `D`: the states, scalars and waiting laws
* `[Field K]`, `[LinearOrder K]`: the ordered scalars
* `[DecidableEq X₁]`, `[DecidableEq X₂]`: decidable state equality
* `G₁`, `G₂`, `t₁`, `τ₁`, `τ₂`: the component forms and times
* `src`: the source product state
* `e`, `y₂`, `q`: the event, component-2 pre-event state, and optional stored draw
* `hpre`: the charged product draw in phase `in₂ q`

The result is `in₂ q`, `fresh`, `pend₁`, or `pend₂` at the source. -/
theorem parSG_pre_in₂_phase {src : ParState S₁ S₂ X₁ X₂} {e : S₁.E ⊕ S₂.E}
    {y₂ : X₂} {q : Option (S₁.E × X₁)}
    (hpre : (EventGameForm.parPre G₁ G₂ t₁ τ₁ τ₂ src).Charges
      (e, (src.1, y₂, .in₂ q))) :
    src.2.2 = .in₂ q ∨ src.2.2 = .fresh ∨ (∃ p, src.2.2 = .pend₁ p) ∨
      ∃ p, src.2.2 = .pend₂ p := by
  obtain ⟨a, b, φ⟩ := src
  cases φ with
  | fresh => exact Or.inr (Or.inl rfl)
  | pend₁ p => exact Or.inr (Or.inr (Or.inl ⟨p, rfl⟩))
  | pend₂ p => exact Or.inr (Or.inr (Or.inr ⟨p, rfl⟩))
  | in₂ q₀ =>
    simp only [EventGameForm.parPre] at hpre
    obtain ⟨p, hp, he⟩ := FinDist.charges_map_iff.1 hpre
    simp only [Prod.mk.injEq, ParPhase.in₂.injEq] at he
    obtain ⟨-,-,-,hq⟩ := he
    cases hq
    exact Or.inl rfl
  | in₁ q₀ =>
    obtain ⟨p, hp, he⟩ := FinDist.charges_map_iff.1 hpre
    simp at he
  | joint₁ old p₂ =>
    simp only [EventGameForm.parPre] at hpre
    split_ifs at hpre with hg
    · obtain ⟨p, hp, he⟩ := FinDist.charges_map_iff.1 hpre
      simp at he
    · exact absurd hpre (FinDist.not_charges_zero _)
  | jointMid new p₂ =>
    simp only [EventGameForm.parPre] at hpre
    split_ifs at hpre with hg
    · have he := FinDist.Charges.of_pure hpre
      simp at he
    · exact absurd hpre (FinDist.not_charges_zero _)
  | joint₂ new =>
    simp only [EventGameForm.parPre] at hpre
    split_ifs at hpre with hg
    · obtain ⟨p, hp, he⟩ := FinDist.charges_map_iff.1 hpre
      simp at he
    · exact absurd hpre (FinDist.not_charges_zero _)

omit [IsStrictOrderedRing K] [NoWait D] [WaitWF D] in
/-- **A component-1 move from `pend₁` uses the stored pre-event state.**

* `S₁`, `S₂`: the signatures
* `X₁`, `X₂`, `K`, `D`: the states, scalars and waiting laws
* `[Field K]`, `[LinearOrder K]`: the ordered scalars
* `[DecidableEq X₁]`, `[DecidableEq X₂]`: decidable state equality
* `G₁`, `G₂`, `t₁`, `τ₁`, `τ₂`: the component forms and times
* `a`, `b`: the component states
* `p`: the stored charged draw
* `hp`: its charge at `a`
* `e`, `y₁`, `q`: the product event, pre-event state, and optional stored draw
* `hpre`: the charged product draw in phase `in₁ q`

The result is `y₁ = p.2`. -/
theorem parSG_pre_pend₁_in₁_y {a : X₁} {b : X₂} {p : S₁.E × X₁}
    (hp : (G₁.pre a).Charges p) {e : S₁.E ⊕ S₂.E} {y₁ : X₁} {q : Option (S₂.E × X₂)}
    (hpre : (EventGameForm.parPre G₁ G₂ t₁ τ₁ τ₂ (a, b, .pend₁ p)).Charges
      (e, (y₁, b, .in₁ q))) : y₁ = p.2 := by
  simp only [EventGameForm.parPre] at hpre
  unfold FinDist.race at hpre
  split_ifs at hpre with hE₁ hE₂
  · obtain ⟨b', hb', he⟩ := FinDist.charges_map_iff.1 hpre
    simp at he
  · obtain ⟨p₁, hp₁, he⟩ := FinDist.charges_map_iff.1 hpre
    have hpure : p₁ = p := FinDist.Charges.of_pure (by
      simpa [EventGameForm.parLaw₁, hp] using hp₁)
    simp at he
    cases hpure
    exact he.2.1.symm
  · obtain ⟨⟨p₁, p₂⟩, hp', he⟩ := FinDist.charges_map_iff.1 hpre
    obtain ⟨hp₁, hp₂⟩ := FinDist.Charges.of_prod hp'
    have hpure : p₁ = p := FinDist.Charges.of_pure (by
      simpa [EventGameForm.parLaw₁, hp] using hp₁)
    split_ifs at he with hlt hgt
    · simp at he
      obtain ⟨-, hy, -⟩ := he
      cases hpure
      exact hy.symm
    · simp at he
    · simp at he

omit [IsStrictOrderedRing K] [NoWait D] [WaitWF D] in
/-- **A component-2 move from `pend₂` uses the stored pre-event state.**

* `S₁`, `S₂`: the signatures
* `X₁`, `X₂`, `K`, `D`: the states, scalars and waiting laws
* `[Field K]`, `[LinearOrder K]`: the ordered scalars
* `[DecidableEq X₁]`, `[DecidableEq X₂]`: decidable state equality
* `G₁`, `G₂`, `t₁`, `τ₁`, `τ₂`: the component forms and times
* `a`, `b`: the component states
* `p`: the stored charged draw
* `hp`: its charge at `b`
* `e`, `y₂`, `q`: the product event, pre-event state, and optional stored draw
* `hpre`: the charged product draw in phase `in₂ q`

The result is `y₂ = p.2`. -/
theorem parSG_pre_pend₂_in₂_y {a : X₁} {b : X₂} {p : S₂.E × X₂}
    (hp : (G₂.pre b).Charges p) {e : S₁.E ⊕ S₂.E} {y₂ : X₂} {q : Option (S₁.E × X₁)}
    (hpre : (EventGameForm.parPre G₁ G₂ t₁ τ₁ τ₂ (a, b, .pend₂ p)).Charges
      (e, (a, y₂, .in₂ q))) : y₂ = p.2 := by
  simp only [EventGameForm.parPre] at hpre
  unfold FinDist.race at hpre
  split_ifs at hpre with hE₁ hE₂
  · obtain ⟨p₂, hp₂, he⟩ := FinDist.charges_map_iff.1 hpre
    have hpure : p₂ = p := FinDist.Charges.of_pure (by
      simpa [EventGameForm.parLaw₂, hp] using hp₂)
    simp at he
    cases hpure
    exact he.2.1.symm
  · obtain ⟨a', ha', he⟩ := FinDist.charges_map_iff.1 hpre
    simp at he
  · obtain ⟨⟨p₁, p₂⟩, hp', he⟩ := FinDist.charges_map_iff.1 hpre
    obtain ⟨hp₁, hp₂⟩ := FinDist.Charges.of_prod hp'
    have hpure : p₂ = p := FinDist.Charges.of_pure (by
      simpa [EventGameForm.parLaw₂, hp] using hp₂)
    split_ifs at he with hlt hgt
    · simp at he
    · simp at he
      obtain ⟨-, hy, -⟩ := he
      cases hpure
      exact hy.symm
    · simp at he

omit [IsStrictOrderedRing K] [NoWait D] [WaitWF D] in
/-- **A joint race outcome gives the stored draw and common event time.**

* `S₁`, `S₂`: the signatures
* `X₁`, `X₂`, `K`, `D`: the states, scalars and waiting laws
* `[Field K]`, `[LinearOrder K]`: the ordered scalars
* `[DecidableEq X₁]`, `[DecidableEq X₂]`: decidable state equality
* `G₁`, `G₂`, `t₁`, `τ₁`, `τ₂`: the component forms and times
* `a`, `b`, `φ`: the component states and race phase
* `hφ`: `φ` is `fresh`, `pend₁`, or `pend₂`
* `e`, `y₁`, `old`, `p₂`: the product event and joint-phase data
* `hpre`: the charged product draw in phase `joint₁ old p₂`

The result is that `G₂.pre b` charges `p₂` and `τ₁ y₁ = τ₂ p₂.2`. -/
theorem parSG_pre_joint₁_times {a : X₁} {b : X₂} {φ : ParPhase S₁.E X₁ S₂.E X₂}
    (hφ : φ = .fresh ∨ (∃ p, φ = .pend₁ p) ∨ ∃ p, φ = .pend₂ p)
    {e : S₁.E ⊕ S₂.E} {y₁ old : X₁} {p₂ : S₂.E × X₂}
    (hpre : (EventGameForm.parPre G₁ G₂ t₁ τ₁ τ₂ (a, b, φ)).Charges
      (e, (y₁, b, .joint₁ old p₂))) :
    (G₂.pre b).Charges p₂ ∧ τ₁ y₁ = τ₂ p₂.2 := by
  rcases hφ with rfl | ⟨p, rfl⟩ | ⟨p, rfl⟩ <;>
    simp only [EventGameForm.parPre] at hpre <;>
    unfold FinDist.race at hpre <;>
    split_ifs at hpre with hE₁ hE₂
  all_goals
    obtain ⟨b', hb', he⟩ := FinDist.charges_map_iff.1 hpre
    (try split_ifs at he) <;> simp at he
  all_goals
    obtain ⟨a', ha', he⟩ := FinDist.charges_map_iff.1 hpre
    split_ifs at he <;> simp at he
  all_goals
    obtain ⟨⟨p₁, p₂'⟩, hp, he⟩ := FinDist.charges_map_iff.1 hpre
    obtain ⟨hp₁, hp₂⟩ := FinDist.Charges.of_prod hp
    split_ifs at he with hlt hgt
    · simp at he
    · simp at he
    · simp at he
      obtain ⟨-, hy, -, hq⟩ := he
      cases hy
      cases hq
      exact ⟨parSG_pr_law₂_charges G₂ hp₂, le_antisymm (le_of_not_gt hgt) (le_of_not_gt hlt)⟩

omit [IsStrictOrderedRing K] [NoWait D] [WaitWF D] in
/-- **A joint component-1 move from `pend₁` uses the stored pre-event state.**

* `S₁`, `S₂`: the signatures
* `X₁`, `X₂`, `K`, `D`: the states, scalars and waiting laws
* `[Field K]`, `[LinearOrder K]`: the ordered scalars
* `[DecidableEq X₁]`, `[DecidableEq X₂]`: decidable state equality
* `G₁`, `G₂`, `t₁`, `τ₁`, `τ₂`: the component forms and times
* `a`, `b`: the component states
* `p`: the stored charged draw
* `hp`: its charge at `a`
* `e`, `y₁`, `old`, `p₂`: the product event and joint-phase data
* `hpre`: the charged product draw in phase `joint₁ old p₂`

The result is `y₁ = p.2`. -/
theorem parSG_pre_pend₁_joint₁_y {a : X₁} {b : X₂} {p : S₁.E × X₁}
    (hp : (G₁.pre a).Charges p) {e : S₁.E ⊕ S₂.E} {y₁ old : X₁} {p₂ : S₂.E × X₂}
    (hpre : (EventGameForm.parPre G₁ G₂ t₁ τ₁ τ₂ (a, b, .pend₁ p)).Charges
      (e, (y₁, b, .joint₁ old p₂))) : y₁ = p.2 := by
  simp only [EventGameForm.parPre] at hpre
  unfold FinDist.race at hpre
  split_ifs at hpre with hE₁ hE₂
  · obtain ⟨b', hb', he⟩ := FinDist.charges_map_iff.1 hpre
    simp at he
  · obtain ⟨p₁, hp₁, he⟩ := FinDist.charges_map_iff.1 hpre
    simp at he
  · obtain ⟨⟨p₁, p₂'⟩, hp', he⟩ := FinDist.charges_map_iff.1 hpre
    obtain ⟨hp₁, hp₂⟩ := FinDist.Charges.of_prod hp'
    have hpure : p₁ = p := FinDist.Charges.of_pure (by
      simpa [EventGameForm.parLaw₁, hp] using hp₁)
    split_ifs at he with hlt hgt
    · simp at he
    · simp at he
    · simp at he
      obtain ⟨-, hy, -⟩ := he
      cases hpure
      exact hy.symm

omit [IsStrictOrderedRing K] [NoWait D] [WaitWF D] in
/-- **The possible source phases of a `joint₁` product draw.**

* `S₁`, `S₂`: the signatures
* `X₁`, `X₂`, `K`, `D`: the states, scalars and waiting laws
* `[Field K]`, `[LinearOrder K]`: the ordered scalars
* `[DecidableEq X₁]`, `[DecidableEq X₂]`: decidable state equality
* `G₁`, `G₂`, `t₁`, `τ₁`, `τ₂`: the component forms and times
* `src`: the source product state
* `e`, `y₁`, `old`, `p₂`: the product event and joint-phase data
* `hpre`: the charged product draw in phase `joint₁ old p₂`

The result is the same `joint₁` phase or a race phase at the source. -/
theorem parSG_pre_joint₁_phase {src : ParState S₁ S₂ X₁ X₂} {e : S₁.E ⊕ S₂.E}
    {y₁ old : X₁} {p₂ : S₂.E × X₂}
    (hpre : (EventGameForm.parPre G₁ G₂ t₁ τ₁ τ₂ src).Charges
      (e, (y₁, src.2.1, .joint₁ old p₂))) :
    src.2.2 = .joint₁ old p₂ ∨ src.2.2 = .fresh ∨ (∃ p, src.2.2 = .pend₁ p) ∨
      ∃ p, src.2.2 = .pend₂ p := by
  obtain ⟨a, b, φ⟩ := src
  cases φ with
  | fresh => exact Or.inr (Or.inl rfl)
  | pend₁ p => exact Or.inr (Or.inr (Or.inl ⟨p, rfl⟩))
  | pend₂ p => exact Or.inr (Or.inr (Or.inr ⟨p, rfl⟩))
  | joint₁ old' p₂' =>
    simp only [EventGameForm.parPre] at hpre
    split_ifs at hpre with hg
    · obtain ⟨p, hp, he⟩ := FinDist.charges_map_iff.1 hpre
      simp only [Prod.mk.injEq, ParPhase.joint₁.injEq] at he
      obtain ⟨-,-,-,ho,hp⟩ := he
      cases ho
      cases hp
      exact Or.inl rfl
    · exact absurd hpre (FinDist.not_charges_zero _)
  | in₁ q₀ =>
    obtain ⟨p, hp, he⟩ := FinDist.charges_map_iff.1 hpre
    simp at he
  | in₂ q₀ =>
    obtain ⟨p, hp, he⟩ := FinDist.charges_map_iff.1 hpre
    simp at he
  | jointMid new p₂ =>
    simp only [EventGameForm.parPre] at hpre
    split_ifs at hpre with hg
    · have he := FinDist.Charges.of_pure hpre
      simp at he
    · exact absurd hpre (FinDist.not_charges_zero _)
  | joint₂ new =>
    simp only [EventGameForm.parPre] at hpre
    split_ifs at hpre with hg
    · obtain ⟨p, hp, he⟩ := FinDist.charges_map_iff.1 hpre
      simp at he
    · exact absurd hpre (FinDist.not_charges_zero _)

end RaceOutcomes

section Preservation

variable {S₁ S₂ : GameSig} {X₁ X₂ K D : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [DecidableEq X₁] [DecidableEq X₂] [NoWait D] [WaitWF D]
  (G₁ : EventGameForm S₁ X₁ K D) (G₂ : EventGameForm S₂ X₂ K D)
  (μ : S₁.M → S₂.M) (κ : S₂.M → S₁.M) (fixed : K → D)
  (t₁ τ₁ : X₁ → K) (t₂ τ₂ : X₂ → K)

local notation "𝒫" => EventGameForm.parA G₁ G₂ μ κ fixed t₁ τ₁ t₂ τ₂

omit [IsStrictOrderedRing K] [WaitWF D] in
/-- **A component-1 move outside a joint event preserves the sampling time guard.**

* `S₁`, `S₂`: the signatures
* `X₁`, `X₂`, `K`, `D`: the states, scalars and waiting laws
* `[Field K]`, `[LinearOrder K]`: the ordered scalars
* `[DecidableEq X₁]`, `[DecidableEq X₂]`: decidable state equality
* `[NoWait D]`: `D` has a law of no wait
* `G₁`, `G₂`, `μ`, `κ`, `fixed`, `t₁`, `τ₁`, `t₂`, `τ₂`: the data of the race product
* `he₁`: component 1's times are event times
* `src`: the source product state
* `x₁`: the displayed source of component 1
* `e₁`, `y₁`, `a₁`, `x₁'`: the component-1 move data
* `q`: component 2's optional stored draw
* `hmv₁`: the component-1 move
* `hsrc`: the displayed source is `x₁`
* `hpre`: the charged product draw in phase `in₁ q`
* `hI`: the sampling invariant at `src`

The result is the time guard at the move's landing phase. -/
theorem parTimeGuard_move_left (he₁ : G₁.EventTimes t₁ τ₁)
    {src : ParState S₁ S₂ X₁ X₂} {x₁ : X₁} {e₁ : S₁.E} {y₁ x₁' : X₁} {a₁ : S₁.A}
    {q : Option (S₂.E × X₂)} (hmv₁ : G₁.IsMove ⟨x₁, e₁, y₁, a₁, x₁'⟩)
    (hsrc : src.1 = x₁) (hpre : ((𝒫).pre src).Charges
      (Sum.inl e₁, (y₁, src.2.1, .in₁ q)))
    (hI : parSampleInv G₁ G₂ t₁ τ₁ t₂ τ₂ src) :
    parTimeGuard G₁ G₂ t₁ τ₁ t₂ τ₂
      (if G₁.wp e₁ y₁ then (x₁', src.2.1, ParPhase.after₁ q)
        else (x₁', src.2.1, .in₁ q)) := by
  obtain ⟨a, b, φ⟩ := src
  change a = x₁ at hsrc
  subst a
  have step (hφ : φ = .fresh ∨ (∃ p, φ = .pend₁ p) ∨ ∃ p, φ = .pend₂ p)
      (hc : t₂ b ≤ τ₁ y₁) :
      parTimeGuard G₁ G₂ t₁ τ₁ t₂ τ₂
        (if G₁.wp e₁ y₁ then (x₁', b, ParPhase.after₁ q) else (x₁', b, .in₁ q)) := by
    cases hwp : G₁.wp e₁ y₁ with
    | false =>
      cases q with
      | none =>
        have ht₂ := parSG_pre_in₁_none_terminal G₁ G₂ t₁ τ₁ τ₂ hφ hI.1 hpre
        refine ⟨fun _ => ht₂, ?_⟩
        intro p hp
        rw [he₁.keep _ hmv₁ hwp p hp]
        exact ⟨hc, by simp⟩
      | some q =>
        have hq := parSG_pre_in₁_some_times G₁ G₂ t₁ τ₁ τ₂ hφ hpre
        refine ⟨by simp, ?_⟩
        intro p hp
        rw [he₁.keep _ hmv₁ hwp p hp]
        refine ⟨hc, ?_⟩
        intro q' hq'
        injection hq' with hq''
        subst q'
        exact hq.2
    | true =>
      cases q with
      | none =>
        have ht₂ := parSG_pre_in₁_none_terminal G₁ G₂ t₁ τ₁ τ₂ hφ hI.1 hpre
        exact Or.inr (Or.inr ⟨ht₂, (he₁.land_time _ hmv₁ hwp).symm ▸ hc⟩)
      | some q =>
        have hq := parSG_pre_in₁_some_times G₁ G₂ t₁ τ₁ τ₂ hφ hpre
        simp only [↓reduceIte, ParPhase.after₁]
        change t₂ b ≤ t₁ x₁' ∧ t₁ x₁' ≤ τ₂ q.2
        rw [he₁.land_time _ hmv₁ hwp]
        exact ⟨hc, hq.2⟩
  rcases parSG_pre_in₁_phase G₁ G₂ t₁ τ₁ τ₂ hpre with hφ | hφ | ⟨p, hφ⟩ | ⟨p, hφ⟩
  · simp only at hφ
    subst φ
    have hg := hI.2
    cases hwp : G₁.wp e₁ y₁ with
    | false =>
      cases q with
      | none =>
        refine ⟨by simpa using hg.1 rfl, ?_⟩
        intro p hp
        rw [he₁.keep _ hmv₁ hwp p hp]
        exact ⟨(hg.2 (e₁, y₁) hmv₁.1).1, by simp⟩
      | some q =>
        refine ⟨by simp, ?_⟩
        intro p hp
        rw [he₁.keep _ hmv₁ hwp p hp]
        exact hg.2 (e₁, y₁) hmv₁.1
    | true =>
      cases q with
      | none =>
        exact Or.inr (Or.inr ⟨hg.1 rfl,
          (he₁.land_time _ hmv₁ hwp).symm ▸ (hg.2 (e₁, y₁) hmv₁.1).1⟩)
      | some q =>
        simp only [↓reduceIte, ParPhase.after₁]
        change t₂ b ≤ t₁ x₁' ∧ t₁ x₁' ≤ τ₂ q.2
        rw [he₁.land_time _ hmv₁ hwp]
        exact ⟨(hg.2 (e₁, y₁) hmv₁.1).1, (hg.2 (e₁, y₁) hmv₁.1).2 q rfl⟩
  · simp only at hφ
    subst φ
    have ht₁ : G₁.isTerminal x₁ = false := by
      obtain ⟨w, hw, h0⟩ := hmv₁.1
      exact List.isEmpty_eq_false_iff_exists_mem.2 ⟨_, hw⟩
    cases q with
    | none =>
      have ht₂ := parSG_pre_in₁_none_terminal G₁ G₂ t₁ τ₁ τ₂ (Or.inl rfl) hI.1 hpre
      apply step (Or.inl rfl)
      rcases hI.2 with heq | ⟨ht₁', hb⟩ | ⟨ht₂', hb⟩
      · exact heq.symm ▸ he₁.not_past x₁ (e₁, y₁) hmv₁.1
      · simp [ht₁] at ht₁'
      · exact hb.trans (he₁.not_past x₁ (e₁, y₁) hmv₁.1)
    | some q =>
      have hq := parSG_pre_in₁_some_times G₁ G₂ t₁ τ₁ τ₂ (Or.inl rfl) hpre
      have ht₂ : G₂.isTerminal b = false := by
        obtain ⟨w, hw, h0⟩ := hq.1
        exact List.isEmpty_eq_false_iff_exists_mem.2 ⟨_, hw⟩
      apply step (Or.inl rfl)
      rcases hI.2 with heq | ⟨ht₁', hb⟩ | ⟨ht₂', hb⟩
      · exact heq.symm ▸ he₁.not_past x₁ (e₁, y₁) hmv₁.1
      · simp [ht₁] at ht₁'
      · simp [ht₂] at ht₂'
  · simp only at hφ
    subst φ
    apply step (Or.inr (Or.inl ⟨p, rfl⟩))
    have hy := parSG_pre_pend₁_in₁_y G₁ G₂ t₁ τ₁ τ₂ hI.1 hpre
    rw [hy]
    exact hI.2.2
  · simp only at hφ
    subst φ
    apply step (Or.inr (Or.inr ⟨p, rfl⟩))
    exact hI.2.1.trans (he₁.not_past x₁ (e₁, y₁) hmv₁.1)

omit [IsStrictOrderedRing K] [WaitWF D] in
/-- **A component-2 move outside a joint event preserves the sampling time guard.**

* `S₁`, `S₂`: the signatures
* `X₁`, `X₂`, `K`, `D`: the states, scalars and waiting laws
* `[Field K]`, `[LinearOrder K]`: the ordered scalars
* `[DecidableEq X₁]`, `[DecidableEq X₂]`: decidable state equality
* `[NoWait D]`: `D` has a law of no wait
* `G₁`, `G₂`, `μ`, `κ`, `fixed`, `t₁`, `τ₁`, `t₂`, `τ₂`: the data of the race product
* `he₂`: component 2's times are event times
* `src`: the source product state
* `x₂`: the displayed source of component 2
* `e₂`, `y₂`, `a₂`, `x₂'`: the component-2 move data
* `q`: component 1's optional stored draw
* `hmv₂`: the component-2 move
* `hsrc`: the displayed source of component 2 is `x₂`
* `hpre`: the charged product draw in phase `in₂ q`
* `hI`: the sampling invariant at `src`

The result is the time guard at the move's landing phase. -/
theorem parTimeGuard_move_right (he₂ : G₂.EventTimes t₂ τ₂)
    {src : ParState S₁ S₂ X₁ X₂} {x₂ : X₂} {e₂ : S₂.E} {y₂ x₂' : X₂} {a₂ : S₂.A}
    {q : Option (S₁.E × X₁)} (hmv₂ : G₂.IsMove ⟨x₂, e₂, y₂, a₂, x₂'⟩)
    (hsrc : src.2.1 = x₂) (hpre : ((𝒫).pre src).Charges
      (Sum.inr e₂, (src.1, y₂, .in₂ q)))
    (hI : parSampleInv G₁ G₂ t₁ τ₁ t₂ τ₂ src) :
    parTimeGuard G₁ G₂ t₁ τ₁ t₂ τ₂
      (if G₂.wp e₂ y₂ then (src.1, x₂', ParPhase.after₂ q)
        else (src.1, x₂', .in₂ q)) := by
  obtain ⟨a, b, φ⟩ := src
  change b = x₂ at hsrc
  subst b
  have step (hφ : φ = .fresh ∨ (∃ p, φ = .pend₁ p) ∨ ∃ p, φ = .pend₂ p)
      (hc : t₁ a ≤ τ₂ y₂) :
      parTimeGuard G₁ G₂ t₁ τ₁ t₂ τ₂
        (if G₂.wp e₂ y₂ then (a, x₂', ParPhase.after₂ q) else (a, x₂', .in₂ q)) := by
    cases hwp : G₂.wp e₂ y₂ with
    | false =>
      cases q with
      | none =>
        have ht₁ := parSG_pre_in₂_none_terminal G₁ G₂ t₁ τ₁ τ₂ hφ hI.1 hpre
        refine ⟨fun _ => ht₁, ?_⟩
        intro p hp
        rw [he₂.keep _ hmv₂ hwp p hp]
        exact ⟨hc, by simp⟩
      | some q =>
        have hq := parSG_pre_in₂_some_times G₁ G₂ t₁ τ₁ τ₂ hφ hpre
        refine ⟨by simp, ?_⟩
        intro p hp
        rw [he₂.keep _ hmv₂ hwp p hp]
        refine ⟨hc, ?_⟩
        intro p' hp'
        injection hp' with hp''
        subst p'
        exact hq.2
    | true =>
      cases q with
      | none =>
        have ht₁ := parSG_pre_in₂_none_terminal G₁ G₂ t₁ τ₁ τ₂ hφ hI.1 hpre
        exact Or.inr (Or.inl ⟨ht₁, (he₂.land_time _ hmv₂ hwp).symm ▸ hc⟩)
      | some q =>
        have hq := parSG_pre_in₂_some_times G₁ G₂ t₁ τ₁ τ₂ hφ hpre
        simp only [↓reduceIte, ParPhase.after₂]
        change t₁ a ≤ t₂ x₂' ∧ t₂ x₂' ≤ τ₁ q.2
        rw [he₂.land_time _ hmv₂ hwp]
        exact ⟨hc, hq.2⟩
  rcases parSG_pre_in₂_phase G₁ G₂ t₁ τ₁ τ₂ hpre with hφ | hφ | ⟨p, hφ⟩ | ⟨p, hφ⟩
  · simp only at hφ
    subst φ
    have hg := hI.2
    cases hwp : G₂.wp e₂ y₂ with
    | false =>
      cases q with
      | none =>
        refine ⟨by simpa using hg.1 rfl, ?_⟩
        intro p hp
        rw [he₂.keep _ hmv₂ hwp p hp]
        exact ⟨(hg.2 (e₂, y₂) hmv₂.1).1, by simp⟩
      | some q =>
        refine ⟨by simp, ?_⟩
        intro p hp
        rw [he₂.keep _ hmv₂ hwp p hp]
        exact hg.2 (e₂, y₂) hmv₂.1
    | true =>
      cases q with
      | none =>
        exact Or.inr (Or.inl ⟨hg.1 rfl,
          (he₂.land_time _ hmv₂ hwp).symm ▸ (hg.2 (e₂, y₂) hmv₂.1).1⟩)
      | some q =>
        simp only [↓reduceIte, ParPhase.after₂]
        change t₁ a ≤ t₂ x₂' ∧ t₂ x₂' ≤ τ₁ q.2
        rw [he₂.land_time _ hmv₂ hwp]
        exact ⟨(hg.2 (e₂, y₂) hmv₂.1).1, (hg.2 (e₂, y₂) hmv₂.1).2 q rfl⟩
  · simp only at hφ
    subst φ
    have ht₂ : G₂.isTerminal x₂ = false := by
      obtain ⟨w, hw, h0⟩ := hmv₂.1
      exact List.isEmpty_eq_false_iff_exists_mem.2 ⟨_, hw⟩
    cases q with
    | none =>
      apply step (Or.inl rfl)
      rcases hI.2 with heq | ⟨ht₁, hb⟩ | ⟨ht₂', hb⟩
      · exact heq ▸ he₂.not_past x₂ (e₂, y₂) hmv₂.1
      · exact hb.trans (he₂.not_past x₂ (e₂, y₂) hmv₂.1)
      · simp [ht₂] at ht₂'
    | some q =>
      have hq := parSG_pre_in₂_some_times G₁ G₂ t₁ τ₁ τ₂ (Or.inl rfl) hpre
      have ht₁ : G₁.isTerminal a = false := by
        obtain ⟨w, hw, h0⟩ := hq.1
        exact List.isEmpty_eq_false_iff_exists_mem.2 ⟨_, hw⟩
      apply step (Or.inl rfl)
      rcases hI.2 with heq | ⟨ht₁', hb⟩ | ⟨ht₂', hb⟩
      · exact heq ▸ he₂.not_past x₂ (e₂, y₂) hmv₂.1
      · simp [ht₁] at ht₁'
      · simp [ht₂] at ht₂'
  · simp only at hφ
    subst φ
    apply step (Or.inr (Or.inl ⟨p, rfl⟩))
    exact hI.2.1.trans (he₂.not_past x₂ (e₂, y₂) hmv₂.1)
  · simp only at hφ
    subst φ
    apply step (Or.inr (Or.inr ⟨p, rfl⟩))
    have hy := parSG_pre_pend₂_in₂_y G₁ G₂ t₁ τ₁ τ₂ hI.1 hpre
    rw [hy]
    exact hI.2.2

omit [IsStrictOrderedRing K] [WaitWF D] in
/-- **A component-1 move in a joint event preserves the sampling time guard.**

* `S₁`, `S₂`: the signatures
* `X₁`, `X₂`, `K`, `D`: the states, scalars and waiting laws
* `[Field K]`, `[LinearOrder K]`: the ordered scalars
* `[DecidableEq X₁]`, `[DecidableEq X₂]`: decidable state equality
* `[NoWait D]`: `D` has a law of no wait
* `G₁`, `G₂`, `μ`, `κ`, `fixed`, `t₁`, `τ₁`, `t₂`, `τ₂`: the data of the race product
* `he₁`: component 1's times are event times
* `src`: the source product state
* `x₁`, `e₁`, `y₁`, `a₁`, `x₁'`: the component-1 move data
* `old`, `p₂`: the pre-joint state and component-2 draw
* `hmv₁`: the component-1 move
* `hsrc`: the displayed source is `x₁`
* `hpre`: the charged product draw in phase `joint₁ old p₂`
* `hI`: the sampling invariant at `src`

The result is the time guard at the joint landing phase. -/
theorem parTimeGuard_move_joint₁ (he₁ : G₁.EventTimes t₁ τ₁)
    {src : ParState S₁ S₂ X₁ X₂} {x₁ : X₁} {e₁ : S₁.E} {y₁ x₁' : X₁} {a₁ : S₁.A}
    {old : X₁} {p₂ : S₂.E × X₂} (hmv₁ : G₁.IsMove ⟨x₁, e₁, y₁, a₁, x₁'⟩)
    (hsrc : src.1 = x₁) (hpre : ((𝒫).pre src).Charges
      (Sum.inl e₁, (y₁, src.2.1, .joint₁ old p₂)))
    (hI : parSampleInv G₁ G₂ t₁ τ₁ t₂ τ₂ src) :
    parTimeGuard G₁ G₂ t₁ τ₁ t₂ τ₂
      (if G₁.wp e₁ y₁ then (old, src.2.1, .jointMid x₁' p₂)
        else (x₁', src.2.1, .joint₁ old p₂)) := by
  obtain ⟨a, b, φ⟩ := src
  change a = x₁ at hsrc
  subst a
  have step (hφ : φ = .fresh ∨ (∃ p, φ = .pend₁ p) ∨ ∃ p, φ = .pend₂ p)
      (hc : t₂ b ≤ τ₁ y₁) (ht : τ₁ y₁ = τ₂ p₂.2) :
      parTimeGuard G₁ G₂ t₁ τ₁ t₂ τ₂
        (if G₁.wp e₁ y₁ then (old, b, .jointMid x₁' p₂) else (x₁', b, .joint₁ old p₂)) := by
    cases hwp : G₁.wp e₁ y₁ with
    | false =>
      change ∀ p, (G₁.pre x₁').Charges p → t₂ b ≤ τ₁ p.2 ∧ τ₁ p.2 = τ₂ p₂.2
      intro p hp
      rw [he₁.keep _ hmv₁ hwp p hp]
      exact ⟨hc, ht⟩
    | true =>
      change t₁ x₁' = τ₂ p₂.2
      rw [he₁.land_time _ hmv₁ hwp]
      exact ht
  rcases parSG_pre_joint₁_phase G₁ G₂ t₁ τ₁ τ₂ hpre with hφ | hφ | ⟨p, hφ⟩ | ⟨p, hφ⟩
  · simp only at hφ
    subst φ
    have hg := hI.2
    cases hwp : G₁.wp e₁ y₁ with
    | false =>
      change ∀ p, (G₁.pre x₁').Charges p → t₂ b ≤ τ₁ p.2 ∧ τ₁ p.2 = τ₂ p₂.2
      intro p hp
      rw [he₁.keep _ hmv₁ hwp p hp]
      exact hg (e₁, y₁) hmv₁.1
    | true =>
      change t₁ x₁' = τ₂ p₂.2
      rw [he₁.land_time _ hmv₁ hwp]
      exact (hg (e₁, y₁) hmv₁.1).2
  · simp only at hφ
    subst φ
    have ht := parSG_pre_joint₁_times G₁ G₂ t₁ τ₁ τ₂ (Or.inl rfl) hpre
    apply step (Or.inl rfl) _ ht.2
    have ht₁ : G₁.isTerminal x₁ = false := by
      obtain ⟨w, hw, h0⟩ := hmv₁.1
      exact List.isEmpty_eq_false_iff_exists_mem.2 ⟨_, hw⟩
    have ht₂ : G₂.isTerminal b = false := by
      obtain ⟨w, hw, h0⟩ := ht.1
      exact List.isEmpty_eq_false_iff_exists_mem.2 ⟨_, hw⟩
    have heq : t₁ x₁ = t₂ b := by
      rcases hI.2 with heq | ht₁' | ht₂'
      · exact heq
      · simp [ht₁] at ht₁'
      · simp [ht₂] at ht₂'
    exact heq.symm ▸ he₁.not_past x₁ (e₁, y₁) hmv₁.1
  · simp only at hφ
    subst φ
    have ht := parSG_pre_joint₁_times G₁ G₂ t₁ τ₁ τ₂ (Or.inr (Or.inl ⟨p, rfl⟩)) hpre
    apply step (Or.inr (Or.inl ⟨p, rfl⟩)) _ ht.2
    have hy := parSG_pre_pend₁_joint₁_y G₁ G₂ t₁ τ₁ τ₂ hI.1 hpre
    rw [hy]
    exact hI.2.2
  · simp only at hφ
    subst φ
    have ht := parSG_pre_joint₁_times G₁ G₂ t₁ τ₁ τ₂ (Or.inr (Or.inr ⟨p, rfl⟩)) hpre
    apply step (Or.inr (Or.inr ⟨p, rfl⟩)) _ ht.2
    exact hI.2.1.trans (he₁.not_past x₁ (e₁, y₁) hmv₁.1)

omit [IsStrictOrderedRing K] [WaitWF D] in
/-- **A component-2 move in a joint event preserves the sampling time guard.**

* `S₁`, `S₂`: the signatures
* `X₁`, `X₂`, `K`, `D`: the states, scalars and waiting laws
* `[Field K]`, `[LinearOrder K]`: the ordered scalars
* `[DecidableEq X₁]`, `[DecidableEq X₂]`: decidable state equality
* `[NoWait D]`: `D` has a law of no wait
* `G₁`, `G₂`, `μ`, `κ`, `fixed`, `t₁`, `τ₁`, `t₂`, `τ₂`: the data of the race product
* `he₂`: component 2's times are event times
* `src`: the source product state
* `x₂`, `e₂`, `y₂`, `a₂`, `x₂'`: the component-2 move data
* `new`: component 1's stored landing
* `hmv₂`: the component-2 move
* `hsrc`: the displayed source of component 2 is `x₂`
* `hpre`: the charged product draw in phase `joint₂ new`
* `hI`: the sampling invariant at `src`

The result is the time guard at the joint landing phase. -/
theorem parTimeGuard_move_joint₂ (he₂ : G₂.EventTimes t₂ τ₂)
    {src : ParState S₁ S₂ X₁ X₂} {x₂ : X₂} {e₂ : S₂.E} {y₂ x₂' : X₂} {a₂ : S₂.A}
    {new : X₁} (hmv₂ : G₂.IsMove ⟨x₂, e₂, y₂, a₂, x₂'⟩)
    (hsrc : src.2.1 = x₂) (hpre : ((𝒫).pre src).Charges
      (Sum.inr e₂, (src.1, y₂, .joint₂ new)))
    (hI : parSampleInv G₁ G₂ t₁ τ₁ t₂ τ₂ src) :
    parTimeGuard G₁ G₂ t₁ τ₁ t₂ τ₂
      (if G₂.wp e₂ y₂ then (new, x₂', .fresh) else (src.1, x₂', .joint₂ new)) := by
  obtain ⟨a, b, φ⟩ := src
  change b = x₂ at hsrc
  subst b
  rcases parSG_pre_joint₂_phase hpre with ⟨p, hφ⟩ | hφ
  · simp only at hφ
    subst φ
    have hp : p = (e₂, y₂) := by
      change (EventGameForm.parPre G₁ G₂ t₁ τ₁ τ₂ (a, x₂, .jointMid new p)).Charges
        (Sum.inr e₂, (a, y₂, .joint₂ new)) at hpre
      simp only [EventGameForm.parPre] at hpre
      have hg : (G₂.pre x₂).Charges p ∧ t₁ a ≤ t₁ new := hI.1
      rw [ite_eq_left hg] at hpre
      have he := FinDist.Charges.of_pure hpre
      simp only [Prod.mk.injEq, Sum.inr.injEq] at he
      exact Prod.ext he.1.symm he.2.2.1.symm
    subst p
    cases hwp : G₂.wp e₂ y₂ with
    | false =>
      change ∀ p, (G₂.pre x₂').Charges p → t₁ new = τ₂ p.2
      intro p hp
      rw [he₂.keep _ hmv₂ hwp p hp]
      exact hI.2
    | true =>
      simp only [↓reduceIte, parTimeGuard]
      exact Or.inl (hI.2.trans (he₂.land_time _ hmv₂ hwp).symm)
  · simp only at hφ
    subst φ
    cases hwp : G₂.wp e₂ y₂ with
    | false =>
      change ∀ p, (G₂.pre x₂').Charges p → t₁ new = τ₂ p.2
      intro p hp
      rw [he₂.keep _ hmv₂ hwp p hp]
      exact hI.2 (e₂, y₂) hmv₂.1
    | true =>
      simp only [↓reduceIte, parTimeGuard]
      exact Or.inl ((hI.2 (e₂, y₂) hmv₂.1).trans (he₂.land_time _ hmv₂ hwp).symm)

omit [IsStrictOrderedRing K] [WaitWF D] in
/-- **A completed joint event has equal component landing times.**

* `S₁`, `S₂`: the signatures
* `X₁`, `X₂`, `K`, `D`: the states, scalars and waiting laws
* `[Field K]`, `[LinearOrder K]`: the ordered scalars
* `[DecidableEq X₁]`, `[DecidableEq X₂]`: decidable state equality
* `[NoWait D]`: `D` has a law of no wait
* `G₁`, `G₂`, `μ`, `κ`, `fixed`, `t₁`, `τ₁`, `t₂`, `τ₂`: the data of the race product
* `he₂`: component 2's times are event times
* `src`: the source product state
* `x₂`, `e₂`, `y₂`, `a₂`, `x₂'`: the component-2 move data
* `new`: component 1's stored landing
* `hmv₂`: the component-2 move
* `hsrc`: the displayed source of component 2 is `x₂`
* `hwp`: the move is a waypoint
* `hpre`: the charged product draw in phase `joint₂ new`
* `hI`: the sampling invariant at `src`

The result is `t₁ new = t₂ x₂'`. -/
theorem parTimeGuard_joint₂_time (he₂ : G₂.EventTimes t₂ τ₂)
    {src : ParState S₁ S₂ X₁ X₂} {x₂ : X₂} {e₂ : S₂.E} {y₂ x₂' : X₂} {a₂ : S₂.A}
    {new : X₁} (hmv₂ : G₂.IsMove ⟨x₂, e₂, y₂, a₂, x₂'⟩)
    (hsrc : src.2.1 = x₂) (hwp : G₂.wp e₂ y₂ = true)
    (hpre : ((𝒫).pre src).Charges (Sum.inr e₂, (src.1, y₂, .joint₂ new)))
    (hI : parSampleInv G₁ G₂ t₁ τ₁ t₂ τ₂ src) : t₁ new = t₂ x₂' := by
  obtain ⟨a, b, φ⟩ := src
  change b = x₂ at hsrc
  subst b
  rcases parSG_pre_joint₂_phase hpre with ⟨p, hφ⟩ | hφ
  · simp only at hφ
    subst φ
    have hp : p = (e₂, y₂) := by
      change (EventGameForm.parPre G₁ G₂ t₁ τ₁ τ₂ (a, x₂, .jointMid new p)).Charges
        (Sum.inr e₂, (a, y₂, .joint₂ new)) at hpre
      simp only [EventGameForm.parPre] at hpre
      have hg : (G₂.pre x₂).Charges p ∧ t₁ a ≤ t₁ new := hI.1
      rw [ite_eq_left hg] at hpre
      have he := FinDist.Charges.of_pure hpre
      simp only [Prod.mk.injEq, Sum.inr.injEq] at he
      exact Prod.ext he.1.symm he.2.2.1.symm
    subst p
    exact hI.2.trans (he₂.land_time _ hmv₂ hwp).symm
  · simp only at hφ
    subst φ
    exact (hI.2 (e₂, y₂) hmv₂.1).trans (he₂.land_time _ hmv₂ hwp).symm

omit [IsStrictOrderedRing K] [WaitWF D] in
/-- **Every product move preserves the sampling invariant.**

* `S₁`, `S₂`: the signatures
* `X₁`, `X₂`, `K`, `D`: the states, scalars and waiting laws
* `[Field K]`, `[LinearOrder K]`: the ordered scalars
* `[DecidableEq X₁]`, `[DecidableEq X₂]`: decidable state equality
* `[NoWait D]`: `D` has a law of no wait
* `G₁`, `G₂`, `μ`, `κ`, `fixed`, `t₁`, `τ₁`, `t₂`, `τ₂`: the data of the race product
* `hmatch`: every owner of a component-2 draw is matched back to itself
* `hwe₁`, `hwe₂`: every component play ends with a waypoint move
* `hti₁`: component 1's time is in its state
* `he₁`, `he₂`: both components' times are event times
* `m`: the product move
* `hmv`: it is a move of the product
* `hI`: the sampling invariant at its source

The result is the sampling invariant at its landing. -/
theorem parSampleInv_move (hmatch : EventGameForm.ParMatched G₂ μ κ)
    (hwe₁ : G₁.WaypointBeforeEnd) (hwe₂ : G₂.WaypointBeforeEnd)
    (hti₁ : G₁.TimeInState fixed t₁)
    (he₁ : G₁.EventTimes t₁ τ₁) (he₂ : G₂.EventTimes t₂ τ₂)
    {m : Move (GameSig.par S₁ S₂ κ) (ParState S₁ S₂ X₁ X₂)}
    (hmv : (𝒫).IsMove m) (hI : parSampleInv G₁ G₂ t₁ τ₁ t₂ τ₂ m.src) :
    parSampleInv G₁ G₂ t₁ τ₁ t₂ τ₂ m.dst := by
  obtain ⟨src, e, y, a, dst⟩ := m
  have hpre := hmv.1
  rcases EventGameForm.parA_isMove_cases hmatch hmv with
    ⟨x₁, x₂, e₁, y₁, a₁, x₁', q, hmv₁, hsrc₁, hsrc₂, -, -, rfl, rfl, rfl, rfl⟩ |
    ⟨x₁, x₂, e₂, y₂, a₂, x₂', q, hmv₂, hsrc₁, hsrc₂, -, -, rfl, rfl, rfl, rfl⟩ |
    ⟨x₁, x₂, old, p₂, e₁, y₁, a₁, x₁', hmv₁, hsrc₁, hsrc₂, hp₂, hold, -, -, rfl, rfl, rfl, rfl⟩ |
    ⟨x₁, x₂, new, e₂, y₂, a₂, x₂', hmv₂, hsrc₁, hsrc₂, hnew, -, -, rfl, rfl, rfl, rfl⟩
  · simp only [← hsrc₂, GameSig.par] at hpre ⊢
    refine ⟨?_, ?_⟩
    · simpa only [← hsrc₂] using parPathInv_move G₁ G₂ μ κ fixed t₁ τ₁ t₂ τ₂ hmatch hwe₁ hwe₂ hti₁ he₁ hmv hI.1
    · have htime := (parTimeGuard_move_left G₁ G₂ μ κ fixed t₁ τ₁ t₂ τ₂ he₁ hmv₁ hsrc₁ (q := q) hpre hI)
      simpa only [← hsrc₂] using htime
  · simp only [← hsrc₁, GameSig.par] at hpre ⊢
    refine ⟨?_, ?_⟩
    · simpa only [← hsrc₁] using parPathInv_move G₁ G₂ μ κ fixed t₁ τ₁ t₂ τ₂ hmatch hwe₁ hwe₂ hti₁ he₁ hmv hI.1
    · have htime := (parTimeGuard_move_right G₁ G₂ μ κ fixed t₁ τ₁ t₂ τ₂ he₂ hmv₂ hsrc₂ (q := q) hpre hI)
      simpa only [← hsrc₂] using htime
  · simp only [← hsrc₂, GameSig.par] at hpre ⊢
    refine ⟨?_, ?_⟩
    · simpa only [← hsrc₂] using parPathInv_move G₁ G₂ μ κ fixed t₁ τ₁ t₂ τ₂ hmatch hwe₁ hwe₂ hti₁ he₁ hmv hI.1
    · have htime := (parTimeGuard_move_joint₁ G₁ G₂ μ κ fixed t₁ τ₁ t₂ τ₂ he₁ hmv₁ hsrc₁ (old := old) (p₂ := p₂) hpre hI)
      simpa only [← hsrc₂] using htime
  · simp only [← hsrc₁, GameSig.par] at hpre ⊢
    refine ⟨?_, ?_⟩
    · simpa only [← hsrc₁] using parPathInv_move G₁ G₂ μ κ fixed t₁ τ₁ t₂ τ₂ hmatch hwe₁ hwe₂ hti₁ he₁ hmv hI.1
    · have htime := (parTimeGuard_move_joint₂ G₁ G₂ μ κ fixed t₁ τ₁ t₂ τ₂ he₂ hmv₂ hsrc₂ (new := new) hpre hI)
      simpa only [← hsrc₁] using htime

omit [IsStrictOrderedRing K] [WaitWF D] in
/-- **The sampling invariant holds at the end of every product history.**

* `S₁`, `S₂`: the signatures
* `X₁`, `X₂`, `K`, `D`: the states, scalars and waiting laws
* `[Field K]`, `[LinearOrder K]`: the ordered scalars
* `[DecidableEq X₁]`, `[DecidableEq X₂]`: decidable state equality
* `[NoWait D]`: `D` has a law of no wait
* `G₁`, `G₂`, `μ`, `κ`, `fixed`, `t₁`, `τ₁`, `t₂`, `τ₂`: the data of the race product
* `hmatch`: every owner of a component-2 draw is matched back to itself
* `hwe₁`, `hwe₂`: every component play ends with a waypoint move
* `hti₁`: component 1's time is in its state
* `he₁`, `he₂`: both components' times are event times
* `x`, `h`: the start state and product history
* `hh`: `h` is a history from `x`
* `hI`: the sampling invariant at `x`

The result is the sampling invariant at `endState x h`. -/
theorem parSampleInv_endState_of_isHistory (hmatch : EventGameForm.ParMatched G₂ μ κ)
    (hwe₁ : G₁.WaypointBeforeEnd) (hwe₂ : G₂.WaypointBeforeEnd)
    (hti₁ : G₁.TimeInState fixed t₁)
    (he₁ : G₁.EventTimes t₁ τ₁) (he₂ : G₂.EventTimes t₂ τ₂)
    {x : ParState S₁ S₂ X₁ X₂}
    {h : List (Move (GameSig.par S₁ S₂ κ) (ParState S₁ S₂ X₁ X₂))}
    (hh : (𝒫).IsHistory x h) (hI : parSampleInv G₁ G₂ t₁ τ₁ t₂ τ₂ x) :
    parSampleInv G₁ G₂ t₁ τ₁ t₂ τ₂ (EventGameForm.endState x h) := by
  induction h generalizing x with
  | nil => simpa [EventGameForm.endState] using hI
  | cons m h ih =>
    obtain ⟨rfl, hmv, hh⟩ := hh
    rw [EventGameForm.endState_cons]
    exact ih hh (parSampleInv_move G₁ G₂ μ κ fixed t₁ τ₁ t₂ τ₂ hmatch hwe₁ hwe₂ hti₁ he₁ he₂ hmv hI)

omit [IsStrictOrderedRing K] [WaitWF D] in
/-- **Component 2 is no later than a completed component-1 waypoint with no pending draw.**

* `S₁`, `S₂`: the signatures
* `X₁`, `X₂`, `K`, `D`: the states, scalars and waiting laws
* `[Field K]`, `[LinearOrder K]`: the ordered scalars
* `[DecidableEq X₁]`, `[DecidableEq X₂]`: decidable state equality
* `[NoWait D]`: `D` has a law of no wait
* `G₁`, `G₂`, `μ`, `κ`, `fixed`, `t₁`, `τ₁`, `t₂`, `τ₂`: the data of the race product
* `he₁`: component 1's times are event times
* `src`: the source product state
* `x₁`, `e₁`, `y₁`, `a₁`, `x₁'`: the component-1 move data
* `hmv₁`: the component-1 move
* `hsrc`: the displayed source is `x₁`
* `hwp`: the move is a waypoint
* `hpre`: the charged product draw in phase `in₁ none`
* `hI`: the sampling invariant at `src`

The result is `t₂ src.2.1 ≤ t₁ x₁'`. -/
theorem parTimeGuard_after₁_none_time (he₁ : G₁.EventTimes t₁ τ₁)
    {src : ParState S₁ S₂ X₁ X₂} {x₁ : X₁} {e₁ : S₁.E} {y₁ x₁' : X₁} {a₁ : S₁.A}
    (hmv₁ : G₁.IsMove ⟨x₁, e₁, y₁, a₁, x₁'⟩) (hsrc : src.1 = x₁)
    (hwp : G₁.wp e₁ y₁ = true)
    (hpre : ((𝒫).pre src).Charges (Sum.inl e₁, (y₁, src.2.1, .in₁ none)))
    (hI : parSampleInv G₁ G₂ t₁ τ₁ t₂ τ₂ src) : t₂ src.2.1 ≤ t₁ x₁' := by
  obtain ⟨a, b, φ⟩ := src
  change a = x₁ at hsrc
  subst a
  have ht₁ : G₁.isTerminal x₁ = false := by
    obtain ⟨w, hw, h0⟩ := hmv₁.1
    exact List.isEmpty_eq_false_iff_exists_mem.2 ⟨_, hw⟩
  rcases parSG_pre_in₁_phase G₁ G₂ t₁ τ₁ τ₂ hpre with hφ | hφ | ⟨p, hφ⟩ | ⟨p, hφ⟩
  · simp only at hφ
    subst φ
    exact (he₁.land_time _ hmv₁ hwp).symm ▸ ((hI.2).2 (e₁, y₁) hmv₁.1).1
  · simp only at hφ
    subst φ
    have ht₂ := parSG_pre_in₁_none_terminal G₁ G₂ t₁ τ₁ τ₂ (Or.inl rfl) hI.1 hpre
    have hb : t₂ b ≤ τ₁ y₁ := by
      rcases hI.2 with heq | ⟨ht₁', hb⟩ | ⟨ht₂', hb⟩
      · exact heq.symm ▸ he₁.not_past x₁ (e₁, y₁) hmv₁.1
      · simp [ht₁] at ht₁'
      · exact hb.trans (he₁.not_past x₁ (e₁, y₁) hmv₁.1)
    exact (he₁.land_time _ hmv₁ hwp).symm ▸ hb
  · simp only at hφ
    subst φ
    have hy := parSG_pre_pend₁_in₁_y G₁ G₂ t₁ τ₁ τ₂ hI.1 hpre
    exact (he₁.land_time _ hmv₁ hwp).symm ▸ (hy.symm ▸ hI.2.2)
  · simp only at hφ
    subst φ
    exact (he₁.land_time _ hmv₁ hwp).symm ▸
      hI.2.1.trans (he₁.not_past x₁ (e₁, y₁) hmv₁.1)

omit [IsStrictOrderedRing K] [WaitWF D] in
/-- **Component 1 is no later than a completed component-2 waypoint with no pending draw.**

* `S₁`, `S₂`: the signatures
* `X₁`, `X₂`, `K`, `D`: the states, scalars and waiting laws
* `[Field K]`, `[LinearOrder K]`: the ordered scalars
* `[DecidableEq X₁]`, `[DecidableEq X₂]`: decidable state equality
* `[NoWait D]`: `D` has a law of no wait
* `G₁`, `G₂`, `μ`, `κ`, `fixed`, `t₁`, `τ₁`, `t₂`, `τ₂`: the data of the race product
* `he₂`: component 2's times are event times
* `src`: the source product state
* `x₂`, `e₂`, `y₂`, `a₂`, `x₂'`: the component-2 move data
* `hmv₂`: the component-2 move
* `hsrc`: the displayed source of component 2 is `x₂`
* `hwp`: the move is a waypoint
* `hpre`: the charged product draw in phase `in₂ none`
* `hI`: the sampling invariant at `src`

The result is `t₁ src.1 ≤ t₂ x₂'`. -/
theorem parTimeGuard_after₂_none_time (he₂ : G₂.EventTimes t₂ τ₂)
    {src : ParState S₁ S₂ X₁ X₂} {x₂ : X₂} {e₂ : S₂.E} {y₂ x₂' : X₂} {a₂ : S₂.A}
    (hmv₂ : G₂.IsMove ⟨x₂, e₂, y₂, a₂, x₂'⟩) (hsrc : src.2.1 = x₂)
    (hwp : G₂.wp e₂ y₂ = true)
    (hpre : ((𝒫).pre src).Charges (Sum.inr e₂, (src.1, y₂, .in₂ none)))
    (hI : parSampleInv G₁ G₂ t₁ τ₁ t₂ τ₂ src) : t₁ src.1 ≤ t₂ x₂' := by
  obtain ⟨a, b, φ⟩ := src
  change b = x₂ at hsrc
  subst b
  have ht₂ : G₂.isTerminal x₂ = false := by
    obtain ⟨w, hw, h0⟩ := hmv₂.1
    exact List.isEmpty_eq_false_iff_exists_mem.2 ⟨_, hw⟩
  rcases parSG_pre_in₂_phase G₁ G₂ t₁ τ₁ τ₂ hpre with hφ | hφ | ⟨p, hφ⟩ | ⟨p, hφ⟩
  · simp only at hφ
    subst φ
    exact (he₂.land_time _ hmv₂ hwp).symm ▸ ((hI.2).2 (e₂, y₂) hmv₂.1).1
  · simp only at hφ
    subst φ
    have hb : t₁ a ≤ τ₂ y₂ := by
      rcases hI.2 with heq | ⟨ht₁', hb⟩ | ⟨ht₂', hb⟩
      · exact heq ▸ he₂.not_past x₂ (e₂, y₂) hmv₂.1
      · exact hb.trans (he₂.not_past x₂ (e₂, y₂) hmv₂.1)
      · simp [ht₂] at ht₂'
    exact (he₂.land_time _ hmv₂ hwp).symm ▸ hb
  · simp only at hφ
    subst φ
    exact (he₂.land_time _ hmv₂ hwp).symm ▸
      hI.2.1.trans (he₂.not_past x₂ (e₂, y₂) hmv₂.1)
  · simp only at hφ
    subst φ
    have hy := parSG_pre_pend₂_in₂_y G₁ G₂ t₁ τ₁ τ₂ hI.1 hpre
    exact (he₂.land_time _ hmv₂ hwp).symm ▸ (hy.symm ▸ hI.2.2)

omit [IsStrictOrderedRing K] [WaitWF D] in
/-- **Component 2 is no later than any completed component-1 waypoint.**

* `S₁`, `S₂`: the signatures
* `X₁`, `X₂`, `K`, `D`: the states, scalars and waiting laws
* `[Field K]`, `[LinearOrder K]`: the ordered scalars
* `[DecidableEq X₁]`, `[DecidableEq X₂]`: decidable state equality
* `[NoWait D]`: `D` has a law of no wait
* `G₁`, `G₂`, `μ`, `κ`, `fixed`, `t₁`, `τ₁`, `t₂`, `τ₂`: the data of the race product
* `he₁`: component 1's times are event times
* `src`, `x₁`, `e₁`, `y₁`, `a₁`, `x₁'`, `q`: the move and optional stored draw
* `hmv₁`: the component-1 move
* `hsrc`: the displayed source is `x₁`
* `hwp`: the move is a waypoint
* `hpre`: the charged product draw in phase `in₁ q`
* `hIpre`, `hIpost`: the sampling invariant before and after the move

The result is `t₂ src.2.1 ≤ t₁ x₁'`. -/
theorem parTimeGuard_after₁_le (he₁ : G₁.EventTimes t₁ τ₁)
    {src : ParState S₁ S₂ X₁ X₂} {x₁ : X₁} {e₁ : S₁.E} {y₁ x₁' : X₁} {a₁ : S₁.A}
    {q : Option (S₂.E × X₂)}
    (hmv₁ : G₁.IsMove ⟨x₁, e₁, y₁, a₁, x₁'⟩) (hsrc : src.1 = x₁)
    (hwp : G₁.wp e₁ y₁ = true)
    (hpre : ((𝒫).pre src).Charges (Sum.inl e₁, (y₁, src.2.1, .in₁ q)))
    (hIpre : parSampleInv G₁ G₂ t₁ τ₁ t₂ τ₂ src)
    (hIpost : parSampleInv G₁ G₂ t₁ τ₁ t₂ τ₂
      (x₁', src.2.1, ParPhase.after₁ q)) : t₂ src.2.1 ≤ t₁ x₁' := by
  cases q with
  | none => exact parTimeGuard_after₁_none_time G₁ G₂ μ κ fixed t₁ τ₁ t₂ τ₂ he₁ hmv₁ hsrc hwp hpre hIpre
  | some q =>
    have ht := hIpost.2
    simp only [ParPhase.after₁, parTimeGuard] at ht
    exact ht.1

omit [IsStrictOrderedRing K] [WaitWF D] in
/-- **Component 1 is no later than any completed component-2 waypoint.**

* `S₁`, `S₂`: the signatures
* `X₁`, `X₂`, `K`, `D`: the states, scalars and waiting laws
* `[Field K]`, `[LinearOrder K]`: the ordered scalars
* `[DecidableEq X₁]`, `[DecidableEq X₂]`: decidable state equality
* `[NoWait D]`: `D` has a law of no wait
* `G₁`, `G₂`, `μ`, `κ`, `fixed`, `t₁`, `τ₁`, `t₂`, `τ₂`: the data of the race product
* `he₂`: component 2's times are event times
* `src`, `x₂`, `e₂`, `y₂`, `a₂`, `x₂'`, `q`: the move and optional stored draw
* `hmv₂`: the component-2 move
* `hsrc`: the displayed source is `x₂`
* `hwp`: the move is a waypoint
* `hpre`: the charged product draw in phase `in₂ q`
* `hIpre`, `hIpost`: the sampling invariant before and after the move

The result is `t₁ src.1 ≤ t₂ x₂'`. -/
theorem parTimeGuard_after₂_le (he₂ : G₂.EventTimes t₂ τ₂)
    {src : ParState S₁ S₂ X₁ X₂} {x₂ : X₂} {e₂ : S₂.E} {y₂ x₂' : X₂} {a₂ : S₂.A}
    {q : Option (S₁.E × X₁)}
    (hmv₂ : G₂.IsMove ⟨x₂, e₂, y₂, a₂, x₂'⟩) (hsrc : src.2.1 = x₂)
    (hwp : G₂.wp e₂ y₂ = true)
    (hpre : ((𝒫).pre src).Charges (Sum.inr e₂, (src.1, y₂, .in₂ q)))
    (hIpre : parSampleInv G₁ G₂ t₁ τ₁ t₂ τ₂ src)
    (hIpost : parSampleInv G₁ G₂ t₁ τ₁ t₂ τ₂
      (src.1, x₂', ParPhase.after₂ q)) : t₁ src.1 ≤ t₂ x₂' := by
  cases q with
  | none => exact parTimeGuard_after₂_none_time G₁ G₂ μ κ fixed t₁ τ₁ t₂ τ₂ he₂ hmv₂ hsrc hwp hpre hIpre
  | some q =>
    have ht := hIpost.2
    simp only [ParPhase.after₂, parTimeGuard] at ht
    exact ht.1

end Preservation

section Waypoint

variable {S : GameSig} {X K D : Type} [Zero K]

/-- **A history ending in one move decomposes into its prefix and that move.**

* `S`: the signature
* `X`, `K`, `D`: the states, scalars and waiting laws
* `[Zero K]`: the zero used by histories
* `G`: the game form
* `x`: the start state
* `l`, `m`: the prefix and final move
* `hh`: the complete snoc history

The result is the prefix history, the final move's source, and its validity. -/
theorem parSG_isHistory_snoc (G : EventGameForm S X K D) {x : X}
    {l : List (Move S X)} {m : Move S X} (hh : G.IsHistory x (l ++ [m])) :
    G.IsHistory x l ∧ m.src = EventGameForm.endState x l ∧ G.IsMove m := by
  induction l generalizing x with
  | nil => simpa [EventGameForm.IsHistory, EventGameForm.endState] using hh
  | cons a l ih =>
    obtain ⟨hsrc, hmv, hh⟩ := hh
    obtain ⟨hl, hms, hm⟩ := ih hh
    exact ⟨⟨hsrc, hmv, hl⟩, by simpa [EventGameForm.endState_cons] using hms, hm⟩

omit [Zero K] in
/-- **The last waypoint after appending one move.**

* `S`: the signature
* `X`, `K`, `D`: the states, scalars and waiting laws
* `[LinearOrder K]`: the order of times
* `G`: the game form
* `t`: the time at each state
* `T`: the time bound
* `x₀`: the start state
* `l`, `m`: the prefix and final move

The result replaces the previous answer exactly when the new move is a waypoint in time. -/
theorem lastWaypointBy_snoc [LinearOrder K] (G : EventGameForm S X K D)
    (t : X → K) (T : K) (x₀ : X) (l : List (Move S X)) (m : Move S X) :
    G.lastWaypointBy t T x₀ (l ++ [m]) =
      if G.wp m.e m.y && decide (t m.dst ≤ T) then m.dst else G.lastWaypointBy t T x₀ l := by
  simp only [EventGameForm.lastWaypointBy, List.filter_append, List.filter_cons]
  split_ifs with hw <;> simp

omit [Zero K] in
/-- **Appending a block with exactly one waypoint updates the last waypoint.**

* `S`: the signature
* `X`, `K`, `D`: the states, scalars and waiting laws
* `[LinearOrder K]`: the order of times
* `G`: the game form
* `t`: the time at each state
* `T`: the time bound
* `x₀`: the start state
* `l`, `b`: the earlier history and appended block
* `m`: the unique waypoint of the block
* `hf`: the waypoint filter of `b` is exactly `[m]`

The result selects `m.dst` when it is in time and otherwise uses the earlier history. -/
theorem lastWaypointBy_append_of_filter [LinearOrder K] (G : EventGameForm S X K D)
    (t : X → K) (T : K) (x₀ : X) (l b : List (Move S X)) {m : Move S X}
    (hf : b.filter (fun n => G.wp n.e n.y) = [m]) :
    G.lastWaypointBy t T x₀ (l ++ b) =
      if decide (t m.dst ≤ T) then m.dst else G.lastWaypointBy t T x₀ l := by
  have hb : b.filter (fun n => G.wp n.e n.y && decide (t n.dst ≤ T)) =
      (b.filter fun n => G.wp n.e n.y).filter fun n => decide (t n.dst ≤ T) := by
    simp only [List.filter_filter, Bool.and_comm]
  unfold EventGameForm.lastWaypointBy
  rw [List.filter_append, hb, hf]
  by_cases ht : t m.dst ≤ T <;> simp [ht]

/-- **The component-1 projection preserves append.**

* `S₁`, `S₂`: the signatures
* `X₁`, `X₂`: the component states
* `κ`: the matching used by the product signature
* `h`, `l`: the two product histories

The result is `parHist₁ (h ++ l) = parHist₁ h ++ parHist₁ l`. -/
theorem parHist₁_append {S₁ S₂ : GameSig} {X₁ X₂ : Type} {κ : S₂.M → S₁.M}
    (h l : List (Move (GameSig.par S₁ S₂ κ) (ParState S₁ S₂ X₁ X₂))) :
    parHist₁ (h ++ l) = parHist₁ h ++ parHist₁ l := by
  simp [parHist₁, List.filterMap_append]

/-- **The component-1 projection of a history extended by one product move.**

* `S₁`, `S₂`: the signatures
* `X₁`, `X₂`: the component states
* `κ`: the matching used by the product signature
* `h`: the prefix history
* `m`: the final product move

The result appends `parMove₁ m`. -/
theorem parHist₁_snoc {S₁ S₂ : GameSig} {X₁ X₂ : Type} {κ : S₂.M → S₁.M}
    (h : List (Move (GameSig.par S₁ S₂ κ) (ParState S₁ S₂ X₁ X₂)))
    (m : Move (GameSig.par S₁ S₂ κ) (ParState S₁ S₂ X₁ X₂)) :
    parHist₁ (h ++ [m]) = parHist₁ h ++ (parMove₁ m).toList := by
  obtain ⟨src, e, y, a, dst⟩ := m
  cases e <;> cases a <;> simp [parHist₁, parMove₁, List.filterMap_append]
  cases dst.2.2 <;> rfl

/-- **The component-2 projection of a history extended by one product move.**

* `S₁`, `S₂`: the signatures
* `X₁`, `X₂`: the component states
* `κ`: the matching used by the product signature
* `h`: the prefix history
* `m`: the final product move

The result appends `parMove₂ m`. -/
theorem parHist₂_snoc {S₁ S₂ : GameSig} {X₁ X₂ : Type} {κ : S₂.M → S₁.M}
    (h : List (Move (GameSig.par S₁ S₂ κ) (ParState S₁ S₂ X₁ X₂)))
    (m : Move (GameSig.par S₁ S₂ κ) (ParState S₁ S₂ X₁ X₂)) :
    parHist₂ (h ++ [m]) = parHist₂ h ++ (parMove₂ m).toList := by
  obtain ⟨src, e, y, a, dst⟩ := m
  cases e <;> cases a <;> simp [parHist₂, parMove₂, List.filterMap_append]

end Waypoint

section SamplingWaypoint

variable {S₁ S₂ : GameSig} {X₁ X₂ K D : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [DecidableEq X₁] [DecidableEq X₂] [NoWait D] [WaitWF D]
  (G₁ : EventGameForm S₁ X₁ K D) (G₂ : EventGameForm S₂ X₂ K D)
  (μ : S₁.M → S₂.M) (κ : S₂.M → S₁.M) (fixed : K → D)
  (t₁ τ₁ : X₁ → K) (t₂ τ₂ : X₂ → K)

local notation "𝒫" => EventGameForm.parA G₁ G₂ μ κ fixed t₁ τ₁ t₂ τ₂

/-- **Whether a phase belongs to a joint event.**

* `S₁`, `S₂`: the signatures
* `X₁`, `X₂`: the component states
* `φ`: the phase

The result is true for `joint₁`, `jointMid`, and `joint₂`. -/
def parIsJointPhase {S₁ S₂ : GameSig} {X₁ X₂ : Type} (φ : ParPhase S₁.E X₁ S₂.E X₂) : Bool :=
  match φ with
  | ParPhase.joint₁ _ _ => true
  | ParPhase.jointMid _ _ => true
  | ParPhase.joint₂ _ => true
  | _ => false

/-- **Remove the incomplete joint-event block at the end of a product history.**

* `S₁`, `S₂`: the signatures
* `X₁`, `X₂`: the component states
* `κ`: the matching used by the product signature
* `h`: the product history

The result removes the longest suffix of joint-phase landings. -/
def parTrimJoint {S₁ S₂ : GameSig} {X₁ X₂ : Type} {κ : S₂.M → S₁.M}
    (h : List (Move (GameSig.par S₁ S₂ κ) (ParState S₁ S₂ X₁ X₂))) :
    List (Move (GameSig.par S₁ S₂ κ) (ParState S₁ S₂ X₁ X₂)) :=
  (h.reverse.dropWhile fun m => parIsJointPhase m.dst.2.2).reverse

/-- **The incomplete joint-event block at the end of a product history.**

* `S₁`, `S₂`: the signatures
* `X₁`, `X₂`: the component states
* `κ`: the matching used by the product signature
* `h`: the product history

The result is the longest suffix of joint-phase landings. -/
def parTrailingJoint {S₁ S₂ : GameSig} {X₁ X₂ : Type} {κ : S₂.M → S₁.M}
    (h : List (Move (GameSig.par S₁ S₂ κ) (ParState S₁ S₂ X₁ X₂))) :
    List (Move (GameSig.par S₁ S₂ κ) (ParState S₁ S₂ X₁ X₂)) :=
  (h.reverse.takeWhile fun m => parIsJointPhase m.dst.2.2).reverse

omit [IsStrictOrderedRing K] [WaitWF D] in
/-- **A history splits before its trailing joint block.**

* `S₁`, `S₂`: the signatures
* `X₁`, `X₂`: the component states
* `κ`: the matching used by the product signature
* `h`: the product history

The result is `parTrimJoint h ++ parTrailingJoint h = h`. -/
theorem parHistory_trailingJoint {S₁ S₂ : GameSig} {X₁ X₂ : Type} {κ : S₂.M → S₁.M}
    (h : List (Move (GameSig.par S₁ S₂ κ) (ParState S₁ S₂ X₁ X₂))) :
    parTrimJoint h ++ parTrailingJoint h = h := by
  apply List.reverse_injective
  simp [parTrimJoint, parTrailingJoint, List.takeWhile_append_dropWhile]

omit [IsStrictOrderedRing K] [WaitWF D] in
/-- **Appending a joint-phase landing extends the trailing joint block.**

* `S₁`, `S₂`: the signatures
* `X₁`, `X₂`: the component states
* `κ`: the matching used by the product signature
* `h`, `m`: the prefix and final move
* `hw`: the landing is in a joint phase

The result appends `m` to `parTrailingJoint h`. -/
theorem parTrailingJoint_snoc_joint {S₁ S₂ : GameSig} {X₁ X₂ : Type} {κ : S₂.M → S₁.M}
    (h : List (Move (GameSig.par S₁ S₂ κ) (ParState S₁ S₂ X₁ X₂)))
    (m : Move (GameSig.par S₁ S₂ κ) (ParState S₁ S₂ X₁ X₂))
    (hw : parIsJointPhase m.dst.2.2 = true) :
    parTrailingJoint (h ++ [m]) = parTrailingJoint h ++ [m] := by
  simp [parTrailingJoint, List.reverse_append, hw]

omit [IsStrictOrderedRing K] [WaitWF D] in
/-- **A history ending outside a joint event has no trailing joint block.**

* `S₁`, `S₂`: the signatures
* `X₁`, `X₂`: the component states
* `κ`: the matching used by the product signature
* `x`, `h`: the start state and history
* `hx`: the final phase is not joint

The result is `parTrailingJoint h = []`. -/
theorem parTrailingJoint_of_endState {S₁ S₂ : GameSig} {X₁ X₂ : Type} {κ : S₂.M → S₁.M}
    (x : ParState S₁ S₂ X₁ X₂)
    (h : List (Move (GameSig.par S₁ S₂ κ) (ParState S₁ S₂ X₁ X₂)))
    (hx : parIsJointPhase (EventGameForm.endState x h).2.2 = false) :
    parTrailingJoint h = [] := by
  induction h using List.reverseRecOn with
  | nil => rfl
  | append_singleton l m =>
    rw [parSG_endState_snoc] at hx
    simp [parTrailingJoint, List.reverse_append, hx]

/-- **Component-1 history used for waypoint sampling.**

* `S₁`, `S₂`: the signatures
* `X₁`, `X₂`: the component states
* `κ`: the matching used by the product signature
* `h`: the product history

The result ignores an incomplete trailing joint event and is otherwise `parHist₁ h`. -/
def parHist₁Sample {S₁ S₂ : GameSig} {X₁ X₂ : Type} {κ : S₂.M → S₁.M}
    (h : List (Move (GameSig.par S₁ S₂ κ) (ParState S₁ S₂ X₁ X₂))) : List (Move S₁ X₁) :=
  parHist₁ (parTrimJoint h)

omit [IsStrictOrderedRing K] [WaitWF D] in
/-- **Appending a joint-phase landing does not change the trimmed history.**

* `S₁`, `S₂`: the signatures
* `X₁`, `X₂`: the component states
* `κ`: the matching used by the product signature
* `h`, `m`: the prefix and final move
* `hw`: the landing is in a joint phase

The result is `parTrimJoint (h ++ [m]) = parTrimJoint h`. -/
theorem parTrimJoint_snoc_joint {S₁ S₂ : GameSig} {X₁ X₂ : Type} {κ : S₂.M → S₁.M}
    (h : List (Move (GameSig.par S₁ S₂ κ) (ParState S₁ S₂ X₁ X₂)))
    (m : Move (GameSig.par S₁ S₂ κ) (ParState S₁ S₂ X₁ X₂))
    (hw : parIsJointPhase m.dst.2.2 = true) :
    parTrimJoint (h ++ [m]) = parTrimJoint h := by
  simp [parTrimJoint, List.reverse_append, hw]

omit [IsStrictOrderedRing K] [WaitWF D] in
/-- **Appending a non-joint landing preserves the whole history.**

* `S₁`, `S₂`: the signatures
* `X₁`, `X₂`: the component states
* `κ`: the matching used by the product signature
* `h`, `m`: the prefix and final move
* `hw`: the landing is not in a joint phase

The result is `parTrimJoint (h ++ [m]) = h ++ [m]`. -/
theorem parTrimJoint_snoc_nonjoint {S₁ S₂ : GameSig} {X₁ X₂ : Type} {κ : S₂.M → S₁.M}
    (h : List (Move (GameSig.par S₁ S₂ κ) (ParState S₁ S₂ X₁ X₂)))
    (m : Move (GameSig.par S₁ S₂ κ) (ParState S₁ S₂ X₁ X₂))
    (hw : parIsJointPhase m.dst.2.2 = false) :
    parTrimJoint (h ++ [m]) = h ++ [m] := by
  simp [parTrimJoint, List.reverse_append, hw]

omit [IsStrictOrderedRing K] [WaitWF D] in
/-- **A history ending outside a joint event is unchanged by trimming.**

* `S₁`, `S₂`: the signatures
* `X₁`, `X₂`: the component states
* `κ`: the matching used by the product signature
* `x`: the start state
* `h`: the history
* `hx`: its end state is outside a joint phase

The result is `parTrimJoint h = h`. -/
theorem parTrimJoint_of_endState {S₁ S₂ : GameSig} {X₁ X₂ : Type} {κ : S₂.M → S₁.M}
    (x : ParState S₁ S₂ X₁ X₂)
    (h : List (Move (GameSig.par S₁ S₂ κ) (ParState S₁ S₂ X₁ X₂)))
    (hx : parIsJointPhase (EventGameForm.endState x h).2.2 = false) :
    parTrimJoint h = h := by
  induction h using List.reverseRecOn with
  | nil => rfl
  | append_singleton l m =>
    rw [parSG_endState_snoc] at hx
    exact parTrimJoint_snoc_nonjoint l m hx

omit [IsStrictOrderedRing K] [WaitWF D] in
/-- **At a non-joint endpoint, sampling uses the whole component-1 history.**

* `S₁`, `S₂`: the signatures
* `X₁`, `X₂`: the component states
* `κ`: the matching used by the product signature
* `x`, `h`: the start state and history
* `hx`: the final phase is not joint

The result is `parHist₁Sample h = parHist₁ h`. -/
theorem parHist₁Sample_of_endState {S₁ S₂ : GameSig} {X₁ X₂ : Type} {κ : S₂.M → S₁.M}
    (x : ParState S₁ S₂ X₁ X₂)
    (h : List (Move (GameSig.par S₁ S₂ κ) (ParState S₁ S₂ X₁ X₂)))
    (hx : parIsJointPhase (EventGameForm.endState x h).2.2 = false) :
    parHist₁Sample h = parHist₁ h := by
  unfold parHist₁Sample
  rw [parTrimJoint_of_endState x h hx]

omit [IsStrictOrderedRing K] [WaitWF D] in
/-- **A joint landing leaves the sampled component-1 history unchanged.**

* `S₁`, `S₂`: the signatures
* `X₁`, `X₂`: the component states
* `κ`: the matching used by the product signature
* `h`, `m`: the prefix and final move
* `hw`: the landing is in a joint phase

The result is `parHist₁Sample (h ++ [m]) = parHist₁Sample h`. -/
theorem parHist₁Sample_snoc_joint {S₁ S₂ : GameSig} {X₁ X₂ : Type} {κ : S₂.M → S₁.M}
    (h : List (Move (GameSig.par S₁ S₂ κ) (ParState S₁ S₂ X₁ X₂)))
    (m : Move (GameSig.par S₁ S₂ κ) (ParState S₁ S₂ X₁ X₂))
    (hw : parIsJointPhase m.dst.2.2 = true) :
    parHist₁Sample (h ++ [m]) = parHist₁Sample h := by
  unfold parHist₁Sample
  rw [parTrimJoint_snoc_joint h m hw]

omit [IsStrictOrderedRing K] [WaitWF D] in
/-- **A non-joint landing exposes the whole extended component-1 history.**

* `S₁`, `S₂`: the signatures
* `X₁`, `X₂`: the component states
* `κ`: the matching used by the product signature
* `h`, `m`: the prefix and final move
* `hw`: the landing is not in a joint phase

The result is `parHist₁Sample (h ++ [m]) = parHist₁ (h ++ [m])`. -/
theorem parHist₁Sample_snoc_nonjoint {S₁ S₂ : GameSig} {X₁ X₂ : Type} {κ : S₂.M → S₁.M}
    (h : List (Move (GameSig.par S₁ S₂ κ) (ParState S₁ S₂ X₁ X₂)))
    (m : Move (GameSig.par S₁ S₂ κ) (ParState S₁ S₂ X₁ X₂))
    (hw : parIsJointPhase m.dst.2.2 = false) :
    parHist₁Sample (h ++ [m]) = parHist₁ (h ++ [m]) := by
  unfold parHist₁Sample
  rw [parTrimJoint_snoc_nonjoint h m hw]

omit [IsStrictOrderedRing K] [WaitWF D] in
/-- **Terminal histories have no trailing joint block to trim.**

* `S₁`, `S₂`: the signatures
* `X₁`, `X₂`, `K`, `D`: the states, scalars and waiting laws
* `[Field K]`, `[LinearOrder K]`: the ordered scalars
* `[DecidableEq X₁]`, `[DecidableEq X₂]`: decidable state equality
* `[NoWait D]`: `D` has a law of no wait
* `G₁`, `G₂`, `μ`, `κ`, `fixed`, `t₁`, `τ₁`, `t₂`, `τ₂`: the data of the race product
* `x`, `h`: the start state and product history
* `hI`: the sampling invariant at the history's end
* `ht`: that end state is terminal

The result is `parHist₁Sample h = parHist₁ h`. -/
theorem parHist₁Sample_of_terminal {x : ParState S₁ S₂ X₁ X₂}
    {h : List (Move (GameSig.par S₁ S₂ κ) (ParState S₁ S₂ X₁ X₂))}
    (hI : parSampleInv G₁ G₂ t₁ τ₁ t₂ τ₂ (EventGameForm.endState x h))
    (ht : (𝒫).isTerminal (EventGameForm.endState x h) = true) :
    parHist₁Sample h = parHist₁ h := by
  have hns : parIsJointPhase (EventGameForm.endState x h).2.2 = false := by
    generalize he : EventGameForm.endState x h = z at hI ht
    obtain ⟨ht₁, ht₂⟩ := parPathInv_terminal (G₁ := G₁) (G₂ := G₂) (μ := μ) (κ := κ)
      (fixed := fixed) (t₁ := t₁) (τ₁ := τ₁) (t₂ := t₂) (τ₂ := τ₂) hI.1 ht
    obtain ⟨a, b, φ⟩ := z
    cases φ with
    | fresh | pend₁ _ | pend₂ _ | in₁ _ | in₂ _ => rfl
    | joint₁ old p =>
      have ht : true = false := ht₁.symm.trans hI.1.1
      cases ht
    | jointMid new p =>
      have hc := hI.1.1
      have he : (G₂.pre b).entries = [] := List.isEmpty_iff.1 ht₂
      simp [FinDist.Charges, he] at hc
    | joint₂ new =>
      have hn := hI.1.1
      simp [ht₂] at hn
  unfold parHist₁Sample
  rw [parTrimJoint_of_endState x h hns]

/-- **Whether a phase follows component 1's completed part of a joint event.**

* `S₁`, `S₂`: the signatures
* `X₁`, `X₂`: the component states
* `φ`: the phase

The result is true for `jointMid` and `joint₂`. -/
def parIsJointAfterPhase {S₁ S₂ : GameSig} {X₁ X₂ : Type} (φ : ParPhase S₁.E X₁ S₂.E X₂) : Bool :=
  match φ with
  | ParPhase.jointMid _ _ => true
  | ParPhase.joint₂ _ => true
  | _ => false

/-- **Whether component 1's displayed state is between events.**

* `S₁`, `S₂`: the signatures
* `X₁`, `X₂`: the component states
* `φ`: the product phase

The result is true outside component 1's own in-event and joint phases. -/
def parIsRest₁ {S₁ S₂ : GameSig} {X₁ X₂ : Type} (φ : ParPhase S₁.E X₁ S₂.E X₂) : Bool :=
  match φ with
  | ParPhase.fresh | ParPhase.pend₁ _ | ParPhase.pend₂ _ | ParPhase.in₂ _ => true
  | _ => false

/-- **Whether component 2's displayed state is between events.**

* `S₁`, `S₂`: the signatures
* `X₁`, `X₂`: the component states
* `φ`: the product phase

The result is true except during component 2's own in-event or second joint part. -/
def parIsRest₂ {S₁ S₂ : GameSig} {X₁ X₂ : Type} (φ : ParPhase S₁.E X₁ S₂.E X₂) : Bool :=
  match φ with
  | ParPhase.in₂ _ | ParPhase.joint₂ _ => false
  | _ => true

omit [IsStrictOrderedRing K] [WaitWF D] in
/-- **A phase after component 1's joint part is a joint phase.**

* `S₁`, `S₂`: the signatures
* `X₁`, `X₂`: the component states
* `φ`: the phase
* `hφ`: it follows component 1's joint part

The result is `parIsJointPhase φ = true`. -/
theorem parIsJointPhase_of_after {S₁ S₂ : GameSig} {X₁ X₂ : Type}
    {φ : ParPhase S₁.E X₁ S₂.E X₂} (hφ : parIsJointAfterPhase φ = true) :
    parIsJointPhase φ = true := by
  cases φ <;> simp [parIsJointAfterPhase, parIsJointPhase] at hφ ⊢

omit [IsStrictOrderedRing K] [WaitWF D] in
/-- **The last joint-event block of a product history.**

* `S₁`, `S₂`: the signatures
* `X₁`, `X₂`: the component states
* `κ`: the matching used by the product signature
* `h`: the product history

The result drops the non-joint suffix, then takes the following joint block. -/
def parLastJointBlock {S₁ S₂ : GameSig} {X₁ X₂ : Type} {κ : S₂.M → S₁.M}
    (h : List (Move (GameSig.par S₁ S₂ κ) (ParState S₁ S₂ X₁ X₂))) :
    List (Move (GameSig.par S₁ S₂ κ) (ParState S₁ S₂ X₁ X₂)) :=
  ((h.reverse.dropWhile fun m => !parIsJointPhase m.dst.2.2).takeWhile fun m =>
    parIsJointPhase m.dst.2.2).reverse

/-- **The part of a history before its last joint block.**

* `S₁`, `S₂`: the signatures
* `X₁`, `X₂`: the component states
* `κ`: the matching used by the product signature
* `h`: the product history

The result is the prefix before `parLastJointBlock`. -/
def parBeforeLastJoint {S₁ S₂ : GameSig} {X₁ X₂ : Type} {κ : S₂.M → S₁.M}
    (h : List (Move (GameSig.par S₁ S₂ κ) (ParState S₁ S₂ X₁ X₂))) :
    List (Move (GameSig.par S₁ S₂ κ) (ParState S₁ S₂ X₁ X₂)) :=
  ((h.reverse.dropWhile fun m => !parIsJointPhase m.dst.2.2).dropWhile fun m =>
    parIsJointPhase m.dst.2.2).reverse

/-- **The non-joint suffix after the last joint block.**

* `S₁`, `S₂`: the signatures
* `X₁`, `X₂`: the component states
* `κ`: the matching used by the product signature
* `h`: the product history

The result is the suffix following `parLastJointBlock`. -/
def parAfterLastJoint {S₁ S₂ : GameSig} {X₁ X₂ : Type} {κ : S₂.M → S₁.M}
    (h : List (Move (GameSig.par S₁ S₂ κ) (ParState S₁ S₂ X₁ X₂))) :
    List (Move (GameSig.par S₁ S₂ κ) (ParState S₁ S₂ X₁ X₂)) :=
  (h.reverse.takeWhile fun m => !parIsJointPhase m.dst.2.2).reverse

omit [IsStrictOrderedRing K] [WaitWF D] in
/-- **A history decomposes into its last joint block and the surrounding segments.**

* `S₁`, `S₂`: the signatures
* `X₁`, `X₂`: the component states
* `κ`: the matching used by the product signature
* `h`: the product history

The result is `parBeforeLastJoint h ++ parLastJointBlock h ++ parAfterLastJoint h = h`. -/
theorem parHistory_joint_blocks {S₁ S₂ : GameSig} {X₁ X₂ : Type} {κ : S₂.M → S₁.M}
    (h : List (Move (GameSig.par S₁ S₂ κ) (ParState S₁ S₂ X₁ X₂))) :
    parBeforeLastJoint h ++ parLastJointBlock h ++ parAfterLastJoint h = h := by
  apply List.reverse_injective
  simp [parBeforeLastJoint, parLastJointBlock, parAfterLastJoint,
    List.takeWhile_append_dropWhile]

omit [IsStrictOrderedRing K] [WaitWF D] in
/-- **A history ending in a joint phase has no non-joint suffix.**

* `S₁`, `S₂`: the signatures
* `X₁`, `X₂`: the component states
* `κ`: the matching used by the product signature
* `x`, `h`: the start state and history
* `hφ`: the final phase is joint

The reverse history is unchanged by dropping its non-joint prefix. -/
private lemma par_dropWhile_nonjoint_reverse_of_joint {S₁ S₂ : GameSig} {X₁ X₂ : Type}
    {κ : S₂.M → S₁.M} {x : ParState S₁ S₂ X₁ X₂}
    {h : List (Move (GameSig.par S₁ S₂ κ) (ParState S₁ S₂ X₁ X₂))}
    (hφ : parIsJointPhase (EventGameForm.endState x h).2.2 = true) :
    (h.reverse.dropWhile fun m => !parIsJointPhase m.dst.2.2) = h.reverse := by
  induction h using List.reverseRecOn generalizing x with
  | nil => rfl
  | append_singleton h m ih =>
    rw [parSG_endState_snoc] at hφ
    simp [List.reverse_append, hφ]

omit [IsStrictOrderedRing K] [WaitWF D] in
/-- **At a joint endpoint, the last joint block is the trailing block.**

* `S₁`, `S₂`: the signatures
* `X₁`, `X₂`: the component states
* `κ`: the matching used by the product signature
* `x`, `h`: the start state and history
* `hx`: the final phase is joint

The result is `parLastJointBlock h = parTrailingJoint h`. -/
theorem parLastJointBlock_of_endState {S₁ S₂ : GameSig} {X₁ X₂ : Type} {κ : S₂.M → S₁.M}
    (x : ParState S₁ S₂ X₁ X₂)
    (h : List (Move (GameSig.par S₁ S₂ κ) (ParState S₁ S₂ X₁ X₂)))
    (hx : parIsJointPhase (EventGameForm.endState x h).2.2 = true) :
    parLastJointBlock h = parTrailingJoint h := by
  induction h using List.reverseRecOn generalizing x with
  | nil => rfl
  | append_singleton l m =>
    rw [parSG_endState_snoc] at hx
    simp [parLastJointBlock, parTrailingJoint, List.reverse_append, hx]

omit [IsStrictOrderedRing K] [WaitWF D] in
/-- **A `joint₁` draw either continues that phase or starts it from outside.**

* `S₁`, `S₂`: the signatures
* `X₁`, `X₂`, `K`, `D`: the states, scalars and waiting laws
* `[Field K]`, `[LinearOrder K]`: the ordered scalars
* `[DecidableEq X₁]`, `[DecidableEq X₂]`: decidable state equality
* `[NoWait D]`: `D` has a law of no wait
* `G₁`, `G₂`, `μ`, `κ`, `fixed`, `t₁`, `τ₁`, `t₂`, `τ₂`: the data of the race product
* `src`: the source product state
* `e₁`, `y₁`, `x₂`, `old`, `p₂`: the charged event and joint-phase data
* `hpre`: the charged product draw

The source is either a `joint₁` phase or a phase outside every joint event. -/
theorem parSG_pre_joint₁_source {src : ParState S₁ S₂ X₁ X₂}
    {e₁ : S₁.E} {y₁ old : X₁} {x₂ : X₂} {p₂ : S₂.E × X₂}
    (hpre : ((𝒫).pre src).Charges (Sum.inl e₁, (y₁, x₂, .joint₁ old p₂))) :
    (∃ old' p', src.2.2 = .joint₁ old' p') ∨ parIsJointPhase src.2.2 = false := by
  change (EventGameForm.parPre G₁ G₂ t₁ τ₁ τ₂ src).Charges
    (Sum.inl e₁, (y₁, x₂, .joint₁ old p₂)) at hpre
  obtain ⟨a, b, φ⟩ := src
  cases φ with
  | fresh | pend₁ _ | pend₂ _ | in₁ _ | in₂ _ => exact Or.inr rfl
  | joint₁ old' p' => exact Or.inl ⟨old', p', rfl⟩
  | jointMid new q =>
    simp only [EventGameForm.parPre] at hpre
    split_ifs at hpre with hg
    · have he := FinDist.Charges.of_pure hpre
      simp at he
    · exact absurd hpre (FinDist.not_charges_zero _)
  | joint₂ new =>
    simp only [EventGameForm.parPre] at hpre
    split_ifs at hpre with hg
    · obtain ⟨r, hr, he⟩ := FinDist.charges_map_iff.1 hpre
      simp at he
    · exact absurd hpre (FinDist.not_charges_zero _)

omit [IsStrictOrderedRing K] [WaitWF D] in
/-- **Component 2 is at rest before a `joint₁` draw.**

* `S₁`, `S₂`: the signatures
* `X₁`, `X₂`, `K`, `D`: the states, scalars and waiting laws
* `[Field K]`, `[LinearOrder K]`: the ordered scalars
* `[DecidableEq X₁]`, `[DecidableEq X₂]`: decidable state equality
* `[NoWait D]`: `D` has a law of no wait
* `G₁`, `G₂`, `μ`, `κ`, `fixed`, `t₁`, `τ₁`, `t₂`, `τ₂`: the data of the race product
* `src`: the source product state
* `e₁`, `y₁`, `x₂`, `old`, `p₂`: the charged event and joint-phase data
* `hpre`: the charged product draw

The result is `parIsRest₂ src.2.2 = true`. -/
theorem parSG_pre_joint₁_rest₂ {src : ParState S₁ S₂ X₁ X₂}
    {e₁ : S₁.E} {y₁ old : X₁} {x₂ : X₂} {p₂ : S₂.E × X₂}
    (hpre : ((𝒫).pre src).Charges (Sum.inl e₁, (y₁, x₂, .joint₁ old p₂))) :
    parIsRest₂ src.2.2 = true := by
  change (EventGameForm.parPre G₁ G₂ t₁ τ₁ τ₂ src).Charges
    (Sum.inl e₁, (y₁, x₂, .joint₁ old p₂)) at hpre
  obtain ⟨a, b, φ⟩ := src
  cases φ with
  | fresh | pend₁ _ | pend₂ _ | joint₁ _ _ => rfl
  | in₁ q =>
    obtain ⟨r, hr, he⟩ := FinDist.charges_map_iff.1 hpre
    simp at he
  | in₂ q =>
    obtain ⟨r, hr, he⟩ := FinDist.charges_map_iff.1 hpre
    simp at he
  | jointMid new q =>
    simp only [EventGameForm.parPre] at hpre
    split_ifs at hpre with hg
    · have he := FinDist.Charges.of_pure hpre
      simp at he
    · exact absurd hpre (FinDist.not_charges_zero _)
  | joint₂ new =>
    simp only [EventGameForm.parPre] at hpre
    split_ifs at hpre with hg
    · obtain ⟨r, hr, he⟩ := FinDist.charges_map_iff.1 hpre
      simp at he
    · exact absurd hpre (FinDist.not_charges_zero _)

omit [IsStrictOrderedRing K] [WaitWF D] in
/-- **An unfinished component-1 joint part contains no waypoint.**

* `S₁`, `S₂`: the signatures
* `X₁`, `X₂`, `K`, `D`: the states, scalars and waiting laws
* `[Field K]`, `[LinearOrder K]`: the ordered scalars
* `[DecidableEq X₁]`, `[DecidableEq X₂]`: decidable state equality
* `[NoWait D]`: `D` has a law of no wait
* `G₁`, `G₂`, `μ`, `κ`, `fixed`, `t₁`, `τ₁`, `t₂`, `τ₂`: the data of the race product
* `hmatch`: every owner of a component-2 draw is matched back to itself
* `x`, `h`: the start state and product history
* `old`, `p`: the displayed pre-instant state and stored component-2 draw
* `hx`: the start is outside a joint phase
* `hend`: the history ends in `joint₁ old p`
* `hh`: the product history

The component-1 waypoint filter of the trailing joint block is empty. -/
theorem parHist₁_trailingJoint_wp_of_joint₁ (hmatch : EventGameForm.ParMatched G₂ μ κ)
    {x : ParState S₁ S₂ X₁ X₂}
    {h : List (Move (GameSig.par S₁ S₂ κ) (ParState S₁ S₂ X₁ X₂))}
    {old : X₁} {p : S₂.E × X₂}
    (hx : parIsJointPhase x.2.2 = false)
    (hend : (EventGameForm.endState x h).2.2 = .joint₁ old p)
    (hh : (𝒫).IsHistory x h) :
    (parHist₁ (parTrailingJoint h)).filter (fun m => G₁.wp m.e m.y) = [] := by
  induction h using List.reverseRecOn generalizing x old p with
  | nil =>
    obtain ⟨a, b, φ⟩ := x
    cases φ <;> simp [EventGameForm.endState, parIsJointPhase] at hx hend
  | append_singleton h m ih =>
    obtain ⟨hprehist, hms, hmv⟩ := parSG_isHistory_snoc (𝒫) hh
    obtain ⟨src, e, y, a, dst⟩ := m
    rw [parSG_endState_snoc] at hend
    have hpre := hmv.1
    rcases EventGameForm.parA_isMove_cases hmatch hmv with
      ⟨x₁, x₂, e₁, y₁, a₁, x₁', q, hmv₁, hsrc₁, hsrc₂, -, -, rfl, rfl, rfl, rfl⟩ |
      ⟨x₁, x₂, e₂, y₂, a₂, x₂', q, hmv₂, hsrc₁, hsrc₂, -, -, rfl, rfl, rfl, rfl⟩ |
      ⟨x₁, x₂, old', p₂, e₁, y₁, a₁, x₁', hmv₁, hsrc₁, hsrc₂, hp₂, hold, -, -,
        rfl, rfl, rfl, rfl⟩ |
      ⟨x₁, x₂, new, e₂, y₂, a₂, x₂', hmv₂, hsrc₁, hsrc₂, hnew, -, -, rfl, rfl, rfl, rfl⟩
    · cases hwp : G₁.wp e₁ y₁ <;> cases q <;>
        simp [ParPhase.after₁, hwp] at hend
    · cases hwp : G₂.wp e₂ y₂ <;> cases q <;>
        simp [ParPhase.after₂, hwp] at hend
    · cases hwp : G₁.wp e₁ y₁ with
      | true => simp [hwp] at hend
      | false =>
        simp only [hwp, Bool.false_eq_true, ↓reduceIte] at hend
        rw [parTrailingJoint_snoc_joint _ _ (by rfl), parHist₁_snoc]
        simp [parMove₁, hwp, List.filter_append]
        have hsource := parSG_pre_joint₁_source G₁ G₂ μ κ fixed t₁ τ₁ t₂ τ₂ hpre
        rcases hsource with ⟨old'', p', hφ⟩ | hφ
        · have hi := ih hx (show (EventGameForm.endState x h).2.2 = .joint₁ old'' p' by
            rw [← hms, hφ]) hprehist
          simpa [List.filter_eq_nil_iff] using hi
        · have he : parIsJointPhase (EventGameForm.endState x h).2.2 = false := by
            rw [← hms]
            exact hφ
          rw [parTrailingJoint_of_endState x h he]
          simp [parHist₁]
    · cases hwp : G₂.wp e₂ y₂ <;> simp [hwp] at hend

omit [IsStrictOrderedRing K] [WaitWF D] in
/-- **The last component-1 move of the last joint block is the stored waypoint.**

* `S₁`, `S₂`: the signatures
* `X₁`, `X₂`, `K`, `D`: the states, scalars and waiting laws
* `[Field K]`, `[LinearOrder K]`: the ordered scalars
* `[DecidableEq X₁]`, `[DecidableEq X₂]`: decidable state equality
* `[NoWait D]`: `D` has a law of no wait
* `G₁`, `G₂`, `μ`, `κ`, `fixed`, `t₁`, `τ₁`, `t₂`, `τ₂`: the data of the race product
* `hmatch`: every owner of a component-2 draw is matched back to itself
* `x`, `h`: the start state and history
* `hx`: the start is outside a joint phase
* `hxend`: the end is after component 1's joint part
* `hh`: the product history

The result identifies the final component-1 destination and waypoint flag of the last block. -/
theorem parHist₁_lastJointBlock_waypoint (hmatch : EventGameForm.ParMatched G₂ μ κ)
    {x : ParState S₁ S₂ X₁ X₂}
    {h : List (Move (GameSig.par S₁ S₂ κ) (ParState S₁ S₂ X₁ X₂))}
    (hx : parIsJointPhase x.2.2 = false)
    (hxend : parIsJointAfterPhase (EventGameForm.endState x h).2.2 = true)
    (hh : (𝒫).IsHistory x h) :
    ∃ m₁, (parHist₁ (parLastJointBlock h)).filter (fun m => G₁.wp m.e m.y) = [m₁] ∧
      m₁.dst = parHistSrc₁ (EventGameForm.endState x h) ∧ G₁.wp m₁.e m₁.y = true := by
  induction h using List.reverseRecOn generalizing x with
  | nil =>
    obtain ⟨a, b, φ⟩ := x
    cases φ <;> simp [EventGameForm.endState, parIsJointPhase, parIsJointAfterPhase] at hx hxend
  | append_singleton h m ih =>
    obtain ⟨hprehist, hms, hmv⟩ := parSG_isHistory_snoc (𝒫) hh
    obtain ⟨src, e, y, a, dst⟩ := m
    rw [parSG_endState_snoc] at hxend
    have hpre := hmv.1
    rcases EventGameForm.parA_isMove_cases hmatch hmv with
      ⟨x₁, x₂, e₁, y₁, a₁, x₁', q, hmv₁, hsrc₁, hsrc₂, -, -, rfl, rfl, rfl, rfl⟩ |
      ⟨x₁, x₂, e₂, y₂, a₂, x₂', q, hmv₂, hsrc₁, hsrc₂, -, -, rfl, rfl, rfl, rfl⟩ |
      ⟨x₁, x₂, old, p₂, e₁, y₁, a₁, x₁', hmv₁, hsrc₁, hsrc₂, hp₂, hold, -, -, rfl, rfl, rfl, rfl⟩ |
      ⟨x₁, x₂, new, e₂, y₂, a₂, x₂', hmv₂, hsrc₁, hsrc₂, hnew, -, -, rfl, rfl, rfl, rfl⟩
    · cases hwp : G₁.wp e₁ y₁ <;> cases q <;>
        simp [ParPhase.after₁, parIsJointAfterPhase, hwp] at hxend
    · cases hwp : G₂.wp e₂ y₂ <;> cases q <;>
        simp [ParPhase.after₂, parIsJointAfterPhase, hwp] at hxend
    · cases hwp : G₁.wp e₁ y₁ with
      | false => simp [parIsJointAfterPhase, hwp] at hxend
      | true =>
        simp only [hwp, ↓reduceIte] at hxend ⊢
        have hsource := parSG_pre_joint₁_source G₁ G₂ μ κ fixed t₁ τ₁ t₂ τ₂ hpre
        have hf : (parHist₁ (parTrailingJoint h)).filter (fun m => G₁.wp m.e m.y) = [] := by
          rcases hsource with ⟨old'', p', hφ⟩ | hφ
          · have hend : (EventGameForm.endState x h).2.2 = .joint₁ old'' p' := by
              rw [← hms, hφ]
            exact parHist₁_trailingJoint_wp_of_joint₁ G₁ G₂ μ κ fixed t₁ τ₁ t₂ τ₂
              hmatch hx hend hprehist
          · have he : parIsJointPhase (EventGameForm.endState x h).2.2 = false := by
              rw [← hms]
              exact hφ
            rw [parTrailingJoint_of_endState x h he]
            simp [parHist₁]
        have hj : parIsJointPhase (EventGameForm.endState x (h ++ [
            ⟨src, Sum.inl e₁, (y₁, x₂, .joint₁ old p₂), Sum.inl a₁,
              (old, x₂, .jointMid x₁' p₂)⟩])).2.2 = true := by
          rw [parSG_endState_snoc]
          exact parIsJointPhase_of_after hxend
        rw [parLastJointBlock_of_endState _ _ hj,
          parTrailingJoint_snoc_joint _ _ (by rfl), parHist₁_snoc]
        simp [List.filter_append, hf, parMove₁, hwp, parHistSrc₁, parSG_endState_snoc]
    · cases hwp : G₂.wp e₂ y₂ with
      | false =>
        have hphase := parSG_pre_joint₂_phase hpre
        rcases hphase with ⟨p, hφ⟩ | hφ
        · have hxpre : parIsJointAfterPhase (EventGameForm.endState x h).2.2 = true := by
            rw [← hms, hφ]
            rfl
          have hi := ih hx hxpre hprehist
          rw [← hms] at hi
          have hjoint : parIsJointPhase (EventGameForm.endState x h).2.2 = true := by
            rw [← hms, hφ]
            rfl
          have hd := par_dropWhile_nonjoint_reverse_of_joint hjoint
          have hb : parLastJointBlock (h ++ [{ src := src, e := Sum.inr e₂, y := (x₁, y₂, ParPhase.joint₂ new), a := Sum.inr a₂, dst := (x₁, x₂', ParPhase.joint₂ new) }]) = parLastJointBlock h ++ [{ src := src, e := Sum.inr e₂, y := (x₁, y₂, ParPhase.joint₂ new), a := Sum.inr a₂, dst := (x₁, x₂', ParPhase.joint₂ new) }] := by
            unfold parLastJointBlock
            rw [List.reverse_append]
            have hj : parIsJointPhase (S₁ := S₁) (S₂ := S₂) (X₁ := X₁) (X₂ := X₂) (x₁, x₂', ParPhase.joint₂ new).2.2 = true := by
              rfl
            simp only [List.reverse_singleton, List.cons_append, List.nil_append,
              List.dropWhile, List.takeWhile, hj, Bool.not_true]
            rw [hd, List.reverse_cons]
          simp only [hwp, Bool.false_eq_true, ↓reduceIte] at *
          rw [hb, parHist₁_snoc]
          simpa [parMove₁, parSG_endState_snoc, parHistSrc₁, hφ] using hi
        · have hxpre : parIsJointAfterPhase (EventGameForm.endState x h).2.2 = true := by
            rw [← hms, hφ]
            rfl
          have hi := ih hx hxpre hprehist
          rw [← hms] at hi
          have hjoint : parIsJointPhase (EventGameForm.endState x h).2.2 = true := by
            rw [← hms, hφ]
            rfl
          have hd := par_dropWhile_nonjoint_reverse_of_joint hjoint
          have hb : parLastJointBlock (h ++ [{ src := src, e := Sum.inr e₂, y := (x₁, y₂, ParPhase.joint₂ new), a := Sum.inr a₂, dst := (x₁, x₂', ParPhase.joint₂ new) }]) = parLastJointBlock h ++ [{ src := src, e := Sum.inr e₂, y := (x₁, y₂, ParPhase.joint₂ new), a := Sum.inr a₂, dst := (x₁, x₂', ParPhase.joint₂ new) }] := by
            unfold parLastJointBlock
            rw [List.reverse_append]
            have hj : parIsJointPhase (S₁ := S₁) (S₂ := S₂) (X₁ := X₁) (X₂ := X₂) (x₁, x₂', ParPhase.joint₂ new).2.2 = true := by
              rfl
            simp only [List.reverse_singleton, List.cons_append, List.nil_append,
              List.dropWhile, List.takeWhile, hj, Bool.not_true]
            rw [hd, List.reverse_cons]
          simp only [hwp, Bool.false_eq_true, ↓reduceIte] at *
          rw [hb, parHist₁_snoc]
          simpa [parMove₁, parSG_endState_snoc, parHistSrc₁, hφ] using hi
      | true => simp [parIsJointAfterPhase, hwp] at hxend

omit [IsStrictOrderedRing K] [WaitWF D] in
/-- **Outside a joint phase, component 1's tracked state is the displayed state.**

* `S₁`, `S₂`: the signatures
* `X₁`, `X₂`: the component states
* `x`: the product state
* `hx`: its phase is not joint

The result is `parHistSrc₁ x = x.1`. -/
theorem parHistSrc₁_of_not_joint {S₁ S₂ : GameSig} {X₁ X₂ : Type}
    (x : ParState S₁ S₂ X₁ X₂) (hx : parIsJointPhase x.2.2 = false) :
    parHistSrc₁ x = x.1 := by
  obtain ⟨a, b, φ⟩ := x
  cases φ <;> simp [parHistSrc₁, parIsJointPhase] at hx ⊢

omit [IsStrictOrderedRing K] [WaitWF D] in
/-- **At a resting endpoint, component 2's displayed state is its last waypoint.**

* `S₁`, `S₂`: the signatures
* `X₁`, `X₂`, `K`, `D`: the states, scalars and waiting laws
* `[Field K]`, `[LinearOrder K]`: the ordered scalars
* `[DecidableEq X₁]`, `[DecidableEq X₂]`: decidable state equality
* `[NoWait D]`: `D` has a law of no wait
* `G₁`, `G₂`, `μ`, `κ`, `fixed`, `t₁`, `τ₁`, `t₂`, `τ₂`: the data of the race product
* `hmatch`: every owner of a component-2 draw is matched back to itself
* `x`, `h`: the start state and product history
* `hx`: the start is outside a joint phase
* `hh`: the product history
* `hrest`: component 2 is at rest at the endpoint
* `T`: the time bound
* `ht`: the displayed component-2 time is at most `T`

The component-2 last waypoint is the displayed endpoint state. -/
theorem parHist₂_lastWaypoint_of_rest (hmatch : EventGameForm.ParMatched G₂ μ κ)
    {x : ParState S₁ S₂ X₁ X₂}
    {h : List (Move (GameSig.par S₁ S₂ κ) (ParState S₁ S₂ X₁ X₂))}
    (hx : parIsJointPhase x.2.2 = false) (hh : (𝒫).IsHistory x h)
    (hrest : parIsRest₂ (EventGameForm.endState x h).2.2 = true)
    (T : K) (ht : t₂ (EventGameForm.endState x h).2.1 ≤ T) :
    G₂.lastWaypointBy t₂ T x.2.1 (parHist₂ h) = (EventGameForm.endState x h).2.1 := by
  induction h using List.reverseRecOn generalizing x with
  | nil => simp [EventGameForm.lastWaypointBy, parHist₂, EventGameForm.endState]
  | append_singleton h m ih =>
    obtain ⟨hprehist, hms, hmv⟩ := parSG_isHistory_snoc (𝒫) hh
    rw [parSG_endState_snoc] at hrest ht
    rw [parSG_endState_snoc, parHist₂_snoc]
    obtain ⟨src, e, y, a, dst⟩ := m
    have hpre := hmv.1
    rcases EventGameForm.parA_isMove_cases hmatch hmv with
      ⟨x₁, x₂, e₁, y₁, a₁, x₁', q, hmv₁, hsrc₁, hsrc₂, -, -, rfl, rfl, rfl, rfl⟩ |
      ⟨x₁, x₂, e₂, y₂, a₂, x₂', q, hmv₂, hsrc₁, hsrc₂, -, -, rfl, rfl, rfl, rfl⟩ |
      ⟨x₁, x₂, old, p₂, e₁, y₁, a₁, x₁', hmv₁, hsrc₁, hsrc₂, hp₂, hold, -, -,
        rfl, rfl, rfl, rfl⟩ |
      ⟨x₁, x₂, new, e₂, y₂, a₂, x₂', hmv₂, hsrc₁, hsrc₂, hnew, -, -, rfl, rfl, rfl, rfl⟩
    all_goals
      simp only at hpre hms hsrc₁ hsrc₂
      simp only [← hsrc₁, ← hsrc₂] at hpre
    · have hr : parIsRest₂ (EventGameForm.endState x h).2.2 = true := by
        rw [← hms]
        rcases parSG_pre_in₁_phase G₁ G₂ t₁ τ₁ τ₂ hpre with hφ | hφ | ⟨p, hφ⟩ | ⟨p, hφ⟩ <;>
          simp [hφ, parIsRest₂]
      cases hwp : G₁.wp e₁ y₁ <;> cases q <;>
        simp only [hwp, ↓reduceIte, ParPhase.after₁] at ht ⊢
      all_goals
        have ht' : t₂ (EventGameForm.endState x h).2.1 ≤ T := by
          rw [← hms]
          simpa [hsrc₂] using ht
        have hi := ih hx hprehist hr ht'
        rw [← hms] at hi
        simpa [parMove₂, hsrc₂] using hi
    · cases hwp : G₂.wp e₂ y₂ with
      | false => simp [hwp, parIsRest₂] at hrest
      | true =>
        simp only [hwp, ↓reduceIte] at hrest ht ⊢
        simp [parMove₂, lastWaypointBy_snoc, hwp, ht]
    · have hrs := parSG_pre_joint₁_rest₂ G₁ G₂ μ κ fixed t₁ τ₁ t₂ τ₂ hpre
      have hr : parIsRest₂ (EventGameForm.endState x h).2.2 = true := by
        rw [← hms]
        exact hrs
      cases hwp : G₁.wp e₁ y₁ <;> simp only [hwp, ↓reduceIte] at ht ⊢
      all_goals
        have ht' : t₂ (EventGameForm.endState x h).2.1 ≤ T := by
          rw [← hms]
          simpa [hsrc₂] using ht
        have hi := ih hx hprehist hr ht'
        rw [← hms] at hi
        simpa [parMove₂, hsrc₂] using hi
    · cases hwp : G₂.wp e₂ y₂ with
      | false => simp [hwp, parIsRest₂] at hrest
      | true =>
        simp only [hwp, ↓reduceIte] at hrest ht ⊢
        simp [parMove₂, lastWaypointBy_snoc, hwp, ht]

omit [IsStrictOrderedRing K] [WaitWF D] in
/-- **At a resting endpoint, component 1's displayed state is its last waypoint.**

* `S₁`, `S₂`: the signatures
* `X₁`, `X₂`, `K`, `D`: the states, scalars and waiting laws
* `[Field K]`, `[LinearOrder K]`: the ordered scalars
* `[DecidableEq X₁]`, `[DecidableEq X₂]`: decidable state equality
* `[NoWait D]`: `D` has a law of no wait
* `G₁`, `G₂`, `μ`, `κ`, `fixed`, `t₁`, `τ₁`, `t₂`, `τ₂`: the data of the race product
* `hmatch`: every owner of a component-2 draw is matched back to itself
* `x`, `h`: the start state and product history
* `hx`: the start is outside a joint phase
* `hh`: the product history
* `hrest`: component 1 is at rest at the endpoint
* `T`: the time bound
* `ht`: the displayed component-1 time is at most `T`

The component-1 last waypoint is the displayed endpoint state. -/
theorem parHist₁_lastWaypoint_of_rest (hmatch : EventGameForm.ParMatched G₂ μ κ)
    {x : ParState S₁ S₂ X₁ X₂}
    {h : List (Move (GameSig.par S₁ S₂ κ) (ParState S₁ S₂ X₁ X₂))}
    (hx : parIsJointPhase x.2.2 = false) (hh : (𝒫).IsHistory x h)
    (hrest : parIsRest₁ (EventGameForm.endState x h).2.2 = true)
    (T : K) (ht : t₁ (EventGameForm.endState x h).1 ≤ T) :
    G₁.lastWaypointBy t₁ T x.1 (parHist₁ h) = (EventGameForm.endState x h).1 := by
  induction h using List.reverseRecOn generalizing x with
  | nil => simp [EventGameForm.lastWaypointBy, parHist₁, EventGameForm.endState]
  | append_singleton h m ih =>
    obtain ⟨hprehist, hms, hmv⟩ := parSG_isHistory_snoc (𝒫) hh
    rw [parSG_endState_snoc] at hrest ht
    rw [parSG_endState_snoc, parHist₁_snoc]
    obtain ⟨src, e, y, a, dst⟩ := m
    have hpre := hmv.1
    rcases EventGameForm.parA_isMove_cases hmatch hmv with
      ⟨x₁, x₂, e₁, y₁, a₁, x₁', q, hmv₁, hsrc₁, hsrc₂, -, -, rfl, rfl, rfl, rfl⟩ |
      ⟨x₁, x₂, e₂, y₂, a₂, x₂', q, hmv₂, hsrc₁, hsrc₂, -, -, rfl, rfl, rfl, rfl⟩ |
      ⟨x₁, x₂, old, p₂, e₁, y₁, a₁, x₁', hmv₁, hsrc₁, hsrc₂, hp₂, hold, -, -,
        rfl, rfl, rfl, rfl⟩ |
      ⟨x₁, x₂, new, e₂, y₂, a₂, x₂', hmv₂, hsrc₁, hsrc₂, hnew, -, -, rfl, rfl, rfl, rfl⟩
    all_goals
      simp only at hpre hms hsrc₁ hsrc₂
      simp only [← hsrc₁, ← hsrc₂] at hpre
    · cases hwp : G₁.wp e₁ y₁ with
      | false => simp [hwp, parIsRest₁] at hrest
      | true =>
        simp only [hwp, ↓reduceIte] at hrest ht ⊢
        cases q <;> simp [ParPhase.after₁, parMove₁, lastWaypointBy_snoc, hwp, ht]
    · have hr : parIsRest₁ (EventGameForm.endState x h).2.2 = true := by
        rw [← hms]
        rcases parSG_pre_in₂_phase G₁ G₂ t₁ τ₁ τ₂ hpre with hφ | hφ | ⟨p, hφ⟩ | ⟨p, hφ⟩ <;>
          simp [hφ, parIsRest₁]
      cases hwp : G₂.wp e₂ y₂ <;> cases q <;>
        simp only [hwp, ↓reduceIte, ParPhase.after₂] at ht ⊢
      all_goals
        have ht' : t₁ (EventGameForm.endState x h).1 ≤ T := by
          rw [← hms]
          simpa [hsrc₁] using ht
        have hi := ih hx hprehist hr ht'
        rw [← hms] at hi
        simpa [parMove₁, hsrc₁] using hi
    · cases hwp : G₁.wp e₁ y₁ <;> simp [hwp, parIsRest₁] at hrest
    · cases hwp : G₂.wp e₂ y₂ with
      | false => simp [hwp, parIsRest₁] at hrest
      | true =>
        simp only [hwp, ↓reduceIte] at hrest ht ⊢
        have hphase := parSG_pre_joint₂_phase hpre
        have hafter : parIsJointAfterPhase (EventGameForm.endState x h).2.2 = true := by
          rw [← hms]
          rcases hphase with ⟨p, hφ⟩ | hφ <;> simp [hφ, parIsJointAfterPhase]
        have hjoint : parIsJointPhase (EventGameForm.endState x h).2.2 = true :=
          parIsJointPhase_of_after hafter
        have hb := parLastJointBlock_of_endState x h hjoint
        obtain ⟨m₁, hf, hdst, hmwp⟩ := parHist₁_lastJointBlock_waypoint G₁ G₂ μ κ fixed
          t₁ τ₁ t₂ τ₂ hmatch hx hafter hprehist
        have hdstnew : m₁.dst = new := by
          rw [hdst, ← hms]
          rcases hphase with ⟨p, hφ⟩ | hφ <;> simp [hφ, parHistSrc₁]
        have hfull : parHist₁ (h ++ [
            ⟨src, Sum.inr e₂, (x₁, y₂, .joint₂ new), Sum.inr a₂, (new, x₂', .fresh)⟩]) =
            parHist₁ (parTrimJoint h) ++ parHist₁ (parLastJointBlock h) := by
          calc
            _ = parHist₁ h := by simp [parHist₁_snoc, parMove₁]
            _ = parHist₁ (parTrimJoint h ++ parTrailingJoint h) := by
              rw [parHistory_trailingJoint]
            _ = parHist₁ (parTrimJoint h) ++ parHist₁ (parTrailingJoint h) := by
              rw [parHist₁_append]
            _ = parHist₁ (parTrimJoint h) ++ parHist₁ (parLastJointBlock h) := by rw [hb]
        rw [← parHist₁_snoc, hfull, lastWaypointBy_append_of_filter _ _ _ _ _ _ hf, hdstnew]
        simp [ht]

omit [IsStrictOrderedRing K] [WaitWF D] in
/-- **Last waypoints commute with the two component-history projections.**

* `S₁`, `S₂`: the signatures
* `X₁`, `X₂`, `K`, `D`: the states, scalars and waiting laws
* `[Field K]`, `[LinearOrder K]`: the ordered scalars
* `[DecidableEq X₁]`, `[DecidableEq X₂]`: decidable state equality
* `[NoWait D]`: `D` has a law of no wait
* `G₁`, `G₂`, `μ`, `κ`, `fixed`, `t₁`, `τ₁`, `t₂`, `τ₂`: the data of the race product
* `hmatch`: every owner of a component-2 draw is matched back to itself
* `hwe₁`, `hwe₂`: every component play ends with a waypoint move
* `hti₁`: component 1's time is in its state
* `he₁`, `he₂`: both components' times are event times
* `x`, `h`: the start state and product history
* `hx`: the start is outside a joint phase
* `hh`: the product history
* `hI`: the sampling invariant at the start
* `T`: the common time bound

The product's last-waypoint pair is the pair of component last waypoints, trimming an incomplete
joint event from component 1's history. -/
theorem parHistPair_lastWaypoint (hmatch : EventGameForm.ParMatched G₂ μ κ)
    (hwe₁ : G₁.WaypointBeforeEnd) (hwe₂ : G₂.WaypointBeforeEnd)
    (hti₁ : G₁.TimeInState fixed t₁)
    (he₁ : G₁.EventTimes t₁ τ₁) (he₂ : G₂.EventTimes t₂ τ₂)
    {x : ParState S₁ S₂ X₁ X₂}
    {h : List (Move (GameSig.par S₁ S₂ κ) (ParState S₁ S₂ X₁ X₂))}
    (hx : parIsJointPhase x.2.2 = false) (hh : (𝒫).IsHistory x h)
    (hI : parSampleInv G₁ G₂ t₁ τ₁ t₂ τ₂ x) (T : K) :
    ((𝒫).lastWaypointBy (parTime t₁ t₂) T x h).1 =
      G₁.lastWaypointBy t₁ T x.1 (parHist₁Sample h) ∧
    ((𝒫).lastWaypointBy (parTime t₁ t₂) T x h).2.1 =
      G₂.lastWaypointBy t₂ T x.2.1 (parHist₂ h) := by
  induction h using List.reverseRecOn generalizing x with
  | nil => simp [EventGameForm.lastWaypointBy, parHist₁Sample, parTrimJoint, parHist₁, parHist₂]
  | append_singleton h m ih =>
    obtain ⟨hprehist, hms, hmv⟩ := parSG_isHistory_snoc (𝒫) hh
    have hIpre := parSampleInv_endState_of_isHistory G₁ G₂ μ κ fixed t₁ τ₁ t₂ τ₂
      hmatch hwe₁ hwe₂ hti₁ he₁ he₂ hprehist hI
    rw [← hms] at hIpre
    have hIpost := parSampleInv_move G₁ G₂ μ κ fixed t₁ τ₁ t₂ τ₂
      hmatch hwe₁ hwe₂ hti₁ he₁ he₂ hmv hIpre
    have hi := ih hx hprehist hI
    rw [lastWaypointBy_snoc]
    obtain ⟨src, e, y, a, dst⟩ := m
    have hpre := hmv.1
    rcases EventGameForm.parA_isMove_cases hmatch hmv with
      ⟨x₁, x₂, e₁, y₁, a₁, x₁', q, hmv₁, hsrc₁, hsrc₂, -, -, rfl, rfl, rfl, rfl⟩ |
      ⟨x₁, x₂, e₂, y₂, a₂, x₂', q, hmv₂, hsrc₁, hsrc₂, -, -, rfl, rfl, rfl, rfl⟩ |
      ⟨x₁, x₂, old, p₂, e₁, y₁, a₁, x₁', hmv₁, hsrc₁, hsrc₂, hp₂, hold, -, -,
        rfl, rfl, rfl, rfl⟩ |
      ⟨x₁, x₂, new, e₂, y₂, a₂, x₂', hmv₂, hsrc₁, hsrc₂, hnew, -, -, rfl, rfl, rfl, rfl⟩
    all_goals
      simp only at hpre hms hsrc₁ hsrc₂
      simp only [← hsrc₁, ← hsrc₂] at hpre hIpost
    · have hwpP : (𝒫).wp (Sum.inl e₁) (y₁, src.2.1, .in₁ q) = G₁.wp e₁ y₁ := by
        simp [EventGameForm.parA, EventGameForm.parWp, ParPhase.isJoint₁]
      have hns : parIsJointPhase (EventGameForm.endState x h).2.2 = false := by
        rw [← hms]
        rcases parSG_pre_in₁_phase G₁ G₂ t₁ τ₁ τ₂ hpre with hφ | hφ | ⟨p, hφ⟩ | ⟨p, hφ⟩ <;>
          simp [hφ, parIsJointPhase]
      have hs := parHist₁Sample_of_endState x h hns
      cases hwp : G₁.wp e₁ y₁ with
      | false =>
        rw [parHist₁Sample_snoc_nonjoint _ _ (by rfl), parHist₁_snoc, parHist₂_snoc]
        simpa [parIsJointPhase, lastWaypointBy_snoc, parMove₁, parMove₂, hwpP, hwp,
          ← hs, ← hsrc₁, ← hsrc₂] using hi
      | true =>
        have hIp : parSampleInv G₁ G₂ t₁ τ₁ t₂ τ₂
            (x₁', src.2.1, ParPhase.after₁ q) := by
          simpa [hwp] using hIpost
        have hle := parTimeGuard_after₁_le G₁ G₂ μ κ fixed t₁ τ₁ t₂ τ₂ he₁
          hmv₁ hsrc₁ hwp hpre hIpre hIp
        have htime : parTime (S₁ := S₁) (S₂ := S₂) t₁ t₂
            (x₁', src.2.1, ParPhase.after₁ q) = t₁ x₁' := by
          cases q <;> exact max_eq_left hle
        have hrest : parIsRest₂ (EventGameForm.endState x h).2.2 = true := by
          rw [← hms]
          rcases parSG_pre_in₁_phase G₁ G₂ t₁ τ₁ τ₂ hpre with hφ | hφ | ⟨p, hφ⟩ | ⟨p, hφ⟩ <;>
            simp [hφ, parIsRest₂]
        have hb : t₁ x₁' ≤ T → src.2.1 = G₂.lastWaypointBy t₂ T x.2.1 (parHist₂ h) := by
          intro ht
          have hb₀ := parHist₂_lastWaypoint_of_rest G₁ G₂ μ κ fixed t₁ τ₁ t₂ τ₂
            hmatch hx hprehist hrest T (by rw [← hms]; exact hle.trans ht)
          rw [← hms] at hb₀
          exact hb₀.symm
        rw [parHist₁Sample_snoc_nonjoint _ _ (by cases q <;> rfl), parHist₁_snoc, parHist₂_snoc]
        simp only [↓reduceIte, ← hsrc₂]
        cases q <;> rw [htime] <;>
          by_cases ht : t₁ x₁' ≤ T <;>
          simp [ParPhase.after₁, parMove₁, parMove₂, lastWaypointBy_snoc, hwpP, hwp, ← hs, ht, hi] <;> exact hb ht
    · have hwpP : (𝒫).wp (Sum.inr e₂) (src.1, y₂, .in₂ q) = G₂.wp e₂ y₂ := rfl
      have hns : parIsJointPhase (EventGameForm.endState x h).2.2 = false := by
        rw [← hms]
        rcases parSG_pre_in₂_phase G₁ G₂ t₁ τ₁ τ₂ hpre with hφ | hφ | ⟨p, hφ⟩ | ⟨p, hφ⟩ <;>
          simp [hφ, parIsJointPhase]
      have hs := parHist₁Sample_of_endState x h hns
      cases hwp : G₂.wp e₂ y₂ with
      | false =>
        rw [parHist₁Sample_snoc_nonjoint _ _ (by rfl), parHist₁_snoc, parHist₂_snoc]
        simpa [parIsJointPhase, lastWaypointBy_snoc, parMove₁, parMove₂, hwpP, hwp,
          ← hs, ← hsrc₁, ← hsrc₂] using hi
      | true =>
        have hIp : parSampleInv G₁ G₂ t₁ τ₁ t₂ τ₂
            (src.1, x₂', ParPhase.after₂ q) := by
          simpa [hwp] using hIpost
        have hle := parTimeGuard_after₂_le G₁ G₂ μ κ fixed t₁ τ₁ t₂ τ₂ he₂
          hmv₂ hsrc₂ hwp hpre hIpre hIp
        have htime : parTime (S₁ := S₁) (S₂ := S₂) t₁ t₂
            (src.1, x₂', ParPhase.after₂ q) = t₂ x₂' := by
          cases q <;> exact max_eq_right hle
        have hrest : parIsRest₁ (EventGameForm.endState x h).2.2 = true := by
          rw [← hms]
          rcases parSG_pre_in₂_phase G₁ G₂ t₁ τ₁ τ₂ hpre with hφ | hφ | ⟨p, hφ⟩ | ⟨p, hφ⟩ <;>
            simp [hφ, parIsRest₁]
        have hb : t₂ x₂' ≤ T → src.1 = G₁.lastWaypointBy t₁ T x.1 (parHist₁Sample h) := by
          intro ht
          have hb₀ := parHist₁_lastWaypoint_of_rest G₁ G₂ μ κ fixed t₁ τ₁ t₂ τ₂
            hmatch hx hprehist hrest T (by rw [← hms]; exact hle.trans ht)
          rw [← hms] at hb₀
          rw [hs]
          exact hb₀.symm
        rw [parHist₁Sample_snoc_nonjoint _ _ (by cases q <;> rfl), parHist₁_snoc, parHist₂_snoc]
        simp only [↓reduceIte, ← hsrc₁]
        cases q <;> rw [htime] <;>
          by_cases ht : t₂ x₂' ≤ T <;>
          simp [ParPhase.after₂, parMove₁, parMove₂, lastWaypointBy_snoc, hwpP, hwp, ← hs, ht, hi] <;> exact hb ht
    · have hwpP : (𝒫).wp (Sum.inl e₁) (y₁, src.2.1, .joint₁ old p₂) = false := by
        simp [EventGameForm.parA, EventGameForm.parWp, ParPhase.isJoint₁]
      cases hwp : G₁.wp e₁ y₁ <;>
        rw [parHist₁Sample_snoc_joint _ _ (by rfl), parHist₂_snoc] <;>
        simpa [parIsJointPhase, lastWaypointBy_snoc, parMove₂, hwpP, hwp,
          ← hsrc₁, ← hsrc₂] using hi
    · have hwpP : (𝒫).wp (Sum.inr e₂) (src.1, y₂, .joint₂ new) = G₂.wp e₂ y₂ := rfl
      cases hwp : G₂.wp e₂ y₂ with
      | false =>
        rw [parHist₁Sample_snoc_joint _ _ (by rfl), parHist₂_snoc]
        simpa [parIsJointPhase, lastWaypointBy_snoc, parMove₂, hwpP, hwp,
          ← hsrc₁, ← hsrc₂] using hi
      | true =>
        simp only [hwp, ↓reduceIte] at hIpost ⊢
        have hphase := parSG_pre_joint₂_phase hpre
        have hafter : parIsJointAfterPhase (EventGameForm.endState x h).2.2 = true := by
          rw [← hms]
          rcases hphase with ⟨p, hφ⟩ | hφ <;> simp [hφ, parIsJointAfterPhase]
        have hjoint : parIsJointPhase (EventGameForm.endState x h).2.2 = true :=
          parIsJointPhase_of_after hafter
        have hb := parLastJointBlock_of_endState x h hjoint
        obtain ⟨m₁, hf, hdst, hmwp⟩ := parHist₁_lastJointBlock_waypoint G₁ G₂ μ κ fixed
          t₁ τ₁ t₂ τ₂ hmatch hx hafter hprehist
        have hdstnew : m₁.dst = new := by
          rw [hdst, ← hms]
          rcases hphase with ⟨p, hφ⟩ | hφ <;> simp [hφ, parHistSrc₁]
        have htimes := parTimeGuard_joint₂_time G₁ G₂ μ κ fixed t₁ τ₁ t₂ τ₂ he₂
          hmv₂ hsrc₂ hwp hpre hIpre
        have hfull : parHist₁ (h ++ [
            ⟨src, Sum.inr e₂, (x₁, y₂, .joint₂ new), Sum.inr a₂, (new, x₂', .fresh)⟩]) =
            parHist₁Sample h ++ parHist₁ (parLastJointBlock h) := by
          calc
            _ = parHist₁ h := by simp [parHist₁_snoc, parMove₁]
            _ = parHist₁ (parTrimJoint h ++ parTrailingJoint h) := by
              rw [parHistory_trailingJoint]
            _ = parHist₁ (parTrimJoint h) ++ parHist₁ (parTrailingJoint h) := by
              rw [parHist₁_append]
            _ = parHist₁Sample h ++ parHist₁ (parLastJointBlock h) := by
              rw [hb]
              rfl
        rw [parHist₁Sample_snoc_nonjoint _ _ (by rfl), hfull,
          lastWaypointBy_append_of_filter _ _ _ _ _ _ hf, parHist₂_snoc]
        by_cases ht : t₂ x₂' ≤ T <;>
          simp [lastWaypointBy_snoc, parMove₂, hwpP, hwp, hdstnew, htimes, parTime,
            ← hsrc₁, ht, hi]

/-- **The product move law is a probability at every nonterminal state.**

* `S₁`, `S₂`: the signatures
* `X₁`, `X₂`, `K`, `D`: the states, scalars and waiting laws
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: an ordered field
* `[DecidableEq X₁]`, `[DecidableEq X₂]`: decidable state equality
* `[NoWait D]`, `[WaitWF D]`: the no-wait law and well-formed waiting laws
* `G₁`, `G₂`, `μ`, `κ`, `fixed`, `t₁`, `τ₁`, `t₂`, `τ₂`: the data of the race product
* `hG₁`, `hG₂`: the component forms are well formed
* `hmatch`: every owner of a component-2 draw is matched back to itself
* `σP`: a product state policy
* `hσP`: it is a policy at the draws
* `x`: the product state
* `ht`: the state is not terminal

This uses only the component forms, not well-formedness of the product's waiting laws. -/
theorem parSG_moveLaw_isProb (hG₁ : G₁.WF) (hG₂ : G₂.WF)
    (hmatch : EventGameForm.ParMatched G₂ μ κ) {σP : StatePolicy (GameSig.par S₁ S₂ κ)
      (ParState S₁ S₂ X₁ X₂) K}
    (hσP : σP.IsPolicyAtDraws 𝒫) {x : ParState S₁ S₂ X₁ X₂}
    (ht : (𝒫).isTerminal x = false) : ((𝒫).moveLaw σP x).IsProb := by
  have hp : ((𝒫).pre x).IsProb := by
    rcases EventGameForm.parSG_parPre_isProb_or_nil (G₁ := G₁) (G₂ := G₂)
      (t₁ := t₁) (τ₁ := τ₁) (τ₂ := τ₂) hG₁ hG₂ x with hp | he
    · exact hp
    · exfalso
      have ht' : (𝒫).isTerminal x = true := by
        simpa [EventGameForm.isTerminal, EventGameForm.parA, List.isEmpty_iff, GameSig.par] using he
      simp [ht] at ht'
  refine FinDist.IsProb.bind hp (fun ⟨⟨e, y⟩, w⟩ hp' hw => ?_)
  have hc : ((𝒫).pre x).Charges (e, y) := ⟨w, hp', hw⟩
  have hmnu : (𝒫).menuAt e y ≠ [] := by
    rcases parSG_pre_charges G₁ G₂ t₁ τ₁ τ₂ hc with ⟨e₁, z₁, he, hc₁⟩ | ⟨e₂, z₂, he, hc₂⟩
    · change e = Sum.inl e₁ at he
      subst e
      show (G₁.menuAt e₁ y.1).map Sum.inl ≠ []
      simpa using (hG₁.menu_ok _ _ hc₁).1
    · change e = Sum.inr e₂ at he
      subst e
      show (S₂.menu e₂ (G₂.info (μ (κ (S₂.owner e₂))) y.2.1)).map Sum.inr ≠ []
      rw [hmatch _ _ hc₂]
      simpa [EventGameForm.menuAt, EventGameForm.infoAt] using (hG₂.menu_ok _ _ hc₂).1
  refine FinDist.IsProb.bind (hσP.prob x (e, y) hc hmnu) (fun q hq hqw => ?_)
  obtain ⟨a, w'⟩ := q
  have ha : a ∈ (𝒫).menuAt e y := hσP.onMenu _ _ a ⟨w', hq, hqw⟩
  simp only at ha ⊢
  rcases parSG_pre_charges G₁ G₂ t₁ τ₁ τ₂ hc with ⟨e₁, z₁, he, hc₁⟩ | ⟨e₂, z₂, he, hc₂⟩
  · change e = Sum.inl e₁ at he
    subst e
    change a ∈ (G₁.menuAt e₁ y.1).map Sum.inl at ha
    obtain ⟨a₁, ha₁, rfl⟩ := List.mem_map.1 ha
    exact ((hG₁.land_prob _ _ hc₁ a₁ ha₁).map _).map _
  · change e = Sum.inr e₂ at he
    subst e
    change a ∈ (S₂.menu e₂ (G₂.info (μ (κ (S₂.owner e₂))) y.2.1)).map Sum.inr at ha
    rw [hmatch _ _ hc₂] at ha
    obtain ⟨a₂, ha₂, rfl⟩ := List.mem_map.1 ha
    exact ((hG₂.land_prob _ _ hc₂ a₂ ha₂).map _).map _

/-- **A nonterminal product state has a charged move, without product waiting-law WF.**

* `S₁`, `S₂`: the signatures
* `X₁`, `X₂`, `K`, `D`: the states, scalars and waiting laws
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: an ordered field
* `[DecidableEq X₁]`, `[DecidableEq X₂]`: decidable state equality
* `[NoWait D]`, `[WaitWF D]`: the no-wait law and well-formed waiting laws
* `G₁`, `G₂`, `μ`, `κ`, `fixed`, `t₁`, `τ₁`, `t₂`, `τ₂`: the data of the race product
* `hG₁`, `hG₂`: the component forms are well formed
* `hmatch`: every owner of a component-2 draw is matched back to itself
* `σP`: a product state policy
* `hσP`: it is a policy at the draws
* `x`: the product state
* `ht`: the state is not terminal

The result is a product move with source `x`. -/
theorem parSG_exists_move (hG₁ : G₁.WF) (hG₂ : G₂.WF)
    (hmatch : EventGameForm.ParMatched G₂ μ κ) {σP : StatePolicy (GameSig.par S₁ S₂ κ)
      (ParState S₁ S₂ X₁ X₂) K}
    (hσP : σP.IsPolicyAtDraws 𝒫) {x : ParState S₁ S₂ X₁ X₂}
    (ht : (𝒫).isTerminal x = false) : ∃ m, (𝒫).IsMove m ∧ m.src = x := by
  have hprob := parSG_moveLaw_isProb G₁ G₂ μ κ fixed t₁ τ₁ t₂ τ₂ hG₁ hG₂ hmatch hσP ht
  have : ∃ q ∈ ((𝒫).moveLaw σP x).entries, q.2 ≠ 0 := by
    by_contra hc
    simp only [not_exists, not_and, ne_eq, not_not] at hc
    have h0 : ((𝒫).moveLaw σP x).mass = 0 := List.sum_eq_zero fun w hw => by
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hw
      exact hc q hq
    rw [hprob.2] at h0
    exact one_ne_zero h0
  obtain ⟨q, hq, hw⟩ := this
  obtain ⟨hs, hm, -⟩ := (𝒫).moveLaw_charges hσP.onMenu ⟨q.2, hq, hw⟩
  exact ⟨q.1, hm, hs⟩

omit [IsStrictOrderedRing K] [WaitWF D] in
/-- **At a terminal history, the product waypoint pair is the pair of component waypoints.**

* `S₁`, `S₂`: the signatures
* `X₁`, `X₂`, `K`, `D`: the states, scalars and waiting laws
* `[Field K]`, `[LinearOrder K]`: the ordered scalars
* `[DecidableEq X₁]`, `[DecidableEq X₂]`: decidable state equality
* `[NoWait D]`: `D` has a law of no wait
* `G₁`, `G₂`, `μ`, `κ`, `fixed`, `t₁`, `τ₁`, `t₂`, `τ₂`: the data of the race product
* `hmatch`: every owner of a component-2 draw is matched back to itself
* `hwe₁`, `hwe₂`: every component play ends with a waypoint move
* `hti₁`: component 1's time is in its state
* `he₁`, `he₂`: both components' times are event times
* `x`, `h`: the start state and product history
* `hx`: the start is outside a joint phase
* `hh`: the product history
* `hI`: the sampling invariant at the start
* `ht`: the endpoint is terminal
* `T`: the common time bound

The result uses the full component-1 history because terminal histories need no trimming. -/
theorem parHistPair_lastWaypoint_terminal (hmatch : EventGameForm.ParMatched G₂ μ κ)
    (hwe₁ : G₁.WaypointBeforeEnd) (hwe₂ : G₂.WaypointBeforeEnd)
    (hti₁ : G₁.TimeInState fixed t₁)
    (he₁ : G₁.EventTimes t₁ τ₁) (he₂ : G₂.EventTimes t₂ τ₂)
    {x : ParState S₁ S₂ X₁ X₂}
    {h : List (Move (GameSig.par S₁ S₂ κ) (ParState S₁ S₂ X₁ X₂))}
    (hx : parIsJointPhase x.2.2 = false) (hh : (𝒫).IsHistory x h)
    (hI : parSampleInv G₁ G₂ t₁ τ₁ t₂ τ₂ x)
    (ht : (𝒫).isTerminal (EventGameForm.endState x h) = true) (T : K) :
    (((𝒫).lastWaypointBy (parTime t₁ t₂) T x h).1,
      ((𝒫).lastWaypointBy (parTime t₁ t₂) T x h).2.1) =
    (G₁.lastWaypointBy t₁ T x.1 (parHist₁ h), G₂.lastWaypointBy t₂ T x.2.1 (parHist₂ h)) := by
  have hIend := parSampleInv_endState_of_isHistory G₁ G₂ μ κ fixed t₁ τ₁ t₂ τ₂
    hmatch hwe₁ hwe₂ hti₁ he₁ he₂ hh hI
  have hs := parHist₁Sample_of_terminal G₁ G₂ μ κ fixed t₁ τ₁ t₂ τ₂ hIend ht
  have hwp := parHistPair_lastWaypoint G₁ G₂ μ κ fixed t₁ τ₁ t₂ τ₂
    hmatch hwe₁ hwe₂ hti₁ he₁ he₂ hx hh hI T
  rw [hs] at hwp
  exact Prod.ext hwp.1 hwp.2

/-- **The joint sampling law at one common time is the product of the component laws.**

* `S₁`, `S₂`: the signatures
* `X₁`, `X₂`, `K`, `D`: the states, scalars and waiting laws
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: an ordered field
* `[DecidableEq X₁]`, `[DecidableEq X₂]`: decidable state equality
* `[NoWait D]`, `[WaitWF D]`: the no-wait law and well-formed waiting laws
* `G₁`, `G₂`, `μ`, `κ`, `fixed`, `t₁`, `τ₁`, `t₂`, `τ₂`: the data of the race product
* `hmatch`: every owner of a component-2 draw is matched back to itself
* `hG₁`, `hG₂`: the component forms are well formed
* `hPrank`: the product rank law
* `hPmove`: a charged product move exists at each nonterminal state
* `hwe₁`, `hwe₂`: every component play ends with a waypoint move
* `hti₁`, `he₁`, `he₂`: state/event-time assumptions
* `σP`, `σ₁`, `σ₂`: state policies of the product and its components
* `hσP`, `hσ₁`, `hσ₂`: the policies are policies at the draws
* `hpol₁`, `hpol₂`: the product policy plays the component policies
* `x₁`, `x₂`: the component start states
* `hx`: their times agree
* `T`: the common time

The result is equality of the product-state law and the independent component-state laws. -/
theorem parSG_stateAt_prod_of_waypointEnd (hmatch : EventGameForm.ParMatched G₂ μ κ)
    (hG₁ : G₁.WF) (hG₂ : G₂.WF) (hPrank : (𝒫).RankLaw)
    (hPmove : parSGMoveExistence G₁ G₂ μ κ fixed t₁ τ₁ t₂ τ₂)
    (hwe₁ : G₁.WaypointBeforeEnd) (hwe₂ : G₂.WaypointBeforeEnd)
    (hti₁ : G₁.TimeInState fixed t₁)
    (he₁ : G₁.EventTimes t₁ τ₁) (he₂ : G₂.EventTimes t₂ τ₂)
    {σP : StatePolicy (GameSig.par S₁ S₂ κ) (ParState S₁ S₂ X₁ X₂) K}
    {σ₁ : StatePolicy S₁ X₁ K} {σ₂ : StatePolicy S₂ X₂ K}
    (hσP : σP.IsPolicyAtDraws 𝒫) (hσ₁ : σ₁.IsPolicyAtDraws G₁) (hσ₂ : σ₂.IsPolicyAtDraws G₂)
    (hpol₁ : ∀ e y, σP (Sum.inl e) y = (σ₁ e y.1).map Sum.inl)
    (hpol₂ : ∀ e y, μ (κ (S₂.owner e)) = S₂.owner e →
      σP (Sum.inr e) y = (σ₂ e y.2.1).map Sum.inr)
    {x₁ : X₁} {x₂ : X₂} (hx : t₁ x₁ = t₂ x₂) (T : K) :
    (((𝒫).stateAt (parTime t₁ t₂) T σP (x₁, x₂, .fresh)).map fun x => (x.1, x.2.1)).toFinsupp =
      ((G₁.stateAt t₁ T σ₁ x₁).prod (G₂.stateAt t₂ T σ₂ x₂)).toFinsupp := by
  apply parSG_toFinsupp_eq_of_expect_eq
  intro f
  have hp := parSG_pathLawFrom_map_projPair_fresh G₁ G₂ μ κ fixed t₁ τ₁ t₂ τ₂
    hmatch hG₁ hG₂ hPrank hPmove hwe₁ hwe₂ hti₁ he₁ hσP hσ₁ hσ₂ hpol₁ hpol₂ x₁ x₂
  let F : List (Move S₁ X₁) × List (Move S₂ X₂) → K := fun q =>
    f (G₁.lastWaypointBy t₁ T x₁ q.1, G₂.lastWaypointBy t₂ T x₂ q.2)
  have hpExp := congrArg (fun d : Meas K (List (Move S₁ X₁) × List (Move S₂ X₂)) => d.expect F) hp
  rw [FinDist.expect_toFinsupp, FinDist.expect_toFinsupp, FinDist.expect_map] at hpExp
  simp only [FinDist.prod, FinDist.expect_bind, FinDist.expect_map, F, parHistPair] at hpExp
  simp only [EventGameForm.stateAt, FinDist.expect_map, FinDist.prod, FinDist.expect_bind]
  rw [← hpExp]
  apply FinDist.expect_congr
  rintro ⟨h, w⟩ hm hw
  have hc : ((𝒫).pathLawFrom σP (x₁, x₂, .fresh)).Charges h := ⟨w, hm, hw⟩
  obtain ⟨hh, ht, hact⟩ := (parSG_charges_pathLawFrom_iff G₁ G₂ μ κ fixed t₁ τ₁ t₂ τ₂
    hPrank hPmove hσP (x₁, x₂, .fresh) h).1 hc
  have hrel := parHistPair_lastWaypoint_terminal G₁ G₂ μ κ fixed t₁ τ₁ t₂ τ₂
    hmatch hwe₁ hwe₂ hti₁ he₁ he₂ (by rfl) hh (parSampleInv_fresh G₁ G₂ t₁ τ₁ t₂ τ₂ hx) ht T
  exact congrArg f hrel

/-- **The joint sampling law at finitely many common times is the independent joint law.**

* `S₁`, `S₂`: the signatures
* `X₁`, `X₂`, `K`, `D`: the states, scalars and waiting laws
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: an ordered field
* `[DecidableEq X₁]`, `[DecidableEq X₂]`: decidable state equality
* `[NoWait D]`, `[WaitWF D]`: the no-wait law and well-formed waiting laws
* `G₁`, `G₂`, `μ`, `κ`, `fixed`, `t₁`, `τ₁`, `t₂`, `τ₂`: the data of the race product
* `hmatch`: every owner of a component-2 draw is matched back to itself
* `hG₁`, `hG₂`: the component forms are well formed
* `hPrank`: the product rank law
* `hPmove`: a charged product move exists at each nonterminal state
* `hwe₁`, `hwe₂`: every component play ends with a waypoint move
* `hti₁`, `he₁`, `he₂`: state/event-time assumptions
* `σP`, `σ₁`, `σ₂`: state policies of the product and its components
* `hσP`, `hσ₁`, `hσ₂`: the policies are policies at the draws
* `hpol₁`, `hpol₂`: the product policy plays the component policies
* `x₁`, `x₂`: the component start states
* `hx`: their times agree
* `Ts`: the common times

The result is equality of the joint law of sampled state pairs and the zipped independent laws. -/
theorem parSG_statesAt_prod_of_waypointEnd (hmatch : EventGameForm.ParMatched G₂ μ κ)
    (hG₁ : G₁.WF) (hG₂ : G₂.WF) (hPrank : (𝒫).RankLaw)
    (hPmove : parSGMoveExistence G₁ G₂ μ κ fixed t₁ τ₁ t₂ τ₂)
    (hwe₁ : G₁.WaypointBeforeEnd) (hwe₂ : G₂.WaypointBeforeEnd)
    (hti₁ : G₁.TimeInState fixed t₁)
    (he₁ : G₁.EventTimes t₁ τ₁) (he₂ : G₂.EventTimes t₂ τ₂)
    {σP : StatePolicy (GameSig.par S₁ S₂ κ) (ParState S₁ S₂ X₁ X₂) K}
    {σ₁ : StatePolicy S₁ X₁ K} {σ₂ : StatePolicy S₂ X₂ K}
    (hσP : σP.IsPolicyAtDraws 𝒫) (hσ₁ : σ₁.IsPolicyAtDraws G₁) (hσ₂ : σ₂.IsPolicyAtDraws G₂)
    (hpol₁ : ∀ e y, σP (Sum.inl e) y = (σ₁ e y.1).map Sum.inl)
    (hpol₂ : ∀ e y, μ (κ (S₂.owner e)) = S₂.owner e →
      σP (Sum.inr e) y = (σ₂ e y.2.1).map Sum.inr)
    {x₁ : X₁} {x₂ : X₂} (hx : t₁ x₁ = t₂ x₂) (Ts : List K) :
    (((𝒫).statesAt (parTime t₁ t₂) Ts σP (x₁, x₂, .fresh)).map fun l =>
      l.map fun x => (x.1, x.2.1)).toFinsupp =
      (((G₁.statesAt t₁ Ts σ₁ x₁).prod (G₂.statesAt t₂ Ts σ₂ x₂)).map
        fun p => p.1.zip p.2).toFinsupp := by
  apply parSG_toFinsupp_eq_of_expect_eq
  intro f
  have hp := parSG_pathLawFrom_map_projPair_fresh G₁ G₂ μ κ fixed t₁ τ₁ t₂ τ₂
    hmatch hG₁ hG₂ hPrank hPmove hwe₁ hwe₂ hti₁ he₁ hσP hσ₁ hσ₂ hpol₁ hpol₂ x₁ x₂
  let F : List (Move S₁ X₁) × List (Move S₂ X₂) → K := fun q =>
    f ((Ts.map fun T => G₁.lastWaypointBy t₁ T x₁ q.1).zip
      (Ts.map fun T => G₂.lastWaypointBy t₂ T x₂ q.2))
  have hpExp := congrArg (fun d : Meas K (List (Move S₁ X₁) × List (Move S₂ X₂)) => d.expect F) hp
  rw [FinDist.expect_toFinsupp, FinDist.expect_toFinsupp, FinDist.expect_map] at hpExp
  simp only [FinDist.prod, FinDist.expect_bind, FinDist.expect_map, F, parHistPair] at hpExp
  simp only [EventGameForm.statesAt, FinDist.expect_map, FinDist.prod, FinDist.expect_bind]
  rw [← hpExp]
  apply FinDist.expect_congr
  rintro ⟨h, w⟩ hm hw
  have hc : ((𝒫).pathLawFrom σP (x₁, x₂, .fresh)).Charges h := ⟨w, hm, hw⟩
  obtain ⟨hh, ht, hact⟩ := (parSG_charges_pathLawFrom_iff G₁ G₂ μ κ fixed t₁ τ₁ t₂ τ₂
    hPrank hPmove hσP (x₁, x₂, .fresh) h).1 hc
  have hrel (T : K) := parHistPair_lastWaypoint_terminal G₁ G₂ μ κ fixed t₁ τ₁ t₂ τ₂
    hmatch hwe₁ hwe₂ hti₁ he₁ he₂ (by rfl) hh (parSampleInv_fresh G₁ G₂ t₁ τ₁ t₂ τ₂ hx) ht T
  have hz (l : List K) :
      (l.map fun T => (G₁.lastWaypointBy t₁ T x₁ (parHist₁ h),
        G₂.lastWaypointBy t₂ T x₂ (parHist₂ h))) =
      (l.map fun T => G₁.lastWaypointBy t₁ T x₁ (parHist₁ h)).zip
        (l.map fun T => G₂.lastWaypointBy t₂ T x₂ (parHist₂ h)) := by
    induction l with
    | nil => rfl
    | cons T l ih => simp [ih]
  apply congrArg f
  simp only [List.map_map, Function.comp_def]
  calc
    _ = Ts.map (fun T => (G₁.lastWaypointBy t₁ T x₁ (parHist₁ h),
        G₂.lastWaypointBy t₂ T x₂ (parHist₂ h))) := by
      apply List.map_congr_left
      intro T hT
      exact hrel T
    _ = _ := hz Ts

end SamplingWaypoint

end SafeAgents
