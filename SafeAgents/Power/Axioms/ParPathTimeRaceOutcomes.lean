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

end SafeAgents
