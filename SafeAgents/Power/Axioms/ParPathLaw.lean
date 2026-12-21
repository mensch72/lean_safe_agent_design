import SafeAgents.Power.Axioms.ParPathProj

/-!
# Path laws of the race product

Generic path-law fuel bookkeeping for the sampling coupling. Once the fuel is at least the rank of
the start state, extra fuel does not change the finite measure of complete paths.
-/

namespace SafeAgents

section PathLaw

variable {S : GameSig} {X K D : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [WaitWF D] (G : EventGameForm S X K D)

/-- **Extra path-law fuel above the rank has no effect**, as finite measures.

* `S`: the signature
* `X`, `K`, `D`: the states, scalars and waiting laws
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the ordered scalars
* `[WaitWF D]`: well-formed waiting laws
* `G`: the event game form
* `hG`: it is well formed
* `σ`: the state policy
* `hσ`: it is a policy at the draws
* `n`: the available fuel
* `x`: the start state
The premise is `G.rank x ≤ n`. The result is
`(G.pathLaw σ n x).toFinsupp = (G.pathLawFrom σ x).toFinsupp`. -/
theorem parSG_pathLaw_toFinsupp_of_rank_le (hG : G.WF) {σ : StatePolicy S X K}
    (hσ : σ.IsPolicyAtDraws G) : ∀ (n : ℕ) (x : X), G.rank x ≤ n →
      (G.pathLaw σ n x).toFinsupp = (G.pathLawFrom σ x).toFinsupp := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro x hx
    cases n with
    | zero =>
      have hr : G.rank x = 0 := Nat.eq_zero_of_le_zero hx
      simp [EventGameForm.pathLawFrom, EventGameForm.pathLaw, hr]
    | succ n =>
      by_cases ht : G.isTerminal x = true
      · cases hr : G.rank x <;> simp [EventGameForm.pathLawFrom, EventGameForm.pathLaw, ht, hr]
      · have hnt : G.isTerminal x = false := Bool.eq_false_of_not_eq_true ht
        have hmass : (G.pre x).mass = 1 := (hG.pre_mass x).resolve_left (by simpa using hnt)
        obtain ⟨p, hp⟩ := parSG_exists_charges hmass
        obtain ⟨a, x', hm⟩ := parSG_move_of_draw G hG hσ hp
        have hsrc := (G.moveLaw_charges hσ.onMenu hm).1
        have hmv := (G.moveLaw_charges hσ.onMenu hm).2.1
        have hpos : 0 < G.rank x := by
          have hlt := hG.rank_lt _ hmv
          rw [hsrc] at hlt
          omega
        obtain ⟨k, hk⟩ : ∃ k, G.rank x = k + 1 := ⟨G.rank x - 1, by omega⟩
        rw [EventGameForm.pathLawFrom, hk]
        simp only [EventGameForm.pathLaw, hnt, Bool.false_eq_true, ↓reduceIte]
        apply FinDist.toFinsupp_bind_congr
        intro m hm
        obtain ⟨hsrcm, hmvm, -⟩ := G.moveLaw_charges hσ.onMenu hm
        rw [FinDist.toFinsupp_map, FinDist.toFinsupp_map]
        have hboundk : G.rank m.dst ≤ k := by
          have hlt := hG.rank_lt m hmvm
          rw [hsrcm] at hlt
          omega
        have hboundn : G.rank m.dst ≤ n := by omega
        rw [ih k (by omega) m.dst hboundk, ih n (by omega) m.dst hboundn]

end PathLaw

section ProductRank

variable {S₁ S₂ : GameSig} {X₁ X₂ K D : Type} [Ring K] [LinearOrder K]
  [DecidableEq X₁] [DecidableEq X₂] (G₁ : EventGameForm S₁ X₁ K D)
  (G₂ : EventGameForm S₂ X₂ K D)

omit [Ring K] [LinearOrder K] [DecidableEq X₁] [DecidableEq X₂] in
/-- **Component 1's tracked rank is at most the product rank.**

* `S₁`, `S₂`: the signatures
* `X₁`, `X₂`, `K`, `D`: the states, scalars and waiting laws
* `G₁`, `G₂`: the component forms
* `x`: the product state

The result is `G₁.rank (parHistSrc₁ x) ≤ EventGameForm.parRank G₁ G₂ x`. -/
theorem parSG_rank_histSrc₁_le (x : ParState S₁ S₂ X₁ X₂) :
    G₁.rank (parHistSrc₁ x) ≤ EventGameForm.parRank G₁ G₂ x := by
  obtain ⟨a, b, φ⟩ := x
  cases φ <;> simp [parHistSrc₁, EventGameForm.parRank]

omit [Ring K] [LinearOrder K] [DecidableEq X₁] [DecidableEq X₂] in
/-- **Component 2's rank is at most the product rank.**

* `S₁`, `S₂`: the signatures
* `X₁`, `X₂`, `K`, `D`: the states, scalars and waiting laws
* `G₁`, `G₂`: the component forms
* `x`: the product state

The result is `G₂.rank x.2.1 ≤ EventGameForm.parRank G₁ G₂ x`. -/
theorem parSG_rank_right_le (x : ParState S₁ S₂ X₁ X₂) :
    G₂.rank x.2.1 ≤ EventGameForm.parRank G₁ G₂ x := by
  obtain ⟨a, b, φ⟩ := x
  cases φ <;> simp [EventGameForm.parRank]

end ProductRank

section PathInvariant

variable {S₁ S₂ : GameSig} {X₁ X₂ K D : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [DecidableEq X₁] [DecidableEq X₂] [NoWait D] [WaitWF D] (G₁ : EventGameForm S₁ X₁ K D)
  (G₂ : EventGameForm S₂ X₂ K D) (μ : S₁.M → S₂.M) (κ : S₂.M → S₁.M) (fixed : K → D)
  (t₁ τ₁ : X₁ → K) (t₂ τ₂ : X₂ → K)

omit [IsStrictOrderedRing K] in
/-- **A race has no entries exactly when both input laws have no entries.**

* `K`, `α`, `β`, `γ`: the scalars, input draws and outcomes
* `[Field K]`, `[LinearOrder K]`: the scalars, a linearly ordered field
* `d₁`, `d₂`: the input laws
* `τ₁`, `τ₂`: their event times
* `w₁`, `w₂`, `tie`: the outcomes of the race

The result is the equality of the race's empty flag with the conjunction of the input flags. -/
theorem parSG_race_isEmpty {α β γ : Type} (d₁ : FinDist K α) (d₂ : FinDist K β)
    (τ₁ : α → K) (τ₂ : β → K) (w₁ : α → Option β → γ) (w₂ : β → Option α → γ)
    (tie : α → β → γ) :
    (FinDist.race d₁ d₂ τ₁ τ₂ w₁ w₂ tie).entries.isEmpty =
      (d₁.entries.isEmpty && d₂.entries.isEmpty) := by
  cases h₁ : d₁.entries with
  | nil => simp [FinDist.race, h₁, FinDist.map, List.isEmpty_map]
  | cons p ps =>
    cases h₂ : d₂.entries with
    | nil => simp [FinDist.race, h₁, h₂, FinDist.map]
    | cons q qs =>
      simp [FinDist.race, h₁, h₂, FinDist.prod, FinDist.bind, FinDist.map]

/-- **The phase invariant used by the path-law induction**: pending draws are charged,
the moving component is not terminal, and the guards of joint phases hold.

* `S₁`, `S₂`: the signatures
* `X₁`, `X₂`, `K`, `D`: the states, scalars and waiting laws
* `[Field K]`, `[LinearOrder K]`: the ordered scalars
* `G₁`, `G₂`: the component forms
* `t₁`: component 1's time

The result is a proposition. -/
def parPathInv : ParState S₁ S₂ X₁ X₂ → Prop
  | (a, _, .pend₁ p) => (G₁.pre a).Charges p
  | (_, b, .pend₂ q) => (G₂.pre b).Charges q
  | (a, b, .in₁ q) => G₁.isTerminal a = false ∧
      ∀ q', q = some q' → (G₂.pre b).Charges q'
  | (a, b, .in₂ q) => G₂.isTerminal b = false ∧
      ∀ q', q = some q' → (G₁.pre a).Charges q'
  | (a, b, .joint₁ old q) => G₁.isTerminal a = false ∧ (G₂.pre b).Charges q ∧ t₁ old ≤ t₁ a
  | (old, b, .jointMid new q) => (G₂.pre b).Charges q ∧ t₁ old ≤ t₁ new
  | (old, b, .joint₂ new) => G₂.isTerminal b = false ∧ t₁ old ≤ t₁ new
  | _ => True

omit [IsStrictOrderedRing K] [DecidableEq X₁] [DecidableEq X₂] [NoWait D] [WaitWF D] in
/-- **The fresh state satisfies the path invariant.**

* `S₁`, `S₂`: the signatures
* `X₁`, `X₂`, `K`, `D`: the states, scalars and waiting laws
* `[Field K]`, `[LinearOrder K]`: the ordered scalars
* `G₁`, `G₂`: the component forms
* `t₁`: component 1's time
* `a`, `b`: the component states

The result is `parPathInv (a, b, fresh)`. -/
theorem parPathInv_fresh (a : X₁) (b : X₂) : parPathInv G₁ G₂ t₁ (a, b, .fresh) :=
  trivial

omit [IsStrictOrderedRing K] [NoWait D] [WaitWF D] in
/-- **Under the path invariant, the product pre-event law is empty exactly when both tracked
components are terminal.**

* `S₁`, `S₂`: the signatures
* `X₁`, `X₂`, `K`, `D`: the states, scalars and waiting laws
* `[Field K]`, `[LinearOrder K]`: the ordered scalars
* `[DecidableEq X₁]`, `[DecidableEq X₂]`: decidable state equality
* `G₁`, `G₂`, `t₁`, `τ₁`, `τ₂`: the component forms and times used by `parPre`
* `x`: the product state
* `hI`: the path invariant at `x`

The result is the empty flag of `parPre` against the conjunction of component terminal flags,
reading component 1 through `parHistSrc₁`. -/
theorem parPathInv_pre_isEmpty (x : ParState S₁ S₂ X₁ X₂)
    (hI : parPathInv G₁ G₂ t₁ x) :
    (EventGameForm.parPre G₁ G₂ t₁ τ₁ τ₂ x).entries.isEmpty =
      (G₁.isTerminal (parHistSrc₁ x) && G₂.isTerminal x.2.1) := by
  obtain ⟨a, b, φ⟩ := x
  cases φ with
  | fresh | pend₁ _ | pend₂ _ | in₁ _ | in₂ _ | joint₁ _ _ =>
    cases h₁ : (G₁.pre a).entries <;> cases h₂ : (G₂.pre b).entries <;>
      simp_all [parPathInv, EventGameForm.parPre, EventGameForm.isTerminal, parHistSrc₁,
        EventGameForm.parLaw₁, EventGameForm.parLaw₂, FinDist.race, FinDist.prod, FinDist.bind, FinDist.map, FinDist.pure, FinDist.Charges]
  | jointMid new q =>
    cases h₁ : (G₁.pre new).entries <;> cases h₂ : (G₂.pre b).entries <;>
      simp_all [parPathInv, EventGameForm.parPre, EventGameForm.isTerminal, parHistSrc₁,
        FinDist.pure, FinDist.Charges]
  | joint₂ new =>
    cases h₁ : (G₁.pre new).entries <;> cases h₂ : (G₂.pre b).entries <;>
      simp_all [parPathInv, EventGameForm.parPre, EventGameForm.isTerminal, parHistSrc₁,
        FinDist.map]

omit [IsStrictOrderedRing K] [NoWait D] [WaitWF D] in
/-- **A stored draw of component 2 is charged when component 1 moves outside a joint event.**

* `S₁`, `S₂`: the signatures
* `X₁`, `X₂`, `K`, `D`: the states, scalars and waiting laws
* `[Field K]`, `[LinearOrder K]`: the ordered scalars
* `[DecidableEq X₁]`, `[DecidableEq X₂]`: decidable state equality
* `G₁`, `G₂`, `t₁`, `τ₁`, `τ₂`: the data of `parPre`
* `src`: the source product state
* `e`, `y₁`, `q`: the event type, component 1's pre-event state and the stored draw
* `hI`: the path invariant at `src`
* `hpre`: the product charge in phase `in₁ (some q)`

The result is that `G₂.pre src.2.1` charges `q`. -/
theorem parPathInv_stored₂_of_pre {src : ParState S₁ S₂ X₁ X₂} {e : S₁.E ⊕ S₂.E}
    {y₁ : X₁} {q : S₂.E × X₂} (hI : parPathInv G₁ G₂ t₁ src)
    (hpre : (EventGameForm.parPre G₁ G₂ t₁ τ₁ τ₂ src).Charges
      (e, (y₁, src.2.1, .in₁ (some q)))) : (G₂.pre src.2.1).Charges q := by
  obtain ⟨x₁, x₂, φ⟩ := src
  cases φ with
  | in₁ q₀ =>
    cases q₀ with
    | none =>
      simp only [EventGameForm.parPre] at hpre
      obtain ⟨p, hp, he⟩ := FinDist.charges_map_iff.1 hpre
      simp at he
    | some q₀ =>
      simp only [EventGameForm.parPre] at hpre
      obtain ⟨p, hp, he⟩ := FinDist.charges_map_iff.1 hpre
      simp only [Prod.mk.injEq, ParPhase.in₁.injEq] at he
      obtain ⟨-,-,-,hφ⟩ := he
      injection hφ with hq
      subst q₀
      exact hI.2 q rfl
  | fresh | pend₁ _ | pend₂ _ =>
    simp only [EventGameForm.parPre] at hpre
    unfold FinDist.race at hpre
    split_ifs at hpre with hE₁ hE₂
    · obtain ⟨b, hb, he⟩ := FinDist.charges_map_iff.1 hpre
      simp at he
    · obtain ⟨a, ha, he⟩ := FinDist.charges_map_iff.1 hpre
      simp at he
    · obtain ⟨p, hp, he⟩ := FinDist.charges_map_iff.1 hpre
      obtain ⟨hp₁, hp₂⟩ := FinDist.Charges.of_prod hp
      split_ifs at he with hlt hgt
      · simp at he
        simpa only [he.2.2] using parSG_pr_law₂_charges G₂ hp₂
      · simp at he
      · simp at he
  | in₂ q₀ =>
    obtain ⟨p, hp, he⟩ := FinDist.charges_map_iff.1 hpre
    simp at he
  | joint₁ old q₀ =>
    simp only [EventGameForm.parPre] at hpre
    split_ifs at hpre with hg
    · obtain ⟨p, hp, he⟩ := FinDist.charges_map_iff.1 hpre
      simp at he
    · exact absurd hpre (FinDist.not_charges_zero _)
  | jointMid new q₀ =>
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
/-- **A stored draw of component 1 is charged when component 2 moves outside a joint event.**

* `S₁`, `S₂`: the signatures
* `X₁`, `X₂`, `K`, `D`: the states, scalars and waiting laws
* `[Field K]`, `[LinearOrder K]`: the ordered scalars
* `[DecidableEq X₁]`, `[DecidableEq X₂]`: decidable state equality
* `G₁`, `G₂`, `t₁`, `τ₁`, `τ₂`: the data of `parPre`
* `src`: the source product state
* `e`, `y₂`, `q`: the event type, component 2's pre-event state and the stored draw
* `hI`: the path invariant at `src`
* `hpre`: the product charge in phase `in₂ (some q)`

The result is that `G₁.pre src.1` charges `q`. -/
theorem parPathInv_stored₁_of_pre {src : ParState S₁ S₂ X₁ X₂} {e : S₁.E ⊕ S₂.E}
    {y₂ : X₂} {q : S₁.E × X₁} (hI : parPathInv G₁ G₂ t₁ src)
    (hpre : (EventGameForm.parPre G₁ G₂ t₁ τ₁ τ₂ src).Charges
      (e, (src.1, y₂, .in₂ (some q)))) : (G₁.pre src.1).Charges q := by
  obtain ⟨x₁, x₂, φ⟩ := src
  cases φ with
  | in₂ q₀ =>
    cases q₀ with
    | none =>
      simp only [EventGameForm.parPre] at hpre
      obtain ⟨p, hp, he⟩ := FinDist.charges_map_iff.1 hpre
      simp at he
    | some q₀ =>
      simp only [EventGameForm.parPre] at hpre
      obtain ⟨p, hp, he⟩ := FinDist.charges_map_iff.1 hpre
      simp only [Prod.mk.injEq, ParPhase.in₂.injEq] at he
      obtain ⟨-,-,-,hφ⟩ := he
      injection hφ with hq
      subst q₀
      exact hI.2 q rfl
  | fresh | pend₁ _ | pend₂ _ =>
    simp only [EventGameForm.parPre] at hpre
    unfold FinDist.race at hpre
    split_ifs at hpre with hE₁ hE₂
    · obtain ⟨b, hb, he⟩ := FinDist.charges_map_iff.1 hpre
      simp at he
    · obtain ⟨a, ha, he⟩ := FinDist.charges_map_iff.1 hpre
      simp at he
    · obtain ⟨p, hp, he⟩ := FinDist.charges_map_iff.1 hpre
      obtain ⟨hp₁, hp₂⟩ := FinDist.Charges.of_prod hp
      split_ifs at he with hlt hgt
      · simp at he
      · simp at he
        simpa only [he.2.2] using parSG_pr_law₁_charges G₁ hp₁
      · simp at he
  | in₁ q₀ =>
    obtain ⟨p, hp, he⟩ := FinDist.charges_map_iff.1 hpre
    simp at he
  | joint₁ old q₀ =>
    simp only [EventGameForm.parPre] at hpre
    split_ifs at hpre with hg
    · obtain ⟨p, hp, he⟩ := FinDist.charges_map_iff.1 hpre
      simp at he
    · exact absurd hpre (FinDist.not_charges_zero _)
  | jointMid new q₀ =>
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

omit [IsStrictOrderedRing K] [WaitWF D] in
/-- **Every product move preserves the path invariant.**

* `S₁`, `S₂`: the signatures
* `X₁`, `X₂`, `K`, `D`: the states, scalars and waiting laws
* `[Field K]`, `[LinearOrder K]`: the ordered scalars
* `[DecidableEq X₁]`, `[DecidableEq X₂]`: decidable state equality
* `[NoWait D]`: `D` has a law of no wait
* `G₁`, `G₂`, `μ`, `κ`, `fixed`, `t₁`, `τ₁`, `t₂`, `τ₂`: the data of the race product
* `hm`: every owner of a draw of component 2 is matched back to itself
* `hwe₁`, `hwe₂`: every play of each component ends with a waypoint move
* `hti₁`: component 1's time is in its state
* `he₁`: component 1's times are event times
* `m`: the product move
* `hmv`: it is a move of the product
* `hI`: the path invariant at its source

The result is the path invariant at its landing. -/
theorem parPathInv_move (hm : EventGameForm.ParMatched G₂ μ κ)
    (hwe₁ : G₁.WaypointBeforeEnd) (hwe₂ : G₂.WaypointBeforeEnd)
    (hti₁ : G₁.TimeInState fixed t₁) (he₁ : G₁.EventTimes t₁ τ₁) {m : Move (GameSig.par S₁ S₂ κ) (ParState S₁ S₂ X₁ X₂)}
    (hmv : (G₁.parA G₂ μ κ fixed t₁ τ₁ t₂ τ₂).IsMove m)
    (hI : parPathInv G₁ G₂ t₁ m.src) : parPathInv G₁ G₂ t₁ m.dst := by
  obtain ⟨src, e, y, a, dst⟩ := m
  have hpre := hmv.1
  rcases EventGameForm.parA_isMove_cases hm hmv with
    ⟨x₁, x₂, e₁, y₁, a₁, x₁', q, hmv₁, rfl, rfl, -, -, rfl, rfl, rfl, rfl⟩ |
    ⟨x₁, x₂, e₂, y₂, a₂, x₂', q, hmv₂, rfl, rfl, -, -, rfl, rfl, rfl, rfl⟩ |
    ⟨x₁, x₂, old, p₂, e₁, y₁, a₁, x₁', hmv₁, rfl, rfl, hp₂, hold, -, -, rfl, rfl, rfl, rfl⟩ |
    ⟨x₁, x₂, new, e₂, y₂, a₂, x₂', hmv₂, rfl, rfl, hnew, -, -, rfl, rfl, rfl, rfl⟩
  · cases hwp : G₁.wp e₁ y₁ with
    | false =>
      have hnt : G₁.isTerminal x₁' = false := Bool.eq_false_of_not_eq_true fun ht => by
        have hw := hwe₁ _ hmv₁ ht
        rw [hwp] at hw
        cases hw
      exact ⟨hnt, fun q' hq => by
        subst q
        exact parPathInv_stored₂_of_pre (G₁ := G₁) (G₂ := G₂) (t₁ := t₁) (τ₁ := τ₁) (τ₂ := τ₂) (e := Sum.inl e₁) (y₁ := y₁) (q := q') hI (by simpa only [EventGameForm.parA, GameSig.par] using hpre)⟩
    | true =>
      cases q with
      | none => simpa [ParPhase.after₁] using parPathInv_fresh G₁ G₂ t₁ x₁' src.2.1
      | some q' => exact parPathInv_stored₂_of_pre (G₁ := G₁) (G₂ := G₂) (t₁ := t₁) (τ₁ := τ₁) (τ₂ := τ₂) (e := Sum.inl e₁) (y₁ := y₁) (q := q') hI (by simpa only [EventGameForm.parA, GameSig.par] using hpre)
  · cases hwp : G₂.wp e₂ y₂ with
    | false =>
      have hnt : G₂.isTerminal x₂' = false := Bool.eq_false_of_not_eq_true fun ht => by
        have hw := hwe₂ _ hmv₂ ht
        rw [hwp] at hw
        cases hw
      exact ⟨hnt, fun q' hq => by
        subst q
        exact parPathInv_stored₁_of_pre (G₁ := G₁) (G₂ := G₂) (t₁ := t₁) (τ₁ := τ₁) (τ₂ := τ₂) (e := Sum.inr e₂) (y₂ := y₂) (q := q') hI (by simpa only [EventGameForm.parA, GameSig.par] using hpre)⟩
    | true =>
      cases q with
      | none => simpa [ParPhase.after₂] using parPathInv_fresh G₁ G₂ t₁ src.1 x₂'
      | some q' => exact parPathInv_stored₁_of_pre (G₁ := G₁) (G₂ := G₂) (t₁ := t₁) (τ₁ := τ₁) (τ₂ := τ₂) (e := Sum.inr e₂) (y₂ := y₂) (q := q') hI (by simpa only [EventGameForm.parA, GameSig.par] using hpre)
  · cases hwp : G₁.wp e₁ y₁ with
    | false =>
      refine ⟨?_, hp₂, ?_⟩
      · exact Bool.eq_false_of_not_eq_true fun ht => by
          have hw := hwe₁ _ hmv₁ ht
          rw [hwp] at hw
          cases hw
      · rw [(hti₁ _ hmv₁).2 hwp]
        exact hold
    | true =>
      refine ⟨hp₂, ?_⟩
      have ht : t₁ x₁' = τ₁ y₁ := he₁.land_time _ hmv₁ hwp
      rw [ht]
      exact hold.trans (he₁.not_past src.1 (e₁, y₁) hmv₁.1)
  · cases hwp : G₂.wp e₂ y₂ with
    | false =>
      refine ⟨?_, hnew⟩
      exact Bool.eq_false_of_not_eq_true fun ht => by
        have hw := hwe₂ _ hmv₂ ht
        rw [hwp] at hw
        cases hw
    | true => simpa using parPathInv_fresh G₁ G₂ t₁ new x₂'

omit [IsStrictOrderedRing K] [WaitWF D] in
/-- **The path invariant holds at the end of every product history from an invariant state.**

* `S₁`, `S₂`: the signatures
* `X₁`, `X₂`, `K`, `D`: the states, scalars and waiting laws
* `[Field K]`, `[LinearOrder K]`: the ordered scalars
* `[DecidableEq X₁]`, `[DecidableEq X₂]`: decidable state equality
* `[NoWait D]`: `D` has a law of no wait
* `G₁`, `G₂`, `μ`, `κ`, `fixed`, `t₁`, `τ₁`, `t₂`, `τ₂`: the data of the race product
* `hm`: every owner of a draw of component 2 is matched back to itself
* `hwe₁`, `hwe₂`: every play of each component ends with a waypoint move
* `hti₁`: component 1's time is in its state
* `he₁`: component 1's times are event times
* `x`, `h`: the start state and product history
* `hh`: `h` is a history from `x`
* `hI`: the path invariant at `x`

The result is the path invariant at `endState x h`. -/
theorem parPathInv_endState_of_isHistory (hm : EventGameForm.ParMatched G₂ μ κ)
    (hwe₁ : G₁.WaypointBeforeEnd) (hwe₂ : G₂.WaypointBeforeEnd)
    (hti₁ : G₁.TimeInState fixed t₁) (he₁ : G₁.EventTimes t₁ τ₁)
    {x : ParState S₁ S₂ X₁ X₂}
    {h : List (Move (GameSig.par S₁ S₂ κ) (ParState S₁ S₂ X₁ X₂))}
    (hh : (G₁.parA G₂ μ κ fixed t₁ τ₁ t₂ τ₂).IsHistory x h)
    (hI : parPathInv G₁ G₂ t₁ x) : parPathInv G₁ G₂ t₁ (EventGameForm.endState x h) := by
  induction h generalizing x with
  | nil => simpa [EventGameForm.endState] using hI
  | cons m h ih =>
    obtain ⟨rfl, hmv, hh⟩ := hh
    rw [EventGameForm.endState_cons]
    exact ih hh (parPathInv_move (G₁ := G₁) (G₂ := G₂) (μ := μ) (κ := κ)
      (fixed := fixed) (t₁ := t₁) (τ₁ := τ₁) (t₂ := t₂) (τ₂ := τ₂)
      hm hwe₁ hwe₂ hti₁ he₁ hmv hI)

omit [IsStrictOrderedRing K] [WaitWF D] in
/-- **The path invariant holds at the end of every path charged by the product path law.**

* `S₁`, `S₂`: the signatures
* `X₁`, `X₂`, `K`, `D`: the states, scalars and waiting laws
* `[Field K]`, `[LinearOrder K]`: the ordered scalars
* `[DecidableEq X₁]`, `[DecidableEq X₂]`: decidable state equality
* `[NoWait D]`: `D` has a law of no wait
* `G₁`, `G₂`, `μ`, `κ`, `fixed`, `t₁`, `τ₁`, `t₂`, `τ₂`: the data of the race product
* `hm`: every owner of a draw of component 2 is matched back to itself
* `hwe₁`, `hwe₂`: every play of each component ends with a waypoint move
* `hti₁`: component 1's time is in its state
* `he₁`: component 1's times are event times
* `σ`: a state policy of the product
* `hσ`: its actions are on the menu
* `n`, `x`, `h`: the fuel, start state and path
* `hc`: the product path law charges `h`
* `hI`: the path invariant at `x`

The result is the path invariant at `endState x h`. -/
theorem parPathInv_endState_of_pathLaw_charges (hm : EventGameForm.ParMatched G₂ μ κ)
    (hwe₁ : G₁.WaypointBeforeEnd) (hwe₂ : G₂.WaypointBeforeEnd)
    (hti₁ : G₁.TimeInState fixed t₁) (he₁ : G₁.EventTimes t₁ τ₁)
    {σ : StatePolicy (GameSig.par S₁ S₂ κ) (ParState S₁ S₂ X₁ X₂) K}
    (hσ : σ.OnMenu (G₁.parA G₂ μ κ fixed t₁ τ₁ t₂ τ₂))
    {n : ℕ} {x : ParState S₁ S₂ X₁ X₂}
    {h : List (Move (GameSig.par S₁ S₂ κ) (ParState S₁ S₂ X₁ X₂))}
    (hc : ((G₁.parA G₂ μ κ fixed t₁ τ₁ t₂ τ₂).pathLaw σ n x).Charges h)
    (hI : parPathInv G₁ G₂ t₁ x) : parPathInv G₁ G₂ t₁ (EventGameForm.endState x h) :=
  parPathInv_endState_of_isHistory (G₁ := G₁) (G₂ := G₂) (μ := μ) (κ := κ)
    (fixed := fixed) (t₁ := t₁) (τ₁ := τ₁) (t₂ := t₂) (τ₂ := τ₂)
    hm hwe₁ hwe₂ hti₁ he₁ ((G₁.parA G₂ μ κ fixed t₁ τ₁ t₂ τ₂).pathLaw_sound hσ n x h hc).1 hI

omit [IsStrictOrderedRing K] [WaitWF D] in
/-- **One-step recursion of the product path law projected to component 1.**

* `S₁`, `S₂`: the signatures
* `X₁`, `X₂`, `K`, `D`: the states, scalars and waiting laws
* `[Field K]`, `[LinearOrder K]`: the ordered scalars
* `[DecidableEq X₁]`, `[DecidableEq X₂]`: decidable state equality
* `[NoWait D]`: `D` has a law of no wait
* `G₁`, `G₂`, `μ`, `κ`, `fixed`, `t₁`, `τ₁`, `t₂`, `τ₂`: the data of the race product
* `σ`: a state policy of the product
* `n`: the remaining path-law fuel
* `x`: the product start state

The result prefixes the optional projection of the first move to the projected remaining path. -/
theorem parSG_pathLaw_map_proj₁_succ
    (σ : StatePolicy (GameSig.par S₁ S₂ κ) (ParState S₁ S₂ X₁ X₂) K)
    (n : ℕ) (x : ParState S₁ S₂ X₁ X₂) :
    ((G₁.parA G₂ μ κ fixed t₁ τ₁ t₂ τ₂).pathLaw σ (n + 1) x).map parHist₁ =
      if (G₁.parA G₂ μ κ fixed t₁ τ₁ t₂ τ₂).isTerminal x then FinDist.pure []
      else ((G₁.parA G₂ μ κ fixed t₁ τ₁ t₂ τ₂).moveLaw σ x).bind fun m =>
        ((G₁.parA G₂ μ κ fixed t₁ τ₁ t₂ τ₂).pathLaw σ n m.dst).map parHist₁ |>.map fun h =>
          (parMove₁ m).toList ++ h := by
  rw [EventGameForm.pathLaw]
  split_ifs with ht
  · simp [FinDist.pure, FinDist.map, parHist₁]
  · simp [FinDist.map, FinDist.bind, List.map_flatMap, List.map_map, Function.comp_def,
      parHist₁_cons]

end PathInvariant

end SafeAgents
