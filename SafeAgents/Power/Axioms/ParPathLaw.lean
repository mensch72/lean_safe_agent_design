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

/-- **The phase invariant used by the path-law induction**: the moving component is not
terminal and the guards of joint phases hold.

* `S₁`, `S₂`: the signatures
* `X₁`, `X₂`, `K`, `D`: the states, scalars and waiting laws
* `[Field K]`, `[LinearOrder K]`: the ordered scalars
* `G₁`, `G₂`: the component forms
* `t₁`: component 1's time

The result is a proposition. -/
def parPathInv : ParState S₁ S₂ X₁ X₂ → Prop
  | (a, _, .in₁ _) => G₁.isTerminal a = false
  | (_, b, .in₂ _) => G₂.isTerminal b = false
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

end PathInvariant

end SafeAgents
