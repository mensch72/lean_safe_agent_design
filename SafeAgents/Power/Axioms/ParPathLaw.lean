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

section DrawPaths

variable {S : GameSig} {X K D : Type} [Field K] (G : EventGameForm S X K D)

/-- **A complete path law with a fixed first pre-event draw.**

* `S`: the signature
* `X`, `K`, `D`: the states, scalars and waiting laws
* `[Field K]`: the scalars
* `G`: the game form
* `σ`: the state policy
* `z`: the source state
* `p`: the fixed first draw
* `n`: the fuel remaining after that first move

The result is the law of paths beginning with a move from `z` at `p`. -/
def parSGPathDraw (σ : StatePolicy S X K) (z : X) (p : S.E × X) (n : ℕ) :
    FinDist K (List (Move S X)) :=
  (parSGDrawLaw G σ z p).bind fun m => (G.pathLaw σ n m.dst).map (m :: ·)

/-- **A complete path law with an optional fixed first pre-event draw.**

* `S`: the signature
* `X`, `K`, `D`: the states, scalars and waiting laws
* `[Field K]`: the scalars
* `G`: the game form
* `σ`: the state policy
* `z`: the source state

The optional fixed first draw is matched by the function. With no fixed draw this is `pathLawFrom`;
otherwise the first move uses the draw and the remaining
fuel is one less than the source rank. -/
def parSGPathOptionFrom (σ : StatePolicy S X K) (z : X) : Option (S.E × X) →
    FinDist K (List (Move S X))
  | none => G.pathLawFrom σ z
  | some p => parSGPathDraw G σ z p (G.rank z - 1)

/-- **The ordinary path law decomposes over its first pre-event draw.**

* `S`: the signature
* `X`, `K`, `D`: the states, scalars and waiting laws
* `[Field K]`: the scalars
* `G`: the game form
* `σ`: the state policy
* `z`: the source state
* `n`: the fuel remaining after the first move

At a nonterminal state, the result binds `parSGPathDraw` over `G.pre z`. -/
theorem parSG_pathLaw_succ_eq_bind_draw (σ : StatePolicy S X K) (z : X) (n : ℕ) :
    G.pathLaw σ (n + 1) z = if G.isTerminal z then FinDist.pure []
      else (G.pre z).bind fun p => parSGPathDraw G σ z p n := by
  rw [EventGameForm.pathLaw, parSG_moveLaw_eq_bind]
  split_ifs with ht
  · rfl
  · simp [parSGPathDraw, FinDist.bind, FinDist.map, List.flatMap_assoc, List.map_flatMap,
      List.flatMap_map, List.map_map, Function.comp_def, mul_assoc]

/-- **A nonterminal path frontier decomposes over its optional draw law.**

* `S`: the signature
* `X`, `K`, `D`: the states, scalars and waiting laws
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the ordered scalars
* `[WaitWF D]`: well-formed waiting laws
* `G`: the game form
* `hG`: it is well formed
* `σ`: the state policy
* `hσ`: it is a policy at the draws of `G`
* `z`: the nonterminal source state
* `o`: the optional fixed first draw
* `ht`: `z` is not terminal

The result binds `parSGPathDraw` over `parSGPrOpt G z o`, with one unit of rank fuel consumed. -/
theorem parSG_pathOptionFrom_eq_bind [LinearOrder K] [IsStrictOrderedRing K] [WaitWF D]
    (hG : G.WF) {σ : StatePolicy S X K} (hσ : σ.IsPolicyAtDraws G) (z : X)
    (o : Option (S.E × X)) (ht : G.isTerminal z = false) :
    parSGPathOptionFrom G σ z o =
      (parSGPrOpt G z o).bind fun p => parSGPathDraw G σ z p (G.rank z - 1) := by
  obtain ⟨m, hm, hs⟩ := G.exists_move hG hσ ht
  have hlt := hG.rank_lt m hm
  rw [hs] at hlt
  obtain ⟨k, hk⟩ : ∃ k, G.rank z = k + 1 := ⟨G.rank z - 1, by omega⟩
  cases o with
  | some p => simp [parSGPathOptionFrom, parSGPrOpt, FinDist.bind, FinDist.pure]
  | none =>
    rw [parSGPathOptionFrom, parSGPrOpt, EventGameForm.pathLawFrom, hk,
      parSG_pathLaw_succ_eq_bind_draw]
    simp [ht]

/-- **A path frontier at a terminal state is empty when every fixed draw is charged.**

* `S`: the signature
* `X`, `K`, `D`: the states, scalars and waiting laws
* `[Field K]`: the scalars
* `G`: the game form
* `σ`: the state policy
* `z`: the terminal source state
* `o`: the optional fixed first draw
* `ht`: `z` is terminal
* `ho`: every draw in `o` is charged by `G.pre z`

The result is `parSGPathOptionFrom G σ z o = FinDist.pure []`. -/
theorem parSG_pathOptionFrom_of_terminal {σ : StatePolicy S X K} {z : X} {o : Option (S.E × X)}
    (ht : G.isTerminal z = true) (ho : ∀ p, o = some p → (G.pre z).Charges p) :
    parSGPathOptionFrom G σ z o = FinDist.pure [] := by
  cases o with
  | none =>
    unfold parSGPathOptionFrom EventGameForm.pathLawFrom
    cases G.rank z <;> simp [EventGameForm.pathLaw, ht]
  | some p =>
    have hp := ho p rfl
    have he : (G.pre z).entries = [] := List.isEmpty_iff.1 ht
    simp [FinDist.Charges, he] at hp

/-- **Iterated scalar expectations over independent finite distributions commute.**

* `K`, `α`, `β`: the scalars and points of the two distributions
* `[Field K]`: the scalars
* `d`, `e`: the finite distributions
* `F`: the integrand on pairs

The result is `E_d E_e F = E_e E_d F`. -/
theorem parSG_expect_comm {K α β : Type} [Field K] (d : FinDist K α) (e : FinDist K β)
    (F : α → β → K) :
    (d.expect fun a => e.expect fun b => F a b) = e.expect fun b => d.expect fun a => F a b := by
  obtain ⟨l⟩ := d
  obtain ⟨m⟩ := e
  simp only [FinDist.expect, smul_eq_mul]
  induction l with
  | nil => simp
  | cons p l ih =>
    simp only [List.map_cons, List.sum_cons, ih, mul_add, List.sum_map_add]
    congr 1
    rw [← List.sum_map_mul_left]
    refine congrArg List.sum (List.map_congr_left fun q _ => ?_)
    ring

/-- **Scalar expectations determine the finite measure denoted by a finite distribution.**

* `K`, `α`: the scalars and points
* `[Field K]`: the scalars
* `d`, `e`: the two finite distributions
* `h`: equality of all scalar expectations

The result is `d.toFinsupp = e.toFinsupp`. -/
theorem parSG_toFinsupp_eq_of_expect_eq {K α : Type} [Field K] {d e : FinDist K α}
    (h : ∀ f : α → K, d.expect f = e.expect f) : d.toFinsupp = e.toFinsupp := by
  classical
  ext a
  rw [FinDist.toFinsupp_apply, FinDist.toFinsupp_apply, FinDist.weight_eq_expect,
    FinDist.weight_eq_expect]
  exact h _

/-- **Terminality makes an optional draw law empty when every fixed draw is charged.**

* `S`: the signature
* `X`, `K`, `D`: the states, scalars and waiting laws
* `[Field K]`: the scalars
* `G`: the game form
* `z`: the terminal source state
* `o`: the optional fixed first draw
* `ht`: `z` is terminal
* `ho`: every draw in `o` is charged by `G.pre z`

The result is that `parSGPrOpt G z o` has no entries. -/
theorem parSG_opt_empty_of_terminal_charges {z : X} {o : Option (S.E × X)}
    (ht : G.isTerminal z = true) (ho : ∀ p, o = some p → (G.pre z).Charges p) :
    (parSGPrOpt G z o).entries.isEmpty = true := by
  cases o with
  | none => exact ht
  | some p =>
    have hp := ho p rfl
    have he : (G.pre z).entries = [] := List.isEmpty_iff.1 ht
    simp [FinDist.Charges, he] at hp

end DrawPaths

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

omit [IsStrictOrderedRing K] [WaitWF D] in
/-- **One-step recursion of the product path law projected to both component histories.**

* `S₁`, `S₂`: the signatures
* `X₁`, `X₂`, `K`, `D`: the states, scalars and waiting laws
* `[Field K]`, `[LinearOrder K]`: the ordered scalars
* `[DecidableEq X₁]`, `[DecidableEq X₂]`: decidable state equality
* `[NoWait D]`: `D` has a law of no wait
* `G₁`, `G₂`, `μ`, `κ`, `fixed`, `t₁`, `τ₁`, `t₂`, `τ₂`: the data of the race product
* `σ`: a state policy of the product
* `n`: the remaining path-law fuel
* `x`: the product start state

The result prefixes the optional projection of the first move to each projected remaining path. -/
theorem parSG_pathLaw_map_projPair_succ
    (σ : StatePolicy (GameSig.par S₁ S₂ κ) (ParState S₁ S₂ X₁ X₂) K)
    (n : ℕ) (x : ParState S₁ S₂ X₁ X₂) :
    ((G₁.parA G₂ μ κ fixed t₁ τ₁ t₂ τ₂).pathLaw σ (n + 1) x).map parHistPair =
      if (G₁.parA G₂ μ κ fixed t₁ τ₁ t₂ τ₂).isTerminal x then FinDist.pure ([], [])
      else ((G₁.parA G₂ μ κ fixed t₁ τ₁ t₂ τ₂).moveLaw σ x).bind fun m =>
        ((G₁.parA G₂ μ κ fixed t₁ τ₁ t₂ τ₂).pathLaw σ n m.dst).map parHistPair |>.map fun h =>
          ((parMove₁ m).toList ++ h.1, (parMove₂ m).toList ++ h.2) := by
  rw [EventGameForm.pathLaw]
  split_ifs with ht
  · simp [FinDist.pure, FinDist.map, parHistPair, parHist₁, parHist₂]
  · simp [FinDist.map, FinDist.bind, List.map_flatMap, List.map_map, Function.comp_def,
      parHistPair_cons]

omit [IsStrictOrderedRing K] [WaitWF D] in
/-- **Under the path invariant, a terminal product state has both tracked components terminal.**

* `S₁`, `S₂`: the signatures
* `X₁`, `X₂`, `K`, `D`: the states, scalars and waiting laws
* `[Field K]`, `[LinearOrder K]`: the ordered scalars
* `[DecidableEq X₁]`, `[DecidableEq X₂]`: decidable state equality
* `[NoWait D]`: `D` has a law of no wait
* `G₁`, `G₂`, `μ`, `κ`, `fixed`, `t₁`, `τ₁`, `t₂`, `τ₂`: the data of the race product
* `x`: the product state
* `hI`: the path invariant at `x`
* `ht`: the product state is terminal

The result is terminality of `parHistSrc₁ x` and of component 2's displayed state. -/
theorem parPathInv_terminal {x : ParState S₁ S₂ X₁ X₂} (hI : parPathInv G₁ G₂ t₁ x)
    (ht : (G₁.parA G₂ μ κ fixed t₁ τ₁ t₂ τ₂).isTerminal x = true) :
    G₁.isTerminal (parHistSrc₁ x) = true ∧ G₂.isTerminal x.2.1 = true := by
  have h := parPathInv_pre_isEmpty (G₁ := G₁) (G₂ := G₂) (t₁ := t₁) (τ₁ := τ₁) (τ₂ := τ₂) x hI
  unfold EventGameForm.isTerminal at ht ⊢
  change (EventGameForm.parPre G₁ G₂ t₁ τ₁ τ₂ x).entries.isEmpty = true at ht
  rw [h] at ht
  simpa only [Bool.and_eq_true, EventGameForm.isTerminal] using ht

omit [IsStrictOrderedRing K] [DecidableEq X₁] [DecidableEq X₂] [NoWait D] [WaitWF D] in
/-- **Component 1's stored pending draw is charged under the path invariant.**

* `S₁`, `S₂`: the signatures
* `X₁`, `X₂`, `K`, `D`: the states, scalars and waiting laws
* `[Field K]`, `[LinearOrder K]`: the ordered scalars
* `G₁`, `G₂`, `t₁`: the component forms and component 1's time
* `x`: the product state
* `hI`: the path invariant at `x`
* `p`: a component-1 draw
* `hp`: `parPending₁ x = some p`

The result is that `G₁.pre (parHistSrc₁ x)` charges `p`. -/
theorem parPathInv_pending₁ {x : ParState S₁ S₂ X₁ X₂} (hI : parPathInv G₁ G₂ t₁ x)
    {p : S₁.E × X₁} (hp : parPending₁ x = some p) :
    (G₁.pre (parHistSrc₁ x)).Charges p := by
  obtain ⟨a, b, φ⟩ := x
  cases φ <;> simp_all [parPending₁, parPathInv, parHistSrc₁]

omit [IsStrictOrderedRing K] [DecidableEq X₁] [DecidableEq X₂] [NoWait D] [WaitWF D] in
/-- **Component 2's stored pending draw is charged under the path invariant.**

* `S₁`, `S₂`: the signatures
* `X₁`, `X₂`, `K`, `D`: the states, scalars and waiting laws
* `[Field K]`, `[LinearOrder K]`: the ordered scalars
* `G₁`, `G₂`, `t₁`: the component forms and component 1's time
* `x`: the product state
* `hI`: the path invariant at `x`
* `p`: a component-2 draw
* `hp`: `parPending₂ x = some p`

The result is that `G₂.pre x.2.1` charges `p`. -/
theorem parPathInv_pending₂ {x : ParState S₁ S₂ X₁ X₂} (hI : parPathInv G₁ G₂ t₁ x)
    {p : S₂.E × X₂} (hp : parPending₂ x = some p) :
    (G₂.pre x.2.1).Charges p := by
  obtain ⟨a, b, φ⟩ := x
  cases φ <;> simp_all [parPending₂, parPathInv]

omit [IsStrictOrderedRing K] [WaitWF D] in
/-- **The terminal base case of the projected joint path-law product.**

* `S₁`, `S₂`: the signatures
* `X₁`, `X₂`, `K`, `D`: the states, scalars and waiting laws
* `[Field K]`, `[LinearOrder K]`: the ordered scalars
* `[DecidableEq X₁]`, `[DecidableEq X₂]`: decidable state equality
* `[NoWait D]`: `D` has a law of no wait
* `G₁`, `G₂`, `μ`, `κ`, `fixed`, `t₁`, `τ₁`, `t₂`, `τ₂`: the data of the race product
* `σ`, `σ₁`, `σ₂`: state policies of the product and its components
* `x`: the product start state
* `hI`: the path invariant at `x`
* `ht`: the product state is terminal

The result is equality of the paired projected path law with the product of component path laws. -/
theorem parSG_pathLawFrom_map_projPair_of_terminal
    (σ : StatePolicy (GameSig.par S₁ S₂ κ) (ParState S₁ S₂ X₁ X₂) K)
    (σ₁ : StatePolicy S₁ X₁ K) (σ₂ : StatePolicy S₂ X₂ K)
    {x : ParState S₁ S₂ X₁ X₂} (hI : parPathInv G₁ G₂ t₁ x)
    (ht : (G₁.parA G₂ μ κ fixed t₁ τ₁ t₂ τ₂).isTerminal x = true) :
    ((G₁.parA G₂ μ κ fixed t₁ τ₁ t₂ τ₂).pathLawFrom σ x).map parHistPair =
      (parSGPathOptionFrom G₁ σ₁ (parHistSrc₁ x) (parPending₁ x)).prod
        (parSGPathOptionFrom G₂ σ₂ x.2.1 (parPending₂ x)) := by
  obtain ⟨ht₁, ht₂⟩ := parPathInv_terminal (G₁ := G₁) (G₂ := G₂) (μ := μ) (κ := κ)
    (fixed := fixed) (t₁ := t₁) (τ₁ := τ₁) (t₂ := t₂) (τ₂ := τ₂) hI ht
  have hp : ∀ n, (G₁.parA G₂ μ κ fixed t₁ τ₁ t₂ τ₂).pathLaw σ n x = FinDist.pure [] := by
    intro n
    cases n <;> simp [EventGameForm.pathLaw, ht]
  have hp₁ : parSGPathOptionFrom G₁ σ₁ (parHistSrc₁ x) (parPending₁ x) = FinDist.pure [] :=
    parSG_pathOptionFrom_of_terminal G₁ (σ := σ₁) ht₁ fun p hp =>
      parPathInv_pending₁ (G₁ := G₁) (G₂ := G₂) (t₁ := t₁) hI hp
  have hp₂ : parSGPathOptionFrom G₂ σ₂ x.2.1 (parPending₂ x) = FinDist.pure [] :=
    parSG_pathOptionFrom_of_terminal G₂ (σ := σ₂) ht₂ fun p hp =>
      parPathInv_pending₂ (G₁ := G₁) (G₂ := G₂) (t₁ := t₁) hI hp
  simp only [EventGameForm.pathLawFrom, hp, hp₁, hp₂]
  simp [FinDist.prod, FinDist.bind, FinDist.map, FinDist.pure, parHistPair, parHist₁, parHist₂]

/-- **The independent component-path frontier represented by a product state.**

* `S₁`, `S₂`: the signatures
* `X₁`, `X₂`, `K`, `D`: the states, scalars and waiting laws
* `[Field K]`: the scalars
* `G₁`, `G₂`: the component forms
* `σ₁`, `σ₂`: the component state policies
* `x`: the product state

The result is the product of the two pending-draw path frontiers. -/
def parSGFrontier (σ₁ : StatePolicy S₁ X₁ K) (σ₂ : StatePolicy S₂ X₂ K)
    (x : ParState S₁ S₂ X₁ X₂) : FinDist K (List (Move S₁ X₁) × List (Move S₂ X₂)) :=
  (parSGPathOptionFrom G₁ σ₁ (parHistSrc₁ x) (parPending₁ x)).prod
    (parSGPathOptionFrom G₂ σ₂ x.2.1 (parPending₂ x))

omit [LinearOrder K] [IsStrictOrderedRing K] [DecidableEq X₁] [DecidableEq X₂] [NoWait D]
  [WaitWF D] in
/-- **Expectation over the independent component-path frontier.**

* `S₁`, `S₂`: the signatures
* `X₁`, `X₂`, `K`, `D`: the states, scalars and waiting laws
* `[Field K]`: the scalars
* `G₁`, `G₂`: the component forms
* `σ₁`, `σ₂`: the component state policies
* `x`: the product state
* `f`: the integrand on pairs of component histories

The result is an iterated expectation over the two component path frontiers. -/
theorem parSGFrontier_expect (σ₁ : StatePolicy S₁ X₁ K) (σ₂ : StatePolicy S₂ X₂ K)
    (x : ParState S₁ S₂ X₁ X₂)
    (f : List (Move S₁ X₁) × List (Move S₂ X₂) → K) :
    (parSGFrontier G₁ G₂ σ₁ σ₂ x).expect f =
      (parSGPathOptionFrom G₁ σ₁ (parHistSrc₁ x) (parPending₁ x)).expect fun h₁ =>
        (parSGPathOptionFrom G₂ σ₂ x.2.1 (parPending₂ x)).expect fun h₂ => f (h₁, h₂) := by
  simp [parSGFrontier, FinDist.prod, FinDist.expect_bind, FinDist.expect_map]

/-- **The complete-path frontier step in phase `in₁`.**

* `S₁`, `S₂`: the signatures
* `X₁`, `X₂`, `K`, `D`: the states, scalars and waiting laws
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the ordered scalars
* `[DecidableEq X₁]`, `[DecidableEq X₂]`: decidable state equality
* `[NoWait D]`, `[WaitWF D]`: the no-wait law and well-formed waiting laws
* `G₁`, `G₂`, `μ`, `κ`, `fixed`, `t₁`, `τ₁`, `t₂`, `τ₂`: the data of the race product
* `hG₁`: component 1 is well formed
* `σP`, `σ₁`, `σ₂`: state policies of the product and its components
* `hσ₁`: `σ₁` is a policy at the draws of `G₁`
* `hpol₁`: the product policy plays `σ₁` at component-1 events
* `a`, `b`: the component states
* `q`: component 2's optional stored draw
* `hnt`: the product state is not terminal
* `f`: the integrand on pairs of component histories

The result is the one-step expectation recurrence for the independent path frontier. -/
theorem parSGFrontier_step_in₁ (hG₁ : G₁.WF)
    {σP : StatePolicy (GameSig.par S₁ S₂ κ) (ParState S₁ S₂ X₁ X₂) K}
    {σ₁ : StatePolicy S₁ X₁ K} {σ₂ : StatePolicy S₂ X₂ K}
    (hσ₁ : σ₁.IsPolicyAtDraws G₁)
    (hpol₁ : ∀ e y, σP (Sum.inl e) y = (σ₁ e y.1).map Sum.inl)
    (a : X₁) (b : X₂) (q : Option (S₂.E × X₂))
    (hnt : (G₁.parA G₂ μ κ fixed t₁ τ₁ t₂ τ₂).isTerminal (a, b, .in₁ q) = false)
    (f : List (Move S₁ X₁) × List (Move S₂ X₂) → K) :
    (parSGFrontier G₁ G₂ σ₁ σ₂ (a, b, .in₁ q)).expect f =
      ((G₁.parA G₂ μ κ fixed t₁ τ₁ t₂ τ₂).moveLaw σP (a, b, .in₁ q)).expect fun m =>
        (parSGFrontier G₁ G₂ σ₁ σ₂ m.dst).expect fun h =>
          f ((parMove₁ m).toList ++ h.1, (parMove₂ m).toList ++ h.2) := by
  have ht₁ : G₁.isTerminal a = false := by
    change (EventGameForm.parPre G₁ G₂ t₁ τ₁ τ₂ (a, b, .in₁ q)).entries.isEmpty = false at hnt
    simpa [EventGameForm.isTerminal, EventGameForm.parPre, FinDist.map] using hnt
  obtain ⟨m, hm, hs⟩ := G₁.exists_move hG₁ hσ₁ ht₁
  have hlt := hG₁.rank_lt m hm
  rw [hs] at hlt
  obtain ⟨k, hk⟩ : ∃ k, G₁.rank a = k + 1 := ⟨G₁.rank a - 1, by omega⟩
  rw [parSGFrontier_expect]
  simp only [parPending₁, parPending₂, parHistSrc₁, parSGPathOptionFrom]
  rw [EventGameForm.pathLawFrom, hk, EventGameForm.pathLaw, ht₁]
  simp only [Bool.false_eq_true, ↓reduceIte, FinDist.expect_bind, FinDist.expect_map]
  rw [parSG_pr_moveLaw_in₁ G₁ G₂ μ κ fixed t₁ τ₁ t₂ τ₂ σP σ₁ hpol₁ a b q]
  refine FinDist.expect_congr _ _ _ fun ⟨m, w⟩ hm h0 => ?_
  have hc : (G₁.moveLaw σ₁ a).Charges m := ⟨w, hm, h0⟩
  obtain ⟨hsrc, hmv, -⟩ := G₁.moveLaw_charges hσ₁.onMenu hc
  have hlt := hG₁.rank_lt m hmv
  rw [hsrc, hk] at hlt
  have hbound : G₁.rank m.dst ≤ k := by omega
  have hfuel (F : List (Move S₁ X₁) → K) :
      (G₁.pathLaw σ₁ k m.dst).expect F = (G₁.pathLawFrom σ₁ m.dst).expect F := by
    rw [← FinDist.expect_toFinsupp, ← FinDist.expect_toFinsupp,
      parSG_pathLaw_toFinsupp_of_rank_le G₁ hG₁ hσ₁ k m.dst hbound]
  rw [← hsrc]
  cases hwp : G₁.wp m.e m.y <;> cases q <;>
    simp [parSGPrIn₁, ParPhase.after₁, parSGFrontier_expect, parPending₁, parPending₂,
      parHistSrc₁, parMove₁, parMove₂, parSGPathOptionFrom, hwp] at * <;>
    apply hfuel

/-- **The complete-path frontier step in phase `in₂`.**

* `S₁`, `S₂`: the signatures
* `X₁`, `X₂`, `K`, `D`: the states, scalars and waiting laws
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the ordered scalars
* `[DecidableEq X₁]`, `[DecidableEq X₂]`: decidable state equality
* `[NoWait D]`, `[WaitWF D]`: the no-wait law and well-formed waiting laws
* `G₁`, `G₂`, `μ`, `κ`, `fixed`, `t₁`, `τ₁`, `t₂`, `τ₂`: the data of the race product
* `hmatch`: every owner of a draw of component 2 is matched back to itself
* `hG₂`: component 2 is well formed
* `σP`, `σ₁`, `σ₂`: state policies of the product and its components
* `hσ₂`: `σ₂` is a policy at the draws of `G₂`
* `hpol₂`: the product policy plays `σ₂` at matched component-2 events
* `a`, `b`: the component states
* `q`: component 1's optional stored draw
* `hnt`: the product state is not terminal
* `f`: the integrand on pairs of component histories

The result is the one-step expectation recurrence for the independent path frontier. -/
theorem parSGFrontier_step_in₂ (hmatch : EventGameForm.ParMatched G₂ μ κ) (hG₂ : G₂.WF)
    {σP : StatePolicy (GameSig.par S₁ S₂ κ) (ParState S₁ S₂ X₁ X₂) K}
    {σ₁ : StatePolicy S₁ X₁ K} {σ₂ : StatePolicy S₂ X₂ K}
    (hσ₂ : σ₂.IsPolicyAtDraws G₂)
    (hpol₂ : ∀ e y, μ (κ (S₂.owner e)) = S₂.owner e →
      σP (Sum.inr e) y = (σ₂ e y.2.1).map Sum.inr)
    (a : X₁) (b : X₂) (q : Option (S₁.E × X₁))
    (hnt : (G₁.parA G₂ μ κ fixed t₁ τ₁ t₂ τ₂).isTerminal (a, b, .in₂ q) = false)
    (f : List (Move S₁ X₁) × List (Move S₂ X₂) → K) :
    (parSGFrontier G₁ G₂ σ₁ σ₂ (a, b, .in₂ q)).expect f =
      ((G₁.parA G₂ μ κ fixed t₁ τ₁ t₂ τ₂).moveLaw σP (a, b, .in₂ q)).expect fun m =>
        (parSGFrontier G₁ G₂ σ₁ σ₂ m.dst).expect fun h =>
          f ((parMove₁ m).toList ++ h.1, (parMove₂ m).toList ++ h.2) := by
  have ht₂ : G₂.isTerminal b = false := by
    change (EventGameForm.parPre G₁ G₂ t₁ τ₁ τ₂ (a, b, .in₂ q)).entries.isEmpty = false at hnt
    simpa [EventGameForm.isTerminal, EventGameForm.parPre, FinDist.map] using hnt
  obtain ⟨m, hm, hs⟩ := G₂.exists_move hG₂ hσ₂ ht₂
  have hlt := hG₂.rank_lt m hm
  rw [hs] at hlt
  obtain ⟨k, hk⟩ : ∃ k, G₂.rank b = k + 1 := ⟨G₂.rank b - 1, by omega⟩
  rw [parSGFrontier_expect]
  simp only [parPending₁, parPending₂, parHistSrc₁, parSGPathOptionFrom]
  rw [parSG_expect_comm, EventGameForm.pathLawFrom, hk, EventGameForm.pathLaw, ht₂]
  simp only [Bool.false_eq_true, ↓reduceIte, FinDist.expect_bind, FinDist.expect_map]
  rw [parSG_pr_moveLaw_in₂ G₁ G₂ μ κ fixed t₁ τ₁ t₂ τ₂ hmatch σP σ₂ hpol₂ a b q]
  refine FinDist.expect_congr _ _ _ fun ⟨m, w⟩ hm h0 => ?_
  have hc : (G₂.moveLaw σ₂ b).Charges m := ⟨w, hm, h0⟩
  obtain ⟨hsrc, hmv, -⟩ := G₂.moveLaw_charges hσ₂.onMenu hc
  have hlt := hG₂.rank_lt m hmv
  rw [hsrc, hk] at hlt
  have hbound : G₂.rank m.dst ≤ k := by omega
  have hfuel (F : List (Move S₂ X₂) → K) :
      (G₂.pathLaw σ₂ k m.dst).expect F = (G₂.pathLawFrom σ₂ m.dst).expect F := by
    rw [← FinDist.expect_toFinsupp, ← FinDist.expect_toFinsupp,
      parSG_pathLaw_toFinsupp_of_rank_le G₂ hG₂ hσ₂ k m.dst hbound]
  rw [← hsrc, parSG_expect_comm]
  cases hwp : G₂.wp m.e m.y <;> cases q <;>
    simp [parSGPrIn₂, ParPhase.after₂, parSGFrontier_expect, parPending₁, parPending₂,
      parHistSrc₁, parMove₁, parMove₂, parSGPathOptionFrom, hwp] at * <;>
    simp only [hfuel]

/-- **The complete-path frontier step in phase `joint₁`.**

* `S₁`, `S₂`: the signatures
* `X₁`, `X₂`, `K`, `D`: the states, scalars and waiting laws
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the ordered scalars
* `[DecidableEq X₁]`, `[DecidableEq X₂]`: decidable state equality
* `[NoWait D]`, `[WaitWF D]`: the no-wait law and well-formed waiting laws
* `G₁`, `G₂`, `μ`, `κ`, `fixed`, `t₁`, `τ₁`, `t₂`, `τ₂`: the data of the race product
* `hG₁`: component 1 is well formed
* `σP`, `σ₁`, `σ₂`: state policies of the product and its components
* `hσ₁`: `σ₁` is a policy at the draws of `G₁`
* `hpol₁`: the product policy plays `σ₁` at component-1 events
* `a`, `b`, `old`: component 1's current and pre-joint states, and component 2's state
* `p`: component 2's stored draw
* `hI`: the path invariant at the source
* `hnt`: the product state is not terminal
* `f`: the integrand on pairs of component histories

The result is the one-step expectation recurrence for the independent path frontier. -/
theorem parSGFrontier_step_joint₁ (hG₁ : G₁.WF)
    {σP : StatePolicy (GameSig.par S₁ S₂ κ) (ParState S₁ S₂ X₁ X₂) K}
    {σ₁ : StatePolicy S₁ X₁ K} {σ₂ : StatePolicy S₂ X₂ K}
    (hσ₁ : σ₁.IsPolicyAtDraws G₁)
    (hpol₁ : ∀ e y, σP (Sum.inl e) y = (σ₁ e y.1).map Sum.inl)
    (a : X₁) (b : X₂) (old : X₁) (p : S₂.E × X₂)
    (hI : parPathInv G₁ G₂ t₁ (a, b, .joint₁ old p))
    (hnt : (G₁.parA G₂ μ κ fixed t₁ τ₁ t₂ τ₂).isTerminal (a, b, .joint₁ old p) = false)
    (f : List (Move S₁ X₁) × List (Move S₂ X₂) → K) :
    (parSGFrontier G₁ G₂ σ₁ σ₂ (a, b, .joint₁ old p)).expect f =
      ((G₁.parA G₂ μ κ fixed t₁ τ₁ t₂ τ₂).moveLaw σP (a, b, .joint₁ old p)).expect fun m =>
        (parSGFrontier G₁ G₂ σ₁ σ₂ m.dst).expect fun h =>
          f ((parMove₁ m).toList ++ h.1, (parMove₂ m).toList ++ h.2) := by
  have ht₁ : G₁.isTerminal a = false := by
    change (EventGameForm.parPre G₁ G₂ t₁ τ₁ τ₂ (a, b, .joint₁ old p)).entries.isEmpty = false at hnt
    have hg : (G₂.pre b).Charges p ∧ t₁ old ≤ t₁ a := hI.2
    simp [EventGameForm.isTerminal, EventGameForm.parPre, FinDist.map, hg] at hnt ⊢
    exact hnt
  obtain ⟨m, hm, hs⟩ := G₁.exists_move hG₁ hσ₁ ht₁
  have hlt := hG₁.rank_lt m hm
  rw [hs] at hlt
  obtain ⟨k, hk⟩ : ∃ k, G₁.rank a = k + 1 := ⟨G₁.rank a - 1, by omega⟩
  rw [parSGFrontier_expect]
  simp only [parPending₁, parPending₂, parHistSrc₁, parSGPathOptionFrom]
  rw [EventGameForm.pathLawFrom, hk, EventGameForm.pathLaw, ht₁]
  simp only [Bool.false_eq_true, ↓reduceIte, FinDist.expect_bind, FinDist.expect_map]
  rw [parSG_pr_moveLaw_joint₁ G₁ G₂ μ κ fixed t₁ τ₁ t₂ τ₂ σP σ₁ hpol₁ a b old p hI.2]
  refine FinDist.expect_congr _ _ _ fun ⟨m, w⟩ hm h0 => ?_
  have hc : (G₁.moveLaw σ₁ a).Charges m := ⟨w, hm, h0⟩
  obtain ⟨hsrc, hmv, -⟩ := G₁.moveLaw_charges hσ₁.onMenu hc
  have hlt := hG₁.rank_lt m hmv
  rw [hsrc, hk] at hlt
  have hbound : G₁.rank m.dst ≤ k := by omega
  have hfuel (F : List (Move S₁ X₁) → K) :
      (G₁.pathLaw σ₁ k m.dst).expect F = (G₁.pathLawFrom σ₁ m.dst).expect F := by
    rw [← FinDist.expect_toFinsupp, ← FinDist.expect_toFinsupp,
      parSG_pathLaw_toFinsupp_of_rank_le G₁ hG₁ hσ₁ k m.dst hbound]
  rw [← hsrc]
  cases hwp : G₁.wp m.e m.y <;>
    simp [parSGPrJ₁, parSGFrontier_expect, parPending₁, parPending₂, parHistSrc₁,
      parMove₁, parMove₂, parSGPathOptionFrom, hwp] at * <;>
    apply hfuel

/-- **The complete-path frontier step in phase `joint₂`.**

* `S₁`, `S₂`: the signatures
* `X₁`, `X₂`, `K`, `D`: the states, scalars and waiting laws
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the ordered scalars
* `[DecidableEq X₁]`, `[DecidableEq X₂]`: decidable state equality
* `[NoWait D]`, `[WaitWF D]`: the no-wait law and well-formed waiting laws
* `G₁`, `G₂`, `μ`, `κ`, `fixed`, `t₁`, `τ₁`, `t₂`, `τ₂`: the data of the race product
* `hmatch`: every owner of a draw of component 2 is matched back to itself
* `hG₂`: component 2 is well formed
* `σP`, `σ₁`, `σ₂`: state policies of the product and its components
* `hσ₂`: `σ₂` is a policy at the draws of `G₂`
* `hpol₂`: the product policy plays `σ₂` at matched component-2 events
* `old`, `new`: component 1's pre-joint and landing states
* `b`: component 2's state
* `hI`: the path invariant at the source
* `hnt`: the product state is not terminal
* `f`: the integrand on pairs of component histories

The result is the one-step expectation recurrence for the independent path frontier. -/
theorem parSGFrontier_step_joint₂ (hmatch : EventGameForm.ParMatched G₂ μ κ) (hG₂ : G₂.WF)
    {σP : StatePolicy (GameSig.par S₁ S₂ κ) (ParState S₁ S₂ X₁ X₂) K}
    {σ₁ : StatePolicy S₁ X₁ K} {σ₂ : StatePolicy S₂ X₂ K}
    (hσ₂ : σ₂.IsPolicyAtDraws G₂)
    (hpol₂ : ∀ e y, μ (κ (S₂.owner e)) = S₂.owner e →
      σP (Sum.inr e) y = (σ₂ e y.2.1).map Sum.inr)
    (old new : X₁) (b : X₂) (hI : parPathInv G₁ G₂ t₁ (old, b, .joint₂ new))
    (hnt : (G₁.parA G₂ μ κ fixed t₁ τ₁ t₂ τ₂).isTerminal (old, b, .joint₂ new) = false)
    (f : List (Move S₁ X₁) × List (Move S₂ X₂) → K) :
    (parSGFrontier G₁ G₂ σ₁ σ₂ (old, b, .joint₂ new)).expect f =
      ((G₁.parA G₂ μ κ fixed t₁ τ₁ t₂ τ₂).moveLaw σP (old, b, .joint₂ new)).expect fun m =>
        (parSGFrontier G₁ G₂ σ₁ σ₂ m.dst).expect fun h =>
          f ((parMove₁ m).toList ++ h.1, (parMove₂ m).toList ++ h.2) := by
  have ht₂ : G₂.isTerminal b = false := by
    change (EventGameForm.parPre G₁ G₂ t₁ τ₁ τ₂ (old, b, .joint₂ new)).entries.isEmpty = false at hnt
    simp only [EventGameForm.parPre] at hnt
    split_ifs at hnt with hg
    · simpa [EventGameForm.isTerminal, FinDist.map] using hnt
    · simp [FinDist.zero] at hnt
  obtain ⟨m, hm, hs⟩ := G₂.exists_move hG₂ hσ₂ ht₂
  have hlt := hG₂.rank_lt m hm
  rw [hs] at hlt
  obtain ⟨k, hk⟩ : ∃ k, G₂.rank b = k + 1 := ⟨G₂.rank b - 1, by omega⟩
  rw [parSGFrontier_expect]
  simp only [parPending₁, parPending₂, parHistSrc₁, parSGPathOptionFrom]
  rw [parSG_expect_comm, EventGameForm.pathLawFrom, hk, EventGameForm.pathLaw, ht₂]
  simp only [Bool.false_eq_true, ↓reduceIte, FinDist.expect_bind, FinDist.expect_map]
  rw [parSG_pr_moveLaw_joint₂ G₁ G₂ μ κ fixed t₁ τ₁ t₂ τ₂ hmatch σP σ₂ hpol₂ old b new hI.2]
  refine FinDist.expect_congr _ _ _ fun ⟨m, w⟩ hm h0 => ?_
  have hc : (G₂.moveLaw σ₂ b).Charges m := ⟨w, hm, h0⟩
  obtain ⟨hsrc, hmv, -⟩ := G₂.moveLaw_charges hσ₂.onMenu hc
  have hlt := hG₂.rank_lt m hmv
  rw [hsrc, hk] at hlt
  have hbound : G₂.rank m.dst ≤ k := by omega
  have hfuel (F : List (Move S₂ X₂) → K) :
      (G₂.pathLaw σ₂ k m.dst).expect F = (G₂.pathLawFrom σ₂ m.dst).expect F := by
    rw [← FinDist.expect_toFinsupp, ← FinDist.expect_toFinsupp,
      parSG_pathLaw_toFinsupp_of_rank_le G₂ hG₂ hσ₂ k m.dst hbound]
  rw [← hsrc, parSG_expect_comm]
  cases hwp : G₂.wp m.e m.y <;>
    simp [parSGPrJ₂, parSGFrontier_expect, parPending₁, parPending₂, parHistSrc₁,
      parMove₁, parMove₂, parSGPathOptionFrom, hwp] at * <;>
    simp only [hfuel]

/-- **The complete-path frontier step in phase `jointMid`.**

* `S₁`, `S₂`: the signatures
* `X₁`, `X₂`, `K`, `D`: the states, scalars and waiting laws
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the ordered scalars
* `[DecidableEq X₁]`, `[DecidableEq X₂]`: decidable state equality
* `[NoWait D]`, `[WaitWF D]`: the no-wait law and well-formed waiting laws
* `G₁`, `G₂`, `μ`, `κ`, `fixed`, `t₁`, `τ₁`, `t₂`, `τ₂`: the data of the race product
* `hmatch`: every owner of a draw of component 2 is matched back to itself
* `hG₂`: component 2 is well formed
* `σP`, `σ₁`, `σ₂`: state policies of the product and its components
* `hσ₂`: `σ₂` is a policy at the draws of `G₂`
* `hpol₂`: the product policy plays `σ₂` at matched component-2 events
* `old`, `new`: component 1's pre-joint and landing states
* `b`: component 2's state
* `p`: component 2's fixed draw
* `hI`: the path invariant at the source
* `f`: the integrand on pairs of component histories

The result is the one-step expectation recurrence for the independent path frontier. -/
theorem parSGFrontier_step_jointMid (hmatch : EventGameForm.ParMatched G₂ μ κ) (hG₂ : G₂.WF)
    {σP : StatePolicy (GameSig.par S₁ S₂ κ) (ParState S₁ S₂ X₁ X₂) K}
    {σ₁ : StatePolicy S₁ X₁ K} {σ₂ : StatePolicy S₂ X₂ K}
    (hσ₂ : σ₂.IsPolicyAtDraws G₂)
    (hpol₂ : ∀ e y, μ (κ (S₂.owner e)) = S₂.owner e →
      σP (Sum.inr e) y = (σ₂ e y.2.1).map Sum.inr)
    (old new : X₁) (b : X₂) (p : S₂.E × X₂)
    (hI : parPathInv G₁ G₂ t₁ (old, b, .jointMid new p))
    (f : List (Move S₁ X₁) × List (Move S₂ X₂) → K) :
    (parSGFrontier G₁ G₂ σ₁ σ₂ (old, b, .jointMid new p)).expect f =
      ((G₁.parA G₂ μ κ fixed t₁ τ₁ t₂ τ₂).moveLaw σP (old, b, .jointMid new p)).expect fun m =>
        (parSGFrontier G₁ G₂ σ₁ σ₂ m.dst).expect fun h =>
          f ((parMove₁ m).toList ++ h.1, (parMove₂ m).toList ++ h.2) := by
  rw [parSGFrontier_expect]
  simp only [parPending₁, parPending₂, parHistSrc₁, parSGPathOptionFrom]
  rw [parSG_expect_comm]
  simp only [parSGPathDraw, FinDist.expect_bind, FinDist.expect_map]
  rw [parSG_pr_moveLaw_jointMid G₁ G₂ μ κ fixed t₁ τ₁ t₂ τ₂ hmatch σP σ₂ hpol₂ old b new p hI]
  refine FinDist.expect_congr _ _ _ fun ⟨m, w⟩ hm h0 => ?_
  have hc : (parSGDrawLaw G₂ σ₂ b p).Charges m := ⟨w, hm, h0⟩
  obtain ⟨hsrc, -, -, hmv, -⟩ := parSG_drawLaw_charges G₂ hσ₂.onMenu hI.1 hc
  have hlt := hG₂.rank_lt m hmv
  rw [hsrc] at hlt
  have hbound : G₂.rank m.dst ≤ G₂.rank b - 1 := by omega
  have hfuel (F : List (Move S₂ X₂) → K) :
      (G₂.pathLaw σ₂ (G₂.rank b - 1) m.dst).expect F =
        (G₂.pathLawFrom σ₂ m.dst).expect F := by
    rw [← FinDist.expect_toFinsupp, ← FinDist.expect_toFinsupp,
      parSG_pathLaw_toFinsupp_of_rank_le G₂ hG₂ hσ₂ (G₂.rank b - 1) m.dst hbound]
  rw [parSG_expect_comm]
  cases hwp : G₂.wp m.e m.y <;>
    simp [parSGPrJ₂, parSGFrontier_expect, parPending₁, parPending₂, parHistSrc₁,
      parMove₁, parMove₂, parSGPathOptionFrom, hwp] at * <;>
    simp only [hfuel] <;> rw [← hsrc]

local notation "𝒫" => EventGameForm.parA G₁ G₂ μ κ fixed t₁ τ₁ t₂ τ₂

/-- **The race-frontier step when both component draw laws are nonempty.**

* `S₁`, `S₂`: the signatures
* `X₁`, `X₂`, `K`, `D`: the states, scalars and waiting laws
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the ordered scalars
* `[DecidableEq X₁]`, `[DecidableEq X₂]`: decidable state equality
* `[NoWait D]`, `[WaitWF D]`: the no-wait law and well-formed waiting laws
* `G₁`, `G₂`, `μ`, `κ`, `fixed`, `t₁`, `τ₁`, `t₂`, `τ₂`: the data of the race product
* `hmatch`: every owner of a component-2 draw is matched back to itself
* `hG₁`, `hG₂`: both component forms are well formed
* `σP`, `σ₁`, `σ₂`: state policies of the product and its components
* `hσ₁`, `hσ₂`: both component policies are policies at the draws
* `hpol₁`, `hpol₂`: the product policy plays the component policies
* `a`, `b`, `φ`: the component states and race phase
* `hφ`: `φ` is `fresh`, `pend₁`, or `pend₂`
* `hsrc`: component 1's tracked state is `a`
* `hd₁`, `hd₂`: the race laws are the optional component draw laws
* `hI`: the path invariant at the source
* `hE₁`, `hE₂`: both race laws are nonempty
* `f`: the integrand on pairs of component histories

The result is the one-step expectation recurrence for the independent path frontier. -/
private theorem parSGFrontier_step_race_both (hmatch : EventGameForm.ParMatched G₂ μ κ)
    (hG₁ : G₁.WF) (hG₂ : G₂.WF)
    {σP : StatePolicy (GameSig.par S₁ S₂ κ) (ParState S₁ S₂ X₁ X₂) K}
    {σ₁ : StatePolicy S₁ X₁ K} {σ₂ : StatePolicy S₂ X₂ K}
    (hσ₁ : σ₁.IsPolicyAtDraws G₁) (hσ₂ : σ₂.IsPolicyAtDraws G₂)
    (hpol₁ : ∀ e y, σP (Sum.inl e) y = (σ₁ e y.1).map Sum.inl)
    (hpol₂ : ∀ e y, μ (κ (S₂.owner e)) = S₂.owner e →
      σP (Sum.inr e) y = (σ₂ e y.2.1).map Sum.inr)
    (a : X₁) (b : X₂) (φ : ParPhase S₁.E X₁ S₂.E X₂)
    (hφ : φ = .fresh ∨ (∃ p, φ = .pend₁ p) ∨ ∃ p, φ = .pend₂ p)
    (hsrc : parHistSrc₁ (a, b, φ) = a)
    (hd₁ : EventGameForm.parLaw₁ G₁ (a, b, φ) =
      parSGPrOpt G₁ a (parPending₁ (a, b, φ)))
    (hd₂ : EventGameForm.parLaw₂ G₂ (a, b, φ) =
      parSGPrOpt G₂ b (parPending₂ (a, b, φ)))
    (hI : parPathInv G₁ G₂ t₁ (a, b, φ))
    (hE₁ : (EventGameForm.parLaw₁ G₁ (a, b, φ)).entries.isEmpty = false)
    (hE₂ : (EventGameForm.parLaw₂ G₂ (a, b, φ)).entries.isEmpty = false)
    (f : List (Move S₁ X₁) × List (Move S₂ X₂) → K) :
    (parSGFrontier G₁ G₂ σ₁ σ₂ (a, b, φ)).expect f = ((𝒫).moveLaw σP (a, b, φ)).expect fun m =>
      (parSGFrontier G₁ G₂ σ₁ σ₂ m.dst).expect fun h =>
        f ((parMove₁ m).toList ++ h.1, (parMove₂ m).toList ++ h.2) := by
  have ht₁ : G₁.isTerminal a = false := by
    cases ht : G₁.isTerminal a with
    | false => rfl
    | true =>
      have he := parSG_opt_empty_of_terminal_charges G₁ ht fun p hp =>
        hsrc ▸ parPathInv_pending₁ (G₁ := G₁) (G₂ := G₂) (t₁ := t₁) hI hp
      rw [hd₁, he] at hE₁
      simp at hE₁
  have ht₂ : G₂.isTerminal b = false := by
    cases ht : G₂.isTerminal b with
    | false => rfl
    | true =>
      have he := parSG_opt_empty_of_terminal_charges G₂ ht fun p hp =>
        parPathInv_pending₂ (G₁ := G₁) (G₂ := G₂) (t₁ := t₁) hI hp
      rw [hd₂, he] at hE₂
      simp at hE₂
  rw [parSGFrontier_expect, hsrc,
    parSG_pathOptionFrom_eq_bind G₁ hG₁ hσ₁ a (parPending₁ (a, b, φ)) ht₁,
    parSG_pathOptionFrom_eq_bind G₂ hG₂ hσ₂ b (parPending₂ (a, b, φ)) ht₂,
    ← hd₁, ← hd₂]
  simp only [FinDist.expect_bind]
  rw [parSG_pr_moveLaw_race G₁ G₂ μ κ fixed t₁ τ₁ t₂ τ₂ hmatch σP σ₁ σ₂ hpol₁ hpol₂ a b φ hφ]
  simp only [hE₁, hE₂, Bool.false_eq_true, ↓reduceIte]
  refine FinDist.expect_congr _ _ _ fun ⟨p, wp⟩ hp h0p => ?_
  rw [parSG_expect_comm]
  refine FinDist.expect_congr _ _ _ fun ⟨q, wq⟩ hq h0q => ?_
  split_ifs with hlt hgt
  · rw [parSGPathDraw]
    simp only [FinDist.expect_bind, FinDist.expect_map]
    refine FinDist.expect_congr _ _ _ fun ⟨m, w⟩ hm hw => ?_
    have hp' : (EventGameForm.parLaw₁ G₁ (a, b, φ)).Charges p := ⟨wp, hp, h0p⟩
    have hc : (parSGDrawLaw G₁ σ₁ a p).Charges m := ⟨w, hm, hw⟩
    obtain ⟨hsm, -, -, hmv, -⟩ :=
      parSG_drawLaw_charges G₁ hσ₁.onMenu (parSG_pr_law₁_charges G₁ hp') hc
    change m.src = a at hsm
    have hlt' := hG₁.rank_lt m hmv
    rw [hsm] at hlt'
    have hbound : G₁.rank m.dst ≤ G₁.rank a - 1 := by omega
    have hfuel (F : List (Move S₁ X₁) → K) :
        (G₁.pathLaw σ₁ (G₁.rank a - 1) m.dst).expect F =
          (G₁.pathLawFrom σ₁ m.dst).expect F := by
      rw [← FinDist.expect_toFinsupp, ← FinDist.expect_toFinsupp,
        parSG_pathLaw_toFinsupp_of_rank_le G₁ hG₁ hσ₁ (G₁.rank a - 1) m.dst hbound]
    cases hwp : G₁.wp m.e m.y <;>
      simp [parSGPrIn₁, ParPhase.after₁, parSGFrontier_expect, parPending₁, parPending₂,
        parHistSrc₁, parMove₁, parMove₂, parSGPathOptionFrom, parSGPathDraw, FinDist.expect_bind, FinDist.expect_map, hwp] at * <;>
      simp only [hfuel] <;> rw [← hsm]
  · rw [parSG_expect_comm, parSGPathDraw]
    simp only [FinDist.expect_bind, FinDist.expect_map]
    refine FinDist.expect_congr _ _ _ fun ⟨m, w⟩ hm hw => ?_
    have hq' : (EventGameForm.parLaw₂ G₂ (a, b, φ)).Charges q := ⟨wq, hq, h0q⟩
    have hc : (parSGDrawLaw G₂ σ₂ b q).Charges m := ⟨w, hm, hw⟩
    obtain ⟨hsm, -, -, hmv, -⟩ :=
      parSG_drawLaw_charges G₂ hσ₂.onMenu (parSG_pr_law₂_charges G₂ hq') hc
    change m.src = b at hsm
    have hgt' := hG₂.rank_lt m hmv
    rw [hsm] at hgt'
    have hbound : G₂.rank m.dst ≤ G₂.rank b - 1 := by omega
    have hfuel (F : List (Move S₂ X₂) → K) :
        (G₂.pathLaw σ₂ (G₂.rank b - 1) m.dst).expect F =
          (G₂.pathLawFrom σ₂ m.dst).expect F := by
      rw [← FinDist.expect_toFinsupp, ← FinDist.expect_toFinsupp,
        parSG_pathLaw_toFinsupp_of_rank_le G₂ hG₂ hσ₂ (G₂.rank b - 1) m.dst hbound]
    cases hwp : G₂.wp m.e m.y <;>
      simp [parSGPrIn₂, ParPhase.after₂, parSGFrontier_expect, parPending₁, parPending₂,
        parHistSrc₁, parMove₁, parMove₂, parSGPathOptionFrom, hwp] at * <;>
      simp only [hfuel] <;> rw [← hsm, parSG_expect_comm]
  · rw [parSGPathDraw]
    simp only [FinDist.expect_bind, FinDist.expect_map]
    refine FinDist.expect_congr _ _ _ fun ⟨m, w⟩ hm hw => ?_
    have hp' : (EventGameForm.parLaw₁ G₁ (a, b, φ)).Charges p := ⟨wp, hp, h0p⟩
    have hc : (parSGDrawLaw G₁ σ₁ a p).Charges m := ⟨w, hm, hw⟩
    obtain ⟨hsm, -, -, hmv, -⟩ :=
      parSG_drawLaw_charges G₁ hσ₁.onMenu (parSG_pr_law₁_charges G₁ hp') hc
    change m.src = a at hsm
    have hlt' := hG₁.rank_lt m hmv
    rw [hsm] at hlt'
    have hbound : G₁.rank m.dst ≤ G₁.rank a - 1 := by omega
    have hfuel (F : List (Move S₁ X₁) → K) :
        (G₁.pathLaw σ₁ (G₁.rank a - 1) m.dst).expect F =
          (G₁.pathLawFrom σ₁ m.dst).expect F := by
      rw [← FinDist.expect_toFinsupp, ← FinDist.expect_toFinsupp,
        parSG_pathLaw_toFinsupp_of_rank_le G₁ hG₁ hσ₁ (G₁.rank a - 1) m.dst hbound]
    cases hwp : G₁.wp m.e m.y <;>
      simp [parSGPrJ₁, parSGFrontier_expect, parPending₁, parPending₂, parHistSrc₁,
        parMove₁, parMove₂, parSGPathOptionFrom, parSGPathDraw, FinDist.expect_bind, FinDist.expect_map, hwp] at * <;>
      simp only [hfuel] <;> rw [← hsm]

/-- **The complete-path frontier step at a race phase.**

* `S₁`, `S₂`: the signatures
* `X₁`, `X₂`, `K`, `D`: the states, scalars and waiting laws
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the ordered scalars
* `[DecidableEq X₁]`, `[DecidableEq X₂]`: decidable state equality
* `[NoWait D]`, `[WaitWF D]`: the no-wait law and well-formed waiting laws
* `G₁`, `G₂`, `μ`, `κ`, `fixed`, `t₁`, `τ₁`, `t₂`, `τ₂`: the data of the race product
* `hmatch`: every owner of a component-2 draw is matched back to itself
* `hG₁`, `hG₂`: both component forms are well formed
* `σP`, `σ₁`, `σ₂`: state policies of the product and its components
* `hσ₁`, `hσ₂`: both component policies are policies at the draws
* `hpol₁`, `hpol₂`: the product policy plays the component policies
* `a`, `b`, `φ`: the component states and race phase
* `hφ`: `φ` is `fresh`, `pend₁`, or `pend₂`
* `hsrc`: component 1's tracked state is `a`
* `hd₁`, `hd₂`: the race laws are the optional component draw laws
* `hI`: the path invariant at the source
* `hnt`: the product state is not terminal
* `f`: the integrand on pairs of component histories

The result is the one-step expectation recurrence for the independent path frontier. -/
theorem parSGFrontier_step_race (hmatch : EventGameForm.ParMatched G₂ μ κ)
    (hG₁ : G₁.WF) (hG₂ : G₂.WF)
    {σP : StatePolicy (GameSig.par S₁ S₂ κ) (ParState S₁ S₂ X₁ X₂) K}
    {σ₁ : StatePolicy S₁ X₁ K} {σ₂ : StatePolicy S₂ X₂ K}
    (hσ₁ : σ₁.IsPolicyAtDraws G₁) (hσ₂ : σ₂.IsPolicyAtDraws G₂)
    (hpol₁ : ∀ e y, σP (Sum.inl e) y = (σ₁ e y.1).map Sum.inl)
    (hpol₂ : ∀ e y, μ (κ (S₂.owner e)) = S₂.owner e →
      σP (Sum.inr e) y = (σ₂ e y.2.1).map Sum.inr)
    (a : X₁) (b : X₂) (φ : ParPhase S₁.E X₁ S₂.E X₂)
    (hφ : φ = .fresh ∨ (∃ p, φ = .pend₁ p) ∨ ∃ p, φ = .pend₂ p)
    (hsrc : parHistSrc₁ (a, b, φ) = a)
    (hd₁ : EventGameForm.parLaw₁ G₁ (a, b, φ) =
      parSGPrOpt G₁ a (parPending₁ (a, b, φ)))
    (hd₂ : EventGameForm.parLaw₂ G₂ (a, b, φ) =
      parSGPrOpt G₂ b (parPending₂ (a, b, φ)))
    (hI : parPathInv G₁ G₂ t₁ (a, b, φ))
    (hnt : (𝒫).isTerminal (a, b, φ) = false)
    (f : List (Move S₁ X₁) × List (Move S₂ X₂) → K) :
    (parSGFrontier G₁ G₂ σ₁ σ₂ (a, b, φ)).expect f = ((𝒫).moveLaw σP (a, b, φ)).expect fun m =>
      (parSGFrontier G₁ G₂ σ₁ σ₂ m.dst).expect fun h =>
        f ((parMove₁ m).toList ++ h.1, (parMove₂ m).toList ++ h.2) := by
  have ht₁_of_ne (hE : (EventGameForm.parLaw₁ G₁ (a, b, φ)).entries.isEmpty = false) :
      G₁.isTerminal a = false := by
    cases ht : G₁.isTerminal a with
    | false => rfl
    | true =>
      have he := parSG_opt_empty_of_terminal_charges G₁ ht fun p hp =>
        hsrc ▸ parPathInv_pending₁ (G₁ := G₁) (G₂ := G₂) (t₁ := t₁) hI hp
      rw [hd₁, he] at hE
      simp at hE
  have ht₂_of_ne (hE : (EventGameForm.parLaw₂ G₂ (a, b, φ)).entries.isEmpty = false) :
      G₂.isTerminal b = false := by
    cases ht : G₂.isTerminal b with
    | false => rfl
    | true =>
      have he := parSG_opt_empty_of_terminal_charges G₂ ht fun p hp =>
        parPathInv_pending₂ (G₁ := G₁) (G₂ := G₂) (t₁ := t₁) hI hp
      rw [hd₂, he] at hE
      simp at hE
  change ((𝒫).pre (a, b, φ)).entries.isEmpty = false at hnt
  rw [parSG_pre_race G₁ G₂ μ κ fixed t₁ τ₁ t₂ τ₂ a b φ hφ] at hnt
  simp only [GameSig.par] at hnt
  rw [parSG_race_isEmpty] at hnt
  cases hE₁ : (EventGameForm.parLaw₁ G₁ (a, b, φ)).entries.isEmpty <;>
    cases hE₂ : (EventGameForm.parLaw₂ G₂ (a, b, φ)).entries.isEmpty
  · exact parSGFrontier_step_race_both G₁ G₂ μ κ fixed t₁ τ₁ t₂ τ₂ hmatch hG₁ hG₂ hσ₁ hσ₂
      hpol₁ hpol₂ a b φ hφ hsrc hd₁ hd₂ hI hE₁ hE₂ f
  · have ht₁ := ht₁_of_ne hE₁
    obtain ⟨ho₂, ht₂⟩ := parSG_opt_empty G₂ (by rwa [← hd₂])
    have hp₂ : G₂.pathLawFrom σ₂ b = FinDist.pure [] := by
      unfold EventGameForm.pathLawFrom
      cases G₂.rank b <;> simp [EventGameForm.pathLaw, ht₂]
    have hp₂' : parSGPathOptionFrom G₂ σ₂ b (parPending₂ (a, b, φ)) = FinDist.pure [] := by
      rw [ho₂]
      exact hp₂
    rw [parSGFrontier_expect, hsrc, hp₂']
    simp only [FinDist.expect_pure]
    rw [parSG_pathOptionFrom_eq_bind G₁ hG₁ hσ₁ a (parPending₁ (a, b, φ)) ht₁, ← hd₁]
    simp only [FinDist.expect_bind]
    rw [parSG_pr_moveLaw_race G₁ G₂ μ κ fixed t₁ τ₁ t₂ τ₂ hmatch σP σ₁ σ₂ hpol₁ hpol₂ a b φ hφ]
    simp only [hE₁, hE₂, Bool.false_eq_true, ↓reduceIte]
    refine FinDist.expect_congr _ _ _ fun ⟨p, wp⟩ hp h0 => ?_
    rw [parSGPathDraw]
    simp only [FinDist.expect_bind, FinDist.expect_map]
    refine FinDist.expect_congr _ _ _ fun ⟨m, w⟩ hm hw => ?_
    have hp' : (EventGameForm.parLaw₁ G₁ (a, b, φ)).Charges p := ⟨wp, hp, h0⟩
    have hc : (parSGDrawLaw G₁ σ₁ a p).Charges m := ⟨w, hm, hw⟩
    obtain ⟨hsm, -, -, hmv, -⟩ :=
      parSG_drawLaw_charges G₁ hσ₁.onMenu (parSG_pr_law₁_charges G₁ hp') hc
    change m.src = a at hsm
    have hlt := hG₁.rank_lt m hmv
    rw [hsm] at hlt
    have hbound : G₁.rank m.dst ≤ G₁.rank a - 1 := by omega
    have hfuel (F : List (Move S₁ X₁) → K) :
        (G₁.pathLaw σ₁ (G₁.rank a - 1) m.dst).expect F =
          (G₁.pathLawFrom σ₁ m.dst).expect F := by
      rw [← FinDist.expect_toFinsupp, ← FinDist.expect_toFinsupp,
        parSG_pathLaw_toFinsupp_of_rank_le G₁ hG₁ hσ₁ (G₁.rank a - 1) m.dst hbound]
    cases hwp : G₁.wp m.e m.y <;>
      simp [parSGPrIn₁, ParPhase.after₁, parSGFrontier_expect, parPending₁, parPending₂,
        parHistSrc₁, parMove₁, parMove₂, parSGPathOptionFrom, hp₂, hwp] at * <;>
      simp only [hfuel] <;> rw [← hsm]
  · have ht₂ := ht₂_of_ne hE₂
    obtain ⟨ho₁, ht₁⟩ := parSG_opt_empty G₁ (by rwa [← hd₁])
    have hp₁ : G₁.pathLawFrom σ₁ a = FinDist.pure [] := by
      unfold EventGameForm.pathLawFrom
      cases G₁.rank a <;> simp [EventGameForm.pathLaw, ht₁]
    have hp₁' : parSGPathOptionFrom G₁ σ₁ a (parPending₁ (a, b, φ)) = FinDist.pure [] := by
      rw [ho₁]
      exact hp₁
    rw [parSGFrontier_expect, hsrc, hp₁']
    simp only [FinDist.expect_pure]
    rw [parSG_pathOptionFrom_eq_bind G₂ hG₂ hσ₂ b (parPending₂ (a, b, φ)) ht₂, ← hd₂]
    simp only [FinDist.expect_bind]
    rw [parSG_pr_moveLaw_race G₁ G₂ μ κ fixed t₁ τ₁ t₂ τ₂ hmatch σP σ₁ σ₂ hpol₁ hpol₂ a b φ hφ]
    simp only [hE₁, ↓reduceIte]
    refine FinDist.expect_congr _ _ _ fun ⟨q, wq⟩ hq h0 => ?_
    rw [parSGPathDraw]
    simp only [FinDist.expect_bind, FinDist.expect_map]
    refine FinDist.expect_congr _ _ _ fun ⟨m, w⟩ hm hw => ?_
    have hq' : (EventGameForm.parLaw₂ G₂ (a, b, φ)).Charges q := ⟨wq, hq, h0⟩
    have hc : (parSGDrawLaw G₂ σ₂ b q).Charges m := ⟨w, hm, hw⟩
    obtain ⟨hsm, -, -, hmv, -⟩ :=
      parSG_drawLaw_charges G₂ hσ₂.onMenu (parSG_pr_law₂_charges G₂ hq') hc
    change m.src = b at hsm
    have hgt := hG₂.rank_lt m hmv
    rw [hsm] at hgt
    have hbound : G₂.rank m.dst ≤ G₂.rank b - 1 := by omega
    have hfuel (F : List (Move S₂ X₂) → K) :
        (G₂.pathLaw σ₂ (G₂.rank b - 1) m.dst).expect F =
          (G₂.pathLawFrom σ₂ m.dst).expect F := by
      rw [← FinDist.expect_toFinsupp, ← FinDist.expect_toFinsupp,
        parSG_pathLaw_toFinsupp_of_rank_le G₂ hG₂ hσ₂ (G₂.rank b - 1) m.dst hbound]
    cases hwp : G₂.wp m.e m.y <;>
      simp [parSGPrIn₂, ParPhase.after₂, parSGFrontier_expect, parPending₁, parPending₂,
        parHistSrc₁, parMove₁, parMove₂, parSGPathOptionFrom, hp₁, hwp] at * <;>
      simp only [hfuel] <;> rw [← hsm]
  · simp [hE₁, hE₂] at hnt

/-- **The complete-path frontier step at every nonterminal product state.**

* `S₁`, `S₂`: the signatures
* `X₁`, `X₂`, `K`, `D`: the states, scalars and waiting laws
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the ordered scalars
* `[DecidableEq X₁]`, `[DecidableEq X₂]`: decidable state equality
* `[NoWait D]`, `[WaitWF D]`: the no-wait law and well-formed waiting laws
* `G₁`, `G₂`, `μ`, `κ`, `fixed`, `t₁`, `τ₁`, `t₂`, `τ₂`: the data of the race product
* `hmatch`: every owner of a component-2 draw is matched back to itself
* `hG₁`, `hG₂`: both component forms are well formed
* `σP`, `σ₁`, `σ₂`: state policies of the product and its components
* `hσ₁`, `hσ₂`: both component policies are policies at the draws
* `hpol₁`, `hpol₂`: the product policy plays the component policies
* `x`: the product state
* `hI`: the path invariant at `x`
* `hnt`: `x` is not terminal
* `f`: the integrand on pairs of component histories

The result is the one-step expectation recurrence for the independent path frontier. -/
theorem parSGFrontier_step (hmatch : EventGameForm.ParMatched G₂ μ κ)
    (hG₁ : G₁.WF) (hG₂ : G₂.WF)
    {σP : StatePolicy (GameSig.par S₁ S₂ κ) (ParState S₁ S₂ X₁ X₂) K}
    {σ₁ : StatePolicy S₁ X₁ K} {σ₂ : StatePolicy S₂ X₂ K}
    (hσ₁ : σ₁.IsPolicyAtDraws G₁) (hσ₂ : σ₂.IsPolicyAtDraws G₂)
    (hpol₁ : ∀ e y, σP (Sum.inl e) y = (σ₁ e y.1).map Sum.inl)
    (hpol₂ : ∀ e y, μ (κ (S₂.owner e)) = S₂.owner e →
      σP (Sum.inr e) y = (σ₂ e y.2.1).map Sum.inr)
    {x : ParState S₁ S₂ X₁ X₂} (hI : parPathInv G₁ G₂ t₁ x)
    (hnt : (𝒫).isTerminal x = false)
    (f : List (Move S₁ X₁) × List (Move S₂ X₂) → K) :
    (parSGFrontier G₁ G₂ σ₁ σ₂ x).expect f = ((𝒫).moveLaw σP x).expect fun m =>
      (parSGFrontier G₁ G₂ σ₁ σ₂ m.dst).expect fun h =>
        f ((parMove₁ m).toList ++ h.1, (parMove₂ m).toList ++ h.2) := by
  obtain ⟨a, b, φ⟩ := x
  cases φ with
  | fresh =>
    exact parSGFrontier_step_race G₁ G₂ μ κ fixed t₁ τ₁ t₂ τ₂ hmatch hG₁ hG₂ hσ₁ hσ₂
      hpol₁ hpol₂ a b .fresh (Or.inl rfl) rfl rfl rfl hI hnt f
  | pend₁ p =>
    exact parSGFrontier_step_race G₁ G₂ μ κ fixed t₁ τ₁ t₂ τ₂ hmatch hG₁ hG₂ hσ₁ hσ₂
      hpol₁ hpol₂ a b (.pend₁ p) (Or.inr (Or.inl ⟨p, rfl⟩)) rfl
      (by
        have hp : (G₁.pre a).Charges p := hI
        simp [EventGameForm.parLaw₁, parPending₁, parSGPrOpt, hp]) rfl hI hnt f
  | pend₂ p =>
    exact parSGFrontier_step_race G₁ G₂ μ κ fixed t₁ τ₁ t₂ τ₂ hmatch hG₁ hG₂ hσ₁ hσ₂
      hpol₁ hpol₂ a b (.pend₂ p) (Or.inr (Or.inr ⟨p, rfl⟩)) rfl rfl
      (by
        have hp : (G₂.pre b).Charges p := hI
        simp [EventGameForm.parLaw₂, parPending₂, parSGPrOpt, hp]) hI hnt f
  | in₁ q =>
    exact parSGFrontier_step_in₁ G₁ G₂ μ κ fixed t₁ τ₁ t₂ τ₂ hG₁ hσ₁ hpol₁ a b q hnt f
  | in₂ q =>
    exact parSGFrontier_step_in₂ G₁ G₂ μ κ fixed t₁ τ₁ t₂ τ₂ hmatch hG₂ hσ₂ hpol₂ a b q hnt f
  | joint₁ old p =>
    exact parSGFrontier_step_joint₁ G₁ G₂ μ κ fixed t₁ τ₁ t₂ τ₂ hG₁ hσ₁ hpol₁ a b old p hI hnt f
  | jointMid new p =>
    exact parSGFrontier_step_jointMid G₁ G₂ μ κ fixed t₁ τ₁ t₂ τ₂ hmatch hG₂ hσ₂ hpol₂
      a new b p hI f
  | joint₂ new =>
    exact parSGFrontier_step_joint₂ G₁ G₂ μ κ fixed t₁ τ₁ t₂ τ₂ hmatch hG₂ hσ₂ hpol₂
      a new b hI hnt f

/-- **Existence of a charged product move at each nonterminal state.**

* `S₁`, `S₂`: the signatures
* `X₁`, `X₂`, `K`, `D`: the states, scalars and waiting laws
* `[Field K]`, `[LinearOrder K]`: the ordered scalars
* `[DecidableEq X₁]`, `[DecidableEq X₂]`: decidable state equality
* `[NoWait D]`: `D` has a law of no wait
* `G₁`, `G₂`, `μ`, `κ`, `fixed`, `t₁`, `τ₁`, `t₂`, `τ₂`: the data of the race product

For every product policy at the draws and nonterminal state, a product move has that source. -/
def parSGMoveExistence : Prop :=
  ∀ {σP : StatePolicy (GameSig.par S₁ S₂ κ) (ParState S₁ S₂ X₁ X₂) K},
    σP.IsPolicyAtDraws 𝒫 → ∀ {x : ParState S₁ S₂ X₁ X₂},
      (𝒫).isTerminal x = false → ∃ m, (𝒫).IsMove m ∧ m.src = x

/-- **The product path law projects to the independent component-path frontier.**

* `S₁`, `S₂`: the signatures
* `X₁`, `X₂`, `K`, `D`: the states, scalars and waiting laws
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the ordered scalars
* `[DecidableEq X₁]`, `[DecidableEq X₂]`: decidable state equality
* `[NoWait D]`, `[WaitWF D]`: the no-wait law and well-formed waiting laws
* `G₁`, `G₂`, `μ`, `κ`, `fixed`, `t₁`, `τ₁`, `t₂`, `τ₂`: the data of the race product
* `hmatch`: every owner of a component-2 draw is matched back to itself
* `hG₁`, `hG₂`: both component forms are well formed
* `hPrank`: the product rank law
* `hPmove`: a charged product move exists at each nonterminal state
* `hwe₁`, `hwe₂`: every component play ends with a waypoint move
* `hti₁`: component 1's time is in its state
* `he₁`: component 1's times are event times
* `σP`, `σ₁`, `σ₂`: state policies of the product and its components
* `hσP`, `hσ₁`, `hσ₂`: the policies are policies at the draws
* `hpol₁`, `hpol₂`: the product policy plays the component policies
* `n`: the path-law fuel
* `x`: the product start state

For every integrand `f`, rank bound `hx`, and invariant `hI`, the result is equality of the
projected product-path expectation and the independent frontier. -/
theorem parSG_pathLaw_expect_projPair (hmatch : EventGameForm.ParMatched G₂ μ κ)
    (hG₁ : G₁.WF) (hG₂ : G₂.WF) (hPrank : (𝒫).RankLaw)
    (hPmove : parSGMoveExistence G₁ G₂ μ κ fixed t₁ τ₁ t₂ τ₂)
    (hwe₁ : G₁.WaypointBeforeEnd) (hwe₂ : G₂.WaypointBeforeEnd)
    (hti₁ : G₁.TimeInState fixed t₁) (he₁ : G₁.EventTimes t₁ τ₁)
    {σP : StatePolicy (GameSig.par S₁ S₂ κ) (ParState S₁ S₂ X₁ X₂) K}
    {σ₁ : StatePolicy S₁ X₁ K} {σ₂ : StatePolicy S₂ X₂ K}
    (hσP : σP.IsPolicyAtDraws 𝒫) (hσ₁ : σ₁.IsPolicyAtDraws G₁) (hσ₂ : σ₂.IsPolicyAtDraws G₂)
    (hpol₁ : ∀ e y, σP (Sum.inl e) y = (σ₁ e y.1).map Sum.inl)
    (hpol₂ : ∀ e y, μ (κ (S₂.owner e)) = S₂.owner e →
      σP (Sum.inr e) y = (σ₂ e y.2.1).map Sum.inr) :
    ∀ (n : ℕ) (x : ParState S₁ S₂ X₁ X₂), EventGameForm.parRank G₁ G₂ x ≤ n →
      parPathInv G₁ G₂ t₁ x → ∀ f : List (Move S₁ X₁) × List (Move S₂ X₂) → K,
        ((𝒫).pathLaw σP n x).expect (f ∘ parHistPair) = (parSGFrontier G₁ G₂ σ₁ σ₂ x).expect f := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro x hx hI f
    by_cases ht : (𝒫).isTerminal x = true
    · have hp : (𝒫).pathLaw σP n x = (𝒫).pathLawFrom σP x := by
        have h₁ : (𝒫).pathLaw σP n x = FinDist.pure [] := by
          cases n <;> simp [EventGameForm.pathLaw, ht]
        have h₂ : (𝒫).pathLawFrom σP x = FinDist.pure [] := by
          unfold EventGameForm.pathLawFrom
          cases (𝒫).rank x <;> simp [EventGameForm.pathLaw, ht]
        rw [h₁, h₂]
      rw [hp]
      simpa only [FinDist.expect_map, Function.comp_def, parSGFrontier] using congrArg (fun d => d.expect f)
        (parSG_pathLawFrom_map_projPair_of_terminal G₁ G₂ μ κ fixed t₁ τ₁ t₂ τ₂ σP σ₁ σ₂ hI ht)
    · have hnt : (𝒫).isTerminal x = false := Bool.eq_false_of_not_eq_true ht
      cases n with
      | zero =>
        change (𝒫).rank x ≤ 0 at hx
        obtain ⟨m, hm, hs⟩ := hPmove hσP hnt
        have hlt := hPrank m hm
        rw [hs] at hlt
        omega
      | succ n =>
        rw [EventGameForm.pathLaw]
        simp only [hnt, Bool.false_eq_true, ↓reduceIte, FinDist.expect_bind, FinDist.expect_map]
        rw [parSGFrontier_step G₁ G₂ μ κ fixed t₁ τ₁ t₂ τ₂ hmatch hG₁ hG₂ hσ₁ hσ₂
          hpol₁ hpol₂ hI hnt f]
        refine FinDist.expect_congr _ _ _ fun ⟨m, w⟩ hm h0 => ?_
        have hc : ((𝒫).moveLaw σP x).Charges m := ⟨w, hm, h0⟩
        obtain ⟨hsrc, hmv, -⟩ := (𝒫).moveLaw_charges hσP.onMenu hc
        have hI' := parPathInv_move (G₁ := G₁) (G₂ := G₂) (μ := μ) (κ := κ)
          (fixed := fixed) (t₁ := t₁) (τ₁ := τ₁) (t₂ := t₂) (τ₂ := τ₂)
          hmatch hwe₁ hwe₂ hti₁ he₁ hmv (hsrc.symm ▸ hI)
        have hlt := hPrank m hmv
        rw [hsrc] at hlt
        change (𝒫).rank x ≤ n + 1 at hx
        have hbound : (𝒫).rank m.dst ≤ n := by omega
        simpa only [Function.comp_def, parHistPair_cons] using ih n (by omega) m.dst hbound hI'
          (fun h => f ((parMove₁ m).toList ++ h.1, (parMove₂ m).toList ++ h.2))

/-- **The complete product path law projects to the independent component-path frontier.**

* `S₁`, `S₂`: the signatures
* `X₁`, `X₂`, `K`, `D`: the states, scalars and waiting laws
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the ordered scalars
* `[DecidableEq X₁]`, `[DecidableEq X₂]`: decidable state equality
* `[NoWait D]`, `[WaitWF D]`: the no-wait law and well-formed waiting laws
* `G₁`, `G₂`, `μ`, `κ`, `fixed`, `t₁`, `τ₁`, `t₂`, `τ₂`: the data of the race product
* `hmatch`: every owner of a component-2 draw is matched back to itself
* `hG₁`, `hG₂`: the component forms are well formed
* `hPrank`: the product rank law
* `hPmove`: a charged product move exists at each nonterminal state
* `hwe₁`, `hwe₂`: every component play ends with a waypoint move
* `hti₁`, `he₁`: component 1's time is in its state and its times are event times
* `σP`, `σ₁`, `σ₂`: state policies of the product and its components
* `hσP`, `hσ₁`, `hσ₂`: the policies are policies at the draws
* `hpol₁`, `hpol₂`: the product policy plays the component policies
* `x`: the product start state
* `hI`: the path invariant at `x`
* `f`: the integrand on pairs of component histories

The result is the complete-path expectation identity. -/
theorem parSG_pathLawFrom_expect_projPair (hmatch : EventGameForm.ParMatched G₂ μ κ)
    (hG₁ : G₁.WF) (hG₂ : G₂.WF) (hPrank : (𝒫).RankLaw)
    (hPmove : parSGMoveExistence G₁ G₂ μ κ fixed t₁ τ₁ t₂ τ₂)
    (hwe₁ : G₁.WaypointBeforeEnd) (hwe₂ : G₂.WaypointBeforeEnd)
    (hti₁ : G₁.TimeInState fixed t₁) (he₁ : G₁.EventTimes t₁ τ₁)
    {σP : StatePolicy (GameSig.par S₁ S₂ κ) (ParState S₁ S₂ X₁ X₂) K}
    {σ₁ : StatePolicy S₁ X₁ K} {σ₂ : StatePolicy S₂ X₂ K}
    (hσP : σP.IsPolicyAtDraws 𝒫) (hσ₁ : σ₁.IsPolicyAtDraws G₁) (hσ₂ : σ₂.IsPolicyAtDraws G₂)
    (hpol₁ : ∀ e y, σP (Sum.inl e) y = (σ₁ e y.1).map Sum.inl)
    (hpol₂ : ∀ e y, μ (κ (S₂.owner e)) = S₂.owner e →
      σP (Sum.inr e) y = (σ₂ e y.2.1).map Sum.inr)
    {x : ParState S₁ S₂ X₁ X₂} (hI : parPathInv G₁ G₂ t₁ x)
    (f : List (Move S₁ X₁) × List (Move S₂ X₂) → K) :
    ((𝒫).pathLawFrom σP x).expect (f ∘ parHistPair) = (parSGFrontier G₁ G₂ σ₁ σ₂ x).expect f :=
  parSG_pathLaw_expect_projPair G₁ G₂ μ κ fixed t₁ τ₁ t₂ τ₂ hmatch hG₁ hG₂ hPrank hPmove hwe₁ hwe₂
    hti₁ he₁ hσP hσ₁ hσ₂ hpol₁ hpol₂ ((𝒫).rank x) x le_rfl hI f

/-- **The complete product path law has the independent component path laws as its joint law.**

* `S₁`, `S₂`: the signatures
* `X₁`, `X₂`, `K`, `D`: the states, scalars and waiting laws
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the ordered scalars
* `[DecidableEq X₁]`, `[DecidableEq X₂]`: decidable state equality
* `[NoWait D]`, `[WaitWF D]`: the no-wait law and well-formed waiting laws
* `G₁`, `G₂`, `μ`, `κ`, `fixed`, `t₁`, `τ₁`, `t₂`, `τ₂`: the data of the race product
* `hmatch`: every owner of a component-2 draw is matched back to itself
* `hG₁`, `hG₂`: the component forms are well formed
* `hPrank`: the product rank law
* `hPmove`: a charged product move exists at each nonterminal state
* `hwe₁`, `hwe₂`: every component play ends with a waypoint move
* `hti₁`, `he₁`: component 1's time is in its state and its times are event times
* `σP`, `σ₁`, `σ₂`: state policies of the product and its components
* `hσP`, `hσ₁`, `hσ₂`: the policies are policies at the draws
* `hpol₁`, `hpol₂`: the product policy plays the component policies
* `x`: the product start state
* `hI`: the path invariant at `x`

The result is equality of finite measures for the paired path projections and independent frontier. -/
theorem parSG_pathLawFrom_map_projPair (hmatch : EventGameForm.ParMatched G₂ μ κ)
    (hG₁ : G₁.WF) (hG₂ : G₂.WF) (hPrank : (𝒫).RankLaw)
    (hPmove : parSGMoveExistence G₁ G₂ μ κ fixed t₁ τ₁ t₂ τ₂)
    (hwe₁ : G₁.WaypointBeforeEnd) (hwe₂ : G₂.WaypointBeforeEnd)
    (hti₁ : G₁.TimeInState fixed t₁) (he₁ : G₁.EventTimes t₁ τ₁)
    {σP : StatePolicy (GameSig.par S₁ S₂ κ) (ParState S₁ S₂ X₁ X₂) K}
    {σ₁ : StatePolicy S₁ X₁ K} {σ₂ : StatePolicy S₂ X₂ K}
    (hσP : σP.IsPolicyAtDraws 𝒫) (hσ₁ : σ₁.IsPolicyAtDraws G₁) (hσ₂ : σ₂.IsPolicyAtDraws G₂)
    (hpol₁ : ∀ e y, σP (Sum.inl e) y = (σ₁ e y.1).map Sum.inl)
    (hpol₂ : ∀ e y, μ (κ (S₂.owner e)) = S₂.owner e →
      σP (Sum.inr e) y = (σ₂ e y.2.1).map Sum.inr)
    {x : ParState S₁ S₂ X₁ X₂} (hI : parPathInv G₁ G₂ t₁ x) :
    (((𝒫).pathLawFrom σP x).map parHistPair).toFinsupp = (parSGFrontier G₁ G₂ σ₁ σ₂ x).toFinsupp := by
  apply parSG_toFinsupp_eq_of_expect_eq
  intro f
  rw [FinDist.expect_map]
  exact parSG_pathLawFrom_expect_projPair G₁ G₂ μ κ fixed t₁ τ₁ t₂ τ₂ hmatch hG₁ hG₂
    hPrank hPmove hwe₁ hwe₂ hti₁ he₁ hσP hσ₁ hσ₂ hpol₁ hpol₂ hI f

/-- **From fresh starts, the product path law is the product of the component path laws.**

* `S₁`, `S₂`: the signatures
* `X₁`, `X₂`, `K`, `D`: the states, scalars and waiting laws
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the ordered scalars
* `[DecidableEq X₁]`, `[DecidableEq X₂]`: decidable state equality
* `[NoWait D]`, `[WaitWF D]`: the no-wait law and well-formed waiting laws
* `G₁`, `G₂`, `μ`, `κ`, `fixed`, `t₁`, `τ₁`, `t₂`, `τ₂`: the data of the race product
* `hmatch`: every owner of a component-2 draw is matched back to itself
* `hG₁`, `hG₂`: the component forms are well formed
* `hPrank`: the product rank law
* `hPmove`: a charged product move exists at each nonterminal state
* `hwe₁`, `hwe₂`: every component play ends with a waypoint move
* `hti₁`, `he₁`: component 1's time is in its state and its times are event times
* `σP`, `σ₁`, `σ₂`: state policies of the product and its components
* `hσP`, `hσ₁`, `hσ₂`: the policies are policies at the draws
* `hpol₁`, `hpol₂`: the product policy plays the component policies
* `x₁`, `x₂`: the component start states

The result is equality of the joint path law and the product of component path laws. -/
theorem parSG_pathLawFrom_map_projPair_fresh (hmatch : EventGameForm.ParMatched G₂ μ κ)
    (hG₁ : G₁.WF) (hG₂ : G₂.WF) (hPrank : (𝒫).RankLaw)
    (hPmove : parSGMoveExistence G₁ G₂ μ κ fixed t₁ τ₁ t₂ τ₂)
    (hwe₁ : G₁.WaypointBeforeEnd) (hwe₂ : G₂.WaypointBeforeEnd)
    (hti₁ : G₁.TimeInState fixed t₁) (he₁ : G₁.EventTimes t₁ τ₁)
    {σP : StatePolicy (GameSig.par S₁ S₂ κ) (ParState S₁ S₂ X₁ X₂) K}
    {σ₁ : StatePolicy S₁ X₁ K} {σ₂ : StatePolicy S₂ X₂ K}
    (hσP : σP.IsPolicyAtDraws 𝒫) (hσ₁ : σ₁.IsPolicyAtDraws G₁) (hσ₂ : σ₂.IsPolicyAtDraws G₂)
    (hpol₁ : ∀ e y, σP (Sum.inl e) y = (σ₁ e y.1).map Sum.inl)
    (hpol₂ : ∀ e y, μ (κ (S₂.owner e)) = S₂.owner e →
      σP (Sum.inr e) y = (σ₂ e y.2.1).map Sum.inr)
    (x₁ : X₁) (x₂ : X₂) :
    (((𝒫).pathLawFrom σP (x₁, x₂, .fresh)).map parHistPair).toFinsupp =
      ((G₁.pathLawFrom σ₁ x₁).prod (G₂.pathLawFrom σ₂ x₂)).toFinsupp := by
  simpa [parSGFrontier, parPending₁, parPending₂, parHistSrc₁, parSGPathOptionFrom] using
    parSG_pathLawFrom_map_projPair G₁ G₂ μ κ fixed t₁ τ₁ t₂ τ₂ hmatch hG₁ hG₂ hPrank hPmove hwe₁ hwe₂
      hti₁ he₁ hσP hσ₁ hσ₂ hpol₁ hpol₂ (parPathInv_fresh G₁ G₂ t₁ x₁ x₂)

omit [WaitWF D] in
/-- **Charged product paths are exactly complete histories, without product waiting-law WF.**

* `S₁`, `S₂`: the signatures
* `X₁`, `X₂`, `K`, `D`: the states, scalars and waiting laws
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: an ordered field
* `[DecidableEq X₁]`, `[DecidableEq X₂]`: decidable state equality
* `[NoWait D]`: `D` has a law of no wait
* `G₁`, `G₂`, `μ`, `κ`, `fixed`, `t₁`, `τ₁`, `t₂`, `τ₂`: the data of the race product
* `hPrank`: the product rank law
* `hPmove`: a charged product move exists at each nonterminal state
* `σP`: the product state policy
* `hσP`: it is a policy at the draws
* `x`: the start state
* `h`: a candidate history

The result characterizes charged paths by history, terminal endpoint, and charged actions. -/
theorem parSG_charges_pathLawFrom_iff (hPrank : (𝒫).RankLaw)
    (hPmove : parSGMoveExistence G₁ G₂ μ κ fixed t₁ τ₁ t₂ τ₂)
    {σP : StatePolicy (GameSig.par S₁ S₂ κ) (ParState S₁ S₂ X₁ X₂) K}
    (hσP : σP.IsPolicyAtDraws 𝒫) (x : ParState S₁ S₂ X₁ X₂)
    (h : List (Move (GameSig.par S₁ S₂ κ) (ParState S₁ S₂ X₁ X₂))) :
    ((𝒫).pathLawFrom σP x).Charges h ↔ (𝒫).IsHistory x h ∧
      (𝒫).isTerminal (EventGameForm.endState x h) = true ∧
      ∀ m ∈ h, (σP m.e m.y).Charges m.a := by
  constructor
  · intro hc
    obtain ⟨hh, hend, hact⟩ := (𝒫).pathLaw_sound hσP.onMenu _ x h hc
    refine ⟨hh, hend.elim id fun hl => ?_, hact⟩
    have hr := (𝒫).rank_endState_add_length hPrank h x hh
    cases hte : (𝒫).isTerminal (EventGameForm.endState x h) with
    | true => rfl
    | false =>
      exfalso
      obtain ⟨m, hm, hs⟩ := hPmove hσP hte
      have := hPrank m hm
      rw [hs] at this
      omega
  · rintro ⟨hh, hend, hact⟩
    exact (𝒫).pathLaw_charges_of σP _ x h hh hend
      ((𝒫).isHistory_length_le hPrank h x hh) hact

end PathInvariant

end SafeAgents
