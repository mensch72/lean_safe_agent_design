import SafeAgents.Models.Domains.Parallel.ClocksProof
import SafeAgents.Power.Axioms.Domains
import SafeAgents.Power.Metrics

/-!
# Capabilities of the clock product: proofs

Statements about the capability (`gac`) of pair goals on the clock product `parC`
(`SafeAgents/Models/Domains/Parallel/Clocks.lean`), stated in `Trial/Parallel/Clocks.lean` and
moved here with their statements and documentation comments unchanged, except for their status:
`parC_gac_terminal_right` (a terminal second component: the product is component 1),
`parC_gac_decided` ((PE2): a component decided at once), and, for persistent goals,
`parC_gac_pair_ge` ((PE1): the capability of the pair is at least the product),
`parC_gac_pair_eq_rate_zero` (its equality at the rate 0) and `parC_gac_and_add_or_of_nonneg`
(the disjunction identity for `ω ≥ 0`).  They read `gac`, so they live in `Power/Axioms` and not
beside the product in `Models/` (`notes/phase-a-move.md`, Section 2).

The proofs read the weighted move law of the product at a pair where only one component moves
(the other is terminal, or component 2 alone is an instant) as the move law of that component,
embedded (`parC_moveLawAt_expect_terminal_right`, `parC_moveLawAt_expect_instant_right`), and
argue by induction on the rank.  For (PE1), `parC_gacBelow_idle` gives one step of the
capability of a pair goal at an idle pair in the four cases (a joint instant, an instant of one
component, the race of the two clocks); the coefficients of the step satisfy the relations of
the race (`r₁/(r₁+r₂+ω)` and `r₂/(r₁+r₂+ω)` against `rᵢ/(rᵢ+ω)`), and one induction on the sum of
the ranks gives the three statements together.  Specification: `notes/parallel-evolution.md`,
Sections 1.2, 2.7 and 5; Stage 3, Phase A, wave 11 (helper prefix `parSGC`).
-/

namespace SafeAgents

variable {S₁ S₂ : GameSig} {X₁ X₂ K : Type}

namespace EventGameForm

/-- The expectation over the race of two reweighted laws (a helper of this file).

* `K`: the scalars
* `[Field K]`: a field
* `α₁`, `α₂`, `β`: the points of the two laws and of the race
* `d₁`, `d₂`: the two laws
* `f₁`, `f₂`: the embeddings of their points into the race
* `c₁`, `c₂`: the factors of the two laws
* `F`: the function integrated

The result is `E[F] = c₁ E₁[F ∘ f₁] + c₂ E₂[F ∘ f₂]`. -/
private theorem parSGC_race_expect [Field K] {α₁ α₂ β : Type} (d₁ : FinDist K α₁)
    (d₂ : FinDist K α₂) (f₁ : α₁ → β) (f₂ : α₂ → β) (c₁ c₂ : K) (F : β → K) :
    (((d₁.reweight fun _ => c₁).map f₁).add ((d₂.reweight fun _ => c₂).map f₂)).expect F
      = c₁ * d₁.expect (fun p => F (f₁ p)) + c₂ * d₂.expect (fun p => F (f₂ p)) := by
  rw [FinDist.expect_add, FinDist.expect_map, FinDist.expect_map, FinDist.expect_reweight,
    FinDist.expect_reweight]
  simp only [FinDist.expect, smul_eq_mul, ← mul_assoc]
  congr 1 <;> rw [← List.sum_map_mul_left] <;> congr 1 <;> apply List.map_congr_left <;>
    intro p _ <;> ring

/-- The expectation over a law with no entries is 0 (a helper of this file).

* `K`: the scalars
* `[Field K]`: a field
* `α`: the points
* `d`: the law
* `h`: `d` lists no entry
* `F`: the function integrated

The result is `d.expect F = 0`. -/
private theorem parSGC_expect_nil [Field K] {α : Type} {d : FinDist K α}
    (h : d.entries.isEmpty = true) (F : α → K) : d.expect F = 0 := by
  rw [List.isEmpty_iff] at h
  simp [FinDist.expect, h]

/-- A constant factor leaves an expectation (a helper of this file).

* `K`: the scalars
* `[Field K]`: a field
* `α`: the points
* `d`: the law
* `c`: the factor
* `f`: the function integrated

The result is `d.expect (c * f) = c * d.expect f`. -/
private theorem parSGC_expect_mul_left [Field K] {α : Type} (d : FinDist K α) (c : K)
    (f : α → K) : (d.expect fun a => c * f a) = c * d.expect f := by
  simp only [FinDist.expect, smul_eq_mul, ← List.sum_map_mul_left]
  congr 1
  apply List.map_congr_left
  intro p _
  ring

section Capabilities

variable [Field K] [LinearOrder K] [IsStrictOrderedRing K] {G₁ : EventGameForm S₁ X₁ K}
  {G₂ : EventGameForm S₂ X₂ K} {μ : S₁.M → S₂.M} {κ : S₂.M → S₁.M} {Λ₁ : X₁ → K}
  {inst₁ : X₁ → Bool} {Λ₂ : X₂ → K} {inst₂ : X₂ → Bool}

omit [IsStrictOrderedRing K] in
/-- **The draws of the clock product at a pair whose second state is terminal** are those of
component 1, tagged `inl`: the expectation of every function over them.

* `S₁`, `S₂`, `X₁`, `X₂`: the signatures and the states of the two components
* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`: an ordered field
* `G₁`, `G₂`: the two forms, with the finite laws of waits
* `μ`: the mover of component 2 whose information a mover of the product reads there
* `κ`: the matching: the mover of the product that owns an event type of component 2
* `Λ₁`, `Λ₂`: the rates of the two components at their states
* `inst₁`, `inst₂`: the instant states of the two components
* `hc₁`: `G₁` is a component of the clock product with the rates `Λ₁` and the instants `inst₁`
* `r`: the state of component 2
* `hr`: `r` is terminal
* `x₁`: the state of component 1
* `F`: the function integrated

The result is the equation of the expectation of `F` over the pre-event law of the product at
`(x₁, r, idle)` with that of `F (inl e, (y, r, idle))` over component 1's at `x₁`. -/
theorem parC_pre_expect_terminal_right (hc₁ : G₁.ClockForm Λ₁ inst₁) {r : X₂}
    (hr : G₂.isTerminal r = true) (x₁ : X₁) (F : (S₁.E ⊕ S₂.E) × ClockState X₁ X₂ → K) :
    ((parC G₁ G₂ μ κ clockLaw Λ₁ inst₁ Λ₂ inst₂).pre (x₁, r, .idle)).expect F
      = (G₁.pre x₁).expect fun p => F (.inl p.1, (p.2, r, .idle)) := by
  have hr₂ : rateAt G₂ Λ₂ r = 0 := by simp [rateAt, hr]
  generalize hd : (parC G₁ G₂ μ κ clockLaw Λ₁ inst₁ Λ₂ inst₂).pre (x₁, r, .idle) = d
  simp only [parC] at hd
  split_ifs at hd with h12 h1 h2
  · simp [hr] at h12
  · subst hd
    exact FinDist.expect_map _ _ _
  · simp [hr] at h2
  all_goals
    by_cases h0 : rateAt G₁ Λ₁ x₁ + rateAt G₂ Λ₂ r = 0
    · simp only [h0] at hd
      subst hd
      have ht : G₁.isTerminal x₁ = true := by
        by_contra ht
        rw [Bool.not_eq_true] at ht
        have hi : inst₁ x₁ = false := by simpa [ht] using h1
        rw [hr₂, add_zero] at h0
        simp only [rateAt, ht] at h0
        exact (hc₁.rate_pos x₁ hi ht).ne' (by simpa using h0)
      rw [parSGC_expect_nil ht]
      rfl
    · simp only [h0] at hd
      subst hd
      refine (parSGC_race_expect _ _ _ _ _ _ F).trans ?_
      rw [parSGC_expect_nil hr, hr₂, add_zero, div_self (by simpa [hr₂] using h0), one_mul,
        mul_zero, add_zero]
omit [IsStrictOrderedRing K] in
/-- **The weighted move law of the clock product at a pair whose second state is terminal** is
component 1's, embedded: the expectation of every function over them.

* `S₁`, `S₂`, `X₁`, `X₂`: the signatures and the states of the two components
* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`: an ordered field
* `G₁`, `G₂`: the two forms, with the finite laws of waits
* `μ`: the mover of component 2 whose information a mover of the product reads there
* `κ`: the matching: the mover of the product that owns an event type of component 2
* `Λ₁`, `Λ₂`: the rates of the two components at their states
* `inst₁`, `inst₂`: the instant states of the two components
* `hc₁`: `G₁` is a component of the clock product with the rates `Λ₁` and the instants `inst₁`
* `π₁`, `π₂`: the profiles of the two components
* `hπ₁`: `π₁` charges menu actions only
* `r`: the state of component 2
* `hr`: `r` is terminal
* `ω`: the discount rate
* `χ`: the factor of a fixed duration
* `x₁`: the state of component 1
* `F`: the function integrated

The result is the equation of the expectation of `F` over the move law of the product at
`(x₁, r, idle)`, weighted by `WaitLaw.discount ω χ`, under the product profile, with that of `F`
of the embedded move over component 1's at `x₁`, under `π₁`. -/
theorem parC_moveLawAt_expect_terminal_right (hc₁ : G₁.ClockForm Λ₁ inst₁) {π₁ : Profile S₁ K}
    {π₂ : Profile S₂ K} (hπ₁ : π₁.OnMenu) {r : X₂} (hr : G₂.isTerminal r = true) (ω : K)
    (χ : K → K) (x₁ : X₁) (F : Move (GameSig.par S₁ S₂ κ) (ClockState X₁ X₂) → K) :
    ((parC G₁ G₂ μ κ clockLaw Λ₁ inst₁ Λ₂ inst₂).moveLawAt
        ((parC G₁ G₂ μ κ clockLaw Λ₁ inst₁ Λ₂ inst₂).weight (WaitLaw.discount ω χ))
        ((parC G₁ G₂ μ κ clockLaw Λ₁ inst₁ Λ₂ inst₂).lift (Profile.par S₁ S₂ κ π₁ π₂))
        (x₁, r, .idle)).expect F
      = (G₁.moveLawAt (G₁.weight (WaitLaw.discount ω χ)) (G₁.lift π₁) x₁).expect fun m =>
          F ⟨(m.src, r, .idle), .inl m.e, (m.y, r, .idle), .inl m.a, (m.dst, r, .idle)⟩ := by
  have hr₂ : rateAt G₂ Λ₂ r = 0 := by simp [rateAt, hr]
  unfold moveLawAt moveLaw
  refine (FinDist.expect_reweight (K := K) (V := K) _ _ _).trans ?_
  refine (FinDist.expect_bind (K := K) (V := K) _ _ _).trans ?_
  rw [FinDist.expect_reweight (V := K), FinDist.expect_bind (V := K)]
  refine (parC_pre_expect_terminal_right hc₁ hr x₁ _).trans ?_
  apply FinDist.expect_congr
  rintro ⟨⟨e, y⟩, wp⟩ hp hw
  have hcp : (G₁.pre x₁).Charges (e, y) := ⟨wp, hp, hw⟩
  have ht : G₁.isTerminal x₁ = false := by
    cases hx : (G₁.pre x₁).entries with
    | nil => rw [hx] at hp; cases hp
    | cons q l => simp [isTerminal, hx]
  refine (FinDist.expect_bind (K := K) (V := K) _ _ _).trans ?_
  rw [FinDist.expect_bind (V := K)]
  refine (FinDist.expect_map (K := K) (V := K) _ _ _).trans ?_
  apply FinDist.expect_congr
  rintro ⟨a, wa⟩ ha hwa
  have hca : (π₁ e (G₁.infoAt e y)).Charges a := ⟨wa, ha, hwa⟩
  refine (FinDist.expect_map (K := K) (V := K) _ _ _).trans ?_
  change ((G₁.land e y a).map fun x' => ((x', r, .idle) : ClockState X₁ X₂)).expect _ = _
  refine (FinDist.expect_map (K := K) (V := K) _ _ _).trans ?_
  rw [FinDist.expect_map (V := K)]
  apply FinDist.expect_congr
  rintro ⟨x', wx⟩ hx hwx
  have hmv : G₁.IsMove ⟨x₁, e, y, a, x'⟩ := ⟨hcp, hπ₁ _ _ _ hca, ⟨wx, hx, hwx⟩⟩
  have hl := hc₁.laws _ hmv
  congr 1
  show WaitLaw.discount ω χ (if inst₁ x₁ then NoWait.noWait
      else clockLaw (rateAt G₁ Λ₁ x₁ + rateAt G₂ Λ₂ r))
    = WaitLaw.discount ω χ (G₁.hold ⟨x₁, e, y, a, x'⟩)
  rw [hl, hr₂, add_zero]
  simp only [rateAt, ht]
  rfl

omit [IsStrictOrderedRing K] in
/-- The lift of the product of two profiles that charge menu actions only charges menu actions
only.

* `S₁`, `S₂`, `X₁`, `X₂`: the signatures and the states of the two components
* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`: an ordered field
* `G₁`, `G₂`: the two forms, with the finite laws of waits
* `μ`: the mover of component 2 whose information a mover of the product reads there
* `κ`: the matching: the mover of the product that owns an event type of component 2
* `Λ₁`, `Λ₂`: the rates of the two components at their states
* `inst₁`, `inst₂`: the instant states of the two components
* `π₁`, `π₂`: the profiles of the two components
* `h₁`, `h₂`: both charge menu actions only

The result is `(P.lift (Profile.par S₁ S₂ κ π₁ π₂)).OnMenu P` for the clock product `P`. -/
theorem parC_lift_par_onMenu {π₁ : Profile S₁ K} {π₂ : Profile S₂ K} (h₁ : π₁.OnMenu)
    (h₂ : π₂.OnMenu) :
    ((parC G₁ G₂ μ κ clockLaw Λ₁ inst₁ Λ₂ inst₂).lift (Profile.par S₁ S₂ κ π₁ π₂)).OnMenu
      (parC G₁ G₂ μ κ clockLaw Λ₁ inst₁ Λ₂ inst₂) := by
  rintro (e | e) y a ha
  · obtain ⟨b, hb, rfl⟩ := FinDist.charges_map_iff.1 ha
    exact List.mem_map.2 ⟨b, h₁ _ _ _ hb, rfl⟩
  · obtain ⟨b, hb, rfl⟩ := FinDist.charges_map_iff.1 ha
    exact List.mem_map.2 ⟨b, h₂ _ _ _ hb, rfl⟩

omit [IsStrictOrderedRing K] in
/-- **The capability below a pair whose second state is terminal**: that of component 1 below
its state if the second state is in the second goal, else 0.

* `S₁`, `S₂`, `X₁`, `X₂`: the signatures and the states of the two components
* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`: an ordered field
* `G₁`, `G₂`: the two forms, with the finite laws of waits
* `μ`: the mover of component 2 whose information a mover of the product reads there
* `κ`: the matching: the mover of the product that owns an event type of component 2
* `Λ₁`, `Λ₂`: the rates of the two components at their states
* `inst₁`, `inst₂`: the instant states of the two components
* `hm`: every owner of a draw of `G₂` is matched back to itself (`ParMatched`)
* `hc₁`, `hc₂`: `G₁`, `G₂` are components of the clock product (`ClockForm`) with these rates
  and instants
* `π₁`, `π₂`: the profiles of the two components
* `hπ₁`, `hπ₂`: both are policies
* `ω`: the discount rate
* `χ`: the factor of a fixed duration
* `g₁`, `g₂`: the goals of the two components
* `r`: the state of component 2
* `hr`: `r` is terminal
* `u`: the state of component 1

The result is `gacBelow (g₁ ∧ g₂) (u, r, idle) = if g₂ r then gacBelow₁ g₁ u else 0`, with the
standard weight `WaitLaw.discount ω χ` and the continuation 0, by induction on the rank of `u`. -/
theorem parC_gacBelow_terminal_right (hm : ParMatched G₂ μ κ) (hc₁ : G₁.ClockForm Λ₁ inst₁)
    (hc₂ : G₂.ClockForm Λ₂ inst₂) {π₁ : Profile S₁ K} {π₂ : Profile S₂ K} (hπ₁ : π₁.IsPolicy)
    (hπ₂ : π₂.IsPolicy) (ω : K) (χ : K → K) (g₁ : X₁ → Bool) (g₂ : X₂ → Bool) {r : X₂}
    (hr : G₂.isTerminal r = true) (u : X₁) :
    (parC G₁ G₂ μ κ clockLaw Λ₁ inst₁ Λ₂ inst₂).gacBelow
        ((parC G₁ G₂ μ κ clockLaw Λ₁ inst₁ Λ₂ inst₂).weight (WaitLaw.discount ω χ))
        ((parC G₁ G₂ μ κ clockLaw Λ₁ inst₁ Λ₂ inst₂).lift (Profile.par S₁ S₂ κ π₁ π₂))
        (fun x => g₁ x.1 && g₂ x.2.1) (fun _ => 0) (u, r, .idle)
      = if g₂ r then G₁.gacBelow (G₁.weight (WaitLaw.discount ω χ)) (G₁.lift π₁) g₁ (fun _ => 0) u
        else 0 := by
  have hRP := parC_rankLaw G₁ G₂ μ κ clockLaw Λ₁ inst₁ Λ₂ inst₂ hm hc₁.wf.rank_lt hc₂.wf.rank_lt
  have hσP := parC_lift_par_onMenu (G₁ := G₁) (G₂ := G₂) (μ := μ) (κ := κ) (Λ₁ := Λ₁)
    (inst₁ := inst₁) (Λ₂ := Λ₂) (inst₂ := inst₂) hπ₁.onMenu hπ₂.onMenu
  have hσ₁ : (G₁.lift π₁).OnMenu G₁ := fun e y a h => hπ₁.onMenu e _ a h
  suffices key : ∀ n (u : X₁), G₁.rank u = n →
      (parC G₁ G₂ μ κ clockLaw Λ₁ inst₁ Λ₂ inst₂).gacBelow
        ((parC G₁ G₂ μ κ clockLaw Λ₁ inst₁ Λ₂ inst₂).weight (WaitLaw.discount ω χ))
        ((parC G₁ G₂ μ κ clockLaw Λ₁ inst₁ Λ₂ inst₂).lift (Profile.par S₁ S₂ κ π₁ π₂))
        (fun x => g₁ x.1 && g₂ x.2.1) (fun _ => 0) (u, r, .idle)
      = if g₂ r then G₁.gacBelow (G₁.weight (WaitLaw.discount ω χ)) (G₁.lift π₁) g₁ (fun _ => 0) u
        else 0 from key _ u rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro u hu
    rw [gacBelow_eq _ hRP _ _ hσP, gacBelow_eq _ hc₁.wf.rank_lt _ _ hσ₁,
      parC_moveLawAt_expect_terminal_right hc₁ hπ₁.onMenu hr ω χ u]
    simp only [ite_self, zero_add]
    cases h₂r : g₂ r
    · simp only [Bool.false_eq_true, ↓reduceIte]
      refine (FinDist.expect_congr _ _ (fun _ => 0) ?_).trans (by simp [FinDist.expect])
      rintro ⟨m, wm⟩ hmm hw
      obtain ⟨hsrc, hmv, -⟩ := G₁.moveLawAt_charges hσ₁ ⟨wm, hmm, hw⟩
      have hlt : G₁.rank m.dst < n := hu ▸ hsrc ▸ hc₁.wf.rank_lt m hmv
      show (if (G₁.wp m.e m.y && (g₁ m.dst && g₂ r)) = true then 1 else _) = 0
      rw [ih _ hlt m.dst rfl, h₂r]
      simp
    · simp only [↓reduceIte]
      apply FinDist.expect_congr
      rintro ⟨m, wm⟩ hmm hw
      obtain ⟨hsrc, hmv, -⟩ := G₁.moveLawAt_charges hσ₁ ⟨wm, hmm, hw⟩
      have hlt : G₁.rank m.dst < n := hu ▸ hsrc ▸ hc₁.wf.rank_lt m hmv
      show (if (G₁.wp m.e m.y && (g₁ m.dst && g₂ r)) = true then 1 else _)
        = if (G₁.wp m.e m.y && g₁ m.dst) = true then 1 else _
      rw [ih _ hlt m.dst rfl, h₂r, Bool.and_true]
      simp only [↓reduceIte]

set_option linter.unusedSectionVars false in
/-- **a terminal second component**: at a pair whose second state is terminal the capability of a
pair goal is that of the first goal if the second state is in the second goal, else 0

* `S₁`, `S₂`, `X₁`, `X₂`: the signatures and the states of the two components
* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: an ordered field
* `G₁`, `G₂`: the two forms, with the finite laws of waits
* `μ`: the mover of component 2 whose information a mover of the product reads there
* `κ`: the matching: the mover of the product that owns an event type of component 2
* `Λ₁`, `Λ₂`: the rates of the two components at their states
* `inst₁`, `inst₂`: the instant states of the two components
* `hμ`: `μ` and `κ` are a matching of the movers (`GameSig.IsMatching`)
* `hm`: every owner of a draw of `G₂` is matched back to itself (`ParMatched`)
* `hc₁`, `hc₂`: `G₁`, `G₂` are components of the clock product (`ClockForm`) with these rates
  and instants
* `π₁`, `π₂`: the profiles of the two components
* `hπ₁`, `hπ₂`: both are policies
* `ω`: the discount rate
* `χ`: the factor of a fixed duration
* `g₁`, `g₂`: the goals of the two components
* `x₁`: the state of component 1
* `r`: the state of component 2
* `hr`: `r` is terminal

The result is the equation of GAC of `g₁ ∧ g₂` at `(x₁, r, idle)` under the product profile with
GAC of `g₁` at `x₁` if `g₂ r`, else 0 (proved).
Here GAC is taken with the standard weight `WaitLaw.discount ω χ` and the continuation 0,
under `π₁`, `π₂` and the product profile `Profile.par S₁ S₂ κ π₁ π₂`. -/
theorem parC_gac_terminal_right (hμ : GameSig.IsMatching S₁ S₂ μ κ) (hm : ParMatched G₂ μ κ)
    (hc₁ : G₁.ClockForm Λ₁ inst₁) (hc₂ : G₂.ClockForm Λ₂ inst₂) {π₁ : Profile S₁ K}
    {π₂ : Profile S₂ K} (hπ₁ : π₁.IsPolicy) (hπ₂ : π₂.IsPolicy) (ω : K) (χ : K → K) (g₁ : X₁ → Bool)
    (g₂ : X₂ → Bool) (x₁ : X₁) (r : X₂) (hr : G₂.isTerminal r = true) :
    (parC G₁ G₂ μ κ clockLaw Λ₁ inst₁ Λ₂ inst₂).gac
        ((parC G₁ G₂ μ κ clockLaw Λ₁ inst₁ Λ₂ inst₂).weight (WaitLaw.discount ω χ))
        ((parC G₁ G₂ μ κ clockLaw Λ₁ inst₁ Λ₂ inst₂).lift (Profile.par S₁ S₂ κ π₁ π₂))
        (fun x => g₁ x.1 && g₂ x.2.1) (fun _ => 0) (x₁, r, .idle)
      = if g₂ r then G₁.gac (G₁.weight (WaitLaw.discount ω χ)) (G₁.lift π₁) g₁ (fun _ => 0) x₁
        else 0 := by
  have _hμ := hμ
  unfold gac
  rw [parC_gacBelow_terminal_right hm hc₁ hc₂ hπ₁ hπ₂ ω χ g₁ g₂ hr x₁]
  cases h₁ : g₁ x₁ <;> cases h₂ : g₂ r <;> simp [h₁, h₂]

omit [IsStrictOrderedRing K] in
/-- **The draws of the clock product at a pair where component 2 alone is an instant** are those
of component 2, tagged `inr`: the expectation of every function over them.

* `S₁`, `S₂`, `X₁`, `X₂`: the signatures and the states of the two components
* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`: an ordered field
* `G₁`, `G₂`: the two forms, with the finite laws of waits
* `μ`: the mover of component 2 whose information a mover of the product reads there
* `κ`: the matching: the mover of the product that owns an event type of component 2
* `Λ₁`, `Λ₂`: the rates of the two components at their states
* `inst₁`, `inst₂`: the instant states of the two components
* `x₁`, `x₂`: the states of the two components
* `h₁`: `x₁` is not an instant state that is not terminal
* `h₂`: `x₂` is an instant state that is not terminal
* `F`: the function integrated

The result is the equation of the expectation of `F` over the pre-event law of the product at
`(x₁, x₂, idle)` with that of `F (inr e, (x₁, y, idle))` over component 2's at `x₂`. -/
theorem parC_pre_expect_instant_right {x₁ : X₁} {x₂ : X₂}
    (h₁ : (inst₁ x₁ && !G₁.isTerminal x₁) = false) (h₂ : (inst₂ x₂ && !G₂.isTerminal x₂) = true)
    (F : (S₁.E ⊕ S₂.E) × ClockState X₁ X₂ → K) :
    ((parC G₁ G₂ μ κ clockLaw Λ₁ inst₁ Λ₂ inst₂).pre (x₁, x₂, .idle)).expect F
      = (G₂.pre x₂).expect fun p => F (.inr p.1, (x₁, p.2, .idle)) := by
  generalize hd : (parC G₁ G₂ μ κ clockLaw Λ₁ inst₁ Λ₂ inst₂).pre (x₁, x₂, .idle) = d
  simp only [parC, h₁, h₂, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hd
  subst hd
  exact FinDist.expect_map _ _ _

omit [IsStrictOrderedRing K] in
/-- **The weighted move law of the clock product at a pair where component 2 alone is an
instant** is component 2's, embedded: the expectation of every function over them.

* `S₁`, `S₂`, `X₁`, `X₂`: the signatures and the states of the two components
* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`: an ordered field
* `G₁`, `G₂`: the two forms, with the finite laws of waits
* `μ`: the mover of component 2 whose information a mover of the product reads there
* `κ`: the matching: the mover of the product that owns an event type of component 2
* `Λ₁`, `Λ₂`: the rates of the two components at their states
* `inst₁`, `inst₂`: the instant states of the two components
* `hm`: every owner of a draw of `G₂` is matched back to itself (`ParMatched`)
* `hc₂`: `G₂` is a component of the clock product with the rates `Λ₂` and the instants `inst₂`
* `π₁`, `π₂`: the profiles of the two components
* `hπ₂`: `π₂` charges menu actions only
* `x₁`, `x₂`: the states of the two components
* `h₁`: `x₁` is not an instant state that is not terminal
* `h₂`: `x₂` is an instant state that is not terminal
* `ω`: the discount rate
* `χ`: the factor of a fixed duration
* `F`: the function integrated

The result is the equation of the expectation of `F` over the move law of the product at
`(x₁, x₂, idle)`, weighted by `WaitLaw.discount ω χ`, under the product profile, with that of `F`
of the embedded move over component 2's at `x₂`, under `π₂`. -/
theorem parC_moveLawAt_expect_instant_right (hm : ParMatched G₂ μ κ)
    (hc₂ : G₂.ClockForm Λ₂ inst₂) {π₁ : Profile S₁ K} {π₂ : Profile S₂ K} (hπ₂ : π₂.OnMenu)
    {x₁ : X₁} {x₂ : X₂} (h₁ : (inst₁ x₁ && !G₁.isTerminal x₁) = false)
    (h₂ : (inst₂ x₂ && !G₂.isTerminal x₂) = true) (ω : K) (χ : K → K)
    (F : Move (GameSig.par S₁ S₂ κ) (ClockState X₁ X₂) → K) :
    ((parC G₁ G₂ μ κ clockLaw Λ₁ inst₁ Λ₂ inst₂).moveLawAt
        ((parC G₁ G₂ μ κ clockLaw Λ₁ inst₁ Λ₂ inst₂).weight (WaitLaw.discount ω χ))
        ((parC G₁ G₂ μ κ clockLaw Λ₁ inst₁ Λ₂ inst₂).lift (Profile.par S₁ S₂ κ π₁ π₂))
        (x₁, x₂, .idle)).expect F
      = (G₂.moveLawAt (G₂.weight (WaitLaw.discount ω χ)) (G₂.lift π₂) x₂).expect fun m =>
          F ⟨(x₁, m.src, .idle), .inr m.e, (x₁, m.y, .idle), .inr m.a, (x₁, m.dst, .idle)⟩ := by
  have hi : inst₂ x₂ = true := by
    simp only [Bool.and_eq_true] at h₂
    exact h₂.1
  unfold moveLawAt moveLaw
  refine (FinDist.expect_reweight (K := K) (V := K) _ _ _).trans ?_
  refine (FinDist.expect_bind (K := K) (V := K) _ _ _).trans ?_
  rw [FinDist.expect_reweight (V := K), FinDist.expect_bind (V := K)]
  refine (parC_pre_expect_instant_right h₁ h₂ _).trans ?_
  apply FinDist.expect_congr
  rintro ⟨⟨e, y⟩, wp⟩ hp hw
  have hcp : (G₂.pre x₂).Charges (e, y) := ⟨wp, hp, hw⟩
  refine (FinDist.expect_bind (K := K) (V := K) _ _ _).trans ?_
  rw [FinDist.expect_bind (V := K)]
  change ((π₂ e (G₂.info (μ (κ (S₂.owner e))) y)).map Sum.inr).expect _ = _
  rw [hm _ _ hcp]
  refine (FinDist.expect_map (K := K) (V := K) _ _ _).trans ?_
  apply FinDist.expect_congr
  rintro ⟨a, wa⟩ ha hwa
  have hca : (π₂ e (G₂.infoAt e y)).Charges a := ⟨wa, ha, hwa⟩
  refine (FinDist.expect_map (K := K) (V := K) _ _ _).trans ?_
  change ((G₂.land e y a).map fun x' => ((x₁, x', .idle) : ClockState X₁ X₂)).expect _ = _
  refine (FinDist.expect_map (K := K) (V := K) _ _ _).trans ?_
  rw [FinDist.expect_map (V := K)]
  apply FinDist.expect_congr
  rintro ⟨x', wx⟩ hx hwx
  have hmv : G₂.IsMove ⟨x₂, e, y, a, x'⟩ := ⟨hcp, hπ₂ _ _ _ hca, ⟨wx, hx, hwx⟩⟩
  have hl := hc₂.laws _ hmv
  congr 1
  show WaitLaw.discount ω χ (if inst₂ x₂ then NoWait.noWait
      else clockLaw (rateAt G₁ Λ₁ x₁ + rateAt G₂ Λ₂ x₂))
    = WaitLaw.discount ω χ (G₂.hold ⟨x₂, e, y, a, x'⟩)
  rw [hl]
  simp only [hi, ↓reduceIte]

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- The capability below a terminal state, with the continuation 0, is 0 (a helper of this file).

* `S`, `X`: the signature and the states
* `K`: the scalars
* `[Field K]`: a field
* `G`: the form
* `hG`: the rank law of `G`
* `w`: the weight of every move
* `σ`: the state policy
* `hσ`: `σ` charges menu actions only
* `g`: the goal
* `x`: the state
* `hx`: `x` is terminal

The result is `G.gacBelow w σ g (fun _ => 0) x = 0`. -/
private theorem parSGC_gacBelow_terminal {S : GameSig} {X : Type} {G : EventGameForm S X K}
    (hG : G.RankLaw) (w : Move S X → K) (σ : StatePolicy S X K) (hσ : σ.OnMenu G) (g : X → Bool)
    {x : X} (hx : G.isTerminal x = true) : G.gacBelow w σ g (fun _ => 0) x = 0 := by
  rw [gacBelow_eq _ hG _ _ hσ, ite_self, zero_add]
  apply parSGC_expect_nil
  rw [isTerminal, List.isEmpty_iff] at hx
  simp [moveLawAt, moveLaw, FinDist.reweight, FinDist.bind, hx]

/-- **(PE2) a component decided at once**: if component 2 is decided at once at `r` and the first
state is not an instant (no event of duration 0 is pending), the capabilities multiply, for every
first goal

* `S₁`, `S₂`, `X₁`, `X₂`: the signatures and the states of the two components
* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: an ordered field
* `G₁`, `G₂`: the two forms, with the finite laws of waits
* `μ`: the mover of component 2 whose information a mover of the product reads there
* `κ`: the matching: the mover of the product that owns an event type of component 2
* `Λ₁`, `Λ₂`: the rates of the two components at their states
* `inst₁`, `inst₂`: the instant states of the two components
* `hμ`: `μ` and `κ` are a matching of the movers (`GameSig.IsMatching`)
* `hm`: every owner of a draw of `G₂` is matched back to itself (`ParMatched`)
* `hc₁`, `hc₂`: `G₁`, `G₂` are components of the clock product (`ClockForm`) with these rates
  and instants
* `π₁`, `π₂`: the profiles of the two components
* `hπ₁`, `hπ₂`: both are policies
* `g₁`, `g₂`: the goals of the two components
* `r`: the state of component 2
* `hr`: `G₂` is decided at once at `r` for `g₂` (`DecidedAtOnce`)
* `x₁`: the state of component 1
* `hx₁`: `x₁` is not an instant state
* `ω`: the discount rate
* `χ`: the factor of a fixed duration

The result is `GAC(g₁ ∧ g₂, (x₁, r, idle)) = GAC₁(g₁, x₁) · GAC₂(g₂, r)` (proved).
Here GAC is taken with the standard weight `WaitLaw.discount ω χ` and the continuation 0,
under `π₁`, `π₂` and the product profile `Profile.par S₁ S₂ κ π₁ π₂`. -/
theorem parC_gac_decided (hμ : GameSig.IsMatching S₁ S₂ μ κ) (hm : ParMatched G₂ μ κ)
    (hc₁ : G₁.ClockForm Λ₁ inst₁) (hc₂ : G₂.ClockForm Λ₂ inst₂) {π₁ : Profile S₁ K}
    {π₂ : Profile S₂ K} (hπ₁ : π₁.IsPolicy) (hπ₂ : π₂.IsPolicy) (g₁ : X₁ → Bool) {g₂ : X₂ → Bool}
    {r : X₂} (hr : G₂.DecidedAtOnce inst₂ g₂ r) {x₁ : X₁} (hx₁ : inst₁ x₁ = false) (ω : K)
    (χ : K → K) :
    (parC G₁ G₂ μ κ clockLaw Λ₁ inst₁ Λ₂ inst₂).gac
        ((parC G₁ G₂ μ κ clockLaw Λ₁ inst₁ Λ₂ inst₂).weight (WaitLaw.discount ω χ))
        ((parC G₁ G₂ μ κ clockLaw Λ₁ inst₁ Λ₂ inst₂).lift (Profile.par S₁ S₂ κ π₁ π₂))
        (fun x => g₁ x.1 && g₂ x.2.1) (fun _ => 0) (x₁, r, .idle)
      = G₁.gac (G₁.weight (WaitLaw.discount ω χ)) (G₁.lift π₁) g₁ (fun _ => 0) x₁ *
        G₂.gac (G₂.weight (WaitLaw.discount ω χ)) (G₂.lift π₂) g₂ (fun _ => 0) r := by
  have _hμ := hμ
  have hRP := parC_rankLaw G₁ G₂ μ κ clockLaw Λ₁ inst₁ Λ₂ inst₂ hm hc₁.wf.rank_lt hc₂.wf.rank_lt
  have hσP := parC_lift_par_onMenu (G₁ := G₁) (G₂ := G₂) (μ := μ) (κ := κ) (Λ₁ := Λ₁)
    (inst₁ := inst₁) (Λ₂ := Λ₂) (inst₂ := inst₂) hπ₁.onMenu hπ₂.onMenu
  have hσ₂ : (G₂.lift π₂).OnMenu G₂ := fun e y a h => hπ₂.onMenu e _ a h
  have hσ₂' : (G₂.lift π₂).IsPolicyAtDraws G₂ := ⟨hσ₂, fun _ p _ hne => hπ₂.prob p.1 _ hne⟩
  have h₁ : (inst₁ x₁ && !G₁.isTerminal x₁) = false := by simp [hx₁]
  have h₂ : (inst₂ r && !G₂.isTerminal r) = true := by simp [hr.instant, hr.not_terminal]
  -- the capability of the pair below `(x₁, r)`: one move of component 2, then a terminal state
  have hP : (parC G₁ G₂ μ κ clockLaw Λ₁ inst₁ Λ₂ inst₂).gacBelow
        ((parC G₁ G₂ μ κ clockLaw Λ₁ inst₁ Λ₂ inst₂).weight (WaitLaw.discount ω χ))
        ((parC G₁ G₂ μ κ clockLaw Λ₁ inst₁ Λ₂ inst₂).lift (Profile.par S₁ S₂ κ π₁ π₂))
        (fun x => g₁ x.1 && g₂ x.2.1) (fun _ => 0) (x₁, r, .idle)
      = (G₂.moveLawAt (G₂.weight (WaitLaw.discount ω χ)) (G₂.lift π₂) r).expect fun m =>
          if g₂ m.dst then (if g₁ x₁ then 1
            else G₁.gacBelow (G₁.weight (WaitLaw.discount ω χ)) (G₁.lift π₁) g₁ (fun _ => 0) x₁)
          else 0 := by
    rw [gacBelow_eq _ hRP _ _ hσP, ite_self, zero_add,
      parC_moveLawAt_expect_instant_right hm hc₂ hπ₂.onMenu h₁ h₂ ω χ]
    apply FinDist.expect_congr
    rintro ⟨m, wm⟩ hmm hw
    obtain ⟨hsrc, hmv, -⟩ := G₂.moveLawAt_charges hσ₂ ⟨wm, hmm, hw⟩
    have hwp := hc₂.oneMove m hmv
    have ht := hr.lands_terminal m hmv hsrc
    show (if (G₂.wp m.e m.y && (g₁ x₁ && g₂ m.dst)) = true then 1 else _) = _
    rw [parC_gacBelow_terminal_right hm hc₁ hc₂ hπ₁ hπ₂ ω χ g₁ g₂ ht x₁, hwp]
    cases g₁ x₁ <;> cases g₂ m.dst <;> simp
  -- the capability of component 2 below `r`
  have hQ : G₂.gacBelow (G₂.weight (WaitLaw.discount ω χ)) (G₂.lift π₂) g₂ (fun _ => 0) r
      = (G₂.moveLawAt (G₂.weight (WaitLaw.discount ω χ)) (G₂.lift π₂) r).expect fun m =>
          if g₂ m.dst then 1 else 0 := by
    rw [gacBelow_eq _ hc₂.wf.rank_lt _ _ hσ₂, ite_self, zero_add]
    apply FinDist.expect_congr
    rintro ⟨m, wm⟩ hmm hw
    obtain ⟨hsrc, hmv, -⟩ := G₂.moveLawAt_charges hσ₂ ⟨wm, hmm, hw⟩
    have ht := hr.lands_terminal m hmv hsrc
    show (if (G₂.wp m.e m.y && g₂ m.dst) = true then 1 else _) = _
    rw [hc₂.oneMove m hmv, parSGC_gacBelow_terminal hc₂.wf.rank_lt _ _ hσ₂ _ ht]
    cases g₂ m.dst <;> simp
  -- a goal kept by every move from `r` is reached with the weight 1
  have hone : g₂ r = true → (G₂.moveLawAt (G₂.weight (WaitLaw.discount ω χ)) (G₂.lift π₂)
      r).expect (fun m => if g₂ m.dst then (1 : K) else 0) = 1 := by
    intro hg
    unfold moveLawAt
    rw [FinDist.expect_reweight, FinDist.expect_congr _ _ (fun _ => (1 : K)),
      ← FinDist.mass_eq_expect]
    · exact (G₂.moveLaw_isProb hc₂.wf hσ₂' hr.not_terminal).2
    · rintro ⟨m, wm⟩ hmm hw
      obtain ⟨hsrc, hmv, -⟩ := G₂.moveLaw_charges hσ₂ ⟨wm, hmm, hw⟩
      have hl := hc₂.laws _ hmv
      rw [hsrc, hr.instant] at hl
      simp only [hr.goal_kept hg m hmv hsrc, ↓reduceIte, smul_eq_mul, mul_one]
      show WaitLaw.discount ω χ (G₂.hold m) = 1
      rw [hl]
      exact discount_none ω χ
  unfold gac
  rw [hP, hQ]
  have hlin : ∀ c : K, (G₂.moveLawAt (G₂.weight (WaitLaw.discount ω χ)) (G₂.lift π₂) r).expect
      (fun m => if g₂ m.dst then c else 0)
      = c * (G₂.moveLawAt (G₂.weight (WaitLaw.discount ω χ)) (G₂.lift π₂) r).expect
        (fun m => if g₂ m.dst then 1 else 0) := by
    intro c
    rw [← parSGC_expect_mul_left]
    congr 1
    funext m
    split_ifs <;> simp
  cases h₁x : g₁ x₁ <;> cases h₂r : g₂ r <;>
    simp only [h₁x, h₂r, Bool.false_and, Bool.true_and, Bool.false_eq_true, ↓reduceIte, one_mul,
      mul_one]
  · exact hlin _
  · rw [hlin, hone h₂r, mul_one]

end Capabilities

section Pairs

variable [Field K] [LinearOrder K] [IsStrictOrderedRing K] {G₁ : EventGameForm S₁ X₁ K}
  {G₂ : EventGameForm S₂ X₂ K} {μ : S₁.M → S₂.M} {κ : S₂.M → S₁.M} {Λ₁ : X₁ → K}
  {inst₁ : X₁ → Bool} {Λ₂ : X₂ → K} {inst₂ : X₂ → Bool} {π₁ : Profile S₁ K}
  {π₂ : Profile S₂ K} {ω : K} {χ : K → K}

/- In this section: `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`, an ordered field;
`G₁`, `G₂` the two forms; `μ`, `κ` the mover read in component 2 and the matching; `Λ₁`, `Λ₂` the
rates and `inst₁`, `inst₂` the instant states of the two components; `π₁`, `π₂` the profiles of
the two components; `ω` the discount rate and `χ` the factor of a fixed duration.  The notation:
`𝒫` is the clock product `parC G₁ G₂ μ κ clockLaw Λ₁ inst₁ Λ₂ inst₂`, `𝒲` its standard weight
`WaitLaw.discount ω χ`, `𝒮` the lift of the product profile `Profile.par S₁ S₂ κ π₁ π₂`, and `𝒱`
its capability (`gac`) under these; `ℳ₁`, `ℳ₂` are the move laws of the components under the
lifts of `π₁`, `π₂`, and `𝒞₁`, `𝒞₂` their capabilities with the standard weight. -/

local notation "𝒫" => parC G₁ G₂ μ κ clockLaw Λ₁ inst₁ Λ₂ inst₂
local notation "𝒲" => EventGameForm.weight 𝒫 (WaitLaw.discount ω χ)
local notation "𝒮" => EventGameForm.lift 𝒫 (Profile.par S₁ S₂ κ π₁ π₂)
local notation "𝒱" => EventGameForm.gac 𝒫 𝒲 𝒮
local notation "ℳ₁" => EventGameForm.moveLaw G₁ (EventGameForm.lift G₁ π₁)
local notation "ℳ₂" => EventGameForm.moveLaw G₂ (EventGameForm.lift G₂ π₂)
local notation "𝒞₁" => EventGameForm.gac G₁ (EventGameForm.weight G₁ (WaitLaw.discount ω χ))
  (EventGameForm.lift G₁ π₁)
local notation "𝒞₂" => EventGameForm.gac G₂ (EventGameForm.weight G₂ (WaitLaw.discount ω χ))
  (EventGameForm.lift G₂ π₂)

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- The expectation over the move law as the iterated expectation over the pre-event draw, the
action and the landing state (a helper of this file).

* `[Field K]`: `K` is a field
* `S`, `X`: the signature and the states
* `K`: the scalars, with `[Field K]`
* `G`: the form
* `σ`: the state policy
* `x`: the state
* `F`: the function of a move integrated

The result is `E_{moveLaw σ x}[F] = E_{pre x}[E_{σ e y}[E_{land e y a}[F ⟨x, e, y, a, x'⟩]]]`. -/
private theorem parSGC_moveLaw_expect {S : GameSig} {X : Type} (G : EventGameForm S X K)
    (σ : StatePolicy S X K) (x : X) (F : Move S X → K) :
    (G.moveLaw σ x).expect F = (G.pre x).expect fun p => (σ p.1 p.2).expect fun a =>
      (G.land p.1 p.2 a).expect fun x' => F ⟨x, p.1, p.2, a, x'⟩ := by
  unfold moveLaw
  rw [FinDist.expect_bind]
  congr 1
  funext p
  rw [FinDist.expect_bind]
  congr 1
  funext a
  rw [FinDist.expect_map]

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- A state whose pre-event law charges a draw is not terminal (a helper of this file).

* `[Field K]`: `K` is a field
* `S`, `X`: the signature and the states
* `K`: the scalars, with `[Field K]`
* `G`: the form
* `x`: the state
* `p`: the draw
* `h`: the pre-event law of `G` at `x` charges `p`

The result is `G.isTerminal x = false`. -/
private theorem parSGC_not_terminal_of_charges {S : GameSig} {X : Type}
    {G : EventGameForm S X K} {x : X} {p : S.E × X} (h : (G.pre x).Charges p) :
    G.isTerminal x = false := by
  obtain ⟨w, hw, -⟩ := h
  cases hx : (G.pre x).entries with
  | nil => rw [hx] at hw; cases hw
  | cons q l => simp [isTerminal, hx]

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- The standard weight of no wait, written with the class `NoWait`, is 1 (a helper of this
file).

* `[Field K]`: `K` is a field
* `K`: the scalars, with `[Field K]`
* `ω`: the discount rate
* `χ`: the factor of a fixed duration

The result is `WaitLaw.discount ω χ NoWait.noWait = 1`. -/
private theorem parSGC_discount_noWait (ω : K) (χ : K → K) :
    WaitLaw.discount ω χ (NoWait.noWait : WaitLaw K) = 1 := discount_none ω χ

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- The expectation of a constant is the constant times the mass (a helper of this file).

* `[Field K]`: `K` is a field
* `K`: the scalars, with `[Field K]`
* `α`: the points
* `d`: the law
* `t`: the constant

The result is `d.expect (fun _ => t) = t * d.mass`. -/
private theorem parSGC_expect_const {α : Type} (d : FinDist K α) (t : K) :
    (d.expect fun _ => t) = t * d.mass := by
  rw [FinDist.mass_eq_expect, ← parSGC_expect_mul_left]
  simp

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- A constant factor on the right leaves an expectation (a helper of this file).

* `[Field K]`: `K` is a field
* `K`: the scalars, with `[Field K]`
* `α`: the points
* `d`: the law
* `f`: the function integrated
* `t`: the factor

The result is `d.expect (fun a => f a * t) = d.expect f * t`. -/
private theorem parSGC_expect_mul_right {α : Type} (d : FinDist K α) (f : α → K) (t : K) :
    (d.expect fun a => f a * t) = d.expect f * t := by
  rw [mul_comm, ← parSGC_expect_mul_left]
  simp only [mul_comm]

/-- The expectation over a law whose weights are not negative is monotone in the function at the
points listed with a weight that is not 0 (a helper of this file).

* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: `K` is a field; `K` is linearly
  ordered; sums and products in `K` respect the order strictly
* `K`: the scalars, with `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`
* `α`: the points
* `d`: the law
* `hd`: the weights of `d` are not negative
* `f`, `g`: the two functions
* `h`: `f ≤ g` at every point listed with a weight that is not 0

The result is `d.expect f ≤ d.expect g`. -/
private theorem parSGC_expect_mono {α : Type} {d : FinDist K α} (hd : d.NonNeg) {f g : α → K}
    (h : ∀ p ∈ d.entries, p.2 ≠ 0 → f p.1 ≤ g p.1) : d.expect f ≤ d.expect g := by
  unfold FinDist.expect
  apply List.sum_le_sum
  intro p hp
  by_cases hz : p.2 = 0
  · simp [hz]
  · exact smul_le_smul_of_nonneg_left (h p hp hz) (hd p hp)

omit [IsStrictOrderedRing K] in
/-- **One step of a component of the clock product**: below a state, the capability is a factor
times the expectation, under the move law, of the capability at the landing state (a helper of
this file).

* `[Field K]`, `[LinearOrder K]`: `K` is a field; `K` is linearly ordered
* `S`, `X`: the signature and the states of the component
* `K`: the scalars, with `[Field K]`, `[LinearOrder K]`
* `G`: the form
* `Λ`: the rates at the states
* `inst`: the instant states
* `hc`: `G` is a component of the clock product (`ClockForm`) with these rates and instants
* `π`: the profile
* `hπ`: `π` charges menu actions only
* `ω`: the discount rate
* `χ`: the factor of a fixed duration
* `g`: the goal
* `x`: the state

The result is `gacBelow g x = k * E_{moveLaw x}[gac g m.dst]`, with `k = 1` at an instant state
that is not terminal and `k = rateAt x / (rateAt x + ω)` else, for the standard weight
`WaitLaw.discount ω χ` and the continuation 0. -/
private theorem parSGC_comp_gacBelow {S : GameSig} {X : Type} {G : EventGameForm S X K}
    {Λ : X → K} {inst : X → Bool} (hc : G.ClockForm Λ inst) {π : Profile S K} (hπ : π.OnMenu)
    (ω : K) (χ : K → K) (g : X → Bool) (x : X) :
    G.gacBelow (G.weight (WaitLaw.discount ω χ)) (G.lift π) g (fun _ => 0) x
      = (if (inst x && !G.isTerminal x) then 1 else rateAt G Λ x / (rateAt G Λ x + ω)) *
        (G.moveLaw (G.lift π) x).expect fun m =>
          G.gac (G.weight (WaitLaw.discount ω χ)) (G.lift π) g (fun _ => 0) m.dst := by
  have hσ : (G.lift π).OnMenu G := fun e y a h => hπ e _ a h
  rw [gacBelow_eq _ hc.wf.rank_lt _ _ hσ, ite_self, zero_add, moveLawAt,
    FinDist.expect_reweight, ← parSGC_expect_mul_left]
  apply FinDist.expect_congr
  rintro ⟨m, wm⟩ hmm hw
  obtain ⟨hsrc, hmv, -⟩ := G.moveLaw_charges hσ ⟨wm, hmm, hw⟩
  have ht : G.isTerminal x = false := by
    rw [← hsrc]
    exact parSGC_not_terminal_of_charges hmv.1
  have hl := hc.laws _ hmv
  have hwp := hc.oneMove m hmv
  show WaitLaw.discount ω χ (G.hold m) • (if (G.wp m.e m.y && g m.dst) = true then (1 : K)
    else G.gacBelow (G.weight (WaitLaw.discount ω χ)) (G.lift π) g (fun _ => 0) m.dst) = _
  rw [hl, hwp, Bool.true_and, hsrc, smul_eq_mul]
  unfold gac
  cases hi : inst x
  · simp only [ht, rateAt, Bool.false_and, Bool.false_eq_true, ↓reduceIte, discount_clockLaw]
  · simp only [ht, Bool.not_false, Bool.and_self, ↓reduceIte, parSGC_discount_noWait]

omit [IsStrictOrderedRing K] in
/-- The rate of a component of the clock product at a state that is not an instant state that is
not terminal: 0 at a terminal state, else positive (a helper of this file).

* `[Field K]`, `[LinearOrder K]`: `K` is a field; `K` is linearly ordered
* `S`, `X`: the signature and the states of the component
* `K`: the scalars, with `[Field K]`, `[LinearOrder K]`
* `G`: the form
* `Λ`: the rates at the states
* `inst`: the instant states
* `hc`: `G` is a component of the clock product (`ClockForm`) with these rates and instants
* `x`: the state
* `h`: `x` is not an instant state that is not terminal

The result is that `x` is terminal with `rateAt x = 0`, or `x` is not terminal, not an instant
state, and `0 < rateAt x`. -/
private theorem parSGC_rate_cases {S : GameSig} {X : Type} {G : EventGameForm S X K}
    {Λ : X → K} {inst : X → Bool} (hc : G.ClockForm Λ inst) {x : X}
    (h : (inst x && !G.isTerminal x) = false) :
    (G.isTerminal x = true ∧ rateAt G Λ x = 0) ∨
      (G.isTerminal x = false ∧ inst x = false ∧ 0 < rateAt G Λ x) := by
  cases ht : G.isTerminal x
  · have hi : inst x = false := by simpa [ht] using h
    exact Or.inr ⟨rfl, hi, by simpa [rateAt, ht] using hc.rate_pos x hi ht⟩
  · exact Or.inl ⟨rfl, by simp [rateAt, ht]⟩

omit [IsStrictOrderedRing K] in
/-- **A draw of component 1 at an idle pair**: the part of one step of the product's capability
below `(x₁, x₂, idle)` that follows the draw `(inl e, (y, x₂, idle))` is the product's weight of
the wait times component 1's part, with the capability of the pair goal at the landing pair (a
helper of this file).

* `[Field K]`, `[LinearOrder K]`: `K` is a field; `K` is linearly ordered
* `S₁`, `S₂`, `X₁`, `X₂`: the signatures and the states of the two components
* `K`: the scalars, with `[Field K]`, `[LinearOrder K]`
* `G₁`, `G₂`: the two forms
* `μ`: the mover of component 2 whose information a mover of the product reads there
* `κ`: the matching: the mover of the product that owns an event type of component 2
* `Λ₁`, `Λ₂`: the rates of the two components at their states
* `inst₁`, `inst₂`: the instant states of the two components
* `π₁`, `π₂`: the profiles of the two components
* `ω`: the discount rate
* `χ`: the factor of a fixed duration
* `hc₁`: `G₁` is a component of the clock product with the rates `Λ₁` and the instants `inst₁`
* `hπ₁`: `π₁` charges menu actions only
* `γ`: the pair goal, as a function of the two states
* `x₁`, `x₂`: the states of the two components
* `e`, `y`: the event type and the pre-event state of component 1's draw
* `hcp`: the pre-event law of `G₁` at `x₁` charges `(e, y)`

The result is the equation of the expectation, over the product's actions and landings after the
draw, of the weight times 1 at a hit or the capability below the landing state, with
`WaitLaw.discount ω χ` of the product's wait at `(x₁, x₂)` times the expectation of `𝒱` at
`(x', x₂, idle)` over component 1's actions and landing states `x'`. -/
private theorem parSGC_inner_left (hc₁ : G₁.ClockForm Λ₁ inst₁) (hπ₁ : π₁.OnMenu)
    (γ : X₁ → X₂ → Bool) {x₁ : X₁} (x₂ : X₂) {e : S₁.E} {y : X₁}
    (hcp : (G₁.pre x₁).Charges (e, y)) :
    ((𝒮) (.inl e) (y, x₂, .idle)).expect (fun a =>
      ((𝒫).land (.inl e) (y, x₂, .idle) a).expect fun x' =>
        (𝒲) ⟨(x₁, x₂, .idle), .inl e, (y, x₂, .idle), a, x'⟩ •
          (if (𝒫).hit (fun x => γ x.1 x.2.1) ⟨(x₁, x₂, .idle), .inl e, (y, x₂, .idle), a, x'⟩
            then 1 else gacBelow 𝒫 𝒲 𝒮 (fun x => γ x.1 x.2.1) (fun _ => 0) x'))
      = WaitLaw.discount ω χ (if inst₁ x₁ then NoWait.noWait
          else clockLaw (rateAt G₁ Λ₁ x₁ + rateAt G₂ Λ₂ x₂)) *
        (G₁.lift π₁ e y).expect fun a => (G₁.land e y a).expect fun x' =>
          𝒱 (fun x => γ x.1 x.2.1) (fun _ => 0) (x', x₂, .idle) := by
  change ((π₁ e (G₁.infoAt e y)).map Sum.inl).expect _ = _
  refine (FinDist.expect_map (K := K) (V := K) _ _ _).trans ?_
  refine Eq.trans ?_ (parSGC_expect_mul_left _ _ _)
  apply FinDist.expect_congr
  rintro ⟨a, wa⟩ ha hwa
  have hca : (π₁ e (G₁.infoAt e y)).Charges a := ⟨wa, ha, hwa⟩
  change ((G₁.land e y a).map fun x' => ((x', x₂, .idle) : ClockState X₁ X₂)).expect _ = _
  refine (FinDist.expect_map (K := K) (V := K) _ _ _).trans ?_
  refine Eq.trans ?_ (parSGC_expect_mul_left _ _ _)
  apply FinDist.expect_congr
  rintro ⟨x', wx⟩ hx hwx
  have hmv : G₁.IsMove ⟨x₁, e, y, a, x'⟩ := ⟨hcp, hπ₁ _ _ _ hca, ⟨wx, hx, hwx⟩⟩
  have hwp : G₁.wp e y = true := hc₁.oneMove _ hmv
  show WaitLaw.discount ω χ (if inst₁ x₁ then NoWait.noWait
      else clockLaw (rateAt G₁ Λ₁ x₁ + rateAt G₂ Λ₂ x₂)) •
    (if (G₁.wp e y && γ x' x₂) = true then (1 : K)
      else gacBelow 𝒫 𝒲 𝒮 (fun x => γ x.1 x.2.1) (fun _ => 0) (x', x₂, .idle)) = _
  rw [hwp, Bool.true_and, smul_eq_mul]
  rfl

omit [IsStrictOrderedRing K] in
/-- **A draw of component 2 at an idle pair**: the part of one step of the product's capability
below `(x₁, x₂, idle)` that follows the draw `(inr e, (x₁, y, idle))` is the product's weight of
the wait times component 2's part, with the capability of the pair goal at the landing pair (a
helper of this file).

* `[Field K]`, `[LinearOrder K]`: `K` is a field; `K` is linearly ordered
* `S₁`, `S₂`, `X₁`, `X₂`: the signatures and the states of the two components
* `K`: the scalars, with `[Field K]`, `[LinearOrder K]`
* `G₁`, `G₂`: the two forms
* `μ`: the mover of component 2 whose information a mover of the product reads there
* `κ`: the matching: the mover of the product that owns an event type of component 2
* `Λ₁`, `Λ₂`: the rates of the two components at their states
* `inst₁`, `inst₂`: the instant states of the two components
* `π₁`, `π₂`: the profiles of the two components
* `ω`: the discount rate
* `χ`: the factor of a fixed duration
* `hm`: every owner of a draw of `G₂` is matched back to itself (`ParMatched`)
* `hc₂`: `G₂` is a component of the clock product with the rates `Λ₂` and the instants `inst₂`
* `hπ₂`: `π₂` charges menu actions only
* `γ`: the pair goal, as a function of the two states
* `x₁`, `x₂`: the states of the two components
* `e`, `y`: the event type and the pre-event state of component 2's draw
* `hcp`: the pre-event law of `G₂` at `x₂` charges `(e, y)`

The result is the equation of the expectation, over the product's actions and landings after the
draw, of the weight times 1 at a hit or the capability below the landing state, with
`WaitLaw.discount ω χ` of the product's wait at `(x₁, x₂)` times the expectation of `𝒱` at
`(x₁, x', idle)` over component 2's actions and landing states `x'`. -/
private theorem parSGC_inner_right (hm : ParMatched G₂ μ κ) (hc₂ : G₂.ClockForm Λ₂ inst₂)
    (hπ₂ : π₂.OnMenu) (γ : X₁ → X₂ → Bool) (x₁ : X₁) {x₂ : X₂} {e : S₂.E} {y : X₂}
    (hcp : (G₂.pre x₂).Charges (e, y)) :
    ((𝒮) (.inr e) (x₁, y, .idle)).expect (fun a =>
      ((𝒫).land (.inr e) (x₁, y, .idle) a).expect fun x' =>
        (𝒲) ⟨(x₁, x₂, .idle), .inr e, (x₁, y, .idle), a, x'⟩ •
          (if (𝒫).hit (fun x => γ x.1 x.2.1) ⟨(x₁, x₂, .idle), .inr e, (x₁, y, .idle), a, x'⟩
            then 1 else gacBelow 𝒫 𝒲 𝒮 (fun x => γ x.1 x.2.1) (fun _ => 0) x'))
      = WaitLaw.discount ω χ (if inst₂ x₂ then NoWait.noWait
          else clockLaw (rateAt G₁ Λ₁ x₁ + rateAt G₂ Λ₂ x₂)) *
        (G₂.lift π₂ e y).expect fun a => (G₂.land e y a).expect fun x' =>
          𝒱 (fun x => γ x.1 x.2.1) (fun _ => 0) (x₁, x', .idle) := by
  change ((π₂ e (G₂.info (μ (κ (S₂.owner e))) y)).map Sum.inr).expect _ = _
  rw [hm _ _ hcp]
  refine (FinDist.expect_map (K := K) (V := K) _ _ _).trans ?_
  refine Eq.trans ?_ (parSGC_expect_mul_left _ _ _)
  apply FinDist.expect_congr
  rintro ⟨a, wa⟩ ha hwa
  have hca : (π₂ e (G₂.infoAt e y)).Charges a := ⟨wa, ha, hwa⟩
  change ((G₂.land e y a).map fun x' => ((x₁, x', .idle) : ClockState X₁ X₂)).expect _ = _
  refine (FinDist.expect_map (K := K) (V := K) _ _ _).trans ?_
  refine Eq.trans ?_ (parSGC_expect_mul_left _ _ _)
  apply FinDist.expect_congr
  rintro ⟨x', wx⟩ hx hwx
  have hmv : G₂.IsMove ⟨x₂, e, y, a, x'⟩ := ⟨hcp, hπ₂ _ _ _ hca, ⟨wx, hx, hwx⟩⟩
  have hwp : G₂.wp e y = true := hc₂.oneMove _ hmv
  show WaitLaw.discount ω χ (if inst₂ x₂ then NoWait.noWait
      else clockLaw (rateAt G₁ Λ₁ x₁ + rateAt G₂ Λ₂ x₂)) •
    (if (G₂.wp e y && γ x₁ x') = true then (1 : K)
      else gacBelow 𝒫 𝒲 𝒮 (fun x => γ x.1 x.2.1) (fun _ => 0) (x₁, x', .idle)) = _
  rw [hwp, Bool.true_and, smul_eq_mul]
  rfl

omit [IsStrictOrderedRing K] in
/-- **The second half of a joint instant**: below a state of phase `joint₂ new`, the capability of a
pair goal is the expectation, under component 2's move law, of the capability at the idle pair of
`new` and component 2's landing state (a helper of this file).

* `[Field K]`, `[LinearOrder K]`: `K` is a field; `K` is linearly ordered
* `S₁`, `S₂`, `X₁`, `X₂`: the signatures and the states of the two components
* `K`: the scalars, with `[Field K]`, `[LinearOrder K]`
* `G₁`, `G₂`: the two forms
* `μ`: the mover of component 2 whose information a mover of the product reads there
* `κ`: the matching: the mover of the product that owns an event type of component 2
* `Λ₁`, `Λ₂`: the rates of the two components at their states
* `inst₁`, `inst₂`: the instant states of the two components
* `π₁`, `π₂`: the profiles of the two components
* `ω`: the discount rate
* `χ`: the factor of a fixed duration
* `hm`: every owner of a draw of `G₂` is matched back to itself (`ParMatched`)
* `hc₁`, `hc₂`: `G₁`, `G₂` are components of the clock product (`ClockForm`) with these rates
  and instants
* `hπ₁`, `hπ₂`: `π₁`, `π₂` charge menu actions only
* `γ`: the pair goal, as a function of the two states
* `x₁`: component 1's state before the instant
* `x₂`: the state of component 2
* `new`: component 1's landing state
* `hi`: `x₂` is an instant state

The result is `gacBelow (x₁, x₂, joint₂ new) = E_{ℳ₂ x₂}[𝒱 (new, m.dst, idle)]` for the goal
`γ x.1 x.2.1`, the standard weight `WaitLaw.discount ω χ` and the continuation 0. -/
private theorem parSGC_gacBelow_joint₂ (hm : ParMatched G₂ μ κ) (hc₁ : G₁.ClockForm Λ₁ inst₁)
    (hc₂ : G₂.ClockForm Λ₂ inst₂) (hπ₁ : π₁.OnMenu) (hπ₂ : π₂.OnMenu) (γ : X₁ → X₂ → Bool)
    (x₁ : X₁) {x₂ : X₂} (new : X₁) (hi : inst₂ x₂ = true) :
    gacBelow 𝒫 𝒲 𝒮 (fun x => γ x.1 x.2.1) (fun _ => 0) (x₁, x₂, .joint₂ new)
      = (ℳ₂ x₂).expect fun m => 𝒱 (fun x => γ x.1 x.2.1) (fun _ => 0) (new, m.dst, .idle) := by
  have hRP := parC_rankLaw G₁ G₂ μ κ clockLaw Λ₁ inst₁ Λ₂ inst₂ hm hc₁.wf.rank_lt hc₂.wf.rank_lt
  have hσP := parC_lift_par_onMenu (G₁ := G₁) (G₂ := G₂) (μ := μ) (κ := κ) (Λ₁ := Λ₁)
    (inst₁ := inst₁) (Λ₂ := Λ₂) (inst₂ := inst₂) hπ₁ hπ₂
  rw [gacBelow_eq _ hRP _ _ hσP, ite_self, zero_add, moveLawAt, FinDist.expect_reweight,
    parSGC_moveLaw_expect, parSGC_moveLaw_expect G₂]
  change ((G₂.pre x₂).map fun p => ((Sum.inr p.1 : S₁.E ⊕ S₂.E),
    ((x₁, p.2, .joint₂ new) : ClockState X₁ X₂))).expect _ = _
  refine (FinDist.expect_map (K := K) (V := K) _ _ _).trans ?_
  apply FinDist.expect_congr
  rintro ⟨⟨e, y⟩, wp⟩ hp hw
  have hcp : (G₂.pre x₂).Charges (e, y) := ⟨wp, hp, hw⟩
  change ((π₂ e (G₂.info (μ (κ (S₂.owner e))) y)).map Sum.inr).expect _ = _
  rw [hm _ _ hcp]
  refine (FinDist.expect_map (K := K) (V := K) _ _ _).trans ?_
  apply FinDist.expect_congr
  rintro ⟨a, wa⟩ ha hwa
  have hca : (π₂ e (G₂.infoAt e y)).Charges a := ⟨wa, ha, hwa⟩
  change ((G₂.land e y a).map fun x' => ((new, x', .idle) : ClockState X₁ X₂)).expect _ = _
  refine (FinDist.expect_map (K := K) (V := K) _ _ _).trans ?_
  apply FinDist.expect_congr
  rintro ⟨x', wx⟩ hx hwx
  have hmv : G₂.IsMove ⟨x₂, e, y, a, x'⟩ := ⟨hcp, hπ₂ _ _ _ hca, ⟨wx, hx, hwx⟩⟩
  have hwp : G₂.wp e y = true := hc₂.oneMove _ hmv
  show WaitLaw.discount ω χ (if inst₂ x₂ then NoWait.noWait
      else clockLaw (rateAt G₁ Λ₁ x₁ + rateAt G₂ Λ₂ x₂)) •
    (if (G₂.wp e y && γ new x') = true then (1 : K)
      else gacBelow 𝒫 𝒲 𝒮 (fun x => γ x.1 x.2.1) (fun _ => 0) (new, x', .idle)) = _
  rw [hwp, Bool.true_and, hi]
  simp only [↓reduceIte, parSGC_discount_noWait, one_smul]
  rfl

/-- **One step of the capability of a pair goal on the clock product** at an idle pair: in a joint
instant the iterated expectation under the two move laws; at an instant of one component the
expectation under its move law; in the race of the two clocks the sum of the expectations under
the two move laws with the factors `rateᵢ / (rate₁ + rate₂ + ω)`.

* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: `K` is a field; `K` is linearly
  ordered; sums and products in `K` respect the order strictly
* `S₁`, `S₂`, `X₁`, `X₂`: the signatures and the states of the two components
* `K`: the scalars, with `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`
* `G₁`, `G₂`: the two forms
* `μ`: the mover of component 2 whose information a mover of the product reads there
* `κ`: the matching: the mover of the product that owns an event type of component 2
* `Λ₁`, `Λ₂`: the rates of the two components at their states
* `inst₁`, `inst₂`: the instant states of the two components
* `π₁`, `π₂`: the profiles of the two components
* `ω`: the discount rate
* `χ`: the factor of a fixed duration
* `hm`: every owner of a draw of `G₂` is matched back to itself (`ParMatched`)
* `hc₁`, `hc₂`: `G₁`, `G₂` are components of the clock product (`ClockForm`) with these rates
  and instants
* `hπ₁`, `hπ₂`: `π₁`, `π₂` charge menu actions only
* `γ`: the pair goal, as a function of the two states
* `x₁`, `x₂`: the states of the two components

The result is the equation of the capability below `(x₁, x₂, idle)` of the goal `γ x.1 x.2.1`
with the expression of the four cases, each with the capability at the landing idle pair (the
landing state of a moving component and the state of the other).  Capabilities are taken with
the standard weight `WaitLaw.discount ω χ`, the continuation 0 and the product profile
`Profile.par S₁ S₂ κ π₁ π₂` (lifted); the move laws are those of the lifts of `π₁`, `π₂`. -/
theorem parC_gacBelow_idle (hm : ParMatched G₂ μ κ) (hc₁ : G₁.ClockForm Λ₁ inst₁)
    (hc₂ : G₂.ClockForm Λ₂ inst₂) (hπ₁ : π₁.OnMenu) (hπ₂ : π₂.OnMenu) (γ : X₁ → X₂ → Bool)
    (x₁ : X₁) (x₂ : X₂) :
    gacBelow 𝒫 𝒲 𝒮 (fun x => γ x.1 x.2.1) (fun _ => 0) (x₁, x₂, .idle)
      = if (inst₁ x₁ && !G₁.isTerminal x₁) then
          (if (inst₂ x₂ && !G₂.isTerminal x₂) then
            (ℳ₁ x₁).expect fun m₁ => (ℳ₂ x₂).expect fun m₂ =>
              𝒱 (fun x => γ x.1 x.2.1) (fun _ => 0) (m₁.dst, m₂.dst, .idle)
          else (ℳ₁ x₁).expect fun m => 𝒱 (fun x => γ x.1 x.2.1) (fun _ => 0) (m.dst, x₂, .idle))
        else if (inst₂ x₂ && !G₂.isTerminal x₂) then
          (ℳ₂ x₂).expect fun m => 𝒱 (fun x => γ x.1 x.2.1) (fun _ => 0) (x₁, m.dst, .idle)
        else
          rateAt G₁ Λ₁ x₁ / (rateAt G₁ Λ₁ x₁ + rateAt G₂ Λ₂ x₂ + ω) *
              (ℳ₁ x₁).expect (fun m =>
                𝒱 (fun x => γ x.1 x.2.1) (fun _ => 0) (m.dst, x₂, .idle)) +
            rateAt G₂ Λ₂ x₂ / (rateAt G₁ Λ₁ x₁ + rateAt G₂ Λ₂ x₂ + ω) *
              (ℳ₂ x₂).expect (fun m =>
                𝒱 (fun x => γ x.1 x.2.1) (fun _ => 0) (x₁, m.dst, .idle)) := by
  have hRP := parC_rankLaw G₁ G₂ μ κ clockLaw Λ₁ inst₁ Λ₂ inst₂ hm hc₁.wf.rank_lt hc₂.wf.rank_lt
  have hσP := parC_lift_par_onMenu (G₁ := G₁) (G₂ := G₂) (μ := μ) (κ := κ) (Λ₁ := Λ₁)
    (inst₁ := inst₁) (Λ₂ := Λ₂) (inst₂ := inst₂) hπ₁ hπ₂
  rw [gacBelow_eq _ hRP _ _ hσP, ite_self, zero_add, moveLawAt, FinDist.expect_reweight,
    parSGC_moveLaw_expect]
  generalize hd : (𝒫).pre (x₁, x₂, .idle) = d
  simp only [parC] at hd
  cases h₁ : (inst₁ x₁ && !G₁.isTerminal x₁) <;> cases h₂ : (inst₂ x₂ && !G₂.isTerminal x₂) <;>
    simp only [h₁, h₂, Bool.false_and, Bool.and_false, Bool.and_self, Bool.false_eq_true,
      ↓reduceIte] at hd ⊢
  · -- the race of the two clocks
    have hn₁ := parSGC_rate_cases hc₁ h₁
    have hn₂ := parSGC_rate_cases hc₂ h₂
    by_cases h0 : rateAt G₁ Λ₁ x₁ + rateAt G₂ Λ₂ x₂ = 0
    · simp only [h0, ↓reduceIte] at hd
      subst hd
      have hr₁ : rateAt G₁ Λ₁ x₁ = 0 := by
        rcases hn₁ with ⟨-, h⟩ | ⟨-, -, h⟩ <;> rcases hn₂ with ⟨-, h'⟩ | ⟨-, -, h'⟩ <;> linarith
      have hr₂ : rateAt G₂ Λ₂ x₂ = 0 := by
        rcases hn₁ with ⟨-, h⟩ | ⟨-, -, h⟩ <;> rcases hn₂ with ⟨-, h'⟩ | ⟨-, -, h'⟩ <;> linarith
      rw [hr₁, hr₂, parSGC_expect_nil rfl]
      simp
    · simp only [h0, ↓reduceIte] at hd
      subst hd
      refine (parSGC_race_expect _ _ _ _ _ _ _).trans ?_
      congr 1
      · rw [parSGC_moveLaw_expect G₁, ← parSGC_expect_mul_left, ← parSGC_expect_mul_left]
        apply FinDist.expect_congr
        rintro ⟨⟨e, y⟩, wp⟩ hp hw
        have hcp : (G₁.pre x₁).Charges (e, y) := ⟨wp, hp, hw⟩
        have hi : inst₁ x₁ = false := by
          simpa [parSGC_not_terminal_of_charges hcp] using h₁
        refine (congrArg (HMul.hMul _) (parSGC_inner_left hc₁ hπ₁ γ x₂ hcp)).trans ?_
        simp only [hi, Bool.false_eq_true, ↓reduceIte, discount_clockLaw]
        rw [← mul_assoc, div_mul_div_comm, mul_comm (rateAt G₁ Λ₁ x₁), mul_div_mul_left _ _ h0]
      · rw [parSGC_moveLaw_expect G₂, ← parSGC_expect_mul_left, ← parSGC_expect_mul_left]
        apply FinDist.expect_congr
        rintro ⟨⟨e, y⟩, wp⟩ hp hw
        have hcp : (G₂.pre x₂).Charges (e, y) := ⟨wp, hp, hw⟩
        have hi : inst₂ x₂ = false := by
          simpa [parSGC_not_terminal_of_charges hcp] using h₂
        refine (congrArg (HMul.hMul _) (parSGC_inner_right hm hc₂ hπ₂ γ x₁ hcp)).trans ?_
        simp only [hi, Bool.false_eq_true, ↓reduceIte, discount_clockLaw]
        rw [← mul_assoc, div_mul_div_comm, mul_comm (rateAt G₂ Λ₂ x₂), mul_div_mul_left _ _ h0]
  · -- component 2 alone is an instant
    subst hd
    have hi : inst₂ x₂ = true := by
      simp only [Bool.and_eq_true] at h₂
      exact h₂.1
    refine (FinDist.expect_map (K := K) (V := K) _ _ _).trans ?_
    rw [parSGC_moveLaw_expect G₂]
    apply FinDist.expect_congr
    rintro ⟨⟨e, y⟩, wp⟩ hp hw
    refine (parSGC_inner_right hm hc₂ hπ₂ γ x₁ ⟨wp, hp, hw⟩).trans ?_
    simp only [hi, ↓reduceIte, parSGC_discount_noWait, one_mul]
  · -- component 1 alone is an instant
    subst hd
    have hi : inst₁ x₁ = true := by
      simp only [Bool.and_eq_true] at h₁
      exact h₁.1
    refine (FinDist.expect_map (K := K) (V := K) _ _ _).trans ?_
    rw [parSGC_moveLaw_expect G₁]
    apply FinDist.expect_congr
    rintro ⟨⟨e, y⟩, wp⟩ hp hw
    refine (parSGC_inner_left hc₁ hπ₁ γ x₂ ⟨wp, hp, hw⟩).trans ?_
    simp only [hi, ↓reduceIte, parSGC_discount_noWait, one_mul]
  · -- a joint instant
    subst hd
    have hi₁ : inst₁ x₁ = true := by
      simp only [Bool.and_eq_true] at h₁
      exact h₁.1
    have hi₂ : inst₂ x₂ = true := by
      simp only [Bool.and_eq_true] at h₂
      exact h₂.1
    refine (FinDist.expect_map (K := K) (V := K) _ _ _).trans ?_
    rw [parSGC_moveLaw_expect G₁]
    apply FinDist.expect_congr
    rintro ⟨⟨e, y⟩, wp⟩ hp hw
    change ((π₁ e (G₁.infoAt e y)).map Sum.inl).expect _ = _
    refine (FinDist.expect_map (K := K) (V := K) _ _ _).trans ?_
    apply FinDist.expect_congr
    rintro ⟨a, wa⟩ ha hwa
    change ((G₁.land e y a).map fun x' => ((x₁, x₂, .joint₂ x') : ClockState X₁ X₂)).expect _ = _
    refine (FinDist.expect_map (K := K) (V := K) _ _ _).trans ?_
    apply FinDist.expect_congr
    rintro ⟨x', wx⟩ hx hwx
    show WaitLaw.discount ω χ (if inst₁ x₁ then NoWait.noWait
        else clockLaw (rateAt G₁ Λ₁ x₁ + rateAt G₂ Λ₂ x₂)) •
      (if (false && γ x₁ x₂) = true then (1 : K)
        else gacBelow 𝒫 𝒲 𝒮 (fun x => γ x.1 x.2.1) (fun _ => 0) (x₁, x₂, .joint₂ x')) = _
    rw [hi₁, parSGC_gacBelow_joint₂ hm hc₁ hc₂ hπ₁ hπ₂ γ x₁ x' hi₂]
    simp only [↓reduceIte, parSGC_discount_noWait, one_smul, Bool.false_and,
      Bool.false_eq_true]

/-- The expectation over a law whose weights are not negative of a function that is not negative
at the points listed with a weight that is not 0 is not negative (a helper of this file).

* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: `K` is a field; `K` is linearly
  ordered; sums and products in `K` respect the order strictly
* `K`: the scalars, with `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`
* `α`: the points
* `d`: the law
* `hd`: the weights of `d` are not negative
* `f`: the function integrated
* `h`: `0 ≤ f` at every point listed with a weight that is not 0

The result is `0 ≤ d.expect f`. -/
private theorem parSGC_expect_nonneg {α : Type} {d : FinDist K α} (hd : d.NonNeg) {f : α → K}
    (h : ∀ p ∈ d.entries, p.2 ≠ 0 → 0 ≤ f p.1) : 0 ≤ d.expect f := by
  have := parSGC_expect_mono hd (f := fun _ => 0) h
  simpa [FinDist.expect] using this

/-- The standard weight with a discount rate that is not negative lies in `[0, 1]` at every move of
a component of the clock product (a helper of this file).

* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: `K` is a field; `K` is linearly
  ordered; sums and products in `K` respect the order strictly
* `S`, `X`: the signature and the states of the component
* `K`: the scalars, with `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`
* `G`: the form
* `Λ`: the rates at the states
* `inst`: the instant states
* `hc`: `G` is a component of the clock product (`ClockForm`) with these rates and instants
* `ω`: the discount rate
* `hω`: `0 ≤ ω`
* `χ`: the factor of a fixed duration

The result is `G.UnitWeight (G.weight (WaitLaw.discount ω χ))`. -/
private theorem parSGC_unitWeight {S : GameSig} {X : Type} {G : EventGameForm S X K}
    {Λ : X → K} {inst : X → Bool} (hc : G.ClockForm Λ inst) (hω : 0 ≤ ω) (χ : K → K) :
    G.UnitWeight (G.weight (WaitLaw.discount ω χ)) := by
  intro m hmv
  show 0 ≤ WaitLaw.discount ω χ (G.hold m) ∧ WaitLaw.discount ω χ (G.hold m) ≤ 1
  rw [hc.laws m hmv]
  split_ifs with hi
  · rw [parSGC_discount_noWait]
    exact ⟨zero_le_one, le_rfl⟩
  · rw [discount_clockLaw]
    have hpos := hc.rate_pos m.src (by simpa using hi) (parSGC_not_terminal_of_charges hmv.1)
    exact ⟨div_nonneg hpos.le (by linarith), (div_le_one (by linarith)).2 (by linarith)⟩

/-- The move law of a policy at a state of a component of the clock product that is not terminal
has the mass 1 (a helper of this file).

* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: `K` is a field; `K` is linearly
  ordered; sums and products in `K` respect the order strictly
* `S`, `X`: the signature and the states of the component
* `K`: the scalars, with `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`
* `G`: the form
* `Λ`: the rates at the states
* `inst`: the instant states
* `hc`: `G` is a component of the clock product (`ClockForm`) with these rates and instants
* `π`: the profile
* `hπ`: `π` is a policy
* `x`: the state
* `ht`: `x` is not terminal

The result is `(G.moveLaw (G.lift π) x).mass = 1`. -/
private theorem parSGC_mass_one {S : GameSig} {X : Type} {G : EventGameForm S X K}
    {Λ : X → K} {inst : X → Bool} (hc : G.ClockForm Λ inst) {π : Profile S K}
    (hπ : π.IsPolicy) {x : X} (ht : G.isTerminal x = false) :
    (G.moveLaw (G.lift π) x).mass = 1 :=
  (G.moveLaw_isProb hc.wf ⟨fun e _ a h => hπ.onMenu e _ a h, fun _ p _ hne => hπ.prob p.1 _ hne⟩
    ht).2

/-- The rate times the mass of the move law is the rate: at a terminal state both are 0, else the
mass is 1 (a helper of this file).

* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: `K` is a field; `K` is linearly
  ordered; sums and products in `K` respect the order strictly
* `S`, `X`: the signature and the states of the component
* `K`: the scalars, with `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`
* `G`: the form
* `Λ`: the rates at the states
* `inst`: the instant states
* `hc`: `G` is a component of the clock product (`ClockForm`) with these rates and instants
* `π`: the profile
* `hπ`: `π` is a policy
* `x`: the state

The result is `rateAt G Λ x * (G.moveLaw (G.lift π) x).mass = rateAt G Λ x`. -/
private theorem parSGC_rate_mass {S : GameSig} {X : Type} {G : EventGameForm S X K}
    {Λ : X → K} {inst : X → Bool} (hc : G.ClockForm Λ inst) {π : Profile S K}
    (hπ : π.IsPolicy) (x : X) :
    rateAt G Λ x * (G.moveLaw (G.lift π) x).mass = rateAt G Λ x := by
  cases ht : G.isTerminal x
  · rw [parSGC_mass_one hc hπ ht, mul_one]
  · simp [rateAt, ht]

/-- The first relation of the race between the factors (a helper of this file).

* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: `K` is a field; `K` is linearly
  ordered; sums and products in `K` respect the order strictly
* `K`: the scalars, with `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`
* `r`, `s`: the rates of the two components
* `ω`: the discount rate
* `m`: the mass of the move law of the component of rate `s`
* `hr`, `hs`, `hω`: `r`, `s`, `ω` are not negative
* `hm`: `s * m = s`

The result is `r/(r+s+ω) + s/(r+s+ω) * (r/(r+ω)) * m + 0 * m = r/(r+ω)`. -/
private theorem parSGC_alg_one (r s ω m : K) (hr : 0 ≤ r) (hs : 0 ≤ s) (hω : 0 ≤ ω)
    (hm : s * m = s) :
    r / (r + s + ω) + s / (r + s + ω) * (r / (r + ω)) * m + 0 * m = r / (r + ω) := by
  rcases hs.eq_or_lt with h | h
  · subst h
    simp
  · have hm1 : m = 1 := mul_left_cancel₀ h.ne' (hm.trans (mul_one s).symm)
    subst hm1
    rcases (add_nonneg hr hω).eq_or_lt with h' | h'
    · have hr0 : r = 0 := by linarith
      have hω0 : ω = 0 := by linarith
      subst hr0 hω0
      simp
    · have h3 : r + s + ω ≠ 0 := by linarith
      field_simp
      ring

/-- The inequality of the race between the factors (a helper of this file).

* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: `K` is a field; `K` is linearly
  ordered; sums and products in `K` respect the order strictly
* `K`: the scalars, with `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`
* `r`, `s`: the rates of the two components
* `ω`: the discount rate
* `hr`, `hs`, `hω`: `r`, `s`, `ω` are not negative

The result is `r/(r+ω) * (s/(s+ω)) ≤ r/(r+s+ω) * (s/(s+ω)) + s/(r+s+ω) * (r/(r+ω)) + 0`; the
difference is `r s ω / ((r+s+ω)(r+ω)(s+ω))`. -/
private theorem parSGC_alg_le (r s ω : K) (hr : 0 ≤ r) (hs : 0 ≤ s) (hω : 0 ≤ ω) :
    r / (r + ω) * (s / (s + ω))
      ≤ r / (r + s + ω) * (s / (s + ω)) + s / (r + s + ω) * (r / (r + ω)) + 0 := by
  rcases hr.eq_or_lt with h | h
  · subst h
    simp
  rcases hs.eq_or_lt with h' | h'
  · subst h'
    simp
  have h1 : 0 < r + ω := by linarith
  have h2 : 0 < s + ω := by linarith
  have h3 : 0 < r + s + ω := by linarith
  have key : r / (r + s + ω) * (s / (s + ω)) + s / (r + s + ω) * (r / (r + ω)) + 0
      - r / (r + ω) * (s / (s + ω)) = r * s * ω / ((r + s + ω) * (r + ω) * (s + ω)) := by
    field_simp
    ring
  have : 0 ≤ r * s * ω / ((r + s + ω) * (r + ω) * (s + ω)) := by positivity
  linarith

/-- The equality of the race between the factors at the rate 0 (a helper of this file).

* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: `K` is a field; `K` is linearly
  ordered; sums and products in `K` respect the order strictly
* `K`: the scalars, with `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`
* `r`, `s`: the rates of the two components
* `hr`, `hs`: `r`, `s` are not negative

The result is `r/(r+s+0) * (s/(s+0)) + s/(r+s+0) * (r/(r+0)) + 0 = r/(r+0) * (s/(s+0))`. -/
private theorem parSGC_alg_eq (r s : K) (hr : 0 ≤ r) (hs : 0 ≤ s) :
    r / (r + s + 0) * (s / (s + 0)) + s / (r + s + 0) * (r / (r + 0)) + 0
      = r / (r + 0) * (s / (s + 0)) := by
  rcases hr.eq_or_lt with h | h
  · subst h
    simp
  rcases hs.eq_or_lt with h' | h'
  · subst h'
    simp
  have h3 : r + s ≠ 0 := by linarith
  simp only [add_zero]
  field_simp

/-- **The coefficients of one step at an idle pair** (a helper of this file): below `(x₁, x₂, idle)`
the capability of every pair goal is `a E₁ + b E₂ + c E₁₂` (component 1 moves, component 2 moves,
both move in a joint instant), below `x₁` and `x₂` those of the components are `k₁ E₁` and
`k₂ E₂`, and the coefficients, which are not negative, satisfy the relations of the race.

* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: `K` is a field; `K` is linearly
  ordered; sums and products in `K` respect the order strictly
* `S₁`, `S₂`, `X₁`, `X₂`: the signatures and the states of the two components
* `K`: the scalars, with `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`
* `G₁`, `G₂`: the two forms
* `μ`: the mover of component 2 whose information a mover of the product reads there
* `κ`: the matching: the mover of the product that owns an event type of component 2
* `Λ₁`, `Λ₂`: the rates of the two components at their states
* `inst₁`, `inst₂`: the instant states of the two components
* `π₁`, `π₂`: the profiles of the two components
* `ω`: the discount rate
* `χ`: the factor of a fixed duration
* `hm`: every owner of a draw of `G₂` is matched back to itself (`ParMatched`)
* `hc₁`, `hc₂`: `G₁`, `G₂` are components of the clock product (`ClockForm`) with these rates
  and instants
* `hπ₁`, `hπ₂`: `π₁`, `π₂` are policies
* `hω`: `0 ≤ ω`
* `x₁`, `x₂`: the states of the two components

The result is: there are `a, b, c, k₁, k₂ ≥ 0` with `a + b k₁ m₂ + c m₂ = k₁`,
`b + a k₂ m₁ + c m₁ = k₂` (`mᵢ` the mass of `ℳᵢ xᵢ`), `k₁ k₂ ≤ a k₂ + b k₁ + c`, with equality
if `ω = 0`, and the three equations of one step (the product for every goal `γ`, the components
for every goal). -/
private theorem parSGC_coeffs (hm : ParMatched G₂ μ κ) (hc₁ : G₁.ClockForm Λ₁ inst₁)
    (hc₂ : G₂.ClockForm Λ₂ inst₂) (hπ₁ : π₁.IsPolicy) (hπ₂ : π₂.IsPolicy) (hω : 0 ≤ ω)
    (x₁ : X₁) (x₂ : X₂) :
    ∃ a b c k₁ k₂ : K, 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ 0 ≤ k₁ ∧ 0 ≤ k₂ ∧
      a + b * k₁ * (ℳ₂ x₂).mass + c * (ℳ₂ x₂).mass = k₁ ∧
      b + a * k₂ * (ℳ₁ x₁).mass + c * (ℳ₁ x₁).mass = k₂ ∧
      k₁ * k₂ ≤ a * k₂ + b * k₁ + c ∧ (ω = 0 → a * k₂ + b * k₁ + c = k₁ * k₂) ∧
      (∀ γ : X₁ → X₂ → Bool, gacBelow 𝒫 𝒲 𝒮 (fun x => γ x.1 x.2.1) (fun _ => 0) (x₁, x₂, .idle)
        = a * (ℳ₁ x₁).expect (fun m => 𝒱 (fun x => γ x.1 x.2.1) (fun _ => 0) (m.dst, x₂, .idle)) +
          b * (ℳ₂ x₂).expect (fun m => 𝒱 (fun x => γ x.1 x.2.1) (fun _ => 0) (x₁, m.dst, .idle)) +
          c * (ℳ₁ x₁).expect (fun m₁ => (ℳ₂ x₂).expect fun m₂ =>
            𝒱 (fun x => γ x.1 x.2.1) (fun _ => 0) (m₁.dst, m₂.dst, .idle))) ∧
      (∀ g : X₁ → Bool, G₁.gacBelow (G₁.weight (WaitLaw.discount ω χ)) (G₁.lift π₁) g
          (fun _ => 0) x₁ = k₁ * (ℳ₁ x₁).expect fun m => 𝒞₁ g (fun _ => 0) m.dst) ∧
      (∀ g : X₂ → Bool, G₂.gacBelow (G₂.weight (WaitLaw.discount ω χ)) (G₂.lift π₂) g
          (fun _ => 0) x₂ = k₂ * (ℳ₂ x₂).expect fun m => 𝒞₂ g (fun _ => 0) m.dst) := by
  have hP := fun γ => parC_gacBelow_idle (ω := ω) (χ := χ) hm hc₁ hc₂ hπ₁.onMenu hπ₂.onMenu γ
    x₁ x₂
  have hC₁ := fun g => parSGC_comp_gacBelow hc₁ hπ₁.onMenu ω χ g x₁
  have hC₂ := fun g => parSGC_comp_gacBelow hc₂ hπ₂.onMenu ω χ g x₂
  have hM₁ := parSGC_rate_mass hc₁ hπ₁ x₁
  have hM₂ := parSGC_rate_mass hc₂ hπ₂ x₂
  cases h₁ : (inst₁ x₁ && !G₁.isTerminal x₁) <;> cases h₂ : (inst₂ x₂ && !G₂.isTerminal x₂) <;>
    simp only [h₁, h₂, Bool.false_eq_true, ↓reduceIte] at hP hC₁ hC₂
  · -- the race of the two clocks
    have hr₁ : 0 ≤ rateAt G₁ Λ₁ x₁ := by
      rcases parSGC_rate_cases hc₁ h₁ with ⟨-, h⟩ | ⟨-, -, h⟩
      · exact h.ge
      · exact h.le
    have hr₂ : 0 ≤ rateAt G₂ Λ₂ x₂ := by
      rcases parSGC_rate_cases hc₂ h₂ with ⟨-, h⟩ | ⟨-, -, h⟩
      · exact h.ge
      · exact h.le
    refine ⟨_, _, 0, _, _, div_nonneg hr₁ (by linarith), div_nonneg hr₂ (by linarith), le_rfl,
      div_nonneg hr₁ (by linarith), div_nonneg hr₂ (by linarith),
      parSGC_alg_one _ _ ω _ hr₁ hr₂ hω hM₂, ?_, parSGC_alg_le _ _ ω hr₁ hr₂ hω, ?_,
      fun γ => ?_, hC₁, hC₂⟩
    · have := parSGC_alg_one _ _ ω _ hr₂ hr₁ hω hM₁
      rwa [add_comm (rateAt G₂ Λ₂ x₂)] at this
    · intro h0
      subst h0
      exact parSGC_alg_eq _ _ hr₁ hr₂
    · rw [hP γ]
      ring
  · -- component 2 alone is an instant
    have ht₂ : G₂.isTerminal x₂ = false := (by simpa using h₂ : _ ∧ _).2
    have hr₁ : 0 ≤ rateAt G₁ Λ₁ x₁ := by
      rcases parSGC_rate_cases hc₁ h₁ with ⟨-, h⟩ | ⟨-, -, h⟩
      · exact h.ge
      · exact h.le
    refine ⟨0, 1, 0, _, 1, le_rfl, zero_le_one, le_rfl, div_nonneg hr₁ (by linarith), zero_le_one,
      ?_, by ring, by linarith, fun _ => by ring, fun γ => ?_, hC₁, fun g => by rw [hC₂, one_mul]⟩
    · rw [parSGC_mass_one hc₂ hπ₂ ht₂]
      ring
    · rw [hP γ]
      ring
  · -- component 1 alone is an instant
    have ht₁ : G₁.isTerminal x₁ = false := (by simpa using h₁ : _ ∧ _).2
    have hr₂ : 0 ≤ rateAt G₂ Λ₂ x₂ := by
      rcases parSGC_rate_cases hc₂ h₂ with ⟨-, h⟩ | ⟨-, -, h⟩
      · exact h.ge
      · exact h.le
    refine ⟨1, 0, 0, 1, _, zero_le_one, le_rfl, le_rfl, zero_le_one, div_nonneg hr₂ (by linarith),
      by ring, ?_, by linarith, fun _ => by ring, fun γ => ?_, fun g => by rw [hC₁, one_mul], hC₂⟩
    · rw [parSGC_mass_one hc₁ hπ₁ ht₁]
      ring
    · rw [hP γ]
      ring
  · -- a joint instant
    have ht₁ : G₁.isTerminal x₁ = false := (by simpa using h₁ : _ ∧ _).2
    have ht₂ : G₂.isTerminal x₂ = false := (by simpa using h₂ : _ ∧ _).2
    refine ⟨0, 0, 1, 1, 1, le_rfl, le_rfl, zero_le_one, zero_le_one, zero_le_one, ?_, ?_,
      by linarith, fun _ => by ring, fun γ => ?_, fun g => by rw [hC₁, one_mul],
      fun g => by rw [hC₂, one_mul]⟩
    · rw [parSGC_mass_one hc₂ hπ₂ ht₂]
      ring
    · rw [parSGC_mass_one hc₁ hπ₁ ht₁]
      ring
    · rw [hP γ]
      ring

/-- **The induction behind (PE1)** (a helper of this file): at a pair of states whose ranks add up
to `n`, for persistent goals and `ω ≥ 0`, (i) if `x₁` is in `g₁` the capability of `g₁ ∧ g₂` is
that of `g₂` at `x₂`, (ii) if `x₂` is in `g₂` it is that of `g₁` at `x₁`, (iii) the capabilities
of `g₁ ∧ g₂` and `g₁ ∨ g₂` add up to the sum of those of the components, (iv) the capability of
`g₁ ∧ g₂` is at least the product of those of the components, (v) with equality if `ω = 0`.

* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: `K` is a field; `K` is linearly
  ordered; sums and products in `K` respect the order strictly
* `x₁`: the state of component 1
* `x₂`: the state of component 2
* `S₁`, `S₂`, `X₁`, `X₂`: the signatures and the states of the two components
* `K`: the scalars, with `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`
* `G₁`, `G₂`: the two forms
* `μ`: the mover of component 2 whose information a mover of the product reads there
* `κ`: the matching: the mover of the product that owns an event type of component 2
* `Λ₁`, `Λ₂`: the rates of the two components at their states
* `inst₁`, `inst₂`: the instant states of the two components
* `π₁`, `π₂`: the profiles of the two components
* `ω`: the discount rate
* `χ`: the factor of a fixed duration
* `hm`: every owner of a draw of `G₂` is matched back to itself (`ParMatched`)
* `hc₁`, `hc₂`: `G₁`, `G₂` are components of the clock product (`ClockForm`) with these rates
  and instants
* `hπ₁`, `hπ₂`: `π₁`, `π₂` are policies
* `g₁`, `g₂`: the goals of the two components
* `hp₁`, `hp₂`: both goals are persistent
* `hω`: `0 ≤ ω`
* `n`: the sum of the ranks

The result is the conjunction of (i) to (v) at every pair `(x₁, x₂)` with
`G₁.rank x₁ + G₂.rank x₂ = n`, by strong induction on `n` with `parSGC_coeffs`. -/
private theorem parSGC_pair_main (hm : ParMatched G₂ μ κ) (hc₁ : G₁.ClockForm Λ₁ inst₁)
    (hc₂ : G₂.ClockForm Λ₂ inst₂) (hπ₁ : π₁.IsPolicy) (hπ₂ : π₂.IsPolicy) {g₁ : X₁ → Bool}
    {g₂ : X₂ → Bool} (hp₁ : G₁.Persistent g₁) (hp₂ : G₂.Persistent g₂) (hω : 0 ≤ ω) (n : ℕ) :
    ∀ x₁ x₂, G₁.rank x₁ + G₂.rank x₂ = n →
      (g₁ x₁ = true → 𝒱 (fun x => g₁ x.1 && g₂ x.2.1) (fun _ => 0) (x₁, x₂, .idle)
          = 𝒞₂ g₂ (fun _ => 0) x₂) ∧
      (g₂ x₂ = true → 𝒱 (fun x => g₁ x.1 && g₂ x.2.1) (fun _ => 0) (x₁, x₂, .idle)
          = 𝒞₁ g₁ (fun _ => 0) x₁) ∧
      𝒱 (fun x => g₁ x.1 && g₂ x.2.1) (fun _ => 0) (x₁, x₂, .idle) +
          𝒱 (fun x => g₁ x.1 || g₂ x.2.1) (fun _ => 0) (x₁, x₂, .idle)
        = 𝒞₁ g₁ (fun _ => 0) x₁ + 𝒞₂ g₂ (fun _ => 0) x₂ ∧
      𝒞₁ g₁ (fun _ => 0) x₁ * 𝒞₂ g₂ (fun _ => 0) x₂
        ≤ 𝒱 (fun x => g₁ x.1 && g₂ x.2.1) (fun _ => 0) (x₁, x₂, .idle) ∧
      (ω = 0 → 𝒱 (fun x => g₁ x.1 && g₂ x.2.1) (fun _ => 0) (x₁, x₂, .idle)
          = 𝒞₁ g₁ (fun _ => 0) x₁ * 𝒞₂ g₂ (fun _ => 0) x₂) := by
  have hσ₁ : (G₁.lift π₁).OnMenu G₁ := fun e y a h => hπ₁.onMenu e _ a h
  have hσ₂ : (G₂.lift π₂).OnMenu G₂ := fun e y a h => hπ₂.onMenu e _ a h
  have hσ₁' : (G₁.lift π₁).IsPolicyAtDraws G₁ := ⟨hσ₁, fun _ p _ hne => hπ₁.prob p.1 _ hne⟩
  have hσ₂' : (G₂.lift π₂).IsPolicyAtDraws G₂ := ⟨hσ₂, fun _ p _ hne => hπ₂.prob p.1 _ hne⟩
  have hnn₁ : ∀ x, (ℳ₁ x).NonNeg := fun x => (G₁.moveLaw_isSubProb hc₁.wf hσ₁' x).1
  have hnn₂ : ∀ x, (ℳ₂ x).NonNeg := fun x => (G₂.moveLaw_isSubProb hc₂.wf hσ₂' x).1
  have hC₁0 : ∀ x, 0 ≤ 𝒞₁ g₁ (fun _ => 0) x :=
    fun x => gac_nonneg hc₁.wf hσ₁' (parSGC_unitWeight hc₁ hω χ) x
  have hC₂0 : ∀ x, 0 ≤ 𝒞₂ g₂ (fun _ => 0) x :=
    fun x => gac_nonneg hc₂.wf hσ₂' (parSGC_unitWeight hc₂ hω χ) x
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro x₁ x₂ hn
  obtain ⟨a, b, c, k₁, k₂, ha, hb, hc, -, -, R1, R2, R4, R5, hstep, hK₁, hK₂⟩ :=
    parSGC_coeffs (χ := χ) hm hc₁ hc₂ hπ₁ hπ₂ hω x₁ x₂
  -- the landing states are of lower rank
  have lt₁ : ∀ m, (ℳ₁ x₁).Charges m → G₁.rank m.dst + G₂.rank x₂ < n := by
    intro m h
    obtain ⟨hs, hmv, -⟩ := G₁.moveLaw_charges hσ₁ h
    have := hc₁.wf.rank_lt m hmv
    rw [hs] at this
    omega
  have lt₂ : ∀ m, (ℳ₂ x₂).Charges m → G₁.rank x₁ + G₂.rank m.dst < n := by
    intro m h
    obtain ⟨hs, hmv, -⟩ := G₂.moveLaw_charges hσ₂ h
    have := hc₂.wf.rank_lt m hmv
    rw [hs] at this
    omega
  have lt₁₂ : ∀ m₁ m₂, (ℳ₁ x₁).Charges m₁ → (ℳ₂ x₂).Charges m₂ →
      G₁.rank m₁.dst + G₂.rank m₂.dst < n := by
    intro m₁ m₂ h₁ h₂
    have := lt₁ m₁ h₁
    have := lt₂ m₂ h₂
    omega
  have keep₁ : ∀ m, (ℳ₁ x₁).Charges m → g₁ x₁ = true → g₁ m.dst = true := by
    intro m h hg
    obtain ⟨hs, hmv, -⟩ := G₁.moveLaw_charges hσ₁ h
    exact hp₁ m hmv (hs ▸ hg)
  have keep₂ : ∀ m, (ℳ₂ x₂).Charges m → g₂ x₂ = true → g₂ m.dst = true := by
    intro m h hg
    obtain ⟨hs, hmv, -⟩ := G₂.moveLaw_charges hσ₂ h
    exact hp₂ m hmv (hs ▸ hg)
  -- the two steps and the names of the expectations of the components
  have hA := hstep fun u v => g₁ u && g₂ v
  have hO := hstep fun u v => g₁ u || g₂ v
  beta_reduce at hA hO
  have hK₁' := hK₁ g₁
  have hK₂' := hK₂ g₂
  obtain ⟨e₁, he₁⟩ : ∃ e, (ℳ₁ x₁).expect (fun m => 𝒞₁ g₁ (fun _ => 0) m.dst) = e := ⟨_, rfl⟩
  obtain ⟨e₂, he₂⟩ : ∃ e, (ℳ₂ x₂).expect (fun m => 𝒞₂ g₂ (fun _ => 0) m.dst) = e := ⟨_, rfl⟩
  obtain ⟨m₁, hm₁⟩ : ∃ t, (ℳ₁ x₁).mass = t := ⟨_, rfl⟩
  obtain ⟨m₂, hm₂⟩ : ∃ t, (ℳ₂ x₂).mass = t := ⟨_, rfl⟩
  rw [hm₂] at R1
  rw [hm₁] at R2
  rw [he₁] at hK₁'
  rw [he₂] at hK₂'
  have he₁0 : 0 ≤ e₁ := he₁ ▸ parSGC_expect_nonneg (hnn₁ x₁) fun _ _ _ => hC₁0 _
  have he₂0 : 0 ≤ e₂ := he₂ ▸ parSGC_expect_nonneg (hnn₂ x₂) fun _ _ _ => hC₂0 _
  cases h₁ : g₁ x₁ <;> cases h₂ : g₂ x₂
  · -- neither goal holds at the pair
    have cC₁ : 𝒞₁ g₁ (fun _ => 0) x₁ = k₁ * e₁ := by
      simp only [gac, h₁, Bool.false_eq_true, ↓reduceIte]
      exact hK₁'
    have cC₂ : 𝒞₂ g₂ (fun _ => 0) x₂ = k₂ * e₂ := by
      simp only [gac, h₂, Bool.false_eq_true, ↓reduceIte]
      exact hK₂'
    simp only [gac, h₁, h₂, Bool.false_and, Bool.false_or, Bool.false_eq_true, ↓reduceIte,
      false_implies, true_and]
    rw [hA, hO, hK₁', hK₂']
    refine ⟨?_, ?_, fun h0 => ?_⟩
    · have s₁ : ((ℳ₁ x₁).expect fun m =>
            𝒱 (fun x => g₁ x.1 && g₂ x.2.1) (fun _ => 0) (m.dst, x₂, .idle)) +
          ((ℳ₁ x₁).expect fun m =>
            𝒱 (fun x => g₁ x.1 || g₂ x.2.1) (fun _ => 0) (m.dst, x₂, .idle))
          = e₁ + 𝒞₂ g₂ (fun _ => 0) x₂ * m₁ := by
        rw [← he₁, ← hm₁, ← parSGC_expect_const, ← FinDist.expect_add_fun,
          ← FinDist.expect_add_fun]
        apply FinDist.expect_congr
        rintro ⟨m, w⟩ hmw hw
        exact (ih _ (lt₁ m ⟨w, hmw, hw⟩) _ _ rfl).2.2.1
      have s₂ : ((ℳ₂ x₂).expect fun m =>
            𝒱 (fun x => g₁ x.1 && g₂ x.2.1) (fun _ => 0) (x₁, m.dst, .idle)) +
          ((ℳ₂ x₂).expect fun m =>
            𝒱 (fun x => g₁ x.1 || g₂ x.2.1) (fun _ => 0) (x₁, m.dst, .idle))
          = 𝒞₁ g₁ (fun _ => 0) x₁ * m₂ + e₂ := by
        rw [← he₂, ← hm₂, ← parSGC_expect_const, ← FinDist.expect_add_fun,
          ← FinDist.expect_add_fun]
        apply FinDist.expect_congr
        rintro ⟨m, w⟩ hmw hw
        exact (ih _ (lt₂ m ⟨w, hmw, hw⟩) _ _ rfl).2.2.1
      have s₁₂ : ((ℳ₁ x₁).expect fun m₁ => (ℳ₂ x₂).expect fun m₂ =>
            𝒱 (fun x => g₁ x.1 && g₂ x.2.1) (fun _ => 0) (m₁.dst, m₂.dst, .idle)) +
          ((ℳ₁ x₁).expect fun m₁ => (ℳ₂ x₂).expect fun m₂ =>
            𝒱 (fun x => g₁ x.1 || g₂ x.2.1) (fun _ => 0) (m₁.dst, m₂.dst, .idle))
          = e₁ * m₂ + e₂ * m₁ := by
        rw [← FinDist.expect_add_fun, ← he₁, ← hm₁, ← parSGC_expect_const,
          ← parSGC_expect_mul_right, ← FinDist.expect_add_fun]
        apply FinDist.expect_congr
        rintro ⟨n₁, w₁⟩ hn₁ hw₁
        rw [← he₂, ← hm₂, ← parSGC_expect_const, ← FinDist.expect_add_fun,
          ← FinDist.expect_add_fun]
        apply FinDist.expect_congr
        rintro ⟨n₂, w₂⟩ hn₂ hw₂
        exact (ih _ (lt₁₂ n₁ n₂ ⟨w₁, hn₁, hw₁⟩ ⟨w₂, hn₂, hw₂⟩) _ _ rfl).2.2.1
      linear_combination a * s₁ + b * s₂ + c * s₁₂ + a * m₁ * cC₂ + b * m₂ * cC₁ + e₁ * R1 +
        e₂ * R2
    · have t₁ : 𝒞₂ g₂ (fun _ => 0) x₂ * e₁ ≤ (ℳ₁ x₁).expect fun m =>
          𝒱 (fun x => g₁ x.1 && g₂ x.2.1) (fun _ => 0) (m.dst, x₂, .idle) := by
        rw [← he₁, ← parSGC_expect_mul_left]
        apply parSGC_expect_mono (hnn₁ x₁)
        rintro ⟨m, w⟩ hmw hw
        rw [mul_comm]
        exact (ih _ (lt₁ m ⟨w, hmw, hw⟩) _ _ rfl).2.2.2.1
      have t₂ : 𝒞₁ g₁ (fun _ => 0) x₁ * e₂ ≤ (ℳ₂ x₂).expect fun m =>
          𝒱 (fun x => g₁ x.1 && g₂ x.2.1) (fun _ => 0) (x₁, m.dst, .idle) := by
        rw [← he₂, ← parSGC_expect_mul_left]
        apply parSGC_expect_mono (hnn₂ x₂)
        rintro ⟨m, w⟩ hmw hw
        exact (ih _ (lt₂ m ⟨w, hmw, hw⟩) _ _ rfl).2.2.2.1
      have t₁₂ : e₁ * e₂ ≤ (ℳ₁ x₁).expect fun m₁ => (ℳ₂ x₂).expect fun m₂ =>
          𝒱 (fun x => g₁ x.1 && g₂ x.2.1) (fun _ => 0) (m₁.dst, m₂.dst, .idle) := by
        rw [← he₁, ← parSGC_expect_mul_right]
        apply parSGC_expect_mono (hnn₁ x₁)
        rintro ⟨n₁, w₁⟩ hn₁ hw₁
        rw [← he₂, ← parSGC_expect_mul_left]
        apply parSGC_expect_mono (hnn₂ x₂)
        rintro ⟨n₂, w₂⟩ hn₂ hw₂
        exact (ih _ (lt₁₂ n₁ n₂ ⟨w₁, hn₁, hw₁⟩ ⟨w₂, hn₂, hw₂⟩) _ _ rfl).2.2.2.1
      calc k₁ * e₁ * (k₂ * e₂) = k₁ * k₂ * (e₁ * e₂) := by ring
        _ ≤ (a * k₂ + b * k₁ + c) * (e₁ * e₂) :=
          mul_le_mul_of_nonneg_right R4 (mul_nonneg he₁0 he₂0)
        _ = a * (𝒞₂ g₂ (fun _ => 0) x₂ * e₁) + b * (𝒞₁ g₁ (fun _ => 0) x₁ * e₂) +
            c * (e₁ * e₂) := by
          rw [cC₁, cC₂]
          ring
        _ ≤ _ := add_le_add (add_le_add (mul_le_mul_of_nonneg_left t₁ ha)
          (mul_le_mul_of_nonneg_left t₂ hb)) (mul_le_mul_of_nonneg_left t₁₂ hc)
    · have u₁ : ((ℳ₁ x₁).expect fun m =>
          𝒱 (fun x => g₁ x.1 && g₂ x.2.1) (fun _ => 0) (m.dst, x₂, .idle))
          = 𝒞₂ g₂ (fun _ => 0) x₂ * e₁ := by
        rw [← he₁, ← parSGC_expect_mul_left]
        apply FinDist.expect_congr
        rintro ⟨m, w⟩ hmw hw
        rw [mul_comm]
        exact (ih _ (lt₁ m ⟨w, hmw, hw⟩) _ _ rfl).2.2.2.2 h0
      have u₂ : ((ℳ₂ x₂).expect fun m =>
          𝒱 (fun x => g₁ x.1 && g₂ x.2.1) (fun _ => 0) (x₁, m.dst, .idle))
          = 𝒞₁ g₁ (fun _ => 0) x₁ * e₂ := by
        rw [← he₂, ← parSGC_expect_mul_left]
        apply FinDist.expect_congr
        rintro ⟨m, w⟩ hmw hw
        exact (ih _ (lt₂ m ⟨w, hmw, hw⟩) _ _ rfl).2.2.2.2 h0
      have u₁₂ : ((ℳ₁ x₁).expect fun m₁ => (ℳ₂ x₂).expect fun m₂ =>
          𝒱 (fun x => g₁ x.1 && g₂ x.2.1) (fun _ => 0) (m₁.dst, m₂.dst, .idle)) = e₁ * e₂ := by
        rw [← he₁, ← parSGC_expect_mul_right]
        apply FinDist.expect_congr
        rintro ⟨n₁, w₁⟩ hn₁ hw₁
        rw [← he₂, ← parSGC_expect_mul_left]
        apply FinDist.expect_congr
        rintro ⟨n₂, w₂⟩ hn₂ hw₂
        exact (ih _ (lt₁₂ n₁ n₂ ⟨w₁, hn₁, hw₁⟩ ⟨w₂, hn₂, hw₂⟩) _ _ rfl).2.2.2.2 h0
      linear_combination a * u₁ + b * u₂ + c * u₁₂ + a * e₁ * cC₂ + b * e₂ * cC₁ +
        e₁ * e₂ * R5 h0
  · -- only the second goal holds at the pair
    have cC₁ : 𝒞₁ g₁ (fun _ => 0) x₁ = k₁ * e₁ := by
      simp only [gac, h₁, Bool.false_eq_true, ↓reduceIte]
      exact hK₁'
    have key : gacBelow 𝒫 𝒲 𝒮 (fun x => g₁ x.1 && g₂ x.2.1) (fun _ => 0) (x₁, x₂, .idle)
        = k₁ * e₁ := by
      have w₁ : ((ℳ₁ x₁).expect fun m =>
          𝒱 (fun x => g₁ x.1 && g₂ x.2.1) (fun _ => 0) (m.dst, x₂, .idle)) = e₁ := by
        rw [← he₁]
        apply FinDist.expect_congr
        rintro ⟨m, w⟩ hmw hw
        exact (ih _ (lt₁ m ⟨w, hmw, hw⟩) _ _ rfl).2.1 h₂
      have w₂ : ((ℳ₂ x₂).expect fun m =>
          𝒱 (fun x => g₁ x.1 && g₂ x.2.1) (fun _ => 0) (x₁, m.dst, .idle))
          = 𝒞₁ g₁ (fun _ => 0) x₁ * m₂ := by
        rw [← hm₂, ← parSGC_expect_const]
        apply FinDist.expect_congr
        rintro ⟨m, w⟩ hmw hw
        exact (ih _ (lt₂ m ⟨w, hmw, hw⟩) _ _ rfl).2.1 (keep₂ m ⟨w, hmw, hw⟩ h₂)
      have w₁₂ : ((ℳ₁ x₁).expect fun m₁ => (ℳ₂ x₂).expect fun m₂ =>
          𝒱 (fun x => g₁ x.1 && g₂ x.2.1) (fun _ => 0) (m₁.dst, m₂.dst, .idle)) = e₁ * m₂ := by
        rw [← he₁, ← hm₂, ← parSGC_expect_mul_right]
        apply FinDist.expect_congr
        rintro ⟨n₁, w₁⟩ hn₁ hw₁
        rw [← parSGC_expect_const]
        apply FinDist.expect_congr
        rintro ⟨n₂, w₂⟩ hn₂ hw₂
        exact (ih _ (lt₁₂ n₁ n₂ ⟨w₁, hn₁, hw₁⟩ ⟨w₂, hn₂, hw₂⟩) _ _ rfl).2.1
          (keep₂ n₂ ⟨w₂, hn₂, hw₂⟩ h₂)
      rw [hA]
      linear_combination a * w₁ + b * w₂ + c * w₁₂ + b * m₂ * cC₁ + e₁ * R1
    simp only [gac, h₁, h₂, Bool.and_true, Bool.or_true,
      Bool.false_eq_true, ↓reduceIte, false_implies, true_implies, true_and]
    rw [key, hK₁']
    refine ⟨rfl, by ring, by rw [mul_one], fun _ => by rw [mul_one]⟩
  · -- only the first goal holds at the pair
    have cC₂ : 𝒞₂ g₂ (fun _ => 0) x₂ = k₂ * e₂ := by
      simp only [gac, h₂, Bool.false_eq_true, ↓reduceIte]
      exact hK₂'
    have key : gacBelow 𝒫 𝒲 𝒮 (fun x => g₁ x.1 && g₂ x.2.1) (fun _ => 0) (x₁, x₂, .idle)
        = k₂ * e₂ := by
      have v₁ : ((ℳ₁ x₁).expect fun m =>
          𝒱 (fun x => g₁ x.1 && g₂ x.2.1) (fun _ => 0) (m.dst, x₂, .idle))
          = 𝒞₂ g₂ (fun _ => 0) x₂ * m₁ := by
        rw [← hm₁, ← parSGC_expect_const]
        apply FinDist.expect_congr
        rintro ⟨m, w⟩ hmw hw
        exact (ih _ (lt₁ m ⟨w, hmw, hw⟩) _ _ rfl).1 (keep₁ m ⟨w, hmw, hw⟩ h₁)
      have v₂ : ((ℳ₂ x₂).expect fun m =>
          𝒱 (fun x => g₁ x.1 && g₂ x.2.1) (fun _ => 0) (x₁, m.dst, .idle)) = e₂ := by
        rw [← he₂]
        apply FinDist.expect_congr
        rintro ⟨m, w⟩ hmw hw
        exact (ih _ (lt₂ m ⟨w, hmw, hw⟩) _ _ rfl).1 h₁
      have v₁₂ : ((ℳ₁ x₁).expect fun m₁ => (ℳ₂ x₂).expect fun m₂ =>
          𝒱 (fun x => g₁ x.1 && g₂ x.2.1) (fun _ => 0) (m₁.dst, m₂.dst, .idle)) = e₂ * m₁ := by
        rw [← hm₁, ← parSGC_expect_const]
        apply FinDist.expect_congr
        rintro ⟨n₁, w₁⟩ hn₁ hw₁
        rw [← he₂]
        apply FinDist.expect_congr
        rintro ⟨n₂, w₂⟩ hn₂ hw₂
        exact (ih _ (lt₁₂ n₁ n₂ ⟨w₁, hn₁, hw₁⟩ ⟨w₂, hn₂, hw₂⟩) _ _ rfl).1
          (keep₁ n₁ ⟨w₁, hn₁, hw₁⟩ h₁)
      rw [hA]
      linear_combination a * v₁ + b * v₂ + c * v₁₂ + a * m₁ * cC₂ + e₂ * R2
    simp only [gac, h₁, h₂, Bool.true_and, Bool.true_or, Bool.false_eq_true, ↓reduceIte,
      false_implies, true_implies, true_and]
    rw [key, hK₂']
    refine ⟨rfl, by ring, by rw [one_mul], fun _ => by rw [one_mul]⟩
  · -- both goals hold at the pair
    simp only [gac, h₁, h₂, Bool.true_and, Bool.true_or, ↓reduceIte, true_implies]
    norm_num

end Pairs

section PairCapabilities

variable [Field K] [LinearOrder K] [IsStrictOrderedRing K] {G₁ : EventGameForm S₁ X₁ K}
  {G₂ : EventGameForm S₂ X₂ K} {μ : S₁.M → S₂.M} {κ : S₂.M → S₁.M} {Λ₁ : X₁ → K}
  {inst₁ : X₁ → Bool} {Λ₂ : X₂ → K} {inst₂ : X₂ → Bool}

/-- **(PE1) persistent goals**: under product policies and the standard weight with `ω ≥ 0`, the
capability of a pair of persistent goals is at least the product of the capabilities

* `S₁`, `S₂`, `X₁`, `X₂`: the signatures and the states of the two components
* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: an ordered field
* `G₁`, `G₂`: the two forms, with the finite laws of waits
* `μ`: the mover of component 2 whose information a mover of the product reads there
* `κ`: the matching: the mover of the product that owns an event type of component 2
* `Λ₁`, `Λ₂`: the rates of the two components at their states
* `inst₁`, `inst₂`: the instant states of the two components
* `hμ`: `μ` and `κ` are a matching of the movers (`GameSig.IsMatching`)
* `hm`: every owner of a draw of `G₂` is matched back to itself (`ParMatched`)
* `hc₁`, `hc₂`: `G₁`, `G₂` are components of the clock product (`ClockForm`) with these rates
  and instants
* `π₁`, `π₂`: the profiles of the two components
* `hπ₁`, `hπ₂`: both are policies
* `g₁`, `g₂`: the goals of the two components
* `hp₁`, `hp₂`: both goals are persistent
* `ω`: the discount rate
* `hω`: `ω ≥ 0`
* `χ`: the factor of a fixed duration
* `x₁`, `x₂`: the states of the two components

The result is `GAC₁(g₁, x₁) · GAC₂(g₂, x₂) ≤ GAC(g₁ ∧ g₂, (x₁, x₂, idle))` (proved).
Here GAC is taken with the standard weight `WaitLaw.discount ω χ` and the continuation 0,
under `π₁`, `π₂` and the product profile `Profile.par S₁ S₂ κ π₁ π₂`. -/
theorem parC_gac_pair_ge (hμ : GameSig.IsMatching S₁ S₂ μ κ) (hm : ParMatched G₂ μ κ)
    (hc₁ : G₁.ClockForm Λ₁ inst₁) (hc₂ : G₂.ClockForm Λ₂ inst₂) {π₁ : Profile S₁ K}
    {π₂ : Profile S₂ K} (hπ₁ : π₁.IsPolicy) (hπ₂ : π₂.IsPolicy) {g₁ : X₁ → Bool} {g₂ : X₂ → Bool}
    (hp₁ : G₁.Persistent g₁) (hp₂ : G₂.Persistent g₂) {ω : K} (hω : 0 ≤ ω) (χ : K → K)
    (x₁ : X₁) (x₂ : X₂) :
    G₁.gac (G₁.weight (WaitLaw.discount ω χ)) (G₁.lift π₁) g₁ (fun _ => 0) x₁ *
        G₂.gac (G₂.weight (WaitLaw.discount ω χ)) (G₂.lift π₂) g₂ (fun _ => 0) x₂
      ≤ (parC G₁ G₂ μ κ clockLaw Λ₁ inst₁ Λ₂ inst₂).gac
        ((parC G₁ G₂ μ κ clockLaw Λ₁ inst₁ Λ₂ inst₂).weight (WaitLaw.discount ω χ))
        ((parC G₁ G₂ μ κ clockLaw Λ₁ inst₁ Λ₂ inst₂).lift (Profile.par S₁ S₂ κ π₁ π₂))
        (fun x => g₁ x.1 && g₂ x.2.1) (fun _ => 0) (x₁, x₂, .idle) := by
  have _hμ := hμ
  exact (parSGC_pair_main hm hc₁ hc₂ hπ₁ hπ₂ hp₁ hp₂ hω _ x₁ x₂ rfl).2.2.2.1

/-- **(PE1), the equality case**: at the rate 0 the two sides are equal

* `S₁`, `S₂`, `X₁`, `X₂`: the signatures and the states of the two components
* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: an ordered field
* `G₁`, `G₂`: the two forms, with the finite laws of waits
* `μ`: the mover of component 2 whose information a mover of the product reads there
* `κ`: the matching: the mover of the product that owns an event type of component 2
* `Λ₁`, `Λ₂`: the rates of the two components at their states
* `inst₁`, `inst₂`: the instant states of the two components
* `hμ`: `μ` and `κ` are a matching of the movers (`GameSig.IsMatching`)
* `hm`: every owner of a draw of `G₂` is matched back to itself (`ParMatched`)
* `hc₁`, `hc₂`: `G₁`, `G₂` are components of the clock product (`ClockForm`) with these rates
  and instants
* `π₁`, `π₂`: the profiles of the two components
* `hπ₁`, `hπ₂`: both are policies
* `g₁`, `g₂`: the goals of the two components
* `hp₁`, `hp₂`: both goals are persistent
* `χ`: the factor of a fixed duration
* `x₁`, `x₂`: the states of the two components

The result is `GAC₁(g₁, x₁) · GAC₂(g₂, x₂) = GAC(g₁ ∧ g₂, (x₁, x₂, idle))` at the rate 0 (proved).
Here GAC is taken with the standard weight `WaitLaw.discount 0 χ` and the continuation 0,
under `π₁`, `π₂` and the product profile `Profile.par S₁ S₂ κ π₁ π₂`. -/
theorem parC_gac_pair_eq_rate_zero (hμ : GameSig.IsMatching S₁ S₂ μ κ)
    (hm : ParMatched G₂ μ κ) (hc₁ : G₁.ClockForm Λ₁ inst₁) (hc₂ : G₂.ClockForm Λ₂ inst₂)
    {π₁ : Profile S₁ K} {π₂ : Profile S₂ K} (hπ₁ : π₁.IsPolicy) (hπ₂ : π₂.IsPolicy)
    {g₁ : X₁ → Bool} {g₂ : X₂ → Bool} (hp₁ : G₁.Persistent g₁) (hp₂ : G₂.Persistent g₂)
    (χ : K → K) (x₁ : X₁) (x₂ : X₂) :
    G₁.gac (G₁.weight (WaitLaw.discount 0 χ)) (G₁.lift π₁) g₁ (fun _ => 0) x₁ *
        G₂.gac (G₂.weight (WaitLaw.discount 0 χ)) (G₂.lift π₂) g₂ (fun _ => 0) x₂
      = (parC G₁ G₂ μ κ clockLaw Λ₁ inst₁ Λ₂ inst₂).gac
        ((parC G₁ G₂ μ κ clockLaw Λ₁ inst₁ Λ₂ inst₂).weight (WaitLaw.discount 0 χ))
        ((parC G₁ G₂ μ κ clockLaw Λ₁ inst₁ Λ₂ inst₂).lift (Profile.par S₁ S₂ κ π₁ π₂))
        (fun x => g₁ x.1 && g₂ x.2.1) (fun _ => 0) (x₁, x₂, .idle) := by
  have _hμ := hμ
  exact ((parSGC_pair_main hm hc₁ hc₂ hπ₁ hπ₂ hp₁ hp₂ le_rfl _ x₁ x₂ rfl).2.2.2.2 rfl).symm

/-- **(PE1), the disjunction identity, repaired**: for persistent goals and a discount rate that is
not negative the capabilities of the pair and of the disjunction add up to the sum of the
capabilities (the repair of `ParCGacAndAddOr`, which is false for a negative rate)

* `S₁`, `S₂`, `X₁`, `X₂`: the signatures and the states of the two components
* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: an ordered field
* `G₁`, `G₂`: the two forms, with the finite laws of waits
* `μ`: the mover of component 2 whose information a mover of the product reads there
* `κ`: the matching: the mover of the product that owns an event type of component 2
* `Λ₁`, `Λ₂`: the rates of the two components at their states
* `inst₁`, `inst₂`: the instant states of the two components
* `hμ`: `μ` and `κ` are a matching of the movers (`GameSig.IsMatching`)
* `hm`: every owner of a draw of `G₂` is matched back to itself (`ParMatched`)
* `hc₁`, `hc₂`: `G₁`, `G₂` are components of the clock product (`ClockForm`) with these rates
  and instants
* `π₁`, `π₂`: the profiles of the two components
* `hπ₁`, `hπ₂`: both are policies
* `g₁`, `g₂`: the goals of the two components
* `hp₁`, `hp₂`: both goals are persistent
* `ω`: the discount rate
* `hω`: `ω ≥ 0`
* `χ`: the factor of a fixed duration
* `x₁`, `x₂`: the states of the two components

The result is `GAC(g₁ ∧ g₂) + GAC(g₁ ∨ g₂) = GAC₁(g₁, x₁) + GAC₂(g₂, x₂)` at `(x₁, x₂, idle)`
(proved).
Here GAC is taken with the standard weight `WaitLaw.discount ω χ` and the continuation 0,
under `π₁`, `π₂` and the product profile `Profile.par S₁ S₂ κ π₁ π₂`. -/
theorem parC_gac_and_add_or_of_nonneg (hμ : GameSig.IsMatching S₁ S₂ μ κ)
    (hm : ParMatched G₂ μ κ) (hc₁ : G₁.ClockForm Λ₁ inst₁) (hc₂ : G₂.ClockForm Λ₂ inst₂)
    {π₁ : Profile S₁ K} {π₂ : Profile S₂ K} (hπ₁ : π₁.IsPolicy) (hπ₂ : π₂.IsPolicy)
    {g₁ : X₁ → Bool} {g₂ : X₂ → Bool} (hp₁ : G₁.Persistent g₁) (hp₂ : G₂.Persistent g₂) {ω : K}
    (hω : 0 ≤ ω) (χ : K → K) (x₁ : X₁) (x₂ : X₂) :
    (parC G₁ G₂ μ κ clockLaw Λ₁ inst₁ Λ₂ inst₂).gac
        ((parC G₁ G₂ μ κ clockLaw Λ₁ inst₁ Λ₂ inst₂).weight (WaitLaw.discount ω χ))
        ((parC G₁ G₂ μ κ clockLaw Λ₁ inst₁ Λ₂ inst₂).lift (Profile.par S₁ S₂ κ π₁ π₂))
        (fun x => g₁ x.1 && g₂ x.2.1) (fun _ => 0) (x₁, x₂, .idle) +
      (parC G₁ G₂ μ κ clockLaw Λ₁ inst₁ Λ₂ inst₂).gac
        ((parC G₁ G₂ μ κ clockLaw Λ₁ inst₁ Λ₂ inst₂).weight (WaitLaw.discount ω χ))
        ((parC G₁ G₂ μ κ clockLaw Λ₁ inst₁ Λ₂ inst₂).lift (Profile.par S₁ S₂ κ π₁ π₂))
        (fun x => g₁ x.1 || g₂ x.2.1) (fun _ => 0) (x₁, x₂, .idle)
      = G₁.gac (G₁.weight (WaitLaw.discount ω χ)) (G₁.lift π₁) g₁ (fun _ => 0) x₁ +
        G₂.gac (G₂.weight (WaitLaw.discount ω χ)) (G₂.lift π₂) g₂ (fun _ => 0) x₂ := by
  have _hμ := hμ
  exact (parSGC_pair_main hm hc₁ hc₂ hπ₁ hπ₂ hp₁ hp₂ hω _ x₁ x₂ rfl).2.2.1

end PairCapabilities

end EventGameForm

end SafeAgents
