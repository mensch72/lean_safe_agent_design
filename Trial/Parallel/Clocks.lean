import SafeAgents.Models.Domains.Parallel.ClocksProof
import Trial.Parallel.Product

/-!
# The parallel product of forms whose waits are clocks or instants (plan task 2.19 (b), (d))

Phase A, step 1 (`notes/phase-a-move.md`) moved the definitions and the proved theorems of this
file, unchanged, to `SafeAgents/Models/Domains/Parallel/Clocks.lean`. What stays here: the theorems
whose proofs were left as `sorry` (two of them now proved here), and two statements that are
false as stated, with their disproofs.

Specification: `notes/parallel-evolution.md`, Sections 1.2, 2.7 and 5; ties by ruling 55.

For forms whose every event is one move and whose law at a state is the clock of the state's rate
or no wait (an *instant* state), the race needs neither the time nor a pending draw: the race of
two clocks is the clock of the sum of the rates, and component i wins with the probability of its
share.  Two clocks tie with probability 0; two instants at the same time form one joint event
(ruling 55): component 1's move, then component 2's move, which sees component 1 at its state
before the instant; only the second move is a waypoint.  An instant component moves before a
clock.

## Definitions

* `clockLaw`; `ClockPhase`, `ClockState`.
* `EventGameForm.rateAt`, `ClockLaws`, `OneMoveEvents`, `ClockForm`, `Persistent`,
  `DecidedAtOnce`: named predicates.
* `EventGameForm.parC`: the product.

## Statements

* Proved: `discount_clockLaw`, `discount_none`, `parC_wp_joint₁`.
* Proved in Stage 3 (wave 11), in `SafeAgents/Models/Domains/Parallel/ClocksProof.lean`, with
  the statements unchanged: `parC_rankLaw`, `parC_rates` (imported here, so their copies are
  gone).  Proved here in wave 11: `parC_gac_terminal_right` and `parC_gac_decided` ((PE2)), with
  the helpers `parC_pre_expect_terminal_right`, `parC_moveLawAt_expect_terminal_right`,
  `parC_lift_par_onMenu`, `parC_gacBelow_terminal_right`, `parC_pre_expect_instant_right`,
  `parC_moveLawAt_expect_instant_right`; they read `gac`, so their place in the library is a
  module of `Power/Axioms` (`notes/phase-a-move.md`, Section 2).
* **False as stated**: the statement formerly named `parC_wf` is the proposition `ParCWF`,
  disproved by `not_parCWF` (at a state of phase `joint₂` that no idle state reaches, the rate of
  component 1 at an instant, which `ClockForm` leaves free, enters the clock); the repair, with
  rates of component 1 that are not negative, is `parC_wf_of_rate_nonneg` (proved, in
  `ClocksProof.lean`).  The statement formerly named `parC_gac_and_add_or` is the proposition
  `ParCGacAndAddOr`, disproved by `not_parCGacAndAddOr` (a negative discount rate); the repair,
  with `0 ≤ ω`, is `parC_gac_and_add_or_of_nonneg` (stated, without proof).  The counter-models
  are in `parSGCClockCounter`.
* Stated, without proof: `parC_gac_pair_ge` (the inequality for persistent goals, (PE1) of the
  note), `parC_gac_pair_eq_rate_zero`, `parC_gac_and_add_or_of_nonneg`.

## Choices to revisit

* An instant component moves before a clock; component 1's part comes first in a joint instant.
* Events of more than one move are not covered (`OneMoveEvents`).
-/

namespace SafeAgents

variable {S₁ S₂ : GameSig} {X₁ X₂ K D : Type}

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

The result is `GAC₁(g₁, x₁) · GAC₂(g₂, x₂) ≤ GAC(g₁ ∧ g₂, (x₁, x₂, idle))` (open, `sorry`).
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
  sorry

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

The result is `GAC₁(g₁, x₁) · GAC₂(g₂, x₂) = GAC(g₁ ∧ g₂, (x₁, x₂, idle))` at the rate 0 (open,
`sorry`).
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
  sorry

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
(open, `sorry`).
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
  sorry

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

end EventGameForm


namespace EventGameForm

/-- **The laws of the clock product** for components of the clock product (disproved:
`not_parCWF`; the statement formerly named `parC_wf`, unchanged).

It has no parameters.  The result is the proposition that quantifies over the original's
arguments, in its order, with these roles:

* `S₁`, `S₂`, `X₁`, `X₂`: the signatures and the states of the two components
* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: an ordered field
* `G₁`, `G₂`: the two forms, with the finite laws of waits
* `μ`: the mover of component 2 whose information a mover of the product reads there
* `κ`: the matching: the mover of the product that owns an event type of component 2
* `Λ₁`, `Λ₂`: the rates of the two components at their states
* `inst₁`, `inst₂`: the instant states of the two components
* the hypothesis `GameSig.IsMatching S₁ S₂ μ κ`: `μ` and `κ` are a matching of the movers
* the hypothesis `ParMatched G₂ μ κ`: every owner of a draw of `G₂` is matched back to itself
* the hypotheses `G₁.ClockForm Λ₁ inst₁`, `G₂.ClockForm Λ₂ inst₂`: both are components of the
  clock product with these rates and instants

and says `(parC G₁ G₂ μ κ clockLaw Λ₁ inst₁ Λ₂ inst₂).WF`. -/
def ParCWF : Prop :=
  ∀ {S₁ S₂ : GameSig} {X₁ X₂ K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (G₁ : EventGameForm S₁ X₁ K) (G₂ : EventGameForm S₂ X₂ K) (μ : S₁.M → S₂.M)
    (κ : S₂.M → S₁.M) (Λ₁ : X₁ → K) (inst₁ : X₁ → Bool) (Λ₂ : X₂ → K) (inst₂ : X₂ → Bool),
    GameSig.IsMatching S₁ S₂ μ κ → ParMatched G₂ μ κ → G₁.ClockForm Λ₁ inst₁ →
    G₂.ClockForm Λ₂ inst₂ → (parC G₁ G₂ μ κ clockLaw Λ₁ inst₁ Λ₂ inst₂).WF

/-- **(PE1), the disjunction identity** for persistent goals and every discount rate (disproved:
`not_parCGacAndAddOr`; the statement formerly named `parC_gac_and_add_or`, unchanged; the repair
with `0 ≤ ω` is `parC_gac_and_add_or_of_nonneg`).

It has no parameters.  The result is the proposition that quantifies over the original's
arguments, in its order, with these roles:

* `S₁`, `S₂`, `X₁`, `X₂`: the signatures and the states of the two components
* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: an ordered field
* `G₁`, `G₂`: the two forms, with the finite laws of waits
* `μ`: the mover of component 2 whose information a mover of the product reads there
* `κ`: the matching: the mover of the product that owns an event type of component 2
* `Λ₁`, `Λ₂`: the rates of the two components at their states
* `inst₁`, `inst₂`: the instant states of the two components
* the hypothesis `GameSig.IsMatching S₁ S₂ μ κ`: `μ` and `κ` are a matching of the movers
* the hypothesis `ParMatched G₂ μ κ`: every owner of a draw of `G₂` is matched back to itself
* the hypotheses `G₁.ClockForm Λ₁ inst₁`, `G₂.ClockForm Λ₂ inst₂`: both are components of the
  clock product with these rates and instants
* `π₁`, `π₂`: the profiles of the two components
* the hypotheses `π₁.IsPolicy`, `π₂.IsPolicy`: both are policies
* `g₁`, `g₂`: the goals of the two components
* the hypotheses `G₁.Persistent g₁`, `G₂.Persistent g₂`: both goals are persistent
* `ω`: the discount rate
* `χ`: the factor of a fixed duration
* `x₁`, `x₂`: the states of the two components

and says `GAC(g₁ ∧ g₂) + GAC(g₁ ∨ g₂) = GAC₁(g₁, x₁) + GAC₂(g₂, x₂)` at `(x₁, x₂, idle)`, GAC
taken with the standard weight `WaitLaw.discount ω χ` and the continuation 0, under `π₁`, `π₂`
and the product profile `Profile.par S₁ S₂ κ π₁ π₂`. -/
def ParCGacAndAddOr : Prop :=
  ∀ {S₁ S₂ : GameSig} {X₁ X₂ K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {G₁ : EventGameForm S₁ X₁ K} {G₂ : EventGameForm S₂ X₂ K} {μ : S₁.M → S₂.M}
    {κ : S₂.M → S₁.M} {Λ₁ : X₁ → K} {inst₁ : X₁ → Bool} {Λ₂ : X₂ → K} {inst₂ : X₂ → Bool},
    GameSig.IsMatching S₁ S₂ μ κ → ParMatched G₂ μ κ → G₁.ClockForm Λ₁ inst₁ →
    G₂.ClockForm Λ₂ inst₂ → ∀ {π₁ : Profile S₁ K} {π₂ : Profile S₂ K}, π₁.IsPolicy →
    π₂.IsPolicy → ∀ {g₁ : X₁ → Bool} {g₂ : X₂ → Bool}, G₁.Persistent g₁ → G₂.Persistent g₂ →
    ∀ (ω : K) (χ : K → K) (x₁ : X₁) (x₂ : X₂),
    (parC G₁ G₂ μ κ clockLaw Λ₁ inst₁ Λ₂ inst₂).gac
        ((parC G₁ G₂ μ κ clockLaw Λ₁ inst₁ Λ₂ inst₂).weight (WaitLaw.discount ω χ))
        ((parC G₁ G₂ μ κ clockLaw Λ₁ inst₁ Λ₂ inst₂).lift (Profile.par S₁ S₂ κ π₁ π₂))
        (fun x => g₁ x.1 && g₂ x.2.1) (fun _ => 0) (x₁, x₂, .idle) +
      (parC G₁ G₂ μ κ clockLaw Λ₁ inst₁ Λ₂ inst₂).gac
        ((parC G₁ G₂ μ κ clockLaw Λ₁ inst₁ Λ₂ inst₂).weight (WaitLaw.discount ω χ))
        ((parC G₁ G₂ μ κ clockLaw Λ₁ inst₁ Λ₂ inst₂).lift (Profile.par S₁ S₂ κ π₁ π₂))
        (fun x => g₁ x.1 || g₂ x.2.1) (fun _ => 0) (x₁, x₂, .idle)
      = G₁.gac (G₁.weight (WaitLaw.discount ω χ)) (G₁.lift π₁) g₁ (fun _ => 0) x₁ +
        G₂.gac (G₂.weight (WaitLaw.discount ω χ)) (G₂.lift π₂) g₂ (fun _ => 0) x₂

end EventGameForm

namespace parSGCClockCounter

/-- **The signature of the counter-models**: one mover, chance, with one event type and one
action; the information states are trivial.

It has no parameters; the result is the signature. -/
@[reducible] def sig : GameSig where
  M := Unit
  E := Unit
  B := Unit
  A := Unit
  kind := fun _ => Kind.chance
  owner := fun _ => ()
  menu := fun _ _ => [()]

/-- **The states of a component**: the start state and the terminal state.

The result is the type of the two states; its constructors are below. -/
inductive St : Type
  /-- the start state -/
  | s
  /-- the terminal state -/
  | t
  deriving DecidableEq

/-- The enumeration `[s, t]` of the states.

It has no parameters; the result is the instance. -/
instance : Enum St := ⟨[.s, .t], fun x => by cases x <;> decide, by decide⟩

/-- **A component with one move**: chance moves from `s` to the terminal state `t`; every move has
the law of waiting times `h`; the information state is trivial.

* `h`: the law of waiting times of every move

The result is an event game form over `sig` with states `St` and scalars `ℚ`. -/
def form (h : WaitLaw ℚ) : EventGameForm sig St ℚ where
  info := fun _ _ => ()
  pre := fun x => match x with
    | .s => FinDist.pure ((), .s)
    | .t => FinDist.zero
  land := fun _ _ _ => FinDist.pure .t
  hold := fun _ => h
  wp := fun _ _ => true
  rank := fun x => match x with
    | .s => 1
    | .t => 0

/-- **The instant component**: `form` with no wait.

It has no parameters; the result is an event game form. -/
def Gi : EventGameForm sig St ℚ := form NoWait.noWait

/-- **The clock component**: `form` with the clock of rate 1.

It has no parameters; the result is an event game form. -/
def Gc : EventGameForm sig St ℚ := form (clockLaw 1)

/-- The instant component is a component of the clock product with the rate -2 at every state and
every state an instant (`ClockForm` constrains the rates only at timed states).

It has no parameters; the result is `Gi.ClockForm (fun _ => -2) (fun _ => true)`. -/
theorem Gi_clockForm : Gi.ClockForm (fun _ => -2) (fun _ => true) where
  wf := Gi.wfB_iff.1 (by decide +kernel)
  oneMove := fun _ _ => rfl
  laws := fun _ _ => rfl
  rate_pos := fun _ h _ => absurd h (by decide)

/-- The clock component is a component of the clock product with the rate 1 at every state and no
instant state.

It has no parameters; the result is `Gc.ClockForm (fun _ => 1) (fun _ => false)`. -/
theorem Gc_clockForm : Gc.ClockForm (fun _ => 1) (fun _ => false) where
  wf := Gc.wfB_iff.1 (by decide +kernel)
  oneMove := fun _ _ => rfl
  laws := fun _ _ => rfl
  rate_pos := fun _ _ _ => one_pos

/-- **The move of the product whose law of waiting times is not well-formed**: from the state
`(s, s, joint₂ s)` (not reachable from an idle state, since `s` is no instant of the clock
component) component 2 moves to `t`; the law is the clock of the total rate `-2 + 1 = -1`.

It has no parameters; the result is a move of the product. -/
def badMove : Move (GameSig.par sig sig id) (ClockState St St) :=
  ⟨(.s, .s, .joint₂ .s), .inr (), (.s, .s, .joint₂ .s), .inr (), (.s, .t, .idle)⟩

/-- **The profile of a component**: chance plays its only action.

It has no parameters; the result is a profile of `sig`. -/
def pol : Profile sig ℚ := fun _ _ => FinDist.pure ()

/-- `pol` is a policy.

It has no parameters; the result is `pol.IsPolicy`. -/
theorem pol_isPolicy : pol.IsPolicy :=
  ⟨fun _ _ _ _ => List.mem_singleton.2 rfl, fun _ _ _ => FinDist.isProb_pure _⟩

/-- The lift of `pol` charges menu actions only.

It has no parameters; the result is `(Gc.lift pol).OnMenu Gc`. -/
theorem pol_onMenu : (Gc.lift pol).OnMenu Gc := fun _ _ _ _ => List.mem_singleton.2 rfl

/-- **The product of two clock components**: `parC` of `Gc` with itself along the identity, the
rate 1 everywhere and no instant state.

It has no parameters; the result is an event game form. -/
abbrev P : EventGameForm (GameSig.par sig sig id) (ClockState St St) ℚ :=
  EventGameForm.parC Gc Gc id id clockLaw (fun _ => 1) (fun _ => false) (fun _ => 1)
    (fun _ => false)

/-- The lift of the product profile charges menu actions only.

It has no parameters; the result is `(P.lift (Profile.par sig sig id pol pol)).OnMenu P`. -/
theorem polP_onMenu : (P.lift (Profile.par sig sig id pol pol)).OnMenu P := by
  rintro (e | e) y a ha
  · obtain ⟨b, -, rfl⟩ := FinDist.charges_map_iff.1 ha
    exact List.mem_singleton.2 rfl
  · obtain ⟨b, -, rfl⟩ := FinDist.charges_map_iff.1 ha
    exact List.mem_singleton.2 rfl

/-- The goal `{t}` of the clock component is persistent.

It has no parameters; the result is `Gc.Persistent fun x => decide (x = .t)`. -/
theorem pers_t : Gc.Persistent fun x => decide (x = .t) := by
  rintro ⟨src, e, y, a, dst⟩ ⟨-, -, hland⟩ -
  rw [FinDist.Charges.of_pure hland]
  rfl

/-- The empty goal of the clock component is persistent.

It has no parameters; the result is `Gc.Persistent fun _ => false`. -/
theorem pers_none : Gc.Persistent fun _ => false := fun _ _ h => absurd h Bool.false_ne_true

/-- **The states of the product**, by decreasing rank.

The result is the list of the four pairs of states, each with the phase `idle`. -/
def states : List (ClockState St St) :=
  [(.s, .s, .idle), (.t, .s, .idle), (.s, .t, .idle), (.t, .t, .idle)]

end parSGCClockCounter

namespace EventGameForm

open parSGCClockCounter in
/-- **`ParCWF` is false** (ruling 112): `ClockForm` asks a positive rate only at the timed states
that are not terminal, and the law of waiting times of component 2's move from a state of phase
`joint₂` is the clock of the sum of the rates when that state of component 2 is no instant.  Such
a state is not reached from an idle state (a joint instant needs both states instants), but `WF`
asks well-formed laws at every move.  The counter-model (`parSGCClockCounter`): component 1 is
`Gi`, one instant move with the rate -2, component 2 is `Gc`, one move under the clock of rate 1;
`badMove`, from `(s, s, joint₂ s)`, has the law `clockLaw (-1)`.  The repair, with rates of
component 1 that are not negative, is `parC_wf_of_rate_nonneg`
(`SafeAgents/Models/Domains/Parallel/ClocksProof.lean`).

It has no parameters; the result is the negation of `ParCWF`. -/
theorem not_parCWF : ¬ ParCWF := by
  intro h
  have hw := (h Gi Gc id id (fun _ => -2) (fun _ => true) (fun _ => 1) (fun _ => false)
    (GameSig.IsMatching.id sig) (fun _ _ _ => rfl) Gi_clockForm Gc_clockForm).hold_wf badMove
    (by decide +kernel)
  exact absurd hw (by decide +kernel)

open parSGCClockCounter in
/-- **`ParCGacAndAddOr` is false** (ruling 112): for a negative discount rate the weight
`Λ / (Λ + ω)` of a clock divides by 0 where `Λ = -ω`, and a field gives 0 there.  The
counter-model (`parSGCClockCounter`): both components are `Gc`, one move from `s` to `t` under the
clock of rate 1, with `g₁ = {t}`, `g₂ = ∅`, `ω = -1`; at `(s, s, idle)` the capabilities of the
pair and of the disjunction are 0 and 1, those of the components 0 and 0 (the weight of the clock
of rate 1 is `1 / 0 = 0`, that of the race `2 / 1 = 2`), evaluated by the kernel with
`gac_eq_table`.  The repair with `0 ≤ ω` is `parC_gac_and_add_or_of_nonneg`.

It has no parameters; the result is the negation of `ParCGacAndAddOr`. -/
theorem not_parCGacAndAddOr : ¬ ParCGacAndAddOr := by
  intro h
  have hP : ∀ g : ClockState St St → Bool,
      P.gac (P.weight (WaitLaw.discount (-1) fun _ => 1)) (P.lift (Profile.par sig sig id pol pol))
        g (fun _ => 0) (.s, .s, .idle)
      = P.gacTable (P.weight (WaitLaw.discount (-1) fun _ => 1))
        (P.lift (Profile.par sig sig id pol pol)) g (fun _ => 0) states (.s, .s, .idle) :=
    fun g => P.gac_eq_table _ _ polP_onMenu g _ states (by decide +kernel) _ (by decide)
  have hG : ∀ g : St → Bool,
      Gc.gac (Gc.weight (WaitLaw.discount (-1) fun _ => 1)) (Gc.lift pol) g (fun _ => 0) .s
      = Gc.gacTable (Gc.weight (WaitLaw.discount (-1) fun _ => 1)) (Gc.lift pol) g (fun _ => 0)
        [.s, .t] .s :=
    fun g => Gc.gac_eq_table _ _ pol_onMenu g _ [.s, .t] (by decide +kernel) _ (by decide)
  have := h (G₁ := Gc) (G₂ := Gc) (μ := id) (κ := id) (Λ₁ := fun _ => 1)
    (inst₁ := fun _ => false) (Λ₂ := fun _ => 1) (inst₂ := fun _ => false)
    (GameSig.IsMatching.id sig) (fun _ _ _ => rfl) Gc_clockForm Gc_clockForm pol_isPolicy
    pol_isPolicy pers_t pers_none (-1) (fun _ => 1) .s .s
  rw [hP, hP, hG, hG] at this
  exact absurd this (by decide +kernel)

end EventGameForm

end SafeAgents
