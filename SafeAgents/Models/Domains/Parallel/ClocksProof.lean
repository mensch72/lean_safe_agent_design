import SafeAgents.Models.Domains.Parallel.Clocks
import SafeAgents.Models.Discount

/-!
# The laws of the clock product: proofs

The rank law and the addition of the jump intensities of the clock product `parC`
(`SafeAgents/Models/Domains/Parallel/Clocks.lean`), stated in `Trial/Parallel/Clocks.lean` and
moved here with their statements and documentation comments unchanged, except for their status.
The statement of the trial that the product is well-formed is false (`not_parCWF`, in the trial
file): at a state of phase `joint₂` that no idle state reaches, the law of waiting times is the
clock of a total rate in which component 1's rate at an instant state, which `ClockForm` leaves
free, may make the total negative; the repair beside it, `parC_wf_of_rate_nonneg`, asks that the
rates of component 1 are not negative.

The proofs read the moves of the product through `parC_isMove_cases` (four kinds: a move of one
component alone, as an instant or in the race of the clocks, and the two moves of a joint
instant) and its draws through `parC_pre_charges`.  Specification: `notes/parallel-evolution.md`,
Sections 1.2, 2.7 and 5; Stage 3, Phase A, wave 11 (helper prefix `parSGC`).
-/

namespace SafeAgents

variable {S₁ S₂ : GameSig} {X₁ X₂ K D : Type}

namespace EventGameForm

/-- The empty law charges no point (a helper of this file).

* `K`: the scalars
* `[Zero K]`: the 0 that "charged" refers to
* `α`: the points
* `a`: a point

The result is `¬ FinDist.zero.Charges a`. -/
private theorem parSGC_not_charges_zero [Zero K] {α : Type} (a : α) :
    ¬ (FinDist.zero : FinDist K α).Charges a := by
  rintro ⟨w, hw, -⟩
  simp [FinDist.zero] at hw

/-- A point charged by the sum of two laws is charged by one of them (a helper of this file).

* `K`: the scalars
* `[Zero K]`: the 0 that "charged" refers to
* `α`: the points
* `d`, `d'`: the two laws
* `a`: the point
* `h`: `d.add d'` charges `a`

The result is `d.Charges a ∨ d'.Charges a`. -/
private theorem parSGC_charges_add [Zero K] {α : Type} {d d' : FinDist K α} {a : α}
    (h : (d.add d').Charges a) : d.Charges a ∨ d'.Charges a := by
  obtain ⟨w, hw, hne⟩ := h
  rcases List.mem_append.1 hw with hw | hw
  · exact Or.inl ⟨w, hw, hne⟩
  · exact Or.inr ⟨w, hw, hne⟩

/-- Reweighting the race of two laws, with the shares `r₁ / (r₁ + r₂)` and `r₂ / (r₁ + r₂)`, by
the total `r₁ + r₂` gives the two laws reweighted by `r₁` and `r₂` (a helper of this file).

* `K`: the scalars
* `[Field K]`: the division of the rates
* `α₁`, `α₂`, `β`: the points of the two laws and of the race
* `d₁`, `d₂`: the two laws
* `f₁`, `f₂`: the embeddings of their points into the race
* `r₁`, `r₂`: the two rates
* `h0`: `r₁ + r₂ ≠ 0`

The result is the equation of the two finite laws, entry by entry. -/
private theorem parSGC_reweight_race [Field K] {α₁ α₂ β : Type} (d₁ : FinDist K α₁)
    (d₂ : FinDist K α₂) (f₁ : α₁ → β) (f₂ : α₂ → β) {r₁ r₂ : K} (h0 : r₁ + r₂ ≠ 0) :
    ((((d₁.reweight fun _ => r₁ / (r₁ + r₂)).map f₁).add
        ((d₂.reweight fun _ => r₂ / (r₁ + r₂)).map f₂)).reweight fun _ => r₁ + r₂)
      = ((d₁.reweight fun _ => r₁).map f₁).add ((d₂.reweight fun _ => r₂).map f₂) := by
  simp only [FinDist.reweight, FinDist.map, FinDist.add, List.map_append, List.map_map,
    FinDist.mk.injEq]
  congr 1 <;> refine List.map_congr_left fun p _ => ?_ <;>
    simp [mul_assoc, div_mul_cancel₀ _ h0]

section Moves

variable [Field K] [DecidableEq K] [NoWait D] {G₁ : EventGameForm S₁ X₁ K D}
  {G₂ : EventGameForm S₂ X₂ K D} {μ : S₁.M → S₂.M} {κ : S₂.M → S₁.M} {clock : K → D}
  {Λ₁ : X₁ → K} {inst₁ : X₁ → Bool} {Λ₂ : X₂ → K} {inst₂ : X₂ → Bool}

/-- **The moves of the clock product**, in four kinds: a move of component 1 alone from an idle
state, as an instant or in the race of the clocks; a move of component 2 alone, likewise; the
first move of a joint instant (component 1's); the second move of a joint instant (component
2's, from a state of phase `joint₂ new`).

* `S₁`, `S₂`, `X₁`, `X₂`, `K`, `D`: as in `parC`
* `[Field K]`, `[DecidableEq K]`, `[NoWait D]`: as in `parC`
* `G₁`, `G₂`, `μ`, `κ`, `clock`, `Λ₁`, `inst₁`, `Λ₂`, `inst₂`: the data of `parC`
* `hm`: every owner of a draw of `G₂` is matched back to itself (`ParMatched`)
* `src`, `e`, `y`, `a`, `dst`: the source, event type, pre-event state, action and landing
  state of a move
* `h`: `⟨src, e, y, a, dst⟩` is a move of `parC G₁ G₂ μ κ clock Λ₁ inst₁ Λ₂ inst₂`

The result is the disjunction of the four kinds; in the first two, the component moves as an
instant (`inst x = true`) or the state is a race of two clocks of positive total rate. -/
theorem parC_isMove_cases (hm : ParMatched G₂ μ κ) {src : ClockState X₁ X₂} {e : S₁.E ⊕ S₂.E}
    {y : ClockState X₁ X₂} {a : S₁.A ⊕ S₂.A} {dst : ClockState X₁ X₂}
    (h : (parC G₁ G₂ μ κ clock Λ₁ inst₁ Λ₂ inst₂).IsMove ⟨src, e, y, a, dst⟩) :
    (∃ x₁ x₂ e₁ y₁ a₁ x₁', G₁.IsMove ⟨x₁, e₁, y₁, a₁, x₁'⟩ ∧ src = (x₁, x₂, .idle) ∧
      (inst₁ x₁ = true ∨ ((inst₁ x₁ && !G₁.isTerminal x₁) = false ∧
        (inst₂ x₂ && !G₂.isTerminal x₂) = false ∧ rateAt G₁ Λ₁ x₁ + rateAt G₂ Λ₂ x₂ ≠ 0)) ∧
      e = .inl e₁ ∧ y = (y₁, x₂, .idle) ∧ a = .inl a₁ ∧ dst = (x₁', x₂, .idle)) ∨
    (∃ x₁ x₂ e₂ y₂ a₂ x₂', G₂.IsMove ⟨x₂, e₂, y₂, a₂, x₂'⟩ ∧ src = (x₁, x₂, .idle) ∧
      (inst₂ x₂ = true ∨ ((inst₁ x₁ && !G₁.isTerminal x₁) = false ∧
        (inst₂ x₂ && !G₂.isTerminal x₂) = false ∧ rateAt G₁ Λ₁ x₁ + rateAt G₂ Λ₂ x₂ ≠ 0)) ∧
      e = .inr e₂ ∧ y = (x₁, y₂, .idle) ∧ a = .inr a₂ ∧ dst = (x₁, x₂', .idle)) ∨
    (∃ x₁ x₂ e₁ y₁ a₁ x₁', G₁.IsMove ⟨x₁, e₁, y₁, a₁, x₁'⟩ ∧ src = (x₁, x₂, .idle) ∧
      inst₁ x₁ = true ∧ (inst₂ x₂ && !G₂.isTerminal x₂) = true ∧
      e = .inl e₁ ∧ y = (y₁, x₂, .joint₁ x₁) ∧ a = .inl a₁ ∧ dst = (x₁, x₂, .joint₂ x₁')) ∨
    (∃ x₁ x₂ new e₂ y₂ a₂ x₂', G₂.IsMove ⟨x₂, e₂, y₂, a₂, x₂'⟩ ∧ src = (x₁, x₂, .joint₂ new) ∧
      e = .inr e₂ ∧ y = (x₁, y₂, .joint₂ new) ∧ a = .inr a₂ ∧ dst = (new, x₂', .idle)) := by
  obtain ⟨x₁, x₂, φ⟩ := src
  obtain ⟨hpre, hmenu, hland⟩ := h
  have act₁ : ∀ e₁ y, a ∈ (parC G₁ G₂ μ κ clock Λ₁ inst₁ Λ₂ inst₂).menuAt (.inl e₁) y →
      ∃ a₁, a = .inl a₁ ∧ a₁ ∈ G₁.menuAt e₁ y.1 := by
    intro e₁ y ha
    simp only [menuAt, infoAt, parC, GameSig.par] at ha
    obtain ⟨a₁, ha₁, rfl⟩ := List.mem_map.1 ha
    exact ⟨a₁, rfl, ha₁⟩
  have act₂ : ∀ z₂ e₂ y, (G₂.pre z₂).Charges (e₂, y.2.1) →
      a ∈ (parC G₁ G₂ μ κ clock Λ₁ inst₁ Λ₂ inst₂).menuAt (.inr e₂) y →
      ∃ a₂, a = .inr a₂ ∧ a₂ ∈ G₂.menuAt e₂ y.2.1 := by
    intro z₂ e₂ y hc ha
    simp only [menuAt, infoAt, parC, GameSig.par] at ha
    obtain ⟨a₂, ha₂, rfl⟩ := List.mem_map.1 ha
    refine ⟨a₂, rfl, ?_⟩
    simp only [menuAt, infoAt]
    rwa [← hm z₂ (e₂, y.2.1) hc]
  cases φ
  case joint₁ old => exact absurd hpre (parSGC_not_charges_zero _)
  case joint₂ new =>
    obtain ⟨p, hp, hpy⟩ := FinDist.charges_map_iff.1 hpre
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpy
    obtain ⟨a₂, rfl, ha₂⟩ := act₂ x₂ p.1 _ hp hmenu
    obtain ⟨x₂', hx₂', rfl⟩ := FinDist.charges_map_iff.1 hland
    exact Or.inr (Or.inr (Or.inr ⟨x₁, x₂, new, p.1, p.2, a₂, x₂', ⟨hp, ha₂, hx₂'⟩, rfl, rfl, rfl,
      rfl, rfl⟩))
  case idle =>
    simp only [parC] at hpre
    split_ifs at hpre with h12 h1 h2
    · obtain ⟨p, hp, hpy⟩ := FinDist.charges_map_iff.1 hpre
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpy
      obtain ⟨a₁, rfl, ha₁⟩ := act₁ p.1 _ hmenu
      obtain ⟨x₁', hx₁', rfl⟩ := FinDist.charges_map_iff.1 hland
      simp only [Bool.and_eq_true] at h12
      exact Or.inr (Or.inr (Or.inl ⟨x₁, x₂, p.1, p.2, a₁, x₁', ⟨hp, ha₁, hx₁'⟩, rfl, h12.1.1,
        by rw [Bool.and_eq_true]; exact h12.2, rfl, rfl, rfl, rfl⟩))
    · obtain ⟨p, hp, hpy⟩ := FinDist.charges_map_iff.1 hpre
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpy
      obtain ⟨a₁, rfl, ha₁⟩ := act₁ p.1 _ hmenu
      obtain ⟨x₁', hx₁', rfl⟩ := FinDist.charges_map_iff.1 hland
      simp only [Bool.and_eq_true] at h1
      exact Or.inl ⟨x₁, x₂, p.1, p.2, a₁, x₁', ⟨hp, ha₁, hx₁'⟩, rfl, Or.inl h1.1, rfl, rfl, rfl,
        rfl⟩
    · obtain ⟨p, hp, hpy⟩ := FinDist.charges_map_iff.1 hpre
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpy
      obtain ⟨a₂, rfl, ha₂⟩ := act₂ x₂ p.1 _ hp hmenu
      obtain ⟨x₂', hx₂', rfl⟩ := FinDist.charges_map_iff.1 hland
      simp only [Bool.and_eq_true] at h2
      exact Or.inr (Or.inl ⟨x₁, x₂, p.1, p.2, a₂, x₂', ⟨hp, ha₂, hx₂'⟩, rfl, Or.inl h2.1, rfl,
        rfl, rfl, rfl⟩)
    all_goals
      by_cases h0 : rateAt G₁ Λ₁ x₁ + rateAt G₂ Λ₂ x₂ = 0
      · simp only [h0] at hpre
        exact absurd hpre (parSGC_not_charges_zero _)
      · simp only [h0] at hpre
        have hr : (inst₁ x₁ && !G₁.isTerminal x₁) = false ∧
            (inst₂ x₂ && !G₂.isTerminal x₂) = false ∧ rateAt G₁ Λ₁ x₁ + rateAt G₂ Λ₂ x₂ ≠ 0 :=
          ⟨by simpa using h1, by simpa using h2, h0⟩
        rcases parSGC_charges_add hpre with hc | hc
        · obtain ⟨p, hp, hpy⟩ := FinDist.charges_map_iff.1 hc
          have hp' := FinDist.charges_reweight hp
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpy
          obtain ⟨a₁, rfl, ha₁⟩ := act₁ p.1 _ hmenu
          obtain ⟨x₁', hx₁', rfl⟩ := FinDist.charges_map_iff.1 hland
          exact Or.inl ⟨x₁, x₂, p.1, p.2, a₁, x₁', ⟨hp', ha₁, hx₁'⟩, rfl, Or.inr hr, rfl, rfl,
            rfl, rfl⟩
        · obtain ⟨p, hp, hpy⟩ := FinDist.charges_map_iff.1 hc
          have hp' := FinDist.charges_reweight hp
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpy
          obtain ⟨a₂, rfl, ha₂⟩ := act₂ x₂ p.1 _ hp' hmenu
          obtain ⟨x₂', hx₂', rfl⟩ := FinDist.charges_map_iff.1 hland
          exact Or.inr (Or.inl ⟨x₁, x₂, p.1, p.2, a₂, x₂', ⟨hp', ha₂, hx₂'⟩, rfl, Or.inr hr, rfl,
            rfl, rfl, rfl⟩)

/-- **The draws of the clock product**: a draw charged by `parC` is a draw of one component,
tagged with its side, charged by that component at some state.

* `S₁`, `S₂`, `X₁`, `X₂`, `K`, `D`: as in `parC`
* `[Field K]`, `[DecidableEq K]`, `[NoWait D]`: as in `parC`
* `G₁`, `G₂`, `μ`, `κ`, `clock`, `Λ₁`, `inst₁`, `Λ₂`, `inst₂`: the data of `parC`
* `x`: the state of the product
* `e`, `y`: the event type and the pre-event state of the draw
* `h`: the pre-event law of the product at `x` charges `(e, y)`

The result is: `e = inl e₁` and `G₁` charges `(e₁, y.1)` at some state, or `e = inr e₂` and `G₂`
charges `(e₂, y.2.1)` at some state. -/
theorem parC_pre_charges {x : ClockState X₁ X₂} {e : S₁.E ⊕ S₂.E} {y : ClockState X₁ X₂}
    (h : ((parC G₁ G₂ μ κ clock Λ₁ inst₁ Λ₂ inst₂).pre x).Charges (e, y)) :
    (∃ e₁ z₁, e = .inl e₁ ∧ (G₁.pre z₁).Charges (e₁, y.1)) ∨
      (∃ e₂ z₂, e = .inr e₂ ∧ (G₂.pre z₂).Charges (e₂, y.2.1)) := by
  obtain ⟨x₁, x₂, φ⟩ := x
  cases φ
  case joint₁ old => exact absurd h (parSGC_not_charges_zero _)
  case joint₂ new =>
    obtain ⟨p, hp, hpy⟩ := FinDist.charges_map_iff.1 h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpy
    exact Or.inr ⟨p.1, x₂, rfl, hp⟩
  case idle =>
    simp only [parC] at h
    split_ifs at h
    · obtain ⟨p, hp, hpy⟩ := FinDist.charges_map_iff.1 h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpy
      exact Or.inl ⟨p.1, x₁, rfl, hp⟩
    · obtain ⟨p, hp, hpy⟩ := FinDist.charges_map_iff.1 h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpy
      exact Or.inl ⟨p.1, x₁, rfl, hp⟩
    · obtain ⟨p, hp, hpy⟩ := FinDist.charges_map_iff.1 h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpy
      exact Or.inr ⟨p.1, x₂, rfl, hp⟩
    all_goals
      by_cases h0 : rateAt G₁ Λ₁ x₁ + rateAt G₂ Λ₂ x₂ = 0
      · simp only [h0] at h
        exact absurd h (parSGC_not_charges_zero _)
      · simp only [h0] at h
        rcases parSGC_charges_add h with hc | hc
        · obtain ⟨p, hp, hpy⟩ := FinDist.charges_map_iff.1 hc
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpy
          exact Or.inl ⟨p.1, x₁, rfl, FinDist.charges_reweight hp⟩
        · obtain ⟨p, hp, hpy⟩ := FinDist.charges_map_iff.1 hc
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpy
          exact Or.inr ⟨p.1, x₂, rfl, FinDist.charges_reweight hp⟩

end Moves

section Statements

variable [Field K] [DecidableEq K] [NoWait D] (G₁ : EventGameForm S₁ X₁ K D)
  (G₂ : EventGameForm S₂ X₂ K D) (μ : S₁.M → S₂.M) (κ : S₂.M → S₁.M) (clock : K → D)
  (Λ₁ : X₁ → K) (inst₁ : X₁ → Bool) (Λ₂ : X₂ → K) (inst₂ : X₂ → Bool)

/-- the rank law of the clock product

* `S₁`, `S₂`, `X₁`, `X₂`: the signatures and the states of the two components
* `K`, `D`: the scalars and the laws of waiting times
* `[Field K]`, `[DecidableEq K]`: the division of the rates and the test of the total rate 0
* `[NoWait D]`: the law of no wait in `D`
* `G₁`, `G₂`: the two event game forms
* `μ`: the mover of component 2 whose information a mover of the product reads there
* `κ`: the matching: the mover of the product that owns an event type of component 2
* `clock`: the law in `D` of the clock of each rate
* `Λ₁`, `Λ₂`: the rates of the two components at their states
* `inst₁`, `inst₂`: the instant states of the two components
* `hm`: every owner of a draw of `G₂` is matched back to itself (`ParMatched`)
* `h₁`, `h₂`: the rank laws of `G₁` and `G₂`

The result is the rank law of `parC G₁ G₂ μ κ clock Λ₁ inst₁ Λ₂ inst₂` (proved). -/
theorem parC_rankLaw (hm : ParMatched G₂ μ κ) (h₁ : G₁.RankLaw) (h₂ : G₂.RankLaw) :
    (parC G₁ G₂ μ κ clock Λ₁ inst₁ Λ₂ inst₂).RankLaw := by
  rintro ⟨src, e, y, a, dst⟩ h
  rcases parC_isMove_cases hm h with
    ⟨x₁, x₂, e₁, y₁, a₁, x₁', hmv, rfl, -, rfl, rfl, rfl, rfl⟩ |
    ⟨x₁, x₂, e₂, y₂, a₂, x₂', hmv, rfl, -, rfl, rfl, rfl, rfl⟩ |
    ⟨x₁, x₂, e₁, y₁, a₁, x₁', hmv, rfl, -, -, rfl, rfl, rfl, rfl⟩ |
    ⟨x₁, x₂, new, e₂, y₂, a₂, x₂', hmv, rfl, rfl, rfl, rfl, rfl⟩
  · have := h₁ _ hmv
    show G₁.rank x₁' + G₂.rank x₂ < G₁.rank x₁ + G₂.rank x₂
    exact Nat.add_lt_add_right this _
  · have := h₂ _ hmv
    show G₁.rank x₁ + G₂.rank x₂' < G₁.rank x₁ + G₂.rank x₂
    exact Nat.add_lt_add_left this _
  · have := h₁ _ hmv
    show G₁.rank x₁' + G₂.rank x₂ < G₁.rank x₁ + G₂.rank x₂
    exact Nat.add_lt_add_right this _
  · have := h₂ _ hmv
    show G₁.rank new + G₂.rank x₂' < G₁.rank new + G₂.rank x₂
    exact Nat.add_lt_add_left this _

/-- **the jump intensities add**: at an idle state where neither component is an instant and the
rates do not both vanish, the product's draw law times the sum of the rates is component 1's draw
law times its rate plus component 2's times its rate

* `S₁`, `S₂`, `X₁`, `X₂`: the signatures and the states of the two components
* `K`, `D`: the scalars and the laws of waiting times
* `[Field K]`, `[DecidableEq K]`: the division of the rates and the test of the total rate 0
* `[NoWait D]`: the law of no wait in `D`
* `G₁`, `G₂`: the two event game forms
* `μ`: the mover of component 2 whose information a mover of the product reads there
* `κ`: the matching: the mover of the product that owns an event type of component 2
* `clock`: the law in `D` of the clock of each rate
* `Λ₁`, `Λ₂`: the rates of the two components at their states
* `inst₁`, `inst₂`: the instant states of the two components
* `x₁`, `x₂`: the states of the two components
* `h₁`, `h₂`: neither `x₁` nor `x₂` is an instant state that is not terminal
* `h0`: the two rates (0 at a terminal state) do not sum to 0

The result is the equation `(Λ₁ + Λ₂) · R(x₁, x₂, idle) = Λ₁ · R₁(x₁) ⊕ Λ₂ · R₂(x₂)` of the
denoted draw laws, the draws of each component tagged with its side (proved). -/
theorem parC_rates (x₁ : X₁) (x₂ : X₂) (h₁ : (inst₁ x₁ && !G₁.isTerminal x₁) = false)
    (h₂ : (inst₂ x₂ && !G₂.isTerminal x₂) = false)
    (h0 : rateAt G₁ Λ₁ x₁ + rateAt G₂ Λ₂ x₂ ≠ 0) :
    (((parC G₁ G₂ μ κ clock Λ₁ inst₁ Λ₂ inst₂).pre (x₁, x₂, .idle)).reweight
        fun _ => rateAt G₁ Λ₁ x₁ + rateAt G₂ Λ₂ x₂).toFinsupp
      = ((((G₁.pre x₁).reweight fun _ => rateAt G₁ Λ₁ x₁).map fun p =>
            ((Sum.inl p.1 : S₁.E ⊕ S₂.E), ((p.2, x₂, .idle) : ClockState X₁ X₂))).add
          (((G₂.pre x₂).reweight fun _ => rateAt G₂ Λ₂ x₂).map fun p =>
            ((Sum.inr p.1 : S₁.E ⊕ S₂.E), ((x₁, p.2, .idle) : ClockState X₁ X₂)))).toFinsupp := by
  congr 1
  simp only [parC, h₁, h₂, h0, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  exact parSGC_reweight_race _ _ _ _ h0

end Statements

/-- A state with a charged draw is not terminal (a helper of this file).

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times
* `[Zero K]`: the weight 0
* `G`: the game form
* `x`: the state
* `p`: the draw
* `h`: the pre-event law of `G` at `x` charges `p`

The result is `G.isTerminal x = false`. -/
private theorem parSGC_not_terminal {S : GameSig} {X : Type} [Zero K] {G : EventGameForm S X K D}
    {x : X} {p : S.E × X} (h : (G.pre x).Charges p) : G.isTerminal x = false := by
  obtain ⟨w, hw, -⟩ := h
  cases hx : (G.pre x).entries with
  | nil => rw [hx] at hw; cases hw
  | cons q l => simp [isTerminal, hx]

/-- The clock law of a positive rate is well-formed (a helper of this file).

* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: an ordered field
* `Λ`: the rate
* `h`: `0 < Λ`

The result is `(clockLaw Λ).WF`. -/
private theorem parSGC_clockLaw_wf [Field K] [LinearOrder K] [IsStrictOrderedRing K] {Λ : K}
    (h : 0 < Λ) : (clockLaw Λ).WF :=
  ⟨FinDist.isProb_pure _, fun ps hps p hp => by
    rw [FinDist.Charges.of_pure hps, List.mem_singleton] at hp
    subst hp
    exact h⟩

/-- The total mass of the image of a law is its mass (a helper of this file).

* `K`: the scalars
* `[AddMonoid K]`: the weights are added
* `α`, `β`: the old and the new points
* `d`: the law
* `f`: the map

The result is `(d.map f).mass = d.mass`. -/
private theorem parSGC_mass_map [AddMonoid K] {α β : Type} (d : FinDist K α) (f : α → β) :
    (d.map f).mass = d.mass := by
  simp [FinDist.mass, FinDist.map, Function.comp_def]

/-- The race of two laws reweighted by factors that are not negative has weights that are not
negative (a helper of this file).

* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: an ordered field
* `α₁`, `α₂`, `β`: the points of the two laws and of the race
* `d₁`, `d₂`: the two laws
* `hd₁`, `hd₂`: their weights are not negative
* `f₁`, `f₂`: the embeddings of their points into the race
* `c₁`, `c₂`: the two factors
* `hc₁`, `hc₂`: `0 ≤ c₁`, `0 ≤ c₂`

The result is that the sum of the two reweighted images has weights that are not negative. -/
private theorem parSGC_race_nonneg [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {α₁ α₂ β : Type} {d₁ : FinDist K α₁} {d₂ : FinDist K α₂} (hd₁ : d₁.NonNeg) (hd₂ : d₂.NonNeg)
    (f₁ : α₁ → β) (f₂ : α₂ → β) {c₁ c₂ : K} (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) :
    (((d₁.reweight fun _ => c₁).map f₁).add ((d₂.reweight fun _ => c₂).map f₂)).NonNeg := by
  intro q hq
  rcases List.mem_append.1 hq with hq | hq
  · obtain ⟨p, hp, rfl⟩ := FinDist.mem_entries_map.1 hq
    obtain ⟨p', hp', rfl⟩ := FinDist.mem_entries_reweight.1 hp
    exact mul_nonneg (hd₁ p' hp') hc₁
  · obtain ⟨p, hp, rfl⟩ := FinDist.mem_entries_map.1 hq
    obtain ⟨p', hp', rfl⟩ := FinDist.mem_entries_reweight.1 hp
    exact mul_nonneg (hd₂ p' hp') hc₂

/-- The race of two laws with the shares `r₁ / (r₁ + r₂)` and `r₂ / (r₁ + r₂)` has mass 1 if each
law's mass times its share is the share (a helper of this file).

* `K`: the scalars
* `[Field K]`: the division of the rates
* `α₁`, `α₂`, `β`: the points of the two laws and of the race
* `d₁`, `d₂`: the two laws
* `f₁`, `f₂`: the embeddings of their points into the race
* `r₁`, `r₂`: the two rates
* `h0`: `r₁ + r₂ ≠ 0`
* `e₁`, `e₂`: the mass of `dᵢ` times `rᵢ / (r₁ + r₂)` is `rᵢ / (r₁ + r₂)`

The result is that the race has mass 1. -/
private theorem parSGC_race_mass [Field K] {α₁ α₂ β : Type} {d₁ : FinDist K α₁}
    {d₂ : FinDist K α₂} (f₁ : α₁ → β) (f₂ : α₂ → β) {r₁ r₂ : K} (h0 : r₁ + r₂ ≠ 0)
    (e₁ : d₁.mass * (r₁ / (r₁ + r₂)) = r₁ / (r₁ + r₂))
    (e₂ : d₂.mass * (r₂ / (r₁ + r₂)) = r₂ / (r₁ + r₂)) :
    (((d₁.reweight fun _ => r₁ / (r₁ + r₂)).map f₁).add
      ((d₂.reweight fun _ => r₂ / (r₁ + r₂)).map f₂)).mass = 1 := by
  simp only [FinDist.mass, FinDist.add, FinDist.map, FinDist.reweight, List.map_append,
    List.sum_append, List.map_map, Function.comp_def, List.sum_map_mul_right] at e₁ e₂ ⊢
  rw [e₁, e₂, ← add_div, div_self h0]

section Laws

variable [Field K] [LinearOrder K] [IsStrictOrderedRing K]

omit [IsStrictOrderedRing K] in
/-- At a state that is not an instant that is not terminal the rate of a component of the clock
product is not negative (a helper of this file).

* `S`, `X`: the signature and the states
* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`: an ordered field
* `G`: the form
* `Λ`: its rates
* `inst`: its instant states
* `hc`: `G` is a component of the clock product with these rates and instants
* `x`: the state
* `h`: `x` is not an instant state that is not terminal

The result is `0 ≤ rateAt G Λ x`. -/
private theorem parSGC_rateAt_nonneg {S : GameSig} {X : Type} {G : EventGameForm S X K}
    {Λ : X → K} {inst : X → Bool} (hc : G.ClockForm Λ inst) {x : X}
    (h : (inst x && !G.isTerminal x) = false) : 0 ≤ rateAt G Λ x := by
  unfold rateAt
  cases ht : G.isTerminal x
  · rw [ht] at h
    simp only [Bool.not_false, Bool.and_true] at h
    exact (hc.rate_pos x h ht).le
  · exact le_rfl

omit [IsStrictOrderedRing K] in
/-- The pre-event mass of a well-formed form at a state, times the rate there over a number, is
the rate over that number (a helper of this file).

* `S`, `X`: the signature and the states
* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`: an ordered field
* `G`: the form
* `Λ`: its rates
* `hG`: `G` is well-formed
* `x`: the state
* `c`: the number

The result is `(G.pre x).mass * (rateAt G Λ x / c) = rateAt G Λ x / c`. -/
private theorem parSGC_mass_mul_rate {S : GameSig} {X : Type} {G : EventGameForm S X K}
    (Λ : X → K) (hG : G.WF) (x : X) (c : K) :
    (G.pre x).mass * (rateAt G Λ x / c) = rateAt G Λ x / c := by
  rcases hG.pre_mass x with h | h
  · simp [rateAt, h]
  · rw [h, one_mul]

variable {G₁ : EventGameForm S₁ X₁ K} {G₂ : EventGameForm S₂ X₂ K} {μ : S₁.M → S₂.M}
  {κ : S₂.M → S₁.M} {Λ₁ : X₁ → K} {inst₁ : X₁ → Bool} {Λ₂ : X₂ → K} {inst₂ : X₂ → Bool}

/-- **The laws of the clock product, repaired**: with rates of component 1 that are not negative
(also at its instant states, where `ClockForm` leaves them free) the clock product is
well-formed.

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
* `hΛ₁`: every rate of component 1 is not negative

The result is `(parC G₁ G₂ μ κ clockLaw Λ₁ inst₁ Λ₂ inst₂).WF` (proved). -/
theorem parC_wf_of_rate_nonneg (hμ : GameSig.IsMatching S₁ S₂ μ κ) (hm : ParMatched G₂ μ κ)
    (hc₁ : G₁.ClockForm Λ₁ inst₁) (hc₂ : G₂.ClockForm Λ₂ inst₂) (hΛ₁ : ∀ x, 0 ≤ Λ₁ x) :
    (parC G₁ G₂ μ κ clockLaw Λ₁ inst₁ Λ₂ inst₂).WF where
  pre_nonneg := by
    rintro ⟨x₁, x₂, φ⟩
    cases φ
    case joint₁ old => intro q hq; cases hq
    case joint₂ new => exact (hc₂.wf.pre_nonneg x₂).map _
    case idle =>
      generalize hd : (parC G₁ G₂ μ κ clockLaw Λ₁ inst₁ Λ₂ inst₂).pre (x₁, x₂, .idle) = d
      simp only [parC] at hd
      split_ifs at hd with h12 h1 h2
      · subst hd; exact (hc₁.wf.pre_nonneg x₁).map _
      · subst hd; exact (hc₁.wf.pre_nonneg x₁).map _
      · subst hd; exact (hc₂.wf.pre_nonneg x₂).map _
      all_goals
        by_cases h0 : rateAt G₁ Λ₁ x₁ + rateAt G₂ Λ₂ x₂ = 0
        · simp only [h0] at hd
          subst hd
          intro q hq
          exact absurd hq List.not_mem_nil
        · simp only [h0] at hd
          subst hd
          have hr₁ := parSGC_rateAt_nonneg hc₁ (by simpa using h1)
          have hr₂ := parSGC_rateAt_nonneg hc₂ (by simpa using h2)
          have hR : 0 ≤ rateAt G₁ Λ₁ x₁ + rateAt G₂ Λ₂ x₂ := add_nonneg hr₁ hr₂
          exact parSGC_race_nonneg (hc₁.wf.pre_nonneg x₁) (hc₂.wf.pre_nonneg x₂) _ _
            (div_nonneg hr₁ hR) (div_nonneg hr₂ hR)
  pre_mass := by
    rintro ⟨x₁, x₂, φ⟩
    cases φ
    case joint₁ old => exact Or.inl rfl
    case joint₂ new =>
      rcases hc₂.wf.pre_mass x₂ with h | h
      · left
        simp only [isTerminal, parC, FinDist.map, List.isEmpty_iff, List.map_eq_nil_iff] at h ⊢
        exact h
      · right
        rw [← h]
        exact parSGC_mass_map _ _
    case idle =>
      show ((parC G₁ G₂ μ κ clockLaw Λ₁ inst₁ Λ₂ inst₂).pre (x₁, x₂, .idle)).entries.isEmpty
          = true ∨ ((parC G₁ G₂ μ κ clockLaw Λ₁ inst₁ Λ₂ inst₂).pre (x₁, x₂, .idle)).mass = 1
      generalize hd : (parC G₁ G₂ μ κ clockLaw Λ₁ inst₁ Λ₂ inst₂).pre (x₁, x₂, .idle) = d
      simp only [parC] at hd
      split_ifs at hd with h12 h1 h2
      · subst hd
        right
        refine (parSGC_mass_map _ _).trans ?_
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at h12
        exact (hc₁.wf.pre_mass x₁).resolve_left (by simp [h12.1.2])
      · subst hd
        right
        refine (parSGC_mass_map _ _).trans ?_
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at h1
        exact (hc₁.wf.pre_mass x₁).resolve_left (by simp [h1.2])
      · subst hd
        right
        refine (parSGC_mass_map _ _).trans ?_
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at h2
        exact (hc₂.wf.pre_mass x₂).resolve_left (by simp [h2.2])
      all_goals
        by_cases h0 : rateAt G₁ Λ₁ x₁ + rateAt G₂ Λ₂ x₂ = 0
        · simp only [h0] at hd
          subst hd
          left; rfl
        · simp only [h0] at hd
          subst hd
          right
          exact parSGC_race_mass _ _ h0
            (parSGC_mass_mul_rate Λ₁ hc₁.wf x₁ (rateAt G₁ Λ₁ x₁ + rateAt G₂ Λ₂ x₂))
            (parSGC_mass_mul_rate Λ₂ hc₂.wf x₂ (rateAt G₁ Λ₁ x₁ + rateAt G₂ Λ₂ x₂))
  menu_ok := by
    rintro x ⟨e, y⟩ hp
    rcases parC_pre_charges hp with ⟨e₁, z₁, rfl, hc⟩ | ⟨e₂, z₂, rfl, hc⟩
    · show (G₁.menuAt e₁ y.1).map Sum.inl ≠ [] ∧ ((G₁.menuAt e₁ y.1).map Sum.inl).Nodup
      exact ⟨by simpa using (hc₁.wf.menu_ok _ _ hc).1,
        (hc₁.wf.menu_ok _ _ hc).2.map Sum.inl_injective⟩
    · show (S₂.menu e₂ (G₂.info (μ (κ (S₂.owner e₂))) y.2.1)).map Sum.inr ≠ [] ∧
        ((S₂.menu e₂ (G₂.info (μ (κ (S₂.owner e₂))) y.2.1)).map Sum.inr).Nodup
      rw [hm _ _ hc]
      show (G₂.menuAt e₂ y.2.1).map Sum.inr ≠ [] ∧ ((G₂.menuAt e₂ y.2.1).map Sum.inr).Nodup
      exact ⟨by simpa using (hc₂.wf.menu_ok _ _ hc).1,
        (hc₂.wf.menu_ok _ _ hc).2.map Sum.inr_injective⟩
  chance_forced := by
    rintro x ⟨e, y⟩ hp
    rcases parC_pre_charges hp with ⟨e₁, z₁, rfl, hc⟩ | ⟨e₂, z₂, rfl, hc⟩
    · show S₁.kind (S₁.owner e₁) = Kind.chance → ((G₁.menuAt e₁ y.1).map Sum.inl).length = 1
      rw [List.length_map]
      exact hc₁.wf.chance_forced _ _ hc
    · show S₁.kind (κ (S₂.owner e₂)) = Kind.chance →
        ((S₂.menu e₂ (G₂.info (μ (κ (S₂.owner e₂))) y.2.1)).map Sum.inr).length = 1
      have hk := hμ.kind_eq (κ (S₂.owner e₂))
      rw [hm _ _ hc] at hk ⊢
      rw [List.length_map, ← hk]
      exact hc₂.wf.chance_forced _ _ hc
  land_prob := by
    rintro x ⟨e, ⟨y₁, y₂, φ⟩⟩ hp a ha
    rcases parC_pre_charges hp with ⟨e₁, z₁, rfl, hc⟩ | ⟨e₂, z₂, rfl, hc⟩
    · change a ∈ (G₁.menuAt e₁ y₁).map Sum.inl at ha
      obtain ⟨a₁, ha₁, rfl⟩ := List.mem_map.1 ha
      cases φ <;> exact (hc₁.wf.land_prob _ _ hc a₁ ha₁).map _
    · change a ∈ (S₂.menu e₂ (G₂.info (μ (κ (S₂.owner e₂))) y₂)).map Sum.inr at ha
      rw [hm _ _ hc] at ha
      obtain ⟨a₂, ha₂, rfl⟩ := List.mem_map.1 ha
      cases φ <;> exact (hc₂.wf.land_prob _ _ hc a₂ ha₂).map _
  rank_lt := parC_rankLaw G₁ G₂ μ κ clockLaw Λ₁ inst₁ Λ₂ inst₂ hm hc₁.wf.rank_lt hc₂.wf.rank_lt
  hold_wf := by
    rintro ⟨src, e, y, a, dst⟩ hmv
    rcases parC_isMove_cases hm hmv with
      ⟨x₁, x₂, e₁, y₁, a₁, x₁', hmv₁, rfl, hr, rfl, rfl, rfl, rfl⟩ |
      ⟨x₁, x₂, e₂, y₂, a₂, x₂', hmv₂, rfl, hr, rfl, rfl, rfl, rfl⟩ |
      ⟨x₁, x₂, e₁, y₁, a₁, x₁', hmv₁, rfl, hi, -, rfl, rfl, rfl, rfl⟩ |
      ⟨x₁, x₂, new, e₂, y₂, a₂, x₂', hmv₂, rfl, rfl, rfl, rfl, rfl⟩
    · show WaitLaw.WF (if inst₁ x₁ then NoWait.noWait
        else clockLaw (rateAt G₁ Λ₁ x₁ + rateAt G₂ Λ₂ x₂))
      cases hi : inst₁ x₁
      · rcases hr with hr | ⟨h1, h2, h0⟩
        · simp [hi] at hr
        · exact parSGC_clockLaw_wf (lt_of_le_of_ne (add_nonneg (parSGC_rateAt_nonneg hc₁ h1)
            (parSGC_rateAt_nonneg hc₂ h2)) (Ne.symm h0))
      · exact WaitLaw.none_wf
    · show WaitLaw.WF (if inst₂ x₂ then NoWait.noWait
        else clockLaw (rateAt G₁ Λ₁ x₁ + rateAt G₂ Λ₂ x₂))
      cases hi : inst₂ x₂
      · rcases hr with hr | ⟨h1, h2, h0⟩
        · simp [hi] at hr
        · exact parSGC_clockLaw_wf (lt_of_le_of_ne (add_nonneg (parSGC_rateAt_nonneg hc₁ h1)
            (parSGC_rateAt_nonneg hc₂ h2)) (Ne.symm h0))
      · exact WaitLaw.none_wf
    · show WaitLaw.WF (if inst₁ x₁ then NoWait.noWait
        else clockLaw (rateAt G₁ Λ₁ x₁ + rateAt G₂ Λ₂ x₂))
      rw [hi]
      exact WaitLaw.none_wf
    · show WaitLaw.WF (if inst₂ x₂ then NoWait.noWait
        else clockLaw (rateAt G₁ Λ₁ x₁ + rateAt G₂ Λ₂ x₂))
      cases hi : inst₂ x₂
      · have ht := parSGC_not_terminal hmv₂.1
        have h₁ : 0 ≤ rateAt G₁ Λ₁ x₁ := by
          unfold rateAt; split_ifs
          · exact le_rfl
          · exact hΛ₁ x₁
        have h₂ : 0 < rateAt G₂ Λ₂ x₂ := by
          unfold rateAt; rw [ht]; exact hc₂.rate_pos x₂ hi ht
        exact parSGC_clockLaw_wf (add_pos_of_nonneg_of_pos h₁ h₂)
      · exact WaitLaw.none_wf

end Laws

end EventGameForm

end SafeAgents
