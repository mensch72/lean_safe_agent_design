import SafeAgents.Models.Domains.Parallel.Clocks
import Trial.Parallel.Product

/-!
# The parallel product of forms whose waits are clocks or instants (plan task 2.19 (b), (d))

Phase A, step 1 (`notes/phase-a-move.md`) moved the definitions and the proved theorems of this
file, unchanged, to `SafeAgents/Models/Domains/Parallel/Clocks.lean`. What stays here: the theorems
whose proofs are left as `sorry`.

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
* Stated, without proof: `parC_rankLaw`, `parC_wf`, `parC_rates`, `parC_gac_terminal_right`,
  `parC_gac_pair_ge` (the inequality for persistent goals, (PE1) of the note),
  `parC_gac_pair_eq_rate_zero`, `parC_gac_and_add_or`, `parC_gac_decided` ((PE2)).

## Choices to revisit

* An instant component moves before a clock; component 1's part comes first in a joint instant.
* Events of more than one move are not covered (`OneMoveEvents`).
-/

namespace SafeAgents

variable {S₁ S₂ : GameSig} {X₁ X₂ K D : Type}

namespace EventGameForm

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

The result is the rank law of `parC G₁ G₂ μ κ clock Λ₁ inst₁ Λ₂ inst₂` (open, `sorry`). -/
theorem parC_rankLaw (hm : ParMatched G₂ μ κ) (h₁ : G₁.RankLaw) (h₂ : G₂.RankLaw) :
    (parC G₁ G₂ μ κ clock Λ₁ inst₁ Λ₂ inst₂).RankLaw := by
  sorry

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
denoted draw laws, the draws of each component tagged with its side (open, `sorry`). -/
theorem parC_rates (x₁ : X₁) (x₂ : X₂) (h₁ : (inst₁ x₁ && !G₁.isTerminal x₁) = false)
    (h₂ : (inst₂ x₂ && !G₂.isTerminal x₂) = false)
    (h0 : rateAt G₁ Λ₁ x₁ + rateAt G₂ Λ₂ x₂ ≠ 0) :
    (((parC G₁ G₂ μ κ clock Λ₁ inst₁ Λ₂ inst₂).pre (x₁, x₂, .idle)).reweight
        fun _ => rateAt G₁ Λ₁ x₁ + rateAt G₂ Λ₂ x₂).toFinsupp
      = ((((G₁.pre x₁).reweight fun _ => rateAt G₁ Λ₁ x₁).map fun p =>
            ((Sum.inl p.1 : S₁.E ⊕ S₂.E), ((p.2, x₂, .idle) : ClockState X₁ X₂))).add
          (((G₂.pre x₂).reweight fun _ => rateAt G₂ Λ₂ x₂).map fun p =>
            ((Sum.inr p.1 : S₁.E ⊕ S₂.E), ((x₁, p.2, .idle) : ClockState X₁ X₂)))).toFinsupp := by
  sorry

end Statements

section Capabilities

variable [Field K] [LinearOrder K] [IsStrictOrderedRing K] {G₁ : EventGameForm S₁ X₁ K}
  {G₂ : EventGameForm S₂ X₂ K} {μ : S₁.M → S₂.M} {κ : S₂.M → S₁.M} {Λ₁ : X₁ → K}
  {inst₁ : X₁ → Bool} {Λ₂ : X₂ → K} {inst₂ : X₂ → Bool}

/-- the laws of the clock product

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

The result is `(parC G₁ G₂ μ κ clockLaw Λ₁ inst₁ Λ₂ inst₂).WF` (open, `sorry`). -/
theorem parC_wf (hμ : GameSig.IsMatching S₁ S₂ μ κ) (hm : ParMatched G₂ μ κ)
    (hc₁ : G₁.ClockForm Λ₁ inst₁) (hc₂ : G₂.ClockForm Λ₂ inst₂) :
    (parC G₁ G₂ μ κ clockLaw Λ₁ inst₁ Λ₂ inst₂).WF := by
  sorry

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
GAC of `g₁` at `x₁` if `g₂ r`, else 0 (open, `sorry`).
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
  sorry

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

/-- **(PE1), the disjunction identity**: for persistent goals the capabilities of the pair and of
the disjunction add up to the sum of the capabilities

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
* `χ`: the factor of a fixed duration
* `x₁`, `x₂`: the states of the two components

The result is `GAC(g₁ ∧ g₂) + GAC(g₁ ∨ g₂) = GAC₁(g₁, x₁) + GAC₂(g₂, x₂)` at `(x₁, x₂, idle)`
(open, `sorry`).
Here GAC is taken with the standard weight `WaitLaw.discount ω χ` and the continuation 0,
under `π₁`, `π₂` and the product profile `Profile.par S₁ S₂ κ π₁ π₂`. -/
theorem parC_gac_and_add_or (hμ : GameSig.IsMatching S₁ S₂ μ κ) (hm : ParMatched G₂ μ κ)
    (hc₁ : G₁.ClockForm Λ₁ inst₁) (hc₂ : G₂.ClockForm Λ₂ inst₂) {π₁ : Profile S₁ K}
    {π₂ : Profile S₂ K} (hπ₁ : π₁.IsPolicy) (hπ₂ : π₂.IsPolicy) {g₁ : X₁ → Bool} {g₂ : X₂ → Bool}
    (hp₁ : G₁.Persistent g₁) (hp₂ : G₂.Persistent g₂) (ω : K) (χ : K → K) (x₁ : X₁)
    (x₂ : X₂) :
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

The result is `GAC(g₁ ∧ g₂, (x₁, r, idle)) = GAC₁(g₁, x₁) · GAC₂(g₂, r)` (open, `sorry`).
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
  sorry

end Capabilities

end EventGameForm

end SafeAgents
