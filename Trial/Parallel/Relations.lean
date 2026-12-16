import SafeAgents.Models.Domains.Parallel.Relations
import Trial.Parallel.Clocks

/-!
# The parallel product: the Round domain, sampling, and (I7) on `parA` (task 2.19 (c), (d))

Phase A, step 1 (`notes/phase-a-move.md`) moved the definitions and the proved theorems of this
file, unchanged, to `SafeAgents/Models/Domains/Parallel/Relations.lean`. What stays here: the
theorems whose proofs are left as `sorry`.

Specification: `notes/parallel-evolution.md`, Sections 1.3, 4 and 5, with ties by ruling 55: the
events of two members of the Round domain with equal horizons tie at every round, so every event
of the product is one joint event of a round of each component, and only its end is a waypoint.

## Definitions

* `EventGameForm.lastWaypointBy`, `stateAt`, `statesAt`: the state at a time, and the joint law of
  the states at finitely many times (events at the time are read).
* `roundTime`, `roundEventTime`: the time and the event time of a member of the Round domain with a
  horizon.

## Statements

* Proved: `IsRound.timeInState`, `IsRound.eventTimes` (a member of the Round domain with a horizon
  has the time in the state and event times).
* Stated, without proof: `parA_sync_round` ((c1): one event of the product is one round of the
  synchronous product), `parA_sync_gac` ((c1′): the capabilities of pairs of reach goals agree),
  `parA_stateAt_prod`, `parA_statesAt_prod` ((c2), (c2′): the law at common times under product
  policies is the product of the components' laws), `parA_gac_pair_ge` ((PE1) on `parA`, over ℝ),
  `parA_gac_decided` ((PE2) on `parA`).
-/

namespace SafeAgents

/-! ### (c1): the Round domain and the synchronous product -/

section Round

variable {S₁ S₂ : GameSig} {Γ₁ Γ₂ X₁ X₂ K : Type} [Field K] [LinearOrder K]
  [IsStrictOrderedRing K] [DecidableEq X₁] [DecidableEq X₂] {W₁ : WorldModel S₁ X₁ K}
  {H₁ : HumanModel S₁ (GoalSet Γ₁ Γ₁ X₁ K) Γ₁ X₁ K} {W₂ : WorldModel S₂ X₂ K}
  {H₂ : HumanModel S₂ (GoalSet Γ₂ Γ₂ X₂ K) Γ₂ X₂ K} {r₁ : S₁.M} {r₂ : S₂.M}
  {humans₁ : List S₁.M} {humans₂ : List S₂.M} {stage₁ : X₁ → ℕ} {stage₂ : X₂ → ℕ}
  {μ : S₁.M → S₂.M} {κ : S₂.M → S₁.M} {T₁ : X₁ → ℕ} {T₂ : X₂ → ℕ}

/-- **(c1) one event of the product is one round of the synchronous product**: on two members of
the Round domain with equal horizons, under product policies and a weight under which no wait
weighs 1, the law of the next waypoint of the product from a pair of round states is that of the
synchronous product (ruling 55: the two rounds form one joint event)

* `S₁`, `S₂`: the signatures of the two components
* `Γ₁`, `Γ₂`: the goal labels of the two records
* `X₁`, `X₂`: the states of the two components
* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: an ordered field
* `[DecidableEq X₁]`, `[DecidableEq X₂]`: component states are compared (pending draws)
* `W₁`, `W₂`: the world models of the two components
* `H₁`, `H₂`: their records, with state-set goals
* `r₁`, `r₂`: the robots of the two components
* `humans₁`, `humans₂`: the players of a round of each component, in the order of their
  sub-moves
* `stage₁`, `stage₂`: the number of sub-moves made in the round of a state
* `μ`: the match in `S₂` of each mover of the product, whose information it reads there
* `κ`: the owner in the product of each mover of `S₂`
* `T₁`, `T₂`: the horizons, the rounds that remain at a state
* `h₁`, `h₂`: both components are members of the Round domain (`IsRound`)
* `hn`: the rounds of the two components have the same number of players
* `hμ`: `μ` and `κ` are a matching of the movers (`GameSig.IsMatching`)
* `ho`: the owners of simultaneous draws are matched by `μ` (`OwnersMatch`)
* `hm`: every owner of a draw of the second form is matched back to itself (`ParMatched`)
* `hT₁`, `hT₂`: `T₁` and `T₂` are horizons of the two forms (`HasHorizon`)
* `π₁`, `π₂`: the profiles of the two components
* `hπ₁`, `hπ₂`: both are policies
* `x₁`, `x₂`: the start states of the two components
* `hx₁`, `hx₂`: both are at the start of a round (stage 0)
* `hT`: the two horizons agree at the start
* `δ`: the weight function on the finite laws of waits
* `hδ`: no wait weighs 1

The result is the equation of the kernel of the waypoint chain (`nextWaypointAt`) of the
product `parA` at `(x₁, x₂, fresh)` with the image of that of the synchronous product
`syncProd` at `(x₁, x₂)` (open, `sorry`). -/
theorem parA_sync_round (h₁ : IsRound W₁ H₁ r₁ humans₁ stage₁)
    (h₂ : IsRound W₂ H₂ r₂ humans₂ stage₂) (hn : humans₁.length = humans₂.length)
    (hμ : GameSig.IsMatching S₁ S₂ μ κ)
    (ho : W₁.toEventGameForm.OwnersMatch W₂.toEventGameForm μ stage₁ stage₂)
    (hm : EventGameForm.ParMatched W₂.toEventGameForm μ κ)
    (hT₁ : W₁.toEventGameForm.HasHorizon stage₁ T₁)
    (hT₂ : W₂.toEventGameForm.HasHorizon stage₂ T₂) {π₁ : Profile S₁ K} {π₂ : Profile S₂ K}
    (hπ₁ : π₁.IsPolicy) (hπ₂ : π₂.IsPolicy) {x₁ : X₁} {x₂ : X₂} (hx₁ : stage₁ x₁ = 0)
    (hx₂ : stage₂ x₂ = 0) (hT : T₁ x₁ = T₂ x₂) (δ : WaitLaw K → K) (hδ : δ WaitLaw.none = 1) :
    (W₁.toEventGameForm.parA W₂.toEventGameForm μ κ WaitLaw.fixed (roundTime T₁)
        (roundEventTime T₁) (roundTime T₂) (roundEventTime T₂)).nextWaypointAt
        ((W₁.toEventGameForm.parA W₂.toEventGameForm μ κ WaitLaw.fixed (roundTime T₁)
          (roundEventTime T₁) (roundTime T₂) (roundEventTime T₂)).weight δ)
        ((W₁.toEventGameForm.parA W₂.toEventGameForm μ κ WaitLaw.fixed (roundTime T₁)
          (roundEventTime T₁) (roundTime T₂) (roundEventTime T₂)).lift
          (Profile.par S₁ S₂ κ π₁ π₂))
        (x₁, x₂, .fresh)
      = Meas.map (fun z => (z.1, z.2, .fresh))
          ((W₁.toEventGameForm.syncProd W₂.toEventGameForm μ stage₁ stage₂).nextWaypointAt
            ((W₁.toEventGameForm.syncProd W₂.toEventGameForm μ stage₁ stage₂).weight δ)
            ((W₁.toEventGameForm.syncProd W₂.toEventGameForm μ stage₁ stage₂).lift
              (π₁.prod π₂))
            (x₁, x₂)) := by
  sorry

/-- **(c1′) the capabilities of pairs of reach goals agree** with those of the synchronous
product at pairs of round states, under the hypotheses of (c1) (no persistence is needed: inside
a joint event nothing is a waypoint)

* `S₁`, `S₂`: the signatures of the two components
* `Γ₁`, `Γ₂`: the goal labels of the two records
* `X₁`, `X₂`: the states of the two components
* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: an ordered field
* `[DecidableEq X₁]`, `[DecidableEq X₂]`: component states are compared (pending draws)
* `W₁`, `W₂`: the world models of the two components
* `H₁`, `H₂`: their records, with state-set goals
* `r₁`, `r₂`: the robots of the two components
* `humans₁`, `humans₂`: the players of a round of each component, in the order of their
  sub-moves
* `stage₁`, `stage₂`: the number of sub-moves made in the round of a state
* `μ`: the match in `S₂` of each mover of the product, whose information it reads there
* `κ`: the owner in the product of each mover of `S₂`
* `T₁`, `T₂`: the horizons, the rounds that remain at a state
* `h₁`, `h₂`: both components are members of the Round domain (`IsRound`)
* `hn`: the rounds of the two components have the same number of players
* `hμ`: `μ` and `κ` are a matching of the movers (`GameSig.IsMatching`)
* `ho`: the owners of simultaneous draws are matched by `μ` (`OwnersMatch`)
* `hm`: every owner of a draw of the second form is matched back to itself (`ParMatched`)
* `hT₁`, `hT₂`: `T₁` and `T₂` are horizons of the two forms (`HasHorizon`)
* `π₁`, `π₂`: the profiles of the two components
* `hπ₁`, `hπ₂`: both are policies
* `x₁`, `x₂`: the start states of the two components
* `hx₁`, `hx₂`: both are at the start of a round (stage 0)
* `hT`: the two horizons agree at the start
* `δ`: the weight function on the finite laws of waits
* `hδ`: no wait weighs 1
* `g₁`, `g₂`: the reach goals of the two components

The result is the equation of GAC of `g₁ ∧ g₂` (weight `δ`, continuation 0) on `parA` at
`(x₁, x₂, fresh)` with that on `syncProd` at `(x₁, x₂)` (open, `sorry`). -/
theorem parA_sync_gac (h₁ : IsRound W₁ H₁ r₁ humans₁ stage₁)
    (h₂ : IsRound W₂ H₂ r₂ humans₂ stage₂) (hn : humans₁.length = humans₂.length)
    (hμ : GameSig.IsMatching S₁ S₂ μ κ)
    (ho : W₁.toEventGameForm.OwnersMatch W₂.toEventGameForm μ stage₁ stage₂)
    (hm : EventGameForm.ParMatched W₂.toEventGameForm μ κ)
    (hT₁ : W₁.toEventGameForm.HasHorizon stage₁ T₁)
    (hT₂ : W₂.toEventGameForm.HasHorizon stage₂ T₂) {π₁ : Profile S₁ K} {π₂ : Profile S₂ K}
    (hπ₁ : π₁.IsPolicy) (hπ₂ : π₂.IsPolicy) {x₁ : X₁} {x₂ : X₂} (hx₁ : stage₁ x₁ = 0)
    (hx₂ : stage₂ x₂ = 0) (hT : T₁ x₁ = T₂ x₂) (δ : WaitLaw K → K) (hδ : δ WaitLaw.none = 1)
    (g₁ : X₁ → Bool) (g₂ : X₂ → Bool) :
    (W₁.toEventGameForm.parA W₂.toEventGameForm μ κ WaitLaw.fixed (roundTime T₁)
        (roundEventTime T₁) (roundTime T₂) (roundEventTime T₂)).gac
        ((W₁.toEventGameForm.parA W₂.toEventGameForm μ κ WaitLaw.fixed (roundTime T₁)
          (roundEventTime T₁) (roundTime T₂) (roundEventTime T₂)).weight δ)
        ((W₁.toEventGameForm.parA W₂.toEventGameForm μ κ WaitLaw.fixed (roundTime T₁)
          (roundEventTime T₁) (roundTime T₂) (roundEventTime T₂)).lift
          (Profile.par S₁ S₂ κ π₁ π₂))
        (fun x => g₁ x.1 && g₂ x.2.1) (fun _ => 0) (x₁, x₂, .fresh)
      = (W₁.toEventGameForm.syncProd W₂.toEventGameForm μ stage₁ stage₂).gac
          ((W₁.toEventGameForm.syncProd W₂.toEventGameForm μ stage₁ stage₂).weight δ)
          ((W₁.toEventGameForm.syncProd W₂.toEventGameForm μ stage₁ stage₂).lift
            (π₁.prod π₂))
          (fun x => g₁ x.1 && g₂ x.2) (fun _ => 0) (x₁, x₂) := by
  sorry

end Round

/-! ### (c2): sampling at common times, and (d) on `parA` -/

section Sampling

variable {S₁ S₂ : GameSig} {X₁ X₂ K D : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [DecidableEq X₁] [DecidableEq X₂] [NoWait D] [WaitWF D] {G₁ : EventGameForm S₁ X₁ K D}
  {G₂ : EventGameForm S₂ X₂ K D} {μ : S₁.M → S₂.M} {κ : S₂.M → S₁.M} {fixed : K → D}
  {t₁ τ₁ : X₁ → K} {t₂ τ₂ : X₂ → K}

/-- **(c2) the law at a common time is the product of the components' laws**, under product
policies, from a start pair with equal times

* `S₁`, `S₂`: the signatures of the two components
* `X₁`, `X₂`: the states of the two components
* `K`, `D`: the scalars and the laws of waiting times
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: an ordered field
* `[DecidableEq X₁]`, `[DecidableEq X₂]`: component states are compared (pending draws)
* `[NoWait D]`: the law of no wait in `D`
* `[WaitWF D]`: the well-formedness of the laws of waiting times
* `G₁`, `G₂`: the two forms
* `μ`: the match in `S₂` of each mover of the product
* `κ`: the owner in the product of each mover of `S₂`
* `fixed`: the law in `D` of a fixed duration
* `t₁`, `τ₁`: the times and event times of component 1
* `t₂`, `τ₂`: the times and event times of component 2
* `hμ`: `μ` and `κ` are a matching of the movers
* `hm`: every owner of a draw of `G₂` is matched back to itself
* `hG₁`, `hG₂`: the two forms are well formed
* `ht₁`, `ht₂`: the time is in the states of both forms (`TimeInState`)
* `he₁`, `he₂`: `t₁`, `τ₁` and `t₂`, `τ₂` are event times (`EventTimes`)
* `π₁`, `π₂`: the profiles of the two components
* `hπ₁`, `hπ₂`: both are policies
* `x₁`, `x₂`: the start states of the two components
* `hx`: the two start states have the same time
* `T`: the common time

The result is the equation of the law of the pair of component states at the time `T` on the
product with the product of the laws `stateAt` of the components (open, `sorry`). -/
theorem parA_stateAt_prod (hμ : GameSig.IsMatching S₁ S₂ μ κ)
    (hm : EventGameForm.ParMatched G₂ μ κ) (hG₁ : G₁.WF) (hG₂ : G₂.WF)
    (ht₁ : G₁.TimeInState fixed t₁) (ht₂ : G₂.TimeInState fixed t₂)
    (he₁ : G₁.EventTimes t₁ τ₁) (he₂ : G₂.EventTimes t₂ τ₂) {π₁ : Profile S₁ K}
    {π₂ : Profile S₂ K} (hπ₁ : π₁.IsPolicy) (hπ₂ : π₂.IsPolicy) {x₁ : X₁} {x₂ : X₂}
    (hx : t₁ x₁ = t₂ x₂) (T : K) :
    (((G₁.parA G₂ μ κ fixed t₁ τ₁ t₂ τ₂).stateAt (parTime t₁ t₂) T
        ((G₁.parA G₂ μ κ fixed t₁ τ₁ t₂ τ₂).lift (Profile.par S₁ S₂ κ π₁ π₂))
        (x₁, x₂, .fresh)).map fun x => (x.1, x.2.1)).toFinsupp
      = ((G₁.stateAt t₁ T (G₁.lift π₁) x₁).prod (G₂.stateAt t₂ T (G₂.lift π₂) x₂)).toFinsupp := by
  sorry

/-- **(c2′) the joint law at finitely many common times is the product** of the components'
joint laws

* `S₁`, `S₂`: the signatures of the two components
* `X₁`, `X₂`: the states of the two components
* `K`, `D`: the scalars and the laws of waiting times
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: an ordered field
* `[DecidableEq X₁]`, `[DecidableEq X₂]`: component states are compared (pending draws)
* `[NoWait D]`: the law of no wait in `D`
* `[WaitWF D]`: the well-formedness of the laws of waiting times
* `G₁`, `G₂`: the two forms
* `μ`: the match in `S₂` of each mover of the product
* `κ`: the owner in the product of each mover of `S₂`
* `fixed`: the law in `D` of a fixed duration
* `t₁`, `τ₁`: the times and event times of component 1
* `t₂`, `τ₂`: the times and event times of component 2
* `hμ`: `μ` and `κ` are a matching of the movers
* `hm`: every owner of a draw of `G₂` is matched back to itself
* `hG₁`, `hG₂`: the two forms are well formed
* `ht₁`, `ht₂`: the time is in the states of both forms (`TimeInState`)
* `he₁`, `he₂`: `t₁`, `τ₁` and `t₂`, `τ₂` are event times (`EventTimes`)
* `π₁`, `π₂`: the profiles of the two components
* `hπ₁`, `hπ₂`: both are policies
* `x₁`, `x₂`: the start states of the two components
* `hx`: the two start states have the same time
* `Ts`: the common times

The result is the equation of the joint law of the pairs of component states at the times `Ts`
on the product with the product of the joint laws `statesAt`, zipped (open, `sorry`). -/
theorem parA_statesAt_prod (hμ : GameSig.IsMatching S₁ S₂ μ κ)
    (hm : EventGameForm.ParMatched G₂ μ κ) (hG₁ : G₁.WF) (hG₂ : G₂.WF)
    (ht₁ : G₁.TimeInState fixed t₁) (ht₂ : G₂.TimeInState fixed t₂)
    (he₁ : G₁.EventTimes t₁ τ₁) (he₂ : G₂.EventTimes t₂ τ₂) {π₁ : Profile S₁ K}
    {π₂ : Profile S₂ K} (hπ₁ : π₁.IsPolicy) (hπ₂ : π₂.IsPolicy) {x₁ : X₁} {x₂ : X₂}
    (hx : t₁ x₁ = t₂ x₂) (Ts : List K) :
    (((G₁.parA G₂ μ κ fixed t₁ τ₁ t₂ τ₂).statesAt (parTime t₁ t₂) Ts
        ((G₁.parA G₂ μ κ fixed t₁ τ₁ t₂ τ₂).lift (Profile.par S₁ S₂ κ π₁ π₂))
        (x₁, x₂, .fresh)).map fun l => l.map fun x => (x.1, x.2.1)).toFinsupp
      = (((G₁.statesAt t₁ Ts (G₁.lift π₁) x₁).prod (G₂.statesAt t₂ Ts (G₂.lift π₂) x₂)).map
          fun p => p.1.zip p.2).toFinsupp := by
  sorry

end Sampling

section Capabilities

variable {S₁ S₂ : GameSig} {X₁ X₂ : Type} [DecidableEq X₁] [DecidableEq X₂]
  {G₁ : EventGameForm S₁ X₁ ℝ} {G₂ : EventGameForm S₂ X₂ ℝ} {μ : S₁.M → S₂.M}
  {κ : S₂.M → S₁.M} {t₁ τ₁ : X₁ → ℝ} {t₂ τ₂ : X₂ → ℝ}

/-- **(PE1) on the product with pending draws**, over ℝ with the exponential factors: for
persistent goals and product policies the capability of the pair is at least the product

* `S₁`, `S₂`: the signatures of the two components
* `X₁`, `X₂`: the states of the two components
* `[DecidableEq X₁]`, `[DecidableEq X₂]`: component states are compared (pending draws)
* `G₁`, `G₂`: the two real forms with the finite laws of waits
* `μ`: the match in `S₂` of each mover of the product
* `κ`: the owner in the product of each mover of `S₂`
* `t₁`, `τ₁`: the times and event times of component 1
* `t₂`, `τ₂`: the times and event times of component 2
* `hμ`: `μ` and `κ` are a matching of the movers
* `hm`: every owner of a draw of `G₂` is matched back to itself
* `hG₁`, `hG₂`: the two forms are well formed
* `ht₁`, `ht₂`: the time is in the states of both forms, with the fixed laws `WaitLaw.fixed`
* `he₁`, `he₂`: `t₁`, `τ₁` and `t₂`, `τ₂` are event times
* `π₁`, `π₂`: the profiles of the two components
* `hπ₁`, `hπ₂`: both are policies
* `g₁`, `g₂`: the goals of the two components
* `hp₁`, `hp₂`: both goals are persistent
* `ω`: the discount rate
* `hω`: `ω ≥ 0`
* `x₁`, `x₂`: the start states of the two components
* `hx`: the two start states have the same time

The result is `GAC₁(g₁, x₁) · GAC₂(g₂, x₂) ≤ GAC(g₁ ∧ g₂, (x₁, x₂, fresh))`, GAC with the
standard weight with the factors `e^(−ω d)` and the continuation 0, under `π₁`, `π₂` and the
product profile (open, `sorry`). -/
theorem parA_gac_pair_ge (hμ : GameSig.IsMatching S₁ S₂ μ κ)
    (hm : EventGameForm.ParMatched G₂ μ κ) (hG₁ : G₁.WF) (hG₂ : G₂.WF)
    (ht₁ : G₁.TimeInState WaitLaw.fixed t₁) (ht₂ : G₂.TimeInState WaitLaw.fixed t₂)
    (he₁ : G₁.EventTimes t₁ τ₁) (he₂ : G₂.EventTimes t₂ τ₂) {π₁ : Profile S₁ ℝ}
    {π₂ : Profile S₂ ℝ} (hπ₁ : π₁.IsPolicy) (hπ₂ : π₂.IsPolicy) {g₁ : X₁ → Bool} {g₂ : X₂ → Bool}
    (hp₁ : G₁.Persistent g₁) (hp₂ : G₂.Persistent g₂) {ω : ℝ} (hω : 0 ≤ ω) {x₁ : X₁}
    {x₂ : X₂} (hx : t₁ x₁ = t₂ x₂) :
    G₁.gac (G₁.weight (WaitLaw.discount ω (expFactor ω))) (G₁.lift π₁) g₁ (fun _ => 0) x₁ *
        G₂.gac (G₂.weight (WaitLaw.discount ω (expFactor ω))) (G₂.lift π₂) g₂ (fun _ => 0) x₂
      ≤ (G₁.parA G₂ μ κ WaitLaw.fixed t₁ τ₁ t₂ τ₂).gac
        ((G₁.parA G₂ μ κ WaitLaw.fixed t₁ τ₁ t₂ τ₂).weight (WaitLaw.discount ω (expFactor ω)))
        ((G₁.parA G₂ μ κ WaitLaw.fixed t₁ τ₁ t₂ τ₂).lift (Profile.par S₁ S₂ κ π₁ π₂))
        (fun x => g₁ x.1 && g₂ x.2.1) (fun _ => 0) (x₁, x₂, .fresh) := by
  sorry

/-- **(PE2) on the product with pending draws**: if component 2 is decided at once at `r` (its
draws there have duration 0) and component 1 has no event at the time of the start, the
capabilities multiply

* `S₁`, `S₂`: the signatures of the two components
* `X₁`, `X₂`: the states of the two components
* `[DecidableEq X₁]`, `[DecidableEq X₂]`: component states are compared (pending draws)
* `G₁`, `G₂`: the two real forms with the finite laws of waits
* `μ`: the match in `S₂` of each mover of the product
* `κ`: the owner in the product of each mover of `S₂`
* `t₁`, `τ₁`: the times and event times of component 1
* `t₂`, `τ₂`: the times and event times of component 2
* `hμ`: `μ` and `κ` are a matching of the movers
* `hm`: every owner of a draw of `G₂` is matched back to itself
* `hG₁`, `hG₂`: the two forms are well formed
* `ht₁`, `ht₂`: the time is in the states of both forms, with the fixed laws `WaitLaw.fixed`
* `he₁`, `he₂`: `t₁`, `τ₁` and `t₂`, `τ₂` are event times
* `π₁`, `π₂`: the profiles of the two components
* `hπ₁`, `hπ₂`: both are policies
* `g₁`, `g₂`: the goals of the two components
* `r`: the state of component 2
* `hr`: `G₂` is decided at once at `r` for `g₂`, with `r` the only instant state
* `hr0`: every draw at `r` has the event time `t₂ r` (duration 0)
* `x₁`: the state of component 1
* `hx`: `x₁` and `r` have the same time
* `hx₁`: every draw at `x₁` has an event time after `t₁ x₁`
* `ω`: the discount rate

The result is `GAC(g₁ ∧ g₂, (x₁, r, fresh)) = GAC₁(g₁, x₁) · GAC₂(g₂, r)`, GAC as in
`parA_gac_pair_ge` (open, `sorry`). -/
theorem parA_gac_decided (hμ : GameSig.IsMatching S₁ S₂ μ κ)
    (hm : EventGameForm.ParMatched G₂ μ κ) (hG₁ : G₁.WF) (hG₂ : G₂.WF)
    (ht₁ : G₁.TimeInState WaitLaw.fixed t₁) (ht₂ : G₂.TimeInState WaitLaw.fixed t₂)
    (he₁ : G₁.EventTimes t₁ τ₁) (he₂ : G₂.EventTimes t₂ τ₂) {π₁ : Profile S₁ ℝ}
    {π₂ : Profile S₂ ℝ} (hπ₁ : π₁.IsPolicy) (hπ₂ : π₂.IsPolicy) (g₁ : X₁ → Bool) {g₂ : X₂ → Bool}
    {r : X₂} (hr : G₂.DecidedAtOnce (fun x => decide (x = r)) g₂ r)
    (hr0 : ∀ p, (G₂.pre r).Charges p → τ₂ p.2 = t₂ r) {x₁ : X₁} (hx : t₁ x₁ = t₂ r)
    (hx₁ : ∀ p, (G₁.pre x₁).Charges p → t₁ x₁ < τ₁ p.2) (ω : ℝ) :
    (G₁.parA G₂ μ κ WaitLaw.fixed t₁ τ₁ t₂ τ₂).gac
        ((G₁.parA G₂ μ κ WaitLaw.fixed t₁ τ₁ t₂ τ₂).weight (WaitLaw.discount ω (expFactor ω)))
        ((G₁.parA G₂ μ κ WaitLaw.fixed t₁ τ₁ t₂ τ₂).lift (Profile.par S₁ S₂ κ π₁ π₂))
        (fun x => g₁ x.1 && g₂ x.2.1) (fun _ => 0) (x₁, r, .fresh)
      = G₁.gac (G₁.weight (WaitLaw.discount ω (expFactor ω))) (G₁.lift π₁) g₁ (fun _ => 0) x₁ *
        G₂.gac (G₂.weight (WaitLaw.discount ω (expFactor ω))) (G₂.lift π₂) g₂ (fun _ => 0) r := by
  sorry

end Capabilities

end SafeAgents
