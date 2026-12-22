import SafeAgents.Models.Domains.Parallel.Relations
import SafeAgents.Power.Axioms.ParPathTime
import SafeAgents.Power.Axioms.ParSyncRound
import SafeAgents.Power.Axioms.ParRoundGac
import Trial.Parallel.Clocks
import Trial.Parallel.StuckEvent

/-!
# The parallel product: the Round domain, sampling, and (I7) on `parA` (task 2.19 (c), (d))

Phase A, step 1 (`notes/phase-a-move.md`) moved the definitions and the proved theorems of this
file, unchanged, to `SafeAgents/Models/Domains/Parallel/Relations.lean`. What stays here: the
theorems whose proofs are left as `sorry`, and (wave 11) five false statements, with the
disproofs of the first four and the repairs.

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
* Proved: `parA_sync_round` ((c1): one event of the product is one round of the synchronous
  product), `parA_sync_gac` ((c1′): the capabilities of pairs of reach goals agree).
* **False as stated** (ruling 112, wave 11): the statements formerly named `parA_stateAt_prod`,
  `parA_statesAt_prod` ((c2), (c2′): the law at common times under product policies is the product
  of the components' laws), `parA_gac_pair_ge` ((PE1) on `parA`, over ℝ) and `parA_gac_decided`
  ((PE2) on `parA`) are the propositions `ParAStateAtProd`, `ParAStatesAtProd`, `ParAGacPairGe`,
  `ParAGacDecided`, disproved by `not_parAStateAtProd`, `not_parAStatesAtProd`,
  `not_parAGacPairGe`, `not_parAGacDecided`.  The counter-model (`parSGStuckCounter`, in
  `Trial/Parallel/StuckEvent.lean`) has a component whose play ends with a sub-move: the product
  is terminal in the middle of that component's event, and the other component never moves again.
  The repairs add `WaypointBeforeEnd` of both forms: `parA_stateAt_prod_of_waypointEnd`,
  `parA_statesAt_prod_of_waypointEnd`, `parA_gac_pair_ge_of_waypointEnd` (stated, without
  proof), and the repair formerly named `parA_gac_decided_of_waypointEnd`.
* **False as stated** (ruling 112, wave 11, round 5): that repair of (PE2) is the proposition
  `ParAGacDecidedOfWaypointEnd`, disproved by `not_parAGacDecidedOfWaypointEnd`: a move of
  component 1 inside an event may have a wait (the time in the state does not ask it to have none),
  which the component weighs and the product does not (counter-model `parSGSubWaitCounter`, in
  `Trial/Parallel/SubMoveWait.lean`).  The repair, with no wait inside the events of component 1,
  is `parA_gac_decided_of_subNoWait`, proved in `SafeAgents/Power/Axioms/ParDecidedGac.lean`.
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
`syncProd` at `(x₁, x₂)`. -/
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
  exact parA_sync_round_of_round h₁ h₂ hn hμ ho hm hT₁ hT₂ hπ₁ hπ₂ hx₁ hx₂ hT δ hδ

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
`(x₁, x₂, fresh)` with that on `syncProd` at `(x₁, x₂)`. -/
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
  exact parA_sync_gac_of_round h₁ h₂ hn hμ ho hm hT₁ hT₂ hπ₁ hπ₂ δ hδ
    (fun hx₁ hx₂ hT => parA_sync_round_of_round h₁ h₂ hn hμ ho hm hT₁ hT₂ hπ₁ hπ₂
      hx₁ hx₂ hT δ hδ) g₁ g₂ hx₁ hx₂ hT

end Round

/-! ### (c2): sampling at common times, and (d) on `parA` -/

section Sampling

variable {S₁ S₂ : GameSig} {X₁ X₂ K D : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [DecidableEq X₁] [DecidableEq X₂] [NoWait D] [WaitWF D] {G₁ : EventGameForm S₁ X₁ K D}
  {G₂ : EventGameForm S₂ X₂ K D} {μ : S₁.M → S₂.M} {κ : S₂.M → S₁.M} {fixed : K → D}
  {t₁ τ₁ : X₁ → K} {t₂ τ₂ : X₂ → K}

/-- **(c2) the law at a common time is the product of the components' laws**, under product
policies, from a start pair with equal times (disproved: `not_parAStateAtProd`, with a component 2
that ends a play in the middle of an event: the product is then terminal there and component 1 never
moves again (counter-model in `Trial/Parallel/StuckEvent.lean`); the statement formerly named
`parA_stateAt_prod`, unchanged; the repair, with every play of both components ending with a
waypoint move, is `parA_stateAt_prod_of_waypointEnd`, proved).

It has no parameters.  The result is the proposition that quantifies over the original's
arguments, in its order, with these roles:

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
* the hypothesis `GameSig.IsMatching S₁ S₂ μ κ`: `μ` and `κ` are a matching of the movers
* the hypothesis `ParMatched G₂ μ κ`: every owner of a draw of `G₂` is matched back to itself
* the hypotheses `G₁.WF`, `G₂.WF`: the two forms are well formed
* the hypotheses `TimeInState fixed t₁`, `TimeInState fixed t₂`: the time is in the states of both
  forms
* the hypotheses `EventTimes G₁ t₁ τ₁`, `EventTimes G₂ t₂ τ₂`: the event times of both forms
* `π₁`, `π₂`: the profiles of the two components
* the hypotheses `π₁.IsPolicy`, `π₂.IsPolicy`: both are policies
* `x₁`, `x₂`: the start states of the two components
* the hypothesis `t₁ x₁ = t₂ x₂`: the two start states have the same time
* `T`: the common time

and says that the law of the pair of component states at the time `T` on the product equals the
product of the laws `stateAt` of the components. -/
def ParAStateAtProd : Prop :=
  ∀ {S₁ S₂ : GameSig} {X₁ X₂ K D : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [DecidableEq X₁] [DecidableEq X₂] [NoWait D] [WaitWF D] {G₁ : EventGameForm S₁ X₁ K D}
    {G₂ : EventGameForm S₂ X₂ K D} {μ : S₁.M → S₂.M} {κ : S₂.M → S₁.M} {fixed : K → D}
    {t₁ τ₁ : X₁ → K} {t₂ τ₂ : X₂ → K},
    GameSig.IsMatching S₁ S₂ μ κ → EventGameForm.ParMatched G₂ μ κ → G₁.WF → G₂.WF →
    G₁.TimeInState fixed t₁ → G₂.TimeInState fixed t₂ → G₁.EventTimes t₁ τ₁ →
    G₂.EventTimes t₂ τ₂ → ∀ {π₁ : Profile S₁ K} {π₂ : Profile S₂ K}, π₁.IsPolicy →
    π₂.IsPolicy → ∀ {x₁ : X₁} {x₂ : X₂}, t₁ x₁ = t₂ x₂ → ∀ (T : K),
    (((G₁.parA G₂ μ κ fixed t₁ τ₁ t₂ τ₂).stateAt (parTime t₁ t₂) T
        ((G₁.parA G₂ μ κ fixed t₁ τ₁ t₂ τ₂).lift (Profile.par S₁ S₂ κ π₁ π₂))
        (x₁, x₂, .fresh)).map fun x => (x.1, x.2.1)).toFinsupp
      = ((G₁.stateAt t₁ T (G₁.lift π₁) x₁).prod (G₂.stateAt t₂ T (G₂.lift π₂) x₂)).toFinsupp

/-- **(c2) repaired: the law at a common time is the product of the components' laws** when
every play of both components ends with a waypoint move (the repair of `ParAStateAtProd`)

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
* `_hμ`: `μ` and `κ` are a matching of the movers
* `hm`: every owner of a draw of `G₂` is matched back to itself
* `hG₁`, `hG₂`: the two forms are well formed
* `hwe₁`, `hwe₂`: every play of each form ends with a waypoint move (`WaypointBeforeEnd`)
* `ht₁`, `_ht₂`: the time is in the states of both forms (`TimeInState`)
* `he₁`, `he₂`: `t₁`, `τ₁` and `t₂`, `τ₂` are event times (`EventTimes`)
* `π₁`, `π₂`: the profiles of the two components
* `hπ₁`, `hπ₂`: both are policies
* `x₁`, `x₂`: the start states of the two components
* `hx`: the two start states have the same time
* `T`: the common time

The result is the equation of the law of the pair of component states at the time `T` on the
product with the product of the laws `stateAt` of the components. It is a wrapper around
`parSG_stateAt_prod_of_waypointEnd` in `SafeAgents/Power/Axioms/ParPathTime.lean`. -/
theorem parA_stateAt_prod_of_waypointEnd (_hμ : GameSig.IsMatching S₁ S₂ μ κ)
    (hm : EventGameForm.ParMatched G₂ μ κ) (hG₁ : G₁.WF) (hG₂ : G₂.WF)
    (hwe₁ : G₁.WaypointBeforeEnd) (hwe₂ : G₂.WaypointBeforeEnd)
    (ht₁ : G₁.TimeInState fixed t₁) (_ht₂ : G₂.TimeInState fixed t₂)
    (he₁ : G₁.EventTimes t₁ τ₁) (he₂ : G₂.EventTimes t₂ τ₂) {π₁ : Profile S₁ K}
    {π₂ : Profile S₂ K} (hπ₁ : π₁.IsPolicy) (hπ₂ : π₂.IsPolicy) {x₁ : X₁} {x₂ : X₂}
    (hx : t₁ x₁ = t₂ x₂) (T : K) :
    (((G₁.parA G₂ μ κ fixed t₁ τ₁ t₂ τ₂).stateAt (parTime t₁ t₂) T
        ((G₁.parA G₂ μ κ fixed t₁ τ₁ t₂ τ₂).lift (Profile.par S₁ S₂ κ π₁ π₂))
        (x₁, x₂, .fresh)).map fun x => (x.1, x.2.1)).toFinsupp
      = ((G₁.stateAt t₁ T (G₁.lift π₁) x₁).prod (G₂.stateAt t₂ T (G₂.lift π₂) x₂)).toFinsupp := by
  have hPrank := EventGameForm.parA_rankLaw G₁ G₂ μ κ fixed t₁ τ₁ t₂ τ₂ hm hG₁.rank_lt hG₂.rank_lt
  have hPmove : parSGMoveExistence G₁ G₂ μ κ fixed t₁ τ₁ t₂ τ₂ := by
    intro σP hσP x ht
    exact parSG_exists_move G₁ G₂ μ κ fixed t₁ τ₁ t₂ τ₂ hG₁ hG₂ hm hσP ht
  have hσ₁ : (G₁.lift π₁).IsPolicyAtDraws G₁ :=
    ⟨fun e y a ha => hπ₁.onMenu e _ a ha, fun _ p _ hne => hπ₁.prob p.1 _ hne⟩
  have hσ₂ : (G₂.lift π₂).IsPolicyAtDraws G₂ :=
    ⟨fun e y a ha => hπ₂.onMenu e _ a ha, fun _ p _ hne => hπ₂.prob p.1 _ hne⟩
  have hpol₁ : ∀ e y, (G₁.parA G₂ μ κ fixed t₁ τ₁ t₂ τ₂).lift
      (Profile.par S₁ S₂ κ π₁ π₂) (Sum.inl e) y = ((G₁.lift π₁) e y.1).map Sum.inl := by
    intro e y
    rfl
  have hpol₂ : ∀ e y, μ (κ (S₂.owner e)) = S₂.owner e →
      (G₁.parA G₂ μ κ fixed t₁ τ₁ t₂ τ₂).lift (Profile.par S₁ S₂ κ π₁ π₂) (Sum.inr e) y
        = ((G₂.lift π₂) e y.2.1).map Sum.inr := by
    intro e y he
    simp only [EventGameForm.lift, EventGameForm.infoAt, EventGameForm.parA, Profile.par, GameSig.par]
    rw [he]
  have hσP : ((G₁.parA G₂ μ κ fixed t₁ τ₁ t₂ τ₂).lift
      (Profile.par S₁ S₂ κ π₁ π₂)).IsPolicyAtDraws
      (G₁.parA G₂ μ κ fixed t₁ τ₁ t₂ τ₂) := by
    refine ⟨parSG_lift_par_onMenu G₁ G₂ μ κ fixed t₁ τ₁ t₂ τ₂ hπ₁.onMenu hπ₂.onMenu, ?_⟩
    rintro x ⟨e | e, y⟩ hp hne
    · rw [hpol₁]
      obtain ⟨z, hz⟩ : ∃ z, (G₁.pre z).Charges (e, y.1) := by
        rcases parSG_pre_charges G₁ G₂ t₁ τ₁ τ₂ hp with ⟨e₁, z₁, he, hz⟩ | ⟨e₂, z₂, he, -⟩
        · cases he
          exact ⟨z₁, hz⟩
        · cases he
      exact (hσ₁.prob z (e, y.1) hz (hG₁.menu_ok z _ hz).1).map _
    · obtain ⟨z, hz⟩ := parSG_pre_charges_inr G₁ G₂ μ κ fixed t₁ τ₁ t₂ τ₂ hp
      rw [hpol₂ e y (hm z (e, y.2.1) hz)]
      exact (hσ₂.prob z (e, y.2.1) hz (hG₂.menu_ok z _ hz).1).map _
  exact parSG_stateAt_prod_of_waypointEnd G₁ G₂ μ κ fixed t₁ τ₁ t₂ τ₂
    hm hG₁ hG₂ hPrank hPmove hwe₁ hwe₂ ht₁ he₁ he₂ hσP hσ₁ hσ₂ hpol₁ hpol₂ hx T

/-- **(c2′) the joint law at finitely many common times is the product** of the components'
joint laws (disproved: `not_parAStatesAtProd`, with the counter-model of `not_parAStateAtProd`;
the statement formerly named `parA_statesAt_prod`, unchanged; the repair, with every play of both
components ending with a waypoint move, is `parA_statesAt_prod_of_waypointEnd`, proved).

It has no parameters.  The result is the proposition that quantifies over the original's
arguments, in its order, with these roles:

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
* the hypothesis `GameSig.IsMatching S₁ S₂ μ κ`: `μ` and `κ` are a matching of the movers
* the hypothesis `ParMatched G₂ μ κ`: every owner of a draw of `G₂` is matched back to itself
* the hypotheses `G₁.WF`, `G₂.WF`: the two forms are well formed
* the hypotheses `TimeInState fixed t₁`, `TimeInState fixed t₂`: the time is in the states of both
  forms
* the hypotheses `EventTimes G₁ t₁ τ₁`, `EventTimes G₂ t₂ τ₂`: the event times of both forms
* `π₁`, `π₂`: the profiles of the two components
* the hypotheses `π₁.IsPolicy`, `π₂.IsPolicy`: both are policies
* `x₁`, `x₂`: the start states of the two components
* the hypothesis `t₁ x₁ = t₂ x₂`: the two start states have the same time
* `Ts`: the common times

and says that the joint law of the pairs of component states at the times `Ts` on the product
equals the product of the joint laws `statesAt`, zipped. -/
def ParAStatesAtProd : Prop :=
  ∀ {S₁ S₂ : GameSig} {X₁ X₂ K D : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [DecidableEq X₁] [DecidableEq X₂] [NoWait D] [WaitWF D] {G₁ : EventGameForm S₁ X₁ K D}
    {G₂ : EventGameForm S₂ X₂ K D} {μ : S₁.M → S₂.M} {κ : S₂.M → S₁.M} {fixed : K → D}
    {t₁ τ₁ : X₁ → K} {t₂ τ₂ : X₂ → K},
    GameSig.IsMatching S₁ S₂ μ κ → EventGameForm.ParMatched G₂ μ κ → G₁.WF → G₂.WF →
    G₁.TimeInState fixed t₁ → G₂.TimeInState fixed t₂ → G₁.EventTimes t₁ τ₁ →
    G₂.EventTimes t₂ τ₂ → ∀ {π₁ : Profile S₁ K} {π₂ : Profile S₂ K}, π₁.IsPolicy →
    π₂.IsPolicy → ∀ {x₁ : X₁} {x₂ : X₂}, t₁ x₁ = t₂ x₂ → ∀ (Ts : List K),
    (((G₁.parA G₂ μ κ fixed t₁ τ₁ t₂ τ₂).statesAt (parTime t₁ t₂) Ts
        ((G₁.parA G₂ μ κ fixed t₁ τ₁ t₂ τ₂).lift (Profile.par S₁ S₂ κ π₁ π₂))
        (x₁, x₂, .fresh)).map fun l => l.map fun x => (x.1, x.2.1)).toFinsupp
      = (((G₁.statesAt t₁ Ts (G₁.lift π₁) x₁).prod (G₂.statesAt t₂ Ts (G₂.lift π₂) x₂)).map
          fun p => p.1.zip p.2).toFinsupp

/-- **(c2′) repaired: the joint law at finitely many common times is the product** of the
components' joint laws when every play of both components ends with a waypoint move (the repair
of `ParAStatesAtProd`)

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
* `_hμ`: `μ` and `κ` are a matching of the movers
* `hm`: every owner of a draw of `G₂` is matched back to itself
* `hG₁`, `hG₂`: the two forms are well formed
* `hwe₁`, `hwe₂`: every play of each form ends with a waypoint move (`WaypointBeforeEnd`)
* `ht₁`, `_ht₂`: the time is in the states of both forms (`TimeInState`)
* `he₁`, `he₂`: `t₁`, `τ₁` and `t₂`, `τ₂` are event times (`EventTimes`)
* `π₁`, `π₂`: the profiles of the two components
* `hπ₁`, `hπ₂`: both are policies
* `x₁`, `x₂`: the start states of the two components
* `hx`: the two start states have the same time
* `Ts`: the common times

The result is the equation of the joint law of the pairs of component states at the times `Ts`
on the product with the product of the joint laws `statesAt`, zipped. It is a wrapper around
`parSG_statesAt_prod_of_waypointEnd` in `SafeAgents/Power/Axioms/ParPathTime.lean`. -/
theorem parA_statesAt_prod_of_waypointEnd (_hμ : GameSig.IsMatching S₁ S₂ μ κ)
    (hm : EventGameForm.ParMatched G₂ μ κ) (hG₁ : G₁.WF) (hG₂ : G₂.WF)
    (hwe₁ : G₁.WaypointBeforeEnd) (hwe₂ : G₂.WaypointBeforeEnd)
    (ht₁ : G₁.TimeInState fixed t₁) (_ht₂ : G₂.TimeInState fixed t₂)
    (he₁ : G₁.EventTimes t₁ τ₁) (he₂ : G₂.EventTimes t₂ τ₂) {π₁ : Profile S₁ K}
    {π₂ : Profile S₂ K} (hπ₁ : π₁.IsPolicy) (hπ₂ : π₂.IsPolicy) {x₁ : X₁} {x₂ : X₂}
    (hx : t₁ x₁ = t₂ x₂) (Ts : List K) :
    (((G₁.parA G₂ μ κ fixed t₁ τ₁ t₂ τ₂).statesAt (parTime t₁ t₂) Ts
        ((G₁.parA G₂ μ κ fixed t₁ τ₁ t₂ τ₂).lift (Profile.par S₁ S₂ κ π₁ π₂))
        (x₁, x₂, .fresh)).map fun l => l.map fun x => (x.1, x.2.1)).toFinsupp
      = (((G₁.statesAt t₁ Ts (G₁.lift π₁) x₁).prod (G₂.statesAt t₂ Ts (G₂.lift π₂) x₂)).map
          fun p => p.1.zip p.2).toFinsupp := by
  have hPrank := EventGameForm.parA_rankLaw G₁ G₂ μ κ fixed t₁ τ₁ t₂ τ₂ hm hG₁.rank_lt hG₂.rank_lt
  have hPmove : parSGMoveExistence G₁ G₂ μ κ fixed t₁ τ₁ t₂ τ₂ := by
    intro σP hσP x ht
    exact parSG_exists_move G₁ G₂ μ κ fixed t₁ τ₁ t₂ τ₂ hG₁ hG₂ hm hσP ht
  have hσ₁ : (G₁.lift π₁).IsPolicyAtDraws G₁ :=
    ⟨fun e y a ha => hπ₁.onMenu e _ a ha, fun _ p _ hne => hπ₁.prob p.1 _ hne⟩
  have hσ₂ : (G₂.lift π₂).IsPolicyAtDraws G₂ :=
    ⟨fun e y a ha => hπ₂.onMenu e _ a ha, fun _ p _ hne => hπ₂.prob p.1 _ hne⟩
  have hpol₁ : ∀ e y, (G₁.parA G₂ μ κ fixed t₁ τ₁ t₂ τ₂).lift
      (Profile.par S₁ S₂ κ π₁ π₂) (Sum.inl e) y = ((G₁.lift π₁) e y.1).map Sum.inl := by
    intro e y
    rfl
  have hpol₂ : ∀ e y, μ (κ (S₂.owner e)) = S₂.owner e →
      (G₁.parA G₂ μ κ fixed t₁ τ₁ t₂ τ₂).lift (Profile.par S₁ S₂ κ π₁ π₂) (Sum.inr e) y
        = ((G₂.lift π₂) e y.2.1).map Sum.inr := by
    intro e y he
    simp only [EventGameForm.lift, EventGameForm.infoAt, EventGameForm.parA, Profile.par, GameSig.par]
    rw [he]
  have hσP : ((G₁.parA G₂ μ κ fixed t₁ τ₁ t₂ τ₂).lift
      (Profile.par S₁ S₂ κ π₁ π₂)).IsPolicyAtDraws
      (G₁.parA G₂ μ κ fixed t₁ τ₁ t₂ τ₂) := by
    refine ⟨parSG_lift_par_onMenu G₁ G₂ μ κ fixed t₁ τ₁ t₂ τ₂ hπ₁.onMenu hπ₂.onMenu, ?_⟩
    rintro x ⟨e | e, y⟩ hp hne
    · rw [hpol₁]
      obtain ⟨z, hz⟩ : ∃ z, (G₁.pre z).Charges (e, y.1) := by
        rcases parSG_pre_charges G₁ G₂ t₁ τ₁ τ₂ hp with ⟨e₁, z₁, he, hz⟩ | ⟨e₂, z₂, he, -⟩
        · cases he
          exact ⟨z₁, hz⟩
        · cases he
      exact (hσ₁.prob z (e, y.1) hz (hG₁.menu_ok z _ hz).1).map _
    · obtain ⟨z, hz⟩ := parSG_pre_charges_inr G₁ G₂ μ κ fixed t₁ τ₁ t₂ τ₂ hp
      rw [hpol₂ e y (hm z (e, y.2.1) hz)]
      exact (hσ₂.prob z (e, y.2.1) hz (hG₂.menu_ok z _ hz).1).map _
  exact parSG_statesAt_prod_of_waypointEnd G₁ G₂ μ κ fixed t₁ τ₁ t₂ τ₂
    hm hG₁ hG₂ hPrank hPmove hwe₁ hwe₂ ht₁ he₁ he₂ hσP hσ₁ hσ₂ hpol₁ hpol₂ hx Ts

end Sampling

section Capabilities

variable {S₁ S₂ : GameSig} {X₁ X₂ : Type} [DecidableEq X₁] [DecidableEq X₂]
  {G₁ : EventGameForm S₁ X₁ ℝ} {G₂ : EventGameForm S₂ X₂ ℝ} {μ : S₁.M → S₂.M}
  {κ : S₂.M → S₁.M} {t₁ τ₁ : X₁ → ℝ} {t₂ τ₂ : X₂ → ℝ}

/-- **(PE1) on the product with pending draws**, over ℝ with the exponential factors: for persistent
goals and product policies the capability of the pair is at least the product (disproved:
`not_parAGacPairGe`, with a component 2 that ends a play in the middle of an event: the product is
then terminal there and component 1 never moves again (counter-model in
`Trial/Parallel/StuckEvent.lean`); the statement formerly named `parA_gac_pair_ge`, unchanged; the
repair, with every play of both components ending with a waypoint move, is
`parA_gac_pair_ge_of_waypointEnd`, open).

It has no parameters.  The result is the proposition that quantifies over the original's
arguments, in its order, with these roles:

* `S₁`, `S₂`: the signatures of the two components
* `X₁`, `X₂`: the states of the two components
* `[DecidableEq X₁]`, `[DecidableEq X₂]`: component states are compared (pending draws)
* `G₁`, `G₂`: the two real forms with the finite laws of waits
* `μ`: the match in `S₂` of each mover of the product
* `κ`: the owner in the product of each mover of `S₂`
* `t₁`, `τ₁`: the times and event times of component 1
* `t₂`, `τ₂`: the times and event times of component 2
* the hypothesis `GameSig.IsMatching S₁ S₂ μ κ`: `μ` and `κ` are a matching of the movers
* the hypothesis `ParMatched G₂ μ κ`: every owner of a draw of `G₂` is matched back to itself
* the hypotheses `G₁.WF`, `G₂.WF`: the two forms are well formed
* the hypotheses `TimeInState WaitLaw.fixed t₁`, `TimeInState WaitLaw.fixed t₂`: the time is in
  the states of both forms, with the fixed laws `WaitLaw.fixed`
* the hypotheses `EventTimes G₁ t₁ τ₁`, `EventTimes G₂ t₂ τ₂`: the event times of both forms
* `π₁`, `π₂`: the profiles of the two components
* the hypotheses `π₁.IsPolicy`, `π₂.IsPolicy`: both are policies
* `g₁`, `g₂`: the goals of the two components
* the hypotheses `G₁.Persistent g₁`, `G₂.Persistent g₂`: both goals are persistent
* `ω`: the discount rate
* the hypothesis `0 ≤ ω`
* `x₁`, `x₂`: the start states of the two components
* the hypothesis `t₁ x₁ = t₂ x₂`: the two start states have the same time

and says `GAC₁(g₁, x₁) · GAC₂(g₂, x₂) ≤ GAC(g₁ ∧ g₂, (x₁, x₂, fresh))`, GAC with the standard
weight with the factors `e^(−ω d)` and the continuation 0, under `π₁`, `π₂` and the product
profile. -/
def ParAGacPairGe : Prop :=
  ∀ {S₁ S₂ : GameSig} {X₁ X₂ : Type} [DecidableEq X₁] [DecidableEq X₂]
    {G₁ : EventGameForm S₁ X₁ ℝ} {G₂ : EventGameForm S₂ X₂ ℝ} {μ : S₁.M → S₂.M}
    {κ : S₂.M → S₁.M} {t₁ τ₁ : X₁ → ℝ} {t₂ τ₂ : X₂ → ℝ},
    GameSig.IsMatching S₁ S₂ μ κ → EventGameForm.ParMatched G₂ μ κ → G₁.WF → G₂.WF →
    G₁.TimeInState WaitLaw.fixed t₁ → G₂.TimeInState WaitLaw.fixed t₂ →
    G₁.EventTimes t₁ τ₁ → G₂.EventTimes t₂ τ₂ → ∀ {π₁ : Profile S₁ ℝ} {π₂ : Profile S₂ ℝ},
    π₁.IsPolicy → π₂.IsPolicy → ∀ {g₁ : X₁ → Bool} {g₂ : X₂ → Bool},
    G₁.Persistent g₁ → G₂.Persistent g₂ → ∀ {ω : ℝ}, 0 ≤ ω → ∀ {x₁ : X₁} {x₂ : X₂},
    t₁ x₁ = t₂ x₂ →
    G₁.gac (G₁.weight (WaitLaw.discount ω (expFactor ω))) (G₁.lift π₁) g₁ (fun _ => 0) x₁ *
        G₂.gac (G₂.weight (WaitLaw.discount ω (expFactor ω))) (G₂.lift π₂) g₂ (fun _ => 0) x₂
      ≤ (G₁.parA G₂ μ κ WaitLaw.fixed t₁ τ₁ t₂ τ₂).gac
        ((G₁.parA G₂ μ κ WaitLaw.fixed t₁ τ₁ t₂ τ₂).weight (WaitLaw.discount ω (expFactor ω)))
        ((G₁.parA G₂ μ κ WaitLaw.fixed t₁ τ₁ t₂ τ₂).lift (Profile.par S₁ S₂ κ π₁ π₂))
        (fun x => g₁ x.1 && g₂ x.2.1) (fun _ => 0) (x₁, x₂, .fresh)

/-- **(PE1) on the product with pending draws, repaired**: for persistent goals and product
policies the capability of the pair is at least the product when every play of both components
ends with a waypoint move (the repair of `ParAGacPairGe`)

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
* `hwe₁`, `hwe₂`: every play of each form ends with a waypoint move (`WaypointBeforeEnd`)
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
product profile (open, `sorry`; strengthened further by
`parA_gac_pair_ge_of_waypointEnd_of_subNoWait_of_goalAtWaypoint`, proved in
`SafeAgents/Power/Axioms/ParRelationsCap.lean`, with no wait on sub-moves of both components and
component 2's goal entered from outside only at a waypoint). -/
theorem parA_gac_pair_ge_of_waypointEnd (hμ : GameSig.IsMatching S₁ S₂ μ κ)
    (hm : EventGameForm.ParMatched G₂ μ κ) (hG₁ : G₁.WF) (hG₂ : G₂.WF)
    (hwe₁ : G₁.WaypointBeforeEnd) (hwe₂ : G₂.WaypointBeforeEnd)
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
capabilities multiply (disproved: `not_parAGacDecided`, with the counter-model of
`not_parAGacPairGe`, whose component 2 is decided at once at its start; the statement formerly
named `parA_gac_decided`, unchanged; the repair, with every play of both components ending with a
waypoint move, is `ParAGacDecidedOfWaypointEnd` (formerly `parA_gac_decided_of_waypointEnd`),
itself false; it is repaired further by `parA_gac_decided_of_subNoWait`, proved in
`SafeAgents/Power/Axioms/ParDecidedGac.lean`).

It has no parameters.  The result is the proposition that quantifies over the original's
arguments, in its order, with these roles:

* `S₁`, `S₂`: the signatures of the two components
* `X₁`, `X₂`: the states of the two components
* `[DecidableEq X₁]`, `[DecidableEq X₂]`: component states are compared (pending draws)
* `G₁`, `G₂`: the two real forms with the finite laws of waits
* `μ`: the match in `S₂` of each mover of the product
* `κ`: the owner in the product of each mover of `S₂`
* `t₁`, `τ₁`: the times and event times of component 1
* `t₂`, `τ₂`: the times and event times of component 2
* the hypothesis `GameSig.IsMatching S₁ S₂ μ κ`: `μ` and `κ` are a matching of the movers
* the hypothesis `ParMatched G₂ μ κ`: every owner of a draw of `G₂` is matched back to itself
* the hypotheses `G₁.WF`, `G₂.WF`: the two forms are well formed
* the hypotheses `TimeInState WaitLaw.fixed t₁`, `TimeInState WaitLaw.fixed t₂`: the time is in
  the states of both forms, with the fixed laws `WaitLaw.fixed`
* the hypotheses `EventTimes G₁ t₁ τ₁`, `EventTimes G₂ t₂ τ₂`: the event times of both forms
* `π₁`, `π₂`: the profiles of the two components
* the hypotheses `π₁.IsPolicy`, `π₂.IsPolicy`: both are policies
* `g₁`, `g₂`: the goals of the two components
* `r`: the state of component 2
* the hypothesis `DecidedAtOnce`: `G₂` is decided at once at `r` for `g₂`, with `r` the only
  instant state
* the hypothesis on the draws at `r`: every draw at `r` has the event time `t₂ r` (duration 0)
* `x₁`: the state of component 1
* the hypothesis `t₁ x₁ = t₂ r`: `x₁` and `r` have the same time
* the hypothesis on the draws at `x₁`: every draw at `x₁` has an event time after `t₁ x₁`
* `ω`: the discount rate

and says `GAC(g₁ ∧ g₂, (x₁, r, fresh)) = GAC₁(g₁, x₁) · GAC₂(g₂, r)`, GAC as in
`ParAGacPairGe`. -/
def ParAGacDecided : Prop :=
  ∀ {S₁ S₂ : GameSig} {X₁ X₂ : Type} [DecidableEq X₁] [DecidableEq X₂]
    {G₁ : EventGameForm S₁ X₁ ℝ} {G₂ : EventGameForm S₂ X₂ ℝ} {μ : S₁.M → S₂.M}
    {κ : S₂.M → S₁.M} {t₁ τ₁ : X₁ → ℝ} {t₂ τ₂ : X₂ → ℝ},
    GameSig.IsMatching S₁ S₂ μ κ → EventGameForm.ParMatched G₂ μ κ → G₁.WF → G₂.WF →
    G₁.TimeInState WaitLaw.fixed t₁ → G₂.TimeInState WaitLaw.fixed t₂ →
    G₁.EventTimes t₁ τ₁ → G₂.EventTimes t₂ τ₂ → ∀ {π₁ : Profile S₁ ℝ} {π₂ : Profile S₂ ℝ},
    π₁.IsPolicy → π₂.IsPolicy → ∀ (g₁ : X₁ → Bool) {g₂ : X₂ → Bool} {r : X₂},
    G₂.DecidedAtOnce (fun x => decide (x = r)) g₂ r →
    (∀ p, (G₂.pre r).Charges p → τ₂ p.2 = t₂ r) → ∀ {x₁ : X₁}, t₁ x₁ = t₂ r →
    (∀ p, (G₁.pre x₁).Charges p → t₁ x₁ < τ₁ p.2) → ∀ (ω : ℝ),
    (G₁.parA G₂ μ κ WaitLaw.fixed t₁ τ₁ t₂ τ₂).gac
        ((G₁.parA G₂ μ κ WaitLaw.fixed t₁ τ₁ t₂ τ₂).weight (WaitLaw.discount ω (expFactor ω)))
        ((G₁.parA G₂ μ κ WaitLaw.fixed t₁ τ₁ t₂ τ₂).lift (Profile.par S₁ S₂ κ π₁ π₂))
        (fun x => g₁ x.1 && g₂ x.2.1) (fun _ => 0) (x₁, r, .fresh)
      = G₁.gac (G₁.weight (WaitLaw.discount ω (expFactor ω))) (G₁.lift π₁) g₁ (fun _ => 0) x₁ *
        G₂.gac (G₂.weight (WaitLaw.discount ω (expFactor ω))) (G₂.lift π₂) g₂ (fun _ => 0) r

/-- **(PE2) on the product with pending draws, repaired**: if component 2 is decided at once at
`r` (its draws there have duration 0), component 1 has no event at the time of the start, and every
play of both components ends with a waypoint move, the capabilities multiply (the repair of
`ParAGacDecided`; disproved: `not_parAGacDecidedOfWaypointEnd`, with a move of component 1 inside
an event whose wait is not "no wait": the component weighs it by its wait, the product, whose
waits inside an event are no wait, by 1; counter-model in `Trial/Parallel/SubMoveWait.lean`; the
statement formerly named `parA_gac_decided_of_waypointEnd`, unchanged; the repair, with no wait
inside the events of component 1, is `parA_gac_decided_of_subNoWait`, proved in
`SafeAgents/Power/Axioms/ParDecidedGac.lean`).

It has no parameters.  The result is the proposition that quantifies over the original's
arguments, in its order, with these roles (named as in the original):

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
* `hwe₁`, `hwe₂`: every play of each form ends with a waypoint move (`WaypointBeforeEnd`)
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

and says `GAC(g₁ ∧ g₂, (x₁, r, fresh)) = GAC₁(g₁, x₁) · GAC₂(g₂, r)`, GAC as in
`parA_gac_pair_ge_of_waypointEnd`. -/
def ParAGacDecidedOfWaypointEnd : Prop :=
  ∀ {S₁ S₂ : GameSig} {X₁ X₂ : Type} [DecidableEq X₁] [DecidableEq X₂]
    {G₁ : EventGameForm S₁ X₁ ℝ} {G₂ : EventGameForm S₂ X₂ ℝ} {μ : S₁.M → S₂.M}
    {κ : S₂.M → S₁.M} {t₁ τ₁ : X₁ → ℝ} {t₂ τ₂ : X₂ → ℝ},
    GameSig.IsMatching S₁ S₂ μ κ → EventGameForm.ParMatched G₂ μ κ → G₁.WF → G₂.WF →
    G₁.WaypointBeforeEnd → G₂.WaypointBeforeEnd →
    G₁.TimeInState WaitLaw.fixed t₁ → G₂.TimeInState WaitLaw.fixed t₂ →
    G₁.EventTimes t₁ τ₁ → G₂.EventTimes t₂ τ₂ → ∀ {π₁ : Profile S₁ ℝ} {π₂ : Profile S₂ ℝ},
    π₁.IsPolicy → π₂.IsPolicy → ∀ (g₁ : X₁ → Bool) {g₂ : X₂ → Bool} {r : X₂},
    G₂.DecidedAtOnce (fun x => decide (x = r)) g₂ r →
    (∀ p, (G₂.pre r).Charges p → τ₂ p.2 = t₂ r) → ∀ {x₁ : X₁}, t₁ x₁ = t₂ r →
    (∀ p, (G₁.pre x₁).Charges p → t₁ x₁ < τ₁ p.2) → ∀ (ω : ℝ),
    (G₁.parA G₂ μ κ WaitLaw.fixed t₁ τ₁ t₂ τ₂).gac
        ((G₁.parA G₂ μ κ WaitLaw.fixed t₁ τ₁ t₂ τ₂).weight (WaitLaw.discount ω (expFactor ω)))
        ((G₁.parA G₂ μ κ WaitLaw.fixed t₁ τ₁ t₂ τ₂).lift (Profile.par S₁ S₂ κ π₁ π₂))
        (fun x => g₁ x.1 && g₂ x.2.1) (fun _ => 0) (x₁, r, .fresh)
      = G₁.gac (G₁.weight (WaitLaw.discount ω (expFactor ω))) (G₁.lift π₁) g₁ (fun _ => 0) x₁ *
        G₂.gac (G₂.weight (WaitLaw.discount ω (expFactor ω))) (G₂.lift π₂) g₂ (fun _ => 0) r

end Capabilities

/-! ### The disproofs: a component that stops in the middle of an event -/

open parSGStuckCounter in
/-- **`ParAStateAtProd` is false**: in the product of the counter-model
`parSGStuckCounter.world true 1` (one waypoint of duration 1 from `s₀` to `s₁`) with
`parSGStuckCounter.world false 0` (one sub-move of duration 0 from `s₀` to the terminal `s₁`), from
`(s₀, s₀, fresh)` component 2 wins the race and stops in the middle of its event, where the product
is terminal; at the time 1 the pair of states of the product is `(s₀, s₀)` surely, while
component 1 is at `s₁` and component 2 at `s₀` (ruling 112).  The repair is
`parA_stateAt_prod_of_waypointEnd` (open).

It has no parameters; the result is `¬ ParAStateAtProd`. -/
theorem not_parAStateAtProd : ¬ ParAStateAtProd := by
  intro h
  have hτ : (fun _ => ((0 : ℤ) : ℝ)) St.s₀ < (fun _ => ((1 : ℤ) : ℝ)) St.s₀ := by norm_num
  have h' := h (G₁ := (world true 1).toEventGameForm) (G₂ := (world false 0).toEventGameForm)
    (μ := id) (κ := id) isMatching (fun _ _ _ => rfl) (gameWF true 1 (by norm_num))
    (gameWF false 0 le_rfl) (timeInState true 1 (by simp)) (timeInState false 0 fun _ => rfl)
    (eventTimes true 1 (by norm_num)) (eventTimes false 0 le_rfl) π₀_isPolicy π₀_isPolicy
    (x₁ := St.s₀) (x₂ := St.s₀) rfl 1
  have h'' := ((prod_stateAt_weight (t₁ := fun s => ((time 1 s : ℤ) : ℝ))
    (t₂ := fun s => ((time 0 s : ℤ) : ℝ)) hτ 1).symm.trans
    (congrArg (fun f => f (St.s₁, St.s₀)) h')).trans world_stateAt_weight
  exact zero_ne_one h''

open parSGStuckCounter in
/-- **`ParAStatesAtProd` is false**: the counter-model of `not_parAStateAtProd` at the one time
`[1]` (ruling 112).  The repair is `parA_statesAt_prod_of_waypointEnd` (open).

It has no parameters; the result is `¬ ParAStatesAtProd`. -/
theorem not_parAStatesAtProd : ¬ ParAStatesAtProd := by
  intro h
  have hτ : (fun _ => ((0 : ℤ) : ℝ)) St.s₀ < (fun _ => ((1 : ℤ) : ℝ)) St.s₀ := by norm_num
  have h' := h (G₁ := (world true 1).toEventGameForm) (G₂ := (world false 0).toEventGameForm)
    (μ := id) (κ := id) isMatching (fun _ _ _ => rfl) (gameWF true 1 (by norm_num))
    (gameWF false 0 le_rfl) (timeInState true 1 (by simp)) (timeInState false 0 fun _ => rfl)
    (eventTimes true 1 (by norm_num)) (eventTimes false 0 le_rfl) π₀_isPolicy π₀_isPolicy
    (x₁ := St.s₀) (x₂ := St.s₀) rfl [1]
  have h'' := ((prod_statesAt_weight (t₁ := fun s => ((time 1 s : ℤ) : ℝ))
    (t₂ := fun s => ((time 0 s : ℤ) : ℝ)) hτ 1).symm.trans
    (congrArg (fun f => f [(St.s₁, St.s₀)]) h')).trans world_statesAt_weight
  exact zero_ne_one h''

open parSGStuckCounter in
/-- **`ParAGacPairGe` is false**: in the counter-model of `not_parAStateAtProd`, with `ω = 0`,
the goal `s₁` of component 1 and the goal of all states of component 2 (both persistent), the
components' capabilities at `s₀` are 1 and 1, the product's at `(s₀, s₀, fresh)` is 0 (ruling
112).  The repair is `parA_gac_pair_ge_of_waypointEnd` (open).

It has no parameters; the result is `¬ ParAGacPairGe`. -/
theorem not_parAGacPairGe : ¬ ParAGacPairGe := by
  intro h
  have hτ : (fun _ => ((0 : ℤ) : ℝ)) St.s₀ < (fun _ => ((1 : ℤ) : ℝ)) St.s₀ := by norm_num
  have h' := h (G₁ := (world true 1).toEventGameForm) (G₂ := (world false 0).toEventGameForm)
    (μ := id) (κ := id) isMatching (fun _ _ _ => rfl) (gameWF true 1 (by norm_num))
    (gameWF false 0 le_rfl) (timeInState true 1 (by simp)) (timeInState false 0 fun _ => rfl)
    (eventTimes true 1 (by norm_num)) (eventTimes false 0 le_rfl) π₀_isPolicy π₀_isPolicy
    (goal_persistent true 1) (true_persistent false 0) le_rfl (x₁ := St.s₀) (x₂ := St.s₀) rfl
  rw [prod_gac_zero (eventTimes true 1 (by norm_num)) (eventTimes false 0 le_rfl) hτ
    (prod_lift_onMenu _ _ _ _) _ _ rfl, world_gac 1 _ goal rfl rfl, world_gac_true] at h'
  norm_num [EventGameForm.weight, world, move, WaitLaw.discount_fixed, expFactor] at h'

open parSGStuckCounter in
/-- **`ParAGacDecided` is false**: in the counter-model of `not_parAStateAtProd` component 2 is
decided at once at `s₀` for the goal of all states, its draw there has the duration 0, and the draw
of component 1 at `s₀` has the event time 1; with the goal `s₁` of component 1 and `ω = 0` the
product's capability at `(s₀, s₀, fresh)` is 0, the product of the components' is 1 (ruling 112).
The repair is `ParAGacDecidedOfWaypointEnd` (formerly
`parA_gac_decided_of_waypointEnd`), itself false; it is repaired further by
`parA_gac_decided_of_subNoWait` (proved in `SafeAgents/Power/Axioms/ParDecidedGac.lean`).

It has no parameters; the result is `¬ ParAGacDecided`. -/
theorem not_parAGacDecided : ¬ ParAGacDecided := by
  intro h
  have hτ : (fun _ => ((0 : ℤ) : ℝ)) St.s₀ < (fun _ => ((1 : ℤ) : ℝ)) St.s₀ := by norm_num
  have h' := h (G₁ := (world true 1).toEventGameForm) (G₂ := (world false 0).toEventGameForm)
    (μ := id) (κ := id) isMatching (fun _ _ _ => rfl) (gameWF true 1 (by norm_num))
    (gameWF false 0 le_rfl) (timeInState true 1 (by simp)) (timeInState false 0 fun _ => rfl)
    (eventTimes true 1 (by norm_num)) (eventTimes false 0 le_rfl) π₀_isPolicy π₀_isPolicy goal
    decided (fun _ _ => rfl) (x₁ := St.s₀) rfl (fun _ _ => by norm_num [time]) 0
  rw [prod_gac_zero (eventTimes true 1 (by norm_num)) (eventTimes false 0 le_rfl) hτ
    (prod_lift_onMenu _ _ _ _) _ _ rfl, world_gac 1 _ goal rfl rfl, world_gac_true] at h'
  simp [EventGameForm.weight, world, move, WaitLaw.discount_fixed, expFactor] at h'

end SafeAgents
