import Trial.Parallel.TickProduct
import SafeAgents.Models.Domains.Parallel.SemiMarkovProductProof
import SafeAgents.Power.Axioms.Common
import SafeAgents.Power.Axioms.Objects

/-!
# Trial: the parallel products on the SemiMarkov domain (plan tasks 2.20 and 2.1 (b))

The specification is `notes/semi-markov-domain.md`, Sections 3.3, 8.3 and 11.5.  The race product
`parA` (`Trial/Parallel/Product.lean`) reads the times of its components, so its components are
members of the SemiMarkov domain that are timed (`EventGameForm.Timed`), with times in the scalars;
the statements are those of `Trial/Parallel/TickProduct.lean` with `IsSemiMarkov` and `Timed` in
place of `IsTick`.  The record of the product has the weights of the first component, so the
product has positive weights where the first component has.

## Statements

* Proved, and moved in wave 11 to `SafeAgents/Models/Domains/Parallel/SemiMarkovProductProof.lean`:
  `parA_timed` (the product is timed with `parTime` and `parEventTime`); and to
  `SafeAgents/Models/Domains/Parallel/SyncProductProof.lean`: `syncProd_isSemiMarkov` (the
  synchronous product, with the first component's waits).
* **False as stated** (ruling 112): the statement formerly named `parA_isSemiMarkov` (the
  clauses, with the start states `parStart`) is the proposition `ParAIsSemiMarkov`, disproved by
  `not_parAIsSemiMarkov` (a mover of component 2 that is no player is sent back to a believed
  human, whose joint policy then charges actions off the menu; counter-model in
  `parSGSemiCounter`); the repair, with `μ (κ j) = j` for every mover `j`, is
  `parA_isSemiMarkov_of_inverse` (proved, in `SemiMarkovProductProof.lean`).
* **False as stated** (ruling 112), wave 11: the statements formerly named
  `parA_weak_of_persistent'` (weak coverage at `parFreshStart` under goal persistence),
  `parA_decided_cap'` ((PE2), with the next event of component 1 of a positive duration `d`) and
  `parA_pair_ge'` ((PE1), for the standard weight `WaitLaw.discount ω χ` with a multiplicative
  `χ` in `[0, 1]`) are the propositions `ParAWeakOfPersistent'`, `ParADecidedCap'` and
  `ParAPairGe'`, disproved by `not_parAWeakOfPersistent'`, `not_parADecidedCap'` and
  `not_parAPairGe'` (a component stops the product in the middle of its event; the counter-model
  `parSGStuckCounter` of `Trial/Parallel/StuckEvent.lean`, whose components are members of the
  Tick domain).  The repairs, with `WaypointBeforeEnd` for both components, are stated without
  proof: `parA_weak_of_persistent_of_waypointEnd'`, `parA_decided_cap_of_waypointEnd'`,
  `parA_pair_ge_of_waypointEnd'`.
* Stated, without proof (`sorry`): `parA_static_cap'` (a component without events, every
  weight).
* Not stated: the product `parC` with clocks and instants, which is untimed (the specification,
  Section 3.3).
-/

namespace SafeAgents

variable {S₁ S₂ : GameSig} {Γ₁ Γ₂ X₁ X₂ K : Type}

/-! ### The race product of two timed members -/

section Race

variable [Field K] [LinearOrder K] [IsStrictOrderedRing K] [DecidableEq X₁] [DecidableEq X₂]
  {W₁ : WorldModel S₁ X₁ K} {W₂ : WorldModel S₂ X₂ K}
  {H₁ : HumanModel S₁ (GoalSet Γ₁ Γ₁ X₁ K) Γ₁ X₁ K}
  {H₂ : HumanModel S₂ (GoalSet Γ₂ Γ₂ X₂ K) Γ₂ X₂ K}
  {r₁ : S₁.M} {r₂ : S₂.M} {humans₁ : List S₁.M} {humans₂ : List S₂.M}
  {start₁ : X₁ → Bool} {start₂ : X₂ → Bool} {t₁ τ₁ : X₁ → K} {t₂ τ₂ : X₂ → K}
  {μ : S₁.M → S₂.M} {κ : S₂.M → S₁.M}

/-- **The race product does not lead out of the SemiMarkov domain**, for timed members, along a
matching that sends the robot to the robot and the counted humans to the counted humans in their
order, with the start states `parStart` (disproved: `not_parAIsSemiMarkov`; the statement formerly
named `parA_isSemiMarkov`, unchanged; the repair, with the map back a right inverse of the
matching, is `parA_isSemiMarkov_of_inverse`).

It has no parameters.  The result is the proposition that quantifies over the original's
arguments, in its order, with these roles:

* `S₁`, `S₂`: the signatures of the two components
* `Γ₁`, `Γ₂`: the goal labels (and aim labels) of the two records
* `X₁`, `X₂`: the states of the two components
* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars form a linearly ordered
  field; the race compares and subtracts times
* `[DecidableEq X₁]`, `[DecidableEq X₂]`: component states are compared (the pending draws of
  the race product)
* `W₁`, `W₂`: the world models of the two components
* `H₁`, `H₂`: the records of the two components, whose goal families are goal sets with volume
* `r₁`, `r₂`: the robots of the two components
* `humans₁`, `humans₂`: the counted humans of the two components
* `start₁`, `start₂`: the start states of the two components
* `t₁`, `τ₁`: the times and event times of component 1, in the scalars
* `t₂`, `τ₂`: the times and event times of component 2, in the scalars
* `μ`: the match in `S₂` of each mover of the product
* `κ`: the owner in the product of each mover of `S₂`
* the hypotheses `IsSemiMarkov W₁ H₁ r₁ humans₁ start₁` and `Timed WaitLaw.fixed t₁ τ₁` of the
  form of `W₁`: component 1 is a timed member of the SemiMarkov domain
* the hypotheses `IsSemiMarkov W₂ H₂ r₂ humans₂ start₂` and `Timed WaitLaw.fixed t₂ τ₂` of the
  form of `W₂`: component 2 is a timed member of the SemiMarkov domain
* the hypothesis `GameSig.IsMatching S₁ S₂ μ κ`: `μ` and `κ` are a matching of the movers
* the hypothesis `ParMatched`: every owner of a draw of `W₂` is matched back to itself
* the hypothesis `μ r₁ = r₂`: the robot is sent to the robot
* the hypothesis `humans₁.map μ = humans₂`: the counted humans are sent to the counted humans in
  their order

and says `IsSemiMarkov` of the product world model `W₁.par W₂ μ κ t₁ τ₁ t₂ τ₂` and record
`HumanModel.par μ κ H₁ H₂`, with robot `r₁`, counted humans `humans₁` and start states
`parStart`. -/
def ParAIsSemiMarkov : Prop :=
  ∀ {S₁ S₂ : GameSig} {Γ₁ Γ₂ X₁ X₂ K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [DecidableEq X₁] [DecidableEq X₂] {W₁ : WorldModel S₁ X₁ K} {W₂ : WorldModel S₂ X₂ K}
    {H₁ : HumanModel S₁ (GoalSet Γ₁ Γ₁ X₁ K) Γ₁ X₁ K}
    {H₂ : HumanModel S₂ (GoalSet Γ₂ Γ₂ X₂ K) Γ₂ X₂ K} {r₁ : S₁.M} {r₂ : S₂.M}
    {humans₁ : List S₁.M} {humans₂ : List S₂.M} {start₁ : X₁ → Bool} {start₂ : X₂ → Bool}
    {t₁ τ₁ : X₁ → K} {t₂ τ₂ : X₂ → K} {μ : S₁.M → S₂.M} {κ : S₂.M → S₁.M},
    IsSemiMarkov W₁ H₁ r₁ humans₁ start₁ → W₁.toEventGameForm.Timed WaitLaw.fixed t₁ τ₁ →
    IsSemiMarkov W₂ H₂ r₂ humans₂ start₂ → W₂.toEventGameForm.Timed WaitLaw.fixed t₂ τ₂ →
    GameSig.IsMatching S₁ S₂ μ κ → W₂.toEventGameForm.ParMatched μ κ → μ r₁ = r₂ →
    humans₁.map μ = humans₂ →
    IsSemiMarkov (W₁.par W₂ μ κ t₁ τ₁ t₂ τ₂) (HumanModel.par μ κ H₁ H₂) r₁ humans₁ parStart

/-- **weak coverage of the product under goal persistence**, at the start states with no pending
draw and both components at start states, as `parA_weak_of_persistent` (disproved:
`not_parAWeakOfPersistent'`, with a component that ends a play in the middle of an event: the
product is then terminal there and the other component never moves again (counter-model in
`Trial/Parallel/StuckEvent.lean`); the statement formerly named `parA_weak_of_persistent'`,
unchanged; the repair, with every play of both components ending with a waypoint move, is
`parA_weak_of_persistent_of_waypointEnd'`, open).

It has no parameters.  The result is the proposition that quantifies over the original's arguments,
in its order, with these roles (named as in the original):

* `S₁`, `S₂`: the signatures of the two components
* `Γ₁`, `Γ₂`: the goal labels (and aim labels) of the two records
* `X₁`, `X₂`: the states of the two components
* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars form a linearly ordered
  field; the race compares and subtracts times
* `[DecidableEq X₁]`, `[DecidableEq X₂]`: component states are compared (the pending draws of
  the race product)
* `W₁`, `W₂`: the world models of the two components
* `H₁`, `H₂`: the records of the two components, whose goal families are goal sets with volume
* `r₁`, `r₂`: the robots of the two components
* `humans₁`, `humans₂`: the counted humans of the two components
* `start₁`, `start₂`: the start states of the two components
* `t₁`, `τ₁`: the times and event times of component 1, in the scalars
* `t₂`, `τ₂`: the times and event times of component 2, in the scalars
* `μ`: the match in `S₂` of each mover of the product
* `κ`: the owner in the product of each mover of `S₂`
* `h₁`, `h₂`: the components are members of the SemiMarkov domain (`IsSemiMarkov`)
* `ht₁`, `ht₂`: the components are timed with `t₁`, `τ₁` and with `t₂`, `τ₂`
  (`Timed WaitLaw.fixed`)
* `hμ`: `μ` and `κ` are a matching of the movers (`GameSig.IsMatching`)
* `hm`: every owner of a draw of `W₂` is matched back to itself (`ParMatched`)
* `hr`: the robot is sent to the robot, `μ r₁ = r₂`
* `hh`: the counted humans are sent to the counted humans in their order,
  `humans₁.map μ = humans₂`
* `hp₁`, `hp₂`: the goals of the counted humans are persistent in each component
  (`GoalsPersistent`)
* `π₁`, `π₂`: the own profiles of the two components
* `hπ₁`, `hπ₂`: they are policies (`Profile.IsPolicy`)
* `hw₁`, `hw₂`: weak coverage of each component at its start states under its profile
  (`WeakCoverage`)

and says the original's result: `WeakCoverage` of the product `W₁.par W₂ μ κ t₁ τ₁ t₂ τ₂`, the
record `HumanModel.par μ κ H₁ H₂` and the profile `Profile.par S₁ S₂ κ π₁ π₂` for `humans₁` at the
start states `parFreshStart start₁ start₂`. -/
def ParAWeakOfPersistent' : Prop :=
  ∀ {S₁ S₂ : GameSig} {Γ₁ Γ₂ X₁ X₂ K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [DecidableEq X₁] [DecidableEq X₂] {W₁ : WorldModel S₁ X₁ K} {W₂ : WorldModel S₂ X₂ K}
    {H₁ : HumanModel S₁ (GoalSet Γ₁ Γ₁ X₁ K) Γ₁ X₁ K}
    {H₂ : HumanModel S₂ (GoalSet Γ₂ Γ₂ X₂ K) Γ₂ X₂ K} {r₁ : S₁.M} {r₂ : S₂.M}
    {humans₁ : List S₁.M} {humans₂ : List S₂.M} {start₁ : X₁ → Bool} {start₂ : X₂ → Bool}
    {t₁ τ₁ : X₁ → K} {t₂ τ₂ : X₂ → K} {μ : S₁.M → S₂.M} {κ : S₂.M → S₁.M},
    IsSemiMarkov W₁ H₁ r₁ humans₁ start₁ → W₁.toEventGameForm.Timed WaitLaw.fixed t₁ τ₁ →
    IsSemiMarkov W₂ H₂ r₂ humans₂ start₂ → W₂.toEventGameForm.Timed WaitLaw.fixed t₂ τ₂ →
    GameSig.IsMatching S₁ S₂ μ κ → W₂.toEventGameForm.ParMatched μ κ → μ r₁ = r₂ →
    humans₁.map μ = humans₂ → GoalsPersistent W₁ H₁ humans₁ → GoalsPersistent W₂ H₂ humans₂ →
    ∀ {π₁ : Profile S₁ K} {π₂ : Profile S₂ K}, π₁.IsPolicy → π₂.IsPolicy →
    WeakCoverage W₁ H₁ π₁ humans₁ start₁ → WeakCoverage W₂ H₂ π₂ humans₂ start₂ →
    WeakCoverage (W₁.par W₂ μ κ t₁ τ₁ t₂ τ₂) (HumanModel.par μ κ H₁ H₂)
      (Profile.par S₁ S₂ κ π₁ π₂) humans₁ (parFreshStart start₁ start₂)

/-- **weak coverage of the product under goal persistence**, at the start states with no pending
draw and both components at start states, as `parA_weak_of_persistent`, repaired: every play of both
components ends with a waypoint move (the repair of `ParAWeakOfPersistent'`)

* `S₁`, `S₂`: the signatures of the two components
* `Γ₁`, `Γ₂`: the goal labels (and aim labels) of the two records
* `X₁`, `X₂`: the states of the two components
* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars form a linearly ordered
  field; the race compares and subtracts times
* `[DecidableEq X₁]`, `[DecidableEq X₂]`: component states are compared (the pending draws of
  the race product)
* `W₁`, `W₂`: the world models of the two components
* `H₁`, `H₂`: the records of the two components, whose goal families are goal sets with volume
* `r₁`, `r₂`: the robots of the two components
* `humans₁`, `humans₂`: the counted humans of the two components
* `start₁`, `start₂`: the start states of the two components
* `t₁`, `τ₁`: the times and event times of component 1, in the scalars
* `t₂`, `τ₂`: the times and event times of component 2, in the scalars
* `μ`: the match in `S₂` of each mover of the product
* `κ`: the owner in the product of each mover of `S₂`
* `h₁`, `h₂`: the components are members of the SemiMarkov domain (`IsSemiMarkov`)
* `ht₁`, `ht₂`: the components are timed with `t₁`, `τ₁` and with `t₂`, `τ₂`
  (`Timed WaitLaw.fixed`)
* `hμ`: `μ` and `κ` are a matching of the movers (`GameSig.IsMatching`)
* `hm`: every owner of a draw of `W₂` is matched back to itself (`ParMatched`)
* `hr`: the robot is sent to the robot, `μ r₁ = r₂`
* `hh`: the counted humans are sent to the counted humans in their order,
  `humans₁.map μ = humans₂`
* `hwe₁`, `hwe₂`: every play of each component ends with a waypoint move
  (`WaypointBeforeEnd` of its form)
* `hp₁`, `hp₂`: the goals of the counted humans are persistent in each component
  (`GoalsPersistent`)
* `π₁`, `π₂`: the own profiles of the two components
* `hπ₁`, `hπ₂`: they are policies (`Profile.IsPolicy`)
* `hw₁`, `hw₂`: weak coverage of each component at its start states under its profile
  (`WeakCoverage`)

The result is `WeakCoverage` of the product `W₁.par W₂ μ κ t₁ τ₁ t₂ τ₂`, the record
`HumanModel.par μ κ H₁ H₂` and the profile `Profile.par S₁ S₂ κ π₁ π₂` for `humans₁` at the start
states `parFreshStart start₁ start₂` (open, `sorry`). -/
theorem parA_weak_of_persistent_of_waypointEnd' (h₁ : IsSemiMarkov W₁ H₁ r₁ humans₁ start₁)
    (ht₁ : W₁.toEventGameForm.Timed WaitLaw.fixed t₁ τ₁)
    (h₂ : IsSemiMarkov W₂ H₂ r₂ humans₂ start₂)
    (ht₂ : W₂.toEventGameForm.Timed WaitLaw.fixed t₂ τ₂) (hμ : GameSig.IsMatching S₁ S₂ μ κ)
    (hm : W₂.toEventGameForm.ParMatched μ κ) (hr : μ r₁ = r₂) (hh : humans₁.map μ = humans₂)
    (hwe₁ : W₁.toEventGameForm.WaypointBeforeEnd) (hwe₂ : W₂.toEventGameForm.WaypointBeforeEnd)
    (hp₁ : GoalsPersistent W₁ H₁ humans₁) (hp₂ : GoalsPersistent W₂ H₂ humans₂)
    {π₁ : Profile S₁ K} {π₂ : Profile S₂ K} (hπ₁ : π₁.IsPolicy) (hπ₂ : π₂.IsPolicy)
    (hw₁ : WeakCoverage W₁ H₁ π₁ humans₁ start₁) (hw₂ : WeakCoverage W₂ H₂ π₂ humans₂ start₂) :
    WeakCoverage (W₁.par W₂ μ κ t₁ τ₁ t₂ τ₂) (HumanModel.par μ κ H₁ H₂)
      (Profile.par S₁ S₂ κ π₁ π₂) humans₁ (parFreshStart start₁ start₂) := by
  sorry

/-- **a component without events**, as `ParAStaticCap`, for every weight of the laws (disproved:
`not_parAStaticCap'`, with a goal of component 1 outside the human's goal set, whose believed policy
leaves the menu; counter-model in `Trial/Parallel/OffMenu.lean`; the statement formerly named
`parA_static_cap'`, unchanged; the repair, with the goal in the goal set, is
`parA_static_cap_of_carrier'`, proved in `SafeAgents/Power/Axioms/ParStaticCap.lean`).

It has no parameters.  The result is the proposition that quantifies over the original's arguments,
in its order, with these roles (named as in the original):

* `S₁`, `S₂`: the signatures of the two components
* `Γ₁`, `Γ₂`: the goal labels (and aim labels) of the two records
* `X₁`, `X₂`: the states of the two components
* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars form a linearly ordered
  field; the race compares and subtracts times
* `[DecidableEq X₁]`, `[DecidableEq X₂]`: component states are compared (the pending draws of
  the race product)
* `W₁`, `W₂`: the world models of the two components
* `H₁`, `H₂`: the records of the two components, whose goal families are goal sets with volume
* `r₁`, `r₂`: the robots of the two components
* `humans₁`, `humans₂`: the counted humans of the two components
* `start₁`, `start₂`: the start states of the two components
* `t₁`, `τ₁`: the times and event times of component 1, in the scalars
* `t₂`, `τ₂`: the times and event times of component 2, in the scalars
* `μ`: the match in `S₂` of each mover of the product
* `κ`: the owner in the product of each mover of `S₂`
* `h₁`, `h₂`: the components are members of the SemiMarkov domain (`IsSemiMarkov`)
* `ht₁`, `ht₂`: the components are timed with `t₁`, `τ₁` and with `t₂`, `τ₂`
  (`Timed WaitLaw.fixed`)
* `hμ`: `μ` and `κ` are a matching of the movers (`GameSig.IsMatching`)
* `hm`: every owner of a draw of `W₂` is matched back to itself (`ParMatched`)
* `hr`: the robot is sent to the robot, `μ r₁ = r₂`
* `hh`: the counted humans are sent to the counted humans in their order,
  `humans₁.map μ = humans₂`
* `π₁`, `π₂`: the own profiles of the two components
* `hπ₁`, `hπ₂`: they are policies (`Profile.IsPolicy`)
* `δ`: the weight of each law of waiting times (any)
* `h`: the human
* `hmem`: `h` is counted, `h ∈ humans₁`
* `g₁`, `g₂`: the goal labels of `h` in component 1 and of `μ h` in component 2; the pair goal is
  `(g₁, g₂)`
* `tg₂`: the target states of `g₂`
* `htg`: the goal `g₂` of `μ h` means reaching `tg₂` (`Meaning.reach`)
* `x₁`: the state of component 1
* `x₂`: the state of component 2
* `hx₂`: `x₂` is terminal in `W₂`
* `ht`: component 2 is not later than component 1, `t₂ x₂ ≤ t₁ x₁`

and says the original's result: the equation `C_h^(g₁, g₂)(x₁, x₂, fresh) = C_h^g₁(x₁) · [tg₂ x₂]`,
with `C` the capability `HumanModel.cap` under the weights `weight δ` of the moves and the
continuation value 0. -/
def ParAStaticCap' : Prop :=
  ∀ {S₁ S₂ : GameSig} {Γ₁ Γ₂ X₁ X₂ K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [DecidableEq X₁] [DecidableEq X₂] {W₁ : WorldModel S₁ X₁ K} {W₂ : WorldModel S₂ X₂ K}
    {H₁ : HumanModel S₁ (GoalSet Γ₁ Γ₁ X₁ K) Γ₁ X₁ K}
    {H₂ : HumanModel S₂ (GoalSet Γ₂ Γ₂ X₂ K) Γ₂ X₂ K} {r₁ : S₁.M} {r₂ : S₂.M}
    {humans₁ : List S₁.M} {humans₂ : List S₂.M} {start₁ : X₁ → Bool} {start₂ : X₂ → Bool}
    {t₁ τ₁ : X₁ → K} {t₂ τ₂ : X₂ → K} {μ : S₁.M → S₂.M} {κ : S₂.M → S₁.M},
    IsSemiMarkov W₁ H₁ r₁ humans₁ start₁ → W₁.toEventGameForm.Timed WaitLaw.fixed t₁ τ₁ →
    IsSemiMarkov W₂ H₂ r₂ humans₂ start₂ → W₂.toEventGameForm.Timed WaitLaw.fixed t₂ τ₂ →
    GameSig.IsMatching S₁ S₂ μ κ → W₂.toEventGameForm.ParMatched μ κ → μ r₁ = r₂ →
    humans₁.map μ = humans₂ → ∀ {π₁ : Profile S₁ K} {π₂ : Profile S₂ K}, π₁.IsPolicy →
    π₂.IsPolicy → ∀ (δ : WaitLaw K → K) {h : S₁.M}, h ∈ humans₁ →
    ∀ (g₁ : Γ₁) (g₂ : Γ₂) {tg₂ : X₂ → Bool}, (H₂.goals (μ h)).meaning g₂ = Meaning.reach tg₂ →
    ∀ (x₁ : X₁) {x₂ : X₂}, W₂.isTerminal x₂ = true → t₂ x₂ ≤ t₁ x₁ →
    (HumanModel.par μ κ H₁ H₂).cap (W₁.par W₂ μ κ t₁ τ₁ t₂ τ₂).toEventGameForm
        ((W₁.par W₂ μ κ t₁ τ₁ t₂ τ₂).weight δ) (Profile.par S₁ S₂ κ π₁ π₂) h (fun _ _ => 0)
        (g₁, g₂) (x₁, x₂, .fresh)
      = H₁.cap W₁.toEventGameForm (W₁.weight δ) π₁ h (fun _ _ => 0) g₁ x₁ *
        (if tg₂ x₂ then 1 else 0)

/-- **(PE2) on the SemiMarkov domain**: if component 2 is decided at once at `r` and the next event
of component 1 has a positive duration `d`, at the same time, the capabilities multiply, for every
weight that gives the duration 0 the factor 1 (disproved: `not_parADecidedCap'`, with a component
that ends a play in the middle of an event: the product is then terminal there and the other
component never moves again (counter-model in `Trial/Parallel/StuckEvent.lean`); the statement
formerly named `parA_decided_cap'`, unchanged; the repair, with every play of both components ending
with a waypoint move, is `ParADecidedCapOfWaypointEnd'` (formerly
`parA_decided_cap_of_waypointEnd'`), itself false; it is repaired further by
`parA_decided_cap_of_carrier'`, open).

It has no parameters.  The result is the proposition that quantifies over the original's arguments,
in its order, with these roles (named as in the original):

* `S₁`, `S₂`: the signatures of the two components
* `Γ₁`, `Γ₂`: the goal labels (and aim labels) of the two records
* `X₁`, `X₂`: the states of the two components
* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars form a linearly ordered
  field; the race compares and subtracts times
* `[DecidableEq X₁]`, `[DecidableEq X₂]`: component states are compared (the pending draws of
  the race product)
* `W₁`, `W₂`: the world models of the two components
* `H₁`, `H₂`: the records of the two components, whose goal families are goal sets with volume
* `r₁`, `r₂`: the robots of the two components
* `humans₁`, `humans₂`: the counted humans of the two components
* `start₁`, `start₂`: the start states of the two components
* `t₁`, `τ₁`: the times and event times of component 1, in the scalars
* `t₂`, `τ₂`: the times and event times of component 2, in the scalars
* `μ`: the match in `S₂` of each mover of the product
* `κ`: the owner in the product of each mover of `S₂`
* `h₁`, `h₂`: the components are members of the SemiMarkov domain (`IsSemiMarkov`)
* `ht₁`, `ht₂`: the components are timed with `t₁`, `τ₁` and with `t₂`, `τ₂`
  (`Timed WaitLaw.fixed`)
* `hμ`: `μ` and `κ` are a matching of the movers (`GameSig.IsMatching`)
* `hm`: every owner of a draw of `W₂` is matched back to itself (`ParMatched`)
* `hr`: the robot is sent to the robot, `μ r₁ = r₂`
* `hh`: the counted humans are sent to the counted humans in their order,
  `humans₁.map μ = humans₂`
* `π₁`, `π₂`: the own profiles of the two components
* `hπ₁`, `hπ₂`: they are policies (`Profile.IsPolicy`)
* `δ`: the weight of each law of waiting times
* `hδ0`: `δ` gives the duration 0 the factor 1, `δ (WaitLaw.fixed 0) = 1`
* `h`: the human
* `hmem`: `h` is counted, `h ∈ humans₁`
* `g₁`, `g₂`: the goal labels of `h` in component 1 and of `μ h` in component 2; the pair goal is
  `(g₁, g₂)`
* `tg₂`: the target states of `g₂`
* `htg`: the goal `g₂` of `μ h` means reaching `tg₂` (`Meaning.reach`)
* `x₁`: the state of component 1
* `r`: the state of component 2 at which it is decided
* `d`: the duration of the next event of component 1
* `hd`: `0 < d`
* `hr₂`: `W₂` is decided at once at `r` for `tg₂`, with `r` as the only instant state
  (`DecidedAtOnce`)
* `hr0`: every pre-event draw `(e, y)` charged by `W₂.pre r` has the event time `τ₂ y = t₂ r`
  (duration 0)
* `hx`: the two components are at the same time, `t₁ x₁ = t₂ r`
* `hx₁`: every pre-event draw `(e, y)` charged by `W₁.pre x₁` has the event time
  `τ₁ y = t₁ x₁ + d`

and says the original's result: the equation `C_h^(g₁, g₂)(x₁, r, fresh) = C_h^g₁(x₁) · C_(μ
h)^g₂(r)`, with `C` the capability `HumanModel.cap` under the weights `weight δ` of the moves and
the continuation value 0. -/
def ParADecidedCap' : Prop :=
  ∀ {S₁ S₂ : GameSig} {Γ₁ Γ₂ X₁ X₂ K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [DecidableEq X₁] [DecidableEq X₂] {W₁ : WorldModel S₁ X₁ K} {W₂ : WorldModel S₂ X₂ K}
    {H₁ : HumanModel S₁ (GoalSet Γ₁ Γ₁ X₁ K) Γ₁ X₁ K}
    {H₂ : HumanModel S₂ (GoalSet Γ₂ Γ₂ X₂ K) Γ₂ X₂ K} {r₁ : S₁.M} {r₂ : S₂.M}
    {humans₁ : List S₁.M} {humans₂ : List S₂.M} {start₁ : X₁ → Bool} {start₂ : X₂ → Bool}
    {t₁ τ₁ : X₁ → K} {t₂ τ₂ : X₂ → K} {μ : S₁.M → S₂.M} {κ : S₂.M → S₁.M},
    IsSemiMarkov W₁ H₁ r₁ humans₁ start₁ → W₁.toEventGameForm.Timed WaitLaw.fixed t₁ τ₁ →
    IsSemiMarkov W₂ H₂ r₂ humans₂ start₂ → W₂.toEventGameForm.Timed WaitLaw.fixed t₂ τ₂ →
    GameSig.IsMatching S₁ S₂ μ κ → W₂.toEventGameForm.ParMatched μ κ → μ r₁ = r₂ →
    humans₁.map μ = humans₂ → ∀ {π₁ : Profile S₁ K} {π₂ : Profile S₂ K}, π₁.IsPolicy →
    π₂.IsPolicy → ∀ (δ : WaitLaw K → K), δ (WaitLaw.fixed 0) = 1 → ∀ {h : S₁.M}, h ∈ humans₁ →
    ∀ (g₁ : Γ₁) (g₂ : Γ₂) {tg₂ : X₂ → Bool}, (H₂.goals (μ h)).meaning g₂ = Meaning.reach tg₂ →
    ∀ {x₁ : X₁} {r : X₂} {d : K}, 0 < d →
    W₂.toEventGameForm.DecidedAtOnce (fun x => decide (x = r)) tg₂ r →
    (∀ p, (W₂.pre r).Charges p → τ₂ p.2 = t₂ r) → t₁ x₁ = t₂ r →
    (∀ p, (W₁.pre x₁).Charges p → τ₁ p.2 = t₁ x₁ + d) →
    (HumanModel.par μ κ H₁ H₂).cap (W₁.par W₂ μ κ t₁ τ₁ t₂ τ₂).toEventGameForm
        ((W₁.par W₂ μ κ t₁ τ₁ t₂ τ₂).weight δ) (Profile.par S₁ S₂ κ π₁ π₂) h (fun _ _ => 0)
        (g₁, g₂) (x₁, r, .fresh)
      = H₁.cap W₁.toEventGameForm (W₁.weight δ) π₁ h (fun _ _ => 0) g₁ x₁ *
        H₂.cap W₂.toEventGameForm (W₂.weight δ) π₂ (μ h) (fun _ _ => 0) g₂ r

/-- **(PE2) on the SemiMarkov domain**: if component 2 is decided at once at `r` and the next event
of component 1 has a positive duration `d`, at the same time, the capabilities multiply, for every
weight that gives the duration 0 the factor 1, repaired: every play of both components ends with a
waypoint move (the repair of `ParADecidedCap'`; disproved: `not_parADecidedCapOfWaypointEnd'`, with
a goal of component 1 outside the human's goal set, whose believed policy leaves the menu: the
component weighs that move by its own wait, the product by the difference of the times;
counter-model in `Trial/Parallel/OffMenu.lean`; the statement formerly named
`parA_decided_cap_of_waypointEnd'`, unchanged; the repair, with both goals in the goal sets, is
`parA_decided_cap_of_carrier'`, open)

It has no parameters.  The result is the proposition that quantifies over the original's arguments,
in its order, with these roles (named as in the original):

* `S₁`, `S₂`: the signatures of the two components
* `Γ₁`, `Γ₂`: the goal labels (and aim labels) of the two records
* `X₁`, `X₂`: the states of the two components
* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars form a linearly ordered
  field; the race compares and subtracts times
* `[DecidableEq X₁]`, `[DecidableEq X₂]`: component states are compared (the pending draws of
  the race product)
* `W₁`, `W₂`: the world models of the two components
* `H₁`, `H₂`: the records of the two components, whose goal families are goal sets with volume
* `r₁`, `r₂`: the robots of the two components
* `humans₁`, `humans₂`: the counted humans of the two components
* `start₁`, `start₂`: the start states of the two components
* `t₁`, `τ₁`: the times and event times of component 1, in the scalars
* `t₂`, `τ₂`: the times and event times of component 2, in the scalars
* `μ`: the match in `S₂` of each mover of the product
* `κ`: the owner in the product of each mover of `S₂`
* `h₁`, `h₂`: the components are members of the SemiMarkov domain (`IsSemiMarkov`)
* `ht₁`, `ht₂`: the components are timed with `t₁`, `τ₁` and with `t₂`, `τ₂`
  (`Timed WaitLaw.fixed`)
* `hμ`: `μ` and `κ` are a matching of the movers (`GameSig.IsMatching`)
* `hm`: every owner of a draw of `W₂` is matched back to itself (`ParMatched`)
* `hr`: the robot is sent to the robot, `μ r₁ = r₂`
* `hh`: the counted humans are sent to the counted humans in their order,
  `humans₁.map μ = humans₂`
* `hwe₁`, `hwe₂`: every play of each component ends with a waypoint move
  (`WaypointBeforeEnd` of its form)
* `π₁`, `π₂`: the own profiles of the two components
* `hπ₁`, `hπ₂`: they are policies (`Profile.IsPolicy`)
* `δ`: the weight of each law of waiting times
* `hδ0`: `δ` gives the duration 0 the factor 1, `δ (WaitLaw.fixed 0) = 1`
* `h`: the human
* `hmem`: `h` is counted, `h ∈ humans₁`
* `g₁`, `g₂`: the goal labels of `h` in component 1 and of `μ h` in component 2; the pair goal is
  `(g₁, g₂)`
* `tg₂`: the target states of `g₂`
* `htg`: the goal `g₂` of `μ h` means reaching `tg₂` (`Meaning.reach`)
* `x₁`: the state of component 1
* `r`: the state of component 2 at which it is decided
* `d`: the duration of the next event of component 1
* `hd`: `0 < d`
* `hr₂`: `W₂` is decided at once at `r` for `tg₂`, with `r` as the only instant state
  (`DecidedAtOnce`)
* `hr0`: every pre-event draw `(e, y)` charged by `W₂.pre r` has the event time `τ₂ y = t₂ r`
  (duration 0)
* `hx`: the two components are at the same time, `t₁ x₁ = t₂ r`
* `hx₁`: every pre-event draw `(e, y)` charged by `W₁.pre x₁` has the event time
  `τ₁ y = t₁ x₁ + d`

and says the original's result: the equation `C_h^(g₁, g₂)(x₁, r, fresh) = C_h^g₁(x₁) · C_(μ
h)^g₂(r)`, with `C` the capability `HumanModel.cap` under the weights `weight δ` of the moves and
the continuation value 0. -/
def ParADecidedCapOfWaypointEnd' : Prop :=
  ∀ {S₁ S₂ : GameSig} {Γ₁ Γ₂ X₁ X₂ K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [DecidableEq X₁] [DecidableEq X₂] {W₁ : WorldModel S₁ X₁ K} {W₂ : WorldModel S₂ X₂ K}
    {H₁ : HumanModel S₁ (GoalSet Γ₁ Γ₁ X₁ K) Γ₁ X₁ K}
    {H₂ : HumanModel S₂ (GoalSet Γ₂ Γ₂ X₂ K) Γ₂ X₂ K} {r₁ : S₁.M} {r₂ : S₂.M}
    {humans₁ : List S₁.M} {humans₂ : List S₂.M} {start₁ : X₁ → Bool} {start₂ : X₂ → Bool}
    {t₁ τ₁ : X₁ → K} {t₂ τ₂ : X₂ → K} {μ : S₁.M → S₂.M} {κ : S₂.M → S₁.M},
    IsSemiMarkov W₁ H₁ r₁ humans₁ start₁ → W₁.toEventGameForm.Timed WaitLaw.fixed t₁ τ₁ →
    IsSemiMarkov W₂ H₂ r₂ humans₂ start₂ → W₂.toEventGameForm.Timed WaitLaw.fixed t₂ τ₂ →
    GameSig.IsMatching S₁ S₂ μ κ → W₂.toEventGameForm.ParMatched μ κ → μ r₁ = r₂ →
    humans₁.map μ = humans₂ →
    W₁.toEventGameForm.WaypointBeforeEnd → W₂.toEventGameForm.WaypointBeforeEnd →
    ∀ {π₁ : Profile S₁ K} {π₂ : Profile S₂ K}, π₁.IsPolicy →
    π₂.IsPolicy → ∀ (δ : WaitLaw K → K), δ (WaitLaw.fixed 0) = 1 → ∀ {h : S₁.M}, h ∈ humans₁ →
    ∀ (g₁ : Γ₁) (g₂ : Γ₂) {tg₂ : X₂ → Bool}, (H₂.goals (μ h)).meaning g₂ = Meaning.reach tg₂ →
    ∀ {x₁ : X₁} {r : X₂} {d : K}, 0 < d →
    W₂.toEventGameForm.DecidedAtOnce (fun x => decide (x = r)) tg₂ r →
    (∀ p, (W₂.pre r).Charges p → τ₂ p.2 = t₂ r) → t₁ x₁ = t₂ r →
    (∀ p, (W₁.pre x₁).Charges p → τ₁ p.2 = t₁ x₁ + d) →
    (HumanModel.par μ κ H₁ H₂).cap (W₁.par W₂ μ κ t₁ τ₁ t₂ τ₂).toEventGameForm
        ((W₁.par W₂ μ κ t₁ τ₁ t₂ τ₂).weight δ) (Profile.par S₁ S₂ κ π₁ π₂) h (fun _ _ => 0)
        (g₁, g₂) (x₁, r, .fresh)
      = H₁.cap W₁.toEventGameForm (W₁.weight δ) π₁ h (fun _ _ => 0) g₁ x₁ *
        H₂.cap W₂.toEventGameForm (W₂.weight δ) π₂ (μ h) (fun _ _ => 0) g₂ r

/-- **(PE2) on the SemiMarkov domain**: if component 2 is decided at once at `r` and the next event
of component 1 has a positive duration `d`, at the same time, the capabilities multiply, for every
weight that gives the duration 0 the factor 1, repaired twice: every play of both components ends
with a waypoint move, and both goals are in the goal sets (the repair of
`ParADecidedCapOfWaypointEnd'`)

* `S₁`, `S₂`: the signatures of the two components
* `Γ₁`, `Γ₂`: the goal labels (and aim labels) of the two records
* `X₁`, `X₂`: the states of the two components
* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars form a linearly ordered
  field; the race compares and subtracts times
* `[DecidableEq X₁]`, `[DecidableEq X₂]`: component states are compared (the pending draws of
  the race product)
* `W₁`, `W₂`: the world models of the two components
* `H₁`, `H₂`: the records of the two components, whose goal families are goal sets with volume
* `r₁`, `r₂`: the robots of the two components
* `humans₁`, `humans₂`: the counted humans of the two components
* `start₁`, `start₂`: the start states of the two components
* `t₁`, `τ₁`: the times and event times of component 1, in the scalars
* `t₂`, `τ₂`: the times and event times of component 2, in the scalars
* `μ`: the match in `S₂` of each mover of the product
* `κ`: the owner in the product of each mover of `S₂`
* `h₁`, `h₂`: the components are members of the SemiMarkov domain (`IsSemiMarkov`)
* `ht₁`, `ht₂`: the components are timed with `t₁`, `τ₁` and with `t₂`, `τ₂`
  (`Timed WaitLaw.fixed`)
* `hμ`: `μ` and `κ` are a matching of the movers (`GameSig.IsMatching`)
* `hm`: every owner of a draw of `W₂` is matched back to itself (`ParMatched`)
* `hr`: the robot is sent to the robot, `μ r₁ = r₂`
* `hh`: the counted humans are sent to the counted humans in their order,
  `humans₁.map μ = humans₂`
* `hwe₁`, `hwe₂`: every play of each component ends with a waypoint move
  (`WaypointBeforeEnd` of its form)
* `π₁`, `π₂`: the own profiles of the two components
* `hπ₁`, `hπ₂`: they are policies (`Profile.IsPolicy`)
* `δ`: the weight of each law of waiting times
* `hδ0`: `δ` gives the duration 0 the factor 1, `δ (WaitLaw.fixed 0) = 1`
* `h`: the human
* `hmem`: `h` is counted, `h ∈ humans₁`
* `g₁`, `g₂`: the goal labels of `h` in component 1 and of `μ h` in component 2; the pair goal is
  `(g₁, g₂)`
* `tg₂`: the target states of `g₂`
* `htg`: the goal `g₂` of `μ h` means reaching `tg₂` (`Meaning.reach`)
* `x₁`: the state of component 1
* `r`: the state of component 2 at which it is decided
* `d`: the duration of the next event of component 1
* `hd`: `0 < d`
* `hr₂`: `W₂` is decided at once at `r` for `tg₂`, with `r` as the only instant state
  (`DecidedAtOnce`)
* `hr0`: every pre-event draw `(e, y)` charged by `W₂.pre r` has the event time `τ₂ y = t₂ r`
  (duration 0)
* `hx`: the two components are at the same time, `t₁ x₁ = t₂ r`
* `hx₁`: every pre-event draw `(e, y)` charged by `W₁.pre x₁` has the event time
  `τ₁ y = t₁ x₁ + d`
* `hg₁`: the goal `g₁` is in the goal set of `h` in component 1 (`carrier`)
* `hg₂`: the goal `g₂` is in the goal set of `μ h` in component 2 (`carrier`)

The result is the equation `C_h^(g₁, g₂)(x₁, r, fresh) = C_h^g₁(x₁) · C_(μ h)^g₂(r)`, with `C` the
capability `HumanModel.cap` under the weights `weight δ` of the moves and the continuation value 0
(open, `sorry`). -/
theorem parA_decided_cap_of_carrier' (h₁ : IsSemiMarkov W₁ H₁ r₁ humans₁ start₁)
    (ht₁ : W₁.toEventGameForm.Timed WaitLaw.fixed t₁ τ₁)
    (h₂ : IsSemiMarkov W₂ H₂ r₂ humans₂ start₂)
    (ht₂ : W₂.toEventGameForm.Timed WaitLaw.fixed t₂ τ₂) (hμ : GameSig.IsMatching S₁ S₂ μ κ)
    (hm : W₂.toEventGameForm.ParMatched μ κ) (hr : μ r₁ = r₂) (hh : humans₁.map μ = humans₂)
    (hwe₁ : W₁.toEventGameForm.WaypointBeforeEnd) (hwe₂ : W₂.toEventGameForm.WaypointBeforeEnd)
    {π₁ : Profile S₁ K} {π₂ : Profile S₂ K} (hπ₁ : π₁.IsPolicy) (hπ₂ : π₂.IsPolicy)
    (δ : WaitLaw K → K) (hδ0 : δ (WaitLaw.fixed 0) = 1) {h : S₁.M} (hmem : h ∈ humans₁)
    (g₁ : Γ₁) (g₂ : Γ₂) {tg₂ : X₂ → Bool}
    (htg : (H₂.goals (μ h)).meaning g₂ = Meaning.reach tg₂) {x₁ : X₁} {r : X₂} {d : K}
    (hd : 0 < d) (hr₂ : W₂.toEventGameForm.DecidedAtOnce (fun x => decide (x = r)) tg₂ r)
    (hr0 : ∀ p, (W₂.pre r).Charges p → τ₂ p.2 = t₂ r) (hx : t₁ x₁ = t₂ r)
    (hx₁ : ∀ p, (W₁.pre x₁).Charges p → τ₁ p.2 = t₁ x₁ + d)
    (hg₁ : (H₁.goals h).carrier g₁) (hg₂ : (H₂.goals (μ h)).carrier g₂) :
    (HumanModel.par μ κ H₁ H₂).cap (W₁.par W₂ μ κ t₁ τ₁ t₂ τ₂).toEventGameForm
        ((W₁.par W₂ μ κ t₁ τ₁ t₂ τ₂).weight δ) (Profile.par S₁ S₂ κ π₁ π₂) h (fun _ _ => 0)
        (g₁, g₂) (x₁, r, .fresh)
      = H₁.cap W₁.toEventGameForm (W₁.weight δ) π₁ h (fun _ _ => 0) g₁ x₁ *
        H₂.cap W₂.toEventGameForm (W₂.weight δ) π₂ (μ h) (fun _ _ => 0) g₂ r := by
  sorry

/-- **(PE1) on the SemiMarkov domain**: for persistent goals, from a pair of states at the same
time, the capability of the pair goal is at least the product of the capabilities, for the standard
weight `WaitLaw.discount ω χ` with a factor `χ` that is multiplicative, 1 at 0 and in `[0, 1]` on
the durations that are not negative (disproved: `not_parAPairGe'`, with a component that ends a play
in the middle of an event: the product is then terminal there and the other component never moves
again (counter-model in `Trial/Parallel/StuckEvent.lean`); the statement formerly named
`parA_pair_ge'`, unchanged; the repair, with every play of both components ending with a waypoint
move, is `ParAPairGeOfWaypointEnd'` (formerly `parA_pair_ge_of_waypointEnd'`), itself false; it is
repaired further by `parA_pair_ge_of_carrier'`, open).

It has no parameters.  The result is the proposition that quantifies over the original's arguments,
in its order, with these roles (named as in the original):

* `S₁`, `S₂`: the signatures of the two components
* `Γ₁`, `Γ₂`: the goal labels (and aim labels) of the two records
* `X₁`, `X₂`: the states of the two components
* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars form a linearly ordered
  field; the race compares and subtracts times
* `[DecidableEq X₁]`, `[DecidableEq X₂]`: component states are compared (the pending draws of
  the race product)
* `W₁`, `W₂`: the world models of the two components
* `H₁`, `H₂`: the records of the two components, whose goal families are goal sets with volume
* `r₁`, `r₂`: the robots of the two components
* `humans₁`, `humans₂`: the counted humans of the two components
* `start₁`, `start₂`: the start states of the two components
* `t₁`, `τ₁`: the times and event times of component 1, in the scalars
* `t₂`, `τ₂`: the times and event times of component 2, in the scalars
* `μ`: the match in `S₂` of each mover of the product
* `κ`: the owner in the product of each mover of `S₂`
* `h₁`, `h₂`: the components are members of the SemiMarkov domain (`IsSemiMarkov`)
* `ht₁`, `ht₂`: the components are timed with `t₁`, `τ₁` and with `t₂`, `τ₂`
  (`Timed WaitLaw.fixed`)
* `hμ`: `μ` and `κ` are a matching of the movers (`GameSig.IsMatching`)
* `hm`: every owner of a draw of `W₂` is matched back to itself (`ParMatched`)
* `hr`: the robot is sent to the robot, `μ r₁ = r₂`
* `hh`: the counted humans are sent to the counted humans in their order,
  `humans₁.map μ = humans₂`
* `π₁`, `π₂`: the own profiles of the two components
* `hπ₁`, `hπ₂`: they are policies (`Profile.IsPolicy`)
* `ω`: the discount rate of the standard weight `WaitLaw.discount ω χ`
* `χ`: its factor of a fixed duration
* `hχ0`: `χ 0 = 1`
* `hχmul`: `χ (a + b) = χ a * χ b` for `a, b ≥ 0`
* `hχ`: `0 ≤ χ d ≤ 1` for `d ≥ 0`
* `h`: the human
* `hmem`: `h` is counted, `h ∈ humans₁`
* `g₁`, `g₂`: the goal labels of `h` in component 1 and of `μ h` in component 2; the pair goal is
  `(g₁, g₂)`
* `tg₁`, `tg₂`: the target states of `g₁` and of `g₂`
* `htg₁`, `htg₂`: `g₁` of `h` means reaching `tg₁`, `g₂` of `μ h` means reaching `tg₂`
* `hp₁`, `hp₂`: `tg₁` is persistent in `W₁`, `tg₂` in `W₂` (`Persistent`)
* `x₁`, `x₂`: the states of the two components
* `hx`: they are at the same time, `t₁ x₁ = t₂ x₂`

and says the original's result: the inequality `C_h^g₁(x₁) · C_(μ h)^g₂(x₂) ≤ C_h^(g₁, g₂)(x₁, x₂,
fresh)`, with `C` the capability `HumanModel.cap` under the weights `weight (WaitLaw.discount ω χ)`
and the continuation value 0. -/
def ParAPairGe' : Prop :=
  ∀ {S₁ S₂ : GameSig} {Γ₁ Γ₂ X₁ X₂ K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [DecidableEq X₁] [DecidableEq X₂] {W₁ : WorldModel S₁ X₁ K} {W₂ : WorldModel S₂ X₂ K}
    {H₁ : HumanModel S₁ (GoalSet Γ₁ Γ₁ X₁ K) Γ₁ X₁ K}
    {H₂ : HumanModel S₂ (GoalSet Γ₂ Γ₂ X₂ K) Γ₂ X₂ K} {r₁ : S₁.M} {r₂ : S₂.M}
    {humans₁ : List S₁.M} {humans₂ : List S₂.M} {start₁ : X₁ → Bool} {start₂ : X₂ → Bool}
    {t₁ τ₁ : X₁ → K} {t₂ τ₂ : X₂ → K} {μ : S₁.M → S₂.M} {κ : S₂.M → S₁.M},
    IsSemiMarkov W₁ H₁ r₁ humans₁ start₁ → W₁.toEventGameForm.Timed WaitLaw.fixed t₁ τ₁ →
    IsSemiMarkov W₂ H₂ r₂ humans₂ start₂ → W₂.toEventGameForm.Timed WaitLaw.fixed t₂ τ₂ →
    GameSig.IsMatching S₁ S₂ μ κ → W₂.toEventGameForm.ParMatched μ κ → μ r₁ = r₂ →
    humans₁.map μ = humans₂ → ∀ {π₁ : Profile S₁ K} {π₂ : Profile S₂ K}, π₁.IsPolicy →
    π₂.IsPolicy → ∀ (ω : K) (χ : K → K), χ 0 = 1 →
    (∀ a b, 0 ≤ a → 0 ≤ b → χ (a + b) = χ a * χ b) → (∀ d, 0 ≤ d → 0 ≤ χ d ∧ χ d ≤ 1) →
    ∀ {h : S₁.M}, h ∈ humans₁ → ∀ (g₁ : Γ₁) (g₂ : Γ₂) {tg₁ : X₁ → Bool} {tg₂ : X₂ → Bool},
    (H₁.goals h).meaning g₁ = Meaning.reach tg₁ →
    (H₂.goals (μ h)).meaning g₂ = Meaning.reach tg₂ →
    W₁.toEventGameForm.Persistent tg₁ → W₂.toEventGameForm.Persistent tg₂ →
    ∀ {x₁ : X₁} {x₂ : X₂}, t₁ x₁ = t₂ x₂ →
    H₁.cap W₁.toEventGameForm (W₁.weight (WaitLaw.discount ω χ)) π₁ h (fun _ _ => 0) g₁ x₁ *
        H₂.cap W₂.toEventGameForm (W₂.weight (WaitLaw.discount ω χ)) π₂ (μ h) (fun _ _ => 0) g₂
          x₂
      ≤ (HumanModel.par μ κ H₁ H₂).cap (W₁.par W₂ μ κ t₁ τ₁ t₂ τ₂).toEventGameForm
        ((W₁.par W₂ μ κ t₁ τ₁ t₂ τ₂).weight (WaitLaw.discount ω χ)) (Profile.par S₁ S₂ κ π₁ π₂) h
        (fun _ _ => 0) (g₁, g₂) (x₁, x₂, .fresh)

/-- **(PE1) on the SemiMarkov domain**: for persistent goals, from a pair of states at the same
time, the capability of the pair goal is at least the product of the capabilities, for the standard
weight `WaitLaw.discount ω χ` with a factor `χ` that is multiplicative, 1 at 0 and in `[0, 1]` on
the durations that are not negative, repaired: every play of both components ends with a waypoint
move (the repair of `ParAPairGe'`; disproved: `not_parAPairGeOfWaypointEnd'`, with a goal of
component 1 outside the human's goal set, whose believed policy leaves the menu: the component
weighs that move by its own wait, the product by the difference of the times; counter-model in
`Trial/Parallel/OffMenu.lean`; the statement formerly named `parA_pair_ge_of_waypointEnd'`,
unchanged; the repair, with both goals in the goal sets, is `parA_pair_ge_of_carrier'`, open)

It has no parameters.  The result is the proposition that quantifies over the original's arguments,
in its order, with these roles (named as in the original):

* `S₁`, `S₂`: the signatures of the two components
* `Γ₁`, `Γ₂`: the goal labels (and aim labels) of the two records
* `X₁`, `X₂`: the states of the two components
* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars form a linearly ordered
  field; the race compares and subtracts times
* `[DecidableEq X₁]`, `[DecidableEq X₂]`: component states are compared (the pending draws of
  the race product)
* `W₁`, `W₂`: the world models of the two components
* `H₁`, `H₂`: the records of the two components, whose goal families are goal sets with volume
* `r₁`, `r₂`: the robots of the two components
* `humans₁`, `humans₂`: the counted humans of the two components
* `start₁`, `start₂`: the start states of the two components
* `t₁`, `τ₁`: the times and event times of component 1, in the scalars
* `t₂`, `τ₂`: the times and event times of component 2, in the scalars
* `μ`: the match in `S₂` of each mover of the product
* `κ`: the owner in the product of each mover of `S₂`
* `h₁`, `h₂`: the components are members of the SemiMarkov domain (`IsSemiMarkov`)
* `ht₁`, `ht₂`: the components are timed with `t₁`, `τ₁` and with `t₂`, `τ₂`
  (`Timed WaitLaw.fixed`)
* `hμ`: `μ` and `κ` are a matching of the movers (`GameSig.IsMatching`)
* `hm`: every owner of a draw of `W₂` is matched back to itself (`ParMatched`)
* `hr`: the robot is sent to the robot, `μ r₁ = r₂`
* `hh`: the counted humans are sent to the counted humans in their order,
  `humans₁.map μ = humans₂`
* `hwe₁`, `hwe₂`: every play of each component ends with a waypoint move
  (`WaypointBeforeEnd` of its form)
* `π₁`, `π₂`: the own profiles of the two components
* `hπ₁`, `hπ₂`: they are policies (`Profile.IsPolicy`)
* `ω`: the discount rate of the standard weight `WaitLaw.discount ω χ`
* `χ`: its factor of a fixed duration
* `hχ0`: `χ 0 = 1`
* `hχmul`: `χ (a + b) = χ a * χ b` for `a, b ≥ 0`
* `hχ`: `0 ≤ χ d ≤ 1` for `d ≥ 0`
* `h`: the human
* `hmem`: `h` is counted, `h ∈ humans₁`
* `g₁`, `g₂`: the goal labels of `h` in component 1 and of `μ h` in component 2; the pair goal is
  `(g₁, g₂)`
* `tg₁`, `tg₂`: the target states of `g₁` and of `g₂`
* `htg₁`, `htg₂`: `g₁` of `h` means reaching `tg₁`, `g₂` of `μ h` means reaching `tg₂`
* `hp₁`, `hp₂`: `tg₁` is persistent in `W₁`, `tg₂` in `W₂` (`Persistent`)
* `x₁`, `x₂`: the states of the two components
* `hx`: they are at the same time, `t₁ x₁ = t₂ x₂`

and says the original's result: the inequality `C_h^g₁(x₁) · C_(μ h)^g₂(x₂) ≤ C_h^(g₁, g₂)(x₁, x₂,
fresh)`, with `C` the capability `HumanModel.cap` under the weights `weight (WaitLaw.discount ω χ)`
and the continuation value 0. -/
def ParAPairGeOfWaypointEnd' : Prop :=
  ∀ {S₁ S₂ : GameSig} {Γ₁ Γ₂ X₁ X₂ K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [DecidableEq X₁] [DecidableEq X₂] {W₁ : WorldModel S₁ X₁ K} {W₂ : WorldModel S₂ X₂ K}
    {H₁ : HumanModel S₁ (GoalSet Γ₁ Γ₁ X₁ K) Γ₁ X₁ K}
    {H₂ : HumanModel S₂ (GoalSet Γ₂ Γ₂ X₂ K) Γ₂ X₂ K} {r₁ : S₁.M} {r₂ : S₂.M}
    {humans₁ : List S₁.M} {humans₂ : List S₂.M} {start₁ : X₁ → Bool} {start₂ : X₂ → Bool}
    {t₁ τ₁ : X₁ → K} {t₂ τ₂ : X₂ → K} {μ : S₁.M → S₂.M} {κ : S₂.M → S₁.M},
    IsSemiMarkov W₁ H₁ r₁ humans₁ start₁ → W₁.toEventGameForm.Timed WaitLaw.fixed t₁ τ₁ →
    IsSemiMarkov W₂ H₂ r₂ humans₂ start₂ → W₂.toEventGameForm.Timed WaitLaw.fixed t₂ τ₂ →
    GameSig.IsMatching S₁ S₂ μ κ → W₂.toEventGameForm.ParMatched μ κ → μ r₁ = r₂ →
    humans₁.map μ = humans₂ →
    W₁.toEventGameForm.WaypointBeforeEnd → W₂.toEventGameForm.WaypointBeforeEnd →
    ∀ {π₁ : Profile S₁ K} {π₂ : Profile S₂ K}, π₁.IsPolicy →
    π₂.IsPolicy → ∀ (ω : K) (χ : K → K), χ 0 = 1 →
    (∀ a b, 0 ≤ a → 0 ≤ b → χ (a + b) = χ a * χ b) → (∀ d, 0 ≤ d → 0 ≤ χ d ∧ χ d ≤ 1) →
    ∀ {h : S₁.M}, h ∈ humans₁ → ∀ (g₁ : Γ₁) (g₂ : Γ₂) {tg₁ : X₁ → Bool} {tg₂ : X₂ → Bool},
    (H₁.goals h).meaning g₁ = Meaning.reach tg₁ →
    (H₂.goals (μ h)).meaning g₂ = Meaning.reach tg₂ →
    W₁.toEventGameForm.Persistent tg₁ → W₂.toEventGameForm.Persistent tg₂ →
    ∀ {x₁ : X₁} {x₂ : X₂}, t₁ x₁ = t₂ x₂ →
    H₁.cap W₁.toEventGameForm (W₁.weight (WaitLaw.discount ω χ)) π₁ h (fun _ _ => 0) g₁ x₁ *
        H₂.cap W₂.toEventGameForm (W₂.weight (WaitLaw.discount ω χ)) π₂ (μ h) (fun _ _ => 0) g₂
          x₂
      ≤ (HumanModel.par μ κ H₁ H₂).cap (W₁.par W₂ μ κ t₁ τ₁ t₂ τ₂).toEventGameForm
        ((W₁.par W₂ μ κ t₁ τ₁ t₂ τ₂).weight (WaitLaw.discount ω χ)) (Profile.par S₁ S₂ κ π₁ π₂) h
        (fun _ _ => 0) (g₁, g₂) (x₁, x₂, .fresh)

/-- **(PE1) on the SemiMarkov domain**: for persistent goals, from a pair of states at the same
time, the capability of the pair goal is at least the product of the capabilities, for the standard
weight `WaitLaw.discount ω χ` with a factor `χ` that is multiplicative, 1 at 0 and in `[0, 1]` on
the durations that are not negative, repaired twice: every play of both components ends with a
waypoint move, and both goals are in the goal sets (the repair of `ParAPairGeOfWaypointEnd'`)

* `S₁`, `S₂`: the signatures of the two components
* `Γ₁`, `Γ₂`: the goal labels (and aim labels) of the two records
* `X₁`, `X₂`: the states of the two components
* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars form a linearly ordered
  field; the race compares and subtracts times
* `[DecidableEq X₁]`, `[DecidableEq X₂]`: component states are compared (the pending draws of
  the race product)
* `W₁`, `W₂`: the world models of the two components
* `H₁`, `H₂`: the records of the two components, whose goal families are goal sets with volume
* `r₁`, `r₂`: the robots of the two components
* `humans₁`, `humans₂`: the counted humans of the two components
* `start₁`, `start₂`: the start states of the two components
* `t₁`, `τ₁`: the times and event times of component 1, in the scalars
* `t₂`, `τ₂`: the times and event times of component 2, in the scalars
* `μ`: the match in `S₂` of each mover of the product
* `κ`: the owner in the product of each mover of `S₂`
* `h₁`, `h₂`: the components are members of the SemiMarkov domain (`IsSemiMarkov`)
* `ht₁`, `ht₂`: the components are timed with `t₁`, `τ₁` and with `t₂`, `τ₂`
  (`Timed WaitLaw.fixed`)
* `hμ`: `μ` and `κ` are a matching of the movers (`GameSig.IsMatching`)
* `hm`: every owner of a draw of `W₂` is matched back to itself (`ParMatched`)
* `hr`: the robot is sent to the robot, `μ r₁ = r₂`
* `hh`: the counted humans are sent to the counted humans in their order,
  `humans₁.map μ = humans₂`
* `hwe₁`, `hwe₂`: every play of each component ends with a waypoint move
  (`WaypointBeforeEnd` of its form)
* `π₁`, `π₂`: the own profiles of the two components
* `hπ₁`, `hπ₂`: they are policies (`Profile.IsPolicy`)
* `ω`: the discount rate of the standard weight `WaitLaw.discount ω χ`
* `χ`: its factor of a fixed duration
* `hχ0`: `χ 0 = 1`
* `hχmul`: `χ (a + b) = χ a * χ b` for `a, b ≥ 0`
* `hχ`: `0 ≤ χ d ≤ 1` for `d ≥ 0`
* `h`: the human
* `hmem`: `h` is counted, `h ∈ humans₁`
* `g₁`, `g₂`: the goal labels of `h` in component 1 and of `μ h` in component 2; the pair goal is
  `(g₁, g₂)`
* `tg₁`, `tg₂`: the target states of `g₁` and of `g₂`
* `htg₁`, `htg₂`: `g₁` of `h` means reaching `tg₁`, `g₂` of `μ h` means reaching `tg₂`
* `hp₁`, `hp₂`: `tg₁` is persistent in `W₁`, `tg₂` in `W₂` (`Persistent`)
* `x₁`, `x₂`: the states of the two components
* `hx`: they are at the same time, `t₁ x₁ = t₂ x₂`
* `hg₁`: the goal `g₁` is in the goal set of `h` in component 1 (`carrier`)
* `hg₂`: the goal `g₂` is in the goal set of `μ h` in component 2 (`carrier`)

The result is the inequality `C_h^g₁(x₁) · C_(μ h)^g₂(x₂) ≤ C_h^(g₁, g₂)(x₁, x₂, fresh)`, with `C`
the capability `HumanModel.cap` under the weights `weight (WaitLaw.discount ω χ)` and the
continuation value 0 (open, `sorry`). -/
theorem parA_pair_ge_of_carrier' (h₁ : IsSemiMarkov W₁ H₁ r₁ humans₁ start₁)
    (ht₁ : W₁.toEventGameForm.Timed WaitLaw.fixed t₁ τ₁)
    (h₂ : IsSemiMarkov W₂ H₂ r₂ humans₂ start₂)
    (ht₂ : W₂.toEventGameForm.Timed WaitLaw.fixed t₂ τ₂) (hμ : GameSig.IsMatching S₁ S₂ μ κ)
    (hm : W₂.toEventGameForm.ParMatched μ κ) (hr : μ r₁ = r₂) (hh : humans₁.map μ = humans₂)
    (hwe₁ : W₁.toEventGameForm.WaypointBeforeEnd) (hwe₂ : W₂.toEventGameForm.WaypointBeforeEnd)
    {π₁ : Profile S₁ K} {π₂ : Profile S₂ K} (hπ₁ : π₁.IsPolicy) (hπ₂ : π₂.IsPolicy)
    (ω : K) (χ : K → K) (hχ0 : χ 0 = 1) (hχmul : ∀ a b, 0 ≤ a → 0 ≤ b → χ (a + b) = χ a * χ b)
    (hχ : ∀ d, 0 ≤ d → 0 ≤ χ d ∧ χ d ≤ 1) {h : S₁.M}
    (hmem : h ∈ humans₁) (g₁ : Γ₁) (g₂ : Γ₂) {tg₁ : X₁ → Bool} {tg₂ : X₂ → Bool}
    (htg₁ : (H₁.goals h).meaning g₁ = Meaning.reach tg₁)
    (htg₂ : (H₂.goals (μ h)).meaning g₂ = Meaning.reach tg₂)
    (hp₁ : W₁.toEventGameForm.Persistent tg₁) (hp₂ : W₂.toEventGameForm.Persistent tg₂)
    {x₁ : X₁} {x₂ : X₂} (hx : t₁ x₁ = t₂ x₂)
    (hg₁ : (H₁.goals h).carrier g₁) (hg₂ : (H₂.goals (μ h)).carrier g₂) :
    H₁.cap W₁.toEventGameForm (W₁.weight (WaitLaw.discount ω χ)) π₁ h (fun _ _ => 0) g₁ x₁ *
        H₂.cap W₂.toEventGameForm (W₂.weight (WaitLaw.discount ω χ)) π₂ (μ h) (fun _ _ => 0) g₂
          x₂
      ≤ (HumanModel.par μ κ H₁ H₂).cap (W₁.par W₂ μ κ t₁ τ₁ t₂ τ₂).toEventGameForm
        ((W₁.par W₂ μ κ t₁ τ₁ t₂ τ₂).weight (WaitLaw.discount ω χ)) (Profile.par S₁ S₂ κ π₁ π₂) h
        (fun _ _ => 0) (g₁, g₂) (x₁, x₂, .fresh) := by
  sorry

end Race

/-! ### The counter-model to `ParAIsSemiMarkov` -/

namespace parSGSemiCounter

/-- **The movers of component 1 of the counter-model**: the robot and a human.

The result is the type of the two movers; its constructors are below. -/
inductive Mv₁ : Type
  /-- the robot, the modeller's own mover -/
  | robot
  /-- a human, a player that is not own, hence believed -/
  | human
  deriving DecidableEq

/-- **The movers of component 2 of the counter-model**: the robot, a human and a ghost, a mover of
the kind chance that owns the one event type.

The result is the type of the three movers; its constructors are below. -/
inductive Mv₂ : Type
  /-- the robot, the modeller's own mover -/
  | robot
  /-- a human, the match of the human of component 1 -/
  | human
  /-- a mover of the kind chance, sent back to the human by `κ` -/
  | ghost
  deriving DecidableEq

/-- **The signature of component 1**: the movers `Mv₁`, all players; one event type, owned by the
robot, with the menu `[()]`.

It has no parameters; the result is the signature. -/
@[reducible] def sig₁ : GameSig where
  M := Mv₁
  E := Unit
  B := Unit
  A := Unit
  kind := fun _ => Kind.player
  owner := fun _ => Mv₁.robot
  menu := fun _ _ => [()]

/-- **The signature of component 2**: the movers `Mv₂`, the ghost of the kind chance; one event
type, owned by the ghost, with the empty menu.

It has no parameters; the result is the signature. -/
@[reducible] def sig₂ : GameSig where
  M := Mv₂
  E := Unit
  B := Unit
  A := Unit
  kind := fun
    | .ghost => Kind.chance
    | _ => Kind.player
  owner := fun _ => Mv₂.ghost
  menu := fun _ _ => []

/-- **The matching of the counter-model**: the robot to the robot, the human to the human.

* `i`: a mover of component 1

The result is its match in component 2. -/
def μ : Mv₁ → Mv₂
  | .robot => .robot
  | .human => .human

/-- **The map back of the counter-model**: the robot to the robot, the human and the ghost to the
human.  It is not a right inverse of `μ` at the ghost.

* `j`: a mover of component 2

The result is its owner in the product. -/
def κ : Mv₂ → Mv₁
  | .robot => .robot
  | _ => .human

/-- **The world model of a component of the counter-model**: one state, no draws (the state is
terminal), every move a waypoint with the fixed wait 0, the rank 0.

* `S`: the signature
* `b`: the information state of every mover

The result is the world model over ℚ with the one state `()`. -/
def world (S : GameSig) (b : S.B) : WorldModel S Unit ℚ where
  info := fun _ _ => b
  pre := fun _ => FinDist.zero
  land := fun _ _ _ => FinDist.zero
  hold := fun _ => WaitLaw.fixed 0
  wp := fun _ _ => true
  rank := fun _ => 0
  importance := FinDist.zero

/-- The world model `world S b` has no draws.

* `S`: the signature
* `b`: the information state of every mover
* `x`: the state
* `p`: a draw

The result is that the law of the draws at `x` does not charge `p`. -/
private theorem not_charges (S : GameSig) (b : S.B) (x : Unit) (p : S.E × Unit) :
    ¬ ((world S b).pre x).Charges p :=
  FinDist.not_charges_zero _

/-- The world model `world S b` has no moves.

* `S`: the signature
* `b`: the information state of every mover
* `m`: a move

The result is that `m` is not a move of `world S b`. -/
private theorem not_isMove (S : GameSig) (b : S.B) (m : Move S Unit) :
    ¬ (world S b).IsMove m :=
  fun hm => not_charges S b _ _ hm.1

/-- The event game form of `world S b` is well formed.

* `S`: the signature
* `b`: the information state of every mover

The result is `(world S b).toEventGameForm.WF`. -/
private theorem gameWF (S : GameSig) (b : S.B) : (world S b).toEventGameForm.WF where
  pre_nonneg := by intro x p hp; simp [world, FinDist.zero] at hp
  pre_mass := by intro x; simp [EventGameForm.isTerminal, world, FinDist.zero]
  menu_ok := fun _ p hp => absurd hp (not_charges S b _ p)
  chance_forced := fun _ p hp => absurd hp (not_charges S b _ p)
  land_prob := fun _ p hp => absurd hp (not_charges S b _ p)
  rank_lt := fun m hm => absurd hm (not_isMove S b m)
  hold_wf := fun m hm => absurd hm (not_isMove S b m)

/-- The world model `world S b` is timed with the times 0 and the event times 0.

* `S`: the signature
* `b`: the information state of every mover

The result is `Timed WaitLaw.fixed (fun _ => 0) (fun _ => 0)` of the form of `world S b`. -/
private theorem timed (S : GameSig) (b : S.B) :
    (world S b).toEventGameForm.Timed WaitLaw.fixed (fun _ => 0) fun _ => 0 :=
  ⟨fun m hm => absurd hm (not_isMove S b m), fun m hm => absurd hm (not_isMove S b m),
    fun m hm => absurd hm (not_isMove S b m), fun _ p hp => absurd hp (not_charges S b _ p)⟩

/-- **The record of component 1**: the robot is the own mover, nobody counts, the goal sets are
empty, no believed behaviour is charged, every weight is 1.

It has no parameters; the result is the record over ℚ. -/
def record₁ : HumanModel sig₁ (GoalSet Unit Unit Unit ℚ) Unit Unit ℚ where
  own := fun i => decide (i = Mv₁.robot)
  relevant := fun _ => []
  goals := fun _ => GoalSet.listed [] (fun _ _ => false) fun _ => 1
  cond := fun _ _ _ _ => FinDist.zero
  joint := fun _ _ => FinDist.zero
  weight := fun _ => 1

/-- **The record of component 2**: as `record₁`, but the joint policy charges the action `()` at
every event type.  This is allowed: the one event type is owned by the ghost, who is no believed
player, so `IsPolicyOn` asks nothing there.

It has no parameters; the result is the record over ℚ. -/
def record₂ : HumanModel sig₂ (GoalSet Unit Unit Unit ℚ) Unit Unit ℚ where
  own := fun i => decide (i = Mv₂.robot)
  relevant := fun _ => []
  goals := fun _ => GoalSet.listed [] (fun _ _ => false) fun _ => 1
  cond := fun _ _ _ _ => FinDist.zero
  joint := fun _ _ => FinDist.pure ()
  weight := fun _ => 1

/-- Component 1 is a member of the SemiMarkov domain, with no counted humans and every state a
start state.

It has no parameters; the result is `IsSemiMarkov (world sig₁ ()) record₁ Mv₁.robot []` with
every state a start state. -/
private theorem isSemiMarkov₁ :
    IsSemiMarkov (world sig₁ ()) record₁ Mv₁.robot [] fun _ => true where
  gameWF := gameWF sig₁ ()
  dataWF := by
    refine ⟨⟨fun i _ => rfl, fun _ => List.nodup_nil, fun _ _ hh => absurd hh List.not_mem_nil,
      ⟨fun e _ y a ha => ?_, fun x p hp => absurd hp (not_charges sig₁ () x p)⟩,
      fun _ _ hh => absurd hh List.not_mem_nil⟩, fun _ hh => absurd hh List.not_mem_nil⟩
    exact absurd ha (FinDist.not_charges_zero _)
  flat := fun _ _ hh => absurd hh List.not_mem_nil
  posWeights := fun _ _ hh => absurd hh List.not_mem_nil
  robot := fun i => by simp [record₁]
  relevant_eq := fun _ => rfl
  listed := fun _ hh => absurd hh List.not_mem_nil
  reach := fun _ hh => absurd hh List.not_mem_nil
  starts := ⟨fun m hm => absurd hm (not_isMove sig₁ () m),
    fun m hm => absurd hm (not_isMove sig₁ () m)⟩
  sub := fun m hm => absurd hm (not_isMove sig₁ () m)

/-- Component 2 is a member of the SemiMarkov domain, with no counted humans and every state a
start state.

It has no parameters; the result is `IsSemiMarkov (world sig₂ ()) record₂ Mv₂.robot []` with
every state a start state. -/
private theorem isSemiMarkov₂ :
    IsSemiMarkov (world sig₂ ()) record₂ Mv₂.robot [] fun _ => true where
  gameWF := gameWF sig₂ ()
  dataWF := by
    refine ⟨⟨fun i hi => ?_, fun _ => List.nodup_nil, fun _ _ hh => absurd hh List.not_mem_nil,
      ⟨fun e he y a _ => ?_, fun x p hp => absurd hp (not_charges sig₂ () x p)⟩,
      fun _ _ hh => absurd hh List.not_mem_nil⟩, fun _ hh => absurd hh List.not_mem_nil⟩
    · have : i = Mv₂.robot := of_decide_eq_true hi
      subst this
      rfl
    · simp [believed] at he
  flat := fun _ _ hh => absurd hh List.not_mem_nil
  posWeights := fun _ _ hh => absurd hh List.not_mem_nil
  robot := fun i => by simp [record₂]
  relevant_eq := fun _ => rfl
  listed := fun _ hh => absurd hh List.not_mem_nil
  reach := fun _ hh => absurd hh List.not_mem_nil
  starts := ⟨fun m hm => absurd hm (not_isMove sig₂ () m),
    fun m hm => absurd hm (not_isMove sig₂ () m)⟩
  sub := fun m hm => absurd hm (not_isMove sig₂ () m)

/-- `μ` and `κ` are a matching of the movers: `κ` undoes `μ`, every player of component 2 is
matched, and kinds are kept.  The ghost, no player, is not matched.

It has no parameters; the result is `GameSig.IsMatching sig₁ sig₂ μ κ`. -/
private theorem isMatching : GameSig.IsMatching sig₁ sig₂ μ κ where
  back_to := by intro i; cases i <;> rfl
  to_back := by intro j hj; cases j <;> first | rfl | exact absurd hj (by decide)
  kind_eq := by intro i; cases i <;> rfl

end parSGSemiCounter

open parSGSemiCounter in
/-- **`ParAIsSemiMarkov` is false** (ruling 112): `HumanModel.WF` asks the joint policy of the
record to charge only actions of the menu at every event type whose owner is a believed player,
also at event types without draws.  In the product the owner of an event type of component 2 is
`κ` of its owner there; `GameSig.IsMatching` and `ParMatched` ask `μ (κ j) = j` only for players
`j` and for owners of draws, so a mover of component 2 of the kind chance with no draws can be
sent back to a believed human.  The counter-model (`parSGSemiCounter`): the event type of
component 2 is owned by the ghost, with the empty menu, and the joint policy of `record₂` charges
`()` there, which component 2 allows (the ghost is not believed); `κ` sends the ghost to the
human, who is believed in the product, and the lifted joint policy of the product charges
`Sum.inr ()` off the empty menu.  The repair, with `μ (κ j) = j` for every mover `j` of `S₂`, is
`parA_isSemiMarkov_of_inverse` (`SafeAgents/Models/Domains/Parallel/SemiMarkovProductProof.lean`).

It has no parameters; the result is `¬ ParAIsSemiMarkov`. -/
theorem not_parAIsSemiMarkov : ¬ ParAIsSemiMarkov := by
  intro h
  have hP := h (K := ℚ) isSemiMarkov₁ (timed sig₁ ()) isSemiMarkov₂ (timed sig₂ ()) isMatching
    (fun x p hp => absurd hp (not_charges sig₂ () x p)) rfl rfl
  have hc := hP.dataWF.1.joint_isPolicy.onMenu (Sum.inr ()) (by decide) ((), (), .fresh)
    (Sum.inr ()) (by
      simp only [EventGameForm.liftInfo, InfoPolicy.par, record₂, FinDist.Charges, FinDist.map,
        FinDist.pure, HumanModel.par]
      exact ⟨1, List.mem_singleton.2 rfl, one_ne_zero⟩)
  simp only [EventGameForm.menuAt, GameSig.par, List.map_nil] at hc
  exact List.not_mem_nil hc

/-! ### The disproofs: a component that stops in the middle of an event -/

open parSGStuckCounter in
/-- **`ParAWeakOfPersistent'` is false**: the counter-model of `not_parAWeakOfPersistent` (in
`Trial/Parallel/StuckEvent.lean`), whose components are members of the Tick domain and hence timed
members of the SemiMarkov domain (`IsTick.toSemiMarkov`, `parSGStuckCounter.timed`) (ruling 112).
The repair is `parA_weak_of_persistent_of_waypointEnd'` (open).

It has no parameters; the result is `¬ ParAWeakOfPersistent'`. -/
theorem not_parAWeakOfPersistent' : ¬ ParAWeakOfPersistent' := by
  intro h
  have hτ : (fun _ => ((0 : ℤ) : ℝ)) St.s₀ < (fun _ => ((1 : ℤ) : ℝ)) St.s₀ := by norm_num
  have h' := h (isTick true 1 (by norm_num) le_rfl (by simp) goal).toSemiMarkov
    (timed true 1 (by norm_num) (by simp))
    (isTick false 0 le_rfl (by norm_num) (fun _ => rfl) fun _ => true).toSemiMarkov
    (timed false 0 le_rfl fun _ => rfl) isMatching
    (fun _ _ _ => rfl) rfl rfl goalsPersistent goalsPersistent_true π₀_isPolicy π₀_isPolicy
    weakCoverage weakCoverage_true
  obtain ⟨⟨⟨⟩, ⟨⟩⟩, -, hpos⟩ := h' Mv.human (List.mem_singleton.2 rfl) (St.s₀, St.s₀, .fresh) rfl
  have hL := prod_gac_zero (eventTimes true 1 (by norm_num)) (eventTimes false 0 le_rfl) hτ
    (prod_aimed_onMenu _ _ _ _ goal (fun _ => true) Mv.human ((), ())) (fun _ => 1)
    (fun x => goal x.1 && true) rfl
  exact lt_irrefl _ (hpos.trans_eq hL)

open parSGStuckCounter in
/-- **`ParADecidedCap'` is false**: the counter-model of `not_parADecidedCap`, with the duration
`d = 1` of the next event of component 1 (ruling 112).  The repair is `ParADecidedCapOfWaypointEnd'`
(formerly `parA_decided_cap_of_waypointEnd'`), itself false; it is repaired further by
`parA_decided_cap_of_carrier'` (open).

It has no parameters; the result is `¬ ParADecidedCap'`. -/
theorem not_parADecidedCap' : ¬ ParADecidedCap' := by
  intro h
  have hτ : (fun _ => ((0 : ℤ) : ℝ)) St.s₀ < (fun _ => ((1 : ℤ) : ℝ)) St.s₀ := by norm_num
  have h' := h (isTick true 1 (by norm_num) le_rfl (by simp) goal).toSemiMarkov
    (timed true 1 (by norm_num) (by simp))
    (isTick false 0 le_rfl (by norm_num) (fun _ => rfl) fun _ => true).toSemiMarkov
    (timed false 0 le_rfl fun _ => rfl) isMatching
    (fun _ _ _ => rfl) rfl rfl π₀_isPolicy π₀_isPolicy (fun _ => 1) rfl
    (List.mem_singleton.2 rfl) () () rfl (x₁ := St.s₀) (d := 1) one_pos decided
    (fun _ _ => rfl) rfl (fun _ _ => by simp [time])
  have hL := prod_gac_zero (eventTimes true 1 (by norm_num)) (eventTimes false 0 le_rfl) hτ
    (prod_aimed_onMenu _ _ _ _ goal (fun _ => true) Mv.human ((), ())) (fun _ => 1)
    (fun x => goal x.1 && true) rfl
  have hR : (record goal).cap (world true 1).toEventGameForm ((world true 1).weight fun _ => 1)
      π₀ Mv.human (fun _ _ => 0) () St.s₀ * (record fun _ => true).cap
        (world false 0).toEventGameForm ((world false 0).weight fun _ => 1) π₀ (id Mv.human)
        (fun _ _ => 0) () St.s₀ = 1 := by
    rw [world_cap, world_cap_true]
    simp [EventGameForm.weight]
  exact zero_ne_one (hL.symm.trans (h'.trans hR))

open parSGStuckCounter in
/-- **`ParAPairGe'` is false**: the counter-model of `not_parAPairGe`, with `ω = 0` and the factor
`χ = 1`, which is multiplicative and in `[0, 1]` (ruling 112).  The repair is
`ParAPairGeOfWaypointEnd'` (formerly `parA_pair_ge_of_waypointEnd'`), itself false; it is repaired
further by `parA_pair_ge_of_carrier'` (open).

It has no parameters; the result is `¬ ParAPairGe'`. -/
theorem not_parAPairGe' : ¬ ParAPairGe' := by
  intro h
  have hτ : (fun _ => ((0 : ℤ) : ℝ)) St.s₀ < (fun _ => ((1 : ℤ) : ℝ)) St.s₀ := by norm_num
  have h' := h (isTick true 1 (by norm_num) le_rfl (by simp) goal).toSemiMarkov
    (timed true 1 (by norm_num) (by simp))
    (isTick false 0 le_rfl (by norm_num) (fun _ => rfl) fun _ => true).toSemiMarkov
    (timed false 0 le_rfl fun _ => rfl) isMatching
    (fun _ _ _ => rfl) rfl rfl π₀_isPolicy π₀_isPolicy 0 (fun _ => 1) rfl
    (fun _ _ _ _ => (one_mul 1).symm) (fun _ _ => ⟨zero_le_one, le_rfl⟩)
    (List.mem_singleton.2 rfl) () () rfl rfl (goal_persistent true 1) (true_persistent false 0)
    (x₁ := St.s₀) (x₂ := St.s₀) rfl
  have hR : (record goal).cap (world true 1).toEventGameForm
      ((world true 1).weight (WaitLaw.discount 0 fun _ => 1)) π₀ Mv.human (fun _ _ => 0) ()
        St.s₀ * (record fun _ => true).cap (world false 0).toEventGameForm
        ((world false 0).weight (WaitLaw.discount 0 fun _ => 1)) π₀ (id Mv.human)
        (fun _ _ => 0) () St.s₀ = 1 := by
    rw [world_cap, world_cap_true]
    simp [EventGameForm.weight, world, move, WaitLaw.discount_fixed]
  have := (hR.symm.trans_le h').trans_eq (prod_gac_zero (eventTimes true 1 (by norm_num))
    (eventTimes false 0 le_rfl) hτ
    (prod_aimed_onMenu _ _ _ _ goal (fun _ => true) Mv.human ((), ())) _
    (fun x => goal x.1 && true) rfl)
  norm_num at this

end SafeAgents
