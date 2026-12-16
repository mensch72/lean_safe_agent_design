import Trial.Parallel.TickProduct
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

* Stated, without proof (`sorry`): `parA_isSemiMarkov` (the clauses, with the start states
  `parStart`), `parA_timed` (the product is timed with `parTime` and `parEventTime`),
  `parA_weak_of_persistent'` (weak coverage at `parFreshStart` under goal persistence),
  `parA_static_cap'` (a component without events, every weight), `parA_decided_cap'` ((PE2), with
  the next event of component 1 of a positive duration `d`), `parA_pair_ge'` ((PE1), for the
  standard weight `WaitLaw.discount ω χ` with a multiplicative `χ` in `[0, 1]`),
  `syncProd_isSemiMarkov` (the synchronous product, with the first component's waits).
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

/-- **the race product does not lead out of the SemiMarkov domain**, for timed members, along a
matching that sends the robot to the robot and the counted humans to the counted humans in their
order, with the start states `parStart`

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

The result is `IsSemiMarkov` of the product world model `W₁.par W₂ μ κ t₁ τ₁ t₂ τ₂` and record
`HumanModel.par μ κ H₁ H₂`, with robot `r₁`, counted humans `humans₁` and start states `parStart`
(open, `sorry`). -/
theorem parA_isSemiMarkov (h₁ : IsSemiMarkov W₁ H₁ r₁ humans₁ start₁)
    (ht₁ : W₁.toEventGameForm.Timed WaitLaw.fixed t₁ τ₁)
    (h₂ : IsSemiMarkov W₂ H₂ r₂ humans₂ start₂)
    (ht₂ : W₂.toEventGameForm.Timed WaitLaw.fixed t₂ τ₂) (hμ : GameSig.IsMatching S₁ S₂ μ κ)
    (hm : W₂.toEventGameForm.ParMatched μ κ) (hr : μ r₁ = r₂) (hh : humans₁.map μ = humans₂) :
    IsSemiMarkov (W₁.par W₂ μ κ t₁ τ₁ t₂ τ₂) (HumanModel.par μ κ H₁ H₂) r₁ humans₁ parStart := by
  sorry

/-- **the race product of timed members is timed**, with the later of the two times and the
winner's event time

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

The result is `Timed WaitLaw.fixed (parTime t₁ t₂) (parEventTime t₁ τ₁ t₂ τ₂)` for the form of
`W₁.par W₂ μ κ t₁ τ₁ t₂ τ₂` (open, `sorry`). -/
theorem parA_timed (h₁ : IsSemiMarkov W₁ H₁ r₁ humans₁ start₁)
    (ht₁ : W₁.toEventGameForm.Timed WaitLaw.fixed t₁ τ₁)
    (h₂ : IsSemiMarkov W₂ H₂ r₂ humans₂ start₂)
    (ht₂ : W₂.toEventGameForm.Timed WaitLaw.fixed t₂ τ₂) (hμ : GameSig.IsMatching S₁ S₂ μ κ)
    (hm : W₂.toEventGameForm.ParMatched μ κ) :
    (W₁.par W₂ μ κ t₁ τ₁ t₂ τ₂).toEventGameForm.Timed WaitLaw.fixed (parTime t₁ t₂)
      (parEventTime t₁ τ₁ t₂ τ₂) := by
  sorry

/-- **weak coverage of the product under goal persistence**, at the start states with no pending
draw and both components at start states, as `parA_weak_of_persistent`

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

The result is `WeakCoverage` of the product `W₁.par W₂ μ κ t₁ τ₁ t₂ τ₂`, the record
`HumanModel.par μ κ H₁ H₂` and the profile `Profile.par S₁ S₂ κ π₁ π₂` for `humans₁` at the start
states `parFreshStart start₁ start₂` (open, `sorry`). -/
theorem parA_weak_of_persistent' (h₁ : IsSemiMarkov W₁ H₁ r₁ humans₁ start₁)
    (ht₁ : W₁.toEventGameForm.Timed WaitLaw.fixed t₁ τ₁)
    (h₂ : IsSemiMarkov W₂ H₂ r₂ humans₂ start₂)
    (ht₂ : W₂.toEventGameForm.Timed WaitLaw.fixed t₂ τ₂) (hμ : GameSig.IsMatching S₁ S₂ μ κ)
    (hm : W₂.toEventGameForm.ParMatched μ κ) (hr : μ r₁ = r₂) (hh : humans₁.map μ = humans₂)
    (hp₁ : GoalsPersistent W₁ H₁ humans₁) (hp₂ : GoalsPersistent W₂ H₂ humans₂)
    {π₁ : Profile S₁ K} {π₂ : Profile S₂ K} (hπ₁ : π₁.IsPolicy) (hπ₂ : π₂.IsPolicy)
    (hw₁ : WeakCoverage W₁ H₁ π₁ humans₁ start₁) (hw₂ : WeakCoverage W₂ H₂ π₂ humans₂ start₂) :
    WeakCoverage (W₁.par W₂ μ κ t₁ τ₁ t₂ τ₂) (HumanModel.par μ κ H₁ H₂)
      (Profile.par S₁ S₂ κ π₁ π₂) humans₁ (parFreshStart start₁ start₂) := by
  sorry

/-- **a component without events**, as `parA_static_cap`, for every weight of the laws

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

The result is the equation `C_h^(g₁, g₂)(x₁, x₂, fresh) = C_h^g₁(x₁) · [tg₂ x₂]`, with `C` the
capability `HumanModel.cap` under the weights `weight δ` of the moves and the continuation value 0
(open, `sorry`). -/
theorem parA_static_cap' (h₁ : IsSemiMarkov W₁ H₁ r₁ humans₁ start₁)
    (ht₁ : W₁.toEventGameForm.Timed WaitLaw.fixed t₁ τ₁)
    (h₂ : IsSemiMarkov W₂ H₂ r₂ humans₂ start₂)
    (ht₂ : W₂.toEventGameForm.Timed WaitLaw.fixed t₂ τ₂) (hμ : GameSig.IsMatching S₁ S₂ μ κ)
    (hm : W₂.toEventGameForm.ParMatched μ κ) (hr : μ r₁ = r₂) (hh : humans₁.map μ = humans₂)
    {π₁ : Profile S₁ K} {π₂ : Profile S₂ K} (hπ₁ : π₁.IsPolicy) (hπ₂ : π₂.IsPolicy)
    (δ : WaitLaw K → K) {h : S₁.M} (hmem : h ∈ humans₁) (g₁ : Γ₁) (g₂ : Γ₂) {tg₂ : X₂ → Bool}
    (htg : (H₂.goals (μ h)).meaning g₂ = Meaning.reach tg₂) (x₁ : X₁) {x₂ : X₂}
    (hx₂ : W₂.isTerminal x₂ = true) (ht : t₂ x₂ ≤ t₁ x₁) :
    (HumanModel.par μ κ H₁ H₂).cap (W₁.par W₂ μ κ t₁ τ₁ t₂ τ₂).toEventGameForm
        ((W₁.par W₂ μ κ t₁ τ₁ t₂ τ₂).weight δ) (Profile.par S₁ S₂ κ π₁ π₂) h (fun _ _ => 0)
        (g₁, g₂) (x₁, x₂, .fresh)
      = H₁.cap W₁.toEventGameForm (W₁.weight δ) π₁ h (fun _ _ => 0) g₁ x₁ *
        (if tg₂ x₂ then 1 else 0) := by
  sorry

/-- **(PE2) on the SemiMarkov domain**: if component 2 is decided at once at `r` and the next
event of component 1 has a positive duration `d`, at the same time, the capabilities multiply,
for every weight that gives the duration 0 the factor 1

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

The result is the equation `C_h^(g₁, g₂)(x₁, r, fresh) = C_h^g₁(x₁) · C_(μ h)^g₂(r)`, with `C` the
capability `HumanModel.cap` under the weights `weight δ` of the moves and the continuation value 0
(open, `sorry`). -/
theorem parA_decided_cap' (h₁ : IsSemiMarkov W₁ H₁ r₁ humans₁ start₁)
    (ht₁ : W₁.toEventGameForm.Timed WaitLaw.fixed t₁ τ₁)
    (h₂ : IsSemiMarkov W₂ H₂ r₂ humans₂ start₂)
    (ht₂ : W₂.toEventGameForm.Timed WaitLaw.fixed t₂ τ₂) (hμ : GameSig.IsMatching S₁ S₂ μ κ)
    (hm : W₂.toEventGameForm.ParMatched μ κ) (hr : μ r₁ = r₂) (hh : humans₁.map μ = humans₂)
    {π₁ : Profile S₁ K} {π₂ : Profile S₂ K} (hπ₁ : π₁.IsPolicy) (hπ₂ : π₂.IsPolicy)
    (δ : WaitLaw K → K) (hδ0 : δ (WaitLaw.fixed 0) = 1) {h : S₁.M} (hmem : h ∈ humans₁)
    (g₁ : Γ₁) (g₂ : Γ₂) {tg₂ : X₂ → Bool}
    (htg : (H₂.goals (μ h)).meaning g₂ = Meaning.reach tg₂) {x₁ : X₁} {r : X₂} {d : K}
    (hd : 0 < d) (hr₂ : W₂.toEventGameForm.DecidedAtOnce (fun x => decide (x = r)) tg₂ r)
    (hr0 : ∀ p, (W₂.pre r).Charges p → τ₂ p.2 = t₂ r) (hx : t₁ x₁ = t₂ r)
    (hx₁ : ∀ p, (W₁.pre x₁).Charges p → τ₁ p.2 = t₁ x₁ + d) :
    (HumanModel.par μ κ H₁ H₂).cap (W₁.par W₂ μ κ t₁ τ₁ t₂ τ₂).toEventGameForm
        ((W₁.par W₂ μ κ t₁ τ₁ t₂ τ₂).weight δ) (Profile.par S₁ S₂ κ π₁ π₂) h (fun _ _ => 0)
        (g₁, g₂) (x₁, r, .fresh)
      = H₁.cap W₁.toEventGameForm (W₁.weight δ) π₁ h (fun _ _ => 0) g₁ x₁ *
        H₂.cap W₂.toEventGameForm (W₂.weight δ) π₂ (μ h) (fun _ _ => 0) g₂ r := by
  sorry

/-- **(PE1) on the SemiMarkov domain**: for persistent goals, from a pair of states at the same
time, the capability of the pair goal is at least the product of the capabilities, for the
standard weight `WaitLaw.discount ω χ` with a factor `χ` that is multiplicative, 1 at 0 and in
`[0, 1]` on the durations that are not negative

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

The result is the inequality `C_h^g₁(x₁) · C_(μ h)^g₂(x₂) ≤ C_h^(g₁, g₂)(x₁, x₂, fresh)`, with `C`
the capability `HumanModel.cap` under the weights `weight (WaitLaw.discount ω χ)` and the
continuation value 0 (open, `sorry`). -/
theorem parA_pair_ge' (h₁ : IsSemiMarkov W₁ H₁ r₁ humans₁ start₁)
    (ht₁ : W₁.toEventGameForm.Timed WaitLaw.fixed t₁ τ₁)
    (h₂ : IsSemiMarkov W₂ H₂ r₂ humans₂ start₂)
    (ht₂ : W₂.toEventGameForm.Timed WaitLaw.fixed t₂ τ₂) (hμ : GameSig.IsMatching S₁ S₂ μ κ)
    (hm : W₂.toEventGameForm.ParMatched μ κ) (hr : μ r₁ = r₂) (hh : humans₁.map μ = humans₂)
    {π₁ : Profile S₁ K} {π₂ : Profile S₂ K} (hπ₁ : π₁.IsPolicy) (hπ₂ : π₂.IsPolicy)
    (ω : K) (χ : K → K) (hχ0 : χ 0 = 1) (hχmul : ∀ a b, 0 ≤ a → 0 ≤ b → χ (a + b) = χ a * χ b)
    (hχ : ∀ d, 0 ≤ d → 0 ≤ χ d ∧ χ d ≤ 1) {h : S₁.M}
    (hmem : h ∈ humans₁) (g₁ : Γ₁) (g₂ : Γ₂) {tg₁ : X₁ → Bool} {tg₂ : X₂ → Bool}
    (htg₁ : (H₁.goals h).meaning g₁ = Meaning.reach tg₁)
    (htg₂ : (H₂.goals (μ h)).meaning g₂ = Meaning.reach tg₂)
    (hp₁ : W₁.toEventGameForm.Persistent tg₁) (hp₂ : W₂.toEventGameForm.Persistent tg₂)
    {x₁ : X₁} {x₂ : X₂} (hx : t₁ x₁ = t₂ x₂) :
    H₁.cap W₁.toEventGameForm (W₁.weight (WaitLaw.discount ω χ)) π₁ h (fun _ _ => 0) g₁ x₁ *
        H₂.cap W₂.toEventGameForm (W₂.weight (WaitLaw.discount ω χ)) π₂ (μ h) (fun _ _ => 0) g₂
          x₂
      ≤ (HumanModel.par μ κ H₁ H₂).cap (W₁.par W₂ μ κ t₁ τ₁ t₂ τ₂).toEventGameForm
        ((W₁.par W₂ μ κ t₁ τ₁ t₂ τ₂).weight (WaitLaw.discount ω χ)) (Profile.par S₁ S₂ κ π₁ π₂) h
        (fun _ _ => 0) (g₁, g₂) (x₁, x₂, .fresh) := by
  sorry

end Race

/-! ### The synchronous product of two members -/

section Round

variable [Ring K] [LinearOrder K] [IsStrictOrderedRing K]
  {W₁ : WorldModel S₁ X₁ K} {W₂ : WorldModel S₂ X₂ K}
  {H₁ : HumanModel S₁ (GoalSet Γ₁ Γ₁ X₁ K) Γ₁ X₁ K}
  {H₂ : HumanModel S₂ (GoalSet Γ₂ Γ₂ X₂ K) Γ₂ X₂ K}
  {r₁ : S₁.M} {r₂ : S₂.M} {humans₁ : List S₁.M} {humans₂ : List S₂.M}
  {start₁ : X₁ → Bool} {start₂ : X₂ → Bool}
  {stage₁ : X₁ → ℕ} {stage₂ : X₂ → ℕ} {μ : S₁.M → S₂.M} {κ : S₂.M → S₁.M}

/-- **the synchronous product does not lead out of the SemiMarkov domain**, with the first
component's waits, as `syncProd_isTick`; no time is needed

* `S₁`, `S₂`: the signatures of the two components
* `Γ₁`, `Γ₂`: the goal labels (and aim labels) of the two records
* `X₁`, `X₂`: the states of the two components
* `K`: the scalars
* `[Ring K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars form a linearly ordered
  ring
* `W₁`, `W₂`: the world models of the two components
* `H₁`, `H₂`: the records of the two components, whose goal families are goal sets with volume
* `r₁`, `r₂`: the robots of the two components
* `humans₁`, `humans₂`: the counted humans of the two components
* `start₁`, `start₂`: the start states of the two components
* `stage₁`, `stage₂`: the number of sub-moves made in the round of each state, in each component
* `μ`: the match in `S₂` of each mover of `S₁`
* `κ`: the map back, from the movers of `S₂` to those of `S₁`
* `h₁`, `h₂`: the components are members of the SemiMarkov domain (`IsSemiMarkov`)
* `hs₁`, `hs₂`: the components have rounds with these stages (`RoundClauses`)
* `hμ`: `μ` and `κ` are a matching of the movers (`GameSig.IsMatching`)
* `hr`: the robot is sent to the robot, `μ r₁ = r₂`
* `hh`: the counted humans are sent to the counted humans in their order,
  `humans₁.map μ = humans₂`
* `hown`: the owners of simultaneous draws are matched (`OwnersMatch`)

The result is `IsSemiMarkov` of `W₁.syncProd W₂ μ stage₁ stage₂` and `HumanModel.prod μ κ H₁ H₂`,
with robot `r₁`, counted humans `humans₁` and the pairs of start states (open, `sorry`). -/
theorem syncProd_isSemiMarkov (h₁ : IsSemiMarkov W₁ H₁ r₁ humans₁ start₁)
    (h₂ : IsSemiMarkov W₂ H₂ r₂ humans₂ start₂) (hs₁ : RoundClauses W₁ r₁ humans₁ stage₁)
    (hs₂ : RoundClauses W₂ r₂ humans₂ stage₂) (hμ : GameSig.IsMatching S₁ S₂ μ κ)
    (hr : μ r₁ = r₂) (hh : humans₁.map μ = humans₂)
    (hown : W₁.toEventGameForm.OwnersMatch W₂.toEventGameForm μ stage₁ stage₂) :
    IsSemiMarkov (W₁.syncProd W₂ μ stage₁ stage₂) (HumanModel.prod μ κ H₁ H₂) r₁ humans₁
      fun x => start₁ x.1 && start₂ x.2 := by
  sorry

end Round

end SafeAgents
