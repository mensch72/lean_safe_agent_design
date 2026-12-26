import SafeAgents.Power.Axioms.ParUnitCap
import Trial.Parallel.OriginalCap

/-!
# Trial: Two plays side by side: the claim on pairs of goals holds if no discount is above 1

`Trial/Parallel/OriginalCap.lean` disproves the original waypoint-ending pair-capability claim
`ParAGacPairGeOfWaypointEnd` by a sub-move whose wait has a discount above 1: `WF` admits a cut
wait whose stopping probability is not tied to its rate and length. This file states the domain
on which that cannot happen, as a predicate beside `WF`, and proves the original claim on it.

* `EventGameForm.UnitDiscount G δ`: the weight `δ` of the wait of every move is at most 1.
* `EventGameForm.UnitDiscountAll G`: the same for the standard discount at every rate that is
  not negative; a property of the form alone.
* `ParAGacPairGeOfWaypointEndOfUnitDiscount`: the original claim for two forms in the
  unit-discount domain of the metric's own discount. Proved:
  `parAGacPairGeOfWaypointEndOfUnitDiscount`, from
  `parA_gac_pair_ge_of_waypointEnd_of_subUnit` (`SafeAgents/Power/Axioms/ParUnitCap.lean`).
* `not_unitDiscount_parOriginalCapCounter`: the counter-model of the original claim is outside
  the domain at rate 1.

The two predicates carry meaning and are for review. The claim stays here, proved, because it
names them.
-/

namespace SafeAgents

/-- **The unit-discount domain of a weight of the waits**: the weight of the wait of every move
is at most 1. With `δ` a discount, waiting never raises a value. This is the upper half of
`G.UnitWeight (G.weight δ)`; the lower half, `0 ≤ δ (G.hold m)`, is left out because it follows
from `WF` for the standard discount (`WaitLaw.discount_nonneg`). The predicate is relative to
the weight, so that a claim about one rate assumes nothing about the other rates.

* `S`: the signature
* `X`: the states
* `K`: the scalars
* `D`: the laws of waiting times
* `[Field K]`, `[LinearOrder K]`: the scalars, a linearly ordered field
* `G`: the game form
* `δ`: the weight of every law of waiting times

The result is the proposition that `δ (G.hold m) ≤ 1` at every move `m` of `G`. -/
def EventGameForm.UnitDiscount {S : GameSig} {X K D : Type} [Field K] [LinearOrder K]
    (G : EventGameForm S X K D) (δ : D → K) : Prop :=
  ∀ m, G.IsMove m → δ (G.hold m) ≤ 1

/-- **The unit-discount domain of the standard discount, for every rate**: a property of the
form alone, beside `WF`. It is the variant of `EventGameForm.UnitDiscount` that does not name a
rate; a form in it is in the unit-discount domain of the standard discount of every rate that
is not negative.

* `S`: the signature
* `X`: the states
* `G`: the real form with finite waiting laws

The result is the proposition that `G.UnitDiscount (WaitLaw.discount ω (expFactor ω))` for every
rate `0 ≤ ω`. -/
def EventGameForm.UnitDiscountAll {S : GameSig} {X : Type} (G : EventGameForm S X ℝ) : Prop :=
  ∀ ω : ℝ, 0 ≤ ω → G.UnitDiscount (WaitLaw.discount ω (expFactor ω))

/-- **The original waypoint-ending pair-capability claim on the unit-discount domain.**

The result is the proposition `ParAGacPairGeOfWaypointEnd` with two further assumptions: both
forms are in the unit-discount domain of the discount `WaitLaw.discount ω (expFactor ω)` that
the capabilities use. Proved: `parAGacPairGeOfWaypointEndOfUnitDiscount`. -/
def ParAGacPairGeOfWaypointEndOfUnitDiscount : Prop :=
  ∀ {S₁ S₂ : GameSig} {X₁ X₂ : Type} [DecidableEq X₁] [DecidableEq X₂]
    {G₁ : EventGameForm S₁ X₁ ℝ} {G₂ : EventGameForm S₂ X₂ ℝ} {μ : S₁.M → S₂.M}
    {κ : S₂.M → S₁.M} {t₁ τ₁ : X₁ → ℝ} {t₂ τ₂ : X₂ → ℝ},
    GameSig.IsMatching S₁ S₂ μ κ → EventGameForm.ParMatched G₂ μ κ → G₁.WF → G₂.WF →
    G₁.WaypointBeforeEnd → G₂.WaypointBeforeEnd →
    G₁.TimeInState WaitLaw.fixed t₁ → G₂.TimeInState WaitLaw.fixed t₂ →
    G₁.EventTimes t₁ τ₁ → G₂.EventTimes t₂ τ₂ → ∀ {π₁ : Profile S₁ ℝ} {π₂ : Profile S₂ ℝ},
    π₁.IsPolicy → π₂.IsPolicy → ∀ {g₁ : X₁ → Bool} {g₂ : X₂ → Bool},
    G₁.Persistent g₁ → G₂.Persistent g₂ → ∀ {ω : ℝ}, 0 ≤ ω →
    G₁.UnitDiscount (WaitLaw.discount ω (expFactor ω)) →
    G₂.UnitDiscount (WaitLaw.discount ω (expFactor ω)) → ∀ {x₁ : X₁} {x₂ : X₂},
    t₁ x₁ = t₂ x₂ →
    G₁.gac (G₁.weight (WaitLaw.discount ω (expFactor ω))) (G₁.lift π₁) g₁ (fun _ => 0) x₁ *
        G₂.gac (G₂.weight (WaitLaw.discount ω (expFactor ω))) (G₂.lift π₂) g₂ (fun _ => 0) x₂
      ≤ (G₁.parA G₂ μ κ WaitLaw.fixed t₁ τ₁ t₂ τ₂).gac
        ((G₁.parA G₂ μ κ WaitLaw.fixed t₁ τ₁ t₂ τ₂).weight (WaitLaw.discount ω (expFactor ω)))
        ((G₁.parA G₂ μ κ WaitLaw.fixed t₁ τ₁ t₂ τ₂).lift (Profile.par S₁ S₂ κ π₁ π₂))
        (fun x => g₁ x.1 && g₂ x.2.1) (fun _ => 0) (x₁, x₂, .fresh)

/-- **The original pair-capability claim holds on the unit-discount domain.** Only the discounts
of the sub-moves are used: a waypoint move has a fixed wait of a duration that is not negative,
whose discount is at most 1 in any case.

The result is a proof of `ParAGacPairGeOfWaypointEndOfUnitDiscount`. -/
theorem parAGacPairGeOfWaypointEndOfUnitDiscount : ParAGacPairGeOfWaypointEndOfUnitDiscount := by
  intro S₁ S₂ X₁ X₂ _ _ G₁ G₂ μ κ t₁ τ₁ t₂ τ₂ hμ hm hG₁ hG₂ hwe₁ hwe₂ ht₁ ht₂ he₁ he₂ π₁ π₂
    hπ₁ hπ₂ g₁ g₂ hp₁ hp₂ ω hω hu₁ hu₂ x₁ x₂ hx
  exact parA_gac_pair_ge_of_waypointEnd_of_subUnit hμ hm hG₁ hG₂ hwe₁ hwe₂ ht₁ ht₂ he₁ he₂ hπ₁
    hπ₂ hp₁ hp₂ hω (fun m hmv _ => hu₁ m hmv) (fun m hmv _ => hu₂ m hmv) hx

open parOriginalCapCounter in
/-- **The counter-model of the original claim is outside the unit-discount domain** at rate 1:
its sub-move from the first state has the wait `badWait`, whose discount is above 1
(`one_lt_badDiscount`).

The result is that `form` is not in the unit-discount domain of the standard discount of rate
1. -/
theorem not_unitDiscount_parOriginalCapCounter :
    ¬ form.UnitDiscount (WaitLaw.discount 1 (expFactor 1)) := by
  intro h
  have h1 : badDiscount ≤ 1 := h moveA ((isMove_iff moveA).2 (Or.inl rfl))
  exact absurd h1 (not_le.2 one_lt_badDiscount)

end SafeAgents
