import SafeAgents.Models.Waypoints

/-!
# Trial: Two players who move at once: the order of one pair of hidden moves does not matter

Two event game forms `G`, `G'` on the same signature and states are compared at a state `z`
where `G` plays a sub-move of type `e₁` and then one of type `e₂`, and `G'` plays `e₂` and then
`e₁`, neither mover seeing the other's action.  The first sub-move is hidden (no waypoint) in
both; the second carries the same flag in both.  This is a relation (ruling 107):
`IsSwapAt G G' σ σ' w w' z d`, with the data `d : SwapData`.

The correspondence of policies is explicit, a field of the relation: the policy of `e₁` at `z`
in `G` is its policy at every middle state of `G'`, and likewise for `e₂`.  For profiles this
follows from equalities of information states: `IsHiddenSwapAt.lift`
(`Trial/Models/ReorderClosure.lean`), for the wider relation `IsHiddenSwapAt`, to which
`IsSwapAt.isHiddenSwapAt` leads (`Trial/Models/ReorderSwap.lean`).  The general reordering, the
invariance of the chain and the metrics are in `ReorderChain`, `ReorderSwap`, `ReorderClosure`,
`ReorderMetrics`, `ReorderPerm` and `ReorderGoals` (same folder).

Result here: `IsSwapAt.nextWaypointAt_eq`, the kernel of the waypoint chain at `z` is the same
in both models (given, if the second sub-move is hidden too, that it is the same after the pair).
Both sides are the composed kernel of the pair,
`∑ a₁ a₂ x', σ₁(a₁) σ₂(a₂) L(a₁, a₂; x') (w₁ w₂) (last ? δ_{x'} : N(x'))`.

No invariance is claimed for responsibility (plan 4.4; ruling 53).
-/

namespace SafeAgents

namespace FinDist

variable {K α β V : Type} [CommSemiring K] [AddCommMonoid V] [Module K V]

/-- a scalar moves into an expectation

* `K`, `α`, `V`: the scalars, the points and the values
* `[CommSemiring K]`, `[AddCommMonoid V]`, `[Module K V]`: `V` is a module over `K`
* `c`: the scalar
* `d`: the weighted list
* `f`: the integrand

The result is `c • d.expect f = d.expect fun a => c • f a`. -/
theorem smul_expect (c : K) (d : FinDist K α) (f : α → V) :
    c • d.expect f = d.expect fun a => c • f a := by
  unfold expect
  rw [List.smul_sum, List.map_map]
  congr 1
  apply List.map_congr_left
  intro p _
  simp [smul_comm c p.2]

/-- **exchange of two expectations** (Fubini for weighted lists over a commutative semiring)

* `K`, `α`, `β`, `V`: the scalars, the two types of points and the values
* `[CommSemiring K]`, `[AddCommMonoid V]`, `[Module K V]`: `V` is a module over `K`
* `d`, `d'`: the two weighted lists
* `f`: the integrand of two arguments

The result is
`d.expect (fun a => d'.expect (f a)) = d'.expect fun b => d.expect fun a => f a b`. -/
theorem expect_comm (d : FinDist K α) (d' : FinDist K β) (f : α → β → V) :
    d.expect (fun a => d'.expect (f a)) = d'.expect fun b => d.expect fun a => f a b := by
  obtain ⟨l⟩ := d
  induction l with
  | nil =>
    have : (fun _ : β => (0 : V)) = fun b => (0 : K) • (0 : V) := by simp
    simp only [expect, List.map_nil, List.sum_nil]
    symm
    apply List.sum_eq_zero
    intro x hx
    obtain ⟨p, _, rfl⟩ := List.mem_map.1 hx
    simp
  | cons p l ih =>
    have hc : ∀ g : α → V, (⟨p :: l⟩ : FinDist K α).expect g
        = p.2 • g p.1 + (⟨l⟩ : FinDist K α).expect g := fun g => by simp [expect]
    simp only [hc]
    rw [expect_add_fun, ih, smul_expect]

end FinDist

/-- the data of a swap of two adjacent sub-moves: two event types, the middle states of the two
orders, the common landing law after both actions, and the common waypoint flag of the second
sub-move

* `S`: the signature
* `X`: the states
* `K`: the scalars

The result is a type of records. -/
structure SwapData (S : GameSig) (X K : Type) where
  /-- the event type that moves first in the first model -/
  e₁ : S.E
  /-- the event type that moves first in the second model -/
  e₂ : S.E
  /-- the middle state of the first model after the action of `e₁` -/
  mid₁ : S.A → X
  /-- the middle state of the second model after the action of `e₂` -/
  mid₂ : S.A → X
  /-- the landing law after both actions, the action of `e₁` first -/
  L : S.A → S.A → FinDist K X
  /-- the waypoint flag of the second sub-move, the same in both models -/
  last : Bool

namespace EventGameForm

variable {S : GameSig} {X K : Type} [CommSemiring K]

/-- **`G'` is `G` with two adjacent sub-moves swapped at `z`** (a relation between models with
their policies and weights; ruling 107).  In `G` the event type `d.e₁` is drawn at `z`, its
action `a₁` leads surely to `d.mid₁ a₁` without a waypoint, there `d.e₂` is drawn and its action
`a₂` lands by `d.L a₁ a₂` with the waypoint flag `d.last`; in `G'` the same holds with the roles
exchanged through `d.mid₂`.  Neither mover sees the other's action: the policies correspond
(`pol₁`, `pol₂`), and the product of the weights of the two sub-moves is the same (`weight`).
The clauses hold for all actions, on or off the menu.

* `S`, `X`, `K`: the signature, states and scalars
* `[CommSemiring K]`: weights commute
* `G`, `G'`: the two game forms
* `σ`, `σ'`: their state policies
* `w`, `w'`: their weights of moves
* `z`: the state where the pair starts
* `d`: the data of the swap

The result is the proposition that all clauses below hold. -/
structure IsSwapAt (G G' : EventGameForm S X K) (σ σ' : StatePolicy S X K)
    (w w' : Move S X → K) (z : X) (d : SwapData S X K) : Prop where
  /-- in `G`, `e₁` is drawn at `z` -/
  pre : G.pre z = FinDist.pure (d.e₁, z)
  /-- in `G`, the action of `e₁` leads to the middle state -/
  land₁ : ∀ a₁, G.land d.e₁ z a₁ = FinDist.pure (d.mid₁ a₁)
  /-- in `G`, the first sub-move is hidden -/
  wp₁ : G.wp d.e₁ z = false
  /-- in `G`, `e₂` is drawn at the middle state -/
  pre₂ : ∀ a₁, G.pre (d.mid₁ a₁) = FinDist.pure (d.e₂, d.mid₁ a₁)
  /-- in `G`, the second sub-move lands by `L` -/
  land₂ : ∀ a₁ a₂, G.land d.e₂ (d.mid₁ a₁) a₂ = d.L a₁ a₂
  /-- in `G`, the flag of the second sub-move -/
  wp₂ : ∀ a₁, G.wp d.e₂ (d.mid₁ a₁) = d.last
  /-- in `G'`, `e₂` is drawn at `z` -/
  pre' : G'.pre z = FinDist.pure (d.e₂, z)
  /-- in `G'`, the action of `e₂` leads to the middle state -/
  land₁' : ∀ a₂, G'.land d.e₂ z a₂ = FinDist.pure (d.mid₂ a₂)
  /-- in `G'`, the first sub-move is hidden -/
  wp₁' : G'.wp d.e₂ z = false
  /-- in `G'`, `e₁` is drawn at the middle state -/
  pre₂' : ∀ a₂, G'.pre (d.mid₂ a₂) = FinDist.pure (d.e₁, d.mid₂ a₂)
  /-- in `G'`, the second sub-move lands by `L` -/
  land₂' : ∀ a₁ a₂, G'.land d.e₁ (d.mid₂ a₂) a₁ = d.L a₁ a₂
  /-- in `G'`, the flag of the second sub-move -/
  wp₂' : ∀ a₂, G'.wp d.e₁ (d.mid₂ a₂) = d.last
  /-- the policy of `e₁`: in `G'` it does not depend on the action of `e₂` and is that of `G` -/
  pol₁ : ∀ a₂, σ' d.e₁ (d.mid₂ a₂) = σ d.e₁ z
  /-- the policy of `e₂`: in `G` it does not depend on the action of `e₁` and is that of `G'` -/
  pol₂ : ∀ a₁, σ d.e₂ (d.mid₁ a₁) = σ' d.e₂ z
  /-- the weights of the two sub-moves have the same product in both orders -/
  weight : ∀ a₁ a₂ x',
    w ⟨z, d.e₁, z, a₁, d.mid₁ a₁⟩ * w ⟨d.mid₁ a₁, d.e₂, d.mid₁ a₁, a₂, x'⟩
      = w' ⟨z, d.e₂, z, a₂, d.mid₂ a₂⟩ * w' ⟨d.mid₂ a₂, d.e₁, d.mid₂ a₂, a₁, x'⟩

/-- **invariance of the kernel of the waypoint chain under a swap of two adjacent sub-moves**:
at the state where the pair starts, both models have the same law of the next waypoint.

* `S`, `X`, `K`: the signature, states and scalars
* `[CommSemiring K]`: weights commute
* `G`, `G'`: the two game forms
* `σ`, `σ'`: their state policies
* `w`, `w'`: their weights of moves
* `z`: the state where the pair starts
* `d`: the data of the swap
* `hG`, `hG'`: the rank laws
* `hσ`, `hσ'`: the policies charge only actions of the menus
* `h`: the swap relation
* `hcont`: if the second sub-move is hidden, the kernels agree at the states charged by `d.L`

The result is `G.nextWaypointAt w σ z = G'.nextWaypointAt w' σ' z`. -/
theorem IsSwapAt.nextWaypointAt_eq {G G' : EventGameForm S X K} {σ σ' : StatePolicy S X K}
    {w w' : Move S X → K} {z : X} {d : SwapData S X K}
    (hG : G.RankLaw) (hG' : G'.RankLaw) (hσ : σ.OnMenu G) (hσ' : σ'.OnMenu G')
    (h : IsSwapAt G G' σ σ' w w' z d)
    (hcont : d.last = false → ∀ a₁ a₂, ∀ p ∈ (d.L a₁ a₂).entries, p.2 ≠ 0 →
      G.nextWaypointAt w σ p.1 = G'.nextWaypointAt w' σ' p.1) :
    G.nextWaypointAt w σ z = G'.nextWaypointAt w' σ' z := by
  have h2 : ∀ a₁, G.nextWaypointAt w σ (d.mid₁ a₁)
      = (σ' d.e₂ z).expect fun a₂ => (d.L a₁ a₂).expect fun x' =>
          w ⟨d.mid₁ a₁, d.e₂, d.mid₁ a₁, a₂, x'⟩ •
            (if d.last = true then Meas.pure x' else G.nextWaypointAt w σ x') := by
    intro a₁
    rw [G.nextWaypointAt_eq hG w σ hσ (d.mid₁ a₁)]
    simp only [moveLawAt, moveLaw, h.pre₂, h.land₂, h.wp₂, h.pol₂, FinDist.expect_reweight,
      FinDist.expect_bind, FinDist.expect_pure, FinDist.expect_map]
  have h2' : ∀ a₂, G'.nextWaypointAt w' σ' (d.mid₂ a₂)
      = (σ d.e₁ z).expect fun a₁ => (d.L a₁ a₂).expect fun x' =>
          w' ⟨d.mid₂ a₂, d.e₁, d.mid₂ a₂, a₁, x'⟩ •
            (if d.last = true then Meas.pure x' else G'.nextWaypointAt w' σ' x') := by
    intro a₂
    rw [G'.nextWaypointAt_eq hG' w' σ' hσ' (d.mid₂ a₂)]
    simp only [moveLawAt, moveLaw, h.pre₂', h.land₂', h.wp₂', h.pol₁, FinDist.expect_reweight,
      FinDist.expect_bind, FinDist.expect_pure, FinDist.expect_map]
  rw [G.nextWaypointAt_eq hG w σ hσ z, G'.nextWaypointAt_eq hG' w' σ' hσ' z]
  simp only [moveLawAt, moveLaw, h.pre, h.land₁, h.wp₁, h.pre', h.land₁', h.wp₁',
    FinDist.expect_reweight, FinDist.expect_bind, FinDist.expect_pure, FinDist.expect_map,
    Bool.false_eq_true, ite_false, h2, h2', FinDist.smul_expect, smul_smul]
  rw [FinDist.expect_comm]
  refine FinDist.expect_congr _ _ _ fun p _ _ => FinDist.expect_congr _ _ _ fun q _ _ =>
    FinDist.expect_congr _ _ _ fun r hr hr0 => ?_
  rw [h.weight]
  cases hl : d.last with
  | true => simp
  | false => simp [hcont hl q.1 p.1 r hr hr0]

end EventGameForm

end SafeAgents
