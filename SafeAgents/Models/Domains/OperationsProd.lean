import SafeAgents.Models.Domains.Operations
import SafeAgents.Models.Waypoints

/-!
# Independence of the synchronous product at the level of the waypoint chain

The statement `IsRound.ProdNextWaypointAt` of `Trial/Power/Operations.lean` (formerly the theorem
`IsRound.prod_nextWaypointAt`) says, over any ordered semiring of scalars, that at a pair of round
starts the kernel of the waypoint chain of the synchronous product (`EventGameForm.syncProd`) is the
product of the two kernels.  Over a semiring that is not commutative it is false (the trial file
disproves it): the product makes the sub-moves of the two components at once, so the weight of a run
of the product multiplies the factors of both components in the order of play, stage by stage, while
the product of the two kernels multiplies all factors of the first component before those of the
second.  Here the statement is proved over a commutative semiring
(`IsRound.prod_nextWaypointAt_comm`), unchanged otherwise (ruling 112).

The proof is an induction on the sum of the ranks, at pairs of states at the same stage: a move
of the product is a pair of moves of the components (the owners of simultaneous draws are
matched), its law is the product of the two laws of one move, both moves are waypoint moves or
neither is (`IsRound.wp_iff` with the same number of players in a round), and the product of two
measures is linear in each argument.  Phase A, plan task 3.8 (b).
-/

namespace SafeAgents

namespace Meas

variable {K α β γ δ : Type}

noncomputable section

/-- **The product of two finite measures**, `d ⊗ e`: the pair `(a, b)` gets the weight
`d(a) e(b)`, the first factor first.  It is the right side of `IsRound.prod_nextWaypointAt_comm`.

* `K`: the scalars
* `α`, `β`: the outcomes of the two factors
* `[Semiring K]`: the sums and products of weights
* `d`, `e`: the two finite measures

The result is the finite measure `d >>= fun a => (a, ·)_* e` on `α × β`. -/
def domRFPair [Semiring K] (d : Meas K α) (e : Meas K β) : Meas K (α × β) :=
  bind d fun a => map (fun b => (a, b)) e

/-- Over a commutative semiring two compositions can be exchanged,
`∑_a d(a) ∑_b e(b) k(a, b) = ∑_b e(b) ∑_a d(a) k(a, b)`.

* `K`: the scalars
* `α`, `β`, `γ`: the outcomes of the two draws and of the kernel
* `[CommSemiring K]`: commutative products of weights
* `d`, `e`: the finite measures of the two draws
* `k`: the kernel, read at both outcomes

The result is `bind d (fun a => bind e (k a)) = bind e fun b => bind d fun a => k a b`. -/
theorem domRF_bind_comm [CommSemiring K] (d : Meas K α) (e : Meas K β) (k : α → β → Meas K γ) :
    bind d (fun a => bind e (k a)) = bind e fun b => bind d fun a => k a b := by
  simp only [bind, Finsupp.smul_sum, smul_smul]
  rw [Finsupp.sum_comm]
  simp only [mul_comm]

/-- An image of a composition is the composition with the image taken at the end.

* `K`: the scalars
* `α`, `β`, `γ`: the outcomes of the first draw, of the kernel and of the image
* `[Semiring K]`: the sums and products of weights
* `f`: the map
* `d`: the finite measure of the first draw
* `k`: the kernel

The result is `map f (bind d k) = bind d fun a => map f (k a)`. -/
theorem domRF_map_bind [Semiring K] (f : β → γ) (d : Meas K α) (k : α → Meas K β) :
    map f (bind d k) = bind d fun a => map f (k a) := by
  simp only [map_eq_bind, bind_assoc]

/-- A composition after an image is the composition with the map read first.

* `K`: the scalars
* `α`, `β`, `γ`: the outcomes of the first draw, of its image and of the kernel
* `[Semiring K]`: the sums and products of weights
* `f`: the map
* `d`: the finite measure of the first draw
* `k`: the kernel on the image

The result is `bind (map f d) k = bind d fun a => k (f a)`. -/
theorem domRF_bind_map [Semiring K] (f : α → β) (d : Meas K α) (k : β → Meas K γ) :
    bind (map f d) k = bind d fun a => k (f a) := by
  simp only [map_eq_bind, bind_assoc, pure_bind]

/-- A composition depends only on the kernel at the points of the support.

* `K`: the scalars
* `α`, `β`: the outcomes of the first and of the second draw
* `[Semiring K]`: the sums and products of weights
* `d`: the finite measure of the first draw
* `k`, `k'`: two kernels
* `h`: the hypothesis that they agree at every point of the support of `d`

The result is `bind d k = bind d k'`. -/
theorem domRF_bind_congr [Semiring K] {d : Meas K α} {k k' : α → Meas K β}
    (h : ∀ a ∈ d.support, k a = k' a) : bind d k = bind d k' :=
  expect_congr h

/-- The product of two point masses is the point mass at the pair.

* `K`: the scalars
* `α`, `β`: the outcomes of the two factors
* `[Semiring K]`: the sums and products of weights
* `a`, `b`: the two points

The result is `domRFPair (pure a) (pure b) = pure (a, b)`. -/
theorem domRFPair_pure [Semiring K] (a : α) (b : β) :
    domRFPair (pure a : Meas K α) (pure b : Meas K β) = pure (a, b) := by
  rw [domRFPair, pure_bind, map, pure, Finsupp.mapDomain_single]
  rfl

/-- The product of two images is the image of the product under the pair of the maps.

* `K`: the scalars
* `α`, `β`, `γ`, `δ`: the outcomes of the two factors and of their images
* `[Semiring K]`: the sums and products of weights
* `f`, `g`: the two maps
* `d`, `e`: the two finite measures

The result is `domRFPair (map f d) (map g e) = map (Prod.map f g) (domRFPair d e)`. -/
theorem domRFPair_map [Semiring K] (f : α → γ) (g : β → δ) (d : Meas K α) (e : Meas K β) :
    domRFPair (map f d) (map g e) = map (Prod.map f g) (domRFPair d e) := by
  rw [domRFPair, domRFPair, domRF_bind_map, domRF_map_bind]
  congr 1
  funext a
  rw [map_map, map_map]
  rfl

/-- **The product of two compositions** is the composition of the product of the first draws
with the products of the kernels, over a commutative semiring.

* `K`: the scalars
* `α`, `β`, `γ`, `δ`: the outcomes of the first draws and of the kernels of the two factors
* `[CommSemiring K]`: commutative products of weights
* `d₁`, `d₂`: the finite measures of the first draws
* `k₁`, `k₂`: the kernels

The result is `domRFPair (bind d₁ k₁) (bind d₂ k₂) = bind (domRFPair d₁ d₂) fun p =>
domRFPair (k₁ p.1) (k₂ p.2)`. -/
theorem domRFPair_bind [CommSemiring K] (d₁ : Meas K α) (d₂ : Meas K β) (k₁ : α → Meas K γ)
    (k₂ : β → Meas K δ) :
    domRFPair (bind d₁ k₁) (bind d₂ k₂)
      = bind (domRFPair d₁ d₂) fun p => domRFPair (k₁ p.1) (k₂ p.2) := by
  rw [domRFPair, domRFPair, bind_assoc, bind_assoc]
  congr 1
  funext a
  rw [domRF_bind_map]
  simp only [domRFPair, domRF_map_bind]
  exact domRF_bind_comm _ _ _

/-- The expectation under a product is the iterated expectation, first factor outside.

* `K`: the scalars
* `α`, `β`, `V`: the outcomes of the two factors and the values of the integrand
* `[Semiring K]`, `[AddCommMonoid V]`, `[Module K V]`: `V` is a module over the semiring `K`
* `d`, `e`: the two finite measures
* `F`: the integrand on the pairs

The result is `expect (domRFPair d e) F = expect d fun a => expect e fun b => F (a, b)`. -/
theorem domRF_expect_pair {V : Type} [Semiring K] [AddCommMonoid V] [Module K V] (d : Meas K α)
    (e : Meas K β) (F : α × β → V) :
    expect (domRFPair d e) F = expect d fun a => expect e fun b => F (a, b) := by
  rw [domRFPair, expect_bind]
  congr 1
  funext a
  rw [expect_map]

/-- The product is linear in its first factor: an average of products with a fixed second
factor is the product of the average.

* `K`: the scalars
* `α`, `β`, `γ`: the outcomes of the averaging measure and of the two factors
* `[Semiring K]`: the sums and products of weights
* `d`: the averaging measure
* `f`: the first factors
* `e`: the second factor

The result is `expect d (fun a => domRFPair (f a) e) = domRFPair (expect d f) e`. -/
theorem domRF_expect_pair_left [Semiring K] (d : Meas K α) (f : α → Meas K β) (e : Meas K γ) :
    expect d (fun a => domRFPair (f a) e) = domRFPair (expect d f) e := by
  show bind d (fun a => domRFPair (f a) e) = bind (bind d f) fun a => map (fun b => (a, b)) e
  rw [bind_assoc]
  rfl

/-- The product is linear in its second factor, over a commutative semiring: an average of
products with a fixed first factor is the product with the average.

* `K`: the scalars
* `α`, `β`, `γ`: the outcomes of the averaging measure and of the two factors
* `[CommSemiring K]`: commutative products of weights
* `d`: the averaging measure
* `e`: the first factor
* `g`: the second factors

The result is `expect d (fun b => domRFPair e (g b)) = domRFPair e (expect d g)`. -/
theorem domRF_expect_pair_right [CommSemiring K] (d : Meas K α) (e : Meas K β)
    (g : α → Meas K γ) :
    expect d (fun b => domRFPair e (g b)) = domRFPair e (expect d g) := by
  show bind d (fun b => bind e fun a => map (fun c => (a, c)) (g b))
    = bind e fun a => map (fun c => (a, c)) (bind d g)
  rw [domRF_bind_comm]
  congr 1
  funext a
  rw [domRF_map_bind]

end

end Meas

namespace FinDist

variable {K α β : Type}

/-- The denotation of the product of two weighted lists is the product of the denotations.

* `K`: the scalars
* `α`, `β`: the two types of points
* `[Semiring K]`: the arithmetic of the denotations
* `d`, `e`: the two weighted lists

The result is `(d.prod e).toFinsupp = Meas.domRFPair d.toFinsupp e.toFinsupp`. -/
theorem domRF_toFinsupp_prod [Semiring K] (d : FinDist K α) (e : FinDist K β) :
    (d.prod e).toFinsupp = Meas.domRFPair d.toFinsupp e.toFinsupp := by
  rw [FinDist.prod, toFinsupp_bind]
  simp only [toFinsupp_map]
  rfl

/-- A pair in the support of the denotation of a product is charged in both components.

* `K`: the scalars
* `α`, `β`: the two types of points
* `[Semiring K]`: the arithmetic of the denotations
* `d`, `e`: the two weighted lists
* `p`: a pair
* `hp`: the hypothesis that `p` is in the support of the product of the denotations

The result is that `d` charges `p.1` and `e` charges `p.2`. -/
theorem domRF_charges_of_mem_pair [Semiring K] {d : FinDist K α} {e : FinDist K β} {p : α × β}
    (hp : p ∈ (Meas.domRFPair d.toFinsupp e.toFinsupp).support) : d.Charges p.1 ∧ e.Charges p.2 :=
  Charges.of_prod (charges_of_mem_support (by rw [domRF_toFinsupp_prod]; exact hp))

/-- Reweighting by the constant 1 changes nothing.

* `K`: the scalars
* `α`: the points
* `[MulOneClass K]`: the 1 of the products of weights
* `d`: the weighted list

The result is `d.reweight (fun _ => 1) = d`. -/
theorem domRF_reweight_one [MulOneClass K] (d : FinDist K α) : d.reweight (fun _ => 1) = d := by
  obtain ⟨l⟩ := d
  simp only [reweight, mul_one, FinDist.mk.injEq]
  exact List.map_id' l

end FinDist

/-- The move of the product of two moves made at once: sources, event types, pre-event states,
actions and landing states are paired.

* `S₁`, `S₂`: the two signatures
* `X₁`, `X₂`: the two types of states
* `m`: the pair of moves

The result is a move of `S₁.prod S₂` on `X₁ × X₂`. -/
def Move.domRFPair {S₁ S₂ : GameSig} {X₁ X₂ : Type} (m : Move S₁ X₁ × Move S₂ X₂) :
    Move (S₁.prod S₂) (X₁ × X₂) :=
  ⟨(m.1.src, m.2.src), (m.1.e, m.2.e), (m.1.y, m.2.y), (m.1.a, m.2.a), (m.1.dst, m.2.dst)⟩

namespace EventGameForm

variable {S S₁ S₂ : GameSig} {X X₁ X₂ K : Type}

/-- The state policy of a profile on the menu is on the menu.

* `S`, `X`, `K`: the signature, the states and the scalars
* `[Zero K]`: the 0 that "charged" refers to
* `G`: the form, read for the information states and the menus
* `π`: the profile
* `hπ`: the hypothesis that `π` charges only actions of the menu

The result is `(G.lift π).OnMenu G`. -/
theorem domRF_lift_onMenu [Zero K] (G : EventGameForm S X K) {π : Profile S K}
    (hπ : π.OnMenu) : (G.lift π).OnMenu G :=
  fun e _ a ha => hπ e _ a ha

/-- The state policy of a product of profiles on the menu is on the menu of the product.

* `S₁`, `S₂`, `X₁`, `X₂`, `K`: the signatures, the states of the two forms and the scalars
* `[Semiring K]`: the arithmetic of the weights
* `G₁`, `G₂`: the two forms
* `μ`: the matching
* `stage₁`, `stage₂`: the stage maps
* `π₁`, `π₂`: the two profiles
* `hπ₁`, `hπ₂`: the hypotheses that they charge only actions of their menus

The result is that the lift of `π₁.prod π₂` to the product is on the menu of the product. -/
theorem domRF_lift_prod_onMenu [Semiring K] (G₁ : EventGameForm S₁ X₁ K)
    (G₂ : EventGameForm S₂ X₂ K) (μ : S₁.M → S₂.M) (stage₁ : X₁ → ℕ) (stage₂ : X₂ → ℕ)
    {π₁ : Profile S₁ K} {π₂ : Profile S₂ K} (hπ₁ : π₁.OnMenu) (hπ₂ : π₂.OnMenu) :
    ((G₁.syncProd G₂ μ stage₁ stage₂).lift (π₁.prod π₂)).OnMenu
      (G₁.syncProd G₂ μ stage₁ stage₂) := fun e y a ha => by
  obtain ⟨h₁, h₂⟩ := FinDist.Charges.of_prod ha
  exact List.pair_mem_product.2 ⟨hπ₁ _ _ _ h₁, hπ₂ _ _ _ h₂⟩

/-- The rank law holds for the product, if it holds for both components and the owners of
simultaneous draws are matched.

* `S₁`, `S₂`, `X₁`, `X₂`, `K`: the signatures, the states of the two forms and the scalars
* `[Semiring K]`: the arithmetic of the weights
* `G₁`, `G₂`: the two forms
* `μ`: the matching
* `stage₁`, `stage₂`: the stage maps
* `h₁`, `h₂`: the rank laws of the two forms
* `hμ`: the hypothesis `OwnersMatch`

The result is the rank law of the product. -/
theorem domRF_syncProd_rankLaw [Semiring K] {G₁ : EventGameForm S₁ X₁ K}
    {G₂ : EventGameForm S₂ X₂ K} {μ : S₁.M → S₂.M} {stage₁ : X₁ → ℕ} {stage₂ : X₂ → ℕ}
    (h₁ : G₁.RankLaw) (h₂ : G₂.RankLaw) (hμ : G₁.OwnersMatch G₂ μ stage₁ stage₂) :
    (G₁.syncProd G₂ μ stage₁ stage₂).RankLaw := fun m hm => by
  obtain ⟨-, hm₁, hm₂⟩ := EventGameForm.syncProd_isMove G₁ G₂ stage₁ stage₂ hμ hm
  exact Nat.add_lt_add (h₁ _ hm₁) (h₂ _ hm₂)

/-- At a pair of event types whose owners are matched, the state policy of a product of profiles
is the product of the two state policies.

* `S₁`, `S₂`, `X₁`, `X₂`, `K`: the signatures, the states of the two forms and the scalars
* `[Semiring K]`: the arithmetic of the weights
* `G₁`, `G₂`: the two forms
* `μ`: the matching
* `stage₁`, `stage₂`: the stage maps
* `π₁`, `π₂`: the two profiles
* `e`: a pair of event types
* `y`: a pair of pre-event states
* `ho`: the hypothesis that the owner of `e.2` is the match of the owner of `e.1`

The result is the equality of the two weighted lists of pairs of actions. -/
theorem domRF_lift_prod_eq [Semiring K] (G₁ : EventGameForm S₁ X₁ K) (G₂ : EventGameForm S₂ X₂ K)
    (μ : S₁.M → S₂.M) (stage₁ : X₁ → ℕ) (stage₂ : X₂ → ℕ) (π₁ : Profile S₁ K)
    (π₂ : Profile S₂ K) (e : (S₁.prod S₂).E) (y : X₁ × X₂)
    (ho : S₂.owner e.2 = μ (S₁.owner e.1)) :
    (G₁.syncProd G₂ μ stage₁ stage₂).lift (π₁.prod π₂) e y
      = (G₁.lift π₁ e.1 y.1).prod (G₂.lift π₂ e.2 y.2) := by
  show (π₁ e.1 (G₁.info (S₁.owner e.1) y.1)).prod (π₂ e.2 (G₂.info (μ (S₁.owner e.1)) y.2))
    = (π₁ e.1 (G₁.info (S₁.owner e.1) y.1)).prod (π₂ e.2 (G₂.info (S₂.owner e.2) y.2))
  rw [ho]

/-- **One draw of the product**: over a commutative semiring, at a pair of event types whose
owners are matched, the law of the action and the landing state of the product, under the
product of two profiles, is the image of the product of the two laws of the components.

* `S₁`, `S₂`, `X₁`, `X₂`, `K`: the signatures, the states of the two forms and the scalars
* `[CommSemiring K]`: commutative products of weights
* `G₁`, `G₂`: the two forms
* `μ`: the matching
* `stage₁`, `stage₂`: the stage maps
* `π₁`, `π₂`: the two profiles
* `x`: the pair of source states
* `e`: a pair of event types
* `y`: a pair of pre-event states
* `ho`: the hypothesis that the owner of `e.2` is the match of the owner of `e.1`

The result is the equality of the denotation of the law of the moves of the product from the
draw `(e, y)` at `x` with the image under `Move.domRFPair` of the product of the two denoted
laws of the moves of the components. -/
theorem domRF_draw_syncProd [CommSemiring K] (G₁ : EventGameForm S₁ X₁ K)
    (G₂ : EventGameForm S₂ X₂ K) (μ : S₁.M → S₂.M) (stage₁ : X₁ → ℕ) (stage₂ : X₂ → ℕ)
    (π₁ : Profile S₁ K) (π₂ : Profile S₂ K) (x : X₁ × X₂) (e : (S₁.prod S₂).E) (y : X₁ × X₂)
    (ho : S₂.owner e.2 = μ (S₁.owner e.1)) :
    (((G₁.syncProd G₂ μ stage₁ stage₂).lift (π₁.prod π₂) e y).bind fun a =>
        ((G₁.syncProd G₂ μ stage₁ stage₂).land e y a).map fun x' =>
          (⟨x, e, y, a, x'⟩ : Move (S₁.prod S₂) (X₁ × X₂))).toFinsupp
      = Meas.map Move.domRFPair (Meas.domRFPair
          (((G₁.lift π₁ e.1 y.1).bind fun a => (G₁.land e.1 y.1 a).map fun x' =>
            (⟨x.1, e.1, y.1, a, x'⟩ : Move S₁ X₁)).toFinsupp)
          (((G₂.lift π₂ e.2 y.2).bind fun a => (G₂.land e.2 y.2 a).map fun x' =>
            (⟨x.2, e.2, y.2, a, x'⟩ : Move S₂ X₂)).toFinsupp)) := by
  have hσ : ((G₁.syncProd G₂ μ stage₁ stage₂).lift (π₁.prod π₂) e y).toFinsupp
      = Meas.domRFPair (G₁.lift π₁ e.1 y.1).toFinsupp (G₂.lift π₂ e.2 y.2).toFinsupp := by
    rw [domRF_lift_prod_eq G₁ G₂ μ stage₁ stage₂ π₁ π₂ e y ho]
    exact FinDist.domRF_toFinsupp_prod _ _
  rw [FinDist.toFinsupp_bind, FinDist.toFinsupp_bind, FinDist.toFinsupp_bind, hσ,
    Meas.domRFPair_bind, Meas.domRF_map_bind]
  refine Meas.domRF_bind_congr fun a _ => ?_
  have hl : ((G₁.syncProd G₂ μ stage₁ stage₂).land e y a).toFinsupp
      = Meas.domRFPair (G₁.land e.1 y.1 a.1).toFinsupp (G₂.land e.2 y.2 a.2).toFinsupp :=
    FinDist.domRF_toFinsupp_prod _ _
  rw [FinDist.toFinsupp_map, FinDist.toFinsupp_map, FinDist.toFinsupp_map, hl,
    Meas.domRFPair_map, Meas.map_map]
  rfl

/-- **The law of one move of the product is the product of the two laws of one move**, over a
commutative semiring, at a pair of states at the same stage, under the product of two profiles,
if the owners of simultaneous draws are matched.

* `S₁`, `S₂`, `X₁`, `X₂`, `K`: the signatures, the states of the two forms and the scalars
* `[CommSemiring K]`: commutative products of weights
* `G₁`, `G₂`: the two forms
* `μ`: the matching
* `stage₁`, `stage₂`: the stage maps
* `hμ`: the hypothesis `OwnersMatch`
* `π₁`, `π₂`: the two profiles
* `x`: a pair of states
* `hx`: the hypothesis `stage₁ x.1 = stage₂ x.2`

The result is the equality of the denotation of the law of one move of the product with the
image under `Move.domRFPair` of the product of the two denoted laws. -/
theorem domRF_moveLaw_syncProd [CommSemiring K] {G₁ : EventGameForm S₁ X₁ K}
    {G₂ : EventGameForm S₂ X₂ K} {μ : S₁.M → S₂.M} {stage₁ : X₁ → ℕ} {stage₂ : X₂ → ℕ}
    (hμ : G₁.OwnersMatch G₂ μ stage₁ stage₂) (π₁ : Profile S₁ K) (π₂ : Profile S₂ K)
    {x : X₁ × X₂} (hx : stage₁ x.1 = stage₂ x.2) :
    ((G₁.syncProd G₂ μ stage₁ stage₂).moveLaw
        ((G₁.syncProd G₂ μ stage₁ stage₂).lift (π₁.prod π₂)) x).toFinsupp
      = Meas.map Move.domRFPair (Meas.domRFPair (G₁.moveLaw (G₁.lift π₁) x.1).toFinsupp
          (G₂.moveLaw (G₂.lift π₂) x.2).toFinsupp) := by
  have hpre : ((G₁.syncProd G₂ μ stage₁ stage₂).pre x).toFinsupp
      = Meas.map (fun p : (S₁.E × X₁) × (S₂.E × X₂) =>
          ((((p.1.1, p.2.1) : (S₁.prod S₂).E), (p.1.2, p.2.2)) : (S₁.prod S₂).E × (X₁ × X₂)))
          (Meas.domRFPair (G₁.pre x.1).toFinsupp (G₂.pre x.2).toFinsupp) := by
    show FinDist.toFinsupp (if stage₁ x.1 = stage₂ x.2 then
        ((G₁.pre x.1).prod (G₂.pre x.2)).map (fun p : (S₁.E × X₁) × (S₂.E × X₂) =>
          ((((p.1.1, p.2.1) : (S₁.prod S₂).E), (p.1.2, p.2.2)) : (S₁.prod S₂).E × (X₁ × X₂)))
        else FinDist.zero) = _
    simp only [hx, ↓reduceIte]
    rw [FinDist.toFinsupp_map, FinDist.domRF_toFinsupp_prod]
  rw [moveLaw, FinDist.toFinsupp_bind, hpre, Meas.domRF_bind_map, moveLaw, moveLaw,
    FinDist.toFinsupp_bind, FinDist.toFinsupp_bind, Meas.domRFPair_bind, Meas.domRF_map_bind]
  refine Meas.domRF_bind_congr fun p hp => ?_
  obtain ⟨hp₁, hp₂⟩ := FinDist.domRF_charges_of_mem_pair hp
  exact domRF_draw_syncProd G₁ G₂ μ stage₁ stage₂ π₁ π₂ x (p.1.1, p.2.1) (p.1.2, p.2.2)
    (hμ _ _ _ _ hx hp₁ hp₂)

end EventGameForm

section RoundDomain

variable {S₁ S₂ : GameSig} {Γ₁ Γ₂ X₁ X₂ K : Type} [CommSemiring K] [PartialOrder K]
  {W₁ : WorldModel S₁ X₁ K} {H₁ : HumanModel S₁ (GoalSet Γ₁ Γ₁ X₁ K) Γ₁ X₁ K}
  {W₂ : WorldModel S₂ X₂ K} {H₂ : HumanModel S₂ (GoalSet Γ₂ Γ₂ X₂ K) Γ₂ X₂ K}
  {r₁ : S₁.M} {r₂ : S₂.M} {humans₁ : List S₁.M} {humans₂ : List S₂.M}
  {stage₁ : X₁ → ℕ} {stage₂ : X₂ → ℕ} {μ : S₁.M → S₂.M}

/-- **Independence at every pair of states at the same stage**, over a commutative semiring:
the kernel of the waypoint chain of the product is the product of the two kernels, under the
weight 1 and a product of profiles on the menu.

* `S₁`, `S₂`: the signatures of the two world models
* `Γ₁`, `Γ₂`: their goal labels, which are also the aims
* `X₁`, `X₂`: their states
* `K`: the scalars
* `[CommSemiring K]`, `[PartialOrder K]`: commutative arithmetic and the order of the laws
* `W₁`, `W₂`: the two world models
* `H₁`, `H₂`: their records, with goal sets of state-set goals
* `r₁`, `r₂`: the robots
* `humans₁`, `humans₂`: the players of a round of each, in the order of their sub-moves
* `stage₁`, `stage₂`: the number of sub-moves made in the round of each state
* `μ`: the matching of the movers of the first with those of the second
* `h₁`, `h₂`: both are in the Round domain (`IsRound`) with these witnesses
* `hn`: the two have the same number of players in a round
* `hμ`: the owners of simultaneous draws are matched by `μ` (`OwnersMatch`)
* `π₁`, `π₂`: the profiles of the two
* `hπ₁`, `hπ₂`: both charge only actions of their menus
* `x`: a pair of states
* `hx`: the two states are at the same stage

The result is the equation of finite measures on `X₁ × X₂` at `x`, with `Meas.domRFPair` on the
right. -/
theorem IsRound.domRF_prod_nextWaypointAt_of_stage (h₁ : IsRound W₁ H₁ r₁ humans₁ stage₁)
    (h₂ : IsRound W₂ H₂ r₂ humans₂ stage₂) (hn : humans₁.length = humans₂.length)
    (hμ : W₁.toEventGameForm.OwnersMatch W₂.toEventGameForm μ stage₁ stage₂)
    {π₁ : Profile S₁ K} {π₂ : Profile S₂ K} (hπ₁ : π₁.OnMenu) (hπ₂ : π₂.OnMenu) (x : X₁ × X₂)
    (hx : stage₁ x.1 = stage₂ x.2) :
    (W₁.toEventGameForm.syncProd W₂.toEventGameForm μ stage₁ stage₂).nextWaypointAt (fun _ => 1)
        ((W₁.toEventGameForm.syncProd W₂.toEventGameForm μ stage₁ stage₂).lift (π₁.prod π₂)) x
      = Meas.domRFPair (W₁.nextWaypointAt (fun _ => 1) (W₁.lift π₁) x.1)
          (W₂.nextWaypointAt (fun _ => 1) (W₂.lift π₂) x.2) := by
  set G := W₁.toEventGameForm.syncProd W₂.toEventGameForm μ stage₁ stage₂ with hG
  have hrk : G.RankLaw :=
    EventGameForm.domRF_syncProd_rankLaw h₁.gameWF.rank_lt h₂.gameWF.rank_lt hμ
  have hσ : (G.lift (π₁.prod π₂)).OnMenu G :=
    EventGameForm.domRF_lift_prod_onMenu _ _ μ stage₁ stage₂ hπ₁ hπ₂
  have hσ₁ := W₁.toEventGameForm.domRF_lift_onMenu hπ₁
  have hσ₂ := W₂.toEventGameForm.domRF_lift_onMenu hπ₂
  obtain ⟨N, hN⟩ : ∃ N, W₁.rank x.1 + W₂.rank x.2 = N := ⟨_, rfl⟩
  induction N using Nat.strong_induction_on generalizing x with
  | _ N ih =>
  rw [EventGameForm.nextWaypointAt_eq G hrk _ _ hσ,
    EventGameForm.nextWaypointAt_eq _ h₁.gameWF.rank_lt _ _ hσ₁,
    EventGameForm.nextWaypointAt_eq _ h₂.gameWF.rank_lt _ _ hσ₂,
    ← FinDist.expect_toFinsupp, ← FinDist.expect_toFinsupp, ← FinDist.expect_toFinsupp]
  simp only [EventGameForm.moveLawAt, FinDist.domRF_reweight_one]
  rw [EventGameForm.domRF_moveLaw_syncProd hμ π₁ π₂ hx, Meas.expect_map, Meas.domRF_expect_pair,
    ← Meas.domRF_expect_pair_left]
  refine Meas.expect_congr fun m₁ hm₁ => ?_
  rw [← Meas.domRF_expect_pair_right]
  refine Meas.expect_congr fun m₂ hm₂ => ?_
  obtain ⟨hs₁, hmv₁, -⟩ :=
    W₁.toEventGameForm.moveLaw_charges hσ₁ (FinDist.charges_of_mem_support hm₁)
  obtain ⟨hs₂, hmv₂, -⟩ :=
    W₂.toEventGameForm.moveLaw_charges hσ₂ (FinDist.charges_of_mem_support hm₂)
  have hw₁ := h₁.wp_iff m₁.src (m₁.e, m₁.y) hmv₁.1
  have hw₂ := h₂.wp_iff m₂.src (m₂.e, m₂.y) hmv₂.1
  have hd₁ := h₁.stage_next m₁ hmv₁
  have hd₂ := h₂.stage_next m₂ hmv₂
  rw [hs₁] at hw₁ hd₁
  rw [hs₂] at hw₂ hd₂
  have hwp : G.wp (Move.domRFPair (m₁, m₂)).e (Move.domRFPair (m₁, m₂)).y
      = (W₁.wp m₁.e m₁.y && W₂.wp m₂.e m₂.y) := rfl
  by_cases hk : stage₁ x.1 = humans₁.length + 1
  · have e₁ : W₁.wp m₁.e m₁.y = true := hw₁.2 hk
    have e₂ : W₂.wp m₂.e m₂.y = true := hw₂.2 (by rw [← hx, hk, hn])
    rw [hwp, e₁, e₂]
    simp only [Bool.and_self, ↓reduceIte]
    exact (Meas.domRFPair_pure _ _).symm
  · have e₁ : W₁.wp m₁.e m₁.y = false := Bool.eq_false_iff.2 fun h => hk (hw₁.1 h)
    have hk₂ : ¬ stage₂ x.2 = humans₂.length + 1 := by rw [← hx, ← hn]; exact hk
    have e₂ : W₂.wp m₂.e m₂.y = false := Bool.eq_false_iff.2 fun h => hk₂ (hw₂.1 h)
    rw [hwp, e₁, e₂]
    simp only [Bool.and_self, Bool.false_eq_true, ↓reduceIte]
    simp only [hk, ↓reduceIte] at hd₁
    simp only [hk₂, ↓reduceIte] at hd₂
    have hr₁ := h₁.gameWF.rank_lt m₁ hmv₁
    have hr₂ := h₂.gameWF.rank_lt m₂ hmv₂
    rw [hs₁] at hr₁
    rw [hs₂] at hr₂
    exact ih _ (by rw [← hN]; exact Nat.add_lt_add hr₁ hr₂) (m₁.dst, m₂.dst)
      (by rw [hd₁, hd₂, hx]) rfl

/-- **Independence, for the predicate, over a commutative semiring** (the repair of
`IsRound.ProdNextWaypointAt` of `Trial/Power/Operations.lean`, ruling 112; the statement is
that one with `[CommSemiring K]` for `[Semiring K]`): at a pair of states at which rounds start,
and under a product of profiles that are policies, the kernel of the waypoint chain of the
product is the product of the two kernels.  In a formula:
`N_{1×2}((x₁, x₂), ·) = N₁(x₁, ·) ⊗ N₂(x₂, ·)` with `N` the kernel of the waypoint chain
(`nextWaypointAt`) under the weight 1, the product side under the lift of `π₁.prod π₂`.
Status: proved (Phase A, plan task 3.8 (b)).

* `S₁`, `S₂`: the signatures of the two world models
* `Γ₁`, `Γ₂`: their goal labels, which are also the aims
* `X₁`, `X₂`: their states
* `K`: the scalars
* `[CommSemiring K]`, `[PartialOrder K]`: commutative arithmetic and the order of the laws
* `W₁`, `W₂`: the two world models
* `H₁`, `H₂`: their records, with goal sets of state-set goals
* `r₁`, `r₂`: the robots
* `humans₁`, `humans₂`: the players of a round of each, in the order of their sub-moves
* `stage₁`, `stage₂`: the number of sub-moves made in the round of each state
* `μ`: the matching of the movers of the first with those of the second
* `h₁`, `h₂`: both are in the Round domain (`IsRound`) with these witnesses
* `hn`: the two have the same number of players in a round
* `hμ`: the owners of simultaneous draws are matched by `μ` (`OwnersMatch`)
* `π₁`, `π₂`: the profiles of the two
* `hπ₁`, `hπ₂`: both are policies
* `x₁`, `x₂`: the two states
* `hx₁`, `hx₂`: rounds start at both (stage 0)

The result is that equation of finite measures on `X₁ × X₂`. -/
theorem IsRound.prod_nextWaypointAt_comm {S₁ S₂ : GameSig} {Γ₁ Γ₂ X₁ X₂ K : Type}
    [CommSemiring K] [PartialOrder K] {W₁ : WorldModel S₁ X₁ K}
    {H₁ : HumanModel S₁ (GoalSet Γ₁ Γ₁ X₁ K) Γ₁ X₁ K}
    {W₂ : WorldModel S₂ X₂ K} {H₂ : HumanModel S₂ (GoalSet Γ₂ Γ₂ X₂ K) Γ₂ X₂ K}
    {r₁ : S₁.M} {r₂ : S₂.M} {humans₁ : List S₁.M} {humans₂ : List S₂.M}
    {stage₁ : X₁ → ℕ} {stage₂ : X₂ → ℕ} {μ : S₁.M → S₂.M}
    (h₁ : IsRound W₁ H₁ r₁ humans₁ stage₁) (h₂ : IsRound W₂ H₂ r₂ humans₂ stage₂)
    (hn : humans₁.length = humans₂.length)
    (hμ : W₁.toEventGameForm.OwnersMatch W₂.toEventGameForm μ stage₁ stage₂)
    {π₁ : Profile S₁ K} {π₂ : Profile S₂ K} (hπ₁ : π₁.IsPolicy) (hπ₂ : π₂.IsPolicy)
    {x₁ : X₁} {x₂ : X₂}
    (hx₁ : stage₁ x₁ = 0) (hx₂ : stage₂ x₂ = 0) :
    (W₁.toEventGameForm.syncProd W₂.toEventGameForm μ stage₁ stage₂).nextWaypointAt (fun _ => 1)
        ((W₁.toEventGameForm.syncProd W₂.toEventGameForm μ stage₁ stage₂).lift (π₁.prod π₂))
        (x₁, x₂)
      = Meas.bind (W₁.nextWaypointAt (fun _ => 1) (W₁.lift π₁) x₁) fun z₁ =>
          Meas.map (fun z₂ => (z₁, z₂)) (W₂.nextWaypointAt (fun _ => 1) (W₂.lift π₂) x₂) :=
  h₁.domRF_prod_nextWaypointAt_of_stage h₂ hn hμ hπ₁.onMenu hπ₂.onMenu (x₁, x₂)
    (hx₁.trans hx₂.symm)

end RoundDomain

end SafeAgents
