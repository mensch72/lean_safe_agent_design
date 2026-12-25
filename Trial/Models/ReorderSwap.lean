import Trial.Models.ReorderChain

/-!
# Trial: models that differ by swapped pairs, and their waypoint chains (plan task 4.4)

**The swap of two hidden sub-moves, general form** (`IsHiddenSwapAt`).  In `G` a sub-move of type
`e₁` and then one of type `e₂` are played at `z`, in `G'` the other way round; the composed landing
law of the pair given the two actions (`pairLaw`) is the same, and so is the joint law of the two
actions (`jointLaw`), which each model writes move by move in its own order.  This is the explicit
correspondence of the policies.  If the movers act independently, it says that each has the same law
in both orders; a correlated joint policy (plan, design principle 1) is allowed.  The first sub-move
may land at random, so a hidden chance move can be one of the two.  `IsSwapAt` of
`Trial/Models/Reorder.lean`, with independent movers and a middle state that is a function of the
first action, is a special case (`IsSwapAt.isHiddenSwapAt`).

**Swaps on a set of common states** (`IsSwapOn`).  At each state of a set `C` two models take the
same step (`IsSameStepAt`) or differ by a swapped pair, and are back in `C` afterwards.  The middle
states of a pair need not be in `C`: there the two models may be in different places.

By induction on the rank, every linear metric that reads the model at its waypoints only
(`waypointValue`) agrees on `C` (`IsSwapOn.waypointValue_eq`).  The next-waypoint kernel is the
case `r = δ`, `k = 0`, so the kernels agree on `C` and `C` is closed under them; hence the laws of
the waypoint chain agree (`IsSwapOn.waypointChain_eq`, `IsSwapOn.waypointPath_eq`).  The hypothesis
`hcont` of `IsSwapAt.nextWaypointAt_eq` is not needed here: it is the induction hypothesis at the
landing states, whose rank is smaller.  The case of one swapped pair is
`IsSwapAt.waypointChain_eq`.

No invariance is claimed for responsibility (plan 4.4; ruling 53).
-/

namespace SafeAgents

namespace EventGameForm

variable {S : GameSig} {X K V : Type}

/-! ### Linear metrics that read the model at its waypoints only -/

section Value

variable [Semiring K] [AddCommMonoid V] [Module K V]

/-- **A linear metric that reads the model at its waypoints only**: a waypoint move contributes
`r` of its landing state and passes on the value there with the factor `k` of that state; a hidden
sub-move contributes nothing and passes on the value unchanged; terminal states contribute `cont`.
In a formula `V(x) = 1[x terminal] cont(x) + ∑_m P(m) w(m) (wp(m) ? r(z) + k(z) V(z) : V(z))` with
`z` the landing state of `m`.  It is the library's `linValue` with such contributions and factors;
the next-waypoint kernel has this form (`nextWaypointAt_eq_waypointValue`).

* `S`, `X`, `K`, `V`: the signature, the states, the scalars and the values
* `[Semiring K]`, `[AddCommMonoid V]`, `[Module K V]`: `V` is a module over `K`
* `G`: the event game form
* `w`: the weight of each move
* `σ`: the state policy
* `r`: the contribution of a waypoint, by its state
* `k`: the factor on the value of a waypoint, by its state
* `cont`: the continuation value at terminal states

The result is the value function, from the states to `V`. -/
noncomputable def waypointValue (G : EventGameForm S X K) (w : Move S X → K)
    (σ : StatePolicy S X K) (r : X → V) (k : X → K) (cont : X → V) : X → V :=
  G.linValue w σ (fun m => if G.wp m.e m.y then r m.dst else 0)
    (fun m => if G.wp m.e m.y then k m.dst else 1) cont

/-- the defining equation of a linear metric that reads the model at its waypoints only

* `S`, `X`, `K`, `V`: the signature, the states, the scalars and the values
* `[Semiring K]`, `[AddCommMonoid V]`, `[Module K V]`: `V` is a module over `K`
* `G`: the event game form
* `hG`: every move lowers the rank
* `w`: the weight of each move
* `σ`: the state policy
* `hσ`: it charges only actions of the menus
* `r`, `k`, `cont`: the contribution and the factor of a waypoint, the value at terminal states
* `x`: the state

The result is `V(x) = 1[x terminal] cont(x) + E_m[wp(m) ? r(z) + k(z) • V(z) : V(z)]`, the move `m`
drawn from `moveLawAt w σ x`, with `z = m.dst`. -/
theorem waypointValue_eq (G : EventGameForm S X K) (hG : G.RankLaw) (w : Move S X → K)
    (σ : StatePolicy S X K) (hσ : σ.OnMenu G) (r : X → V) (k : X → K) (cont : X → V) (x : X) :
    G.waypointValue w σ r k cont x
      = (if G.isTerminal x then cont x else 0) + (G.moveLawAt w σ x).expect fun m =>
          if G.wp m.e m.y then r m.dst + k m.dst • G.waypointValue w σ r k cont m.dst
          else G.waypointValue w σ r k cont m.dst := by
  unfold waypointValue
  rw [G.linValue_eq hG w σ hσ]
  congr 2
  funext m
  split_ifs <;> simp

/-- the next-waypoint kernel is the linear metric with the point mass as contribution and no
continuation

* `S`, `X`, `K`: the signature, the states and the scalars
* `[Semiring K]`: the scalars form a semiring
* `G`, `w`, `σ`: the event game form, the weight of each move and the state policy

The result is `G.nextWaypointAt w σ = G.waypointValue w σ δ 0 0`. -/
theorem nextWaypointAt_eq_waypointValue (G : EventGameForm S X K) (w : Move S X → K)
    (σ : StatePolicy S X K) :
    G.nextWaypointAt w σ = G.waypointValue w σ Meas.pure (fun _ => 0) (fun _ => 0) := rfl

/-- an expectation under the next-waypoint kernel is the linear metric without continuation

* `S`, `X`, `K`, `V`: the signature, the states, the scalars and the values
* `[Semiring K]`, `[AddCommMonoid V]`, `[Module K V]`: `V` is a module over `K`
* `G`: the event game form
* `hG`: every move lowers the rank
* `w`: the weight of each move
* `σ`: the state policy
* `hσ`: it charges only actions of the menus
* `f`: the integrand
* `x`: the state

The result is `(G.nextWaypointAt w σ x).expect f = G.waypointValue w σ f 0 0 x`. -/
theorem expect_nextWaypointAt (G : EventGameForm S X K) (hG : G.RankLaw) (w : Move S X → K)
    (σ : StatePolicy S X K) (hσ : σ.OnMenu G) (f : X → V) (x : X) :
    (G.nextWaypointAt w σ x).expect f
      = G.waypointValue w σ f (fun _ => 0) (fun _ => 0) x := by
  obtain ⟨N, hN⟩ : ∃ N, G.rank x = N := ⟨_, rfl⟩
  induction N using Nat.strong_induction_on generalizing x with
  | _ N ih =>
    rw [G.nextWaypointAt_eq hG w σ hσ x, G.waypointValue_eq hG w σ hσ]
    simp only [ite_self, zero_add, zero_smul, add_zero]
    rw [← FinDist.expect_toFinsupp, ← FinDist.expect_toFinsupp, ← Meas.bind_eq_expect,
      Meas.expect_bind]
    apply Meas.expect_congr
    intro m hm
    have hmove := G.moveLawAt_charges hσ (FinDist.charges_of_mem_support hm)
    have hlt := hG m hmove.2.1
    rw [hmove.1, hN] at hlt
    split_ifs
    · simp
    · exact ih _ hlt _ rfl

end Value

/-! ### Two models that take the same step at a state -/

section SameStep

variable [Semiring K]

/-- **two models take the same step at `x`**: they agree on whether `x` is terminal, the weighted
law of one move from `x` is the same, and so are the waypoint flags of the moves it charges.  This
is less than equality of the data at `x` (`IsSameStepAt.of_data`).

* `S`, `X`, `K`: the signature, the states and the scalars
* `[Semiring K]`: the sums and products of weights
* `G`, `G'`: the two event game forms
* `σ`, `σ'`: their state policies
* `w`, `w'`: their weights of moves
* `x`: the state

The result is the proposition that the three clauses below hold. -/
structure IsSameStepAt (G G' : EventGameForm S X K) (σ σ' : StatePolicy S X K)
    (w w' : Move S X → K) (x : X) : Prop where
  /-- `x` is terminal in both models or in neither -/
  term : G.isTerminal x = G'.isTerminal x
  /-- the weighted laws of one move from `x` are the same measure -/
  law : (G.moveLawAt w σ x).toFinsupp = (G'.moveLawAt w' σ' x).toFinsupp
  /-- the moves that are charged have the same waypoint flag -/
  wp : ∀ m ∈ (G.moveLawAt w σ x).toFinsupp.support, G.wp m.e m.y = G'.wp m.e m.y

variable {G G' : EventGameForm S X K} {σ σ' : StatePolicy S X K} {w w' : Move S X → K} {x : X}

/-- **equality of the data at `x` gives the same step at `x`**: the same draw of the event, and at
the pairs `(e, y)` it charges the same policy, landing laws, flags and weights

* `S`, `X`, `K`: the signature, the states and the scalars
* `[Semiring K]`: the sums and products of weights
* `G`, `G'`: the two event game forms
* `σ`, `σ'`: their state policies
* `w`, `w'`: their weights of moves
* `x`: the state
* `hpre`: the draws at `x` are the same
* `hσ`, `hland`, `hwp`, `hw`: at a charged pair `(e, y)` the policies, the landing laws, the flags
  and the weights of the moves from `x` are the same

The result is `IsSameStepAt G G' σ σ' w w' x`. -/
theorem IsSameStepAt.of_data (hpre : G.pre x = G'.pre x)
    (hσ : ∀ e y, (G.pre x).Charges (e, y) → σ e y = σ' e y)
    (hland : ∀ e y a, (G.pre x).Charges (e, y) → G.land e y a = G'.land e y a)
    (hwp : ∀ e y, (G.pre x).Charges (e, y) → G.wp e y = G'.wp e y)
    (hw : ∀ e y a x', (G.pre x).Charges (e, y) → w ⟨x, e, y, a, x'⟩ = w' ⟨x, e, y, a, x'⟩) :
    IsSameStepAt G G' σ σ' w w' x where
  term := by simp only [isTerminal, hpre]
  law := by
    unfold FinDist.toFinsupp
    simp only [moveLawAt, moveLaw, FinDist.expect_reweight, FinDist.expect_bind,
      FinDist.expect_map]
    rw [← hpre]
    refine FinDist.expect_congr _ _ _ fun p hp hp0 => ?_
    have hc : (G.pre x).Charges (p.1.1, p.1.2) := ⟨p.2, hp, hp0⟩
    simp only [hσ _ _ hc, hland _ _ _ hc, hw _ _ _ _ hc]
  wp := by
    intro m hm
    obtain ⟨p, hp, h1⟩ := FinDist.Charges.of_bind
      (FinDist.charges_reweight (FinDist.charges_of_mem_support hm))
    obtain ⟨a, _, h2⟩ := FinDist.Charges.of_bind h1
    obtain ⟨x', _, rfl⟩ := FinDist.charges_map_iff.1 h2
    exact hwp _ _ hp

end SameStep

/-! ### A swapped pair of hidden sub-moves -/

section Swap

variable [CommSemiring K]

/-- **the composed landing law of a pair of sub-moves**, given the two actions: the first sub-move
lands at a middle state `y`, the second lands from `y`, and each landing is weighted by the product
of the weights of the two sub-moves.  In a formula, the weight of `x'` is
`∑_y L_{e₁}(z, a₁; y) L_{e₂}(y, a₂; x') w(z, e₁, z, a₁, y) w(y, e₂, y, a₂, x')`.

* `S`, `X`, `K`: the signature, the states and the scalars
* `[CommSemiring K]`: weights commute
* `G`: the event game form
* `w`: the weight of each move
* `z`: the state where the pair starts
* `e₁`, `e₂`: the types of the first and of the second sub-move
* `a₁`, `a₂`: their actions

The result is a weighted list of states. -/
def pairLaw (G : EventGameForm S X K) (w : Move S X → K) (z : X) (e₁ e₂ : S.E) (a₁ a₂ : S.A) :
    FinDist K X :=
  (G.land e₁ z a₁).bind fun y =>
    (G.land e₂ y a₂).reweight fun x' => w ⟨z, e₁, z, a₁, y⟩ * w ⟨y, e₂, y, a₂, x'⟩

/-- **the joint law of the two actions of a pair**, written move by move: the first action is drawn,
then the second from a law that may depend on the first

* `S`, `K`: the signature and the scalars
* `[CommSemiring K]`: weights commute
* `ρ₁`: the law of the first action
* `ρ₂`: the law of the second action, given the first

The result is a weighted list of pairs of actions, the first action first. -/
def jointLaw (ρ₁ : FinDist K S.A) (ρ₂ : S.A → FinDist K S.A) : FinDist K (S.A × S.A) :=
  ρ₁.bind fun a₁ => (ρ₂ a₁).map fun a₂ => (a₁, a₂)

/-- independent actions have the same joint law in either order

* `S`, `K`: the signature and the scalars
* `[CommSemiring K]`: weights commute
* `ρ₁`, `ρ₂`: the laws of the two actions

The result is the equality of the two joint laws as measures, up to the order of the pair. -/
theorem jointLaw_const (ρ₁ ρ₂ : FinDist K S.A) :
    (jointLaw ρ₁ fun _ => ρ₂).toFinsupp
      = ((jointLaw ρ₂ fun _ => ρ₁).map Prod.swap).toFinsupp := by
  unfold FinDist.toFinsupp
  simp only [jointLaw, FinDist.expect_bind, FinDist.expect_map, Prod.swap_prod_mk]
  exact FinDist.expect_comm _ _ _

/-- a pair of actions with a non-zero weight in the joint law consists of actions charged by the
two laws

* `S`, `K`: the signature and the scalars
* `[CommSemiring K]`: weights commute
* `ρ₁`, `ρ₂`: the law of the first action, and that of the second given the first
* `p`, `hp`: a pair of actions in the support of their joint law

The result is that `ρ₁` charges `p.1` and `ρ₂ p.1` charges `p.2`. -/
theorem charges_of_jointLaw {ρ₁ : FinDist K S.A} {ρ₂ : S.A → FinDist K S.A} {p : S.A × S.A}
    (hp : p ∈ (jointLaw ρ₁ ρ₂).toFinsupp.support) :
    ρ₁.Charges p.1 ∧ (ρ₂ p.1).Charges p.2 := by
  obtain ⟨a₁, h₁, h⟩ := FinDist.Charges.of_bind (FinDist.charges_of_mem_support hp)
  obtain ⟨a₂, h₂, rfl⟩ := FinDist.charges_map_iff.1 h
  exact ⟨h₁, h₂⟩

/-- **a pair of sub-moves whose first one is hidden**: `e₁` is drawn at `z` without a waypoint;
wherever an action of its menu leads, `e₂` is drawn there, with the same waypoint flag, and its
action is drawn from a law that depends at most on the first action.  With a constant `ρ₂` the
second mover sees nothing of the first sub-move; otherwise the pair plays a joint law of the two
actions, written move by move.

* `S`, `X`, `K`: the signature, the states and the scalars
* `[CommSemiring K]`: weights commute
* `G`: the event game form
* `σ`: the state policy
* `z`: the state where the pair starts
* `e₁`, `e₂`: the types of the first and of the second sub-move
* `ρ₂`: the law of the action of the second sub-move, given the first action
* `last`: the waypoint flag of the second sub-move

The result is the proposition that the clauses below hold. -/
structure IsHiddenPairAt (G : EventGameForm S X K) (σ : StatePolicy S X K) (z : X) (e₁ e₂ : S.E)
    (ρ₂ : S.A → FinDist K S.A) (last : Bool) : Prop where
  /-- `e₁` is drawn at `z` -/
  pre : G.pre z = FinDist.pure (e₁, z)
  /-- the first sub-move is hidden -/
  wp : G.wp e₁ z = false
  /-- `e₂` is drawn wherever the first sub-move leads -/
  pre₂ : ∀ a₁ ∈ G.menuAt e₁ z, ∀ y, (G.land e₁ z a₁).Charges y → G.pre y = FinDist.pure (e₂, y)
  /-- the flag of the second sub-move -/
  wp₂ : ∀ a₁ ∈ G.menuAt e₁ z, ∀ y, (G.land e₁ z a₁).Charges y → G.wp e₂ y = last
  /-- the law of the second action depends at most on the first action -/
  pol₂ : ∀ a₁ ∈ G.menuAt e₁ z, ∀ y, (G.land e₁ z a₁).Charges y → σ e₂ y = ρ₂ a₁

/-- **`G'` is `G` with two adjacent hidden sub-moves swapped at `z`**, general form (a relation
between models with their policies and weights; ruling 107).  In `G` the pair is `e₁`, `e₂`, in `G'`
it is `e₂`, `e₁`.  The policies correspond by the joint law of the two actions, which is the same in
both models; and the composed landing law of the pair given the two actions is the same.  The first
sub-move may land at random (a hidden chance move).

* `S`, `X`, `K`: the signature, the states and the scalars
* `[CommSemiring K]`: weights commute
* `G`, `G'`: the two event game forms
* `σ`, `σ'`: their state policies
* `w`, `w'`: their weights of moves
* `z`: the state where the pair starts
* `e₁`, `e₂`: the event types, in the order of `G`
* `ρ₂`: in `G`, the law of the action of `e₂` given that of `e₁`
* `ρ₁`: in `G'`, the law of the action of `e₁` given that of `e₂`
* `last`: the waypoint flag of the second sub-move, the same in both models

The result is the proposition that the clauses below hold. -/
structure IsHiddenSwapAt (G G' : EventGameForm S X K) (σ σ' : StatePolicy S X K)
    (w w' : Move S X → K) (z : X) (e₁ e₂ : S.E) (ρ₂ ρ₁ : S.A → FinDist K S.A) (last : Bool) :
    Prop where
  /-- in `G` the pair is `e₁`, `e₂` -/
  fst : IsHiddenPairAt G σ z e₁ e₂ ρ₂ last
  /-- in `G'` the pair is `e₂`, `e₁` -/
  snd : IsHiddenPairAt G' σ' z e₂ e₁ ρ₁ last
  /-- the joint laws of the two actions are the same measure -/
  pol : (jointLaw (σ e₁ z) ρ₂).toFinsupp = ((jointLaw (σ' e₂ z) ρ₁).map Prod.swap).toFinsupp
  /-- the composed landing laws of the pair are the same measure -/
  law : ∀ a₁ ∈ G.menuAt e₁ z, ∀ a₂ ∈ G'.menuAt e₂ z,
    (G.pairLaw w z e₁ e₂ a₁ a₂).toFinsupp = (G'.pairLaw w' z e₂ e₁ a₂ a₁).toFinsupp

variable {G G' : EventGameForm S X K} {σ σ' : StatePolicy S X K} {w w' : Move S X → K}

/-- the pairs of actions with a non-zero weight are charged in both orders

* `S`, `X`, `K`: the signature, the states and the scalars
* `[CommSemiring K]`: weights commute
* `G`, `G'`, `σ`, `σ'`, `w`, `w'`: the two models with their policies and weights
* `z`, `e₁`, `e₂`, `ρ₂`, `ρ₁`, `last`: the start, the types, the conditional laws and the flag
* `h`: the swap relation
* `p`, `hp`: a pair of actions in the support of the joint law of `G`

The result is that `(p.2, p.1)` is in the support of the joint law of `G'`. -/
theorem IsHiddenSwapAt.swap_mem {z : X} {e₁ e₂ : S.E} {ρ₂ ρ₁ : S.A → FinDist K S.A}
    {last : Bool} (h : IsHiddenSwapAt G G' σ σ' w w' z e₁ e₂ ρ₂ ρ₁ last) {p : S.A × S.A}
    (hp : p ∈ (jointLaw (σ e₁ z) ρ₂).toFinsupp.support) :
    p.swap ∈ (jointLaw (σ' e₂ z) ρ₁).toFinsupp.support := by
  classical
  rw [h.pol, FinDist.toFinsupp_map] at hp
  obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hp)
  simpa using hq

/-- the swap with independent movers and deterministic middle states (`IsSwapAt`) is a case of the
general one

* `S`, `X`, `K`: the signature, the states and the scalars
* `[CommSemiring K]`: weights commute
* `G`, `G'`, `σ`, `σ'`, `w`, `w'`: the two models with their policies and weights
* `z`, `d`: the state where the pair starts and the data of the swap
* `h`: the swap relation

The result is the general swap relation for the event types and the flag of `d`. -/
theorem IsSwapAt.isHiddenSwapAt {z : X} {d : SwapData S X K}
    (h : IsSwapAt G G' σ σ' w w' z d) :
    IsHiddenSwapAt G G' σ σ' w w' z d.e₁ d.e₂ (fun _ => σ' d.e₂ z) (fun _ => σ d.e₁ z)
      d.last where
  fst := by
    refine ⟨h.pre, h.wp₁, fun a₁ _ y hy => ?_, fun a₁ _ y hy => ?_, fun a₁ _ y hy => ?_⟩ <;>
      rw [h.land₁] at hy <;> rw [FinDist.Charges.of_pure hy]
    exacts [h.pre₂ a₁, h.wp₂ a₁, h.pol₂ a₁]
  snd := by
    refine ⟨h.pre', h.wp₁', fun a₂ _ y hy => ?_, fun a₂ _ y hy => ?_, fun a₂ _ y hy => ?_⟩ <;>
      rw [h.land₁'] at hy <;> rw [FinDist.Charges.of_pure hy]
    exacts [h.pre₂' a₂, h.wp₂' a₂, h.pol₁ a₂]
  pol := jointLaw_const _ _
  law a₁ _ a₂ _ := by
    unfold FinDist.toFinsupp
    simp only [pairLaw, h.land₁, h.land₁', h.land₂, h.land₂', h.weight, FinDist.expect_bind,
      FinDist.expect_pure, FinDist.expect_reweight]

/-- the landing states of a pair have a smaller rank than the state where it starts

* `S`, `X`, `K`: the signature, the states and the scalars
* `[CommSemiring K]`: weights commute
* `G`, `σ`, `w`: the model with its policy and weight
* `z`, `e₁`, `e₂`, `ρ₂`, `last`: the start, the types, the law of the second action given the
  first, and the flag
* `hG`: every move of `G` lowers the rank
* `hσ`: `σ` charges only actions of the menus
* `h`: the pair is played at `z`
* `a₁`, `a₂`, `ha₁`, `ha₂`: actions charged by the two laws
* `x'`, `hx'`: a landing state charged after them

The result is `G.rank x' < G.rank z`. -/
theorem IsHiddenPairAt.rank_lt {z : X} {e₁ e₂ : S.E} {ρ₂ : S.A → FinDist K S.A} {last : Bool}
    (hG : G.RankLaw) (hσ : σ.OnMenu G) (h : IsHiddenPairAt G σ z e₁ e₂ ρ₂ last) {a₁ a₂ : S.A}
    (ha₁ : (σ e₁ z).Charges a₁) (ha₂ : (ρ₂ a₁).Charges a₂) {x' : X}
    (hx' : (G.pairLaw w z e₁ e₂ a₁ a₂).Charges x') : G.rank x' < G.rank z := by
  obtain ⟨y, hy, hx⟩ := FinDist.Charges.of_bind hx'
  have hx := FinDist.charges_reweight hx
  have : Nontrivial K := by
    obtain ⟨c, _, hc0⟩ := hx
    exact ⟨⟨c, 0, hc0⟩⟩
  have hm := hσ _ _ _ ha₁
  have h1 := hG ⟨z, e₁, z, a₁, y⟩ ⟨by rw [h.pre]; exact FinDist.charges_pure _, hm, hy⟩
  have h2 := hG ⟨y, e₂, y, a₂, x'⟩ ⟨by rw [h.pre₂ _ hm _ hy]; exact FinDist.charges_pure _,
    hσ _ _ _ (by rw [h.pol₂ _ hm _ hy]; exact ha₂), hx⟩
  exact lt_trans h2 h1

/-- **`G'` arises from `G` by swaps of adjacent hidden sub-moves on the set `C` of common states**
(a relation between models with their policies and weights; ruling 107).  At each state of `C` one
of two things holds: both models take the same step and land in `C`; or the two models differ there
by a swapped pair (`IsHiddenSwapAt`) and are back in `C` after the pair.  `C` need not contain the
middle states of a pair, where the two models may be in different places.  The pair may start at a
waypoint or at a hidden state inside an event.

* `S`, `X`, `K`: the signature, the states and the scalars
* `[CommSemiring K]`: weights commute
* `C`: the set of common states
* `G`, `G'`: the two event game forms
* `σ`, `σ'`: their state policies
* `w`, `w'`: their weights of moves

The result is the proposition that this holds at every state of `C`. -/
def IsSwapOn (C : X → Prop) (G G' : EventGameForm S X K) (σ σ' : StatePolicy S X K)
    (w w' : Move S X → K) : Prop :=
  ∀ x, C x →
    (IsSameStepAt G G' σ σ' w w' x ∧
      ∀ m ∈ (G.moveLawAt w σ x).toFinsupp.support, C m.dst) ∨
    ∃ e₁ e₂ ρ₂ ρ₁ last, IsHiddenSwapAt G G' σ σ' w w' x e₁ e₂ ρ₂ ρ₁ last ∧
      ∀ p ∈ (jointLaw (σ e₁ x) ρ₂).toFinsupp.support,
        ∀ x' ∈ (G.pairLaw w x e₁ e₂ p.1 p.2).toFinsupp.support, C x'

variable [AddCommMonoid V] [Module K V]

/-- **a pair of hidden sub-moves acts by one composed kernel**: the value where the pair starts is
the expectation over the two actions, by their joint law, and over the composed landing law

* `S`, `X`, `K`, `V`: the signature, the states, the scalars and the values
* `[CommSemiring K]`, `[AddCommMonoid V]`, `[Module K V]`: `V` is a module over `K`
* `G`, `σ`: the model with its policy
* `z`, `e₁`, `e₂`, `ρ₂`, `last`: the start, the types, the law of the second action given the
  first, and the flag
* `hG`: the rank law
* `hσ`: the policy charges only actions of the menus
* `h`: the pair is played at `z`
* `w`: the weight of each move
* `r`, `k`, `cont`: the contribution and the factor of a waypoint, the value at terminal states

The result is the equation of the value `V` at `z`: `V(z) = E_{(a₁, a₂)} E_{x'}[F(x')]` with
`F(x') = r(x') + k(x') • V(x')` if the pair ends with a waypoint and `F(x') = V(x')` otherwise. -/
theorem IsHiddenPairAt.waypointValue_eq {z : X} {e₁ e₂ : S.E} {ρ₂ : S.A → FinDist K S.A}
    {last : Bool} (hG : G.RankLaw) (hσ : σ.OnMenu G) (h : IsHiddenPairAt G σ z e₁ e₂ ρ₂ last)
    (w : Move S X → K) (r : X → V) (k : X → K) (cont : X → V) :
    G.waypointValue w σ r k cont z
      = (jointLaw (σ e₁ z) ρ₂).expect fun p => (G.pairLaw w z e₁ e₂ p.1 p.2).expect fun x' =>
          if last = true then r x' + k x' • G.waypointValue w σ r k cont x'
          else G.waypointValue w σ r k cont x' := by
  have hz : G.isTerminal z = false := by simp [isTerminal, h.pre, FinDist.pure]
  rw [G.waypointValue_eq hG w σ hσ r k cont z, hz]
  simp only [moveLawAt, moveLaw, h.pre, h.wp, FinDist.expect_reweight, FinDist.expect_bind,
    FinDist.expect_pure, FinDist.expect_map, Bool.false_eq_true, ite_false, zero_add, jointLaw]
  refine FinDist.expect_congr _ _ _ fun p hp hp0 => ?_
  have ha := hσ e₁ z p.1 ⟨p.2, hp, hp0⟩
  simp only [pairLaw, FinDist.expect_bind, FinDist.expect_reweight]
  rw [FinDist.expect_comm]
  refine FinDist.expect_congr _ _ _ fun q hq hq0 => ?_
  have hy : (G.land e₁ z p.1).Charges q.1 := ⟨q.2, hq, hq0⟩
  have ht : G.isTerminal q.1 = false := by simp [isTerminal, h.pre₂ _ ha _ hy, FinDist.pure]
  rw [G.waypointValue_eq hG w σ hσ r k cont q.1, ht]
  simp only [moveLawAt, moveLaw, h.pre₂ _ ha _ hy, h.wp₂ _ ha _ hy, h.pol₂ _ ha _ hy,
    FinDist.expect_reweight, FinDist.expect_bind, FinDist.expect_pure, FinDist.expect_map,
    Bool.false_eq_true, ite_false, zero_add, FinDist.smul_expect, smul_smul]

/-- **invariance of the linear metrics that read the model at its waypoints only**: two models that
differ by swaps on `C` give the same value at every state of `C`.  The contributions, the factors
and the terminal values need to agree on `C` only.

* `S`, `X`, `K`, `V`: the signature, the states, the scalars and the values
* `[CommSemiring K]`, `[AddCommMonoid V]`, `[Module K V]`: `V` is a module over `K`
* `C`: the set of common states
* `G`, `G'`, `σ`, `σ'`, `w`, `w'`: the two models with their policies and weights
* `hG`, `hG'`: the rank laws
* `hσ`, `hσ'`: the policies charge only actions of the menus
* `h`: the models differ by swaps on `C`
* `r`, `r'`, `k`, `k'`, `cont`, `cont'`: the contributions and factors of a waypoint and the values
  at terminal states, for the two models
* `hr`, `hk`, `hc`: they agree on `C`
* `x`, `hx`: a state of `C`

The result is `G.waypointValue w σ r k cont x = G'.waypointValue w' σ' r' k' cont' x`. -/
theorem IsSwapOn.waypointValue_eq {C : X → Prop} (hG : G.RankLaw) (hG' : G'.RankLaw)
    (hσ : σ.OnMenu G) (hσ' : σ'.OnMenu G') (h : IsSwapOn C G G' σ σ' w w')
    {r r' : X → V} {k k' : X → K} {cont cont' : X → V} (hr : ∀ x, C x → r x = r' x)
    (hk : ∀ x, C x → k x = k' x) (hc : ∀ x, C x → cont x = cont' x) {x : X} (hx : C x) :
    G.waypointValue w σ r k cont x = G'.waypointValue w' σ' r' k' cont' x := by
  obtain ⟨N, hN⟩ : ∃ N, G.rank x = N := ⟨_, rfl⟩
  induction N using Nat.strong_induction_on generalizing x with
  | _ N ih =>
    rcases h x hx with ⟨hs, hland⟩ | ⟨e₁, e₂, ρ₂, ρ₁, last, hd, hland⟩
    · rw [G.waypointValue_eq hG w σ hσ, G'.waypointValue_eq hG' w' σ' hσ', hs.term, hc x hx]
      congr 1
      rw [← FinDist.expect_toFinsupp, ← FinDist.expect_toFinsupp, ← hs.law]
      apply Meas.expect_congr
      intro m hm
      have hmove := G.moveLawAt_charges hσ (FinDist.charges_of_mem_support hm)
      have hlt := hG m hmove.2.1
      rw [hmove.1, hN] at hlt
      rw [hs.wp m hm, hr _ (hland m hm), hk _ (hland m hm), ih _ hlt (hland m hm) rfl]
    · have e : (jointLaw (σ' e₂ x) ρ₁).expect (fun p => (G'.pairLaw w' x e₂ e₁ p.1 p.2).expect
          fun x' => if last = true then r' x' + k' x' • G'.waypointValue w' σ' r' k' cont' x'
            else G'.waypointValue w' σ' r' k' cont' x')
          = ((jointLaw (σ' e₂ x) ρ₁).map Prod.swap).toFinsupp.expect fun p =>
            (G'.pairLaw w' x e₂ e₁ p.2 p.1).expect
              fun x' => if last = true then r' x' + k' x' • G'.waypointValue w' σ' r' k' cont' x'
                else G'.waypointValue w' σ' r' k' cont' x' := by
        rw [FinDist.expect_toFinsupp, FinDist.expect_map]
        rfl
      rw [hd.fst.waypointValue_eq hG hσ w r k cont, hd.snd.waypointValue_eq hG' hσ' w' r' k' cont',
        e, ← hd.pol, ← FinDist.expect_toFinsupp]
      apply Meas.expect_congr
      intro p hp
      obtain ⟨ha₁, ha₂⟩ := charges_of_jointLaw hp
      have ha₂' : (σ' e₂ x).Charges p.2 := (charges_of_jointLaw (hd.swap_mem hp)).1
      rw [← FinDist.expect_toFinsupp, ← FinDist.expect_toFinsupp,
        ← hd.law _ (hσ _ _ _ ha₁) _ (hσ' _ _ _ ha₂')]
      apply Meas.expect_congr
      intro x' hx'
      have hC := hland p hp x' hx'
      have hlt := hd.fst.rank_lt hG hσ ha₁ ha₂ (FinDist.charges_of_mem_support hx')
      rw [hr _ hC, hk _ hC, ih _ (hN ▸ hlt) hC rfl]

/-! ### The waypoint chains of two models that differ by swaps -/

omit [AddCommMonoid V] [Module K V] in
/-- **the next-waypoint kernels of two models that differ by swaps on `C` agree on `C`**

* `S`, `X`, `K`: the signature, the states and the scalars
* `[CommSemiring K]`: weights commute
* `C`: the set of common states
* `G`, `G'`, `σ`, `σ'`, `w`, `w'`: the two models with their policies and weights
* `hG`, `hG'`: the rank laws
* `hσ`, `hσ'`: the policies charge only actions of the menus
* `h`: the models differ by swaps on `C`
* `x`, `hx`: a state of `C`

The result is `G.nextWaypointAt w σ x = G'.nextWaypointAt w' σ' x`. -/
theorem IsSwapOn.nextWaypointAt_eq {C : X → Prop} (hG : G.RankLaw) (hG' : G'.RankLaw)
    (hσ : σ.OnMenu G) (hσ' : σ'.OnMenu G') (h : IsSwapOn C G G' σ σ' w w') {x : X} (hx : C x) :
    G.nextWaypointAt w σ x = G'.nextWaypointAt w' σ' x := by
  rw [G.nextWaypointAt_eq_waypointValue, G'.nextWaypointAt_eq_waypointValue]
  exact h.waypointValue_eq (V := Meas K X) (r := Meas.pure) (r' := Meas.pure)
    (k := fun _ => 0) (k' := fun _ => 0) (cont := fun _ => 0) (cont' := fun _ => 0)
    hG hG' hσ hσ' (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) hx

omit [AddCommMonoid V] [Module K V] in
/-- the set of common states is closed under the next-waypoint kernel: the waypoints that follow a
common state are common states

* `S`, `X`, `K`: the signature, the states and the scalars
* `[CommSemiring K]`: weights commute
* `C`: the set of common states
* `G`, `G'`, `σ`, `σ'`, `w`, `w'`: the two models with their policies and weights
* `hG`, `hG'`: the rank laws
* `hσ`, `hσ'`: the policies charge only actions of the menus
* `h`: the models differ by swaps on `C`

The result is `G.WaypointClosed w σ C`. -/
theorem IsSwapOn.waypointClosed {C : X → Prop} (hG : G.RankLaw) (hG' : G'.RankLaw)
    (hσ : σ.OnMenu G) (hσ' : σ'.OnMenu G') (h : IsSwapOn C G G' σ σ' w w') :
    G.WaypointClosed w σ C := by
  classical
  intro x hx y hy
  by_contra hCy
  have h1 : G.nextWaypointAt w σ x
      = (G'.nextWaypointAt w' σ' x).expect fun z => if C z then Meas.pure z else 0 := by
    rw [G'.expect_nextWaypointAt hG' w' σ' hσ', G.nextWaypointAt_eq_waypointValue]
    exact h.waypointValue_eq (V := Meas K X) (r := Meas.pure)
      (r' := fun z => if C z then Meas.pure z else 0) (k := fun _ => 0) (k' := fun _ => 0)
      (cont := fun _ => 0) (cont' := fun _ => 0) hG hG' hσ hσ' (fun z hz => by simp [hz])
      (fun _ _ => rfl) (fun _ _ => rfl) hx
  rw [Finsupp.mem_support_iff, h1, ← Meas.bind_eq_expect, Meas.bind_apply] at hy
  apply hy
  rw [Meas.expect_congr (g := fun _ => (0 : K))]
  · simp [Meas.expect]
  · intro a _
    by_cases ha : C a
    · have hay : a ≠ y := fun e => hCy (e ▸ ha)
      simp [ha, Meas.pure, hay]
    · simp [ha]

omit [AddCommMonoid V] [Module K V] in
/-- **invariance of the waypoint chain under swaps of adjacent sub-moves**: two models that differ
by swaps on `C` have the same law of the `n`-th waypoint from every state of `C`

* `S`, `X`, `K`: the signature, the states and the scalars
* `[CommSemiring K]`: weights commute
* `C`: the set of common states
* `G`, `G'`, `σ`, `σ'`, `w`, `w'`: the two models with their policies and weights
* `hG`, `hG'`: the rank laws
* `hσ`, `hσ'`: the policies charge only actions of the menus
* `h`: the models differ by swaps on `C`
* `n`: the number of waypoints
* `x`, `hx`: the start state, in `C`

The result is `G.waypointChain w σ n x = G'.waypointChain w' σ' n x`. -/
theorem IsSwapOn.waypointChain_eq {C : X → Prop} (hG : G.RankLaw) (hG' : G'.RankLaw)
    (hσ : σ.OnMenu G) (hσ' : σ'.OnMenu G') (h : IsSwapOn C G G' σ σ' w w') (n : ℕ) {x : X}
    (hx : C x) : G.waypointChain w σ n x = G'.waypointChain w' σ' n x :=
  waypointChain_congr (h.waypointClosed hG hG' hσ hσ')
    (fun _ hy => h.nextWaypointAt_eq hG hG' hσ hσ' hy) n hx

omit [AddCommMonoid V] [Module K V] in
/-- **invariance of the joint law of the first `n` waypoints under swaps of adjacent sub-moves**

* `S`, `X`, `K`: the signature, the states and the scalars
* `[CommSemiring K]`: weights commute
* `C`: the set of common states
* `G`, `G'`, `σ`, `σ'`, `w`, `w'`: the two models with their policies and weights
* `hG`, `hG'`: the rank laws
* `hσ`, `hσ'`: the policies charge only actions of the menus
* `h`: the models differ by swaps on `C`
* `n`: the number of waypoints
* `x`, `hx`: the start state, in `C`

The result is `G.waypointPath w σ n x = G'.waypointPath w' σ' n x`. -/
theorem IsSwapOn.waypointPath_eq {C : X → Prop} (hG : G.RankLaw) (hG' : G'.RankLaw)
    (hσ : σ.OnMenu G) (hσ' : σ'.OnMenu G') (h : IsSwapOn C G G' σ σ' w w') (n : ℕ) {x : X}
    (hx : C x) : G.waypointPath w σ n x = G'.waypointPath w' σ' n x :=
  waypointPath_congr (h.waypointClosed hG hG' hσ hσ')
    (fun _ hy => h.nextWaypointAt_eq hG hG' hσ hσ' hy) n hx

omit [AddCommMonoid V] [Module K V] in
/-- **one swapped pair, the same step elsewhere**: the models differ by a swap at `z`, take the
same step at every other state of `C`, and stay in `C` apart from the middle states of the pair

* `S`, `X`, `K`: the signature, the states and the scalars
* `[CommSemiring K]`: weights commute
* `C`: the set of common states, for example all states but the middle states of the pair
* `G`, `G'`, `σ`, `σ'`, `w`, `w'`: the two models with their policies and weights
* `z`, `d`: the state where the pair starts and the data of the swap
* `h`: the swap relation at `z`
* `hsame`: at every other state of `C` the models take the same step
* `hstep`: a step from another state of `C` lands in `C`
* `hpair`: the pair lands in `C`

The result is `IsSwapOn C G G' σ σ' w w'`. -/
theorem IsSwapAt.isSwapOn {C : X → Prop} {z : X} {d : SwapData S X K}
    (h : IsSwapAt G G' σ σ' w w' z d)
    (hsame : ∀ x, C x → x ≠ z → IsSameStepAt G G' σ σ' w w' x)
    (hstep : ∀ x, C x → x ≠ z → ∀ m ∈ (G.moveLawAt w σ x).toFinsupp.support, C m.dst)
    (hpair : ∀ a₁ a₂, (σ d.e₁ z).Charges a₁ → (σ' d.e₂ z).Charges a₂ →
      ∀ x', (d.L a₁ a₂).Charges x' → C x') : IsSwapOn C G G' σ σ' w w' := by
  intro x hx
  by_cases hxz : x = z
  · subst hxz
    refine Or.inr ⟨d.e₁, d.e₂, _, _, d.last, h.isHiddenSwapAt, fun p hp x' hx' => ?_⟩
    obtain ⟨ha₁, ha₂⟩ := charges_of_jointLaw hp
    obtain ⟨y, hy, hx'⟩ := FinDist.Charges.of_bind (FinDist.charges_of_mem_support hx')
    rw [h.land₁] at hy
    rw [FinDist.Charges.of_pure hy] at hx'
    exact hpair _ _ ha₁ ha₂ x' (h.land₂ p.1 p.2 ▸ FinDist.charges_reweight hx')
  · exact Or.inl ⟨hsame x hx hxz, hstep x hx hxz⟩

omit [AddCommMonoid V] [Module K V] in
/-- **one swapped pair leaves the waypoint chain unchanged**: `IsSwapAt.nextWaypointAt_eq` without
the hypothesis `hcont`, for every number of waypoints

* `S`, `X`, `K`: the signature, the states and the scalars
* `[CommSemiring K]`: weights commute
* `C`: the set of common states, for example all states but the middle states of the pair
* `G`, `G'`, `σ`, `σ'`, `w`, `w'`: the two models with their policies and weights
* `z`, `d`: the state where the pair starts and the data of the swap
* `hG`, `hG'`: the rank laws
* `hσ`, `hσ'`: the policies charge only actions of the menus
* `h`: the swap relation at `z`
* `hsame`: at every other state of `C` the models take the same step
* `hstep`: a step from another state of `C` lands in `C`
* `hpair`: the pair lands in `C`
* `n`: the number of waypoints
* `x`, `hx`: the start state, in `C`

The result is `G.waypointChain w σ n x = G'.waypointChain w' σ' n x`. -/
theorem IsSwapAt.waypointChain_eq {C : X → Prop} {z : X} {d : SwapData S X K} (hG : G.RankLaw)
    (hG' : G'.RankLaw) (hσ : σ.OnMenu G) (hσ' : σ'.OnMenu G') (h : IsSwapAt G G' σ σ' w w' z d)
    (hsame : ∀ x, C x → x ≠ z → IsSameStepAt G G' σ σ' w w' x)
    (hstep : ∀ x, C x → x ≠ z → ∀ m ∈ (G.moveLawAt w σ x).toFinsupp.support, C m.dst)
    (hpair : ∀ a₁ a₂, (σ d.e₁ z).Charges a₁ → (σ' d.e₂ z).Charges a₂ →
      ∀ x', (d.L a₁ a₂).Charges x' → C x') (n : ℕ) {x : X} (hx : C x) :
    G.waypointChain w σ n x = G'.waypointChain w' σ' n x :=
  (h.isSwapOn hsame hstep hpair).waypointChain_eq hG hG' hσ hσ' n hx

end Swap

end EventGameForm

end SafeAgents
