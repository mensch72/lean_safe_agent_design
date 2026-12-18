import SafeAgents.Power.Axioms.ParStaticCap
import SafeAgents.Models.Discount

/-!
# The race product with a component decided at once: (PE2)

The race product `parA` (`SafeAgents/Models/Domains/Parallel/Product.lean`) at `(x₁, r, fresh)`,
where component 2 is decided at once at `r` with draws of duration 0 and component 1's draws at
`x₁` are later, first runs component 2's event (its draw wins the race, component 1's draw is
stored): component 2 lands at a terminal state `r'` at no cost of time.  From `(x₁, r', pend₁ p)`
the stored draw starts and the product runs the plays of component 1 with component 2 standing
still (`SafeAgents/Power/Axioms/ParStaticCap.lean`).  When the moves of component 1 inside an event
have no wait (as in the race product), the capability of the pair goal is the product of the
capabilities.

* Expectations under the moves of the product at the race (`parSG_expect_moveLaw_race`,
  `parSG_expect_moveLaw_race_none`) and at the stored draw (`parSG_expect_moveLaw_pend`); the
  capability below a stored draw when component 2 has ended (`parSG_gacBelow_pend`), the part of
  one draw in a capability (`parSGInner`).
* The core: `parSG_gac_decided` for state policies of the product that are those of the
  components at their events.
* The repair of the statement formerly named `parA_gac_decided_of_waypointEnd` (false as stated,
  ruling 112; `Trial/Parallel/Relations.lean`), with no wait inside the events of component 1:
  `parA_gac_decided_of_subNoWait`.
-/

namespace SafeAgents

/-! ### Expectations -/

section Expect

variable {α K : Type} [CommSemiring K]

/-- **A constant factor leaves the expectation**: `E[c · f] = c · E[f]`.

* `α`, `K`: the points and the scalars
* `[CommSemiring K]`: the arithmetic of the weights
* `d`: the finite law
* `c`: the constant factor
* `f`: the function

The result is `d.expect (c * f ·) = c * d.expect f`. -/
theorem parSG_expect_mul_left (d : FinDist K α) (c : K) (f : α → K) :
    d.expect (fun a => c * f a) = c * d.expect f := by
  simp only [FinDist.expect, smul_eq_mul]
  rw [← List.sum_map_mul_left]
  congr 1
  refine List.map_congr_left fun p _ => ?_
  ring

/-- **The expectation of a constant is the constant times the mass.**

* `α`, `K`: the points and the scalars
* `[CommSemiring K]`: the arithmetic of the weights
* `d`: the finite law
* `c`: the constant

The result is `d.expect (fun _ => c) = c * d.mass`. -/
theorem parSG_expect_const (d : FinDist K α) (c : K) : d.expect (fun _ => c) = c * d.mass := by
  rw [FinDist.mass_eq_expect, ← parSG_expect_mul_left, mul_one]

/-- **A constant factor on the right leaves the expectation**: `E[f · c] = E[f] · c`.

* `α`, `K`: the points and the scalars
* `[CommSemiring K]`: the arithmetic of the weights
* `d`: the finite law
* `f`: the function
* `c`: the constant factor

The result is `d.expect (f · * c) = d.expect f * c`. -/
theorem parSG_expect_mul_right (d : FinDist K α) (f : α → K) (c : K) :
    d.expect (fun a => f a * c) = d.expect f * c := by
  rw [mul_comm, ← parSG_expect_mul_left]
  congr 1
  funext a
  ring

end Expect

/-! ### Terminal states -/

section Terminal

variable {S : GameSig} {X K D : Type} [Semiring K]

/-- **No move from a terminal state**: every expectation under the law of the moves is 0.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times
* `[Semiring K]`: the arithmetic of the weights
* `G`: the event game form
* `σ`: the state policy
* `x`: the state
* `hx`: `x` is terminal
* `f`: the function of the moves

The result is `(G.moveLaw σ x).expect f = 0`. -/
theorem parSG_expect_moveLaw_terminal (G : EventGameForm S X K D) (σ : StatePolicy S X K)
    {x : X} (hx : G.isTerminal x = true) (f : Move S X → K) : (G.moveLaw σ x).expect f = 0 := by
  have h : (G.pre x).entries = [] := by simpa [EventGameForm.isTerminal] using hx
  rw [EventGameForm.moveLaw, FinDist.expect_bind]
  simp [FinDist.expect, h]

/-- **The capability below a terminal state is the continuation value there.**

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times
* `[Semiring K]`: the arithmetic of the weights
* `G`: the event game form
* `hR`: `G` obeys the rank law
* `w`: the weight of every move
* `σ`: the state policy
* `hσ`: `σ` charges actions of the menu only
* `g`: the goal
* `cont`: the continuation value
* `x`: the state
* `hx`: `x` is terminal

The result is `G.gacBelow w σ g cont x = cont x`. -/
theorem parSG_gacBelow_terminal (G : EventGameForm S X K D) (hR : G.RankLaw)
    (w : Move S X → K) (σ : StatePolicy S X K) (hσ : σ.OnMenu G) (g : X → Bool)
    (cont : X → K) {x : X} (hx : G.isTerminal x = true) : G.gacBelow w σ g cont x = cont x := by
  rw [G.gacBelow_eq hR w σ hσ g cont x]
  simp only [hx, ↓reduceIte]
  rw [EventGameForm.moveLawAt, FinDist.expect_reweight, parSG_expect_moveLaw_terminal G σ hx,
    add_zero]

/-- **The part of one draw in the capability below a state**, with the continuation 0: the
expectation, over the action of `σ` at the draw `p` and the landing `x'`, of the weight of the
move `(x, p, a, x')` times 1 on a hit and the capability below `x'` otherwise.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times
* `[Semiring K]`: the arithmetic of the weights
* `G`: the event game form
* `w`: the weight of every move
* `σ`: the state policy
* `g`: the goal
* `x`: the source state
* `p`: the draw at `x`

The result is an element of `K`. -/
noncomputable def parSGInner (G : EventGameForm S X K D) (w : Move S X → K)
    (σ : StatePolicy S X K) (g : X → Bool) (x : X) (p : S.E × X) : K :=
  (σ p.1 p.2).expect fun a => (G.land p.1 p.2 a).expect fun x' =>
    w ⟨x, p.1, p.2, a, x'⟩ *
      if G.hit g ⟨x, p.1, p.2, a, x'⟩ then 1 else G.gacBelow w σ g (fun _ => 0) x'

/-- **The capability below a state is the expectation of the parts of its draws**, with the
continuation 0.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times
* `[Semiring K]`: the arithmetic of the weights
* `G`: the event game form
* `hR`: `G` obeys the rank law
* `w`: the weight of every move
* `σ`: the state policy
* `hσ`: `σ` charges actions of the menu only
* `g`: the goal
* `x`: the state

The result is `G.gacBelow w σ g (fun _ => 0) x = E_{p ~ G.pre x}[parSGInner G w σ g x p]`. -/
theorem parSG_gacBelow_expand (G : EventGameForm S X K D) (hR : G.RankLaw)
    (w : Move S X → K) (σ : StatePolicy S X K) (hσ : σ.OnMenu G) (g : X → Bool) (x : X) :
    G.gacBelow w σ g (fun _ => 0) x = (G.pre x).expect fun p => parSGInner G w σ g x p := by
  rw [G.gacBelow_eq hR w σ hσ g (fun _ => 0) x, ite_self, zero_add, EventGameForm.moveLawAt,
    FinDist.expect_reweight, EventGameForm.moveLaw, FinDist.expect_bind]
  refine FinDist.expect_congr _ _ _ fun p _ _ => ?_
  rw [FinDist.expect_bind, parSGInner]
  refine FinDist.expect_congr _ _ _ fun a _ _ => ?_
  exact FinDist.expect_map _ _ _

/-- **The part of a draw for a target that is never met is 0.**

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times
* `[Semiring K]`: the arithmetic of the weights
* `G`: the event game form
* `hR`: `G` obeys the rank law
* `w`: the weight of every move
* `σ`: the state policy
* `hσ`: `σ` charges actions of the menu only
* `x`: the source state
* `p`: the draw at `x`

The result is `parSGInner G w σ (fun _ => false) x p = 0`. -/
theorem parSG_inner_false (G : EventGameForm S X K D) (hR : G.RankLaw) (w : Move S X → K)
    (σ : StatePolicy S X K) (hσ : σ.OnMenu G) (x : X) (p : S.E × X) :
    parSGInner G w σ (fun _ => false) x p = 0 := by
  have h : ∀ (a : S.A) (x' : X), (w ⟨x, p.1, p.2, a, x'⟩ *
      if G.hit (fun _ => false) ⟨x, p.1, p.2, a, x'⟩ then 1
        else G.gacBelow w σ (fun _ => false) (fun _ => 0) x') = 0 := by
    intro a x'
    rw [parSG_gacBelow_false G hR w σ hσ x']
    simp [EventGameForm.hit]
  simp only [parSGInner, h]
  simp [FinDist.expect]

end Terminal

/-! ### The race product: the race, the stored draw, and component 1 alone -/

section Race

variable {S₁ S₂ : GameSig} {X₁ X₂ K D : Type} [Ring K] [LinearOrder K] [DecidableEq X₁]
  [DecidableEq X₂] [NoWait D] (G₁ : EventGameForm S₁ X₁ K D) (G₂ : EventGameForm S₂ X₂ K D)
  (μ : S₁.M → S₂.M) (κ : S₂.M → S₁.M) (fixed : K → D) (t₁ τ₁ : X₁ → K) (t₂ τ₂ : X₂ → K)

/-- **The landing of a move of component 2 at the phase `in₂ q`**: that of component 2, at the
phase `after₂ q` if the move ends the event and `in₂ q` otherwise.

* `S₁`, `S₂`, `X₁`, `X₂`, `K`, `D`: the signatures, the states, the scalars and the laws of waiting
  times
* `[Ring K]`, `[LinearOrder K]`, `[DecidableEq X₁]`, `[DecidableEq X₂]`, `[NoWait D]`: as in
  `parA`
* `G₁`, `G₂`, `μ`, `κ`, `fixed`, `t₁`, `τ₁`, `t₂`, `τ₂`: the data of `parA`
* `e`: the event type of component 2
* `x₁`: the state of component 1
* `y`: the pre-event state of component 2
* `q`: component 1's stored draw, if any
* `a`: the action

The result is the landing law of the product at `(inr e, (x₁, y, in₂ q), inr a)`. -/
theorem parSG_land_in₂ (e : S₂.E) (x₁ : X₁) (y : X₂) (q : Option (S₁.E × X₁)) (a : S₂.A) :
    (G₁.parA G₂ μ κ fixed t₁ τ₁ t₂ τ₂).land (Sum.inr e) (x₁, y, .in₂ q) (Sum.inr a)
      = (G₂.land e y a).map (β := ParState S₁ S₂ X₁ X₂) fun x' =>
          (x₁, x', if G₂.wp e y then ParPhase.after₂ q else .in₂ q) := by
  change (G₂.land e y a).map (fun x₂' => if G₂.wp e y then (x₁, x₂', ParPhase.after₂ q)
    else (x₁, x₂', .in₂ q)) = _
  congr 1
  funext x'
  split_ifs <;> rfl

/-- **The lift of a move of component 2** to the product with component 1 standing at `x₁` and
the stored draw `q`, from the phase `fresh`: the pre-event state at `in₂ q`, the landing at
`after₂ q` if the move ends the event and at `in₂ q` otherwise.

* `S₁`, `S₂`, `X₁`, `X₂`, `K`, `D`: as in `parSG_land_in₂`
* `G₂`: the form of component 2
* `κ`: the owner in the product of each mover of `S₂`
* `x₁`: the state of component 1
* `q`: component 1's stored draw, if any
* `m`: the move of component 2

The result is a move of the product. -/
def parSGLift₂ (x₁ : X₁) (q : Option (S₁.E × X₁)) (m : Move S₂ X₂) :
    Move (GameSig.par S₁ S₂ κ) (ParState S₁ S₂ X₁ X₂) :=
  ⟨(x₁, m.src, .fresh), Sum.inr m.e, (x₁, m.y, .in₂ q), Sum.inr m.a,
    (x₁, m.dst, if G₂.wp m.e m.y then ParPhase.after₂ q else .in₂ q)⟩

/-- **The moves of the product at the race won by component 2**: from `(x₁, r, fresh)`, when both
components draw and every draw of component 2 at `r` is earlier than every draw of component 1 at
`x₁`, the move is component 2's, with component 1's draw stored, for an expectation; the
product's state policy at the events of component 2 is component 2's.

* `S₁`, `S₂`, `X₁`, `X₂`, `K`, `D`: as in `parSG_land_in₂`
* `[Ring K]`, `[LinearOrder K]`, `[DecidableEq X₁]`, `[DecidableEq X₂]`, `[NoWait D]`: as in
  `parA`
* `G₁`, `G₂`, `μ`, `κ`, `fixed`, `t₁`, `τ₁`, `t₂`, `τ₂`: the data of `parA`
* `σ'`: the state policy of the product
* `σ₂`: the state policy of component 2
* `x₁`: the state of component 1
* `r`: the state of component 2
* `hne₁`, `hne₂`: both components draw at `x₁` and `r`
* `hτ`: every draw of component 2 at `r` has an event time before every draw of component 1 at
  `x₁`
* `hpol`: at the charged draws of component 2 at `r`, `σ'` is `σ₂` carried by `inr`
* `f`: the function of the moves of the product

The result is `E[f]` under the law of the move of the product from `(x₁, r, fresh)` equal to the
expectation over component 1's draw `p` at `x₁` of `E[f ∘ parSGLift₂ G₂ κ x₁ (some p)]` under the
law of the move of component 2 from `r`. -/
theorem parSG_expect_moveLaw_race (σ' : StatePolicy (GameSig.par S₁ S₂ κ) (ParState S₁ S₂ X₁ X₂) K)
    (σ₂ : StatePolicy S₂ X₂ K) (x₁ : X₁) (r : X₂) (hne₁ : (G₁.pre x₁).entries ≠ [])
    (hne₂ : (G₂.pre r).entries ≠ [])
    (hτ : ∀ p₁, (G₁.pre x₁).Charges p₁ → ∀ p₂, (G₂.pre r).Charges p₂ → τ₂ p₂.2 < τ₁ p₁.2)
    (hpol : ∀ p₂, (G₂.pre r).Charges p₂ → ∀ q,
      σ' (Sum.inr p₂.1) (x₁, p₂.2, .in₂ q) = (σ₂ p₂.1 p₂.2).map Sum.inr)
    (f : Move (GameSig.par S₁ S₂ κ) (ParState S₁ S₂ X₁ X₂) → K) :
    ((G₁.parA G₂ μ κ fixed t₁ τ₁ t₂ τ₂).moveLaw σ' (x₁, r, .fresh)).expect f
      = (G₁.pre x₁).expect fun p₁ =>
          (G₂.moveLaw σ₂ r).expect fun m => f (parSGLift₂ G₂ κ x₁ (some p₁) m) := by
  have h1 : (G₁.pre x₁).entries.isEmpty = false := by
    cases hl : (G₁.pre x₁).entries with
    | nil => exact absurd hl hne₁
    | cons _ _ => rfl
  have h2 : (G₂.pre r).entries.isEmpty = false := by
    cases hl : (G₂.pre r).entries with
    | nil => exact absurd hl hne₂
    | cons _ _ => rfl
  have hpre : (G₁.parA G₂ μ κ fixed t₁ τ₁ t₂ τ₂).pre (x₁, r, .fresh)
      = ((G₁.pre x₁).prod (G₂.pre r)).map
          (β := (GameSig.par S₁ S₂ κ).E × ParState S₁ S₂ X₁ X₂) fun p =>
          if τ₁ p.1.2 < τ₂ p.2.2 then (Sum.inl p.1.1, (p.1.2, r, .in₁ (some p.2)))
          else if τ₂ p.2.2 < τ₁ p.1.2 then (Sum.inr p.2.1, (x₁, p.2.2, .in₂ (some p.1)))
          else (Sum.inl p.1.1, (p.1.2, r, .joint₁ x₁ p.2)) := by
    change FinDist.race (G₁.pre x₁) (G₂.pre r) (fun p => τ₁ p.2) (fun p => τ₂ p.2)
      (fun p q => ((Sum.inl p.1 : (GameSig.par S₁ S₂ κ).E),
        ((p.2, r, .in₁ q) : ParState S₁ S₂ X₁ X₂)))
      (fun p q => (Sum.inr p.1, (x₁, p.2, .in₂ q)))
      (fun p₁ p₂ => (Sum.inl p₁.1, (p₁.2, r, .joint₁ x₁ p₂))) = _
    unfold FinDist.race
    simp only [h1, h2, Bool.false_eq_true, ↓reduceIte]
    rfl
  rw [EventGameForm.moveLaw, FinDist.expect_bind, hpre, FinDist.expect_map, FinDist.prod,
    FinDist.expect_bind]
  refine FinDist.expect_congr _ _ _ fun p₁ hp₁ hw₁ => ?_
  rw [FinDist.expect_map, EventGameForm.moveLaw, FinDist.expect_bind]
  refine FinDist.expect_congr _ _ _ fun p₂ hp₂ hw₂ => ?_
  have hc₁ : (G₁.pre x₁).Charges p₁.1 := ⟨p₁.2, hp₁, hw₁⟩
  have hc₂ : (G₂.pre r).Charges p₂.1 := ⟨p₂.2, hp₂, hw₂⟩
  have hlt := hτ _ hc₁ _ hc₂
  simp only [not_lt.2 hlt.le, hlt, ↓reduceIte]
  rw [FinDist.expect_bind, hpol _ hc₂]
  refine (FinDist.expect_map _ _ _).trans ?_
  rw [FinDist.expect_bind]
  refine FinDist.expect_congr _ _ _ fun a _ _ => ?_
  rw [parSG_land_in₂ G₁ G₂ μ κ fixed t₁ τ₁ t₂ τ₂, FinDist.expect_map, FinDist.expect_map,
    FinDist.expect_map]
  rfl

/-- **The moves of the product at the race when component 1 has ended**: from `(x₁, r, fresh)`
with `x₁` terminal, the move is component 2's, with nothing stored, for an expectation.

* `S₁`, `S₂`, `X₁`, `X₂`, `K`, `D`: as in `parSG_land_in₂`
* `[Ring K]`, `[LinearOrder K]`, `[DecidableEq X₁]`, `[DecidableEq X₂]`, `[NoWait D]`: as in
  `parA`
* `G₁`, `G₂`, `μ`, `κ`, `fixed`, `t₁`, `τ₁`, `t₂`, `τ₂`: the data of `parA`
* `σ'`: the state policy of the product
* `σ₂`: the state policy of component 2
* `x₁`: the state of component 1
* `r`: the state of component 2
* `h₁`: component 1 has no draw at `x₁`
* `hpol`: at the charged draws of component 2 at `r`, `σ'` is `σ₂` carried by `inr`
* `f`: the function of the moves of the product

The result is `E[f]` under the law of the move of the product from `(x₁, r, fresh)` equal to
`E[f ∘ parSGLift₂ G₂ κ x₁ none]` under the law of the move of component 2 from `r`. -/
theorem parSG_expect_moveLaw_race_none
    (σ' : StatePolicy (GameSig.par S₁ S₂ κ) (ParState S₁ S₂ X₁ X₂) K)
    (σ₂ : StatePolicy S₂ X₂ K) (x₁ : X₁) (r : X₂) (h₁ : (G₁.pre x₁).entries = [])
    (hpol : ∀ p₂, (G₂.pre r).Charges p₂ → ∀ q,
      σ' (Sum.inr p₂.1) (x₁, p₂.2, .in₂ q) = (σ₂ p₂.1 p₂.2).map Sum.inr)
    (f : Move (GameSig.par S₁ S₂ κ) (ParState S₁ S₂ X₁ X₂) → K) :
    ((G₁.parA G₂ μ κ fixed t₁ τ₁ t₂ τ₂).moveLaw σ' (x₁, r, .fresh)).expect f
      = (G₂.moveLaw σ₂ r).expect fun m => f (parSGLift₂ G₂ κ x₁ none m) := by
  have hpre : (G₁.parA G₂ μ κ fixed t₁ τ₁ t₂ τ₂).pre (x₁, r, .fresh)
      = (G₂.pre r).map (β := (GameSig.par S₁ S₂ κ).E × ParState S₁ S₂ X₁ X₂) fun p =>
          (Sum.inr p.1, (x₁, p.2, .in₂ none)) := by
    change FinDist.race (G₁.pre x₁) (G₂.pre r) (fun p => τ₁ p.2) (fun p => τ₂ p.2)
      (fun p q => ((Sum.inl p.1 : (GameSig.par S₁ S₂ κ).E),
        ((p.2, r, .in₁ q) : ParState S₁ S₂ X₁ X₂)))
      (fun p q => (Sum.inr p.1, (x₁, p.2, .in₂ q)))
      (fun p₁ p₂ => (Sum.inl p₁.1, (p₁.2, r, .joint₁ x₁ p₂))) = _
    unfold FinDist.race
    simp only [h₁, List.isEmpty_nil, ↓reduceIte]
    rfl
  rw [EventGameForm.moveLaw, FinDist.expect_bind, hpre, FinDist.expect_map, EventGameForm.moveLaw,
    FinDist.expect_bind]
  refine FinDist.expect_congr _ _ _ fun p₂ hp₂ hw₂ => ?_
  rw [FinDist.expect_bind, hpol _ ⟨p₂.2, hp₂, hw₂⟩]
  refine (FinDist.expect_map _ _ _).trans ?_
  rw [FinDist.expect_bind]
  refine FinDist.expect_congr _ _ _ fun a _ _ => ?_
  rw [parSG_land_in₂ G₁ G₂ μ κ fixed t₁ τ₁ t₂ τ₂, FinDist.expect_map, FinDist.expect_map,
    FinDist.expect_map]
  rfl

/-- **The moves of the product at a stored draw of component 1 when component 2 has ended**: from
`(x₁, x₂, pend₁ p)` with `x₂` terminal and `p` a draw of component 1 at `x₁`, the move is
component 1's from that draw, for an expectation.

* `S₁`, `S₂`, `X₁`, `X₂`, `K`, `D`: as in `parSG_land_in₂`
* `[Ring K]`, `[LinearOrder K]`, `[DecidableEq X₁]`, `[DecidableEq X₂]`, `[NoWait D]`: as in
  `parA`
* `G₁`, `G₂`, `μ`, `κ`, `fixed`, `t₁`, `τ₁`, `t₂`, `τ₂`: the data of `parA`
* `x₂`: the state of component 2
* `hx₂`: `x₂` is terminal in `G₂`
* `σ'`: the state policy of the product
* `σ`: the state policy of component 1
* `hpol`: at an event of component 1 at the phase `in₁ none`, `σ'` is `σ` carried by `inl`
* `x₁`: the state of component 1
* `p`: the stored draw
* `hp`: `p` is a draw of component 1 at `x₁`
* `f`: the function of the moves of the product

The result is `E[f]` under the law of the move of the product from `(x₁, x₂, pend₁ p)` equal to
the expectation over the action `a` of `σ` at `p` and the landing `x'` of `f` at the lift of the
move `(x₁, p, a, x')` from the phase `pend₁ p`. -/
theorem parSG_expect_moveLaw_pend {x₂ : X₂} (hx₂ : G₂.isTerminal x₂ = true)
    (σ' : StatePolicy (GameSig.par S₁ S₂ κ) (ParState S₁ S₂ X₁ X₂) K)
    (σ : StatePolicy S₁ X₁ K)
    (hpol : ∀ e y, σ' (Sum.inl e) (y, x₂, .in₁ none) = (σ e y).map Sum.inl)
    (x₁ : X₁) (p : S₁.E × X₁) (hp : (G₁.pre x₁).Charges p)
    (f : Move (GameSig.par S₁ S₂ κ) (ParState S₁ S₂ X₁ X₂) → K) :
    ((G₁.parA G₂ μ κ fixed t₁ τ₁ t₂ τ₂).moveLaw σ' (x₁, x₂, .pend₁ p)).expect f
      = (σ p.1 p.2).expect fun a => (G₁.land p.1 p.2 a).expect fun x' =>
          f (parSGLift G₁ κ x₂ (.pend₁ p) ⟨x₁, p.1, p.2, a, x'⟩) := by
  have h2 : (G₂.pre x₂).entries = [] := by
    simpa [EventGameForm.isTerminal] using hx₂
  have hpre : (G₁.parA G₂ μ κ fixed t₁ τ₁ t₂ τ₂).pre (x₁, x₂, .pend₁ p)
      = (FinDist.pure p : FinDist K (S₁.E × X₁)).map
          (β := (GameSig.par S₁ S₂ κ).E × ParState S₁ S₂ X₁ X₂) fun p =>
          (Sum.inl p.1, (p.2, x₂, .in₁ none)) := by
    change FinDist.race (if (G₁.pre x₁).Charges p then FinDist.pure p else FinDist.zero)
      (G₂.pre x₂) (fun p => τ₁ p.2) (fun p => τ₂ p.2)
      (fun p q => ((Sum.inl p.1 : (GameSig.par S₁ S₂ κ).E),
        ((p.2, x₂, .in₁ q) : ParState S₁ S₂ X₁ X₂)))
      (fun p q => (Sum.inr p.1, (x₁, p.2, .in₂ q)))
      (fun p₁ p₂ => (Sum.inl p₁.1, (p₁.2, x₂, .joint₁ x₁ p₂))) = _
    simp only [hp, ↓reduceIte]
    unfold FinDist.race
    simp only [h2, List.isEmpty_nil, ↓reduceIte]
    rfl
  rw [EventGameForm.moveLaw, FinDist.expect_bind, hpre, FinDist.expect_map, FinDist.expect_pure,
    FinDist.expect_bind, hpol]
  refine (FinDist.expect_map _ _ _).trans ?_
  refine FinDist.expect_congr _ _ _ fun a _ _ => ?_
  rw [parSG_land_in₁ G₁ G₂ μ κ fixed t₁ τ₁ t₂ τ₂, FinDist.expect_map, FinDist.expect_map]
  rfl

/-- **The weight of a lifted move of component 2 that ends an event is that of no time**, when
component 2's times at its source and landing are not after component 1's time `t₁ x₁`: the
times of the product at both ends are `t₁ x₁`.

* `S₁`, `S₂`, `X₁`, `X₂`, `K`, `D`: as in `parSG_land_in₂`
* `[Ring K]`, `[LinearOrder K]`, `[DecidableEq X₁]`, `[DecidableEq X₂]`, `[NoWait D]`: as in
  `parA`
* `G₁`, `G₂`, `μ`, `κ`, `fixed`, `t₁`, `τ₁`, `t₂`, `τ₂`: the data of `parA`
* `δ`: the weight of each law of waiting times
* `x₁`: the state of component 1
* `q`: component 1's stored draw, if any
* `m`: the move of component 2
* `hw`: `m` ends an event of component 2
* `hd`: `t₂ m.dst ≤ t₁ x₁`
* `hs`: `t₂ m.src ≤ t₁ x₁`

The result is the weight `weight δ` of `parSGLift₂ G₂ κ x₁ q m` in the product equal to
`δ (fixed 0)`. -/
theorem parSG_weight_lift₂ (δ : D → K) (x₁ : X₁) (q : Option (S₁.E × X₁)) (m : Move S₂ X₂)
    (hw : G₂.wp m.e m.y = true) (hd : t₂ m.dst ≤ t₁ x₁) (hs : t₂ m.src ≤ t₁ x₁) :
    (G₁.parA G₂ μ κ fixed t₁ τ₁ t₂ τ₂).weight δ (parSGLift₂ G₂ κ x₁ q m) = δ (fixed 0) := by
  have hsrc : parTime t₁ t₂ ((x₁, m.src, .fresh) : ParState S₁ S₂ X₁ X₂) = t₁ x₁ :=
    max_eq_left hs
  have hdst : parTime t₁ t₂ ((x₁, m.dst, ParPhase.after₂ q) : ParState S₁ S₂ X₁ X₂) = t₁ x₁ := by
    cases q <;> exact max_eq_left hd
  show δ (if G₂.wp m.e m.y then fixed (parTime t₁ t₂ ((x₁, m.dst,
      if G₂.wp m.e m.y then ParPhase.after₂ q else .in₂ q) : ParState S₁ S₂ X₁ X₂)
      - parTime t₁ t₂ ((x₁, m.src, .fresh) : ParState S₁ S₂ X₁ X₂)) else NoWait.noWait)
    = δ (fixed 0)
  simp only [hw, ↓reduceIte]
  rw [hdst, hsrc, sub_self]

/-- **The weight of a lifted move of component 1 from a stored draw is that of the move**, for a
move whose source is not before component 2's time: as `parSG_weight_lift`, from the phase
`pend₁ p`.

* `S₁`, `S₂`, `X₁`, `X₂`, `K`, `D`: as in `parSG_land_in₂`
* `[Ring K]`, `[LinearOrder K]`, `[DecidableEq X₁]`, `[DecidableEq X₂]`, `[NoWait D]`: as in
  `parA`
* `G₁`, `G₂`, `μ`, `κ`, `fixed`, `t₁`, `τ₁`, `t₂`, `τ₂`: the data of `parA`
* `hti`: the time `t₁` is in the states of `G₁` (`TimeInState`)
* `hev`: `t₁` and `τ₁` are event times of `G₁`
* `hsub`: a move of `G₁` inside an event has no wait
* `δ`: the weight of each law of waiting times
* `x₂`: the state of component 2
* `p`: the stored draw
* `m`: the move of component 1
* `hm`: `m` is a move of `G₁`
* `ht`: `t₂ x₂ ≤ t₁ m.src`

The result is the weight `weight δ` of `parSGLift G₁ κ x₂ (pend₁ p) m` in the product equal to
that of `m`. -/
theorem parSG_weight_lift_pend (hti : G₁.TimeInState fixed t₁) (hev : G₁.EventTimes t₁ τ₁)
    (hsub : ∀ m, G₁.IsMove m → G₁.wp m.e m.y = false → G₁.hold m = NoWait.noWait)
    (δ : D → K) (x₂ : X₂) (p : S₁.E × X₁) (m : Move S₁ X₁) (hm : G₁.IsMove m)
    (ht : t₂ x₂ ≤ t₁ m.src) :
    (G₁.parA G₂ μ κ fixed t₁ τ₁ t₂ τ₂).weight δ (parSGLift G₁ κ x₂ (.pend₁ p) m)
      = G₁.weight δ m := by
  have hsrc : parTime t₁ t₂ ((m.src, x₂, .pend₁ p) : ParState S₁ S₂ X₁ X₂)
      = max (t₁ m.src) (t₂ x₂) := rfl
  have hdst : parTime t₁ t₂ ((m.dst, x₂, if G₁.wp m.e m.y then .fresh else .in₁ none) :
      ParState S₁ S₂ X₁ X₂) = max (t₁ m.dst) (t₂ x₂) := by
    split_ifs <;> rfl
  show δ (if (G₁.wp m.e m.y && !false) then fixed (parTime t₁ t₂ ((m.dst, x₂,
      if G₁.wp m.e m.y then .fresh else .in₁ none) : ParState S₁ S₂ X₁ X₂)
      - parTime t₁ t₂ ((m.src, x₂, .pend₁ p) : ParState S₁ S₂ X₁ X₂)) else NoWait.noWait)
    = δ (G₁.hold m)
  rw [hsrc, hdst, Bool.not_false, Bool.and_true]
  cases hw : G₁.wp m.e m.y
  · rw [hsub m hm hw]
    rfl
  · rw [(hti m hm).1 hw, max_eq_left ht, max_eq_left (ht.trans (parSG_time_le hti hev hm))]
    rfl

/-- **The lift of a product of profiles charges actions of the menu only** when both profiles
do.

* `S₁`, `S₂`, `X₁`, `X₂`, `K`, `D`: as in `parSG_land_in₂`
* `[Ring K]`, `[LinearOrder K]`, `[DecidableEq X₁]`, `[DecidableEq X₂]`, `[NoWait D]`: as in
  `parA`
* `G₁`, `G₂`, `μ`, `κ`, `fixed`, `t₁`, `τ₁`, `t₂`, `τ₂`: the data of `parA`
* `π₁`, `π₂`: the profiles of the two components
* `h₁`, `h₂`: both charge actions of the menu only

The result is `(P.lift (Profile.par S₁ S₂ κ π₁ π₂)).OnMenu P` for the race product `P`. -/
theorem parSG_lift_par_onMenu {π₁ : Profile S₁ K} {π₂ : Profile S₂ K} (h₁ : π₁.OnMenu)
    (h₂ : π₂.OnMenu) :
    ((G₁.parA G₂ μ κ fixed t₁ τ₁ t₂ τ₂).lift (Profile.par S₁ S₂ κ π₁ π₂)).OnMenu
      (G₁.parA G₂ μ κ fixed t₁ τ₁ t₂ τ₂) := by
  rintro (e | e) y a ha
  · obtain ⟨b, hb, rfl⟩ := FinDist.charges_map_iff.1 ha
    exact List.mem_map.2 ⟨b, h₁ _ _ _ hb, rfl⟩
  · obtain ⟨b, hb, rfl⟩ := FinDist.charges_map_iff.1 ha
    exact List.mem_map.2 ⟨b, h₂ _ _ _ hb, rfl⟩

/-- **The capability below a stored draw of component 1 when component 2 has ended**: from
`(x₁, x₂, pend₁ p)` with `x₂` terminal, the product runs component 1's move from the draw `p` and
then component 1 alone; the capability is the part of the draw `p` in component 1's capability
below `x₁` (`parSGInner`), with the continuation 0.

* `S₁`, `S₂`, `X₁`, `X₂`, `K`, `D`: as in `parSG_land_in₂`
* `[Ring K]`, `[LinearOrder K]`, `[DecidableEq X₁]`, `[DecidableEq X₂]`, `[NoWait D]`: as in
  `parA`
* `G₁`, `G₂`, `μ`, `κ`, `fixed`, `t₁`, `τ₁`, `t₂`, `τ₂`: the data of `parA`
* `hR₁`: `G₁` obeys the rank law
* `hR'`: the product obeys the rank law
* `hti`: the time `t₁` is in the states of `G₁` (`TimeInState`)
* `hev`: `t₁` and `τ₁` are event times of `G₁`
* `hsub`: a move of `G₁` inside an event has no wait
* `δ`: the weight of each law of waiting times
* `σ'`: the state policy of the product
* `hσ'`: `σ'` charges actions of the menu only
* `σ`: the state policy of component 1
* `hσ`: `σ` charges actions of the menu only
* `x₂`: the state of component 2
* `hx₂`: `x₂` is terminal in `G₂`
* `hpol`: at an event of component 1 at the phase `in₁ none`, `σ'` is `σ` carried by `inl`
* `g'`, `g`: the targets of the product and of component 1
* `hg`: the product's target at `(v, x₂, φ)` is `g v`
* `x₁`: the state of component 1
* `p`: the stored draw
* `hp`: `p` is a draw of component 1 at `x₁`
* `ht`: `t₂ x₂ ≤ t₁ x₁`

The result is `gacBelow` of the product at `(x₁, x₂, pend₁ p)` with the weights `weight δ` and
the continuation 0 equal to `parSGInner G₁ (G₁.weight δ) σ g x₁ p`. -/
theorem parSG_gacBelow_pend (hR₁ : G₁.RankLaw)
    (hR' : (G₁.parA G₂ μ κ fixed t₁ τ₁ t₂ τ₂).RankLaw) (hti : G₁.TimeInState fixed t₁)
    (hev : G₁.EventTimes t₁ τ₁)
    (hsub : ∀ m, G₁.IsMove m → G₁.wp m.e m.y = false → G₁.hold m = NoWait.noWait)
    (δ : D → K) (σ' : StatePolicy (GameSig.par S₁ S₂ κ) (ParState S₁ S₂ X₁ X₂) K)
    (hσ' : σ'.OnMenu (G₁.parA G₂ μ κ fixed t₁ τ₁ t₂ τ₂)) (σ : StatePolicy S₁ X₁ K)
    (hσ : σ.OnMenu G₁) {x₂ : X₂} (hx₂ : G₂.isTerminal x₂ = true)
    (hpol : ∀ e y, σ' (Sum.inl e) (y, x₂, .in₁ none) = (σ e y).map Sum.inl)
    (g' : ParState S₁ S₂ X₁ X₂ → Bool) (g : X₁ → Bool) (hg : ∀ v φ, g' (v, x₂, φ) = g v)
    (x₁ : X₁) (p : S₁.E × X₁) (hp : (G₁.pre x₁).Charges p) (ht : t₂ x₂ ≤ t₁ x₁) :
    (G₁.parA G₂ μ κ fixed t₁ τ₁ t₂ τ₂).gacBelow ((G₁.parA G₂ μ κ fixed t₁ τ₁ t₂ τ₂).weight δ) σ'
        g' (fun _ => 0) (x₁, x₂, .pend₁ p)
      = parSGInner G₁ (G₁.weight δ) σ g x₁ p := by
  rw [EventGameForm.gacBelow_eq _ hR' _ σ' hσ', ite_self, zero_add, EventGameForm.moveLawAt,
    FinDist.expect_reweight,
    parSG_expect_moveLaw_pend G₁ G₂ μ κ fixed t₁ τ₁ t₂ τ₂ hx₂ σ' σ hpol x₁ p hp, parSGInner]
  refine FinDist.expect_congr _ _ _ fun a ha hwa => ?_
  refine FinDist.expect_congr _ _ _ fun x' hx' hwx => ?_
  have hmv : G₁.IsMove ⟨x₁, p.1, p.2, a.1, x'.1⟩ :=
    ⟨hp, hσ _ _ _ ⟨a.2, ha, hwa⟩, ⟨x'.2, hx', hwx⟩⟩
  have hB : (G₁.parA G₂ μ κ fixed t₁ τ₁ t₂ τ₂).gacBelow
      ((G₁.parA G₂ μ κ fixed t₁ τ₁ t₂ τ₂).weight δ) σ' g' (fun _ => 0)
        (parSGLift G₁ κ x₂ (.pend₁ p) ⟨x₁, p.1, p.2, a.1, x'.1⟩).dst
      = G₁.gacBelow (G₁.weight δ) σ g (fun _ => 0) x'.1 :=
    parSG_gacBelow_static_phase G₁ G₂ μ κ fixed t₁ τ₁ t₂ τ₂ hR₁ hti hev hsub δ σ' σ hσ hx₂ hpol
      g' g hg (fun _ => 0) (fun _ => 0) (fun _ _ => rfl) x'.1 _ (by split_ifs <;> simp)
      (ht.trans (parSG_time_le hti hev hmv))
  rw [smul_eq_mul, parSG_weight_lift_pend G₁ G₂ μ κ fixed t₁ τ₁ t₂ τ₂ hti hev hsub δ x₂ p _ hmv ht,
    parSG_hit_lift G₁ G₂ μ κ fixed t₁ τ₁ t₂ τ₂ g' g x₂ hg, hB]

end Race

/-! ### The core: state policies that are those of the components -/

section Core

variable {S₁ S₂ : GameSig} {X₁ X₂ K D : Type} [CommRing K] [LinearOrder K] [IsOrderedRing K]
  [DecidableEq X₁] [DecidableEq X₂] [NoWait D] [WaitWF D] (G₁ : EventGameForm S₁ X₁ K D)
  (G₂ : EventGameForm S₂ X₂ K D) (μ : S₁.M → S₂.M) (κ : S₂.M → S₁.M) (fixed : K → D)
  (t₁ τ₁ : X₁ → K) (t₂ τ₂ : X₂ → K)

/- In this section `𝒫` is the race product `G₁.parA G₂ μ κ fixed t₁ τ₁ t₂ τ₂`. -/
local notation "𝒫" => EventGameForm.parA G₁ G₂ μ κ fixed t₁ τ₁ t₂ τ₂

/-- **(PE2) for state policies, a component decided at once**: if component 2 is decided at once
at `r` with draws of duration 0, every play of component 2 ends with a waypoint move, component 1
has no event at the time of the start and its moves inside an event have no wait, the weight of
no time is 1, and the product's state policy is the components' at their events, the capability
of the pair goal at `(x₁, r, fresh)` is the product of the capabilities.

* `S₁`, `S₂`, `X₁`, `X₂`, `K`, `D`: the signatures, the component states, the scalars and the
  laws of waiting times
* `[CommRing K]`, `[LinearOrder K]`, `[IsOrderedRing K]`: an ordered commutative ring
* `[DecidableEq X₁]`, `[DecidableEq X₂]`, `[NoWait D]`: as in `parA`
* `[WaitWF D]`: the well-formed laws of waiting times
* `G₁`, `G₂`, `μ`, `κ`, `fixed`, `t₁`, `τ₁`, `t₂`, `τ₂`: the data of `parA`
* `hm`: every owner of a draw of `G₂` is matched back to itself (`ParMatched`)
* `hG₁`, `hG₂`: the two forms are well formed
* `hti₁`, `hti₂`: the times are in the states of both forms (`TimeInState`)
* `hev₁`, `hev₂`: `t₁`, `τ₁` and `t₂`, `τ₂` are event times
* `hwe₂`: every play of `G₂` ends with a waypoint move (`WaypointBeforeEnd`)
* `hsub₁`: a move of `G₁` inside an event has no wait
* `δ`: the weight of each law of waiting times
* `hδ`: the fixed duration 0 weighs 1
* `σ'`: the state policy of the product
* `hσ'`: `σ'` charges actions of the menu only
* `σ₁`, `σ₂`: the state policies of the two components
* `hσ₁`: `σ₁` charges actions of the menu only
* `hσ₂`: `σ₂` is a policy at the draws of `G₂`
* `hpol₁`: at an event of component 1 at the phase `in₁ none`, `σ'` is `σ₁` carried by `inl`
* `g₁`, `g₂`: the goals of the two components
* `inst`: the instant states of component 2
* `r`: the state of component 2
* `hr`: `G₂` is decided at once at `r` for `g₂` (`DecidedAtOnce`)
* `hr0`: every draw at `r` has the event time `t₂ r`
* `x₁`: the state of component 1
* `hx`: `t₁ x₁ = t₂ r`
* `hx₁`: every draw at `x₁` has an event time after `t₁ x₁`
* `hpol₂`: at the charged draws of component 2 at `r`, `σ'` is `σ₂` carried by `inr`

The result is `GAC(g₁ ∧ g₂, (x₁, r, fresh)) = GAC₁(g₁, x₁) · GAC₂(g₂, r)`, with the weights
`weight δ` and the continuation 0. -/
theorem parSG_gac_decided (hm : EventGameForm.ParMatched G₂ μ κ) (hG₁ : G₁.WF) (hG₂ : G₂.WF)
    (hti₁ : G₁.TimeInState fixed t₁) (hti₂ : G₂.TimeInState fixed t₂)
    (hev₁ : G₁.EventTimes t₁ τ₁) (hev₂ : G₂.EventTimes t₂ τ₂) (hwe₂ : G₂.WaypointBeforeEnd)
    (hsub₁ : ∀ m, G₁.IsMove m → G₁.wp m.e m.y = false → G₁.hold m = NoWait.noWait)
    (δ : D → K) (hδ : δ (fixed 0) = 1)
    (σ' : StatePolicy (GameSig.par S₁ S₂ κ) (ParState S₁ S₂ X₁ X₂) K) (hσ' : σ'.OnMenu 𝒫)
    (σ₁ : StatePolicy S₁ X₁ K) (hσ₁ : σ₁.OnMenu G₁) (σ₂ : StatePolicy S₂ X₂ K)
    (hσ₂ : σ₂.IsPolicyAtDraws G₂)
    (hpol₁ : ∀ e y x₂, σ' (Sum.inl e) (y, x₂, .in₁ none) = (σ₁ e y).map Sum.inl)
    (g₁ : X₁ → Bool) (g₂ : X₂ → Bool) (inst : X₂ → Bool) (r : X₂)
    (hr : G₂.DecidedAtOnce inst g₂ r) (hr0 : ∀ p, (G₂.pre r).Charges p → τ₂ p.2 = t₂ r)
    (x₁ : X₁) (hx : t₁ x₁ = t₂ r) (hx₁ : ∀ p, (G₁.pre x₁).Charges p → t₁ x₁ < τ₁ p.2)
    (hpol₂ : ∀ p, (G₂.pre r).Charges p → ∀ q,
      σ' (Sum.inr p.1) (x₁, p.2, .in₂ q) = (σ₂ p.1 p.2).map Sum.inr) :
    (𝒫).gac ((𝒫).weight δ) σ' (fun x => g₁ x.1 && g₂ x.2.1) (fun _ => 0) (x₁, r, .fresh)
      = G₁.gac (G₁.weight δ) σ₁ g₁ (fun _ => 0) x₁ *
        G₂.gac (G₂.weight δ) σ₂ g₂ (fun _ => 0) r := by
  have hR₁ : G₁.RankLaw := hG₁.rank_lt
  have hR₂ : G₂.RankLaw := hG₂.rank_lt
  have hR' : (𝒫).RankLaw := EventGameForm.parA_rankLaw G₁ G₂ μ κ fixed t₁ τ₁ t₂ τ₂ hm hR₁ hR₂
  -- the moves of component 2 from `r` end its event at the time `t₁ x₁`, at a terminal state
  have hmr : ∀ m, (G₂.moveLaw σ₂ r).Charges m → m.src = r ∧ G₂.IsMove m ∧
      G₂.wp m.e m.y = true ∧ G₂.isTerminal m.dst = true ∧ t₂ m.dst = t₁ x₁ := by
    intro m hm'
    obtain ⟨hsrc, hmv, -⟩ := G₂.moveLaw_charges hσ₂.onMenu hm'
    have hT := hr.lands_terminal m hmv hsrc
    have hw := hwe₂ m hmv hT
    have h0 : τ₂ m.y = t₂ r := hr0 (m.e, m.y) (hsrc ▸ hmv.1)
    exact ⟨hsrc, hmv, hw, hT, by rw [hev₂.land_time m hmv hw, h0, hx]⟩
  have hw₂ : ∀ m, (G₂.moveLaw σ₂ r).Charges m → G₂.weight δ m = 1 := by
    intro m hm'
    obtain ⟨hsrc, hmv, hw, -, hd⟩ := hmr m hm'
    show δ (G₂.hold m) = 1
    rw [(hti₂ m hmv).1 hw, hd, hsrc, ← hx, sub_self, hδ]
  -- the capability of component 2 at `r`
  have hQ : G₂.gacBelow (G₂.weight δ) σ₂ g₂ (fun _ => 0) r
      = (G₂.moveLaw σ₂ r).expect fun m => if g₂ m.dst then 1 else 0 := by
    rw [G₂.gacBelow_eq hR₂ _ σ₂ hσ₂.onMenu, ite_self, zero_add, EventGameForm.moveLawAt,
      FinDist.expect_reweight]
    refine FinDist.expect_congr _ _ _ fun m hm' hw' => ?_
    have hc : (G₂.moveLaw σ₂ r).Charges m.1 := ⟨m.2, hm', hw'⟩
    obtain ⟨-, -, hw, hT, -⟩ := hmr m.1 hc
    rw [hw₂ m.1 hc, one_smul, parSG_gacBelow_terminal G₂ hR₂ _ σ₂ hσ₂.onMenu g₂ _ hT]
    simp only [EventGameForm.hit, hw, Bool.true_and]
  have hone : g₂ r = true →
      ((G₂.moveLaw σ₂ r).expect fun m => if g₂ m.dst then (1 : K) else 0) = 1 := by
    intro hg
    rw [FinDist.expect_congr _ _ (fun _ => (1 : K)), ← FinDist.mass_eq_expect]
    · exact (G₂.moveLaw_isProb hG₂ hσ₂ hr.not_terminal).2
    · rintro ⟨m, wm⟩ hmm hw
      obtain ⟨hsrc, hmv, -⟩ := G₂.moveLaw_charges hσ₂.onMenu ⟨wm, hmm, hw⟩
      simp only [hr.goal_kept hg m hmv hsrc, ↓reduceIte]
  have hgac₂ : G₂.gac (G₂.weight δ) σ₂ g₂ (fun _ => 0) r
      = (G₂.moveLaw σ₂ r).expect fun m => if g₂ m.dst then 1 else 0 := by
    unfold EventGameForm.gac
    rw [hQ]
    by_cases hg : g₂ r = true
    · simp only [hg, ↓reduceIte]
      exact (hone hg).symm
    · simp only [hg, Bool.false_eq_true, ↓reduceIte]
  -- one move of component 2 from `(x₁, r, fresh)`
  have hstep : ∀ q m, (G₂.moveLaw σ₂ r).Charges m →
      (𝒫).weight δ (parSGLift₂ G₂ κ x₁ q m) •
        (if (𝒫).hit (fun x => g₁ x.1 && g₂ x.2.1) (parSGLift₂ G₂ κ x₁ q m) then 1
          else (𝒫).gacBelow ((𝒫).weight δ) σ' (fun x => g₁ x.1 && g₂ x.2.1) (fun _ => 0)
            (parSGLift₂ G₂ κ x₁ q m).dst)
      = if (g₁ x₁ && g₂ m.dst) then 1 else (𝒫).gacBelow ((𝒫).weight δ) σ'
          (fun x => g₁ x.1 && g₂ x.2.1) (fun _ => 0) (x₁, m.dst, ParPhase.after₂ q) := by
    intro q m hm'
    obtain ⟨hsrc, -, hw, -, hd⟩ := hmr m hm'
    rw [parSG_weight_lift₂ G₁ G₂ μ κ fixed t₁ τ₁ t₂ τ₂ δ x₁ q m hw hd.le
      (le_of_eq (by rw [hsrc, hx])), hδ, one_smul]
    show (if (G₂.wp m.e m.y && (g₁ x₁ && g₂ m.dst)) = true then 1 else
      (𝒫).gacBelow ((𝒫).weight δ) σ' (fun x => g₁ x.1 && g₂ x.2.1) (fun _ => 0)
        (x₁, m.dst, if G₂.wp m.e m.y then ParPhase.after₂ q else .in₂ q)) = _
    simp only [hw, Bool.true_and, ↓reduceIte]
  rw [hgac₂]
  simp only [EventGameForm.gac]
  by_cases h₁ : (G₁.pre x₁).entries = []
  · -- component 1 has ended: one move of component 2, then a terminal state
    have hT₁ : G₁.isTerminal x₁ = true := by simp [EventGameForm.isTerminal, h₁]
    have hP : (𝒫).gacBelow ((𝒫).weight δ) σ' (fun x => g₁ x.1 && g₂ x.2.1) (fun _ => 0)
        (x₁, r, .fresh)
        = (G₂.moveLaw σ₂ r).expect fun m => if (g₁ x₁ && g₂ m.dst) then 1 else 0 := by
      rw [EventGameForm.gacBelow_eq _ hR' _ σ' hσ', ite_self, zero_add, EventGameForm.moveLawAt,
        FinDist.expect_reweight,
        parSG_expect_moveLaw_race_none G₁ G₂ μ κ fixed t₁ τ₁ t₂ τ₂ σ' σ₂ x₁ r h₁ hpol₂]
      refine FinDist.expect_congr _ _ _ fun m hm' hw' => ?_
      have hc : (G₂.moveLaw σ₂ r).Charges m.1 := ⟨m.2, hm', hw'⟩
      obtain ⟨-, -, -, hT, hd⟩ := hmr m.1 hc
      rw [hstep none m.1 hc]
      congr 1
      exact (parSG_gacBelow_static_phase G₁ G₂ μ κ fixed t₁ τ₁ t₂ τ₂ hR₁ hti₁ hev₁ hsub₁ δ σ' σ₁
        hσ₁ hT (fun e y => hpol₁ e y m.1.dst) (fun x => g₁ x.1 && g₂ x.2.1)
        (fun v => g₁ v && g₂ m.1.dst) (fun _ _ => rfl) (fun _ => 0) (fun _ => 0) (fun _ _ => rfl)
        x₁ .fresh (Or.inl rfl) hd.le).trans (parSG_gacBelow_terminal G₁ hR₁ _ σ₁ hσ₁ _ _ hT₁)
    rw [hP, parSG_gacBelow_terminal G₁ hR₁ _ σ₁ hσ₁ g₁ (fun _ => 0) hT₁]
    rcases Bool.eq_false_or_eq_true (g₁ x₁) with hg₁ | hg₁
    · simp only [hg₁, Bool.true_and, ↓reduceIte, one_mul]
      by_cases hg : g₂ r = true
      · simp only [hg, ↓reduceIte]
        exact (hone hg).symm
      · simp only [hg, Bool.false_eq_true, ↓reduceIte]
    · simp only [hg₁, Bool.false_and, Bool.false_eq_true, ↓reduceIte, parSG_expect_const,
        zero_mul]
  · -- component 2 wins the race; component 1's draw is stored and runs alone
    have hT₁ : G₁.isTerminal x₁ = false := by
      cases hl : (G₁.pre x₁).entries with
      | nil => exact absurd hl h₁
      | cons _ _ => simp [EventGameForm.isTerminal, hl]
    have hne₂ : (G₂.pre r).entries ≠ [] := fun h => by
      have h' := hr.not_terminal
      simp [EventGameForm.isTerminal, h] at h'
    have hτ : ∀ p₁, (G₁.pre x₁).Charges p₁ → ∀ p₂, (G₂.pre r).Charges p₂ → τ₂ p₂.2 < τ₁ p₁.2 :=
      fun p₁ h₁' p₂ h₂' => by
        rw [hr0 p₂ h₂', ← hx]
        exact hx₁ p₁ h₁'
    have hmass₁ : (G₁.pre x₁).mass = 1 := (hG₁.pre_mass x₁).resolve_left (by simp [hT₁])
    have hP : (𝒫).gacBelow ((𝒫).weight δ) σ' (fun x => g₁ x.1 && g₂ x.2.1) (fun _ => 0)
        (x₁, r, .fresh)
        = (G₁.pre x₁).expect fun p₁ => (G₂.moveLaw σ₂ r).expect fun m =>
          if g₂ m.dst then (if g₁ x₁ then 1 else parSGInner G₁ (G₁.weight δ) σ₁ g₁ x₁ p₁)
          else 0 := by
      rw [EventGameForm.gacBelow_eq _ hR' _ σ' hσ', ite_self, zero_add, EventGameForm.moveLawAt,
        FinDist.expect_reweight,
        parSG_expect_moveLaw_race G₁ G₂ μ κ fixed t₁ τ₁ t₂ τ₂ σ' σ₂ x₁ r h₁ hne₂ hτ hpol₂]
      refine FinDist.expect_congr _ _ _ fun p₁ hp₁ hw₁ => ?_
      refine FinDist.expect_congr _ _ _ fun m hm' hw' => ?_
      have hc : (G₂.moveLaw σ₂ r).Charges m.1 := ⟨m.2, hm', hw'⟩
      have hp : (G₁.pre x₁).Charges p₁.1 := ⟨p₁.2, hp₁, hw₁⟩
      obtain ⟨-, -, -, hT, hd⟩ := hmr m.1 hc
      rw [hstep (some p₁.1) m.1 hc]
      dsimp only [ParPhase.after₂]
      rcases Bool.eq_false_or_eq_true (g₂ m.1.dst) with hg | hg
      · rw [parSG_gacBelow_pend G₁ G₂ μ κ fixed t₁ τ₁ t₂ τ₂ hR₁ hR' hti₁ hev₁ hsub₁ δ σ' hσ' σ₁
          hσ₁ hT (fun e y => hpol₁ e y m.1.dst) (fun x => g₁ x.1 && g₂ x.2.1) g₁
          (fun v _ => by simp [hg]) x₁ p₁.1 hp hd.le]
        simp only [hg, Bool.and_true, ↓reduceIte]
      · rw [parSG_gacBelow_pend G₁ G₂ μ κ fixed t₁ τ₁ t₂ τ₂ hR₁ hR' hti₁ hev₁ hsub₁ δ σ' hσ' σ₁
          hσ₁ hT (fun e y => hpol₁ e y m.1.dst) (fun x => g₁ x.1 && g₂ x.2.1) (fun _ => false)
          (fun v _ => by simp [hg]) x₁ p₁.1 hp hd.le, parSG_inner_false G₁ hR₁ _ σ₁ hσ₁ x₁ p₁.1]
        simp only [hg, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
    rw [hP, parSG_gacBelow_expand G₁ hR₁ _ σ₁ hσ₁ g₁ x₁]
    have hlin : ∀ c : K, ((G₂.moveLaw σ₂ r).expect fun m => if g₂ m.dst then c else 0)
        = c * (G₂.moveLaw σ₂ r).expect fun m => if g₂ m.dst then 1 else 0 := by
      intro c
      rw [← parSG_expect_mul_left]
      congr 1
      funext m
      split_ifs <;> simp
    generalize ((G₂.moveLaw σ₂ r).expect fun m => if g₂ m.dst then (1 : K) else 0) = b₂
      at hlin hone ⊢
    simp only [hlin]
    rcases Bool.eq_false_or_eq_true (g₁ x₁) with hg₁ | hg₁
    · simp only [hg₁, Bool.true_and, ↓reduceIte, one_mul, parSG_expect_const, hmass₁, mul_one]
      by_cases hg : g₂ r = true
      · simp only [hg, ↓reduceIte]
        exact (hone hg).symm
      · simp only [hg, Bool.false_eq_true, ↓reduceIte]
    · simp only [hg₁, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      exact parSG_expect_mul_right _ _ _

end Core

/-! ### The repair of (PE2) on the race product -/

section Repair

variable {S₁ S₂ : GameSig} {X₁ X₂ : Type} [DecidableEq X₁] [DecidableEq X₂]
  {G₁ : EventGameForm S₁ X₁ ℝ} {G₂ : EventGameForm S₂ X₂ ℝ} {μ : S₁.M → S₂.M}
  {κ : S₂.M → S₁.M} {t₁ τ₁ : X₁ → ℝ} {t₂ τ₂ : X₂ → ℝ}

set_option linter.unusedVariables false in
/-- **(PE2) on the product with pending draws, repaired twice**: if component 2 is decided at
once at `r` (its draws there have duration 0), component 1 has no event at the time of the start,
every play of both components ends with a waypoint move, and the moves of component 1 inside an
event have no wait, the capabilities multiply (the repair of `ParAGacDecidedOfWaypointEnd` in
`Trial/Parallel/Relations.lean`, false as stated)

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
* `hsub₁`: every move of `G₁` inside an event (not a waypoint) has no wait, `WaitLaw.none`

The result is `GAC(g₁ ∧ g₂, (x₁, r, fresh)) = GAC₁(g₁, x₁) · GAC₂(g₂, r)`, GAC taken with the
standard weight `WaitLaw.discount ω (expFactor ω)` and the continuation 0, under `π₁`, `π₂` and
the product profile `Profile.par S₁ S₂ κ π₁ π₂` (proved). -/
theorem parA_gac_decided_of_subNoWait (hμ : GameSig.IsMatching S₁ S₂ μ κ)
    (hm : EventGameForm.ParMatched G₂ μ κ) (hG₁ : G₁.WF) (hG₂ : G₂.WF)
    (hwe₁ : G₁.WaypointBeforeEnd) (hwe₂ : G₂.WaypointBeforeEnd)
    (ht₁ : G₁.TimeInState WaitLaw.fixed t₁) (ht₂ : G₂.TimeInState WaitLaw.fixed t₂)
    (he₁ : G₁.EventTimes t₁ τ₁) (he₂ : G₂.EventTimes t₂ τ₂) {π₁ : Profile S₁ ℝ}
    {π₂ : Profile S₂ ℝ} (hπ₁ : π₁.IsPolicy) (hπ₂ : π₂.IsPolicy) (g₁ : X₁ → Bool) {g₂ : X₂ → Bool}
    {r : X₂} (hr : G₂.DecidedAtOnce (fun x => decide (x = r)) g₂ r)
    (hr0 : ∀ p, (G₂.pre r).Charges p → τ₂ p.2 = t₂ r) {x₁ : X₁} (hx : t₁ x₁ = t₂ r)
    (hx₁ : ∀ p, (G₁.pre x₁).Charges p → t₁ x₁ < τ₁ p.2) (ω : ℝ)
    (hsub₁ : ∀ m, G₁.IsMove m → G₁.wp m.e m.y = false → G₁.hold m = WaitLaw.none) :
    (G₁.parA G₂ μ κ WaitLaw.fixed t₁ τ₁ t₂ τ₂).gac
        ((G₁.parA G₂ μ κ WaitLaw.fixed t₁ τ₁ t₂ τ₂).weight (WaitLaw.discount ω (expFactor ω)))
        ((G₁.parA G₂ μ κ WaitLaw.fixed t₁ τ₁ t₂ τ₂).lift (Profile.par S₁ S₂ κ π₁ π₂))
        (fun x => g₁ x.1 && g₂ x.2.1) (fun _ => 0) (x₁, r, .fresh)
      = G₁.gac (G₁.weight (WaitLaw.discount ω (expFactor ω))) (G₁.lift π₁) g₁ (fun _ => 0) x₁ *
        G₂.gac (G₂.weight (WaitLaw.discount ω (expFactor ω))) (G₂.lift π₂) g₂ (fun _ => 0) r := by
  have hσ₁ : (G₁.lift π₁).OnMenu G₁ := fun e y a h => hπ₁.onMenu e _ a h
  have hσ₂ : (G₂.lift π₂).OnMenu G₂ := fun e y a h => hπ₂.onMenu e _ a h
  exact parSG_gac_decided G₁ G₂ μ κ WaitLaw.fixed t₁ τ₁ t₂ τ₂ hm hG₁ hG₂ ht₁ ht₂ he₁ he₂ hwe₂
    hsub₁ (WaitLaw.discount ω (expFactor ω)) (by rw [WaitLaw.discount_fixed, expFactor_zero])
    _ (parSG_lift_par_onMenu G₁ G₂ μ κ WaitLaw.fixed t₁ τ₁ t₂ τ₂ hπ₁.onMenu hπ₂.onMenu) _ hσ₁ _
    ⟨hσ₂, fun _ p _ hne => hπ₂.prob p.1 _ hne⟩ (fun _ _ _ => rfl) g₁ g₂ _ r hr hr0 x₁ hx hx₁
    fun p hp q => by
      change (π₂ p.1 (G₂.info (μ (κ (S₂.owner p.1))) p.2)).map Sum.inr = _
      rw [hm _ _ hp]
      rfl

end Repair

end SafeAgents
