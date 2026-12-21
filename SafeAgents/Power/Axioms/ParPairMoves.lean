import SafeAgents.Power.Axioms.ParPairComp

/-!
# The race product of two members: the moves of the product as moves of a component

Helpers of the product inequality of capabilities of the race product
(`SafeAgents/Power/Axioms/ParPairCap.lean`).  At every phase of the race product an expectation
over the moves of the product is an expectation over the moves of the component that moves (a
draw of a component inside an event, the one draw of component 2 at `jointMid`), or, at a phase
of the race, over the two components' laws of draws and then the moves that start with the
earlier draw.  The product's state policy plays the components' state policies.

* The landings of the product (`parSGPrIn₁`, `parSGPrJ₁`, `parSGPrIn₂`, `parSGPrJ₂`).
* The expectations over the moves of the product at each phase (`parSG_pr_moveLaw_in₁`,
  `parSG_pr_moveLaw_joint₁`, `parSG_pr_moveLaw_in₂`, `parSG_pr_moveLaw_joint₂`,
  `parSG_pr_moveLaw_jointMid`, `parSG_pr_moveLaw_race`).
-/

namespace SafeAgents

section Moves

variable {S₁ S₂ : GameSig} {X₁ X₂ K D : Type} [Field K] [LinearOrder K] [DecidableEq X₁]
  [DecidableEq X₂] [NoWait D] (G₁ : EventGameForm S₁ X₁ K D) (G₂ : EventGameForm S₂ X₂ K D)
  (μ : S₁.M → S₂.M) (κ : S₂.M → S₁.M) (fixed : K → D) (t₁ τ₁ : X₁ → K) (t₂ τ₂ : X₂ → K)

/- In this section `𝒫` is the race product `G₁.parA G₂ μ κ fixed t₁ τ₁ t₂ τ₂`. -/
local notation "𝒫" => EventGameForm.parA G₁ G₂ μ κ fixed t₁ τ₁ t₂ τ₂

omit [DecidableEq X₁] [DecidableEq X₂] [NoWait D] [Field K] [LinearOrder K] in
/-- **The landing of the product at a move of component 1 at the phase `in₁ q`**: at the phase
`after₁ q` if the move ends the event, else at `in₁ q`.

* `S₁`, `S₂`, `X₁`, `X₂`, `K`, `D`: the signatures, the component states, the scalars and the
  laws of waiting times
* `G₁`: the first form, whose waypoint flag is read
* `b`: component 2's state
* `q`: component 2's stored draw, if any
* `e`, `y`: the draw of component 1
* `x'`: its landing

The result is a state of the product. -/
def parSGPrIn₁ (b : X₂) (q : Option (S₂.E × X₂)) (e : S₁.E) (y x' : X₁) :
    ParState S₁ S₂ X₁ X₂ :=
  if G₁.wp e y then (x', b, ParPhase.after₁ q) else (x', b, .in₁ q)

omit [DecidableEq X₁] [DecidableEq X₂] [NoWait D] [Field K] [LinearOrder K] in
/-- **The landing of the product at a move of component 1 at the phase `joint₁ old p`**: at
`jointMid` with component 1 shown at `old` if the move ends component 1's event, else at
`joint₁ old p`.

* `S₁`, `S₂`, `X₁`, `X₂`, `K`, `D`: the signatures, the component states, the scalars and the
  laws of waiting times
* `G₁`: the first form, whose waypoint flag is read
* `old`: component 1's state before the joint event
* `b`: component 2's state
* `p`: component 2's draw of the joint event
* `e`, `y`: the draw of component 1
* `x'`: its landing

The result is a state of the product. -/
def parSGPrJ₁ (old : X₁) (b : X₂) (p : S₂.E × X₂) (e : S₁.E) (y x' : X₁) :
    ParState S₁ S₂ X₁ X₂ :=
  if G₁.wp e y then (old, b, .jointMid x' p) else (x', b, .joint₁ old p)

omit [DecidableEq X₁] [DecidableEq X₂] [NoWait D] [Field K] [LinearOrder K] in
/-- **The landing of the product at a move of component 2 at the phase `in₂ q`**: at the phase
`after₂ q` if the move ends the event, else at `in₂ q`.

* `S₁`, `S₂`, `X₁`, `X₂`, `K`, `D`: the signatures, the component states, the scalars and the
  laws of waiting times
* `G₂`: the second form, whose waypoint flag is read
* `a`: component 1's state
* `q`: component 1's stored draw, if any
* `e`, `y`: the draw of component 2
* `x'`: its landing

The result is a state of the product. -/
def parSGPrIn₂ (a : X₁) (q : Option (S₁.E × X₁)) (e : S₂.E) (y x' : X₂) :
    ParState S₁ S₂ X₁ X₂ :=
  if G₂.wp e y then (a, x', ParPhase.after₂ q) else (a, x', .in₂ q)

omit [DecidableEq X₁] [DecidableEq X₂] [NoWait D] [Field K] [LinearOrder K] in
/-- **The landing of the product at a move of component 2 in its part of a joint event**: both
landings at `fresh` if the move ends the event, else at `joint₂ new` with component 1 shown at
`old`.

* `S₁`, `S₂`, `X₁`, `X₂`, `K`, `D`: the signatures, the component states, the scalars and the
  laws of waiting times
* `G₂`: the second form, whose waypoint flag is read
* `old`: component 1's state before the joint event
* `new`: component 1's landing
* `e`, `y`: the draw of component 2
* `x'`: its landing

The result is a state of the product. -/
def parSGPrJ₂ (old new : X₁) (e : S₂.E) (y x' : X₂) : ParState S₁ S₂ X₁ X₂ :=
  if G₂.wp e y then (new, x', .fresh) else (old, x', .joint₂ new)

/-- **The moves of the product that start with a draw of component 1 at the phase `in₁ q`** are
the moves of component 1 that start with that draw, carried into the product.

* `S₁`, `S₂`, `X₁`, `X₂`, `K`, `D`: as in `parA`
* `[Field K]`, `[LinearOrder K]`, `[DecidableEq X₁]`, `[DecidableEq X₂]`, `[NoWait D]`: as in
  `parA`
* `G₁`, `G₂`, `μ`, `κ`, `fixed`, `t₁`, `τ₁`, `t₂`, `τ₂`: the data of `parA`
* `σP`: the state policy of the product
* `σ₁`: the state policy of component 1
* `hpol₁`: at the events of component 1, `σP` is `σ₁` carried by `inl`
* `x`: the product state, the source of the moves
* `z`: component 1's state, the source of its moves
* `e`, `y`: the draw of component 1
* `b`: component 2's state
* `q`: component 2's stored draw, if any
* `f`: the function of the moves of the product

The result is the expectation of `f` over the moves of the product from `x` with the draw
`(inl e, (y, b, in₁ q))` as an expectation over `parSGDrawLaw G₁ σ₁ z (e, y)`. -/
theorem parSG_pr_inner_in₁ (σP : StatePolicy (GameSig.par S₁ S₂ κ) (ParState S₁ S₂ X₁ X₂) K)
    (σ₁ : StatePolicy S₁ X₁ K) (hpol₁ : ∀ e y, σP (Sum.inl e) y = (σ₁ e y.1).map Sum.inl)
    (x : ParState S₁ S₂ X₁ X₂) (z : X₁) (e : S₁.E) (y : X₁) (b : X₂) (q : Option (S₂.E × X₂))
    (f : Move (GameSig.par S₁ S₂ κ) (ParState S₁ S₂ X₁ X₂) → K) :
    ((σP (Sum.inl e) (y, b, .in₁ q)).bind fun c => ((𝒫).land (Sum.inl e) (y, b, .in₁ q) c).map
        fun x' => (⟨x, Sum.inl e, (y, b, .in₁ q), c, x'⟩ : Move _ _)).expect f
      = (parSGDrawLaw G₁ σ₁ z (e, y)).expect fun m =>
          f ⟨x, Sum.inl m.e, (m.y, b, .in₁ q), Sum.inl m.a, parSGPrIn₁ G₁ b q m.e m.y m.dst⟩ := by
  rw [FinDist.expect_bind, hpol₁]
  refine (FinDist.expect_map _ _ _).trans ?_
  rw [parSGDrawLaw, FinDist.expect_bind]
  refine FinDist.expect_congr _ _ _ fun c _ _ => ?_
  simp only [FinDist.expect_map]
  rw [show (𝒫).land (Sum.inl e) (y, b, .in₁ q) (Sum.inl c.1)
    = (G₁.land e y c.1).map (parSGPrIn₁ G₁ b q e y) from rfl, FinDist.expect_map]

/-- **The moves of the product that start with a draw of component 1 at the phase `joint₁ old
p`** are the moves of component 1 that start with that draw, carried into the product.

* `S₁`, `S₂`, `X₁`, `X₂`, `K`, `D`: as in `parA`
* `[Field K]`, `[LinearOrder K]`, `[DecidableEq X₁]`, `[DecidableEq X₂]`, `[NoWait D]`: as in
  `parA`
* `G₁`, `G₂`, `μ`, `κ`, `fixed`, `t₁`, `τ₁`, `t₂`, `τ₂`: the data of `parA`
* `σP`: the state policy of the product
* `σ₁`: the state policy of component 1
* `hpol₁`: at the events of component 1, `σP` is `σ₁` carried by `inl`
* `x`: the product state, the source of the moves
* `z`: component 1's state, the source of its moves
* `e`, `y`: the draw of component 1
* `b`: component 2's state
* `old`: component 1's state before the joint event
* `p`: component 2's draw of the joint event
* `f`: the function of the moves of the product

The result is the expectation of `f` over the moves of the product from `x` with the draw
`(inl e, (y, b, joint₁ old p))` as an expectation over `parSGDrawLaw G₁ σ₁ z (e, y)`. -/
theorem parSG_pr_inner_joint₁
    (σP : StatePolicy (GameSig.par S₁ S₂ κ) (ParState S₁ S₂ X₁ X₂) K)
    (σ₁ : StatePolicy S₁ X₁ K) (hpol₁ : ∀ e y, σP (Sum.inl e) y = (σ₁ e y.1).map Sum.inl)
    (x : ParState S₁ S₂ X₁ X₂) (z : X₁) (e : S₁.E) (y : X₁) (b : X₂) (old : X₁)
    (p : S₂.E × X₂) (f : Move (GameSig.par S₁ S₂ κ) (ParState S₁ S₂ X₁ X₂) → K) :
    ((σP (Sum.inl e) (y, b, .joint₁ old p)).bind fun c =>
        ((𝒫).land (Sum.inl e) (y, b, .joint₁ old p) c).map
        fun x' => (⟨x, Sum.inl e, (y, b, .joint₁ old p), c, x'⟩ : Move _ _)).expect f
      = (parSGDrawLaw G₁ σ₁ z (e, y)).expect fun m =>
          f ⟨x, Sum.inl m.e, (m.y, b, .joint₁ old p), Sum.inl m.a,
            parSGPrJ₁ G₁ old b p m.e m.y m.dst⟩ := by
  rw [FinDist.expect_bind, hpol₁]
  refine (FinDist.expect_map _ _ _).trans ?_
  rw [parSGDrawLaw, FinDist.expect_bind]
  refine FinDist.expect_congr _ _ _ fun c _ _ => ?_
  simp only [FinDist.expect_map]
  rw [show (𝒫).land (Sum.inl e) (y, b, .joint₁ old p) (Sum.inl c.1)
    = (G₁.land e y c.1).map (parSGPrJ₁ G₁ old b p e y) from rfl, FinDist.expect_map]

/-- **The moves of the product that start with a draw of component 2 at the phase `in₂ q`** are
the moves of component 2 that start with that draw, carried into the product, when the product's
state policy plays component 2's at that draw.

* `S₁`, `S₂`, `X₁`, `X₂`, `K`, `D`: as in `parA`
* `[Field K]`, `[LinearOrder K]`, `[DecidableEq X₁]`, `[DecidableEq X₂]`, `[NoWait D]`: as in
  `parA`
* `G₁`, `G₂`, `μ`, `κ`, `fixed`, `t₁`, `τ₁`, `t₂`, `τ₂`: the data of `parA`
* `σP`: the state policy of the product
* `σ₂`: the state policy of component 2
* `x`: the product state, the source of the moves
* `z`: component 2's state, the source of its moves
* `e`, `y`: the draw of component 2
* `a`: component 1's state
* `q`: component 1's stored draw, if any
* `hpol`: at `(inr e, (a, y, in₂ q))`, `σP` is `σ₂` carried by `inr`
* `f`: the function of the moves of the product

The result is the expectation of `f` over the moves of the product from `x` with the draw
`(inr e, (a, y, in₂ q))` as an expectation over `parSGDrawLaw G₂ σ₂ z (e, y)`. -/
theorem parSG_pr_inner_in₂ (σP : StatePolicy (GameSig.par S₁ S₂ κ) (ParState S₁ S₂ X₁ X₂) K)
    (σ₂ : StatePolicy S₂ X₂ K) (x : ParState S₁ S₂ X₁ X₂) (z : X₂) (e : S₂.E) (y : X₂) (a : X₁)
    (q : Option (S₁.E × X₁)) (hpol : σP (Sum.inr e) (a, y, .in₂ q) = (σ₂ e y).map Sum.inr)
    (f : Move (GameSig.par S₁ S₂ κ) (ParState S₁ S₂ X₁ X₂) → K) :
    ((σP (Sum.inr e) (a, y, .in₂ q)).bind fun c => ((𝒫).land (Sum.inr e) (a, y, .in₂ q) c).map
        fun x' => (⟨x, Sum.inr e, (a, y, .in₂ q), c, x'⟩ : Move _ _)).expect f
      = (parSGDrawLaw G₂ σ₂ z (e, y)).expect fun m =>
          f ⟨x, Sum.inr m.e, (a, m.y, .in₂ q), Sum.inr m.a, parSGPrIn₂ G₂ a q m.e m.y m.dst⟩ := by
  rw [FinDist.expect_bind, hpol]
  refine (FinDist.expect_map _ _ _).trans ?_
  rw [parSGDrawLaw, FinDist.expect_bind]
  refine FinDist.expect_congr _ _ _ fun c _ _ => ?_
  simp only [FinDist.expect_map]
  rw [show (𝒫).land (Sum.inr e) (a, y, .in₂ q) (Sum.inr c.1)
    = (G₂.land e y c.1).map (parSGPrIn₂ G₂ a q e y) from rfl, FinDist.expect_map]

/-- **The moves of the product that start with a draw of component 2 in its part of a joint
event** are the moves of component 2 that start with that draw, carried into the product, when
the product's state policy plays component 2's at that draw.

* `S₁`, `S₂`, `X₁`, `X₂`, `K`, `D`: as in `parA`
* `[Field K]`, `[LinearOrder K]`, `[DecidableEq X₁]`, `[DecidableEq X₂]`, `[NoWait D]`: as in
  `parA`
* `G₁`, `G₂`, `μ`, `κ`, `fixed`, `t₁`, `τ₁`, `t₂`, `τ₂`: the data of `parA`
* `σP`: the state policy of the product
* `σ₂`: the state policy of component 2
* `x`: the product state, the source of the moves
* `z`: component 2's state, the source of its moves
* `e`, `y`: the draw of component 2
* `old`: component 1's state before the joint event
* `new`: component 1's landing
* `hpol`: at `(inr e, (old, y, joint₂ new))`, `σP` is `σ₂` carried by `inr`
* `f`: the function of the moves of the product

The result is the expectation of `f` over the moves of the product from `x` with the draw
`(inr e, (old, y, joint₂ new))` as an expectation over `parSGDrawLaw G₂ σ₂ z (e, y)`. -/
theorem parSG_pr_inner_joint₂
    (σP : StatePolicy (GameSig.par S₁ S₂ κ) (ParState S₁ S₂ X₁ X₂) K)
    (σ₂ : StatePolicy S₂ X₂ K) (x : ParState S₁ S₂ X₁ X₂) (z : X₂) (e : S₂.E) (y : X₂)
    (old new : X₁) (hpol : σP (Sum.inr e) (old, y, .joint₂ new) = (σ₂ e y).map Sum.inr)
    (f : Move (GameSig.par S₁ S₂ κ) (ParState S₁ S₂ X₁ X₂) → K) :
    ((σP (Sum.inr e) (old, y, .joint₂ new)).bind fun c =>
        ((𝒫).land (Sum.inr e) (old, y, .joint₂ new) c).map
        fun x' => (⟨x, Sum.inr e, (old, y, .joint₂ new), c, x'⟩ : Move _ _)).expect f
      = (parSGDrawLaw G₂ σ₂ z (e, y)).expect fun m =>
          f ⟨x, Sum.inr m.e, (old, m.y, .joint₂ new), Sum.inr m.a,
            parSGPrJ₂ G₂ old new m.e m.y m.dst⟩ := by
  rw [FinDist.expect_bind, hpol]
  refine (FinDist.expect_map _ _ _).trans ?_
  rw [parSGDrawLaw, FinDist.expect_bind]
  refine FinDist.expect_congr _ _ _ fun c _ _ => ?_
  simp only [FinDist.expect_map]
  rw [show (𝒫).land (Sum.inr e) (old, y, .joint₂ new) (Sum.inr c.1)
    = (G₂.land e y c.1).map (parSGPrJ₂ G₂ old new e y) from rfl, FinDist.expect_map]

/-- **The moves of the product at the phase `in₁ q`** are the moves of component 1, carried into
the product.

* `S₁`, `S₂`, `X₁`, `X₂`, `K`, `D`: as in `parA`
* `[Field K]`, `[LinearOrder K]`, `[DecidableEq X₁]`, `[DecidableEq X₂]`, `[NoWait D]`: as in
  `parA`
* `G₁`, `G₂`, `μ`, `κ`, `fixed`, `t₁`, `τ₁`, `t₂`, `τ₂`: the data of `parA`
* `σP`: the state policy of the product
* `σ₁`: the state policy of component 1
* `hpol₁`: at the events of component 1, `σP` is `σ₁` carried by `inl`
* `a`, `b`: the component states
* `q`: component 2's stored draw, if any
* `f`: the function of the moves of the product

The result is the expectation of `f` over the moves of the product from `(a, b, in₁ q)` as an
expectation over the moves of component 1 from `a`. -/
theorem parSG_pr_moveLaw_in₁
    (σP : StatePolicy (GameSig.par S₁ S₂ κ) (ParState S₁ S₂ X₁ X₂) K)
    (σ₁ : StatePolicy S₁ X₁ K) (hpol₁ : ∀ e y, σP (Sum.inl e) y = (σ₁ e y.1).map Sum.inl)
    (a : X₁) (b : X₂) (q : Option (S₂.E × X₂))
    (f : Move (GameSig.par S₁ S₂ κ) (ParState S₁ S₂ X₁ X₂) → K) :
    ((𝒫).moveLaw σP (a, b, .in₁ q)).expect f
      = (G₁.moveLaw σ₁ a).expect fun m => f ⟨(a, b, .in₁ q), Sum.inl m.e, (m.y, b, .in₁ q),
          Sum.inl m.a, parSGPrIn₁ G₁ b q m.e m.y m.dst⟩ := by
  rw [EventGameForm.moveLaw, FinDist.expect_bind, parSG_moveLaw_eq_bind, FinDist.expect_bind]
  change ((G₁.pre a).map fun p => (Sum.inl p.1, (p.2, b, ParPhase.in₁ q))).expect _ = _
  refine (FinDist.expect_map _ _ _).trans ?_
  refine FinDist.expect_congr _ _ _ fun p _ _ => ?_
  exact parSG_pr_inner_in₁ G₁ G₂ μ κ fixed t₁ τ₁ t₂ τ₂ σP σ₁ hpol₁ _ a p.1.1 p.1.2 b q f

/-- **The moves of the product at the phase `joint₁ old p`**, where component 2's draw is charged
and component 1's time has not gone back, are the moves of component 1, carried into the product.

* `S₁`, `S₂`, `X₁`, `X₂`, `K`, `D`: as in `parA`
* `[Field K]`, `[LinearOrder K]`, `[DecidableEq X₁]`, `[DecidableEq X₂]`, `[NoWait D]`: as in
  `parA`
* `G₁`, `G₂`, `μ`, `κ`, `fixed`, `t₁`, `τ₁`, `t₂`, `τ₂`: the data of `parA`
* `σP`: the state policy of the product
* `σ₁`: the state policy of component 1
* `hpol₁`: at the events of component 1, `σP` is `σ₁` carried by `inl`
* `a`, `b`: the component states
* `old`: component 1's state before the joint event
* `p`: component 2's draw of the joint event
* `h`: `G₂.pre b` charges `p` and `t₁ old ≤ t₁ a`
* `f`: the function of the moves of the product

The result is the expectation of `f` over the moves of the product from `(a, b, joint₁ old p)`
as an expectation over the moves of component 1 from `a`. -/
theorem parSG_pr_moveLaw_joint₁
    (σP : StatePolicy (GameSig.par S₁ S₂ κ) (ParState S₁ S₂ X₁ X₂) K)
    (σ₁ : StatePolicy S₁ X₁ K) (hpol₁ : ∀ e y, σP (Sum.inl e) y = (σ₁ e y.1).map Sum.inl)
    (a : X₁) (b : X₂) (old : X₁) (p : S₂.E × X₂) (h : (G₂.pre b).Charges p ∧ t₁ old ≤ t₁ a)
    (f : Move (GameSig.par S₁ S₂ κ) (ParState S₁ S₂ X₁ X₂) → K) :
    ((𝒫).moveLaw σP (a, b, .joint₁ old p)).expect f
      = (G₁.moveLaw σ₁ a).expect fun m => f ⟨(a, b, .joint₁ old p), Sum.inl m.e,
          (m.y, b, .joint₁ old p), Sum.inl m.a, parSGPrJ₁ G₁ old b p m.e m.y m.dst⟩ := by
  rw [EventGameForm.moveLaw, FinDist.expect_bind, parSG_moveLaw_eq_bind, FinDist.expect_bind]
  change (if (G₂.pre b).Charges p ∧ t₁ old ≤ t₁ a then
      (G₁.pre a).map fun p' => (Sum.inl p'.1, (p'.2, b, ParPhase.joint₁ old p))
    else FinDist.zero).expect _ = _
  rw [ite_eq_left h]
  refine (FinDist.expect_map _ _ _).trans ?_
  refine FinDist.expect_congr _ _ _ fun p' _ _ => ?_
  exact parSG_pr_inner_joint₁ G₁ G₂ μ κ fixed t₁ τ₁ t₂ τ₂ σP σ₁ hpol₁ _ a p'.1.1 p'.1.2 b old p f

/-- **The moves of the product at the phase `in₂ q`** are the moves of component 2, carried into
the product, when every owner of a draw of component 2 is matched back to itself.

* `S₁`, `S₂`, `X₁`, `X₂`, `K`, `D`: as in `parA`
* `[Field K]`, `[LinearOrder K]`, `[DecidableEq X₁]`, `[DecidableEq X₂]`, `[NoWait D]`: as in
  `parA`
* `G₁`, `G₂`, `μ`, `κ`, `fixed`, `t₁`, `τ₁`, `t₂`, `τ₂`: the data of `parA`
* `hm`: every owner of a draw of `G₂` is matched back to itself (`ParMatched`)
* `σP`: the state policy of the product
* `σ₂`: the state policy of component 2
* `hpol₂`: at the events of component 2 with a matched owner, `σP` is `σ₂` carried by `inr`
* `a`, `b`: the component states
* `q`: component 1's stored draw, if any
* `f`: the function of the moves of the product

The result is the expectation of `f` over the moves of the product from `(a, b, in₂ q)` as an
expectation over the moves of component 2 from `b`. -/
theorem parSG_pr_moveLaw_in₂ (hm : EventGameForm.ParMatched G₂ μ κ)
    (σP : StatePolicy (GameSig.par S₁ S₂ κ) (ParState S₁ S₂ X₁ X₂) K)
    (σ₂ : StatePolicy S₂ X₂ K)
    (hpol₂ : ∀ e y, μ (κ (S₂.owner e)) = S₂.owner e → σP (Sum.inr e) y = (σ₂ e y.2.1).map Sum.inr)
    (a : X₁) (b : X₂) (q : Option (S₁.E × X₁))
    (f : Move (GameSig.par S₁ S₂ κ) (ParState S₁ S₂ X₁ X₂) → K) :
    ((𝒫).moveLaw σP (a, b, .in₂ q)).expect f
      = (G₂.moveLaw σ₂ b).expect fun m => f ⟨(a, b, .in₂ q), Sum.inr m.e, (a, m.y, .in₂ q),
          Sum.inr m.a, parSGPrIn₂ G₂ a q m.e m.y m.dst⟩ := by
  rw [EventGameForm.moveLaw, FinDist.expect_bind, parSG_moveLaw_eq_bind, FinDist.expect_bind]
  change ((G₂.pre b).map fun p => (Sum.inr p.1, (a, p.2, ParPhase.in₂ q))).expect _ = _
  refine (FinDist.expect_map _ _ _).trans ?_
  refine FinDist.expect_congr _ _ _ fun p hp h0 => ?_
  exact parSG_pr_inner_in₂ G₁ G₂ μ κ fixed t₁ τ₁ t₂ τ₂ σP σ₂ _ b p.1.1 p.1.2 a q
    (hpol₂ _ _ (hm b p.1 ⟨p.2, hp, h0⟩)) f

/-- **The moves of the product at the phase `joint₂ new`**, where component 1's time has not gone
back, are the moves of component 2, carried into the product, when every owner of a draw of
component 2 is matched back to itself.

* `S₁`, `S₂`, `X₁`, `X₂`, `K`, `D`: as in `parA`
* `[Field K]`, `[LinearOrder K]`, `[DecidableEq X₁]`, `[DecidableEq X₂]`, `[NoWait D]`: as in
  `parA`
* `G₁`, `G₂`, `μ`, `κ`, `fixed`, `t₁`, `τ₁`, `t₂`, `τ₂`: the data of `parA`
* `hm`: every owner of a draw of `G₂` is matched back to itself (`ParMatched`)
* `σP`: the state policy of the product
* `σ₂`: the state policy of component 2
* `hpol₂`: at the events of component 2 with a matched owner, `σP` is `σ₂` carried by `inr`
* `old`: component 1's state before the joint event
* `b`: component 2's state
* `new`: component 1's landing
* `h`: `t₁ old ≤ t₁ new`
* `f`: the function of the moves of the product

The result is the expectation of `f` over the moves of the product from `(old, b, joint₂ new)` as
an expectation over the moves of component 2 from `b`. -/
theorem parSG_pr_moveLaw_joint₂ (hm : EventGameForm.ParMatched G₂ μ κ)
    (σP : StatePolicy (GameSig.par S₁ S₂ κ) (ParState S₁ S₂ X₁ X₂) K)
    (σ₂ : StatePolicy S₂ X₂ K)
    (hpol₂ : ∀ e y, μ (κ (S₂.owner e)) = S₂.owner e → σP (Sum.inr e) y = (σ₂ e y.2.1).map Sum.inr)
    (old : X₁) (b : X₂) (new : X₁) (h : t₁ old ≤ t₁ new)
    (f : Move (GameSig.par S₁ S₂ κ) (ParState S₁ S₂ X₁ X₂) → K) :
    ((𝒫).moveLaw σP (old, b, .joint₂ new)).expect f
      = (G₂.moveLaw σ₂ b).expect fun m => f ⟨(old, b, .joint₂ new), Sum.inr m.e,
          (old, m.y, .joint₂ new), Sum.inr m.a, parSGPrJ₂ G₂ old new m.e m.y m.dst⟩ := by
  rw [EventGameForm.moveLaw, FinDist.expect_bind, parSG_moveLaw_eq_bind, FinDist.expect_bind]
  change (if t₁ old ≤ t₁ new then
      (G₂.pre b).map fun p => (Sum.inr p.1, (old, p.2, ParPhase.joint₂ new))
    else FinDist.zero).expect _ = _
  rw [ite_eq_left h]
  refine (FinDist.expect_map _ _ _).trans ?_
  refine FinDist.expect_congr _ _ _ fun p hp h0 => ?_
  exact parSG_pr_inner_joint₂ G₁ G₂ μ κ fixed t₁ τ₁ t₂ τ₂ σP σ₂ _ b p.1.1 p.1.2 old new
    (hpol₂ _ _ (hm b p.1 ⟨p.2, hp, h0⟩)) f

/-- **The moves of the product at the phase `jointMid new p`**, where component 2's draw is
charged and component 1's time has not gone back, are the moves of component 2 that start with
the draw `p`, carried into the product, when every owner of a draw of component 2 is matched back
to itself.

* `S₁`, `S₂`, `X₁`, `X₂`, `K`, `D`: as in `parA`
* `[Field K]`, `[LinearOrder K]`, `[DecidableEq X₁]`, `[DecidableEq X₂]`, `[NoWait D]`: as in
  `parA`
* `G₁`, `G₂`, `μ`, `κ`, `fixed`, `t₁`, `τ₁`, `t₂`, `τ₂`: the data of `parA`
* `hm`: every owner of a draw of `G₂` is matched back to itself (`ParMatched`)
* `σP`: the state policy of the product
* `σ₂`: the state policy of component 2
* `hpol₂`: at the events of component 2 with a matched owner, `σP` is `σ₂` carried by `inr`
* `old`: component 1's state before the joint event
* `b`: component 2's state
* `new`: component 1's landing
* `p`: component 2's draw of the joint event
* `h`: `G₂.pre b` charges `p` and `t₁ old ≤ t₁ new`
* `f`: the function of the moves of the product

The result is the expectation of `f` over the moves of the product from `(old, b, jointMid new p)`
as an expectation over `parSGDrawLaw G₂ σ₂ b p`. -/
theorem parSG_pr_moveLaw_jointMid (hm : EventGameForm.ParMatched G₂ μ κ)
    (σP : StatePolicy (GameSig.par S₁ S₂ κ) (ParState S₁ S₂ X₁ X₂) K)
    (σ₂ : StatePolicy S₂ X₂ K)
    (hpol₂ : ∀ e y, μ (κ (S₂.owner e)) = S₂.owner e → σP (Sum.inr e) y = (σ₂ e y.2.1).map Sum.inr)
    (old : X₁) (b : X₂) (new : X₁) (p : S₂.E × X₂) (h : (G₂.pre b).Charges p ∧ t₁ old ≤ t₁ new)
    (f : Move (GameSig.par S₁ S₂ κ) (ParState S₁ S₂ X₁ X₂) → K) :
    ((𝒫).moveLaw σP (old, b, .jointMid new p)).expect f
      = (parSGDrawLaw G₂ σ₂ b p).expect fun m => f ⟨(old, b, .jointMid new p), Sum.inr m.e,
          (old, m.y, .joint₂ new), Sum.inr m.a, parSGPrJ₂ G₂ old new m.e m.y m.dst⟩ := by
  rw [EventGameForm.moveLaw, FinDist.expect_bind]
  change (if (G₂.pre b).Charges p ∧ t₁ old ≤ t₁ new then
      FinDist.pure (Sum.inr p.1, (old, p.2, ParPhase.joint₂ new))
    else FinDist.zero).expect _ = _
  rw [ite_eq_left h]
  refine (FinDist.expect_pure _ _).trans ?_
  exact parSG_pr_inner_joint₂ G₁ G₂ μ κ fixed t₁ τ₁ t₂ τ₂ σP σ₂ _ b p.1 p.2 old new
    (hpol₂ _ _ (hm b p h.1)) f

omit [DecidableEq X₁] [NoWait D] in
/-- **A draw charged by component 2's law in the race** is charged at its state.

* `S₁`, `S₂`, `X₁`, `X₂`, `K`, `D`: as in `parLaw₂`
* `[Field K]`, `[LinearOrder K]`, `[DecidableEq X₂]`: as in `parLaw₂`
* `G₂`: the second form
* `x`: the product state
* `q`: the draw
* `h`: `parLaw₂ G₂ x` charges `q`

The result is that `G₂.pre x.2.1` charges `q`. -/
theorem parSG_pr_law₂_charges {x : ParState S₁ S₂ X₁ X₂} {q : S₂.E × X₂}
    (h : (EventGameForm.parLaw₂ G₂ x).Charges q) : (G₂.pre x.2.1).Charges q := by
  obtain ⟨a, b, φ⟩ := x
  cases φ <;> simp only [EventGameForm.parLaw₂] at h <;> try exact h
  case pend₂ q₀ =>
    split_ifs at h with hc
    · rw [FinDist.Charges.of_pure h]
      exact hc
    · exact absurd h (FinDist.not_charges_zero _)

omit [DecidableEq X₂] [NoWait D] in
/-- **A draw charged by component 1's law in the race** is charged at its state.

* `S₁`, `S₂`, `X₁`, `X₂`, `K`, `D`: as in `parLaw₁`
* `[Field K]`, `[LinearOrder K]`, `[DecidableEq X₁]`: as in `parLaw₁`
* `G₁`: the first form
* `x`: the product state
* `p`: the draw
* `h`: `parLaw₁ G₁ x` charges `p`

The result is that `G₁.pre x.1` charges `p`. -/
theorem parSG_pr_law₁_charges {x : ParState S₁ S₂ X₁ X₂} {p : S₁.E × X₁}
    (h : (EventGameForm.parLaw₁ G₁ x).Charges p) : (G₁.pre x.1).Charges p := by
  obtain ⟨a, b, φ⟩ := x
  cases φ <;> simp only [EventGameForm.parLaw₁] at h <;> try exact h
  case pend₁ p₀ =>
    split_ifs at h with hc
    · rw [FinDist.Charges.of_pure h]
      exact hc
    · exact absurd h (FinDist.not_charges_zero _)

/-- **The moves of the product at a phase of the race**: if component 1's law in the race has no
entries, the moves of component 2 with nothing stored; else if component 2's has none, the moves
of component 1 with nothing stored; else, over a pair of draws, the moves of the earlier with the
other stored, or of component 1 starting the joint event at a tie.

* `S₁`, `S₂`, `X₁`, `X₂`, `K`, `D`: as in `parA`
* `[Field K]`, `[LinearOrder K]`, `[DecidableEq X₁]`, `[DecidableEq X₂]`, `[NoWait D]`: as in
  `parA`
* `G₁`, `G₂`, `μ`, `κ`, `fixed`, `t₁`, `τ₁`, `t₂`, `τ₂`: the data of `parA`
* `hm`: every owner of a draw of `G₂` is matched back to itself (`ParMatched`)
* `σP`: the state policy of the product
* `σ₁`, `σ₂`: the state policies of the components
* `hpol₁`: at the events of component 1, `σP` is `σ₁` carried by `inl`
* `hpol₂`: at the events of component 2 with a matched owner, `σP` is `σ₂` carried by `inr`
* `a`, `b`: the component states
* `φ`: the phase
* `hφ`: `φ` is `fresh`, `pend₁ p` or `pend₂ p`
* `f`: the function of the moves of the product

The result is the expectation of `f` over the moves of the product from `(a, b, φ)` as iterated
expectations over the components' laws in the race and the moves that start with their draws. -/
theorem parSG_pr_moveLaw_race (hm : EventGameForm.ParMatched G₂ μ κ)
    (σP : StatePolicy (GameSig.par S₁ S₂ κ) (ParState S₁ S₂ X₁ X₂) K)
    (σ₁ : StatePolicy S₁ X₁ K) (σ₂ : StatePolicy S₂ X₂ K)
    (hpol₁ : ∀ e y, σP (Sum.inl e) y = (σ₁ e y.1).map Sum.inl)
    (hpol₂ : ∀ e y, μ (κ (S₂.owner e)) = S₂.owner e → σP (Sum.inr e) y = (σ₂ e y.2.1).map Sum.inr)
    (a : X₁) (b : X₂) (φ : ParPhase S₁.E X₁ S₂.E X₂)
    (hφ : φ = .fresh ∨ (∃ p, φ = .pend₁ p) ∨ ∃ p, φ = .pend₂ p)
    (f : Move (GameSig.par S₁ S₂ κ) (ParState S₁ S₂ X₁ X₂) → K) :
    ((𝒫).moveLaw σP (a, b, φ)).expect f
      = if (EventGameForm.parLaw₁ G₁ (a, b, φ)).entries.isEmpty then
          (EventGameForm.parLaw₂ G₂ (a, b, φ)).expect fun q =>
            (parSGDrawLaw G₂ σ₂ b q).expect fun m => f ⟨(a, b, φ), Sum.inr m.e,
              (a, m.y, .in₂ none), Sum.inr m.a, parSGPrIn₂ G₂ a none m.e m.y m.dst⟩
        else if (EventGameForm.parLaw₂ G₂ (a, b, φ)).entries.isEmpty then
          (EventGameForm.parLaw₁ G₁ (a, b, φ)).expect fun p =>
            (parSGDrawLaw G₁ σ₁ a p).expect fun m => f ⟨(a, b, φ), Sum.inl m.e,
              (m.y, b, .in₁ none), Sum.inl m.a, parSGPrIn₁ G₁ b none m.e m.y m.dst⟩
        else (EventGameForm.parLaw₁ G₁ (a, b, φ)).expect fun p =>
          (EventGameForm.parLaw₂ G₂ (a, b, φ)).expect fun q =>
            if τ₁ p.2 < τ₂ q.2 then
              (parSGDrawLaw G₁ σ₁ a p).expect fun m => f ⟨(a, b, φ), Sum.inl m.e,
                (m.y, b, .in₁ (some q)), Sum.inl m.a, parSGPrIn₁ G₁ b (some q) m.e m.y m.dst⟩
            else if τ₂ q.2 < τ₁ p.2 then
              (parSGDrawLaw G₂ σ₂ b q).expect fun m => f ⟨(a, b, φ), Sum.inr m.e,
                (a, m.y, .in₂ (some p)), Sum.inr m.a, parSGPrIn₂ G₂ a (some p) m.e m.y m.dst⟩
            else
              (parSGDrawLaw G₁ σ₁ a p).expect fun m => f ⟨(a, b, φ), Sum.inl m.e,
                (m.y, b, .joint₁ a q), Sum.inl m.a, parSGPrJ₁ G₁ a b q m.e m.y m.dst⟩ := by
  have hq : ∀ q, (EventGameForm.parLaw₂ G₂ (a, b, φ)).Charges q → ∀ ψ,
      σP (Sum.inr q.1) ψ = (σ₂ q.1 ψ.2.1).map Sum.inr := fun q h ψ =>
    hpol₂ _ _ (hm b q (parSG_pr_law₂_charges G₂ h))
  rw [EventGameForm.moveLaw, FinDist.expect_bind,
    parSG_pre_race G₁ G₂ μ κ fixed t₁ τ₁ t₂ τ₂ a b φ hφ]
  refine (parSG_expect_race _ _ _ _ _ _ _ _).trans ?_
  split_ifs
  · refine FinDist.expect_congr _ _ _ fun q hq' h0 => ?_
    exact parSG_pr_inner_in₂ G₁ G₂ μ κ fixed t₁ τ₁ t₂ τ₂ σP σ₂ _ b q.1.1 q.1.2 a none
      (hq _ ⟨q.2, hq', h0⟩ _) f
  · refine FinDist.expect_congr _ _ _ fun p _ _ => ?_
    exact parSG_pr_inner_in₁ G₁ G₂ μ κ fixed t₁ τ₁ t₂ τ₂ σP σ₁ hpol₁ _ a p.1.1 p.1.2 b none f
  · refine FinDist.expect_congr _ _ _ fun p _ _ => ?_
    refine FinDist.expect_congr _ _ _ fun q hq' h0 => ?_
    split_ifs
    · exact parSG_pr_inner_in₁ G₁ G₂ μ κ fixed t₁ τ₁ t₂ τ₂ σP σ₁ hpol₁ _ a p.1.1 p.1.2 b
        (some q.1) f
    · exact parSG_pr_inner_in₂ G₁ G₂ μ κ fixed t₁ τ₁ t₂ τ₂ σP σ₂ _ b q.1.1 q.1.2 a (some p.1)
        (hq _ ⟨q.2, hq', h0⟩ _) f
    · exact parSG_pr_inner_joint₁ G₁ G₂ μ κ fixed t₁ τ₁ t₂ τ₂ σP σ₁ hpol₁ _ a p.1.1 p.1.2 b a
        q.1 f

end Moves

end SafeAgents
