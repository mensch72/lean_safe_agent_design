import SafeAgents.Power.Axioms.ParDecidedGac

/-!
# The race product with a component decided at once: the capability of a pair goal

The capability of a pair goal at `(x₁, r, fresh)`, where component 2 is decided at once at `r`
(`parSG_gac_decided` in `SafeAgents/Power/Axioms/ParDecidedGac.lean`), for the closed policy of
the human's pair goal in the race product.  At the draws of the product that policy is the image
of the components' closed policies: the owner of a draw of component 2 is matched back to itself.
At an event of component 2 whose owner is not matched back to itself it may leave the menu; it is
replaced by its part on the menu, which has the same capabilities.

* Capabilities depend on a state policy only at the draws of the form (`parSG_moveLaw_congr`,
  `parSG_gacBelow_congr`, `parSG_gac_congr`); the part of a state policy on the menu
  (`parSGMenuPart`, `parSG_menuPart_onMenu`, `parSG_menuPart_eq`).
* The draws of an event of component 2 in the product (`parSG_law₂_charges_pre`,
  `parSG_pre_charges`, `parSG_pre_charges_inr`); the closed policies at an event of component 2
  with a matched owner (`parSG_closeWith_inr`); the menus of the product at the events of each
  component (`parSG_menu_inl`, `parSG_menu_inr`).
* (PE2) for the closed policies of two records (`parSG_gac_decided_closeWith`).
* The repairs of the statements formerly named `parA_decided_cap_of_waypointEnd` and
  `parA_decided_cap_of_waypointEnd'` (false as stated, ruling 112;
  `Trial/Parallel/TickProduct.lean` and `Trial/Parallel/SemiMarkovProduct.lean`):
  `parA_decided_cap_of_carrier` and `parA_decided_cap_of_carrier'`, with both goals in the goal
  sets.
-/

namespace SafeAgents

/-! ### Capabilities at the draws of a form -/

section Congr

variable {S : GameSig} {X K D : Type} [Semiring K]

/-- **The law of one move depends on the state policy only at the draws**: two state policies
equal at every draw charged by the pre-event kernel give the same expectations under the law of
one move.

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times
* `[Semiring K]`: the scalars, a semiring
* `G`: the game form
* `σ`, `σ'`: the two state policies
* `hσ`: they are equal at every draw `p` charged by `G.pre x`, for every state `x`
* `x`: the state the move starts from
* `f`: the function of the move whose expectation is taken

The result is the equation `E[f] = E'[f]` of the expectations of `f` under `G.moveLaw σ x` and
under `G.moveLaw σ' x`. -/
theorem parSG_moveLaw_congr (G : EventGameForm S X K D) (σ σ' : StatePolicy S X K)
    (hσ : ∀ x p, (G.pre x).Charges p → σ p.1 p.2 = σ' p.1 p.2) (x : X) (f : Move S X → K) :
    (G.moveLaw σ x).expect f = (G.moveLaw σ' x).expect f := by
  unfold EventGameForm.moveLaw
  rw [FinDist.expect_bind, FinDist.expect_bind]
  refine FinDist.expect_congr _ _ _ fun q hq hq0 => ?_
  rw [hσ x q.1 ⟨q.2, hq, hq0⟩]

/-- **The capability below a state depends on the state policy only at the draws**: two state
policies equal at every draw charged by the pre-event kernel have the same capability below every
state, for every weight, target and continuation value.

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times
* `[Semiring K]`: the scalars, a semiring
* `G`: the game form
* `w`: the weight of every move
* `σ`, `σ'`: the two state policies
* `hσ`: they are equal at every draw `p` charged by `G.pre x`, for every state `x`
* `g`: the target states
* `cont`: the continuation value at the end
* `x`: the state

The result is the equation `G.gacBelow w σ g cont x = G.gacBelow w σ' g cont x`. -/
theorem parSG_gacBelow_congr (G : EventGameForm S X K D) (w : Move S X → K)
    (σ σ' : StatePolicy S X K) (hσ : ∀ x p, (G.pre x).Charges p → σ p.1 p.2 = σ' p.1 p.2)
    (g : X → Bool) (cont : X → K) (x : X) :
    G.gacBelow w σ g cont x = G.gacBelow w σ' g cont x := by
  have hsim := parSG_rankRec_sim G G σ' σ (fun m => w m • if G.hit g m then 1 else 0)
    (fun m => w m • if G.hit g m then 1 else 0) (fun m => w m * if G.hit g m then 0 else 1)
    (fun m => w m * if G.hit g m then 0 else 1) cont cont (fun _ => True) id (fun _ m => m)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun z _ f => parSG_moveLaw_congr G σ σ' hσ z f)
    (fun _ _ _ _ => ⟨trivial, rfl, rfl, rfl⟩)
  unfold EventGameForm.gacBelow EventGameForm.linValue linSolve rankFix
  exact hsim _ x trivial

/-- **The capability depends on the state policy only at the draws**: as
`parSG_gacBelow_congr`, for the capability `gac` itself.

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times
* `[Semiring K]`: the scalars, a semiring
* `G`: the game form
* `w`: the weight of every move
* `σ`, `σ'`: the two state policies
* `hσ`: they are equal at every draw `p` charged by `G.pre x`, for every state `x`
* `g`: the target states
* `cont`: the continuation value at the end
* `x`: the state

The result is the equation `G.gac w σ g cont x = G.gac w σ' g cont x`. -/
theorem parSG_gac_congr (G : EventGameForm S X K D) (w : Move S X → K)
    (σ σ' : StatePolicy S X K) (hσ : ∀ x p, (G.pre x).Charges p → σ p.1 p.2 = σ' p.1 p.2)
    (g : X → Bool) (cont : X → K) (x : X) : G.gac w σ g cont x = G.gac w σ' g cont x := by
  unfold EventGameForm.gac
  rw [parSG_gacBelow_congr G w σ σ' hσ g cont x]

open Classical in
/-- **The part of a state policy on the menu**: the state policy itself at every pair of an event
type and a pre-event state where it charges actions of the menu only, the zero distribution
elsewhere.

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times
* `[Semiring K]`: the scalars, whose 0 is read by `Charges`
* `G`: the game form whose menus are read
* `σ`: the state policy

The result is a state policy, on the menu of `G` (`parSG_menuPart_onMenu`). -/
noncomputable def parSGMenuPart (G : EventGameForm S X K D) (σ : StatePolicy S X K) :
    StatePolicy S X K := fun e y =>
  if ∀ a, (σ e y).Charges a → a ∈ G.menuAt e y then σ e y else FinDist.zero

/-- **The part on the menu is on the menu.**

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times
* `[Semiring K]`: the scalars, whose 0 is read by `Charges`
* `G`: the game form whose menus are read
* `σ`: the state policy

The result is that `parSGMenuPart G σ` charges actions of the menu of `G` only. -/
theorem parSG_menuPart_onMenu (G : EventGameForm S X K D) (σ : StatePolicy S X K) :
    (parSGMenuPart G σ).OnMenu G := by
  intro e y a ha
  unfold parSGMenuPart at ha
  split_ifs at ha with h
  · exact h a ha
  · exact absurd ha (FinDist.not_charges_zero _)

/-- **Where a state policy is on the menu, its part on the menu is the state policy.**

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times
* `[Semiring K]`: the scalars, whose 0 is read by `Charges`
* `G`: the game form whose menus are read
* `σ`: the state policy
* `e`, `y`: the event type and the pre-event state
* `h`: `σ e y` charges actions of the menu of `G` at `(e, y)` only

The result is the equation `parSGMenuPart G σ e y = σ e y`. -/
theorem parSG_menuPart_eq (G : EventGameForm S X K D) (σ : StatePolicy S X K) {e : S.E} {y : X}
    (h : ∀ a, (σ e y).Charges a → a ∈ G.menuAt e y) : parSGMenuPart G σ e y = σ e y := by
  unfold parSGMenuPart
  split_ifs
  rfl

end Congr

/-! ### The draws, closed policies and menus of the product at events of component 2 -/

section Draws

variable {S₁ S₂ : GameSig} {X₁ X₂ K D : Type} [Ring K] [LinearOrder K] [DecidableEq X₁]
  [DecidableEq X₂] [NoWait D] (G₁ : EventGameForm S₁ X₁ K D) (G₂ : EventGameForm S₂ X₂ K D)
  (μ : S₁.M → S₂.M) (κ : S₂.M → S₁.M) (fixed : K → D) (t₁ τ₁ : X₁ → K) (t₂ τ₂ : X₂ → K)

omit [DecidableEq X₁] [NoWait D] in
/-- A draw of component 2's race law is a draw of its pre-event kernel.

* `S₁`, `S₂`, `X₁`, `X₂`, `K`, `D`: the signatures, the component states, the scalars and the
  laws of waiting times
* `[Ring K]`, `[LinearOrder K]`, `[DecidableEq X₂]`: as in `parLaw₂`
* `G₂`: the second form
* `x`: the product state
* `p`: the draw
* `h`: `parLaw₂ G₂ x` charges `p`

The result is that `G₂.pre x.2.1` charges `p`. -/
theorem parSG_law₂_charges_pre {x : ParState S₁ S₂ X₁ X₂} {p : S₂.E × X₂}
    (h : (EventGameForm.parLaw₂ G₂ x).Charges p) : (G₂.pre x.2.1).Charges p := by
  obtain ⟨x₁, x₂, φ⟩ := x
  cases φ <;> simp only [EventGameForm.parLaw₂] at h <;> try exact h
  split_ifs at h with hc
  · rwa [FinDist.Charges.of_pure h]
  · exact absurd h (FinDist.not_charges_zero _)

omit [DecidableEq X₂] [NoWait D] in
/-- A draw of component 1's race law is a draw of its pre-event kernel.

* `S₁`, `S₂`, `X₁`, `X₂`, `K`, `D`: the signatures, the component states, the scalars and the
  laws of waiting times
* `[Ring K]`, `[LinearOrder K]`, `[DecidableEq X₁]`: as in `parLaw₁`
* `G₁`: the first form
* `x`: the product state
* `p`: the draw
* `h`: `parLaw₁ G₁ x` charges `p`

The result is that `G₁.pre x.1` charges `p`. -/
theorem parSG_law₁_charges_pre {x : ParState S₁ S₂ X₁ X₂} {p : S₁.E × X₁}
    (h : (EventGameForm.parLaw₁ G₁ x).Charges p) : (G₁.pre x.1).Charges p := by
  obtain ⟨x₁, x₂, φ⟩ := x
  cases φ <;> simp only [EventGameForm.parLaw₁] at h <;> try exact h
  split_ifs at h with hc
  · rwa [FinDist.Charges.of_pure h]
  · exact absurd h (FinDist.not_charges_zero _)

omit [NoWait D] in
/-- **The draws of the race product are draws of the components**: a draw `(inl e₁, y)` comes
from a charged draw `(e₁, y.1)` of component 1 at some state, a draw `(inr e₂, y)` from a charged
draw `(e₂, y.2.1)` of component 2.

* `S₁`, `S₂`, `X₁`, `X₂`, `K`, `D`: as in `parPre`
* `[Ring K]`, `[LinearOrder K]`, `[DecidableEq X₁]`, `[DecidableEq X₂]`: as in `parPre`
* `G₁`, `G₂`: the two forms
* `t₁`, `τ₁`, `τ₂`: the times and event times of `parPre`
* `x`: the product state
* `p`: the draw
* `h`: `parPre G₁ G₂ t₁ τ₁ τ₂ x` charges `p`

The result is the disjunction of the two cases. -/
theorem parSG_pre_charges {x : ParState S₁ S₂ X₁ X₂}
    {p : (S₁.E ⊕ S₂.E) × ParState S₁ S₂ X₁ X₂}
    (h : (EventGameForm.parPre G₁ G₂ t₁ τ₁ τ₂ x).Charges p) :
    (∃ e₁ z₁, p.1 = .inl e₁ ∧ (G₁.pre z₁).Charges (e₁, p.2.1)) ∨
      (∃ e₂ z₂, p.1 = .inr e₂ ∧ (G₂.pre z₂).Charges (e₂, p.2.2.1)) := by
  obtain ⟨x₁, x₂, φ⟩ := x
  have race : ∀ φ : ParPhase S₁.E X₁ S₂.E X₂,
      (FinDist.race (EventGameForm.parLaw₁ G₁ (x₁, x₂, φ))
        (EventGameForm.parLaw₂ G₂ (x₁, x₂, φ)) (fun p => τ₁ p.2)
        (fun p => τ₂ p.2) (fun p q => (Sum.inl p.1, (p.2, x₂, ParPhase.in₁ q)))
        (fun p q => (Sum.inr p.1, (x₁, p.2, ParPhase.in₂ q)))
        (fun p₁ p₂ => (Sum.inl p₁.1, (p₁.2, x₂, ParPhase.joint₁ x₁ p₂)))).Charges p →
      (∃ e₁ z₁, p.1 = .inl e₁ ∧ (G₁.pre z₁).Charges (e₁, p.2.1)) ∨
        (∃ e₂ z₂, p.1 = .inr e₂ ∧ (G₂.pre z₂).Charges (e₂, p.2.2.1)) := by
    intro φ h
    rcases FinDist.race_charges_draws h with ⟨a, q, ha, rfl⟩ | ⟨b, q, hb, rfl⟩ |
      ⟨a, b, ha, -, rfl⟩
    · exact Or.inl ⟨a.1, x₁, rfl, parSG_law₁_charges_pre G₁ ha⟩
    · exact Or.inr ⟨b.1, x₂, rfl, parSG_law₂_charges_pre G₂ hb⟩
    · exact Or.inl ⟨a.1, x₁, rfl, parSG_law₁_charges_pre G₁ ha⟩
  cases φ with
  | fresh => exact race .fresh h
  | pend₁ p₁ => exact race (.pend₁ p₁) h
  | pend₂ p₂ => exact race (.pend₂ p₂) h
  | in₁ q =>
    obtain ⟨p', hp', rfl⟩ := FinDist.charges_map_iff.1 h
    exact Or.inl ⟨p'.1, x₁, rfl, hp'⟩
  | in₂ q =>
    obtain ⟨p', hp', rfl⟩ := FinDist.charges_map_iff.1 h
    exact Or.inr ⟨p'.1, x₂, rfl, hp'⟩
  | joint₁ old p₂ =>
    simp only [EventGameForm.parPre] at h
    split_ifs at h
    · obtain ⟨p', hp', rfl⟩ := FinDist.charges_map_iff.1 h
      exact Or.inl ⟨p'.1, x₁, rfl, hp'⟩
    · exact absurd h (FinDist.not_charges_zero _)
  | jointMid new p₂ =>
    simp only [EventGameForm.parPre] at h
    split_ifs at h with hg
    · rw [FinDist.Charges.of_pure h]
      exact Or.inr ⟨p₂.1, x₂, rfl, hg.1⟩
    · exact absurd h (FinDist.not_charges_zero _)
  | joint₂ new =>
    simp only [EventGameForm.parPre] at h
    split_ifs at h
    · obtain ⟨p', hp', rfl⟩ := FinDist.charges_map_iff.1 h
      exact Or.inr ⟨p'.1, x₂, rfl, hp'⟩
    · exact absurd h (FinDist.not_charges_zero _)

/-- **A draw of the product at an event of component 2 is a draw of component 2**: if the
product charges `(inr e, y)`, component 2 charges `(e, y.2.1)` at some state.

* `S₁`, `S₂`, `X₁`, `X₂`, `K`, `D`: as in `parA`
* `[Ring K]`, `[LinearOrder K]`, `[DecidableEq X₁]`, `[DecidableEq X₂]`, `[NoWait D]`: as in
  `parA`
* `G₁`, `G₂`, `μ`, `κ`, `fixed`, `t₁`, `τ₁`, `t₂`, `τ₂`: the data of `parA`
* `x`: the product state
* `e`: the event type of component 2
* `y`: the pre-event state of the product
* `h`: the product's pre-event kernel at `x` charges `(inr e, y)`

The result is a state `z` of component 2 at which `G₂.pre z` charges `(e, y.2.1)`. -/
theorem parSG_pre_charges_inr {x : ParState S₁ S₂ X₁ X₂} {e : S₂.E}
    {y : ParState S₁ S₂ X₁ X₂}
    (h : ((G₁.parA G₂ μ κ fixed t₁ τ₁ t₂ τ₂).pre x).Charges (Sum.inr e, y)) :
    ∃ z, (G₂.pre z).Charges (e, y.2.1) := by
  rcases parSG_pre_charges G₁ G₂ t₁ τ₁ τ₂ h with ⟨e₁, z₁, he, -⟩ | ⟨e₂, z₂, he, hz⟩
  · cases he
  · cases he
    exact ⟨z₂, hz⟩

/-- **The closed policy of the product at an event of component 2 with a matched owner** is that
of component 2, its actions sent into the product, when an own mover of component 2 is matched
back to an own mover of component 1.

* `S₁`, `S₂`, `X₁`, `X₂`, `K`, `D`: as in `parA`
* `[Ring K]`, `[LinearOrder K]`, `[DecidableEq X₁]`, `[DecidableEq X₂]`, `[NoWait D]`: as in
  `parA`
* `G₁`, `G₂`, `μ`, `κ`, `fixed`, `t₁`, `τ₁`, `t₂`, `τ₂`: the data of `parA`
* `hμ`: `μ` and `κ` are a matching of the movers (`GameSig.IsMatching`)
* `own₁`, `own₂`: the own movers of the two components
* `hown₂`: an own mover `j` of component 2 is matched back to an own mover `κ j` of component 1
* `π₁`, `π₂`: the profiles of the movers that are not believed
* `ρ₁`, `ρ₂`: the joint policies of the believed players
* `e`: the event type of component 2
* `y`: the pre-event state of the product
* `he`: the owner of `e` is matched back to itself, `μ (κ (S₂.owner e)) = S₂.owner e`

The result is the closed policy of the product at `(inr e, y)` equal to the image under `inr` of
that of component 2 at `(e, y.2.1)`. -/
theorem parSG_closeWith_inr (hμ : GameSig.IsMatching S₁ S₂ μ κ) (own₁ : S₁.M → Bool)
    (own₂ : S₂.M → Bool) (hown₂ : ∀ j, own₂ j = true → own₁ (κ j) = true)
    (π₁ : Profile S₁ K) (π₂ : Profile S₂ K) (ρ₁ : InfoPolicy S₁ K) (ρ₂ : InfoPolicy S₂ K)
    (e : S₂.E) (y : ParState S₁ S₂ X₁ X₂) (he : μ (κ (S₂.owner e)) = S₂.owner e) :
    (G₁.parA G₂ μ κ fixed t₁ τ₁ t₂ τ₂).closeWith (fun i => own₁ i && own₂ (μ i))
        (Profile.par S₁ S₂ κ π₁ π₂) (InfoPolicy.par κ own₁ own₂ ρ₁ ρ₂) (Sum.inr e) y
      = (G₂.closeWith own₂ π₂ ρ₂ e y.2.1).map Sum.inr := by
  have hb : believed (GameSig.par S₁ S₂ κ) (fun i => own₁ i && own₂ (μ i))
      ((GameSig.par S₁ S₂ κ).owner (Sum.inr e)) = believed S₂ own₂ (S₂.owner e) := by
    show (decide (S₁.kind (κ (S₂.owner e)) = Kind.player)
      && !(own₁ (κ (S₂.owner e)) && own₂ (μ (κ (S₂.owner e))))) = _
    rw [he, ← hμ.kind_eq, he]
    unfold believed
    cases h2 : own₂ (S₂.owner e)
    · simp
    · simp [hown₂ _ h2]
  unfold EventGameForm.closeWith
  by_cases hbe : believed S₂ own₂ (S₂.owner e) = true
  · simp only [hb, hbe, ↓reduceIte]
    exact EventGameForm.parA_liftInfo_inr hμ own₁ own₂ ρ₁ ρ₂ e y
  · rw [Bool.not_eq_true] at hbe
    simp only [hb, hbe, Bool.false_eq_true, ↓reduceIte]
    change (π₂ e (G₂.info (μ (κ (S₂.owner e))) y.2.1)).map Sum.inr = _
    rw [he]
    rfl

/-- **The menu of the product at an event of component 1**: the image under `inl` of a
distribution on the menu of component 1 at `(e, y.1)` is on the menu of the product at
`(inl e, y)`.

* `a`: an action of one of the two
* `S₁`, `S₂`, `X₁`, `X₂`, `K`, `D`: as in `parA`
* `[Ring K]`, `[LinearOrder K]`, `[DecidableEq X₁]`, `[DecidableEq X₂]`, `[NoWait D]`: as in
  `parA`
* `G₁`, `G₂`, `μ`, `κ`, `fixed`, `t₁`, `τ₁`, `t₂`, `τ₂`: the data of `parA`
* `e`: the event type of component 1
* `y`: the pre-event state of the product
* `d`: the distribution of actions of component 1
* `hd`: `d` charges actions of the menu of `G₁` at `(e, y.1)` only

The result is that `d.map Sum.inl` charges actions of the menu of the product at `(inl e, y)`
only. -/
theorem parSG_menu_inl (e : S₁.E) (y : ParState S₁ S₂ X₁ X₂) (d : FinDist K S₁.A)
    (hd : ∀ b, d.Charges b → b ∈ G₁.menuAt e y.1) :
    ∀ a, (d.map Sum.inl).Charges a →
      a ∈ (G₁.parA G₂ μ κ fixed t₁ τ₁ t₂ τ₂).menuAt (Sum.inl e) y := by
  intro a ha
  obtain ⟨b, hb, rfl⟩ := FinDist.charges_map_iff.1 ha
  exact List.mem_map.2 ⟨b, hd b hb, rfl⟩

/-- **The menu of the product at an event of component 2 with a matched owner**: the image under
`inr` of a distribution on the menu of component 2 at `(e, y.2.1)` is on the menu of the product
at `(inr e, y)`.

* `a`: an action of one of the two
* `S₁`, `S₂`, `X₁`, `X₂`, `K`, `D`: as in `parA`
* `[Ring K]`, `[LinearOrder K]`, `[DecidableEq X₁]`, `[DecidableEq X₂]`, `[NoWait D]`: as in
  `parA`
* `G₁`, `G₂`, `μ`, `κ`, `fixed`, `t₁`, `τ₁`, `t₂`, `τ₂`: the data of `parA`
* `e`: the event type of component 2
* `y`: the pre-event state of the product
* `he`: the owner of `e` is matched back to itself, `μ (κ (S₂.owner e)) = S₂.owner e`
* `d`: the distribution of actions of component 2
* `hd`: `d` charges actions of the menu of `G₂` at `(e, y.2.1)` only

The result is that `d.map Sum.inr` charges actions of the menu of the product at `(inr e, y)`
only. -/
theorem parSG_menu_inr (e : S₂.E) (y : ParState S₁ S₂ X₁ X₂)
    (he : μ (κ (S₂.owner e)) = S₂.owner e) (d : FinDist K S₂.A)
    (hd : ∀ b, d.Charges b → b ∈ G₂.menuAt e y.2.1) :
    ∀ a, (d.map Sum.inr).Charges a →
      a ∈ (G₁.parA G₂ μ κ fixed t₁ τ₁ t₂ τ₂).menuAt (Sum.inr e) y := by
  intro a ha
  obtain ⟨b, hb, rfl⟩ := FinDist.charges_map_iff.1 ha
  show Sum.inr b ∈ (S₂.menu e (G₂.info (μ (κ (S₂.owner e))) y.2.1)).map Sum.inr
  rw [he]
  exact List.mem_map.2 ⟨b, hd b hb, rfl⟩

end Draws

/-! ### (PE2) for closed policies -/

section Closed

variable {S₁ S₂ : GameSig} {X₁ X₂ K D : Type} [CommRing K] [LinearOrder K] [IsOrderedRing K]
  [DecidableEq X₁] [DecidableEq X₂] [NoWait D] [WaitWF D] (G₁ : EventGameForm S₁ X₁ K D)
  (G₂ : EventGameForm S₂ X₂ K D) (μ : S₁.M → S₂.M) (κ : S₂.M → S₁.M) (fixed : K → D)
  (t₁ τ₁ : X₁ → K) (t₂ τ₂ : X₂ → K)

/- In this section `𝒫` is the race product `G₁.parA G₂ μ κ fixed t₁ τ₁ t₂ τ₂`. -/
local notation "𝒫" => EventGameForm.parA G₁ G₂ μ κ fixed t₁ τ₁ t₂ τ₂

/-- **(PE2) for the closed policies of two records, a component decided at once**: as
`parSG_gac_decided`, for the closed policy of the product of two records, whose own movers are
matched with own movers both ways: at the draws of the product it is the image of the
components' closed policies, and it is replaced by its part on the menu.

* `S₁`, `S₂`, `X₁`, `X₂`, `K`, `D`: the signatures, the component states, the scalars and the
  laws of waiting times
* `[CommRing K]`, `[LinearOrder K]`, `[IsOrderedRing K]`: the scalars, an ordered commutative ring
* `[DecidableEq X₁]`, `[DecidableEq X₂]`, `[NoWait D]`: as in `parA`
* `[WaitWF D]`: the well-formed laws of waiting times
* `G₁`, `G₂`, `μ`, `κ`, `fixed`, `t₁`, `τ₁`, `t₂`, `τ₂`: the data of `parA`
* `hμ`: `μ` and `κ` are a matching of the movers (`GameSig.IsMatching`)
* `hm`: every owner of a draw of `G₂` is matched back to itself (`ParMatched`)
* `hG₁`, `hG₂`: both forms are well formed
* `hti₁`, `hti₂`: the times are in the states of both forms (`TimeInState`)
* `hev₁`, `hev₂`: `t₁`, `τ₁` and `t₂`, `τ₂` are event times
* `hwe₂`: every play of `G₂` ends with a waypoint move (`WaypointBeforeEnd`)
* `hsub₁`: every move of `G₁` inside an event has no wait
* `δ`: the weight of each law of waiting times
* `hδ`: `δ (fixed 0) = 1`
* `own₁`, `own₂`: the own movers of the two records
* `hown`: an own mover `i` of component 1 is matched with an own mover `μ i` of component 2
* `hown₂`: an own mover `j` of component 2 is matched back to an own mover `κ j` of component 1
* `π₁`, `π₂`: the profiles of the movers that are not believed
* `ρ₁`, `ρ₂`: the joint policies of the believed players
* `hσ₁`: the closed policy of component 1 is on the menu
* `hσ₂`: the closed policy of component 2 is a policy at the draws
* `g₁`, `g₂`: the target states of the two components
* `inst`: the instant states of component 2
* `r`: the state of component 2 at which it is decided
* `hr`: `G₂` is decided at once at `r` for `g₂` (`DecidedAtOnce`)
* `hr0`: every draw charged at `r` has the event time `t₂ r`
* `x₁`: the state of component 1
* `hx`: `t₁ x₁ = t₂ r`
* `hx₁`: every draw charged at `x₁` has an event time after `t₁ x₁`

The result is `GAC(g₁ ∧ g₂, (x₁, r, fresh)) = GAC₁(g₁, x₁) · GAC₂(g₂, r)` under the closed
policies, with the weights `weight δ` and the continuation value 0. -/
theorem parSG_gac_decided_closeWith (hμ : GameSig.IsMatching S₁ S₂ μ κ)
    (hm : EventGameForm.ParMatched G₂ μ κ) (hG₁ : G₁.WF) (hG₂ : G₂.WF)
    (hti₁ : G₁.TimeInState fixed t₁) (hti₂ : G₂.TimeInState fixed t₂)
    (hev₁ : G₁.EventTimes t₁ τ₁) (hev₂ : G₂.EventTimes t₂ τ₂) (hwe₂ : G₂.WaypointBeforeEnd)
    (hsub₁ : ∀ m, G₁.IsMove m → G₁.wp m.e m.y = false → G₁.hold m = NoWait.noWait)
    (δ : D → K) (hδ : δ (fixed 0) = 1) (own₁ : S₁.M → Bool) (own₂ : S₂.M → Bool)
    (hown : ∀ i, (own₁ i && own₂ (μ i)) = own₁ i)
    (hown₂ : ∀ j, own₂ j = true → own₁ (κ j) = true) (π₁ : Profile S₁ K) (π₂ : Profile S₂ K)
    (ρ₁ : InfoPolicy S₁ K) (ρ₂ : InfoPolicy S₂ K) (hσ₁ : (G₁.closeWith own₁ π₁ ρ₁).OnMenu G₁)
    (hσ₂ : (G₂.closeWith own₂ π₂ ρ₂).IsPolicyAtDraws G₂) (g₁ : X₁ → Bool) (g₂ : X₂ → Bool)
    (inst : X₂ → Bool) (r : X₂) (hr : G₂.DecidedAtOnce inst g₂ r)
    (hr0 : ∀ p, (G₂.pre r).Charges p → τ₂ p.2 = t₂ r) (x₁ : X₁) (hx : t₁ x₁ = t₂ r)
    (hx₁ : ∀ p, (G₁.pre x₁).Charges p → t₁ x₁ < τ₁ p.2) :
    (𝒫).gac ((𝒫).weight δ)
        ((𝒫).closeWith (fun i => own₁ i && own₂ (μ i)) (Profile.par S₁ S₂ κ π₁ π₂)
          (InfoPolicy.par κ own₁ own₂ ρ₁ ρ₂)) (fun x => g₁ x.1 && g₂ x.2.1) (fun _ => 0)
        (x₁, r, .fresh)
      = G₁.gac (G₁.weight δ) (G₁.closeWith own₁ π₁ ρ₁) g₁ (fun _ => 0) x₁ *
        G₂.gac (G₂.weight δ) (G₂.closeWith own₂ π₂ ρ₂) g₂ (fun _ => 0) r := by
  set σ' := (𝒫).closeWith (fun i => own₁ i && own₂ (μ i)) (Profile.par S₁ S₂ κ π₁ π₂)
    (InfoPolicy.par κ own₁ own₂ ρ₁ ρ₂) with hσ'
  have hinl : ∀ e y, σ' (Sum.inl e) y = (G₁.closeWith own₁ π₁ ρ₁ e y.1).map Sum.inl :=
    fun e y => parSG_closeWith_inl G₁ G₂ μ κ fixed t₁ τ₁ t₂ τ₂ own₁ own₂ hown π₁ π₂ ρ₁ ρ₂ e y
  have hinr : ∀ e y, μ (κ (S₂.owner e)) = S₂.owner e →
      σ' (Sum.inr e) y = (G₂.closeWith own₂ π₂ ρ₂ e y.2.1).map Sum.inr := fun e y he =>
    parSG_closeWith_inr G₁ G₂ μ κ fixed t₁ τ₁ t₂ τ₂ hμ own₁ own₂ hown₂ π₁ π₂ ρ₁ ρ₂ e y he
  have honl : ∀ e y a, (σ' (Sum.inl e) y).Charges a → a ∈ (𝒫).menuAt (Sum.inl e) y := by
    intro e y
    rw [hinl]
    exact parSG_menu_inl G₁ G₂ μ κ fixed t₁ τ₁ t₂ τ₂ e y _ (hσ₁ e y.1)
  have honr : ∀ e y, μ (κ (S₂.owner e)) = S₂.owner e →
      ∀ a, (σ' (Sum.inr e) y).Charges a → a ∈ (𝒫).menuAt (Sum.inr e) y := by
    intro e y he
    rw [hinr e y he]
    exact parSG_menu_inr G₁ G₂ μ κ fixed t₁ τ₁ t₂ τ₂ e y he _ (hσ₂.onMenu e y.2.1)
  have hon : ∀ x p, ((𝒫).pre x).Charges p → σ' p.1 p.2 = parSGMenuPart (𝒫) σ' p.1 p.2 := by
    rintro x ⟨e | e, y⟩ hp
    · exact (parSG_menuPart_eq _ _ (honl e y)).symm
    · obtain ⟨z, hz⟩ := parSG_pre_charges_inr G₁ G₂ μ κ fixed t₁ τ₁ t₂ τ₂ hp
      exact (parSG_menuPart_eq _ _ (honr e y (hm z (e, y.2.1) hz))).symm
  rw [parSG_gac_congr (𝒫) _ σ' (parSGMenuPart (𝒫) σ') hon]
  refine parSG_gac_decided G₁ G₂ μ κ fixed t₁ τ₁ t₂ τ₂ hm hG₁ hG₂ hti₁ hti₂ hev₁ hev₂ hwe₂ hsub₁
    δ hδ _ (parSG_menuPart_onMenu _ _) _ hσ₁ _ hσ₂ (fun e y x₂ => ?_) g₁ g₂ inst r hr hr0 x₁ hx
    hx₁ fun p hp q => ?_
  · rw [parSG_menuPart_eq _ _ (honl e _), hinl]
  · rw [parSG_menuPart_eq _ _ (honr p.1 _ (hm r p hp)), hinr _ _ (hm r p hp)]

end Closed

/-! ### The repairs on the SemiMarkov and Tick domains -/

section CapSemiMarkov

variable {S₁ S₂ : GameSig} {Γ₁ Γ₂ X₁ X₂ K : Type}
  [Field K] [LinearOrder K] [IsStrictOrderedRing K] [DecidableEq X₁] [DecidableEq X₂]
  {W₁ : WorldModel S₁ X₁ K} {W₂ : WorldModel S₂ X₂ K}
  {H₁ : HumanModel S₁ (GoalSet Γ₁ Γ₁ X₁ K) Γ₁ X₁ K}
  {H₂ : HumanModel S₂ (GoalSet Γ₂ Γ₂ X₂ K) Γ₂ X₂ K}
  {r₁ : S₁.M} {r₂ : S₂.M} {humans₁ : List S₁.M} {humans₂ : List S₂.M}
  {start₁ : X₁ → Bool} {start₂ : X₂ → Bool} {t₁ τ₁ : X₁ → K} {t₂ τ₂ : X₂ → K}
  {μ : S₁.M → S₂.M} {κ : S₂.M → S₁.M}

set_option linter.unusedSectionVars false in
set_option linter.unusedVariables false in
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
(proved). -/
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
  obtain ⟨goals₁, target₁, vol₁, hl₁⟩ := h₁.listed h hmem
  have hmem₂ : μ h ∈ humans₂ := hh ▸ List.mem_map_of_mem hmem
  obtain ⟨goals₂, target₂, vol₂, hl₂⟩ := h₂.listed (μ h) hmem₂
  have htg' : target₂ g₂ = tg₂ := by
    rw [hl₂] at htg
    exact Meaning.reach.inj htg
  have hown : ∀ i, (H₁.own i && H₂.own (μ i)) = H₁.own i := by
    intro i
    cases h1 : H₁.own i
    · rfl
    · have hi : i = r₁ := (h₁.robot i).1 h1
      have h2 : H₂.own (μ i) = true := (h₂.robot (μ i)).2 (by rw [hi, hr])
      rw [h2]
      rfl
  have hown₂ : ∀ j, H₂.own j = true → H₁.own (κ j) = true := by
    intro j hj
    rw [(h₂.robot j).1 hj, ← hr, hμ.back_to]
    exact (h₁.robot r₁).2 rfl
  have hσ₁ : (H₁.aimed W₁.toEventGameForm π₁ h g₁).OnMenu W₁.toEventGameForm :=
    (W₁.toEventGameForm.closeWith_isPolicy H₁.own hπ₁
      (h₁.dataWF.1.cond_isPolicy x₁ h (by rw [h₁.relevant_eq]; exact hmem) g₁ hg₁ g₁
        (by rw [hl₁]; exact List.mem_singleton.2 rfl))).onMenu
  have hσ₂ : (H₂.aimed W₂.toEventGameForm π₂ (μ h) g₂).IsPolicyAtDraws W₂.toEventGameForm :=
    HumanModel.aimed_isPolicy h₂.dataWF.1 hπ₂ (x := r) (by rw [h₂.relevant_eq]; exact hmem₂) hg₂
      (by rw [hl₂]; exact List.mem_singleton.2 rfl)
  have hL : (HumanModel.par μ κ H₁ H₂).cap (W₁.par W₂ μ κ t₁ τ₁ t₂ τ₂).toEventGameForm
      ((W₁.par W₂ μ κ t₁ τ₁ t₂ τ₂).weight δ) (Profile.par S₁ S₂ κ π₁ π₂) h (fun _ _ => 0)
      (g₁, g₂) = (W₁.par W₂ μ κ t₁ τ₁ t₂ τ₂).gac ((W₁.par W₂ μ κ t₁ τ₁ t₂ τ₂).weight δ)
        ((HumanModel.par μ κ H₁ H₂).aimed (W₁.par W₂ μ κ t₁ τ₁ t₂ τ₂).toEventGameForm
          (Profile.par S₁ S₂ κ π₁ π₂) h (g₁, g₂))
        (fun x => target₁ g₁ x.1 && tg₂ x.2.1) (fun _ => 0) := by
    funext x
    simp only [HumanModel.cap, HumanModel.par, GoalSet.par, hl₁, hl₂, GoalSet.listed,
      Meaning.par, List.zip_cons_cons, List.zip_nil_left, HumanModel.capability, htg']
  rw [hL, HumanModel.cap_listed hl₁ g₁, HumanModel.cap_listed hl₂ g₂, htg']
  exact parSG_gac_decided_closeWith W₁.toEventGameForm W₂.toEventGameForm μ κ WaitLaw.fixed t₁ τ₁
    t₂ τ₂ hμ hm h₁.gameWF h₂.gameWF ht₁.time ht₂.time ht₁.events ht₂.events hwe₂ h₁.sub δ hδ0
    H₁.own H₂.own hown hown₂ π₁ π₂ (H₁.cond h g₁) (H₂.cond (μ h) g₂) hσ₁ hσ₂ (target₁ g₁) tg₂ _
    r hr₂ hr0 x₁ hx fun p hp => by rw [hx₁ p hp]; linarith

end CapSemiMarkov

section CapTick

variable {S₁ S₂ : GameSig} {Γ₁ Γ₂ X₁ X₂ K : Type}
  [Field K] [LinearOrder K] [IsStrictOrderedRing K] [DecidableEq X₁] [DecidableEq X₂]
  {W₁ : WorldModel S₁ X₁ K} {W₂ : WorldModel S₂ X₂ K}
  {H₁ : HumanModel S₁ (GoalSet Γ₁ Γ₁ X₁ K) Γ₁ X₁ K}
  {H₂ : HumanModel S₂ (GoalSet Γ₂ Γ₂ X₂ K) Γ₂ X₂ K}
  {r₁ : S₁.M} {r₂ : S₂.M} {humans₁ : List S₁.M} {humans₂ : List S₂.M}
  {start₁ : X₁ → Bool} {start₂ : X₂ → Bool} {t₁ τ₁ : X₁ → ℤ} {t₂ τ₂ : X₂ → ℤ}
  {μ : S₁.M → S₂.M} {κ : S₂.M → S₁.M}

/-- **(PE2) on the Tick domain**: if component 2 is decided at once at `r` (its draws there have
duration 0) and the next event of component 1 has duration 1, at the same time, the capabilities
multiply, for every weight that gives the duration 0 the factor 1, repaired twice: every play of
both components ends with a waypoint move, and both goals are in the goal sets (the repair of
`ParADecidedCapOfWaypointEnd`)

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
* `t₁`, `τ₁`: the times and event times of component 1, integers (cast to `K` in `parZ`)
* `t₂`, `τ₂`: the times and event times of component 2, integers (cast to `K` in `parZ`)
* `μ`: the match in `S₂` of each mover of the product
* `κ`: the owner in the product of each mover of `S₂`
* `h₁`, `h₂`: the components are members of the Tick domain with these times (`IsTick`)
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
* `hr₂`: `W₂` is decided at once at `r` for `tg₂`, with `r` as the only instant state
  (`DecidedAtOnce`)
* `hr0`: every pre-event draw `(e, y)` charged by `W₂.pre r` has the event time `τ₂ y = t₂ r`
  (duration 0)
* `hx`: the two components are at the same time, `t₁ x₁ = t₂ r`
* `hx₁`: every pre-event draw `(e, y)` charged by `W₁.pre x₁` has the event time
  `τ₁ y = t₁ x₁ + 1`
* `hg₁`: the goal `g₁` is in the goal set of `h` in component 1 (`carrier`)
* `hg₂`: the goal `g₂` is in the goal set of `μ h` in component 2 (`carrier`)

The result is the equation `C_h^(g₁, g₂)(x₁, r, fresh) = C_h^g₁(x₁) · C_(μ h)^g₂(r)`, with `C` the
capability `HumanModel.cap` under the weights `weight δ` of the moves and the continuation value 0
(proved). -/
theorem parA_decided_cap_of_carrier (h₁ : IsTick W₁ H₁ r₁ humans₁ start₁ t₁ τ₁)
    (h₂ : IsTick W₂ H₂ r₂ humans₂ start₂ t₂ τ₂) (hμ : GameSig.IsMatching S₁ S₂ μ κ)
    (hm : W₂.toEventGameForm.ParMatched μ κ) (hr : μ r₁ = r₂) (hh : humans₁.map μ = humans₂)
    (hwe₁ : W₁.toEventGameForm.WaypointBeforeEnd) (hwe₂ : W₂.toEventGameForm.WaypointBeforeEnd)
    {π₁ : Profile S₁ K} {π₂ : Profile S₂ K} (hπ₁ : π₁.IsPolicy) (hπ₂ : π₂.IsPolicy)
    (δ : WaitLaw K → K) (hδ0 : δ (WaitLaw.fixed 0) = 1) {h : S₁.M} (hmem : h ∈ humans₁)
    (g₁ : Γ₁) (g₂ : Γ₂) {tg₂ : X₂ → Bool}
    (htg : (H₂.goals (μ h)).meaning g₂ = Meaning.reach tg₂) {x₁ : X₁} {r : X₂}
    (hr₂ : W₂.toEventGameForm.DecidedAtOnce (fun x => decide (x = r)) tg₂ r)
    (hr0 : ∀ p, (W₂.pre r).Charges p → τ₂ p.2 = t₂ r) (hx : t₁ x₁ = t₂ r)
    (hx₁ : ∀ p, (W₁.pre x₁).Charges p → τ₁ p.2 = t₁ x₁ + 1)
    (hg₁ : (H₁.goals h).carrier g₁) (hg₂ : (H₂.goals (μ h)).carrier g₂) :
    (HumanModel.par μ κ H₁ H₂).cap (W₁.parZ W₂ μ κ t₁ τ₁ t₂ τ₂).toEventGameForm
        ((W₁.parZ W₂ μ κ t₁ τ₁ t₂ τ₂).weight δ) (Profile.par S₁ S₂ κ π₁ π₂) h (fun _ _ => 0)
        (g₁, g₂) (x₁, r, .fresh)
      = H₁.cap W₁.toEventGameForm (W₁.weight δ) π₁ h (fun _ _ => 0) g₁ x₁ *
        H₂.cap W₂.toEventGameForm (W₂.weight δ) π₂ (μ h) (fun _ _ => 0) g₂ r :=
  parA_decided_cap_of_carrier' h₁.toSemiMarkov ⟨h₁.time, h₁.events⟩ h₂.toSemiMarkov
    ⟨h₂.time, h₂.events⟩ hμ hm hr hh hwe₁ hwe₂ hπ₁ hπ₂ δ hδ0 hmem g₁ g₂ htg one_pos hr₂
    (fun p hp => congrArg (Int.cast : ℤ → K) (hr0 p hp)) (congrArg (Int.cast : ℤ → K) hx)
    (fun p hp => by simp only [hx₁ p hp, Int.cast_add, Int.cast_one]) hg₁ hg₂

end CapTick

end SafeAgents
