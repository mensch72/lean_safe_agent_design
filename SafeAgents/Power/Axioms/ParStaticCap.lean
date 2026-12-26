import SafeAgents.Models.Domains.Parallel.SemiMarkovProductProof
import SafeAgents.Power.Axioms.Domains

/-!
# The race product with a component that has ended: the capability of a pair goal

The race product `parA` (`SafeAgents/Models/Domains/Parallel/Product.lean`) at a state
`(x₁, x₂, fresh)` whose second component is at a terminal state `x₂` runs the plays of component 1
with component 2 standing still: the race at the phase `fresh` is won by component 1 with nothing
pending (the phase `in₁ none`), and the end of an event of component 1 returns to `fresh`.  The
capability of a pair goal there is that of component 1's goal, times the indicator of component
2's goal at `x₂`, when component 1's goal is a goal of the human's goal set.

* A simulation of linear systems by the fuel of their recursion (`parSG_rankRec_sim`): it needs
  no rank law and no menu law of the simulating form, only those of the simulated one at the end.
* The draws, landings and moves of the product at the phases `fresh` and `in₁ none`
  (`parSG_pre_static`, `parSG_land_in₁`, `parSG_expect_moveLaw_static`), and the closed policies at
  an event of component 1 (`parSG_closeWith_inl`).
* The capability below `(x₁, x₂, φ)`, for `φ` = `fresh` or `in₁ none`, is that below `x₁` in
  component 1 (`parSG_gacBelow_static_phase`, `parA_gacBelow_static`), with the time along a move
  (`parSG_time_le`) and the hits of the lifted moves (`parSG_hit_lift`).
* The repairs of the statements formerly named `parA_static_cap` and `parA_static_cap'` (false as
  stated, ruling 112; `Trial/Parallel/TickProduct.lean` and
  `Trial/Parallel/SemiMarkovProduct.lean`): `parA_static_cap_of_carrier` and
  `parA_static_cap_of_carrier'`, with the goal of component 1 in the human's goal set.
-/

namespace SafeAgents

/-! ### Two linear systems along a simulation -/

section Sim

variable {S S' : GameSig} {X X' K D D' : Type} [Semiring K]

/-- **Two linear systems that agree along a simulation have the same iterates**: if every state
`z` of a set `Z` of the simulating form `G'` has the terminal flag and the continuation value of
its image `p z` in `G`, and the law of the moves from `z` is that from `p z` carried by a lift
`L z` that keeps `Z`, the image of the landing, the contribution and the factor of the charged
moves, then the iterates of the recursions of the two linear systems agree at `z` and `p z`, at
every fuel.

* `n`: the number of humans
* `z`: a state of the second model
* `S`, `S'`: the signatures of the simulated and the simulating form
* `X`, `X'`: their states
* `K`: the scalars
* `D`, `D'`: their laws of waiting times
* `[Semiring K]`: the scalars form a semiring
* `G`, `G'`: the simulated and the simulating form
* `σ`, `σ'`: their state policies
* `c`, `c'`: the contribution of each move (with its weight)
* `k`, `k'`: the factor of each move (with its weight)
* `cont`, `cont'`: the continuation values at terminal states
* `Z`: the states of `G'` that are simulated
* `p`: the image in `G` of a state of `G'`
* `L`: the lift of a move of `G` from `p z` to a move of `G'` from `z`
* `hterm`: a state of `Z` is terminal exactly when its image is
* `hcont`: a state of `Z` has the continuation value of its image
* `hlaw`: the expectation under the law of the moves from a state `z` of `Z` is that under the law
  of the moves from `p z`, of the integrand at the lifted move
* `hmv`: a charged move from `p z` lifts to a move that lands in `Z`, at a state whose image is
  the move's landing, with the contribution and the factor of the move

The result: for every fuel `n` and every state `z` of `Z`, the iterate of the recursion of the
linear system of `G'` at `z` equals that of `G` at `p z`. -/
theorem parSG_rankRec_sim (G : EventGameForm S X K D) (G' : EventGameForm S' X' K D')
    (σ : StatePolicy S X K) (σ' : StatePolicy S' X' K) (c : Move S X → K)
    (c' : Move S' X' → K) (k : Move S X → K) (k' : Move S' X' → K) (cont : X → K)
    (cont' : X' → K) (Z : X' → Prop) (p : X' → X) (L : X' → Move S X → Move S' X')
    (hterm : ∀ z, Z z → G'.isTerminal z = G.isTerminal (p z))
    (hcont : ∀ z, Z z → cont' z = cont (p z))
    (hlaw : ∀ z, Z z → ∀ f : Move S' X' → K,
      (G'.moveLaw σ' z).expect f = (G.moveLaw σ (p z)).expect fun m => f (L z m))
    (hmv : ∀ z, Z z → ∀ m, (G.moveLaw σ (p z)).Charges m →
      Z (L z m).dst ∧ p (L z m).dst = m.dst ∧ c' (L z m) = c m ∧ k' (L z m) = k m) :
    ∀ n z, Z z →
      rankRec (linStep (G'.linConst σ' c' cont') (G'.linKernel σ' k').toKern) 0 n z
        = rankRec (linStep (G.linConst σ c cont) (G.linKernel σ k).toKern) 0 n (p z) := by
  intro n
  induction n with
  | zero => intro z _; rfl
  | succ n ih =>
    intro z hz
    show linStep _ _ z _ = linStep _ _ (p z) _
    simp only [linStep, EventGameForm.linConst, EventGameForm.linKernel, FinKernel.toKern,
      FinDist.expect_toFinsupp, FinDist.expect_map, FinDist.expect_reweight]
    rw [hterm z hz, hcont z hz, hlaw z hz, hlaw z hz]
    congr 1
    · congr 1
      refine FinDist.expect_congr _ _ _ fun q hq hq0 => ?_
      exact (hmv z hz q.1 ⟨q.2, hq, hq0⟩).2.2.1
    · refine FinDist.expect_congr _ _ _ fun q hq hq0 => ?_
      obtain ⟨hZ, hp, -, hk⟩ := hmv z hz q.1 ⟨q.2, hq, hq0⟩
      rw [hk, ih _ hZ, hp]

end Sim

/-! ### Times along a move -/

section Time

variable {S : GameSig} {X K D : Type} [Ring K] [LinearOrder K]

/-- **The time does not decrease along a move**, for event times and a time in the states.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times
* `[Ring K]`, `[LinearOrder K]`: the differences and the order of times
* `G`: the event game form
* `fixed`: the law of a fixed duration
* `t`, `τ`: the times and the event times
* `hti`: the time `t` is in the states of `G` (`TimeInState`)
* `hev`: `t` and `τ` are event times of `G`
* `m`: the move
* `hm`: `m` is a move of `G`

The result is `t m.src ≤ t m.dst`. -/
theorem parSG_time_le {G : EventGameForm S X K D} {fixed : K → D} {t τ : X → K}
    (hti : G.TimeInState fixed t) (hev : G.EventTimes t τ) {m : Move S X} (hm : G.IsMove m) :
    t m.src ≤ t m.dst := by
  by_cases hw : G.wp m.e m.y = true
  · rw [hev.land_time m hm hw]
    exact hev.not_past m.src (m.e, m.y) hm.1
  · rw [(hti m hm).2 (by simpa using hw)]

end Time

/-! ### The race product at the phases `fresh` and `in₁ none` -/

section Static

variable {S₁ S₂ : GameSig} {X₁ X₂ K D : Type} [Ring K] [LinearOrder K] [DecidableEq X₁]
  [DecidableEq X₂] [NoWait D] (G₁ : EventGameForm S₁ X₁ K D) (G₂ : EventGameForm S₂ X₂ K D)
  (μ : S₁.M → S₂.M) (κ : S₂.M → S₁.M) (fixed : K → D) (t₁ τ₁ : X₁ → K) (t₂ τ₂ : X₂ → K)

/-- **The draws of the product at `fresh` and `in₁ none` when component 2 has ended**: those of
component 1, at the phase `in₁ none`.

* `S₁`, `S₂`, `X₁`, `X₂`, `K`, `D`: the signatures, the component states, the scalars and the
  laws of waiting times
* `[Ring K]`, `[LinearOrder K]`, `[DecidableEq X₁]`, `[DecidableEq X₂]`, `[NoWait D]`: as in
  `parA`
* `G₁`, `G₂`, `μ`, `κ`, `fixed`, `t₁`, `τ₁`, `t₂`, `τ₂`: the data of `parA`
* `x₂`: the state of component 2
* `hx₂`: `x₂` is terminal in `G₂`
* `u`: the state of component 1
* `φ`: the phase
* `hφ`: `φ` is `fresh` or `in₁ none`

The result is the law of the draws of the product at `(u, x₂, φ)` equal to the image of
`G₁.pre u` under `p ↦ (inl p.1, (p.2, x₂, in₁ none))`. -/
theorem parSG_pre_static {x₂ : X₂} (hx₂ : G₂.isTerminal x₂ = true) (u : X₁)
    (φ : ParPhase S₁.E X₁ S₂.E X₂) (hφ : φ = .fresh ∨ φ = .in₁ none) :
    (G₁.parA G₂ μ κ fixed t₁ τ₁ t₂ τ₂).pre (u, x₂, φ)
      = (G₁.pre u).map (β := (GameSig.par S₁ S₂ κ).E × ParState S₁ S₂ X₁ X₂) fun p =>
          (Sum.inl p.1, (p.2, x₂, .in₁ none)) := by
  rcases hφ with rfl | rfl
  · have h2 : (G₂.pre x₂).entries = [] := by
      simpa [EventGameForm.isTerminal] using hx₂
    change FinDist.race (G₁.pre u) (G₂.pre x₂) (fun p => τ₁ p.2) (fun p => τ₂ p.2)
      (fun p q => ((Sum.inl p.1 : (GameSig.par S₁ S₂ κ).E),
        ((p.2, x₂, .in₁ q) : ParState S₁ S₂ X₁ X₂)))
      (fun p q => (Sum.inr p.1, (u, p.2, .in₂ q)))
      (fun p₁ p₂ => (Sum.inl p₁.1, (p₁.2, x₂, .joint₁ u p₂))) = _
    unfold FinDist.race
    by_cases h1 : (G₁.pre u).entries = []
    · simp only [h1, List.isEmpty_nil, ↓reduceIte]
      ext1
      simp only [FinDist.map, h1, h2, List.map_nil]
      rfl
    · have h1' : (G₁.pre u).entries.isEmpty = false := by
        cases hl : (G₁.pre u).entries with
        | nil => exact absurd hl h1
        | cons _ _ => rfl
      simp only [h1', h2, List.isEmpty_nil, Bool.false_eq_true, ↓reduceIte]
      rfl
  · rfl

/-- **The landing of a move of component 1 at the phase `in₁ none`**: that of component 1, at the
phase `fresh` if the move ends the event and `in₁ none` otherwise.

* `S₁`, `S₂`, `X₁`, `X₂`, `K`, `D`: as in `parSG_pre_static`
* `[Ring K]`, `[LinearOrder K]`, `[DecidableEq X₁]`, `[DecidableEq X₂]`, `[NoWait D]`: as in
  `parA`
* `G₁`, `G₂`, `μ`, `κ`, `fixed`, `t₁`, `τ₁`, `t₂`, `τ₂`: the data of `parA`
* `e`: the event type of component 1
* `y`: component 1's pre-event state
* `x₂`: the state of component 2
* `a`: the action of component 1

The result is the landing law of the product at `(inl e, (y, x₂, in₁ none), inl a)`. -/
theorem parSG_land_in₁ (e : S₁.E) (y : X₁) (x₂ : X₂) (a : S₁.A) :
    (G₁.parA G₂ μ κ fixed t₁ τ₁ t₂ τ₂).land (Sum.inl e) (y, x₂, .in₁ none) (Sum.inl a)
      = (G₁.land e y a).map (β := ParState S₁ S₂ X₁ X₂) fun x' =>
          (x', x₂, if G₁.wp e y then .fresh else .in₁ none) := by
  change (G₁.land e y a).map (fun x₁' => if G₁.wp e y then (x₁', x₂, ParPhase.after₁ none)
    else (x₁', x₂, .in₁ none)) = _
  congr 1
  funext x'
  split_ifs <;> rfl

/-- **The lift of a move of component 1** to the product with component 2 standing at `x₂`, from
the phase `φ`: the pre-event state at `in₁ none`, the landing at `fresh` if the move ends the
event and at `in₁ none` otherwise.

* `S₁`, `S₂`, `X₁`, `X₂`, `K`, `D`: as in `parSG_pre_static`
* `G₁`: the first form (for the waypoint flag)
* `κ`: the owner in the product of each mover of `S₂`
* `x₂`: the state of component 2
* `φ`: the phase of the source
* `m`: the move of component 1

The result is a move of the product. -/
def parSGLift (x₂ : X₂) (φ : ParPhase S₁.E X₁ S₂.E X₂) (m : Move S₁ X₁) :
    Move (GameSig.par S₁ S₂ κ) (ParState S₁ S₂ X₁ X₂) :=
  ⟨(m.src, x₂, φ), Sum.inl m.e, (m.y, x₂, .in₁ none), Sum.inl m.a,
    (m.dst, x₂, if G₁.wp m.e m.y then .fresh else .in₁ none)⟩

/-- **The hit of a lifted move of component 1 is that of the move**, for a target of the product
that reads component 1's state when component 2 stands at `x₂`.

* `S₁`, `S₂`, `X₁`, `X₂`, `K`, `D`: as in `parSG_pre_static`
* `[Ring K]`, `[LinearOrder K]`, `[DecidableEq X₁]`, `[DecidableEq X₂]`, `[NoWait D]`: as in
  `parA`
* `G₁`, `G₂`, `μ`, `κ`, `fixed`, `t₁`, `τ₁`, `t₂`, `τ₂`: the data of `parA`
* `g'`, `g`: the targets of the product and of component 1
* `x₂`: the state of component 2
* `hg`: the product's target at `(v, x₂, φ)` is `g v`
* `φ`: the phase of the source
* `m`: the move of component 1

The result is `hit g'` of `parSGLift G₁ κ x₂ φ m` in the product equal to `hit g` of `m`. -/
theorem parSG_hit_lift (g' : ParState S₁ S₂ X₁ X₂ → Bool) (g : X₁ → Bool) (x₂ : X₂)
    (hg : ∀ v φ, g' (v, x₂, φ) = g v) (φ : ParPhase S₁.E X₁ S₂.E X₂) (m : Move S₁ X₁) :
    (G₁.parA G₂ μ κ fixed t₁ τ₁ t₂ τ₂).hit g' (parSGLift G₁ κ x₂ φ m) = G₁.hit g m := by
  show (G₁.wp m.e m.y && !false && g' (m.dst, x₂, _)) = (G₁.wp m.e m.y && g m.dst)
  rw [hg, Bool.not_false, Bool.and_true]

/-- **The moves of the product from `fresh` or `in₁ none`, when component 2 has ended, are the
lifted moves of component 1**, for an expectation, when the product's state policy at the events
of component 1 is that of component 1.

* `S₁`, `S₂`, `X₁`, `X₂`, `K`, `D`: as in `parSG_pre_static`
* `[Ring K]`, `[LinearOrder K]`, `[DecidableEq X₁]`, `[DecidableEq X₂]`, `[NoWait D]`: as in
  `parA`
* `G₁`, `G₂`, `μ`, `κ`, `fixed`, `t₁`, `τ₁`, `t₂`, `τ₂`: the data of `parA`
* `x₂`: the state of component 2
* `hx₂`: `x₂` is terminal in `G₂`
* `σ'`: the state policy of the product
* `σ`: the state policy of component 1
* `hpol`: at an event of component 1 at the phase `in₁ none`, `σ'` is `σ` carried by `inl`
* `u`: the state of component 1
* `φ`: the phase
* `hφ`: `φ` is `fresh` or `in₁ none`
* `f`: the integrand

The result is `E[f]` under the law of the move of the product from `(u, x₂, φ)` equal to
`E[f ∘ parSGLift G₁ κ x₂ φ]` under the law of the move of component 1 from `u`. -/
theorem parSG_expect_moveLaw_static {x₂ : X₂} (hx₂ : G₂.isTerminal x₂ = true)
    (σ' : StatePolicy (GameSig.par S₁ S₂ κ) (ParState S₁ S₂ X₁ X₂) K)
    (σ : StatePolicy S₁ X₁ K)
    (hpol : ∀ e y, σ' (Sum.inl e) (y, x₂, .in₁ none) = (σ e y).map Sum.inl)
    (u : X₁) (φ : ParPhase S₁.E X₁ S₂.E X₂) (hφ : φ = .fresh ∨ φ = .in₁ none)
    (f : Move (GameSig.par S₁ S₂ κ) (ParState S₁ S₂ X₁ X₂) → K) :
    ((G₁.parA G₂ μ κ fixed t₁ τ₁ t₂ τ₂).moveLaw σ' (u, x₂, φ)).expect f
      = (G₁.moveLaw σ u).expect fun m => f (parSGLift G₁ κ x₂ φ m) := by
  simp only [EventGameForm.moveLaw, FinDist.expect_bind]
  rw [parSG_pre_static G₁ G₂ μ κ fixed t₁ τ₁ t₂ τ₂ hx₂ u φ hφ, FinDist.expect_map]
  refine FinDist.expect_congr _ _ _ fun p _ _ => ?_
  simp only [hpol]
  refine (FinDist.expect_map _ _ _).trans ?_
  refine FinDist.expect_congr _ _ _ fun a _ _ => ?_
  rw [parSG_land_in₁ G₁ G₂ μ κ fixed t₁ τ₁ t₂ τ₂ p.1.1 p.1.2 x₂ a.1, FinDist.expect_map,
    FinDist.expect_map, FinDist.expect_map]
  rfl

/-- **The closed policy of the product at an event of component 1**: when the own movers of the
product are those of component 1, the closed policy of the product for the product of two
profiles and of two joint policies is that of component 1, carried to the product actions.

* `S₁`, `S₂`, `X₁`, `X₂`, `K`, `D`: as in `parSG_pre_static`
* `[Ring K]`, `[LinearOrder K]`, `[DecidableEq X₁]`, `[DecidableEq X₂]`, `[NoWait D]`: as in
  `parA`
* `G₁`, `G₂`, `μ`, `κ`, `fixed`, `t₁`, `τ₁`, `t₂`, `τ₂`: the data of `parA`
* `own₁`, `own₂`: the own movers of the two records
* `hown`: a mover is an own mover of the product exactly when it is one of component 1
* `π₁`, `π₂`: the two profiles
* `ρ₁`, `ρ₂`: the two joint policies
* `e`: the event type of component 1
* `y`: the pre-event state of the product

The result is the closed policy of the product at `(inl e, y)` equal to the image under `inl` of
that of component 1 at `(e, y.1)`. -/
theorem parSG_closeWith_inl (own₁ : S₁.M → Bool) (own₂ : S₂.M → Bool)
    (hown : ∀ i, (own₁ i && own₂ (μ i)) = own₁ i) (π₁ : Profile S₁ K) (π₂ : Profile S₂ K)
    (ρ₁ : InfoPolicy S₁ K) (ρ₂ : InfoPolicy S₂ K) (e : S₁.E) (y : ParState S₁ S₂ X₁ X₂) :
    (G₁.parA G₂ μ κ fixed t₁ τ₁ t₂ τ₂).closeWith (fun i => own₁ i && own₂ (μ i))
        (Profile.par S₁ S₂ κ π₁ π₂) (InfoPolicy.par κ own₁ own₂ ρ₁ ρ₂) (Sum.inl e) y
      = (G₁.closeWith own₁ π₁ ρ₁ e y.1).map Sum.inl := by
  have hb : believed (GameSig.par S₁ S₂ κ) (fun i => own₁ i && own₂ (μ i))
      ((GameSig.par S₁ S₂ κ).owner (Sum.inl e)) = believed S₁ own₁ (S₁.owner e) := by
    show (decide (S₁.kind (S₁.owner e) = Kind.player)
      && !(own₁ (S₁.owner e) && own₂ (μ (S₁.owner e)))) = _
    rw [hown]
    rfl
  unfold EventGameForm.closeWith
  by_cases hbe : believed S₁ own₁ (S₁.owner e) = true
  · simp only [hb, hbe, ↓reduceIte]
    exact EventGameForm.parA_liftInfo_inl own₁ own₂ ρ₁ ρ₂ e y
  · rw [Bool.not_eq_true] at hbe
    simp only [hb, hbe, Bool.false_eq_true, ↓reduceIte]
    rfl

/-- **The weight of a lifted move is that of the move**, for a move of component 1 whose source is
not before component 2's time: the waits of the product are the differences of `parTime`, which is
component 1's time there.

* `S₁`, `S₂`, `X₁`, `X₂`, `K`, `D`: as in `parSG_pre_static`
* `[Ring K]`, `[LinearOrder K]`, `[DecidableEq X₁]`, `[DecidableEq X₂]`, `[NoWait D]`: as in
  `parA`
* `G₁`, `G₂`, `μ`, `κ`, `fixed`, `t₁`, `τ₁`, `t₂`, `τ₂`: the data of `parA`
* `hti`: the time `t₁` is in the states of `G₁` (`TimeInState`)
* `hev`: `t₁` and `τ₁` are event times of `G₁`
* `hsub`: a move of `G₁` inside an event takes no time
* `δ`: the weight of each law of waiting times
* `x₂`: the state of component 2
* `φ`: the phase of the source
* `hφ`: `φ` is `fresh` or `in₁ none`
* `m`: the move of component 1
* `hm`: `m` is a move of `G₁`
* `ht`: `t₂ x₂ ≤ t₁ m.src`

The result is the weight `weight δ` of the lifted move in the product equal to that of `m`. -/
theorem parSG_weight_lift (hti : G₁.TimeInState fixed t₁) (hev : G₁.EventTimes t₁ τ₁)
    (hsub : ∀ m, G₁.IsMove m → G₁.wp m.e m.y = false → G₁.hold m = NoWait.noWait)
    (δ : D → K) (x₂ : X₂) (φ : ParPhase S₁.E X₁ S₂.E X₂) (hφ : φ = .fresh ∨ φ = .in₁ none)
    (m : Move S₁ X₁) (hm : G₁.IsMove m) (ht : t₂ x₂ ≤ t₁ m.src) :
    (G₁.parA G₂ μ κ fixed t₁ τ₁ t₂ τ₂).weight δ (parSGLift G₁ κ x₂ φ m) = G₁.weight δ m := by
  have hsrc : parTime t₁ t₂ ((m.src, x₂, φ) : ParState S₁ S₂ X₁ X₂) = max (t₁ m.src) (t₂ x₂) := by
    rcases hφ with rfl | rfl <;> rfl
  have hdst : parTime t₁ t₂ ((m.dst, x₂, if G₁.wp m.e m.y then .fresh else .in₁ none) :
      ParState S₁ S₂ X₁ X₂) = max (t₁ m.dst) (t₂ x₂) := by
    split_ifs <;> rfl
  show δ (if (G₁.wp m.e m.y && !false) then fixed (parTime t₁ t₂ ((m.dst, x₂,
      if G₁.wp m.e m.y then .fresh else .in₁ none) : ParState S₁ S₂ X₁ X₂)
      - parTime t₁ t₂ ((m.src, x₂, φ) : ParState S₁ S₂ X₁ X₂)) else NoWait.noWait) = δ (G₁.hold m)
  rw [hsrc, hdst, Bool.not_false, Bool.and_true]
  cases hw : G₁.wp m.e m.y
  · rw [hsub m hm hw]
    rfl
  · have hle : t₁ m.src ≤ t₁ m.dst := by
      rw [hev.land_time m hm hw]
      exact hev.not_past m.src (m.e, m.y) hm.1
    rw [(hti m hm).1 hw, max_eq_left ht, max_eq_left (ht.trans hle)]
    rfl

/-- **The capability below `(x₁, x₂, φ)` when component 2 has ended is that below `x₁` in
component 1**, for the phases `φ` = `fresh` and `in₁ none`, when component 2's time is not after
component 1's, the product's state policy at the events of component 1 is component 1's, which
charges actions of the menu only, and the target and the continuation value of the product read
component 1's state there.

* `S₁`, `S₂`, `X₁`, `X₂`, `K`, `D`: as in `parSG_pre_static`
* `[Ring K]`, `[LinearOrder K]`, `[DecidableEq X₁]`, `[DecidableEq X₂]`, `[NoWait D]`: as in
  `parA`
* `G₁`, `G₂`, `μ`, `κ`, `fixed`, `t₁`, `τ₁`, `t₂`, `τ₂`: the data of `parA`
* `hR₁`: `G₁` obeys the rank law
* `hti`: the time `t₁` is in the states of `G₁` (`TimeInState`)
* `hev`: `t₁` and `τ₁` are event times of `G₁`
* `hsub`: a move of `G₁` inside an event has no wait
* `δ`: the weight of each law of waiting times
* `σ'`: the state policy of the product
* `σ`: the state policy of component 1
* `hσ`: `σ` charges actions of the menu only
* `x₂`: the state of component 2
* `hx₂`: `x₂` is terminal in `G₂`
* `hpol`: at an event of component 1 at the phase `in₁ none`, `σ'` is `σ` carried by `inl`
* `g'`, `g`: the targets of the product and of component 1
* `hg`: the product's target at `(v, x₂, φ)` is `g v`
* `cont'`, `cont`: the continuation values of the product and of component 1
* `hcont`: the product's continuation value at `(v, x₂, φ)` is `cont v`
* `x₁`: the state of component 1
* `φ`: the phase
* `hφ`: `φ` is `fresh` or `in₁ none`
* `ht`: `t₂ x₂ ≤ t₁ x₁`

The result is `gacBelow` of the product at `(x₁, x₂, φ)` with the weights `weight δ` equal to
`gacBelow` of `G₁` at `x₁`. -/
theorem parSG_gacBelow_static_phase (hR₁ : G₁.RankLaw) (hti : G₁.TimeInState fixed t₁)
    (hev : G₁.EventTimes t₁ τ₁)
    (hsub : ∀ m, G₁.IsMove m → G₁.wp m.e m.y = false → G₁.hold m = NoWait.noWait)
    (δ : D → K) (σ' : StatePolicy (GameSig.par S₁ S₂ κ) (ParState S₁ S₂ X₁ X₂) K)
    (σ : StatePolicy S₁ X₁ K) (hσ : σ.OnMenu G₁) {x₂ : X₂} (hx₂ : G₂.isTerminal x₂ = true)
    (hpol : ∀ e y, σ' (Sum.inl e) (y, x₂, .in₁ none) = (σ e y).map Sum.inl)
    (g' : ParState S₁ S₂ X₁ X₂ → Bool) (g : X₁ → Bool) (hg : ∀ v φ, g' (v, x₂, φ) = g v)
    (cont' : ParState S₁ S₂ X₁ X₂ → K) (cont : X₁ → K) (hcont : ∀ v φ, cont' (v, x₂, φ) = cont v)
    (x₁ : X₁) (φ : ParPhase S₁.E X₁ S₂.E X₂) (hφ : φ = .fresh ∨ φ = .in₁ none)
    (ht : t₂ x₂ ≤ t₁ x₁) :
    (G₁.parA G₂ μ κ fixed t₁ τ₁ t₂ τ₂).gacBelow ((G₁.parA G₂ μ κ fixed t₁ τ₁ t₂ τ₂).weight δ) σ'
        g' cont' (x₁, x₂, φ)
      = G₁.gacBelow (G₁.weight δ) σ g cont x₁ := by
  set G' := G₁.parA G₂ μ κ fixed t₁ τ₁ t₂ τ₂ with hG'
  let Z : ParState S₁ S₂ X₁ X₂ → Prop := fun z =>
    z.2.1 = x₂ ∧ (z.2.2 = .fresh ∨ z.2.2 = .in₁ none) ∧ t₂ x₂ ≤ t₁ z.1
  have hZ : ∀ z, Z z → z = (z.1, x₂, z.2.2) := by
    rintro ⟨u, v, φ⟩ ⟨rfl, -, -⟩
    rfl
  have hsim := parSG_rankRec_sim G₁ G' σ σ' (fun m => G₁.weight δ m • if G₁.hit g m then 1 else 0)
    (fun m => G'.weight δ m • if G'.hit g' m then 1 else 0)
    (fun m => G₁.weight δ m * if G₁.hit g m then 0 else 1)
    (fun m => G'.weight δ m * if G'.hit g' m then 0 else 1) cont cont' Z Prod.fst
    (fun z => parSGLift G₁ κ x₂ z.2.2)
    (fun z hz => by
      rw [hZ z hz]
      simp only [EventGameForm.isTerminal, hG']
      rw [parSG_pre_static G₁ G₂ μ κ fixed t₁ τ₁ t₂ τ₂ hx₂ z.1 z.2.2 hz.2.1]
      simp [FinDist.map])
    (fun z hz => by rw [hZ z hz, hcont])
    (fun z hz f => by
      rw [hZ z hz]
      exact parSG_expect_moveLaw_static G₁ G₂ μ κ fixed t₁ τ₁ t₂ τ₂ hx₂ σ' σ hpol z.1 z.2.2
        hz.2.1 f)
    (fun z hz m hm => by
      obtain ⟨hsrc, hmv, -⟩ := G₁.moveLaw_charges hσ hm
      have ht' : t₂ x₂ ≤ t₁ m.src := hsrc ▸ hz.2.2
      have hw : G'.weight δ (parSGLift G₁ κ x₂ z.2.2 m) = G₁.weight δ m :=
        parSG_weight_lift G₁ G₂ μ κ fixed t₁ τ₁ t₂ τ₂ hti hev hsub δ x₂ z.2.2 hz.2.1 m hmv ht'
      have hh : G'.hit g' (parSGLift G₁ κ x₂ z.2.2 m) = G₁.hit g m :=
        parSG_hit_lift G₁ G₂ μ κ fixed t₁ τ₁ t₂ τ₂ g' g x₂ hg z.2.2 m
      refine ⟨⟨rfl, ?_, ht'.trans (parSG_time_le hti hev hmv)⟩, rfl, ?_, ?_⟩
      · simp only [parSGLift]
        split_ifs <;> simp
      · simp only [hw, hh]
      · simp only [hw, hh])
  have hz₀ : Z (x₁, x₂, φ) := ⟨rfl, hφ, ht⟩
  unfold EventGameForm.gacBelow EventGameForm.linValue linSolve rankFix
  rw [hsim _ _ hz₀]
  have hk := (G₁.linKernel_rankDecreasing hR₁ σ hσ
    fun m => G₁.weight δ m * if G₁.hit g m then 0 else 1).toKern
  refine rankRec_stable (linStep_local hk _) 0 _ _ x₁ ?_ (Nat.lt_succ_self _)
  rcases hφ with rfl | rfl <;>
  · show G₁.rank x₁ < G₁.rank x₁ + G₂.rank x₂ + 1
    omega

/-- **The capability below `(x₁, x₂, fresh)` when component 2 has ended is that below `x₁` in
component 1**, when component 2's time is not after component 1's, the product's state policy at
the events of component 1 is component 1's, which charges actions of the menu only, and the
target and the continuation value of the product read component 1's state there.

* `S₁`, `S₂`, `X₁`, `X₂`, `K`, `D`: as in `parSG_pre_static`
* `[Ring K]`, `[LinearOrder K]`, `[DecidableEq X₁]`, `[DecidableEq X₂]`, `[NoWait D]`: as in
  `parA`
* `G₁`, `G₂`, `μ`, `κ`, `fixed`, `t₁`, `τ₁`, `t₂`, `τ₂`: the data of `parA`
* `hR₁`: `G₁` obeys the rank law
* `hti`: the time `t₁` is in the states of `G₁` (`TimeInState`)
* `hev`: `t₁` and `τ₁` are event times of `G₁`
* `hsub`: a move of `G₁` inside an event takes no time
* `δ`: the weight of each law of waiting times
* `σ'`: the state policy of the product
* `σ`: the state policy of component 1
* `hσ`: `σ` charges actions of the menu only
* `x₂`: the state of component 2
* `hx₂`: `x₂` is terminal in `G₂`
* `hpol`: at an event of component 1 at the phase `in₁ none`, `σ'` is `σ` carried by `inl`
* `g'`, `g`: the targets of the product and of component 1
* `hg`: the product's target at `(v, x₂, φ)` is `g v`
* `cont'`, `cont`: the continuation values of the product and of component 1
* `hcont`: the product's continuation value at `(v, x₂, φ)` is `cont v`
* `x₁`: the state of component 1
* `ht`: `t₂ x₂ ≤ t₁ x₁`

The result is `gacBelow` of the product at `(x₁, x₂, fresh)` with the weights `weight δ` equal to
`gacBelow` of `G₁` at `x₁`. -/
theorem parA_gacBelow_static (hR₁ : G₁.RankLaw) (hti : G₁.TimeInState fixed t₁)
    (hev : G₁.EventTimes t₁ τ₁)
    (hsub : ∀ m, G₁.IsMove m → G₁.wp m.e m.y = false → G₁.hold m = NoWait.noWait)
    (δ : D → K) (σ' : StatePolicy (GameSig.par S₁ S₂ κ) (ParState S₁ S₂ X₁ X₂) K)
    (σ : StatePolicy S₁ X₁ K) (hσ : σ.OnMenu G₁) {x₂ : X₂} (hx₂ : G₂.isTerminal x₂ = true)
    (hpol : ∀ e y, σ' (Sum.inl e) (y, x₂, .in₁ none) = (σ e y).map Sum.inl)
    (g' : ParState S₁ S₂ X₁ X₂ → Bool) (g : X₁ → Bool) (hg : ∀ v φ, g' (v, x₂, φ) = g v)
    (cont' : ParState S₁ S₂ X₁ X₂ → K) (cont : X₁ → K) (hcont : ∀ v φ, cont' (v, x₂, φ) = cont v)
    (x₁ : X₁) (ht : t₂ x₂ ≤ t₁ x₁) :
    (G₁.parA G₂ μ κ fixed t₁ τ₁ t₂ τ₂).gacBelow ((G₁.parA G₂ μ κ fixed t₁ τ₁ t₂ τ₂).weight δ) σ'
        g' cont' (x₁, x₂, .fresh)
      = G₁.gacBelow (G₁.weight δ) σ g cont x₁ :=
  parSG_gacBelow_static_phase G₁ G₂ μ κ fixed t₁ τ₁ t₂ τ₂ hR₁ hti hev hsub δ σ' σ hσ hx₂ hpol g' g
    hg cont' cont hcont x₁ .fresh (Or.inl rfl) ht

end Static

/-! ### A target that is never met -/

section Never

variable {S : GameSig} {X K D : Type} [Semiring K]

/-- **The capability below a state for a target that is never met is 0**, with the continuation 0,
under the rank law and a state policy on the menu.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times
* `[Semiring K]`: the scalars form a semiring
* `G`: the form
* `hR`: `G` obeys the rank law
* `w`: the weight of each move
* `σ`: the state policy
* `hσ`: `σ` charges actions of the menu only
* `x`: the state

The result is `G.gacBelow w σ (fun _ => false) (fun _ => 0) x = 0`. -/
theorem parSG_gacBelow_false (G : EventGameForm S X K D) (hR : G.RankLaw) (w : Move S X → K)
    (σ : StatePolicy S X K) (hσ : σ.OnMenu G) (x : X) :
    G.gacBelow w σ (fun _ => false) (fun _ => 0) x = 0 := by
  unfold EventGameForm.gacBelow EventGameForm.linValue
  rw [← linSolve_unique (G.linKernel_rankDecreasing hR σ hσ _).toKern _ (fun _ => 0) fun y => ?_]
  simp [EventGameForm.linConst, EventGameForm.hit, FinDist.expect, Meas.expect]

end Never

/-! ### The capability of a pair goal when component 2 has ended -/

section Cap

variable {S₁ S₂ : GameSig} {Γ₁ Γ₂ X₁ X₂ K : Type}
  [Field K] [LinearOrder K] [IsStrictOrderedRing K] [DecidableEq X₁] [DecidableEq X₂]
  {W₁ : WorldModel S₁ X₁ K} {W₂ : WorldModel S₂ X₂ K}
  {H₁ : HumanModel S₁ (GoalSet Γ₁ Γ₁ X₁ K) Γ₁ X₁ K}
  {H₂ : HumanModel S₂ (GoalSet Γ₂ Γ₂ X₂ K) Γ₂ X₂ K}
  {r₁ : S₁.M} {r₂ : S₂.M} {humans₁ : List S₁.M} {humans₂ : List S₂.M}
  {start₁ : X₁ → Bool} {start₂ : X₂ → Bool} {μ : S₁.M → S₂.M} {κ : S₂.M → S₁.M}

set_option linter.unusedSectionVars false in
set_option linter.unusedVariables false in
/-- **A component without events**, on the SemiMarkov domain, repaired (ruling 112): if component
2 is at a terminal state, not later than component 1, the capability of a pair goal whose first
goal is in the human's goal set is component 1's capability times the indicator of component 2's
state in its part, for every weight of the laws of waiting times.  The statement formerly named
`parA_static_cap'` (`ParAStaticCap'` in `Trial/Parallel/SemiMarkovProduct.lean`) lacks `hg₁`
and is false: off the goal set the believed policy may leave the menu, where the waits of the
product and of component 1 differ.

* `μ`: the map of the players (implicit)
* `κ`: an element of `S₂.M → S₁.M`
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
* `hg₁`: the goal `g₁` is a goal of `h`'s goal set in component 1 (its carrier)

The result is the equation `C_h^(g₁, g₂)(x₁, x₂, fresh) = C_h^g₁(x₁) · [tg₂ x₂]`, with `C` the
capability `HumanModel.cap` under the weights `weight δ` of the moves and the continuation value
0. -/
theorem parA_static_cap_of_carrier' {t₁ τ₁ : X₁ → K} {t₂ τ₂ : X₂ → K}
    (h₁ : IsSemiMarkov W₁ H₁ r₁ humans₁ start₁)
    (ht₁ : W₁.toEventGameForm.Timed WaitLaw.fixed t₁ τ₁)
    (h₂ : IsSemiMarkov W₂ H₂ r₂ humans₂ start₂)
    (ht₂ : W₂.toEventGameForm.Timed WaitLaw.fixed t₂ τ₂) (hμ : GameSig.IsMatching S₁ S₂ μ κ)
    (hm : W₂.toEventGameForm.ParMatched μ κ) (hr : μ r₁ = r₂) (hh : humans₁.map μ = humans₂)
    {π₁ : Profile S₁ K} {π₂ : Profile S₂ K} (hπ₁ : π₁.IsPolicy) (hπ₂ : π₂.IsPolicy)
    (δ : WaitLaw K → K) {h : S₁.M} (hmem : h ∈ humans₁) (g₁ : Γ₁) (g₂ : Γ₂) {tg₂ : X₂ → Bool}
    (htg : (H₂.goals (μ h)).meaning g₂ = Meaning.reach tg₂) (x₁ : X₁) {x₂ : X₂}
    (hx₂ : W₂.isTerminal x₂ = true) (ht : t₂ x₂ ≤ t₁ x₁) (hg₁ : (H₁.goals h).carrier g₁) :
    (HumanModel.par μ κ H₁ H₂).cap (W₁.par W₂ μ κ t₁ τ₁ t₂ τ₂).toEventGameForm
        ((W₁.par W₂ μ κ t₁ τ₁ t₂ τ₂).weight δ) (Profile.par S₁ S₂ κ π₁ π₂) h (fun _ _ => 0)
        (g₁, g₂) (x₁, x₂, .fresh)
      = H₁.cap W₁.toEventGameForm (W₁.weight δ) π₁ h (fun _ _ => 0) g₁ x₁ *
        (if tg₂ x₂ then 1 else 0) := by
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
  have hσ : (H₁.aimed W₁.toEventGameForm π₁ h g₁).OnMenu W₁.toEventGameForm :=
    (W₁.toEventGameForm.closeWith_isPolicy H₁.own hπ₁
      (h₁.dataWF.1.cond_isPolicy x₁ h (by rw [h₁.relevant_eq]; exact hmem) g₁ hg₁ g₁
        (by rw [hl₁]; exact List.mem_singleton.2 rfl))).onMenu
  have hpol : ∀ e y, (HumanModel.par μ κ H₁ H₂).aimed (W₁.par W₂ μ κ t₁ τ₁ t₂ τ₂).toEventGameForm
      (Profile.par S₁ S₂ κ π₁ π₂) h (g₁, g₂) (Sum.inl e) (y, x₂, .in₁ none)
        = (H₁.aimed W₁.toEventGameForm π₁ h g₁ e y).map Sum.inl := fun e y =>
    parSG_closeWith_inl W₁.toEventGameForm W₂.toEventGameForm μ κ WaitLaw.fixed t₁ τ₁ t₂ τ₂
      H₁.own H₂.own hown π₁ π₂ (H₁.cond h g₁) (H₂.cond (μ h) g₂) e (y, x₂, .in₁ none)
  have hL : (HumanModel.par μ κ H₁ H₂).cap (W₁.par W₂ μ κ t₁ τ₁ t₂ τ₂).toEventGameForm
      ((W₁.par W₂ μ κ t₁ τ₁ t₂ τ₂).weight δ) (Profile.par S₁ S₂ κ π₁ π₂) h (fun _ _ => 0)
      (g₁, g₂) = (W₁.par W₂ μ κ t₁ τ₁ t₂ τ₂).gac ((W₁.par W₂ μ κ t₁ τ₁ t₂ τ₂).weight δ)
        ((HumanModel.par μ κ H₁ H₂).aimed (W₁.par W₂ μ κ t₁ τ₁ t₂ τ₂).toEventGameForm
          (Profile.par S₁ S₂ κ π₁ π₂) h (g₁, g₂))
        (fun x => target₁ g₁ x.1 && tg₂ x.2.1) (fun _ => 0) := by
    funext x
    simp only [HumanModel.cap, HumanModel.par, GoalSet.par, hl₁, hl₂, GoalSet.listed,
      Meaning.par, List.zip_cons_cons, List.zip_nil_left, HumanModel.capability, htg']
  have hR₁ : W₁.toEventGameForm.RankLaw := h₁.gameWF.rank_lt
  have hB : ∀ gg : X₁ → Bool, (∀ v, (target₁ g₁ v && tg₂ x₂) = gg v) →
      (W₁.par W₂ μ κ t₁ τ₁ t₂ τ₂).gacBelow ((W₁.par W₂ μ κ t₁ τ₁ t₂ τ₂).weight δ)
        ((HumanModel.par μ κ H₁ H₂).aimed (W₁.par W₂ μ κ t₁ τ₁ t₂ τ₂).toEventGameForm
          (Profile.par S₁ S₂ κ π₁ π₂) h (g₁, g₂))
        (fun x => target₁ g₁ x.1 && tg₂ x.2.1) (fun _ => 0) (x₁, x₂, .fresh)
      = W₁.gacBelow (W₁.weight δ) (H₁.aimed W₁.toEventGameForm π₁ h g₁) gg (fun _ => 0) x₁ :=
    fun gg hgg => parA_gacBelow_static W₁.toEventGameForm W₂.toEventGameForm μ κ WaitLaw.fixed
      t₁ τ₁ t₂ τ₂ hR₁ ht₁.time ht₁.events h₁.sub δ _ _ hσ hx₂ hpol _ gg (fun v _ => hgg v) _
      (fun _ => 0) (fun _ _ => rfl) x₁ ht
  rw [hL, HumanModel.cap_listed hl₁ g₁]
  unfold EventGameForm.gac
  by_cases htx : tg₂ x₂ = true
  · rw [hB (target₁ g₁) fun v => by simp [htx]]
    simp [htx]
  · rw [hB (fun _ => false) fun v => by simp [htx], parSG_gacBelow_false _ hR₁ _ _ hσ x₁]
    simp [htx]

/-- **A component without events**, on the Tick domain, repaired (ruling 112): as
`parA_static_cap_of_carrier'`, with integer times cast into the scalars.  The statement formerly
named `parA_static_cap` (`ParAStaticCap` in `Trial/Parallel/TickProduct.lean`) lacks `hg₁` and is
false.

* `μ`: the map of the players (implicit)
* `κ`: an element of `S₂.M → S₁.M`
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
* `h₁`, `h₂`: the components are members of the Tick domain with these times (`IsTick`)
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
* `hg₁`: the goal `g₁` is a goal of `h`'s goal set in component 1 (its carrier)

The result is the equation `C_h^(g₁, g₂)(x₁, x₂, fresh) = C_h^g₁(x₁) · [tg₂ x₂]`, with `C` the
capability `HumanModel.cap` under the weights `weight δ` of the moves and the continuation value
0. -/
theorem parA_static_cap_of_carrier {t₁ τ₁ : X₁ → ℤ} {t₂ τ₂ : X₂ → ℤ}
    (h₁ : IsTick W₁ H₁ r₁ humans₁ start₁ t₁ τ₁)
    (h₂ : IsTick W₂ H₂ r₂ humans₂ start₂ t₂ τ₂) (hμ : GameSig.IsMatching S₁ S₂ μ κ)
    (hm : W₂.toEventGameForm.ParMatched μ κ) (hr : μ r₁ = r₂) (hh : humans₁.map μ = humans₂)
    {π₁ : Profile S₁ K} {π₂ : Profile S₂ K} (hπ₁ : π₁.IsPolicy) (hπ₂ : π₂.IsPolicy)
    (δ : WaitLaw K → K) {h : S₁.M} (hmem : h ∈ humans₁) (g₁ : Γ₁) (g₂ : Γ₂) {tg₂ : X₂ → Bool}
    (htg : (H₂.goals (μ h)).meaning g₂ = Meaning.reach tg₂) (x₁ : X₁) {x₂ : X₂}
    (hx₂ : W₂.isTerminal x₂ = true) (ht : t₂ x₂ ≤ t₁ x₁) (hg₁ : (H₁.goals h).carrier g₁) :
    (HumanModel.par μ κ H₁ H₂).cap (W₁.parZ W₂ μ κ t₁ τ₁ t₂ τ₂).toEventGameForm
        ((W₁.parZ W₂ μ κ t₁ τ₁ t₂ τ₂).weight δ) (Profile.par S₁ S₂ κ π₁ π₂) h (fun _ _ => 0)
        (g₁, g₂) (x₁, x₂, .fresh)
      = H₁.cap W₁.toEventGameForm (W₁.weight δ) π₁ h (fun _ _ => 0) g₁ x₁ *
        (if tg₂ x₂ then 1 else 0) :=
  parA_static_cap_of_carrier' h₁.toSemiMarkov ⟨h₁.time, h₁.events⟩ h₂.toSemiMarkov
    ⟨h₂.time, h₂.events⟩ hμ hm hr hh hπ₁ hπ₂ δ hmem g₁ g₂ htg x₁ hx₂ (Int.cast_le.2 ht) hg₁

end Cap

end SafeAgents
