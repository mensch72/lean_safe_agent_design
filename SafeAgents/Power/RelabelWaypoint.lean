import SafeAgents.Power.RelabelLinear
import SafeAgents.Models.Waypoints

/-!
# The kernel to the next waypoint along a map of models (plan task 3.3)

`SafeAgents/Power/RelabelLinear.lean` carries the solution of the linear core along a map of
states when the values of the two systems lie in one module.  The kernel to the next waypoint
(`EventGameForm.nextWaypointAt`) has measures on the states as values, so a map of states
changes the module of the values too.  Here the two systems may have values in two modules, with
a linear map between them.

* `Meas.expect_linearMap`: an expectation commutes with a linear map.
* `linSolve_map_linear`: the solution of a linear system along a map of states and a linear map
  of the values.
* `EventGameForm.nextWaypointAt_map`: the kernel to the next waypoint at the image of a state is
  the image of the kernel at the state.

The hypotheses are equations along plain maps, not necessarily bijections, as in
`RelabelLinear.lean`; laws agree up to denotation.
-/

namespace SafeAgents

section Linear

variable {X X' K V V' : Type} [Semiring K] [AddCommMonoid V] [Module K V] [AddCommMonoid V']
  [Module K V']

/-- **an expectation commutes with a linear map** of the values.

* `α`: the outcomes
* `K`, `V`, `V'`: the scalars and the two spaces of values
* `[Semiring K]`, `[AddCommMonoid V]`, `[Module K V]`, `[AddCommMonoid V']`, `[Module K V']`:
  the values are modules over the semiring `K`
* `ψ`: the linear map
* `d`: the measure
* `v`: the integrand

The result is `E_d[ψ ∘ v] = ψ (E_d[v])`. -/
theorem Meas.expect_linearMap {α : Type} (ψ : V →ₗ[K] V') (d : Meas K α) (v : α → V) :
    Meas.expect d (fun a => ψ (v a)) = ψ (Meas.expect d v) := by
  unfold Meas.expect
  rw [map_finsuppSum]
  exact Finsupp.sum_congr fun a _ => (map_smul ψ _ _).symm

/-- the iterates of a linear system along a map of states and a linear map of the values

* `[Semiring K]`, `[AddCommMonoid V]`, `[Module K V]`, `[AddCommMonoid V']`, `[Module K V']`: `K` is
  a semiring; the elements of `V` can be added; vectors with scalars; the elements of `V'` can be
  added; vectors with scalars
* `hc`, `hk`: `∀ (x : X), c' (f x) = ψ (c x)`; `∀ (x : X), k' (f x) = Meas.map f (k x)`
* `X`, `X'`: the states of the two systems
* `K`, `V`, `V'`: the scalars and the values of the two systems (modules over `K`)
* `f`: the map of states
* `ψ`: the linear map of the values
* `c`, `c'`: the constants, with `hc`: `c' (f x) = ψ (c x)`
* `k`, `k'`: the kernels, with `hk`: the kernel at `f x` is the image under `f` of the kernel at
  `x`
* `n`: the fuel
* `x`: the state

The result is `rankRec (linStep c' k') 0 n (f x) = ψ (rankRec (linStep c k) 0 n x)`. -/
theorem rankRec_linStep_map_linear (f : X → X') (ψ : V →ₗ[K] V') {c : X → V} {c' : X' → V'}
    (hc : ∀ x, c' (f x) = ψ (c x)) {k : Kern K X X} {k' : Kern K X' X'}
    (hk : ∀ x, k' (f x) = Meas.map f (k x)) (n : ℕ) (x : X) :
    rankRec (linStep c' k') 0 n (f x) = ψ (rankRec (linStep c k) 0 n x) := by
  induction n generalizing x with
  | zero => exact (map_zero ψ).symm
  | succ n ih =>
    show linStep c' k' (f x) (rankRec (linStep c' k') 0 n)
      = ψ (linStep c k x (rankRec (linStep c k) 0 n))
    rw [linStep, linStep, hc, hk, Meas.expect_map, map_add, ← Meas.expect_linearMap]
    congr 1
    exact congrArg (Meas.expect (k x)) (funext ih)

/-- **the solution of a linear system along a map of states and a linear map of the values**: if
the ranks agree along `f`, the constants of the second system are the images under `ψ` and its
kernels the images under `f`, its solution at `f x` is the image under `ψ` of the first
solution at `x`.  No rank law is asked.

* `[Semiring K]`, `[AddCommMonoid V]`, `[Module K V]`, `[AddCommMonoid V']`, `[Module K V']`: `K` is
  a semiring; the elements of `V` can be added; vectors with scalars; the elements of `V'` can be
  added; vectors with scalars
* `hrank`, `hc`, `hk`: `∀ (x : X), rank' (f x) = rank x`; `∀ (x : X), c' (f x) = ψ (c x)`; `∀ (x :
  X), k' (f x) = Meas.map f (k x)`
* `X`, `X'`: the states of the two systems
* `K`, `V`, `V'`: the scalars and the values of the two systems (modules over `K`)
* `f`: the map of states
* `ψ`: the linear map of the values
* `rank`, `rank'`: the ranks, with `hrank`: `rank' (f x) = rank x`
* `c`, `c'`: the constants, with `hc`: `c' (f x) = ψ (c x)`
* `k`, `k'`: the kernels, with `hk`: the kernel at `f x` is the image under `f` of the kernel at
  `x`
* `x`: the state

The result is `linSolve rank' c' k' (f x) = ψ (linSolve rank c k x)`. -/
theorem linSolve_map_linear (f : X → X') (ψ : V →ₗ[K] V') {rank : X → ℕ} {rank' : X' → ℕ}
    (hrank : ∀ x, rank' (f x) = rank x) {c : X → V} {c' : X' → V'}
    (hc : ∀ x, c' (f x) = ψ (c x)) {k : Kern K X X} {k' : Kern K X' X'}
    (hk : ∀ x, k' (f x) = Meas.map f (k x)) (x : X) :
    linSolve rank' c' k' (f x) = ψ (linSolve rank c k x) := by
  unfold linSolve rankFix
  rw [hrank]
  exact rankRec_linStep_map_linear f ψ hc hk _ x

end Linear

/-- a density on the new points, after an image

* `K`, `α`, `β`: the scalars, the outcomes, the points of the second kind (implicit)
* `[Semiring K]`: `K` is a semiring
* `p`: a map
* `g`: a number for each point
* `d`: the measure -/
private theorem meas_reweight_map'' {K α β : Type} [Semiring K] (p : α → β) (g : β → K)
    (d : Meas K α) :
    Meas.reweight g (Meas.map p d) = Meas.map p (Meas.reweight (fun a => g (p a)) d) := by
  unfold Meas.reweight
  rw [show Meas.bind (Meas.map p d) (fun a => Finsupp.single a (g a))
      = Meas.bind d fun a => Finsupp.single (p a) (g (p a)) from Meas.expect_map p d _]
  simp only [Meas.map_eq_bind, Meas.bind_assoc]
  congr 1
  funext a
  rw [← Meas.map_eq_bind]
  exact (Finsupp.mapDomain_single).symm

/-- **the kernel to the next waypoint along a map of models**: if the law of one move, the ranks,
the waypoint flags and the weights of a second model correspond to those of the first along maps
of event types, actions and states, the kernel to the next waypoint at the image of a state is
the image of the kernel at the state.

* `hw`: `∀ (m : Move S X), w' (Move.map E A f m) = w m`
* `S`, `S'`, `X`, `X'`: the signatures and the states of the two models
* `K`, `D`: the scalars and the laws of waiting times
* `[Semiring K]`: the scalars form a semiring
* `G`, `G'`: the two game forms
* `E`, `A`, `f`: the maps of event types, of actions and of states
* `σ`, `σ'`: the two state policies
* `hmove`: the law of one move at `f x` denotes the image of the law at `x`
  (`moveLaw_toFinsupp_map`)
* `hrank`: the rank of `f x` is the rank of `x`
* `hwp`: the waypoint flags agree
* `w`, `w'`: the weights of the moves, with `hw`: equal at a move and its image
* `x`: the state

The result is `G'.nextWaypointAt w' σ' (f x) = Meas.map f (G.nextWaypointAt w σ x)`. -/
theorem EventGameForm.nextWaypointAt_map {S S' : GameSig} {X X' K : Type} [Semiring K]
    (G : EventGameForm S X K) (G' : EventGameForm S' X' K) (E : S.E → S'.E) (A : S.A → S'.A)
    (f : X → X') {σ : StatePolicy S X K} {σ' : StatePolicy S' X' K}
    (hmove : ∀ x,
      (G'.moveLaw σ' (f x)).toFinsupp = Meas.map (Move.map E A f) (G.moveLaw σ x).toFinsupp)
    (hrank : ∀ x, G'.rank (f x) = G.rank x) (hwp : ∀ e y, G'.wp (E e) (f y) = G.wp e y)
    {w : Move S X → K} {w' : Move S' X' → K} (hw : ∀ m, w' (m.map E A f) = w m) (x : X) :
    G'.nextWaypointAt w' σ' (f x) = Meas.map f (G.nextWaypointAt w σ x) := by
  unfold nextWaypointAt linValue
  refine linSolve_map_linear f (Finsupp.lmapDomain K K f) hrank (fun x => ?_) (fun x => ?_) x
  · rw [linConst, linConst]
    simp only [ite_self, zero_add]
    rw [← FinDist.expect_toFinsupp, hmove, Meas.expect_map, ← FinDist.expect_toFinsupp,
      ← Meas.expect_linearMap]
    refine Meas.expect_congr fun m _ => ?_
    rw [hw, map_smul]
    show w m • (if G'.wp (E m.e) (f m.y) then Meas.pure (f m.dst) else 0) = _
    rw [hwp]
    split
    · exact congrArg (w m • ·) (Finsupp.mapDomain_single).symm
    · rw [map_zero]
  · show (G'.linKernel σ' _ (f x)).toFinsupp = Meas.map f (G.linKernel σ _ x).toFinsupp
    simp only [linKernel, FinDist.toFinsupp_map, FinDist.toFinsupp_reweight]
    rw [hmove, meas_reweight_map'', Meas.map_map, Meas.map_map]
    have hflag : ∀ m : Move S X, G'.wp (m.map E A f).e (m.map E A f).y = G.wp m.e m.y :=
      fun m => hwp m.e m.y
    simp only [hw, hflag]
    rfl

end SafeAgents
