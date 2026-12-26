import SafeAgents.Power.Metrics

/-!
# Linear metrics along maps of models (plan task 3.3)

The technical layer under the invariance of the metrics under relabelling.  Nothing here asks
the maps to be bijections: a map of event types `E`, of actions `A` and of states `f` that
carries the laws of one model to those of another, up to denotation, carries every linear metric
(a relabelling is the case of bijections; a lumping, such as the projection of the copy by round
count, is another).

* The linear core: `linSolve` along a map that carries constants, kernels and ranks
  (`linSolve_map`); no rank law is asked, because the ranks agree.
* The image of a move (`Move.map`) and the law of one move (`moveLaw_toFinsupp_map`).
* The linear metrics of the core (`linValue_map`) and GAC (`gacBelow_map`, `gac_map`).

The hypotheses are stated as equations, so that the relations between models that use them
(for example a relabelling) can be reviewed apart from these proofs.
-/

namespace SafeAgents

/-! ### The linear core along a map of systems -/

section Core

variable {X X' K V : Type} [Semiring K] [AddCommMonoid V] [Module K V]

/-- the iterates of two linear systems agree along a map that carries one system to the other

* `hc`, `hk`: `∀ (x : X), c' (f x) = c x`; `∀ (x : X), k' (f x) = Meas.map f (k x)`
* `X`, `X'`: the states of the two systems
* `K`, `V`: the scalars and the values (a module over `K`)
* `[Semiring K]`, `[AddCommMonoid V]`, `[Module K V]`: `V` is a module over the semiring `K`
* `f`: the map of states
* `c`, `c'`: the constants, with `hc`: `c' (f x) = c x`
* `k`, `k'`: the kernels, with `hk`: the kernel at `f x` is the image under `f` of the kernel at
  `x`
* `n`: the fuel
* `x`: the state

The result is the equation
`rankRec (linStep c' k') 0 n (f x) = rankRec (linStep c k) 0 n x`. -/
theorem rankRec_linStep_map (f : X → X') {c : X → V} {c' : X' → V} (hc : ∀ x, c' (f x) = c x)
    {k : Kern K X X} {k' : Kern K X' X'} (hk : ∀ x, k' (f x) = Meas.map f (k x)) (n : ℕ)
    (x : X) : rankRec (linStep c' k') 0 n (f x) = rankRec (linStep c k) 0 n x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    show linStep c' k' (f x) (rankRec (linStep c' k') 0 n)
      = linStep c k x (rankRec (linStep c k) 0 n)
    rw [linStep, linStep, hc, hk, Meas.expect_map]
    congr 1
    exact congrArg (Meas.expect (k x)) (funext ih)

/-- **the solution of a linear system along a map of systems**: if a map of states carries the
ranks, the constants and the kernels of one system to those of another, the solutions agree
along it.  No rank law is asked.

* `hrank`, `hc`, `hk`: `∀ (x : X), rank' (f x) = rank x`; `∀ (x : X), c' (f x) = c x`; `∀ (x : X),
  k' (f x) = Meas.map f (k x)`
* `X`, `X'`: the states of the two systems
* `K`, `V`: the scalars and the values (a module over `K`)
* `[Semiring K]`, `[AddCommMonoid V]`, `[Module K V]`: `V` is a module over the semiring `K`
* `f`: the map of states
* `rank`, `rank'`: the ranks, with `hrank`: `rank' (f x) = rank x`
* `c`, `c'`: the constants, with `hc`: `c' (f x) = c x`
* `k`, `k'`: the kernels, with `hk`: the kernel at `f x` is the image under `f` of the kernel at
  `x`
* `x`: the state

The result is `linSolve rank' c' k' (f x) = linSolve rank c k x`. -/
theorem linSolve_map (f : X → X') {rank : X → ℕ} {rank' : X' → ℕ}
    (hrank : ∀ x, rank' (f x) = rank x) {c : X → V} {c' : X' → V} (hc : ∀ x, c' (f x) = c x)
    {k : Kern K X X} {k' : Kern K X' X'} (hk : ∀ x, k' (f x) = Meas.map f (k x)) (x : X) :
    linSolve rank' c' k' (f x) = linSolve rank c k x := by
  unfold linSolve rankFix
  rw [hrank]
  exact rankRec_linStep_map f hc hk _ x

/-- composition after an image: `(p_* d) >>= k = d >>= (k ∘ p)`

* `K`: the scalars
* `[Semiring K]`: the scalars form a semiring
* `α`, `β`, `γ`: the old points, the new points and the outcomes of the kernel
* `p`: the map of points
* `d`: the measure
* `k`: the kernel on the new points

The result is `Meas.bind (Meas.map p d) k = Meas.bind d fun a => k (p a)`. -/
private theorem meas_bind_map {α β γ : Type} (p : α → β) (d : Meas K α)
    (k : β → Meas K γ) : Meas.bind (Meas.map p d) k = Meas.bind d fun a => k (p a) :=
  Meas.expect_map p d k

/-- the image of a composition: `g_* (d >>= k) = d >>= (g_* ∘ k)`

* `K`: the scalars
* `[Semiring K]`: the scalars form a semiring
* `α`, `β`, `γ`: the points of the measure, the outcomes of the kernel and the new points
* `g`: the map of points
* `d`: the measure
* `k`: the kernel

The result is `Meas.map g (Meas.bind d k) = Meas.bind d fun a => Meas.map g (k a)`. -/
private theorem meas_map_bind {α β γ : Type} (g : β → γ) (d : Meas K α)
    (k : α → Meas K β) :
    Meas.map g (Meas.bind d k) = Meas.bind d fun a => Meas.map g (k a) := by
  simp only [Meas.map_eq_bind, Meas.bind_assoc]

/-- a density on the new points, after an image: `g · (p_* d) = p_* ((g ∘ p) · d)`

* `K`: the scalars
* `[Semiring K]`: the scalars form a semiring
* `α`, `β`: the old and the new points
* `p`: the map of points
* `g`: the density on the new points
* `d`: the measure

The result is
`Meas.reweight g (Meas.map p d) = Meas.map p (Meas.reweight (fun a => g (p a)) d)`. -/
private theorem meas_reweight_map {α β : Type} (p : α → β) (g : β → K) (d : Meas K α) :
    Meas.reweight g (Meas.map p d) = Meas.map p (Meas.reweight (fun a => g (p a)) d) := by
  unfold Meas.reweight
  rw [meas_bind_map, meas_map_bind]
  congr 1
  funext a
  exact (Finsupp.mapDomain_single).symm

end Core

/-! ### The image of a move -/

/-- **the image of a move** under a map of event types, of actions and of states: every
component is mapped.

* `S`, `S'`: the two signatures
* `X`, `X'`: the two types of states
* `E`: the map of event types
* `A`: the map of actions
* `f`: the map of states
* `m`: the move

The result is the move `⟨f m.src, E m.e, f m.y, A m.a, f m.dst⟩` of the second model. -/
def Move.map {S S' : GameSig} {X X' : Type} (E : S.E → S'.E) (A : S.A → S'.A) (f : X → X')
    (m : Move S X) : Move S' X' := ⟨f m.src, E m.e, f m.y, A m.a, f m.dst⟩

namespace EventGameForm

variable {S S' : GameSig} {X X' K D : Type}

/-! ### The law of one move -/

/-- **the law of one move along maps**: if the draws, the landings and the state policy of a
second model are, up to denotation, the images of those of the first, so is the law of one move.

* `S`, `S'`, `X`, `X'`: the signatures and the states of the two models
* `K`, `D`: the scalars and the laws of waiting times
* `[Semiring K]`: the scalars form a semiring
* `G`, `G'`: the two game forms
* `E`, `A`, `f`: the maps of event types, of actions and of states
* `σ`, `σ'`: the two state policies
* `hpre`: the draws at `f x` denote the image of the draws at `x`
* `hland`: the landing law at the images denotes the image of the landing law
* `hσ`: the policy at the images denotes the image of the policy
* `x`: the state

The result is: `G'.moveLaw σ' (f x)` denotes the image of `G.moveLaw σ x` under
`Move.map E A f`. -/
theorem moveLaw_toFinsupp_map [Semiring K] (G : EventGameForm S X K D)
    (G' : EventGameForm S' X' K D) (E : S.E → S'.E) (A : S.A → S'.A) (f : X → X')
    {σ : StatePolicy S X K} {σ' : StatePolicy S' X' K}
    (hpre : ∀ x, (G'.pre (f x)).toFinsupp = Meas.map (Prod.map E f) (G.pre x).toFinsupp)
    (hland : ∀ e y a,
      (G'.land (E e) (f y) (A a)).toFinsupp = Meas.map f (G.land e y a).toFinsupp)
    (hσ : ∀ e y, (σ' (E e) (f y)).toFinsupp = Meas.map A (σ e y).toFinsupp) (x : X) :
    (G'.moveLaw σ' (f x)).toFinsupp = Meas.map (Move.map E A f) (G.moveLaw σ x).toFinsupp := by
  simp only [moveLaw, FinDist.toFinsupp_bind, FinDist.toFinsupp_map]
  rw [hpre, meas_bind_map, meas_map_bind]
  refine congrArg (Meas.bind _) (funext fun p => ?_)
  simp only [Prod.map_fst, Prod.map_snd]
  rw [hσ, meas_bind_map, meas_map_bind]
  refine congrArg (Meas.bind _) (funext fun a => ?_)
  rw [hland, Meas.map_map, Meas.map_map]
  rfl

/-! ### The linear metrics of the core -/

/-- **a linear metric along maps**: if the law of one move, the terminal flags and the ranks of
a second model are carried from the first along the maps, and the data of the metric agree along
them, the two metrics agree along the map of states.

* `hw`, `hcm`, `hκ`, `hcont`: `∀ (m : Move S X), w' (Move.map E A f m) = w m`; `∀ (m : Move S X),
  cm' (Move.map E A f m) = cm m`; `∀ (m : Move S X), κ' (Move.map E A f m) = κ m`; `∀ (x : X), cont'
  (f x) = cont x`
* `S`, `S'`, `X`, `X'`: the signatures and the states of the two models
* `K`, `D`, `V`: the scalars, the laws of waiting times and the values (a module over `K`)
* `[Semiring K]`, `[AddCommMonoid V]`, `[Module K V]`: `V` is a module over the semiring `K`
* `G`, `G'`: the two game forms
* `E`, `A`, `f`: the maps of event types, of actions and of states
* `σ`, `σ'`: the two state policies
* `hmove`: the law of one move at `f x` denotes the image of the law at `x`
  (`moveLaw_toFinsupp_map`)
* `hterm`: `f x` is terminal iff `x` is
* `hrank`: the rank of `f x` is the rank of `x`
* `w`, `w'`: the weights of the moves, with `hw`: equal at a move and its image
* `cm`, `cm'`: the values collected at the moves, with `hcm`: equal at a move and its image
* `κ`, `κ'`: the factors of continuation, with `hκ`: equal at a move and its image
* `cont`, `cont'`: the boundary values, with `hcont`: `cont' (f x) = cont x`
* `x`: the state

The result is `G'.linValue w' σ' cm' κ' cont' (f x) = G.linValue w σ cm κ cont x`. -/
theorem linValue_map {V : Type} [Semiring K] [AddCommMonoid V] [Module K V]
    (G : EventGameForm S X K D) (G' : EventGameForm S' X' K D) (E : S.E → S'.E)
    (A : S.A → S'.A) (f : X → X') {σ : StatePolicy S X K} {σ' : StatePolicy S' X' K}
    (hmove : ∀ x,
      (G'.moveLaw σ' (f x)).toFinsupp = Meas.map (Move.map E A f) (G.moveLaw σ x).toFinsupp)
    (hterm : ∀ x, G'.isTerminal (f x) = G.isTerminal x)
    (hrank : ∀ x, G'.rank (f x) = G.rank x)
    {w : Move S X → K} {w' : Move S' X' → K} (hw : ∀ m, w' (m.map E A f) = w m)
    {cm : Move S X → V} {cm' : Move S' X' → V} (hcm : ∀ m, cm' (m.map E A f) = cm m)
    {κ : Move S X → K} {κ' : Move S' X' → K} (hκ : ∀ m, κ' (m.map E A f) = κ m)
    {cont : X → V} {cont' : X' → V} (hcont : ∀ x, cont' (f x) = cont x) (x : X) :
    G'.linValue w' σ' cm' κ' cont' (f x) = G.linValue w σ cm κ cont x := by
  unfold linValue
  refine linSolve_map f hrank (fun x => ?_) (fun x => ?_) x
  · rw [linConst, linConst, hterm, hcont, ← FinDist.expect_toFinsupp, hmove, Meas.expect_map,
      FinDist.expect_toFinsupp]
    simp only [hw, hcm]
  · show (G'.linKernel σ' (fun m => w' m * κ' m) (f x)).toFinsupp
      = Meas.map f (G.linKernel σ (fun m => w m * κ m) x).toFinsupp
    simp only [linKernel, FinDist.toFinsupp_map, FinDist.toFinsupp_reweight]
    rw [hmove, meas_reweight_map, Meas.map_map, Meas.map_map]
    simp only [hw, hκ]
    rfl

/-! ### GAC -/

/-- a move of the second model hits the goal iff the move it is the image of does

* `hg`: `∀ (x : X), g' (f x) = g x`
* `S`, `S'`, `X`, `X'`: the signatures and the states of the two models
* `K`, `D`: the scalars and the laws of waiting times
* `G`, `G'`: the two game forms
* `E`, `A`, `f`: the maps of event types, of actions and of states
* `hwp`: the waypoint flags agree along the maps
* `g`, `g'`: the two goals, with `hg`: `g' (f x) = g x`
* `m`: the move

The result is `G'.hit g' (m.map E A f) = G.hit g m`. -/
theorem hit_map (G : EventGameForm S X K D) (G' : EventGameForm S' X' K D) (E : S.E → S'.E)
    (A : S.A → S'.A) (f : X → X') (hwp : ∀ e y, G'.wp (E e) (f y) = G.wp e y)
    {g : X → Bool} {g' : X' → Bool} (hg : ∀ x, g' (f x) = g x) (m : Move S X) :
    G'.hit g' (m.map E A f) = G.hit g m := by
  show (G'.wp (E m.e) (f m.y) && g' (f m.dst)) = (G.wp m.e m.y && g m.dst)
  rw [hwp, hg]

/-- **GAC below the goal along maps**: under the hypotheses of `linValue_map`, with waypoint
flags and goals that agree along the maps.

* `hw`, `hg`, `hcont`: `∀ (m : Move S X), w' (Move.map E A f m) = w m`; `∀ (x : X), g' (f x) = g x`;
  `∀ (x : X), cont' (f x) = cont x`
* `S`, `S'`, `X`, `X'`: the signatures and the states of the two models
* `K`, `D`: the scalars and the laws of waiting times
* `[Semiring K]`: the scalars form a semiring
* `G`, `G'`: the two game forms
* `E`, `A`, `f`: the maps of event types, of actions and of states
* `σ`, `σ'`: the two state policies
* `hmove`: the law of one move at `f x` denotes the image of the law at `x`
* `hterm`: `f x` is terminal iff `x` is
* `hrank`: the rank of `f x` is the rank of `x`
* `hwp`: the waypoint flags agree along the maps
* `w`, `w'`: the weights of the moves, with `hw`: equal at a move and its image
* `g`, `g'`: the two goals, with `hg`: `g' (f x) = g x`
* `cont`, `cont'`: the boundary values, with `hcont`: `cont' (f x) = cont x`
* `x`: the state

The result is `G'.gacBelow w' σ' g' cont' (f x) = G.gacBelow w σ g cont x`. -/
theorem gacBelow_map [Semiring K] (G : EventGameForm S X K D) (G' : EventGameForm S' X' K D)
    (E : S.E → S'.E) (A : S.A → S'.A) (f : X → X') {σ : StatePolicy S X K}
    {σ' : StatePolicy S' X' K}
    (hmove : ∀ x,
      (G'.moveLaw σ' (f x)).toFinsupp = Meas.map (Move.map E A f) (G.moveLaw σ x).toFinsupp)
    (hterm : ∀ x, G'.isTerminal (f x) = G.isTerminal x)
    (hrank : ∀ x, G'.rank (f x) = G.rank x) (hwp : ∀ e y, G'.wp (E e) (f y) = G.wp e y)
    {w : Move S X → K} {w' : Move S' X' → K} (hw : ∀ m, w' (m.map E A f) = w m)
    {g : X → Bool} {g' : X' → Bool} (hg : ∀ x, g' (f x) = g x)
    {cont : X → K} {cont' : X' → K} (hcont : ∀ x, cont' (f x) = cont x) (x : X) :
    G'.gacBelow w' σ' g' cont' (f x) = G.gacBelow w σ g cont x := by
  unfold gacBelow
  exact linValue_map G G' E A f hmove hterm hrank hw
    (fun m => by rw [hit_map G G' E A f hwp hg])
    (fun m => by rw [hit_map G G' E A f hwp hg]) hcont x

/-- **GAC along maps**: if the law of one move, the terminal flags, the ranks and the waypoint
flags of a second model are carried from the first along maps of event types, actions and
states, and the weights, the goals and the boundary values agree along them, the two
goal-attainment capabilities agree along the map of states.

* `hw`, `hg`, `hcont`: `∀ (m : Move S X), w' (Move.map E A f m) = w m`; `∀ (x : X), g' (f x) = g x`;
  `∀ (x : X), cont' (f x) = cont x`
* `S`, `S'`, `X`, `X'`: the signatures and the states of the two models
* `K`, `D`: the scalars and the laws of waiting times
* `[Semiring K]`: the scalars form a semiring
* `G`, `G'`: the two game forms
* `E`, `A`, `f`: the maps of event types, of actions and of states
* `σ`, `σ'`: the two state policies
* `hmove`: the law of one move at `f x` denotes the image of the law at `x`
* `hterm`: `f x` is terminal iff `x` is
* `hrank`: the rank of `f x` is the rank of `x`
* `hwp`: the waypoint flags agree along the maps
* `w`, `w'`: the weights of the moves, with `hw`: equal at a move and its image
* `g`, `g'`: the two goals, with `hg`: `g' (f x) = g x`
* `cont`, `cont'`: the boundary values, with `hcont`: `cont' (f x) = cont x`
* `x`: the state

The result is `G'.gac w' σ' g' cont' (f x) = G.gac w σ g cont x`. -/
theorem gac_map [Semiring K] (G : EventGameForm S X K D) (G' : EventGameForm S' X' K D)
    (E : S.E → S'.E) (A : S.A → S'.A) (f : X → X') {σ : StatePolicy S X K}
    {σ' : StatePolicy S' X' K}
    (hmove : ∀ x,
      (G'.moveLaw σ' (f x)).toFinsupp = Meas.map (Move.map E A f) (G.moveLaw σ x).toFinsupp)
    (hterm : ∀ x, G'.isTerminal (f x) = G.isTerminal x)
    (hrank : ∀ x, G'.rank (f x) = G.rank x) (hwp : ∀ e y, G'.wp (E e) (f y) = G.wp e y)
    {w : Move S X → K} {w' : Move S' X' → K} (hw : ∀ m, w' (m.map E A f) = w m)
    {g : X → Bool} {g' : X' → Bool} (hg : ∀ x, g' (f x) = g x)
    {cont : X → K} {cont' : X' → K} (hcont : ∀ x, cont' (f x) = cont x) (x : X) :
    G'.gac w' σ' g' cont' (f x) = G.gac w σ g cont x := by
  unfold gac
  rw [hg, gacBelow_map G G' E A f hmove hterm hrank hwp hw hg hcont]

end EventGameForm

end SafeAgents
