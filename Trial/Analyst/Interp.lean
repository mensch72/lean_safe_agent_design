import SafeAgents.Power.RelabelLinear

/-!
# Trial: interpretation maps and exactness (plan task 8.2; `plan.md`, Section 5.10)

An *interpretation map* says what the model of an AI player is about: it sends the states of the
analyst's model ("reality") to the states of the AI player's model, and the event types and the
actions with them (`InterpMap`).  The model is *exact* for the map if the map commutes with the
dynamics.  Two predicates say this: for the open models, draw by draw and landing by landing
(`InterpMap.CommutesOpen`), and for the closed models, for the law of one move under given
policies (`InterpMap.Commutes`); the first gives the second for policies that correspond
(`InterpMap.CommutesOpen.commutes`).

Exactness is the lumping relation that the library has already: `linSolve_lump` in the core and
the lemmas on maps of models (`EventGameForm.moveLaw_toFinsupp_map`, `.gac_map`, `.seqCap_map`,
`.closeWith_map`), which ask for no bijection.  This file adds the bridge only:

* the law of the histories (`InterpMap.Commutes.pathLaw_eq`);
* linear metrics and capabilities (`InterpMap.Commutes.linValue_eq`, `.gac_eq`) without the
  hypothesis that the two rank functions agree, through the core's lumping lemma;
* the list of the capabilities of all goals (`InterpMap.Commutes.capList_eq`), hence every power
  metric that is a function of this list, for example the power count `capCount`
  (`InterpMap.Commutes.capCount_eq`).

A map that commutes keeps the number of moves; a model with coarser steps is related to reality
by the macro models of the plan's Section 5.9 instead.  `K` always names the scalars.
-/

namespace SafeAgents

/-- **an interpretation map**: what the states, the event types and the actions of reality mean
in the model of an AI player.  Data only; nothing is asked of the maps (they need be neither
injective nor surjective: a model may forget parts of reality, such as the minds of the AI
players, and may have states that nothing in reality corresponds to).

* `S`, `S'`: the signature of reality and that of the model
* `X`, `X'`: the states of reality and those of the model

The result is the type of triples of maps. -/
structure InterpMap (S S' : GameSig) (X X' : Type) where
  /-- the state of the model that stands for a state of reality

  * `S`, `S'`, `X`, `X'`: as in `InterpMap`
  * `self`: the interpretation map -/
  st : X → X'
  /-- the event type of the model that stands for an event type of reality

  * `S`, `S'`, `X`, `X'`: as in `InterpMap`
  * `self`: the interpretation map -/
  E : S.E → S'.E
  /-- the action of the model that stands for an action of reality

  * `S`, `S'`, `X`, `X'`: as in `InterpMap`
  * `self`: the interpretation map -/
  A : S.A → S'.A

/-- **the power count of a list of goals**: the sum of the `ζ`-th powers of their capabilities,
`∑_g gac_g(x)^ζ`; the count whose base-2 logarithm is the individual power of the paper's form,
for a natural exponent.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times
* `Γ`: the goal labels
* `[Semiring K]`: the scalars form a semiring
* `G`: the game form
* `w`: the weight of every move (discounting)
* `σ`: the state policy in force for each goal label
* `tgt`: the target set of each goal label
* `cont`: the boundary values at terminal states
* `ζ`: the exponent
* `gs`: the list of goal labels
* `x`: the state

The result is a scalar. -/
noncomputable def EventGameForm.capCount {S : GameSig} {X K D Γ : Type} [Semiring K]
    (G : EventGameForm S X K D) (w : Move S X → K) (σ : Γ → StatePolicy S X K)
    (tgt : Γ → X → Bool) (cont : X → K) (ζ : ℕ) (gs : List Γ) (x : X) : K :=
  (gs.map fun g => G.gac w (σ g) (tgt g) cont x ^ ζ).sum

namespace InterpMap

variable {S S' : GameSig} {X X' K D : Type}

/-- the move of the model that stands for a move of reality (`Move.map`)

* `S`, `S'`, `X`, `X'`: the signatures and the states of reality and of the model
* `φ`: the interpretation map

The result is a function from moves to moves. -/
def move (φ : InterpMap S S' X X') : Move S X → Move S' X' := Move.map φ.E φ.A φ.st

/-- **the interpretation map commutes with the open dynamics**: at the state that stands for `x`
the model draws the image of what reality draws; it lands in the image of where reality lands,
for every event type, state and action; and the terminal flags, the waypoint flags and the
waiting times are carried.  No policy is mentioned.

* `S`, `S'`, `X`, `X'`: the signatures and the states of reality and of the model
* `K`, `D`: the scalars and the laws of waiting times
* `[Semiring K]`: the scalars form a semiring
* `φ`: the interpretation map
* `G`: reality
* `G'`: the model

The result is a proposition, the conjunction of the fields below. -/
structure CommutesOpen [Semiring K] (φ : InterpMap S S' X X') (G : EventGameForm S X K D)
    (G' : EventGameForm S' X' K D) : Prop where
  /-- the draws are carried, up to denotation

  * `S`, `S'`, `X`, `X'`, `K`, `D`, `φ`, `G`, `G'`: as in `CommutesOpen`
  * `x`: the state of reality -/
  pre : ∀ x, (G'.pre (φ.st x)).toFinsupp = Meas.map (Prod.map φ.E φ.st) (G.pre x).toFinsupp
  /-- the landings are carried, up to denotation

  * `S`, `S'`, `X`, `X'`, `K`, `D`, `φ`, `G`, `G'`: as in `CommutesOpen`
  * `e`, `y`, `a`: the event type, the pre-event state and the action, in reality -/
  land : ∀ e y a,
    (G'.land (φ.E e) (φ.st y) (φ.A a)).toFinsupp = Meas.map φ.st (G.land e y a).toFinsupp
  /-- a state and its image are both terminal or both not

  * `S`, `S'`, `X`, `X'`, `K`, `D`, `φ`, `G`, `G'`: as in `CommutesOpen`
  * `x`: the state of reality -/
  term : ∀ x, G'.isTerminal (φ.st x) = G.isTerminal x
  /-- the waypoint flags agree

  * `S`, `S'`, `X`, `X'`, `K`, `D`, `φ`, `G`, `G'`: as in `CommutesOpen`
  * `e`, `y`: the event type and the pre-event state, in reality -/
  wp : ∀ e y, G'.wp (φ.E e) (φ.st y) = G.wp e y
  /-- the waiting times agree

  * `S`, `S'`, `X`, `X'`, `K`, `D`, `φ`, `G`, `G'`: as in `CommutesOpen`
  * `m`: the move of reality -/
  hold : ∀ m, G'.hold (φ.move m) = G.hold m

/-- **the interpretation map commutes with the closed dynamics**: under the two policies, the
law of one move of the model at the state that stands for `x` is the image of the law of one
move of reality at `x`, and the terminal and waypoint flags are carried.

* `S`, `S'`, `X`, `X'`: the signatures and the states of reality and of the model
* `K`, `D`: the scalars and the laws of waiting times
* `[Semiring K]`: the scalars form a semiring
* `φ`: the interpretation map
* `G`, `σ`: reality and the state policy in force in it
* `G'`, `σ'`: the model and the state policy believed in it

The result is a proposition, the conjunction of the fields below. -/
structure Commutes [Semiring K] (φ : InterpMap S S' X X') (G : EventGameForm S X K D)
    (σ : StatePolicy S X K) (G' : EventGameForm S' X' K D) (σ' : StatePolicy S' X' K) : Prop where
  /-- the law of one move is carried, up to denotation

  * `S`, `S'`, `X`, `X'`, `K`, `D`, `φ`, `G`, `σ`, `G'`, `σ'`: as in `Commutes`
  * `x`: the state of reality -/
  law : ∀ x, (G'.moveLaw σ' (φ.st x)).toFinsupp = Meas.map φ.move (G.moveLaw σ x).toFinsupp
  /-- a state and its image are both terminal or both not

  * `S`, `S'`, `X`, `X'`, `K`, `D`, `φ`, `G`, `σ`, `G'`, `σ'`: as in `Commutes`
  * `x`: the state of reality -/
  term : ∀ x, G'.isTerminal (φ.st x) = G.isTerminal x
  /-- the waypoint flags agree

  * `S`, `S'`, `X`, `X'`, `K`, `D`, `φ`, `G`, `σ`, `G'`, `σ'`: as in `Commutes`
  * `e`, `y`: the event type and the pre-event state, in reality -/
  wp : ∀ e y, G'.wp (φ.E e) (φ.st y) = G.wp e y

variable [Semiring K] {φ : InterpMap S S' X X'} {G : EventGameForm S X K D}
  {G' : EventGameForm S' X' K D}

/-- **from the open to the closed dynamics**: if the map commutes with the open dynamics and the
policy believed in the model is the image of the policy in force in reality, the map commutes
with the closed dynamics (the library's `EventGameForm.moveLaw_toFinsupp_map`).

* `[Semiring K]`: `K` is a semiring
* `hσ`: `∀ (e : S.E) (y : X), (σ' (φ.E e) (φ.st y)).toFinsupp = Meas.map φ.A (σ e y).toFinsupp`
* `S`, `S'`, `X`, `X'`, `K`, `D`: the signatures, the states, the scalars, the laws of waiting
  times; `[Semiring K]`: the scalars form a semiring
* `φ`, `G`, `G'`: the interpretation map, reality and the model
* `h`: the map commutes with the open dynamics
* `σ`, `σ'`: the two policies, with `hσ`: at the images, `σ'` denotes the image of `σ`

The result is `φ.Commutes G σ G' σ'`. -/
theorem CommutesOpen.commutes (h : φ.CommutesOpen G G') {σ : StatePolicy S X K}
    {σ' : StatePolicy S' X' K}
    (hσ : ∀ e y, (σ' (φ.E e) (φ.st y)).toFinsupp = Meas.map φ.A (σ e y).toFinsupp) :
    φ.Commutes G σ G' σ' :=
  ⟨G.moveLaw_toFinsupp_map G' φ.E φ.A φ.st h.pre h.land hσ, h.term, h.wp⟩

variable {σ : StatePolicy S X K} {σ' : StatePolicy S' X' K}

/-- **exactness of the path laws**: if the map commutes with the closed dynamics, then at every
state and for every number of moves the law of the histories in the model is the image, move by
move, of the law of the histories in reality.

* `S`, `S'`, `X`, `X'`, `K`, `D`, `[Semiring K]`: as in `Commutes`
* `φ`, `G`, `σ`, `G'`, `σ'`: the interpretation map, reality and the model with their policies
* `h`: the map commutes with the closed dynamics
* `n`: the number of moves after which histories are cut
* `x`: the state of reality

The result is that `G'.pathLaw σ' n (φ.st x)` denotes the image of `G.pathLaw σ n x` under
`List.map φ.move`. -/
theorem Commutes.pathLaw_eq (h : φ.Commutes G σ G' σ') (n : ℕ) (x : X) :
    (G'.pathLaw σ' n (φ.st x)).toFinsupp
      = Meas.map (List.map φ.move) (G.pathLaw σ n x).toFinsupp := by
  have hnil : Meas.map (List.map φ.move) (Meas.pure [] : Meas K (List (Move S X)))
      = Meas.pure [] := Finsupp.mapDomain_single
  induction n generalizing x with
  | zero =>
    show (FinDist.pure [] : FinDist K _).toFinsupp = Meas.map _ (FinDist.pure []).toFinsupp
    rw [FinDist.toFinsupp_pure, FinDist.toFinsupp_pure, hnil]
  | succ n ih =>
    unfold EventGameForm.pathLaw
    rw [h.term x]
    split_ifs with ht
    · rw [FinDist.toFinsupp_pure, FinDist.toFinsupp_pure, hnil]
    · rw [FinDist.toFinsupp_bind, FinDist.toFinsupp_bind, h.law, Meas.map_eq_bind (List.map _),
        Meas.bind_assoc, Meas.bind_eq_expect, Meas.expect_map]
      refine congrArg (Meas.expect _) (funext fun m => ?_)
      rw [← Meas.map_eq_bind, FinDist.toFinsupp_map, FinDist.toFinsupp_map]
      show Meas.map _ (G'.pathLaw σ' n (φ.st m.dst)).toFinsupp = _
      rw [ih, Meas.map_map, Meas.map_map]
      rfl

/-- **exactness of the linear metrics**, through the core's lumping lemma `linSolve_lump`: if
the map commutes with the closed dynamics and the data of the metric agree along it, the metric
read in the model at the state that stands for `x` is the metric of reality at `x`.  In contrast
to `EventGameForm.linValue_map` the ranks need not agree; both models obey their rank law.

* `[AddCommMonoid V]`, `[Module K V]`: the elements of `V` can be added; vectors with scalars
* `hw`, `hcm`, `hκ`, `hcont`: `∀ (m : Move S X), w' (φ.move m) = w m`; `∀ (m : Move S X), cm'
  (φ.move m) = cm m`; `∀ (m : Move S X), κ' (φ.move m) = κ m`; `∀ (x : X), cont' (φ.st x) = cont x`
* `S`, `S'`, `X`, `X'`, `K`, `D`, `[Semiring K]`: as in `Commutes`
* `V`: the values; `[AddCommMonoid V]`, `[Module K V]`: a module over `K`
* `φ`, `G`, `σ`, `G'`, `σ'`: the interpretation map, reality and the model with their policies
* `h`: the map commutes with the closed dynamics
* `hG`, `hG'`: the rank laws of the two models
* `hσ`, `hσ'`: the policies choose from the menus
* `w`, `w'`: the weights of the moves, with `hw`: equal at a move and its image
* `cm`, `cm'`: the values collected at the moves, with `hcm`: equal at a move and its image
* `κ`, `κ'`: the factors of continuation, with `hκ`: equal at a move and its image
* `cont`, `cont'`: the boundary values, with `hcont`: `cont' (φ.st x) = cont x`
* `x`: the state of reality

The result is `G'.linValue w' σ' cm' κ' cont' (φ.st x) = G.linValue w σ cm κ cont x`. -/
theorem Commutes.linValue_eq {V : Type} [AddCommMonoid V] [Module K V]
    (h : φ.Commutes G σ G' σ') (hG : G.RankLaw) (hG' : G'.RankLaw) (hσ : σ.OnMenu G)
    (hσ' : σ'.OnMenu G') {w : Move S X → K} {w' : Move S' X' → K}
    (hw : ∀ m, w' (φ.move m) = w m) {cm : Move S X → V} {cm' : Move S' X' → V}
    (hcm : ∀ m, cm' (φ.move m) = cm m) {κ : Move S X → K} {κ' : Move S' X' → K}
    (hκ : ∀ m, κ' (φ.move m) = κ m) {cont : X → V} {cont' : X' → V}
    (hcont : ∀ x, cont' (φ.st x) = cont x) (x : X) :
    G'.linValue w' σ' cm' κ' cont' (φ.st x) = G.linValue w σ cm κ cont x := by
  have key := linSolve_lump φ.st
    (G.linKernel_rankDecreasing hG σ hσ fun m => w m * κ m).toKern
    (G'.linKernel_rankDecreasing hG' σ' hσ' fun m => w' m * κ' m).toKern
    (G'.linConst σ' (fun m => w' m • cm' m) cont') fun x => ?_
  · have hc : G'.linConst σ' (fun m => w' m • cm' m) cont' ∘ φ.st
        = G.linConst σ (fun m => w m • cm m) cont := by
      funext x
      rw [Function.comp_apply, EventGameForm.linConst, EventGameForm.linConst, h.term, hcont,
        ← FinDist.expect_toFinsupp, h.law, Meas.expect_map, FinDist.expect_toFinsupp]
      simp only [hw, hcm]
    rw [hc] at key
    exact (congrFun key x).symm
  · show Meas.map φ.st (G.linKernel σ (fun m => w m * κ m) x).toFinsupp
      = (G'.linKernel σ' (fun m => w' m * κ' m) (φ.st x)).toFinsupp
    rw [← FinDist.toFinsupp_map]
    simp only [EventGameForm.linKernel, FinDist.toFinsupp, FinDist.expect_map,
      FinDist.expect_reweight]
    rw [← FinDist.expect_toFinsupp (G'.moveLaw σ' (φ.st x)), h.law, Meas.expect_map,
      FinDist.expect_toFinsupp]
    simp only [hw, hκ]
    rfl

/-- **exactness of the capabilities**: if the map commutes with the closed dynamics, the
capability of a goal read in the model at the state that stands for `x` is the capability of
reality at `x`, for the goal and the boundary values pulled back along the map.

* `hw`: `∀ (m : Move S X), w' (φ.move m) = w m`
* `S`, `S'`, `X`, `X'`, `K`, `D`, `[Semiring K]`: as in `Commutes`
* `φ`, `G`, `σ`, `G'`, `σ'`: the interpretation map, reality and the model with their policies
* `h`: the map commutes with the closed dynamics
* `hG`, `hG'`: the rank laws of the two models
* `hσ`, `hσ'`: the policies choose from the menus
* `w`, `w'`: the weights of the moves, with `hw`: equal at a move and its image
* `g`: the goal, a set of states of the model
* `cont`: the boundary values, at the states of the model
* `x`: the state of reality

The result is
`G'.gac w' σ' g cont (φ.st x) = G.gac w σ (g ∘ φ.st) (cont ∘ φ.st) x`. -/
theorem Commutes.gac_eq (h : φ.Commutes G σ G' σ') (hG : G.RankLaw) (hG' : G'.RankLaw)
    (hσ : σ.OnMenu G) (hσ' : σ'.OnMenu G') {w : Move S X → K} {w' : Move S' X' → K}
    (hw : ∀ m, w' (φ.move m) = w m) (g : X' → Bool) (cont : X' → K) (x : X) :
    G'.gac w' σ' g cont (φ.st x) = G.gac w σ (g ∘ φ.st) (cont ∘ φ.st) x := by
  have hhit : ∀ m, G'.hit g (φ.move m) = G.hit (g ∘ φ.st) m :=
    G.hit_map G' φ.E φ.A φ.st h.wp fun _ => rfl
  unfold EventGameForm.gac EventGameForm.gacBelow
  rw [h.linValue_eq hG hG' hσ hσ' hw (fun m => by rw [hhit]) (fun m => by rw [hhit])
    (cont := cont ∘ φ.st) fun _ => rfl]
  rfl

section Goals

variable {Γ : Type} {τ : Γ → StatePolicy S X K} {τ' : Γ → StatePolicy S' X' K}

/-- **exactness of the capability profile**: if the map commutes with the closed dynamics for the
policies of every goal, the list of the capabilities of the goals, read in the model, is the list
in reality.  So every metric that is a function of this list agrees.

* `hw`: `∀ (m : Move S X), w' (φ.move m) = w m`
* `S`, `S'`, `X`, `X'`, `K`, `D`, `[Semiring K]`: as in `Commutes`
* `Γ`: the goal labels (the common vocabulary of the modellers)
* `φ`, `G`, `G'`: the interpretation map, reality and the model
* `τ`, `τ'`: the policy in force for each goal label, in reality and in the model
* `h`: for every goal label the map commutes with the closed dynamics
* `hG`, `hG'`: the rank laws of the two models
* `hτ`, `hτ'`: the policies choose from the menus
* `w`, `w'`: the weights of the moves, with `hw`: equal at a move and its image
* `tgt`: the target set of each goal label, in the model
* `cont`: the boundary values, at the states of the model
* `gs`: the list of goal labels
* `x`: the state of reality

The result is an equation between the two lists of capabilities. -/
theorem Commutes.capList_eq (h : ∀ g, φ.Commutes G (τ g) G' (τ' g)) (hG : G.RankLaw)
    (hG' : G'.RankLaw) (hτ : ∀ g, (τ g).OnMenu G) (hτ' : ∀ g, (τ' g).OnMenu G')
    {w : Move S X → K} {w' : Move S' X' → K} (hw : ∀ m, w' (φ.move m) = w m)
    (tgt : Γ → X' → Bool) (cont : X' → K) (gs : List Γ) (x : X) :
    (gs.map fun g => G'.gac w' (τ' g) (tgt g) cont (φ.st x))
      = gs.map fun g => G.gac w (τ g) (tgt g ∘ φ.st) (cont ∘ φ.st) x :=
  List.map_congr_left fun g _ => (h g).gac_eq hG hG' (hτ g) (hτ' g) hw _ _ x

/-- **exactness of the power count** (`EventGameForm.capCount`): a function of the capability
profile, so equal in the model and in reality if the map commutes with the closed dynamics for
the policies of every goal.

* `hw`: `∀ (m : Move S X), w' (φ.move m) = w m`
* `S`, `S'`, `X`, `X'`, `K`, `D`, `[Semiring K]`: as in `Commutes`
* `Γ`: the goal labels
* `φ`, `G`, `G'`: the interpretation map, reality and the model
* `τ`, `τ'`: the policy in force for each goal label, in reality and in the model
* `h`: for every goal label the map commutes with the closed dynamics
* `hG`, `hG'`: the rank laws of the two models
* `hτ`, `hτ'`: the policies choose from the menus
* `w`, `w'`: the weights of the moves, with `hw`: equal at a move and its image
* `tgt`: the target set of each goal label, in the model
* `cont`: the boundary values, at the states of the model
* `ζ`: the exponent of the count
* `gs`: the list of goal labels
* `x`: the state of reality

The result is an equation between the two counts. -/
theorem Commutes.capCount_eq (h : ∀ g, φ.Commutes G (τ g) G' (τ' g)) (hG : G.RankLaw)
    (hG' : G'.RankLaw) (hτ : ∀ g, (τ g).OnMenu G) (hτ' : ∀ g, (τ' g).OnMenu G')
    {w : Move S X → K} {w' : Move S' X' → K} (hw : ∀ m, w' (φ.move m) = w m)
    (tgt : Γ → X' → Bool) (cont : X' → K) (ζ : ℕ) (gs : List Γ) (x : X) :
    G'.capCount w' τ' tgt cont ζ gs (φ.st x)
      = G.capCount w τ (fun g => tgt g ∘ φ.st) (cont ∘ φ.st) ζ gs x := by
  have := congrArg (fun l => (l.map (· ^ ζ)).sum)
    (Commutes.capList_eq h hG hG' hτ hτ' hw tgt cont gs x)
  simpa only [EventGameForm.capCount, List.map_map, Function.comp_def] using this

end Goals

end InterpMap

end SafeAgents
