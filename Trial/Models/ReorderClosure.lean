import Trial.Models.ReorderSwap

/-!
# Trial: the reordering of hidden sub-moves as a relation (plan task 4.4; ruling 107)

A reordering is a finite chain of swaps: `PlayedForm.IsReordering W` is the reflexive-transitive
closure of `PlayedForm.SwapStep W`, a relation between models in play (`PlayedForm`: a game form
with a state policy and a weight of moves).  `W` is the set of the states from which the two models
are compared, for example the start state alone; each swap step may choose its own set of common
states around `W`.

* The relation is an equivalence (`PlayedForm.isReordering_equivalence`).
* Along it the next-waypoint kernel, the law of the `n`-th waypoint, the joint law of the first `n`
  waypoints and every linear metric that reads the model at its waypoints only are the same at the
  states of `W` (`PlayedForm.IsReordering.nextWaypointAt_eq`, `.waypointChain_eq`,
  `.waypointPath_eq`, `.waypointValue_eq`).
* The policies correspond explicitly, by the joint law of the two actions of a swapped pair.  For
  profiles, `IsHiddenSwapAt.lift` derives this from the profiles at the information states; for one
  profile played in both models it follows from the equality of the information states of each mover
  before and after the other's hidden sub-move.  `PlayedForm.IsModelReordering` is the relation
  between models for which this holds for every profile.

The relation is made for the invariance theorems and is wider than its name: two models that differ
outside the common states, or whose weighted laws of one move agree although policy and weight
differ, are related too.  It always refers to the given weights of moves.

The intermediate models of a chain are models on the same states `X`, so `X` must have room for
their middle states.  No invariance is claimed for responsibility (plan 4.4; ruling 53).
-/

namespace SafeAgents

variable {S : GameSig} {X K V : Type}

namespace EventGameForm

/-! ### Swaps can be undone; swaps under profiles -/

section Symm

variable [CommSemiring K] {G G' : EventGameForm S X K} {σ σ' : StatePolicy S X K}
  {w w' : Move S X → K}

/-- a swap can be undone

* `S`, `X`, `K`: the signature, the states and the scalars
* `[CommSemiring K]`: weights commute
* `G`, `G'`, `σ`, `σ'`, `w`, `w'`: the two models with their policies and weights
* `z`, `e₁`, `e₂`, `ρ₂`, `ρ₁`, `last`: the state where the pair starts, the event types, the
  conditional laws of the second actions and the flag
* `h`: the swap relation

The result is the swap relation from `G'` to `G`, with the event types exchanged. -/
theorem IsHiddenSwapAt.symm {z : X} {e₁ e₂ : S.E} {ρ₂ ρ₁ : S.A → FinDist K S.A} {last : Bool}
    (h : IsHiddenSwapAt G G' σ σ' w w' z e₁ e₂ ρ₂ ρ₁ last) :
    IsHiddenSwapAt G' G σ' σ w' w z e₂ e₁ ρ₁ ρ₂ last where
  fst := h.snd
  snd := h.fst
  pol := by
    rw [FinDist.toFinsupp_map, h.pol, FinDist.toFinsupp_map, Meas.map_map, Prod.swap_swap_eq]
    exact Finsupp.mapDomain_id.symm
  law a₂ ha₂ a₁ ha₁ := (h.law a₁ ha₁ a₂ ha₂).symm

/-- taking the same step is symmetric

* `S`, `X`, `K`: the signature, the states and the scalars
* `[CommSemiring K]`: weights commute
* `G`, `G'`, `σ`, `σ'`, `w`, `w'`: the two models with their policies and weights
* `x`: the state
* `h`: the two models take the same step at `x`

The result is the same with the models exchanged. -/
theorem IsSameStepAt.symm {x : X} (h : IsSameStepAt G G' σ σ' w w' x) :
    IsSameStepAt G' G σ' σ w' w x where
  term := h.term.symm
  law := h.law.symm
  wp := fun m hm => (h.wp m (h.law ▸ hm)).symm

/-- differing by swaps on a set of common states is symmetric

* `S`, `X`, `K`: the signature, the states and the scalars
* `[CommSemiring K]`: weights commute
* `C`: the set of common states
* `G`, `G'`, `σ`, `σ'`, `w`, `w'`: the two models with their policies and weights
* `hσ`, `hσ'`: the policies charge only actions of the menus
* `h`: the models differ by swaps on `C`

The result is the same with the models exchanged. -/
theorem IsSwapOn.symm {C : X → Prop} (hσ : σ.OnMenu G) (hσ' : σ'.OnMenu G')
    (h : IsSwapOn C G G' σ σ' w w') : IsSwapOn C G' G σ' σ w' w := by
  intro x hx
  rcases h x hx with ⟨hs, hland⟩ | ⟨e₁, e₂, ρ₂, ρ₁, last, hd, hland⟩
  · exact Or.inl ⟨hs.symm, fun m hm => hland m (hs.law ▸ hm)⟩
  · refine Or.inr ⟨e₂, e₁, ρ₁, ρ₂, last, hd.symm, fun p hp x' hx' => ?_⟩
    have hp' := hd.symm.swap_mem hp
    have ha₁ : (σ e₁ x).Charges p.2 := (charges_of_jointLaw hp').1
    refine hland p.swap hp' x' ?_
    change x' ∈ (G.pairLaw w x e₁ e₂ p.2 p.1).toFinsupp.support
    rw [hd.law _ (hσ _ _ _ ha₁) _ (hσ' _ _ _ (charges_of_jointLaw hp).1)]
    exact hx'

/-- a model differs from itself by no swap at all

* `S`, `X`, `K`: the signature, the states and the scalars
* `[CommSemiring K]`: weights commute
* `G`, `σ`, `w`: the model with its policy and weight

The result is the relation of the model with itself on all states. -/
theorem IsSwapOn.refl (G : EventGameForm S X K) (σ : StatePolicy S X K) (w : Move S X → K) :
    IsSwapOn (fun _ => True) G G σ σ w w :=
  fun _ _ => Or.inl ⟨⟨rfl, rfl, fun _ _ => rfl⟩, fun _ _ => trivial⟩

/-- **a swap under corresponding profiles**: the clauses on the policies follow from the profiles
at the information states.  If `π' = π`, the two hypotheses follow from the equality of the
information states: `e₁`'s owner has in `G'`, wherever the hidden sub-move `e₂` leads, the
information state that it has in `G` at `z`, and `e₂`'s owner has in `G`, wherever the hidden
sub-move `e₁` leads, the one that it has in `G'` at `z`.  The two movers then act independently.

* `S`, `X`, `K`: the signature, the states and the scalars
* `[CommSemiring K]`: weights commute
* `G`, `G'`, `σ`, `σ'`, `w`, `w'`: the two models with some policies and their weights
* `z`, `e₁`, `e₂`, `ρ₂`, `ρ₁`, `last`: the state where the pair starts, the event types, the
  conditional laws of the second actions under `σ`, `σ'` and the flag
* `h`: the swap relation for the policies `σ`, `σ'` (its clauses on the moves do not read them)
* `π`, `π'`: the profiles played in `G` and in `G'`
* `h₁`: the law of `e₁`'s owner is the same in both models
* `h₂`: the law of `e₂`'s owner is the same in both models

The result is the swap relation for the state policies of the two profiles. -/
theorem IsHiddenSwapAt.lift {z : X} {e₁ e₂ : S.E} {ρ₂ ρ₁ : S.A → FinDist K S.A} {last : Bool}
    (h : IsHiddenSwapAt G G' σ σ' w w' z e₁ e₂ ρ₂ ρ₁ last) (π π' : Profile S K)
    (h₁ : ∀ a₂ ∈ G'.menuAt e₂ z, ∀ y, (G'.land e₂ z a₂).Charges y →
      π' e₁ (G'.infoAt e₁ y) = π e₁ (G.infoAt e₁ z))
    (h₂ : ∀ a₁ ∈ G.menuAt e₁ z, ∀ y, (G.land e₁ z a₁).Charges y →
      π e₂ (G.infoAt e₂ y) = π' e₂ (G'.infoAt e₂ z)) :
    IsHiddenSwapAt G G' (G.lift π) (G'.lift π') w w' z e₁ e₂ (fun _ => G'.lift π' e₂ z)
      (fun _ => G.lift π e₁ z) last where
  fst := { h.fst with pol₂ := h₂ }
  snd := { h.snd with pol₂ := h₁ }
  pol := jointLaw_const _ _
  law := h.law

end Symm

end EventGameForm

/-! ### Reorderings -/

/-- **a model in play**: a game form with the state policy that is played and the weight of moves
(for example a discount factor).  Reorderings relate models in play, so that the correspondence of
the policies is part of the relation.

* `S`: the signature
* `X`: the states
* `K`: the scalars

The result is a type of records. -/
structure PlayedForm (S : GameSig) (X K : Type) where
  /-- the event game form -/
  form : EventGameForm S X K
  /-- the state policy that is played -/
  policy : StatePolicy S X K
  /-- the weight of each move -/
  weight : Move S X → K

namespace PlayedForm

section Zero

variable [Zero K]

/-- a model in play is valid: every move lowers the rank, and the policy charges only actions of
the menus

* `S`, `X`, `K`: the signature, the states and the scalars
* `[Zero K]`: the weight 0
* `A`: the model in play

The result is the conjunction of the two laws. -/
def Valid (A : PlayedForm S X K) : Prop := A.form.RankLaw ∧ A.policy.OnMenu A.form

end Zero

variable [CommSemiring K]

/-- **one step of a reordering**: two valid models in play that differ by swaps of adjacent hidden
sub-moves (`IsSwapOn`) on some set of common states that contains `W`

* `S`, `X`, `K`: the signature, the states and the scalars
* `[CommSemiring K]`: weights commute
* `W`: the states from which the models are compared
* `A`, `B`: the two models in play

The result is the proposition that such a set of common states exists. -/
def SwapStep (W : X → Prop) (A B : PlayedForm S X K) : Prop :=
  A.Valid ∧ B.Valid ∧ ∃ C : X → Prop, (∀ x, W x → C x) ∧
    EventGameForm.IsSwapOn C A.form B.form A.policy B.policy A.weight B.weight

/-- **`B` is a reordering of the hidden sub-moves of `A`** (ruling 107: a relation, not a
function): a finite chain of swap steps leads from `A` to `B`.  Models that differ only at states
outside the common states are related too

* `S`, `X`, `K`: the signature, the states and the scalars
* `[CommSemiring K]`: weights commute
* `W`: the states from which the models are compared, for example the start state alone
* `A`, `B`: the two models in play

The result is the reflexive-transitive closure of `SwapStep W`, at `A` and `B`. -/
def IsReordering (W : X → Prop) (A B : PlayedForm S X K) : Prop :=
  Relation.ReflTransGen (SwapStep W) A B

variable {W : X → Prop} {A B : PlayedForm S X K}

/-- a step of a reordering can be undone

* `S`, `X`, `K`: the signature, the states and the scalars
* `[CommSemiring K]`: weights commute
* `W`: the states from which the models are compared
* `A`, `B`: the two models in play
* `h`: a step from `A` to `B`

The result is a step from `B` to `A`. -/
theorem SwapStep.symm (h : SwapStep W A B) : SwapStep W B A := by
  obtain ⟨hA, hB, C, hWC, hC⟩ := h
  exact ⟨hB, hA, C, hWC, hC.symm hA.2 hB.2⟩

/-- **being a reordering of each other is an equivalence relation**

* `S`, `X`, `K`: the signature, the states and the scalars
* `[CommSemiring K]`: weights commute
* `W`: the states from which the models are compared

The result is that `IsReordering W` is reflexive, symmetric and transitive. -/
theorem isReordering_equivalence (W : X → Prop) :
    Equivalence (IsReordering (S := S) (K := K) W) where
  refl _ := Relation.ReflTransGen.refl
  symm h := by
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hs ih => exact Relation.ReflTransGen.head hs.symm ih
  trans h h' := Relation.ReflTransGen.trans h h'

/-- a reordering seen from fewer states

* `S`, `X`, `K`: the signature, the states and the scalars
* `[CommSemiring K]`: weights commute
* `W`, `W'`: the two sets of states
* `A`, `B`: the two models in play
* `hW`: `W'` is contained in `W`
* `h`: `B` is a reordering of `A`, compared from `W`

The result is that `B` is a reordering of `A`, compared from `W'`. -/
theorem IsReordering.mono {W' : X → Prop} (hW : ∀ x, W' x → W x) (h : IsReordering W A B) :
    IsReordering W' A B := by
  refine Relation.ReflTransGen.mono (r := SwapStep W) ?_ A B h
  rintro A B ⟨hA, hB, C, hWC, hC⟩
  exact ⟨hA, hB, C, fun x hx => hWC x (hW x hx), hC⟩

/-- **invariance of the next-waypoint kernel under reorderings**

* `S`, `X`, `K`: the signature, the states and the scalars
* `[CommSemiring K]`: weights commute
* `W`: the states from which the models are compared
* `A`, `B`: the two models in play
* `h`: `B` is a reordering of `A`
* `x`, `hx`: a state of `W`

The result is that the next-waypoint kernels of `A` and `B` agree at `x`. -/
theorem IsReordering.nextWaypointAt_eq (h : IsReordering W A B) {x : X} (hx : W x) :
    A.form.nextWaypointAt A.weight A.policy x = B.form.nextWaypointAt B.weight B.policy x := by
  induction h with
  | refl => rfl
  | tail _ hs ih =>
    obtain ⟨hA, hB, C, hWC, hC⟩ := hs
    exact ih.trans (hC.nextWaypointAt_eq hA.1 hB.1 hA.2 hB.2 (hWC x hx))

/-- **invariance of the waypoint chain under reorderings**: the law of the `n`-th waypoint is the
same in two models of which one is a reordering of the other

* `S`, `X`, `K`: the signature, the states and the scalars
* `[CommSemiring K]`: weights commute
* `W`: the states from which the models are compared
* `A`, `B`: the two models in play
* `h`: `B` is a reordering of `A`
* `n`: the number of waypoints
* `x`, `hx`: the start state, in `W`

The result is that the laws of the `n`-th waypoint from `x` agree. -/
theorem IsReordering.waypointChain_eq (h : IsReordering W A B) (n : ℕ) {x : X} (hx : W x) :
    A.form.waypointChain A.weight A.policy n x = B.form.waypointChain B.weight B.policy n x := by
  induction h with
  | refl => rfl
  | tail _ hs ih =>
    obtain ⟨hA, hB, C, hWC, hC⟩ := hs
    exact ih.trans (hC.waypointChain_eq hA.1 hB.1 hA.2 hB.2 n (hWC x hx))

/-- **invariance of the joint law of the first `n` waypoints under reorderings**; with it every
expectation of a function of the first `n` waypoints is the same

* `S`, `X`, `K`: the signature, the states and the scalars
* `[CommSemiring K]`: weights commute
* `W`: the states from which the models are compared
* `A`, `B`: the two models in play
* `h`: `B` is a reordering of `A`
* `n`: the number of waypoints
* `x`, `hx`: the start state, in `W`

The result is that the joint laws of the first `n` waypoints from `x` agree. -/
theorem IsReordering.waypointPath_eq (h : IsReordering W A B) (n : ℕ) {x : X} (hx : W x) :
    A.form.waypointPath A.weight A.policy n x = B.form.waypointPath B.weight B.policy n x := by
  induction h with
  | refl => rfl
  | tail _ hs ih =>
    obtain ⟨hA, hB, C, hWC, hC⟩ := hs
    exact ih.trans (hC.waypointPath_eq hA.1 hB.1 hA.2 hB.2 n (hWC x hx))

/-- **invariance of the linear metrics that read the model at its waypoints only, under
reorderings**

* `S`, `X`, `K`, `V`: the signature, the states, the scalars and the values
* `[CommSemiring K]`, `[AddCommMonoid V]`, `[Module K V]`: `V` is a module over `K`
* `W`: the states from which the models are compared
* `A`, `B`: the two models in play
* `h`: `B` is a reordering of `A`
* `r`, `k`, `cont`: the contribution and the factor of a waypoint, the value at terminal states
* `x`, `hx`: a state of `W`

The result is that the two values at `x` agree. -/
theorem IsReordering.waypointValue_eq [AddCommMonoid V] [Module K V] (h : IsReordering W A B)
    (r : X → V) (k : X → K) (cont : X → V) {x : X} (hx : W x) :
    A.form.waypointValue A.weight A.policy r k cont x
      = B.form.waypointValue B.weight B.policy r k cont x := by
  induction h with
  | refl => rfl
  | tail _ hs ih =>
    obtain ⟨hA, hB, C, hWC, hC⟩ := hs
    exact ih.trans (hC.waypointValue_eq hA.1 hB.1 hA.2 hB.2 (fun _ _ => rfl) (fun _ _ => rfl)
      (fun _ _ => rfl) (hWC x hx))

/-! ### One profile played in both models -/

/-- the model in play when the profile `π` is played in `G`

* `S`, `X`, `K`: the signature, the states and the scalars
* `G`: the event game form
* `w`: the weight of each move
* `π`: the profile

The result is `G` with the state policy `G.lift π` and the weight `w`. -/
def _root_.SafeAgents.EventGameForm.played {S : GameSig} {X K : Type} (G : EventGameForm S X K)
    (w : Move S X → K) (π : Profile S K) : PlayedForm S X K := ⟨G, G.lift π, w⟩

/-- **a reordering of models, whatever is played**: a finite chain of models with weights in which,
for every profile on the menus, playing this same profile in two consecutive models gives a step
of a reordering.  Here the correspondence of the profiles is the identity: each mover has the same
information states in both orders, so one profile can be played in both (`IsHiddenSwapAt.lift`).

* `S`, `X`, `K`: the signature, the states and the scalars
* `[CommSemiring K]`: weights commute
* `W`: the states from which the models are compared
* `A`, `B`: the two models, each a game form with a weight of moves

The result is the reflexive-transitive closure of that relation, at `A` and `B`. -/
def IsModelReordering (W : X → Prop) (A B : EventGameForm S X K × (Move S X → K)) : Prop :=
  Relation.ReflTransGen (fun A B => ∀ π : Profile S K, π.OnMenu →
    SwapStep W (A.1.played A.2 π) (B.1.played B.2 π)) A B

/-- **a reordering of models is a reordering under every profile**, so that the invariance theorems
for `IsReordering` hold for every profile on the menus

* `S`, `X`, `K`: the signature, the states and the scalars
* `[CommSemiring K]`: weights commute
* `W`: the states from which the models are compared
* `G`, `G'`, `w`, `w'`: the two models with their weights
* `h`: the second model is a reordering of the first
* `π`, `hπ`: a profile that charges only actions of the menus

The result is that `G'` with `π` played is a reordering of `G` with `π` played. -/
theorem IsModelReordering.isReordering {G G' : EventGameForm S X K} {w w' : Move S X → K}
    (h : IsModelReordering W (G, w) (G', w')) {π : Profile S K} (hπ : π.OnMenu) :
    IsReordering W (G.played w π) (G'.played w' π) := by
  suffices H : ∀ B, IsModelReordering W (G, w) B →
      IsReordering W (G.played w π) (B.1.played B.2 π) from H _ h
  intro B hB
  induction hB with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hs ih => exact Relation.ReflTransGen.tail ih (hs π hπ)

end PlayedForm

end SafeAgents
