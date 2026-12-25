import Trial.Power.CompoundGoals

/-!
# Trial: the hierarchy axioms (H1) to (H3) of the candidate metric, as predicates

The public note "A candidate power metric for a hierarchy of models" (21 December 2026), section
"One metric for the whole hierarchy", proposes four axioms on how the values change when a model
is added to the tree. Here (H1) to (H3) are predicates on an arbitrary count on hierarchies
(`HierCount`); (H4) is a condition on a decision, `Trial/Power/CompoundSame.lean`, and (GR) is in
`Trial/Power/CompoundGeneric.lean`. No axiom is required and no count is chosen (rulings 46, 109).

* **A model is added** (`AddsModel`): a relation between two hierarchies (ruling 107). They share
  the family of models, the weights, the parents and the exit laws; the new one also refines
  stretches of the parent of `c` by the model `c`, a leaf that the old one does not enter.
* **Consistent** (`Consistent`): over the itineraries through the new model that realise one
  coarse waypoint, the volumes add up to its volume and the capabilities to its capability.
  `SubConsistent` asks for less: the volumes add up to at most the volume, the capabilities to at
  least the capability. Under steering inside a cell the capabilities of the parts, each aimed at,
  add up to more than the coarse one, so only the second form covers the case that the note's
  inequality is about.
* **Proportional** (`Proportional`): on these itineraries the capabilities are in proportion to
  the volumes. `OneMove`: every move of the new model ends at an exit.
* `AxiomH1` ((H1) as the note words it), `AxiomH1Step` (with `OneMove`), `AxiomH2In`, `AxiomH2Out`
  ((H2), inside and outside the stretch), `AxiomH3` (with `SubConsistent`, so stronger than with
  `Consistent`).

Verdicts for `Hierarchy.count` (`compoundCount`): (H1) false (`CompoundH1Not.lean`), (H1) for
stretches of one move, and (H3), proved (`CompoundRefine.lean`), (H2) proved (`CompoundCut.lean`).

**Status**: definitions for review.
-/

namespace SafeAgents

variable {K D H A Ar : Type}

/-- **A count on hierarchies**: for every hierarchy (over any tree and any states) and every
continuation count at the edge, a value of each human at each situation. The variable of the
axioms (H1) to (H3).

* `K`: the scalars
* `D`, `H`, `A`, `Ar`: the durations, the human players, the humans' and the robot's actions
* `[Zero K]`: the weight 0 of a law

The result is the type of such counts. -/
def HierCount (K D H A Ar : Type) [Zero K] : Type 1 :=
  ∀ (ι : Type) (St : ι → Type), Hierarchy K D H A Ar ι St → (H → Sit ι St → K) → H →
    Sit ι St → K

/-- the count of the candidate metric as a count on hierarchies.

* `K`, `D`, `H`, `A`, `Ar`: as in `HierCount` (implicit)
* `[Field K]`: the scalars form a field
* `term`, `p₀`, `disc`: as in `Hierarchy.count`

The result is `Hierarchy.count term p₀ disc`, for every hierarchy. -/
noncomputable def compoundCount [Field K] (term : K → K → K) (p₀ : K) (disc : D → K) :
    HierCount K D H A Ar :=
  fun _ _ Hy Vbar h => Hy.count term p₀ disc Vbar h

/-- a chain in which the model `c` does not occur.

* `ι`, `St`: the nodes of the tree and the states (implicit)
* `c`: the node
* `s`: the chain

The result is a proposition. -/
def Off {ι : Type} {St : ι → Type} (c : ι) (s : Sit ι St) : Prop := ∀ ix ∈ s, ix.1 ≠ c

/-- **A model is added to the tree**: the relation between a hierarchy `Hy` and the hierarchy `Hy'`
that has, besides, the leaf `c`. Both are over one family of models; that `c` is not in the tree of
`Hy` means that no stretch of `Hy` is refined by it.

* `K`, `D`, `H`, `A`, `Ar`: as in `Hierarchy` (implicit)
* `[Zero K]`: the weight 0
* `ι`, `St`: the nodes of the tree and the states (implicit)
* `Hy`: the hierarchy before
* `Hy'`: the hierarchy after
* `c`: the model that is added

The result is a proposition, the conjunction of the fields. -/
structure AddsModel [Zero K] {ι : Type} {St : ι → Type} (Hy Hy' : Hierarchy K D H A Ar ι St)
    (c : ι) : Prop where
  /-- the two differ in the refined stretches (and in the rank, a witness) only -/
  same : ∃ en rk, Hy' = { Hy with enter := en, rank := rk }
  /-- the new model is no model's parent, so it is a leaf and not the root -/
  no_child : ∀ j, Hy.parent j ≠ c
  /-- no stretch of the new model is refined -/
  leaf : ∀ z, Hy'.enter c z = none
  /-- before, no stretch was refined by it -/
  absent : ∀ j x μ, Hy.enter j x ≠ some ⟨c, μ⟩
  /-- the stretches that were refined stay so -/
  old : ∀ j x cμ, Hy.enter j x = some cμ → Hy'.enter j x = some cμ
  /-- the newly refined stretches are stretches of the parent of `c`, refined by `c` -/
  new : ∀ j x cμ, Hy'.enter j x = some cμ → Hy.enter j x = some cμ ∨
    (cμ.1 = c ∧ j = Hy.parent c)

open Classical in
/-- the share of an exit in a coarse waypoint: if the exit `e` stands for the coarse action of the
waypoint `(a, x′)`, the probability that the exit law leads from `e` to `x′`, otherwise 0.

* `K`, `A`: the scalars and the actions (implicit)
* `[Zero K]`: the weight 0
* `X`, `Z`: the states of the parent and of the child (implicit)
* `ε`: the exit law
* `act`: the action of the human in the coarse move that each exit stands for
* `y`: the coarse waypoint
* `e`: the exit

The result is a scalar. -/
noncomputable def exitShare [Zero K] {X Z : Type} (ε : Z → Meas K X) (act : Z → Option A)
    (y : Option A × X) (e : Z) : K :=
  if act e = y.1 then ε e y.2 else 0

/-- **A stretch is refined consistently** (the note: "the volumes add up, and the coarse
capability is the sum of the fine ones"): over the itineraries of the child from the entry to an
exit, with the hand-over, that realise a coarse waypoint `y`. Each itinerary counts with the
probability of its entry state and of its hand-over, in which a hand-over splits a waypoint.

* `K`, `D`, `H`, `A`, `Ar`: as in `WayModel` (implicit)
* `[Field K]`: the scalars form a field
* `X`, `Z`: the states of the parent and of the child (implicit)
* `M`, `C`: the parent model and the child model
* `p₀`, `disc`: the yardstick and the discount
* `x`: the state of the parent at which the stretch starts
* `μ`: the entry law
* `ε`: the exit law
* `act`: the action of each human in the coarse move that each exit stands for

The result is a proposition, the conjunction of the fields. -/
structure Consistent [Field K] {X Z : Type} (M : WayModel K D H A Ar X)
    (C : WayModel K D H A Ar Z) (p₀ : K) (disc : D → K) (x : X) (μ : Meas K Z)
    (ε : Z → Meas K X) (act : H → Z → Option A) : Prop where
  /-- the child is entered at a state that is no exit -/
  entry : ∀ z ∈ μ.support, C.terminal z = false
  /-- the exits lead to coarse waypoints of the move that is refined -/
  landings : ∀ h e, C.terminal e = true → ∀ x' ∈ (ε e).support, (act h e, x') ∈ M.ways h x
  /-- the volumes add up -/
  volume : ∀ h, ∀ y ∈ M.ways h x, M.wayW h y / p₀ =
    Meas.expect μ (C.passage (fun w _ => w) p₀ disc (exitShare ε (act h) y) h)
  /-- the capabilities add up -/
  capability : ∀ h, ∀ y ∈ M.ways h x, M.aimQ disc h x y =
    Meas.expect μ (C.passage (fun _ q => q) p₀ disc (exitShare ε (act h) y) h)

/-- **A stretch is refined at least consistently**: as `Consistent`, but the volumes of the parts
add up to at most the volume of the coarse waypoint, and their capabilities, each part aimed at, to
at least its capability; the exits may also lead to other coarse states.

* `K`, `D`, `H`, `A`, `Ar`: as in `WayModel` (implicit)
* `[Field K]`, `[LE K]`: the scalars, with their order
* `X`, `Z`: the states of the parent and of the child (implicit)
* `M`, `C`: the parent model and the child model
* `p₀`, `disc`: the yardstick and the discount
* `x`: the state of the parent at which the stretch starts
* `μ`: the entry law
* `ε`: the exit law
* `act`: the action of each human in the coarse move that each exit stands for

The result is a proposition, the conjunction of the fields. -/
structure SubConsistent [Field K] [LE K] {X Z : Type} (M : WayModel K D H A Ar X)
    (C : WayModel K D H A Ar Z) (p₀ : K) (disc : D → K) (x : X) (μ : Meas K Z)
    (ε : Z → Meas K X) (act : H → Z → Option A) : Prop where
  /-- the child is entered at a state that is no exit -/
  entry : ∀ z ∈ μ.support, C.terminal z = false
  /-- the volumes of the parts add up to at most the volume of the whole -/
  volume : ∀ h, ∀ y ∈ M.ways h x,
    Meas.expect μ (C.passage (fun w _ => w) p₀ disc (exitShare ε (act h) y) h) ≤ M.wayW h y / p₀
  /-- the capabilities of the parts add up to at least the capability of the whole -/
  capability : ∀ h, ∀ y ∈ M.ways h x, M.aimQ disc h x y ≤
    Meas.expect μ (C.passage (fun _ q => q) p₀ disc (exitShare ε (act h) y) h)

/-- **Capabilities in proportion to volumes** on the itineraries through the child that realise the
same coarse waypoint `y`: `C(g) μ(y) = μ(g) C(y)`.

* `K`, `D`, `H`, `A`, `Ar`: as in `WayModel` (implicit)
* `[Field K]`: the scalars form a field
* `X`, `Z`: the states of the parent and of the child (implicit)
* `M`, `C`: the parent model and the child model
* `p₀`, `disc`: the yardstick and the discount
* `x`: the state of the parent at which the stretch starts
* `μ`: the entry law
* `ε`: the exit law
* `act`: the action of each human in the coarse move that each exit stands for

The result is a proposition. -/
def Proportional [Field K] {X Z : Type} (M : WayModel K D H A Ar X) (C : WayModel K D H A Ar Z)
    (p₀ : K) (disc : D → K) (x : X) (μ : Meas K Z) (ε : Z → Meas K X)
    (act : H → Z → Option A) : Prop :=
  ∀ h, ∀ y ∈ M.ways h x, ∀ z ∈ μ.support, ∀ g, C.IsGoal h z g →
    C.terminal (WayModel.goalEnd z g) = true →
    exitShare ε (act h) y (WayModel.goalEnd z g) ≠ 0 →
    C.goalCap disc h z g * (M.wayW h y / p₀) = C.goalVol p₀ h g * M.aimQ disc h x y

/-- **A stretch of one fine move**: from every state at which the child is entered, each move ends
at an exit, so no goal ends between the coarse events.

* `K`, `D`, `H`, `A`, `Ar`: as in `WayModel` (implicit)
* `[Zero K]`: the weight 0
* `Z`: the states of the child (implicit)
* `C`: the child model
* `μ`: the entry law

The result is a proposition. -/
def OneMove [Zero K] {Z : Type} (C : WayModel K D H A Ar Z) (μ : Meas K Z) : Prop :=
  ∀ h, ∀ z ∈ μ.support, ∀ y ∈ C.ways h z, C.terminal y.2 = true

section Order

variable [Field K] [LinearOrder K]

/-- **(H1) No gain from consistent detail, as the note words it**: "if a new model refines a
stretch of a model of the hierarchy consistently and capabilities are proportional to volumes,
adding it to the tree leaves the value unchanged", at every situation of the old hierarchy.

* `K`, `D`, `H`, `A`, `Ar`: as in `Hierarchy` (implicit)
* `[Field K]`, `[LinearOrder K]`: the scalars, with their order
* `p₀`, `disc`: the yardstick and the discount, which consistency reads
* `F`: the count on hierarchies

The result is a proposition; false for the candidate (`not_axiomH1`, `CompoundH1Not.lean`). -/
def AxiomH1 (p₀ : K) (disc : D → K) (F : HierCount K D H A Ar) : Prop :=
  ∀ (ι : Type) (St : ι → Type) (Hy Hy' : Hierarchy K D H A Ar ι St) (c : ι), AddsModel Hy Hy' c →
    Hy.IsTree → Hy'.IsTree → Hy.Lawful → Hy'.Lawful → Hy.Sound → Hy'.Sound →
    (∀ x μ, Hy.enter (Hy.parent c) x = none → Hy'.enter (Hy.parent c) x = some ⟨c, μ⟩ →
      ∃ act : H → St c → Option A,
        Consistent (Hy.model (Hy.parent c)) (Hy.model c) p₀ disc x μ (Hy.exit c) act ∧
        Proportional (Hy.model (Hy.parent c)) (Hy.model c) p₀ disc x μ (Hy.exit c) act) →
    ∀ (Vbar : H → Sit ι St → K), (∀ h s, 1 ≤ Vbar h s) → ∀ (h : H) (s : Sit ι St), Off c s →
      F ι St Hy Vbar h s = F ι St Hy' Vbar h s

/-- **(H1) for stretches of one fine move**: as `AxiomH1`, with `OneMove` for the new model.

* `K`, `D`, `H`, `A`, `Ar`: as in `Hierarchy` (implicit)
* `[Field K]`, `[LinearOrder K]`: the scalars, with their order
* `p₀`, `disc`: the yardstick and the discount, which consistency reads
* `F`: the count on hierarchies

The result is a proposition. -/
def AxiomH1Step (p₀ : K) (disc : D → K) (F : HierCount K D H A Ar) : Prop :=
  ∀ (ι : Type) (St : ι → Type) (Hy Hy' : Hierarchy K D H A Ar ι St) (c : ι), AddsModel Hy Hy' c →
    Hy.IsTree → Hy'.IsTree → Hy.Lawful → Hy'.Lawful → Hy.Sound → Hy'.Sound →
    (∀ x μ, Hy.enter (Hy.parent c) x = none → Hy'.enter (Hy.parent c) x = some ⟨c, μ⟩ →
      OneMove (Hy.model c) μ ∧ ∃ act : H → St c → Option A,
        Consistent (Hy.model (Hy.parent c)) (Hy.model c) p₀ disc x μ (Hy.exit c) act ∧
        Proportional (Hy.model (Hy.parent c)) (Hy.model c) p₀ disc x μ (Hy.exit c) act) →
    ∀ (Vbar : H → Sit ι St → K), (∀ h s, 1 ≤ Vbar h s) → ∀ (h : H) (s : Sit ι St), Off c s →
      F ι St Hy Vbar h s = F ι St Hy' Vbar h s

/-- **(H3) Monotone refinement**: "under consistency, adding a finer model anywhere in the tree
never lowers the count", here under the weaker `SubConsistent`.

* `K`, `D`, `H`, `A`, `Ar`: as in `Hierarchy` (implicit)
* `[Field K]`, `[LinearOrder K]`: the scalars, with their order
* `p₀`, `disc`: the yardstick and the discount, which consistency reads
* `F`: the count on hierarchies

The result is a proposition. -/
def AxiomH3 (p₀ : K) (disc : D → K) (F : HierCount K D H A Ar) : Prop :=
  ∀ (ι : Type) (St : ι → Type) (Hy Hy' : Hierarchy K D H A Ar ι St) (c : ι), AddsModel Hy Hy' c →
    Hy.IsTree → Hy'.IsTree → Hy.Lawful → Hy'.Lawful → Hy.Sound → Hy'.Sound →
    (∀ x μ, Hy.enter (Hy.parent c) x = none → Hy'.enter (Hy.parent c) x = some ⟨c, μ⟩ →
      ∃ act : H → St c → Option A,
        SubConsistent (Hy.model (Hy.parent c)) (Hy.model c) p₀ disc x μ (Hy.exit c) act) →
    ∀ (Vbar : H → Sit ι St → K), (∀ h s, 1 ≤ Vbar h s) → ∀ (h : H) (s : Sit ι St), Off c s →
      F ι St Hy Vbar h s ≤ F ι St Hy' Vbar h s

end Order

section Locality

variable [Field K]

/-- **(H2) Locality, inside the stretch**: the values inside a model `c` without refined stretches
depend on the rest of the hierarchy only through its exit values. If two hierarchies have the same
model at `c` and the values at its exits agree, below any two chains, then so do the values at all
its states.

* `K`, `D`, `H`, `A`, `Ar`: as in `Hierarchy` (implicit)
* `[Field K]`: the scalars form a field
* `F`: the count on hierarchies

The result is a proposition. -/
def AxiomH2In (F : HierCount K D H A Ar) : Prop :=
  ∀ (ι : Type) (St : ι → Type) (Hy₁ Hy₂ : Hierarchy K D H A Ar ι St), Hy₁.Lawful → Hy₂.Lawful →
    ∀ c : ι, Hy₁.model c = Hy₂.model c → (∀ z, Hy₁.enter c z = none) →
    (∀ z, Hy₂.enter c z = none) →
    ∀ (V₁ V₂ : H → Sit ι St → K) (h : H) (up₁ up₂ : Sit ι St),
      (∀ e, (Hy₁.model c).terminal e = true →
        F ι St Hy₁ V₁ h (⟨c, e⟩ :: up₁) = F ι St Hy₂ V₂ h (⟨c, e⟩ :: up₂)) →
      ∀ z, F ι St Hy₁ V₁ h (⟨c, z⟩ :: up₁) = F ι St Hy₂ V₂ h (⟨c, z⟩ :: up₂)

/-- the situations from which the model `c` is entered: the finest state is not terminal and starts
a stretch that `c` refines.

* `K`, `D`, `H`, `A`, `Ar`: as in `Hierarchy` (implicit)
* `[Field K]`: the scalars form a field
* `ι`, `St`: the nodes of the tree and the states (implicit)
* `Hy`: the hierarchy
* `c`: the model
* the last argument: the situation

The result is a proposition. -/
def Hierarchy.Enters {ι : Type} {St : ι → Type} (Hy : Hierarchy K D H A Ar ι St) (c : ι) :
    Sit ι St → Prop
  | [] => False
  | ix :: _ => (Hy.model ix.1).terminal ix.2 = false ∧ ∃ μ, Hy.enter ix.1 ix.2 = some ⟨c, μ⟩

/-- **(H2) Locality, outside the stretch**: the values outside a model `c` depend on it only through
the values at the starts of the stretches it refines. If two hierarchies agree but for the leaf `c`
(the other models, the hand-overs that do not enter `c`, the continuation counts) and the values
agree at the situations from which `c` is entered in one of them, then they agree at all situations
outside `c`. One of the two may lack `c` altogether.

* `K`, `D`, `H`, `A`, `Ar`: as in `Hierarchy` (implicit)
* `[Field K]`: the scalars form a field
* `F`: the count on hierarchies

The result is a proposition. -/
def AxiomH2Out (F : HierCount K D H A Ar) : Prop :=
  ∀ (ι : Type) (St : ι → Type) (Hy₁ Hy₂ : Hierarchy K D H A Ar ι St), Hy₁.Lawful → Hy₂.Lawful →
    ∀ c : ι, (∀ j, Hy₁.parent j ≠ c) → (∀ j, j ≠ c → Hy₁.model j = Hy₂.model j) →
    (∀ s, Off c s → ¬ Hy₁.Enters c s → ¬ Hy₂.Enters c s → Hy₁.hand s = Hy₂.hand s) →
    ∀ (V₁ V₂ : H → Sit ι St → K) (h : H), (∀ s, Off c s → V₁ h s = V₂ h s) →
      (∀ s, Off c s → Hy₁.Enters c s ∨ Hy₂.Enters c s →
        F ι St Hy₁ V₁ h s = F ι St Hy₂ V₂ h s) →
      ∀ s, Off c s → F ι St Hy₁ V₁ h s = F ι St Hy₂ V₂ h s

end Locality

end SafeAgents
