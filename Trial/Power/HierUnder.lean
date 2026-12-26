import Trial.Power.CompoundMetric

/-!
# A hierarchy of models for a given policy of the robot (trial)

The laws of a `WayModel` are those of the moves *under* the robot's policy `π_r`: the policy is
inside the model. The robot's rule, on the other hand, gives a policy that reads the metric, and so
the whole situation: the state of the finest model and the chain of the models above it. This file
puts such a policy into a hierarchy.

* **The data**: a hierarchy, whose moves for each action of the robot are `moveLawOf`, and for each
  action the law `aimOf` of the duration of a move that ends at the waypoint a human aims at. The
  laws `moveLaw` and `aimLaw` of the given hierarchy are not read.
* **`Hierarchy.under`**: the hierarchy for a policy `p : Sit ι St → Ar → K`. A model cannot know
  which models are above it. So each node is unrolled: the new nodes are the pairs of a node and the
  chain above it. At such a node the laws are the means over the robot's action, with the weights
  that the policy gives at the situation. The result is again a hierarchy, and it is a tree if the
  given one is (`isTree_under`). So the metric and its axioms apply to it as they are.
* **`Hierarchy.lift`**: the situation of the unrolled hierarchy that belongs to a situation;
  `Hierarchy.flat` goes back.
* **`hand_under_lift`**, **`settle_lift`**: the hand-overs are the same. **`handLaw_under`**,
  **`wayLaw_under`**, **`flowLaw_under`**: the rank laws are kept, if every move for every action of
  the robot lowers the rank (`Hierarchy.ActLaw`).

**Status**: definitions for review; every theorem is proved in Lean, with the standard axioms only.
-/

namespace SafeAgents

namespace Hierarchy

variable {K D H A Ar ι : Type} {St : ι → Type}

section Semiring

variable [Semiring K] (Hy : Hierarchy K D H A Ar ι St)

/-- **The hierarchy for a policy of the robot.** Its nodes are the pairs of a node and the chain of
the situation above it. The robot's action is averaged out with the weights of the policy.

* `K`, `D`, `H`, `A`, `Ar`, `ι`, `St`: as in `Hierarchy` (implicit)
* `[Semiring K]`: the arithmetic of the weights
* `Hy`: the hierarchy; its laws `moveLaw` and `aimLaw` are not read
* `aimOf`: for each model, human, state, waypoint and action of the robot: the law of the duration
  of the move on the event that it ends at the waypoint, while the human aims at it
* `p`: the robot's policy: a weight for each situation and action

The result is a hierarchy. -/
noncomputable def under (aimOf : (i : ι) → H → St i → Option A × St i → Ar → Meas K D)
    (p : Sit ι St → Ar → K) : Hierarchy K D H A Ar (ι × Sit ι St) (fun n => St n.1) where
  model n := { Hy.model n.1 with
    aimLaw := fun h x y => ∑ a ∈ (Hy.model n.1).robotMenu x,
      p ((⟨n.1, x⟩ : Σ i, St i) :: n.2) a • aimOf n.1 h x y a
    moveLaw := fun x => ∑ a ∈ (Hy.model n.1).robotMenu x,
      p ((⟨n.1, x⟩ : Σ i, St i) :: n.2) a • (Hy.model n.1).moveLawOf x a }
  humans := Hy.humans
  root := (Hy.root, [])
  parent n := (Hy.parent n.1, n.2.tail)
  depth n := Hy.depth n.1 + n.2.length
  enter n x := (Hy.enter n.1 x).map fun cμ => ⟨(cμ.1, (⟨n.1, x⟩ : Σ i, St i) :: n.2), cμ.2⟩
  exit n e := Hy.exit n.1 e
  rank s := Hy.rank (s.map fun z => ⟨z.1.1, z.2⟩)

end Semiring

/-- **The situation without the chains in its nodes.**

* `ι`, `St`: the nodes and the states
* `s`: a situation of an unrolled hierarchy

The result is a situation of the given hierarchy. -/
def flat (s : Sit (ι × Sit ι St) fun n => St n.1) : Sit ι St := s.map fun z => ⟨z.1.1, z.2⟩

/-- **The situation of the unrolled hierarchy that belongs to a situation**: each model is named
together with the chain above it.

* `ι`, `St`: the nodes and the states
* the argument: a situation of the given hierarchy

The result is a situation of the unrolled hierarchy. -/
def lift : Sit ι St → Sit (ι × Sit ι St) fun n => St n.1
  | [] => []
  | ix :: up => ⟨(ix.1, up), ix.2⟩ :: lift up

/-- Lifting a situation and forgetting the chains gives the situation back.

* the argument: a situation

* `ι`, `St`: the names of the models, the states of each model (implicit)
* `s`: a situation

The result is an equation. -/
theorem flat_lift : ∀ s : Sit ι St, flat (lift s) = s
  | [] => rfl
  | ix :: up => congrArg (ix :: ·) (flat_lift up)

section Semiring

variable [Semiring K] (Hy : Hierarchy K D H A Ar ι St)
  (aimOf : (i : ι) → H → St i → Option A × St i → Ar → Meas K D) (p : Sit ι St → Ar → K)

/-- **An unrolled tree is a tree.**

* `K`, `D`, `H`, `A`, `Ar`, `ι`, `St`: the scalars, the durations of moves, the players, the
  players' actions, the robot's actions, the names of the models, the states of each model
  (implicit)
* `[Semiring K]`: `K` is a semiring
* `Hy`, `aimOf`, `p`: as in `under`
* `h`: the hierarchy is a tree

The result is that the hierarchy for the policy is one, too. -/
theorem isTree_under (h : Hy.IsTree) : (Hy.under aimOf p).IsTree where
  parent_root := Prod.ext h.parent_root rfl
  depth_lt := by
    rintro ⟨i, up⟩ hc
    show Hy.depth (Hy.parent i) + up.tail.length < Hy.depth i + up.length
    by_cases hi : i = Hy.root
    · subst hi
      rw [h.parent_root]
      cases up with
      | nil => exact absurd rfl hc
      | cons z up => simp
    · have h1 := h.depth_lt i hi
      have h2 : up.tail.length ≤ up.length := by simp
      omega
  enter_child := by
    rintro ⟨i, up⟩ x cμ hc
    obtain ⟨cν, h1, rfl⟩ := Option.map_eq_some_iff.1 hc
    exact ⟨Prod.ext (h.enter_child i x cν h1).1 rfl, fun e =>
      List.cons_ne_nil _ _ (congrArg Prod.snd e)⟩

/-- **The hand-overs of the unrolled hierarchy**, without the chains, are those of the given one.

* `K`, `D`, `H`, `A`, `Ar`, `ι`, `St`: the scalars, the durations of moves, the players, the
  players' actions, the robot's actions, the names of the models, the states of each model
  (implicit)
* `[Semiring K]`: `K` is a semiring
* `Hy`, `aimOf`, `p`: as in `under`
* `s`: a situation of the unrolled hierarchy

The result is an equation of the laws, if there is a hand-over. -/
theorem hand_flat (s : Sit (ι × Sit ι St) fun n => St n.1) :
    ((Hy.under aimOf p).hand s).map (Meas.map flat) = Hy.hand (flat s) := by
  cases s with
  | nil => rfl
  | cons z s =>
    obtain ⟨⟨i, up⟩, x⟩ := z
    show Option.map _ (if (Hy.model i).terminal x then _ else _) =
      if (Hy.model i).terminal x then _ else _
    split_ifs with ht
    · cases s with
      | nil => rfl
      | cons z s =>
        refine congrArg some ?_
        rw [Meas.map_map]
        rfl
    · show Option.map _ (Option.map _ (Option.map _ (Hy.enter i x))) = Option.map _ (Hy.enter i x)
      rw [Option.map_map, Option.map_map]
      refine congrArg (fun f => Option.map f (Hy.enter i x)) (funext fun cμ => ?_)
      show Meas.map _ (Meas.map _ cμ.2) = Meas.map _ cμ.2
      rw [Meas.map_map]
      rfl

/-- **The hand-overs at a lifted situation** are the lifted hand-overs.

* `K`, `D`, `H`, `A`, `Ar`, `ι`, `St`: the scalars, the durations of moves, the players, the
  players' actions, the robot's actions, the names of the models, the states of each model
  (implicit)
* `[Semiring K]`: `K` is a semiring
* `Hy`, `aimOf`, `p`: as in `under`
* `s`: a situation of the given hierarchy

The result is an equation of the laws, if there is a hand-over. -/
theorem hand_under_lift (s : Sit ι St) :
    (Hy.under aimOf p).hand (lift s) = (Hy.hand s).map (Meas.map lift) := by
  cases s with
  | nil => rfl
  | cons ix up =>
    show (if (Hy.model ix.1).terminal ix.2 then _ else _) =
      Option.map _ (if (Hy.model ix.1).terminal ix.2 then _ else _)
    split_ifs with ht
    · cases up with
      | nil => rfl
      | cons jy up =>
        refine congrArg some ?_
        rw [Meas.map_map]
        rfl
    · show Option.map _ (Option.map _ (Hy.enter ix.1 ix.2)) =
        Option.map _ (Option.map _ (Hy.enter ix.1 ix.2))
      rw [Option.map_map, Option.map_map]
      refine congrArg (fun f => Option.map f (Hy.enter ix.1 ix.2)) (funext fun cμ => ?_)
      show Meas.map _ cμ.2 = Meas.map _ (Meas.map _ cμ.2)
      rw [Meas.map_map]
      rfl

/-- The edge is the same.

* `K`, `D`, `H`, `A`, `Ar`, `ι`, `St`: the scalars, the durations of moves, the players, the
  players' actions, the robot's actions, the names of the models, the states of each model
  (implicit)
* `[Semiring K]`: `K` is a semiring
* `Hy`, `aimOf`, `p`: as in `under`
* `s`: a situation

The result is that the lifted situation is at the edge if and only if the situation is. -/
theorem atEdge_lift (s : Sit ι St) : (Hy.under aimOf p).atEdge (lift s) = Hy.atEdge s := by
  cases s <;> rfl

/-- **Every move of the robot's actions lowers the rank**: the counterpart of `FlowLaw` for the laws
`moveLawOf`.

* `K`, `D`, `H`, `A`, `Ar`, `ι`, `St`: the scalars, the durations of moves, the players, the
  players' actions, the robot's actions, the names of the models, the states of each model
  (implicit)
* `[Semiring K]`: `K` is a semiring
* `Hy`: the hierarchy

The result is a proposition on the settled situations off the edge and the actions of the menu. -/
def ActLaw : Prop :=
  ∀ (i : ι) (x : St i) (up : Sit ι St), Hy.hand ((⟨i, x⟩ : Σ i, St i) :: up) = none →
    (Hy.model i).terminal x = false → ∀ a ∈ (Hy.model i).robotMenu x,
      ∀ m ∈ ((Hy.model i).moveLawOf x a).support,
        Hy.rank ((⟨i, m.2⟩ : Σ i, St i) :: up) < Hy.rank ((⟨i, x⟩ : Σ i, St i) :: up)

variable {Hy}

/-- The image of a point of the support is in the support of the image law, for an injective map.

* `K`, `α`, `β`: the scalars, the points, the points of the image (implicit)
* `[Semiring K]`: `K` is a semiring
* `f`, `hf`: the injective map
* `d`: the law
* `a`, `ha`: a point of its support

The result is a membership. -/
theorem mem_support_map {α β : Type} {f : α → β} (hf : Function.Injective f) {d : Meas K α}
    {a : α} (ha : a ∈ d.support) : f a ∈ (Meas.map f d).support := by
  classical
  unfold Meas.map
  rw [Finsupp.mapDomain_support_of_injective hf]
  exact Finset.mem_image_of_mem f ha

/-- A point of the support of an image law is the image of a point of the support.

* `K`, `α`, `β`: the scalars, the points, the points of the image (implicit)
* `[Semiring K]`: `K` is a semiring
* `f`: the map
* `d`: the law
* `b`, `hb`: a point of the support of the image

The result is such a point. -/
theorem exists_of_mem_support_map' {α β : Type} {f : α → β} {d : Meas K α} {b : β}
    (hb : b ∈ (Meas.map f d).support) : ∃ a ∈ d.support, f a = b := by
  classical
  exact Finset.mem_image.1 (Finsupp.mapDomain_support hb)

/-- **Hand-overs of the unrolled hierarchy lower the rank.**

* `K`, `D`, `H`, `A`, `Ar`, `ι`, `St`: the scalars, the durations of moves, the players, the
  players' actions, the robot's actions, the names of the models, the states of each model
  (implicit)
* `[Semiring K]`: `K` is a semiring
* `Hy`: an element of `Hierarchy K D H A Ar ι St`
* `aimOf`, `p`: as in `under`
* `h`: hand-overs of the given hierarchy lower the rank

The result is `HandLaw` for the hierarchy for the policy. -/
theorem handLaw_under (h : Hy.HandLaw) : (Hy.under aimOf p).HandLaw := by
  intro s μ hμ s' hs'
  show Hy.rank (flat s') < Hy.rank (flat s)
  cases s with
  | nil => exact absurd hμ (by simp [hand])
  | cons z s =>
    obtain ⟨⟨i, up⟩, x⟩ := z
    have e : Hy.hand (flat (⟨(i, up), x⟩ :: s)) = some (Meas.map flat μ) := by
      rw [← hand_flat Hy aimOf p, hμ]
      rfl
    have key : ∀ {Y : Type} {f : Y → Sit (ι × Sit ι St) fun n => St n.1} {d : Meas K Y},
        Function.Injective (flat ∘ f) → Meas.map f d = μ →
          Hy.rank (flat s') < Hy.rank (flat (⟨(i, up), x⟩ :: s)) := fun {Y f d} hf hd => by
      rw [← hd] at hs' e
      obtain ⟨y, hy, rfl⟩ := exists_of_mem_support_map' hs'
      rw [Meas.map_map] at e
      exact h _ _ e _ (mem_support_map hf hy)
    rw [hand_cons] at hμ
    split_ifs at hμ with ht
    · cases s with
      | nil => exact absurd hμ (by simp [exitStep])
      | cons z s =>
        refine key (fun y y' hy => ?_) (Option.some.inj hμ)
        have h1 := (List.cons.inj hy).1
        exact eq_of_heq (Sigma.mk.inj h1).2
    · obtain ⟨cμ, h1, h2⟩ := Option.map_eq_some_iff.1 hμ
      refine key (fun y y' hy => ?_) h2
      have h3 := (List.cons.inj hy).1
      exact eq_of_heq (Sigma.mk.inj h3).2

/-- A settled situation of the unrolled hierarchy is settled without the chains.

* `K`, `D`, `H`, `A`, `Ar`, `ι`, `St`: the scalars, the durations of moves, the players, the
  players' actions, the robot's actions, the names of the models, the states of each model
  (implicit)
* `[Semiring K]`: `K` is a semiring
* `Hy`: an element of `Hierarchy K D H A Ar ι St`
* `aimOf`, `p`: as in `under`
* `s`, `hs`: a settled situation of the unrolled hierarchy

The result is that the given hierarchy has no hand-over there. -/
theorem hand_flat_none {s : Sit (ι × Sit ι St) fun n => St n.1}
    (hs : (Hy.under aimOf p).hand s = none) : Hy.hand (flat s) = none := by
  rw [← hand_flat Hy aimOf p, hs]
  rfl

/-- **The waypoints of the unrolled hierarchy have a lower rank.**

* `K`, `D`, `H`, `A`, `Ar`, `ι`, `St`: the scalars, the durations of moves, the players, the
  players' actions, the robot's actions, the names of the models, the states of each model
  (implicit)
* `[Semiring K]`: `K` is a semiring
* `Hy`: an element of `Hierarchy K D H A Ar ι St`
* `aimOf`, `p`: as in `under`
* `h`: this holds in the given hierarchy

The result is `WayLaw` for the hierarchy for the policy. -/
theorem wayLaw_under (h : Hy.WayLaw) : (Hy.under aimOf p).WayLaw := fun n x up hs ht hu y hy =>
  h n.1 x (flat up) (hand_flat_none aimOf p hs) ht hu y hy

/-- **The moves of the unrolled hierarchy lower the rank.**

* `D`, `H`, `A`, `Ar`, `ι`, `St`, `K`: the durations of moves, the players, the players' actions,
  the robot's actions, the names of the models, the states of each model, the scalars (implicit)
* `[Field K]`: `K` is a field
* `Hy`: an element of `Hierarchy K D H A Ar ι St`
* `aimOf`, `p`: as in `under`
* `h`: every move for every action of the robot lowers the rank in the given hierarchy

The result is `FlowLaw` for the hierarchy for the policy, where the scalars form a field. -/
theorem flowLaw_under {K : Type} [Field K] {Hy : Hierarchy K D H A Ar ι St}
    (aimOf : (i : ι) → H → St i → Option A × St i → Ar → Meas K D) (p : Sit ι St → Ar → K)
    (h : Hy.ActLaw) : (Hy.under aimOf p).FlowLaw := by
  classical
  intro n x up hs ht m hm
  have hm' : m ∈ (∑ a ∈ (Hy.model n.1).robotMenu x,
      p ((⟨n.1, x⟩ : Σ i, St i) :: n.2) a • (Hy.model n.1).moveLawOf x a).support := hm
  obtain ⟨a, ha, h1⟩ := Finset.mem_biUnion.1 (Finsupp.support_finsetSum hm')
  exact h n.1 x (flat up) (hand_flat_none aimOf p hs) ht a ha m (Finsupp.support_smul h1)

/-- **The settled situation of a lifted situation** is the lifted one.

* `K`, `D`, `H`, `A`, `Ar`, `ι`, `St`: the scalars, the durations of moves, the players, the
  players' actions, the robot's actions, the names of the models, the states of each model
  (implicit)
* `[Semiring K]`: `K` is a semiring
* `Hy`: an element of `Hierarchy K D H A Ar ι St`
* `aimOf`, `p`: as in `under`
* `h`: hand-overs of the given hierarchy lower the rank
* `s`: a situation

The result is an equation of the laws. -/
theorem settle_lift (h : Hy.HandLaw) (s : Sit ι St) :
    (Hy.under aimOf p).settle (lift s) = Meas.map lift (Hy.settle s) := by
  induction hn : Hy.rank s using Nat.strong_induction_on generalizing s with
  | _ n ih =>
    have e := hand_under_lift Hy aimOf p s
    cases hμ : Hy.hand s with
    | none =>
      rw [hμ] at e
      rw [settle_none _ e, settle_none _ hμ]
      exact (Finsupp.mapDomain_single).symm
    | some μ =>
      rw [hμ] at e
      rw [settle_some _ (handLaw_under aimOf p h) e, settle_some _ h hμ, Meas.bind_eq_expect,
        Meas.expect_map, Meas.map_eq_bind lift (Meas.bind μ Hy.settle), Meas.bind_assoc,
        Meas.bind_eq_expect μ]
      refine Meas.expect_congr fun s' hs' => ?_
      rw [ih _ (hn ▸ h s μ hμ s' hs') s' rfl, Meas.map_eq_bind]

end Semiring

end Hierarchy

end SafeAgents
