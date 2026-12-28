import Trial.Rules.ClosedSits

/-!
# Hierarchies whose laws read the place where a model was entered

In a hierarchy of models (`SafeAgents/Rules/HierRule.lean`) each model has one model above it, and
where the play goes on after an exit depends only on the exit. But the same detailed model is often
of use in many places: a ride in a lift can be part of a visit or of a day at work, and what comes
next depends on which of them it was. This file lets every law read the chain above a model.

* `ChainHier`: for each chain above a model, the model as it is there, the finer models that it
  enters, the model to which an exit leads, and the law of the state there.
* `copies`: the hierarchy with a copy of each model for each chain above it. It is an ordinary
  hierarchy, so every theorem on the metric and on the soft rule holds for it.
* `V`, `P`, `VL`, `Q`: the metric, read off the copies. `V_hand`, `V_edge`, `V_move`, `P_eq`,
  `VL_hand`, `VL_edge`, `VL_move`, `Q_eq`: it satisfies the formulas that one expects, with the laws
  of the chain.
* `consistent_exactly_one`: exactly one behaviour of the robot fits the soft rule.
* `ofOpen`, `V_ofOpen`, `VL_ofOpen`, `consistent_ofOpen`: if no law reads the chain, all this is the
  metric and the soft rule of the given hierarchy.
-/

namespace SafeAgents

open Hierarchy Constrained OpenHier

variable {H A Ar ι : Type} {St : ι → Type}

/-- **A hierarchy whose laws may read the chain above a model.** A chain is a list of states, as in
a situation: first the state of the next coarser model where the model was entered, and so on up to
the root.

* `H`: the persons
* `A`: the actions of the persons
* `Ar`: the actions of the robot
* `ι`: the names of the models
* `St`: the states of each model

The result is the type of such data. -/
structure ChainHier (H A Ar ι : Type) (St : ι → Type) where
  /-- each model as it is below a chain: its waypoints, volumes, menus and moves -/
  model : Sit ι St → (i : ι) → WayModel ℝ ℝ H A Ar (St i)
  /-- the coarsest model -/
  root : ι
  /-- the model to which an exit leads -/
  above : Sit ι St → ι → ι
  /-- at a state that a finer model describes: this model and the law of its first state -/
  enter : Sit ι St → (i : ι) → St i → Option (Σ c : ι, Meas ℝ (St c))
  /-- after an exit: the law of the state in the model above -/
  exit : (up : Sit ι St) → (c : ι) → St c → Meas ℝ (St (above up c))
  /-- the law of the duration of the move on the event that it ends at a waypoint, while a person
  aims at it: for each person, state, waypoint and action of the robot -/
  aimOf : Sit ι St → (i : ι) → H → St i → Option A × St i → Ar → Meas ℝ ℝ
  /-- the number of humans that each person stands for -/
  humans : H → ℝ
  /-- a rank on the situations that every move and every hand-over lowers -/
  rank : Sit ι St → ℕ
  /-- the numbers of the metric -/
  par : MetricPar
  /-- the count of each person at the edge of the hierarchy -/
  edgeV : H → Sit ι St → ℝ
  /-- the value of `V_L` at the edge of the hierarchy -/
  edgeVL : Sit ι St → ℝ

namespace ChainHier

/-- **The hand-over after an exit**: the state of the model above is drawn anew.

* `H`, `A`, `Ar`, `ι`, `St`: the types of the hierarchy (implicit)
* `G`: the hierarchy
* `ix`: the finest model and its state, an exit
* the last argument: the chain above it

The result is the law of the next situation, or `none` if there is no model above. -/
noncomputable def exitStep (G : ChainHier H A Ar ι St) (ix : Σ i, St i) :
    Sit ι St → Option (Meas ℝ (Sit ι St))
  | [] => none
  | jy :: up => some (Meas.map (fun x' => (⟨G.above (jy :: up) ix.1, x'⟩ : Σ i, St i) :: up)
      (G.exit (jy :: up) ix.1 ix.2))

/-- **The hand-overs**: from an exit to the model above, and from a state that a finer model
describes to this model.

* `H`, `A`, `Ar`, `ι`, `St`: the types of the hierarchy (implicit)
* `G`: the hierarchy
* the last argument: the situation

The result is the law of the next situation, or `none` if no hand-over is due. -/
noncomputable def hand (G : ChainHier H A Ar ι St) : Sit ι St → Option (Meas ℝ (Sit ι St))
  | [] => none
  | ix :: up =>
    if (G.model up ix.1).terminal ix.2 then G.exitStep ix up
    else (G.enter up ix.1 ix.2).map fun cμ =>
      Meas.map (fun z => (⟨cμ.1, z⟩ : Σ i, St i) :: ix :: up) cμ.2

/-- the finest model is at one of its last states.

* `H`, `A`, `Ar`, `ι`, `St`: the types of the hierarchy (implicit)
* `G`: the hierarchy
* the last argument: the situation

The result is a Boolean (`true` for the empty list, which is no situation). -/
def atEdge (G : ChainHier H A Ar ι St) : Sit ι St → Bool
  | [] => true
  | ix :: up => (G.model up ix.1).terminal ix.2

/-- the menu of the robot.

* `H`, `A`, `Ar`, `ι`, `St`: the types of the hierarchy (implicit)
* `G`: the hierarchy
* the last argument: the situation

The result is a finite set of actions. -/
def menuAt (G : ChainHier H A Ar ι St) : Sit ι St → Finset Ar
  | [] => ∅
  | ix :: up => (G.model up ix.1).robotMenu ix.2

/-- **The robot chooses here**: no hand-over is due, and the play has not ended.

* `H`, `A`, `Ar`, `ι`, `St`: the types of the hierarchy (implicit)
* `G`: the hierarchy
* `s`: the situation

The result is a proposition. -/
def Moves (G : ChainHier H A Ar ι St) (s : Sit ι St) : Prop := G.hand s = none ∧ G.atEdge s = false

/-- **The laws of such a hierarchy**: hand-overs, waypoints and moves lower the rank, and the robot
has some action wherever it chooses.

* `H`, `A`, `Ar`, `ι`, `St`: the types of the hierarchy (implicit)
* `G`: the hierarchy

The result is a proposition, the conjunction of the fields. -/
structure Ok (G : ChainHier H A Ar ι St) : Prop where
  /-- hand-overs lower the rank -/
  hand : ∀ s μ, G.hand s = some μ → ∀ s' ∈ μ.support, G.rank s' < G.rank s
  /-- the waypoints of the persons have a lower rank -/
  way : ∀ ix up, G.Moves (ix :: up) → ∀ h, ∀ y ∈ (G.model up ix.1).ways h ix.2,
    G.rank ((⟨ix.1, y.2⟩ : Σ i, St i) :: up) < G.rank (ix :: up)
  /-- so has every state to which the robot's action can lead -/
  act : ∀ ix up, G.Moves (ix :: up) → ∀ a ∈ (G.model up ix.1).robotMenu ix.2,
    ∀ m ∈ ((G.model up ix.1).moveLawOf ix.2 a).support,
      G.rank ((⟨ix.1, m.2⟩ : Σ i, St i) :: up) < G.rank (ix :: up)
  /-- the robot has an action wherever it chooses -/
  menu : ∀ s, G.Moves s → (G.menuAt s).Nonempty

/-! ### The copies -/

/-- **The situation that the first copy of a list names**: its model, its state and the chain in its
name.

* `ι`, `St`: the names of the models and their states (implicit)
* the last argument: a list of states of copies

The result is a situation of the given hierarchy. -/
def whole : Sit (ι × Sit ι St) (fun n => St n.1) → Sit ι St
  | [] => []
  | z :: _ => ⟨z.1.1, z.2⟩ :: z.1.2

/-- **A copy of each model for each chain above it.** The name of a copy is a pair: the model and
the chain. So a law that reads the state of a copy can read the chain, too.

* `H`, `A`, `Ar`, `ι`, `St`: the types of the hierarchy (implicit)
* `G`: the hierarchy whose laws may read the chain

The result is an ordinary hierarchy. -/
noncomputable def copies (G : ChainHier H A Ar ι St) :
    OpenHier H A Ar (ι × Sit ι St) (fun n => St n.1) where
  base :=
    { model := fun n => G.model n.2 n.1
      humans := G.humans
      root := (G.root, [])
      parent := fun n => (G.above n.2 n.1, n.2.tail)
      depth := fun n => n.2.length
      enter := fun n x => (G.enter n.2 n.1 x).map fun cμ =>
        ⟨(cμ.1, (⟨n.1, x⟩ : Σ i, St i) :: n.2), cμ.2⟩
      exit := fun n e => if n.2.isEmpty then 0 else G.exit n.2 n.1 e
      rank := fun s => G.rank (whole s) }
  aimOf := fun n => G.aimOf n.2 n.1
  par := G.par
  edgeV := fun h s => G.edgeV h (whole s)
  edgeVL := fun s => G.edgeVL (whole s)

/-- the first copy of a lifted situation names this situation.

* `ι`, `St`: the names of the models and their states (implicit)
* `s`: a situation

The result is the equation. -/
theorem whole_lift (s : Sit ι St) : whole (lift s) = s := by cases s <;> rfl

variable {G : ChainHier H A Ar ι St}

/-- **The hand-overs of the copies at a lifted situation** are the lifted hand-overs.

* `H`, `A`, `Ar`, `ι`, `St`, `G`: the hierarchy (implicit)
* `s`: a situation

The result is an equation of the laws, if there is a hand-over. -/
theorem copies_hand (s : Sit ι St) :
    G.copies.base.hand (lift s) = (G.hand s).map (Meas.map lift) := by
  cases s with
  | nil => rfl
  | cons ix up =>
    show (if (G.model up ix.1).terminal ix.2 then _ else _) =
      Option.map _ (if (G.model up ix.1).terminal ix.2 then _ else _)
    split_ifs with ht
    · cases up with
      | nil => rfl
      | cons jy up =>
        refine congrArg some ?_
        rw [Meas.map_map]
        rfl
    · show Option.map _ (Option.map _ (G.enter up ix.1 ix.2)) =
        Option.map _ (Option.map _ (G.enter up ix.1 ix.2))
      rw [Option.map_map, Option.map_map]
      refine congrArg (fun f => Option.map f (G.enter up ix.1 ix.2)) (funext fun cμ => ?_)
      show Meas.map _ cμ.2 = Meas.map _ (Meas.map _ cμ.2)
      rw [Meas.map_map]
      rfl

/-- the copies are at the edge where the given hierarchy is.

* `H`, `A`, `Ar`, `ι`, `St`, `G`: the hierarchy (implicit)
* `s`: a situation

The result is the equation. -/
theorem copies_atEdge (s : Sit ι St) : G.copies.base.atEdge (lift s) = G.atEdge s := by
  cases s <;> rfl

/-- the robot chooses in the copies where it chooses in the given hierarchy.

* `H`, `A`, `Ar`, `ι`, `St`, `G`: the hierarchy (implicit)
* `s`: a situation

The result is the equivalence. -/
theorem copies_moves (s : Sit ι St) : G.copies.Moves (lift s) ↔ G.Moves s := by
  unfold OpenHier.Moves Moves
  rw [copies_hand, copies_atEdge]
  cases G.hand s <;> simp

/-- if no hand-over is due for a copy, and its state is not one of the last ones, the robot chooses
in the situation that the copy names.

* `H`, `A`, `Ar`, `ι`, `St`, `G`: the hierarchy (implicit)
* `z`, `s`: a list of states of copies (implicit)
* `h`: the robot chooses there

The result is `Moves` for the named situation. -/
theorem moves_whole {z : Σ n : ι × Sit ι St, St n.1} {s : Sit (ι × Sit ι St) fun n => St n.1}
    (h : G.copies.Moves (z :: s)) : G.Moves (whole (z :: s)) := by
  have ht : (G.model z.1.2 z.1.1).terminal z.2 = false := h.2
  refine ⟨?_, ht⟩
  have h1 : (if (G.model z.1.2 z.1.1).terminal z.2 then G.copies.base.exitStep z.1 z.2 s
    else G.copies.base.enterStep z.1 z.2 s) = none := h.1
  rw [ht] at h1
  have h2 : Option.map _ (Option.map _ (G.enter z.1.2 z.1.1 z.2)) = none := h1
  rw [Option.map_eq_none_iff, Option.map_eq_none_iff] at h2
  show (if (G.model z.1.2 z.1.1).terminal z.2 then _ else _) = none
  rw [ht, h2]
  rfl

/-- **The copies form a hierarchy with the usual laws**: every play ends, and the robot always has
an action.

* `H`, `A`, `Ar`, `ι`, `St`, `G`: the hierarchy (implicit)
* `hG`: its laws

The result is `OpenHier.Ok`. -/
theorem copies_ok (hG : G.Ok) : G.copies.Ok where
  hand s μ hμ s' hs' := by
    show G.rank (whole s') < G.rank (whole s)
    cases s with
    | nil => exact absurd hμ (by simp [Hierarchy.hand])
    | cons z s =>
      obtain ⟨⟨i, up⟩, x⟩ := z
      have h1 : (if (G.model up i).terminal x then G.copies.base.exitStep (i, up) x s
        else G.copies.base.enterStep (i, up) x s) = some μ := hμ
      split_ifs at h1 with ht
      · cases s with
        | nil => exact absurd h1 (by simp [Hierarchy.exitStep])
        | cons z s =>
          obtain rfl := Option.some.inj h1
          obtain ⟨x', hx', rfl⟩ := exists_of_mem_support_map' hs'
          cases up with
          | nil => exact absurd hx' (Finset.notMem_empty _)
          | cons jy up =>
            have h2 : G.hand (⟨i, x⟩ :: jy :: up) = some (Meas.map
                (fun x' => (⟨G.above (jy :: up) i, x'⟩ : Σ i, St i) :: up)
                  (G.exit (jy :: up) i x)) := by
              show (if (G.model (jy :: up) i).terminal x then _ else _) = _
              rw [ite_eq_left ht]
              rfl
            exact hG.hand _ _ h2 _ (mem_support_map (fun y y' hy =>
              eq_of_heq (Sigma.mk.inj (List.cons.inj hy).1).2) hx')
      · obtain ⟨cν, h2, rfl⟩ := Option.map_eq_some_iff.1 h1
        obtain ⟨cμ, h3, rfl⟩ := Option.map_eq_some_iff.1 h2
        obtain ⟨z', hz', rfl⟩ := exists_of_mem_support_map' hs'
        have h4 : G.hand (⟨i, x⟩ :: up) = some (Meas.map
            (fun z => (⟨cμ.1, z⟩ : Σ i, St i) :: ⟨i, x⟩ :: up) cμ.2) := by
          show (if (G.model up i).terminal x then _ else _) = _
          rw [ite_eq_right ht, h3]
          rfl
        exact hG.hand _ _ h4 _ (mem_support_map (fun y y' hy =>
          eq_of_heq (Sigma.mk.inj (List.cons.inj hy).1).2) hz')
  way n x s hs ht h y hy := hG.way ⟨n.1, x⟩ n.2 (moves_whole ⟨hs, ht⟩) h y hy
  act n x s hs ht a ha m hm := hG.act ⟨n.1, x⟩ n.2 (moves_whole ⟨hs, ht⟩) a ha m hm
  menu s hs he := by
    cases s with
    | nil => exact absurd he (by simp [Hierarchy.atEdge])
    | cons z s => exact hG.menu _ (moves_whole ⟨hs, he⟩)

/-- **The lifted situations are closed**: hand-overs and moves of the copies lead from lifted
situations to lifted ones.

* `H`, `A`, `Ar`, `ι`, `St`, `G`: the hierarchy (implicit)

The result is `OpenHier.Kept`. -/
theorem copies_closed : G.copies.Kept fun s => ∃ t, lift t = s where
  hand := by
    rintro _ μ ⟨t, rfl⟩ hμ s' hs'
    rw [copies_hand] at hμ
    obtain ⟨ν, _, rfl⟩ := Option.map_eq_some_iff.1 hμ
    obtain ⟨t', _, rfl⟩ := exists_of_mem_support_map' hs'
    exact ⟨t', rfl⟩
  way := by
    rintro ix up ⟨t, ht⟩ _ h y _
    cases t with
    | nil => exact absurd ht (by simp [lift])
    | cons jz t =>
      obtain ⟨rfl, rfl⟩ := List.cons.inj ht
      exact ⟨⟨jz.1, y.2⟩ :: t, rfl⟩
  act := by
    rintro ix up ⟨t, ht⟩ _ a _ m _
    cases t with
    | nil => exact absurd ht (by simp [lift])
    | cons jz t =>
      obtain ⟨rfl, rfl⟩ := List.cons.inj ht
      exact ⟨⟨jz.1, m.2⟩ :: t, rfl⟩

/-! ### The metric -/

/-- a behaviour of the robot, read by the copies.

* `Ar`, `ι`, `St`: the actions, the names of the models and their states (implicit)
* `p`: a behaviour in the given hierarchy

The result is a behaviour in the copies. -/
def byCopies (p : Sit ι St → Ar → ℝ) : Sit (ι × Sit ι St) (fun n => St n.1) → Ar → ℝ :=
  fun s => p (whole s)

/-- **What a person can reach**, `V_h(s)`, for a behaviour of the robot.

* `H`, `A`, `Ar`, `ι`, `St`: the types of the hierarchy (implicit)
* `G`: the hierarchy
* `p`: the behaviour
* `h`: the person
* `s`: the situation

The result is a number: the count in the copies. -/
noncomputable def V (G : ChainHier H A Ar ι St) (p : Sit ι St → Ar → ℝ) (h : H) (s : Sit ι St) :
    ℝ := G.copies.V (byCopies p) h (lift s)

/-- **The power of all**, `P(s)`, in bits.

* `H`, `A`, `Ar`, `ι`, `St`: the types of the hierarchy (implicit)
* `[Fintype H]`: finitely many persons
* `G`: the hierarchy
* `p`: the behaviour of the robot
* `s`: the situation

The result is a number: the power in the copies. -/
noncomputable def P [Fintype H] (G : ChainHier H A Ar ι St) (p : Sit ι St → Ar → ℝ)
    (s : Sit ι St) : ℝ := G.copies.P (byCopies p) (lift s)

/-- **The long-term count**, `V_L(s)`.

* `H`, `A`, `Ar`, `ι`, `St`: the types of the hierarchy (implicit)
* `[Fintype H]`: finitely many persons
* `G`: the hierarchy
* `p`: the behaviour of the robot
* `s`: the situation

The result is a number: the long-term count in the copies. -/
noncomputable def VL [Fintype H] (G : ChainHier H A Ar ι St) (p : Sit ι St → Ar → ℝ)
    (s : Sit ι St) : ℝ := G.copies.VL (byCopies p) (lift s)

/-- **The value of an action of the robot**, in bits.

* `H`, `A`, `Ar`, `ι`, `St`: the types of the hierarchy (implicit)
* `[Fintype H]`: finitely many persons
* `G`: the hierarchy
* `p`: the behaviour of the robot
* `s`: the situation
* `a`: the action

The result is a number: the value in the copies. -/
noncomputable def Q [Fintype H] (G : ChainHier H A Ar ι St) (p : Sit ι St → Ar → ℝ)
    (s : Sit ι St) (a : Ar) : ℝ := G.copies.Q (byCopies p) (lift s) a

/-- **Before a hand-over the count is the mean after it.**

* `H`, `A`, `Ar`, `ι`, `St`, `G`: the hierarchy (implicit)
* `hG`: its laws
* `p`: the behaviour of the robot
* `h`: the person
* `s`, `μ`, `hμ`: a situation and the law of its hand-over

The result is the equation. -/
theorem V_hand (hG : G.Ok) (p : Sit ι St → Ar → ℝ) (h : H) {s : Sit ι St}
    {μ : Meas ℝ (Sit ι St)} (hμ : G.hand s = some μ) : G.V p h s = Meas.expect μ (G.V p h) := by
  have e : G.copies.base.hand (lift s) = some (Meas.map lift μ) := by
    rw [copies_hand, hμ]
    rfl
  rw [V, OpenHier.V_hand (copies_ok hG) _ h e, Meas.expect_map]
  rfl

/-- **At the end the count is the given value.**

* `H`, `A`, `Ar`, `ι`, `St`, `G`: the hierarchy (implicit)
* `p`: the behaviour of the robot
* `h`: the person
* `s`, `hs`, `he`: a situation at the end, without a hand-over

The result is the equation. -/
theorem V_edge (p : Sit ι St → Ar → ℝ) (h : H) {s : Sit ι St} (hs : G.hand s = none)
    (he : G.atEdge s = true) : G.V p h s = G.edgeV h s := by
  rw [V, OpenHier.V_edge _ h (by rw [copies_hand, hs]; rfl) (by rw [copies_atEdge, he])]
  exact congrArg (G.edgeV h) (whole_lift s)

/-- **Before a move the count is 1 plus the terms of the waypoints**, with the laws of the chain
above the model.

* `H`, `A`, `Ar`, `ι`, `St`, `G`: the hierarchy (implicit)
* `hG`: its laws
* `p`: the behaviour of the robot
* `h`: the person
* `ix`, `up`, `hs`: a situation where the robot chooses

The result is the equation. -/
theorem V_move (hG : G.Ok) (p : Sit ι St → Ar → ℝ) (h : H) {ix : Σ i, St i} {up : Sit ι St}
    (hs : G.Moves (ix :: up)) : G.V p h (ix :: up) = 1 + ∑ y ∈ (G.model up ix.1).ways h ix.2,
      termReal G.par.ζ ((G.model up ix.1).wayW h y / G.par.p₀)
        (∑ a ∈ (G.model up ix.1).robotMenu ix.2, p (ix :: up) a *
          Meas.expect (G.aimOf up ix.1 h ix.2 y a) (expFactor G.par.ωH)) *
        G.V p h ((⟨ix.1, y.2⟩ : Σ i, St i) :: up) := by
  have h1 := (copies_moves (ix :: up)).2 hs
  exact OpenHier.V_move (copies_ok hG) (byCopies p) h (ix := ⟨(ix.1, up), ix.2⟩) (up := lift up)
    h1.1 h1.2

/-- **The power of all from the counts.**

* `H`, `A`, `Ar`, `ι`, `St`, `G`: the hierarchy (implicit)
* `[Fintype H]`: finitely many persons
* `p`: the behaviour of the robot
* `s`: the situation

The result is the equation. -/
theorem P_eq [Fintype H] (p : Sit ι St → Ar → ℝ) (s : Sit ι St) :
    G.P p s = levelP G.par.ξ G.humans fun h => levelI G.par.ζ (G.V p h s) :=
  OpenHier.P_eq (N := G.copies) _ _

/-- **Before a hand-over the long-term count is the mean after it.**

* `H`, `A`, `Ar`, `ι`, `St`, `G`: the hierarchy (implicit)
* `[Fintype H]`: finitely many persons
* `hG`: the laws of the hierarchy
* `p`: the behaviour of the robot
* `s`, `μ`, `hμ`: a situation and the law of its hand-over

The result is the equation. -/
theorem VL_hand [Fintype H] (hG : G.Ok) (p : Sit ι St → Ar → ℝ) {s : Sit ι St}
    {μ : Meas ℝ (Sit ι St)} (hμ : G.hand s = some μ) : G.VL p s = Meas.expect μ (G.VL p) := by
  have e : G.copies.base.hand (lift s) = some (Meas.map lift μ) := by
    rw [copies_hand, hμ]
    rfl
  rw [VL, OpenHier.VL_hand (copies_ok hG) _ e, Meas.expect_map]
  rfl

/-- **At the end the long-term count is the given value.**

* `H`, `A`, `Ar`, `ι`, `St`, `G`: the hierarchy (implicit)
* `[Fintype H]`: finitely many persons
* `p`: the behaviour of the robot
* `s`, `hs`, `he`: a situation at the end, without a hand-over

The result is the equation. -/
theorem VL_edge [Fintype H] (p : Sit ι St → Ar → ℝ) {s : Sit ι St} (hs : G.hand s = none)
    (he : G.atEdge s = true) : G.VL p s = G.edgeVL s := by
  rw [VL, OpenHier.VL_edge _ (by rw [copies_hand, hs]; rfl) (by rw [copies_atEdge, he])]
  exact congrArg G.edgeVL (whole_lift s)

/-- **Before a move the long-term count** is the mean over the robot's action and the move: the
powerlessness for the time of the move, and the discounted count after it.

* `H`, `A`, `Ar`, `ι`, `St`, `G`: the hierarchy (implicit)
* `[Fintype H]`: finitely many persons
* `hG`: the laws of the hierarchy
* `p`: the behaviour of the robot
* `ix`, `up`, `hs`: a situation where the robot chooses

The result is the equation. -/
theorem VL_move [Fintype H] (hG : G.Ok) (p : Sit ι St → Ar → ℝ) {ix : Σ i, St i} {up : Sit ι St}
    (hs : G.Moves (ix :: up)) : G.VL p (ix :: up) = ∑ a ∈ (G.model up ix.1).robotMenu ix.2,
      p (ix :: up) a * Meas.expect ((G.model up ix.1).moveLawOf ix.2 a) fun m =>
        (2 : ℝ) ^ (-(G.par.η * G.P p (ix :: up))) * stayExp G.par.ωr m.1 +
          expFactor G.par.ωr m.1 * G.VL p ((⟨ix.1, m.2⟩ : Σ i, St i) :: up) := by
  have h1 := (copies_moves (ix :: up)).2 hs
  exact OpenHier.VL_move (copies_ok hG) (byCopies p) (ix := ⟨(ix.1, up), ix.2⟩) (up := lift up)
    h1.1 h1.2

/-- **The value of an action** is the long-term level that it can be expected to lead to.

* `H`, `A`, `Ar`, `ι`, `St`, `G`: the hierarchy (implicit)
* `[Fintype H]`: finitely many persons
* `hG`: the laws of the hierarchy
* `p`: the behaviour of the robot
* `ix`, `up`: the situation
* `a`: the action

The result is the equation. -/
theorem Q_eq [Fintype H] (hG : G.Ok) (p : Sit ι St → Ar → ℝ) (ix : Σ i, St i) (up : Sit ι St)
    (a : Ar) : G.Q p (ix :: up) a = levelL G.par.η
      (Meas.expect ((G.model up ix.1).moveLawOf ix.2 a) fun m =>
        G.VL p ((⟨ix.1, m.2⟩ : Σ i, St i) :: up)) :=
  OpenHier.Q_eq (copies_ok hG) (byCopies p) ⟨(ix.1, up), ix.2⟩ (lift up) a

/-! ### The soft rule -/

/-- **The robot follows the soft rule**, with the values of the actions that this behaviour has.

* `H`, `A`, `Ar`, `ι`, `St`: the types of the hierarchy (implicit)
* `[Fintype H]`: finitely many persons
* `G`: the hierarchy
* `p`: the behaviour

The result is a proposition. -/
def Consistent [Fintype H] (G : ChainHier H A Ar ι St) (p : Sit ι St → Ar → ℝ) : Prop :=
  ∀ s, G.Moves s → ∀ a, p s a = softRule (G.menuAt s) G.par.β (G.Q p s) a

/-- a behaviour fits the soft rule if and only if the copies follow it in all lifted situations.

* `H`, `A`, `Ar`, `ι`, `St`, `G`: the hierarchy (implicit)
* `[Fintype H]`: finitely many persons
* `p`: the behaviour (implicit)

The result is the equivalence. -/
theorem consistent_copies [Fintype H] {p : Sit ι St → Ar → ℝ} :
    G.Consistent p ↔ G.copies.ConsistentOn (fun s => ∃ t, lift t = s) (byCopies p) := by
  have e : ∀ s, G.copies.base.menuAt (lift s) = G.menuAt s := fun s => by cases s <;> rfl
  constructor
  · rintro h _ ⟨t, rfl⟩ hm a
    rw [e]
    show p (whole (lift t)) a = _
    rw [whole_lift]
    exact h t ((copies_moves t).1 hm) a
  · intro h s hs a
    have h1 := h (lift s) ⟨s, rfl⟩ ((copies_moves s).2 hs) a
    rw [e] at h1
    have h2 : p (whole (lift s)) a = _ := h1
    rwa [whole_lift] at h2

/-- **Exactly one behaviour of the robot fits the soft rule**, though every law may depend on the
place where a model was entered.

* `H`, `A`, `Ar`, `ι`, `St`, `G`: the hierarchy (implicit)
* `[Fintype H]`: finitely many persons
* `hG`: the laws of the hierarchy

The result is a behaviour that fits, and every other one that fits agrees with it wherever the robot
chooses. -/
theorem consistent_exactly_one [Fintype H] (hG : G.Ok) :
    ∃ p, G.Consistent p ∧ ∀ p', G.Consistent p' → ∀ s, G.Moves s → p' s = p s := by
  obtain ⟨p₀, h0, -⟩ := OpenHier.consistent_exactly_one (copies_ok hG)
  have h1 : G.Consistent fun s => p₀ (lift s) := by
    rw [consistent_copies, consistentOn_iff (copies_ok hG) copies_closed h0]
    rintro _ ⟨t, rfl⟩ _
    show p₀ (lift (whole (lift t))) = _
    rw [whole_lift]
  refine ⟨_, h1, fun p' hp' s hs => ?_⟩
  have h2 := consistentOn_unique (copies_ok hG) copies_closed (consistent_copies.1 hp')
    (consistent_copies.1 h1) (lift s) ⟨s, rfl⟩ ((copies_moves s).2 hs)
  have h3 : p' (whole (lift s)) = p₀ (lift (whole (lift s))) := h2
  rwa [whole_lift] at h3

/-! ### Laws that do not read the chain -/

/-- **An ordinary hierarchy is one whose laws do not read the chain.**

* `H`, `A`, `Ar`, `ι`, `St`: the types of the hierarchy (implicit)
* `N`: an ordinary hierarchy

The result is the same hierarchy as a `ChainHier`. -/
def ofOpen (N : OpenHier H A Ar ι St) : ChainHier H A Ar ι St where
  model _ := N.base.model
  root := N.base.root
  above _ := N.base.parent
  enter _ := N.base.enter
  exit _ := N.base.exit
  aimOf _ := N.aimOf
  humans := N.base.humans
  rank := N.base.rank
  par := N.par
  edgeV := N.edgeV
  edgeVL := N.edgeVL

variable {N : OpenHier H A Ar ι St}

/-- the hand-overs are the same.

* `H`, `A`, `Ar`, `ι`, `St`, `N`: an ordinary hierarchy (implicit)
* `s`: a situation

The result is the equation. -/
theorem hand_ofOpen (s : Sit ι St) : (ofOpen N).hand s = N.base.hand s := by
  match s with
  | [] => rfl
  | _ :: [] => rfl
  | _ :: _ :: _ => rfl

/-- the edge is the same.

* `H`, `A`, `Ar`, `ι`, `St`, `N`: an ordinary hierarchy (implicit)
* `s`: a situation

The result is the equation. -/
theorem atEdge_ofOpen (s : Sit ι St) : (ofOpen N).atEdge s = N.base.atEdge s := by cases s <;> rfl

/-- the robot chooses in the same situations.

* `H`, `A`, `Ar`, `ι`, `St`, `N`: an ordinary hierarchy (implicit)
* `s`: a situation

The result is the equivalence. -/
theorem moves_ofOpen (s : Sit ι St) : (ofOpen N).Moves s ↔ N.Moves s := by
  rw [Moves, OpenHier.Moves, hand_ofOpen, atEdge_ofOpen]

/-- the laws are the same.

* `H`, `A`, `Ar`, `ι`, `St`, `N`: an ordinary hierarchy (implicit)
* `hN`: its laws

The result is `ChainHier.Ok`. -/
theorem ok_ofOpen (hN : N.Ok) : (ofOpen N).Ok where
  hand s μ hμ := hN.hand s μ ((hand_ofOpen s).symm.trans hμ)
  way ix up hs h y hy :=
    hN.way ix.1 ix.2 up ((moves_ofOpen _).1 hs).1 ((moves_ofOpen _).1 hs).2 h y hy
  act ix up hs a ha m hm :=
    hN.act ix.1 ix.2 up ((moves_ofOpen _).1 hs).1 ((moves_ofOpen _).1 hs).2 a ha m hm
  menu s hs := by
    have h1 := hN.menu s ((moves_ofOpen s).1 hs).1 ((moves_ofOpen s).1 hs).2
    cases s with
    | nil => exact h1
    | cons ix up => exact h1

/-- **The count is that of the given hierarchy**, if no law reads the chain.

* `H`, `A`, `Ar`, `ι`, `St`, `N`: an ordinary hierarchy (implicit)
* `hN`: its laws
* `p`: the behaviour of the robot
* `h`: the person
* `s`: the situation

The result is the equation. -/
theorem V_ofOpen (hN : N.Ok) (p : Sit ι St → Ar → ℝ) (h : H) (s : Sit ι St) :
    (ofOpen N).V p h s = N.V p h s := by
  induction hk : N.base.rank s using Nat.strong_induction_on generalizing s with
  | _ k ih =>
    cases hμ : N.base.hand s with
    | some μ =>
      rw [V_hand (ok_ofOpen hN) p h ((hand_ofOpen s).trans hμ), OpenHier.V_hand hN p h hμ]
      exact Meas.expect_congr fun s' hs' => ih _ (hk ▸ hN.hand s μ hμ s' hs') s' rfl
    | none =>
      cases he : N.base.atEdge s with
      | true =>
        rw [V_edge p h ((hand_ofOpen s).trans hμ) ((atEdge_ofOpen s).trans he),
          OpenHier.V_edge p h hμ he]
        rfl
      | false =>
        cases s with
        | nil => exact absurd he (by simp [Hierarchy.atEdge])
        | cons ix up =>
          rw [V_move (ok_ofOpen hN) p h ((moves_ofOpen _).2 ⟨hμ, he⟩),
            OpenHier.V_move hN p h hμ he]
          refine congrArg (1 + ·) (Finset.sum_congr rfl fun y hy => ?_)
          rw [ih _ (hk ▸ hN.way ix.1 ix.2 up hμ he h y hy) _ rfl]
          rfl

/-- **The long-term count is that of the given hierarchy**, if no law reads the chain.

* `H`, `A`, `Ar`, `ι`, `St`, `N`: an ordinary hierarchy (implicit)
* `[Fintype H]`: finitely many persons
* `hN`: the laws of the hierarchy
* `p`: the behaviour of the robot
* `s`: the situation

The result is the equation. -/
theorem VL_ofOpen [Fintype H] (hN : N.Ok) (p : Sit ι St → Ar → ℝ) (s : Sit ι St) :
    (ofOpen N).VL p s = N.VL p s := by
  induction hk : N.base.rank s using Nat.strong_induction_on generalizing s with
  | _ k ih =>
    cases hμ : N.base.hand s with
    | some μ =>
      rw [VL_hand (ok_ofOpen hN) p ((hand_ofOpen s).trans hμ), OpenHier.VL_hand hN p hμ]
      exact Meas.expect_congr fun s' hs' => ih _ (hk ▸ hN.hand s μ hμ s' hs') s' rfl
    | none =>
      cases he : N.base.atEdge s with
      | true =>
        rw [VL_edge p ((hand_ofOpen s).trans hμ) ((atEdge_ofOpen s).trans he),
          OpenHier.VL_edge p hμ he]
        rfl
      | false =>
        cases s with
        | nil => exact absurd he (by simp [Hierarchy.atEdge])
        | cons ix up =>
          have e : (ofOpen N).P p (ix :: up) = N.P p (ix :: up) := by
            rw [P_eq, OpenHier.P_eq]
            exact congrArg (levelP N.par.ξ N.base.humans) (funext fun h =>
              congrArg (levelI N.par.ζ) (V_ofOpen hN p h _))
          rw [VL_move (ok_ofOpen hN) p ((moves_ofOpen _).2 ⟨hμ, he⟩),
            OpenHier.VL_move hN p hμ he, e]
          refine Finset.sum_congr rfl fun a ha => congrArg _ (Meas.expect_congr fun m hm => ?_)
          rw [ih _ (hk ▸ hN.act ix.1 ix.2 up hμ he a ha m hm) _ rfl]
          rfl

/-- **The soft rule is that of the given hierarchy**, if no law reads the chain.

* `H`, `A`, `Ar`, `ι`, `St`, `N`: an ordinary hierarchy (implicit)
* `[Fintype H]`: finitely many persons
* `hN`: the laws of the hierarchy
* `p`: the behaviour of the robot

The result is the equivalence. -/
theorem consistent_ofOpen [Fintype H] (hN : N.Ok) (p : Sit ι St → Ar → ℝ) :
    (ofOpen N).Consistent p ↔ N.Consistent p := by
  rw [← consistentOn_univ]
  have e : ∀ s, (ofOpen N).menuAt s = N.base.menuAt s := fun s => by cases s <;> rfl
  have q : ∀ s, N.Moves s → ∀ a, (ofOpen N).Q p s a = N.Q p s a := fun s hs a => by
    cases s with
    | nil => exact absurd hs.2 (by simp [Hierarchy.atEdge])
    | cons ix up =>
      rw [Q_eq (ok_ofOpen hN), OpenHier.Q_eq hN]
      exact congrArg (levelL N.par.η) (Meas.expect_congr fun m _ => VL_ofOpen hN p _)
  constructor
  · intro h s _ hs a
    rw [h s ((moves_ofOpen s).2 hs) a, e]
    exact softRule_on (fun c _ => q s hs c) a
  · intro h s hs a
    rw [h s trivial ((moves_ofOpen s).1 hs) a, e]
    exact softRule_on (fun c _ => (q s ((moves_ofOpen s).1 hs) c).symm) a

end ChainHier

end SafeAgents
