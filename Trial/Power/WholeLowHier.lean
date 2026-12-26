import Trial.Power.CompoundLow
import Trial.Power.CompoundSound
import Trial.Power.WholeLowSat

/-!
# Trial: long-term powers on hierarchies, and the rule for one move

Definitions for review (plan rule 37). The axioms (L1) to (L6) of `WholeLowRule.lean` speak of one
move. This file connects them to the hierarchies of `Compound.lean`.

* **A long-term power** (`HierLong`): for every hierarchy, every present power at its situations
  and every continuation value at its edge, a value at each situation. The present power is an
  argument, so nothing about the levels below `L` is assumed.
* **The next step of the compound model** (`Hierarchy.nextLaw`): the joint law of the wait and of
  the next situation. At a settled situation it is the move of the finest model under `π⁰_H` and
  `π_r`; a hand-over is a chance move that takes no time.
* **(L0), local** (`HasRule`): at the edge the long-term power is the continuation value; at every
  other situation it is a function `R` of the present power and of the joint law of the wait and
  of the long-term power at the next situation. So *the metric's own value at a cut is all that is
  needed*. `R` is the rule for one move, and (L1) to (L6) are axioms on `R`.
* `HasRule.unique`: a rule determines the long-term power on every hierarchy. `ruleLong`,
  `hasRule_ruleLong`: every rule belongs to a long-term power.

That the rule is determined by the long-term power, because all data of one move occur, is in
`WholeLowReal.lean`; the theorem on hierarchies is in `WholeLowMetric.lean`.

**Which hierarchies.** Everything is asked for hierarchies with rank laws, sound data and waits
that are not negative (`Hierarchy.Timed`).

**Status**: definitions for review; every theorem is proved in Lean, with the standard axioms only.
-/

namespace SafeAgents

variable {D H A Ar ι : Type} {St : ι → Type}

namespace Hierarchy

/-! ### The next step of the compound model -/

/-- the moves of the finest model under `π⁰_H` and `π_r`, as steps of the compound model before any
hand-over: the joint law of the wait and of the chain with the landing in place of the state.

* `D`, `H`, `A`, `Ar`, `ι`, `St`: as in `Hierarchy` (implicit)
* `Hy`: the hierarchy
* the last argument: the situation

The result is a law on the pairs (wait, situation); 0 for the empty list, which is no situation. -/
noncomputable def moveStep (Hy : Hierarchy ℝ D H A Ar ι St) : Sit ι St → Meas ℝ (D × Sit ι St)
  | [] => 0
  | ix :: up => Meas.map (fun m => (m.1, (⟨ix.1, m.2⟩ : Σ i, St i) :: up))
      ((Hy.model ix.1).moveLaw ix.2)

/-- **The next step of the compound model**: the joint law of the wait and of the next situation. A
hand-over takes no time; at a settled situation the finest model moves (`moveStep`).

* `D`, `H`, `A`, `Ar`, `ι`, `St`: as in `Hierarchy` (implicit)
* `[Zero D]`: the wait 0 of a hand-over
* `Hy`: the hierarchy
* `s`: the situation

The result is a law on the pairs (wait, situation). -/
noncomputable def nextLaw [Zero D] (Hy : Hierarchy ℝ D H A Ar ι St) (s : Sit ι St) :
    Meas ℝ (D × Sit ι St) :=
  (Hy.hand s).elim (Hy.moveStep s) fun μ => Meas.map (fun s' => (0, s')) μ

/-- **At the edge**: the situation is settled and the state of its finest model is terminal, so the
model says nothing about what comes next.

* `D`, `H`, `A`, `Ar`, `ι`, `St`: as in `Hierarchy` (implicit)
* `Hy`: the hierarchy
* `s`: the situation

The result is a proposition. -/
def IsEdge (Hy : Hierarchy ℝ D H A Ar ι St) (s : Sit ι St) : Prop :=
  Hy.hand s = none ∧ Hy.atEdge s = true

/-- **The data of one step**: the joint law of the wait and of the value `v` at the next situation.

* `D`, `H`, `A`, `Ar`, `ι`, `St`: as in `Hierarchy` (implicit)
* `[Zero D]`: the wait 0 of a hand-over
* `Hy`: the hierarchy
* `v`: the value of each situation
* `s`: the situation

The result is a law on the pairs (wait, value). -/
noncomputable def nextData [Zero D] (Hy : Hierarchy ℝ D H A Ar ι St) (v : Sit ι St → ℝ)
    (s : Sit ι St) : Meas ℝ (D × ℝ) :=
  Meas.map (fun m => (m.1, v m.2)) (Hy.nextLaw s)

/-- **The hierarchies on which the axioms on long-term power are read**: rank laws, sound data, and
no negative wait.

* `D`, `H`, `A`, `Ar`, `ι`, `St`: as in `Hierarchy` (implicit)
* `[Zero D]`, `[LE D]`: the durations, with 0 and an order
* `Hy`: the hierarchy

The result is a proposition, the conjunction of the fields. -/
structure Timed [Zero D] [LE D] (Hy : Hierarchy ℝ D H A Ar ι St) : Prop where
  /-- hand-overs and moves aimed at a waypoint lower the ranks -/
  lawful : Hy.Lawful
  /-- the data of the models, the numbers of humans, and the entry and exit laws are sound -/
  sound : Hy.Sound
  /-- the moves under `π⁰_H` lower the rank -/
  flow : Hy.FlowLaw
  /-- no wait of a move is negative -/
  wait_nonneg : ∀ i x, (Hy.model i).terminal x = false →
    ∀ m ∈ ((Hy.model i).moveLaw x).support, 0 ≤ m.1

/-- the next step at a hand-over.

* `D`, `H`, `A`, `Ar`, `ι`, `St`: as in `Hierarchy` (implicit)
* `[Zero D]`: the wait 0 of a hand-over
* `Hy`: the hierarchy
* `s`: the situation (implicit)
* `μ`: the law of the hand-over (implicit)
* `h`: the hand-over at `s` has the law `μ`

The result is `Hy.nextLaw s = Meas.map (fun s' => (0, s')) μ`. -/
theorem nextLaw_hand [Zero D] (Hy : Hierarchy ℝ D H A Ar ι St) {s : Sit ι St}
    {μ : Meas ℝ (Sit ι St)} (h : Hy.hand s = some μ) :
    Hy.nextLaw s = Meas.map (fun s' => (0, s')) μ := by
  rw [nextLaw, h]
  rfl

/-- the next step at a settled situation.

* `D`, `H`, `A`, `Ar`, `ι`, `St`: as in `Hierarchy` (implicit)
* `[Zero D]`: the wait 0 of a hand-over
* `Hy`: the hierarchy
* `ix`: the state of the finest model (implicit)
* `up`: the chain above (implicit)
* `h`: the situation is settled

The result is the law of the move, with the landing in place of the state. -/
theorem nextLaw_move [Zero D] (Hy : Hierarchy ℝ D H A Ar ι St) {ix : Σ i, St i} {up : Sit ι St}
    (h : Hy.hand (ix :: up) = none) : Hy.nextLaw (ix :: up) =
      Meas.map (fun m => (m.1, (⟨ix.1, m.2⟩ : Σ i, St i) :: up))
        ((Hy.model ix.1).moveLaw ix.2) := by
  rw [nextLaw, h]
  rfl

/-- **What the next step is, off the edge**: it is a hand-over, or a move from a state of the finest
model that is not terminal. A device for case distinctions.

* `D`, `H`, `A`, `Ar`, `ι`, `St`: as in `Hierarchy` (implicit)
* `Hy`: the hierarchy (implicit)
* `s`: the situation (implicit)
* `h`: it is not at the edge

The result is that alternative. -/
theorem hand_or_move {Hy : Hierarchy ℝ D H A Ar ι St} {s : Sit ι St} (h : ¬ Hy.IsEdge s) :
    (∃ μ, Hy.hand s = some μ) ∨
    ∃ ix up, s = ix :: up ∧ Hy.hand (ix :: up) = none ∧ (Hy.model ix.1).terminal ix.2 = false := by
  cases hμ : Hy.hand s with
  | some μ => exact Or.inl ⟨μ, rfl⟩
  | none =>
    cases s with
    | nil => exact absurd ⟨hμ, rfl⟩ h
    | cons ix up =>
      refine Or.inr ⟨ix, up, rfl, hμ, ?_⟩
      cases ht : (Hy.model ix.1).terminal ix.2 with
      | false => rfl
      | true => exact absurd ⟨hμ, ht⟩ h

variable [Zero D] [LE D] {Hy : Hierarchy ℝ D H A Ar ι St}

/-- the next step off the edge is a probability without negative waits, and it lowers the rank.

* `[Zero D]`, `[LE D]`: the 0 of `D`; the order of `D`
* `D`, `H`, `A`, `Ar`, `ι`, `St`: as in `Hierarchy` (implicit)
* `Hy`: the hierarchy (implicit)
* `hT`: it is timed
* `h0`: the wait 0 is not negative
* `s`: the situation (implicit)
* `h`: it is not at the edge

The result is the conjunction of the three facts. -/
theorem Timed.nextLaw_spec (hT : Hy.Timed) (h0 : (0 : D) ≤ 0) {s : Sit ι St} (h : ¬ Hy.IsEdge s) :
    Meas.IsProb (Hy.nextLaw s) ∧
      ∀ m ∈ (Hy.nextLaw s).support, 0 ≤ m.1 ∧ Hy.rank m.2 < Hy.rank s := by
  rcases hand_or_move h with ⟨μ, hμ⟩ | ⟨ix, up, rfl, hn, ht⟩
  · rw [Hy.nextLaw_hand hμ]
    refine ⟨(hT.sound.hand_prob hμ).map _, fun m hm => ?_⟩
    obtain ⟨s', hs', rfl⟩ := WholeLow.exists_of_mem_support_map hm
    exact ⟨h0, hT.lawful.hand s μ hμ s' hs'⟩
  · rw [Hy.nextLaw_move hn]
    refine ⟨((hT.sound.model ix.1).move_prob ix.2 ht).map _, fun m hm => ?_⟩
    obtain ⟨n, hn', rfl⟩ := WholeLow.exists_of_mem_support_map hm
    exact ⟨hT.wait_nonneg ix.1 ix.2 ht n hn', hT.flow ix.1 ix.2 up hn ht n hn'⟩

/-- the data of one step off the edge are the law of a move.

* `[Zero D]`, `[LE D]`: the 0 of `D`; the order of `D`
* `D`, `H`, `A`, `Ar`, `ι`, `St`: as in `Hierarchy` (implicit)
* `Hy`: the hierarchy (implicit)
* `hT`: it is timed
* `h0`: the wait 0 is not negative
* `v`: the value of each situation
* `s`: the situation (implicit)
* `h`: it is not at the edge

The result is `IsMoveLaw (Hy.nextData v s)`. -/
theorem Timed.isMoveLaw_nextData (hT : Hy.Timed) (h0 : (0 : D) ≤ 0) (v : Sit ι St → ℝ)
    {s : Sit ι St} (h : ¬ Hy.IsEdge s) : WholeLow.IsMoveLaw (Hy.nextData v s) where
  prob := (hT.nextLaw_spec h0 h).1.map _
  wait_nonneg m hm := by
    obtain ⟨n, hn, rfl⟩ := WholeLow.exists_of_mem_support_map hm
    exact ((hT.nextLaw_spec h0 h).2 n hn).1

/-- the data of one step off the edge read the values at situations of lower rank only.

* `[Zero D]`, `[LE D]`: the 0 of `D`; the order of `D`
* `D`, `H`, `A`, `Ar`, `ι`, `St`: as in `Hierarchy` (implicit)
* `Hy`: the hierarchy (implicit)
* `hT`: it is timed
* `h0`: the wait 0 is not negative
* `v`, `v'`: two values of the situations (implicit)
* `s`: the situation (implicit)
* `h`: it is not at the edge
* `hv`: the two values agree at the situations of lower rank

The result is `Hy.nextData v s = Hy.nextData v' s`. -/
theorem Timed.nextData_congr (hT : Hy.Timed) (h0 : (0 : D) ≤ 0) {v v' : Sit ι St → ℝ}
    {s : Sit ι St} (h : ¬ Hy.IsEdge s) (hv : ∀ s', Hy.rank s' < Hy.rank s → v s' = v' s') :
    Hy.nextData v s = Hy.nextData v' s :=
  WholeLow.map_congr fun m hm => by rw [hv m.2 ((hT.nextLaw_spec h0 h).2 m hm).2]

end Hierarchy

/-! ### Long-term powers -/

/-- **A long-term power on hierarchies**: for every hierarchy (over any tree and any states), every
present power at its situations and every continuation value at its edge, a value at each
situation.

* `D`: the durations
* `H`: the labels of the human players
* `A`, `Ar`: the humans' and the robot's actions

The result is the type of such functions; the arguments are the tree, the states, the hierarchy,
the present power, the continuation value and the situation. -/
def HierLong (D H A Ar : Type) : Type 1 :=
  ∀ (ι : Type) (St : ι → Type), Hierarchy ℝ D H A Ar ι St → (Sit ι St → ℝ) → (Sit ι St → ℝ) →
    Sit ι St → ℝ

namespace WholeLow

/-- **(L0), local: the long-term power `L` has the rule `R` for one move.** At the edge `L` is the
continuation value; elsewhere `L(s) = R(P(s), law of (D, L(s′)))`, with the wait `D` and the next
situation `s′` of the compound model. In words: the long-term power at the next situations is all
that is needed of what comes after them.

* `D`, `H`, `A`, `Ar`: as in `HierLong` (implicit)
* `[Zero D]`, `[LE D]`: the durations, with 0 and an order
* `L`: the long-term power
* `R`: the rule

The result is a proposition, the conjunction of the fields. -/
structure HasRule [Zero D] [LE D] (L : HierLong D H A Ar) (R : MoveRule D) : Prop where
  /-- at the edge the long-term power is the continuation value -/
  edge : ∀ (ι : Type) (St : ι → Type) (Hy : Hierarchy ℝ D H A Ar ι St), Hy.Timed →
    ∀ (pow Lbar : Sit ι St → ℝ) (s : Sit ι St), Hy.IsEdge s → L ι St Hy pow Lbar s = Lbar s
  /-- elsewhere it is the rule at the present power and at the data of the next step -/
  step : ∀ (ι : Type) (St : ι → Type) (Hy : Hierarchy ℝ D H A Ar ι St), Hy.Timed →
    ∀ (pow Lbar : Sit ι St → ℝ) (s : Sit ι St), ¬ Hy.IsEdge s →
      L ι St Hy pow Lbar s = R (pow s) (Hy.nextData (L ι St Hy pow Lbar) s)

section Rule

variable [Zero D] [LE D]

/-- **A rule determines the values on a hierarchy**: a function on the situations that is the
continuation value at the edge and follows the rule elsewhere is unique.

* `[Zero D]`, `[LE D]`: the 0 of `D`; the order of `D`
* `D`, `H`, `A`, `Ar`, `ι`, `St`: as in `Hierarchy` (implicit)
* `h0`: the wait 0 is not negative
* `R`: the rule
* `Hy`: the hierarchy (implicit)
* `hT`: it is timed
* `pow`: the present power
* `Lbar`: the continuation value
* `v`, `w`: two such functions (implicit)
* `hv`, `hw`: at the edge they are the continuation value
* `hv'`, `hw'`: elsewhere they follow the rule

The result is `v = w`. -/
theorem eq_of_rule (h0 : (0 : D) ≤ 0) (R : MoveRule D) {Hy : Hierarchy ℝ D H A Ar ι St}
    (hT : Hy.Timed) (pow Lbar : Sit ι St → ℝ) {v w : Sit ι St → ℝ}
    (hv : ∀ s, Hy.IsEdge s → v s = Lbar s)
    (hv' : ∀ s, ¬ Hy.IsEdge s → v s = R (pow s) (Hy.nextData v s))
    (hw : ∀ s, Hy.IsEdge s → w s = Lbar s)
    (hw' : ∀ s, ¬ Hy.IsEdge s → w s = R (pow s) (Hy.nextData w s)) : v = w := by
  funext s
  induction hn : Hy.rank s using Nat.strong_induction_on generalizing s with
  | _ n ih =>
    by_cases hs : Hy.IsEdge s
    · rw [hv s hs, hw s hs]
    · rw [hv' s hs, hw' s hs, hT.nextData_congr h0 hs fun s' hs' => ih _ (hn ▸ hs') s' rfl]

/-- two long-term powers with the same rule agree on every timed hierarchy.

* `[Zero D]`, `[LE D]`: the 0 of `D`; the order of `D`
* `D`, `H`, `A`, `Ar`, `ι`, `St`: as in `Hierarchy` (implicit)
* `h0`: the wait 0 is not negative
* `L`, `L'`: the two long-term powers (implicit)
* `R`: the rule (implicit)
* `h`, `h'`: both have the rule `R`
* `Hy`: the hierarchy (implicit)
* `hT`: it is timed
* `pow`: the present power
* `Lbar`: the continuation value

The result is the equality of the two functions on the situations. -/
theorem HasRule.unique (h0 : (0 : D) ≤ 0) {L L' : HierLong D H A Ar} {R : MoveRule D}
    (h : HasRule L R) (h' : HasRule L' R) {Hy : Hierarchy ℝ D H A Ar ι St} (hT : Hy.Timed)
    (pow Lbar : Sit ι St → ℝ) : L ι St Hy pow Lbar = L' ι St Hy pow Lbar :=
  eq_of_rule h0 R hT pow Lbar (h.edge ι St Hy hT pow Lbar) (h.step ι St Hy hT pow Lbar)
    (h'.edge ι St Hy hT pow Lbar) (h'.step ι St Hy hT pow Lbar)

open Classical in
/-- **The long-term power of a rule**: the recursion on the rank of the situations.

* `D`, `H`, `A`, `Ar`: as in `HierLong` (implicit)
* `[Zero D]`: the wait 0 of a hand-over
* `R`: the rule

The result is a long-term power (`hasRule_ruleLong`). -/
noncomputable def ruleLong {D : Type} [Zero D] (R : MoveRule D) : HierLong D H A Ar :=
  fun _ _ Hy pow Lbar => rankFix Hy.rank
    (fun s v => if Hy.IsEdge s then Lbar s else R (pow s) (Hy.nextData v s)) fun _ => 0

/-- **Every rule belongs to a long-term power.** So whatever is shown about rules for one move,
the independence of the axioms for example, holds for long-term powers on hierarchies.

* `[Zero D]`, `[LE D]`: the 0 of `D`; the order of `D`
* `D`, `H`, `A`, `Ar`: as in `HierLong` (implicit)
* `h0`: the wait 0 is not negative
* `R`: the rule

The result is `HasRule (ruleLong R) R`. -/
theorem hasRule_ruleLong (h0 : (0 : D) ≤ 0) (R : MoveRule D) :
    HasRule (ruleLong R : HierLong D H A Ar) R := by
  classical
  have key : ∀ (ι : Type) (St : ι → Type) (Hy : Hierarchy ℝ D H A Ar ι St), Hy.Timed →
      ∀ (pow Lbar : Sit ι St → ℝ) (s : Sit ι St),
        (ruleLong R : HierLong D H A Ar) ι St Hy pow Lbar s = if Hy.IsEdge s then Lbar s
        else R (pow s) (Hy.nextData ((ruleLong R : HierLong D H A Ar) ι St Hy pow Lbar) s) :=
    fun ι St Hy hT pow Lbar s => rankFix_eq (fun s v v' hv => by
      by_cases hs : Hy.IsEdge s
      · simp only [ite_eq_left hs]
      · simp only [ite_eq_right hs]
        rw [hT.nextData_congr h0 hs hv]) _ s
  exact ⟨fun ι St Hy hT pow Lbar s hs => by rw [key ι St Hy hT, ite_eq_left hs],
    fun ι St Hy hT pow Lbar s hs => by rw [key ι St Hy hT, ite_eq_right hs]⟩

end Rule

end WholeLow

end SafeAgents
