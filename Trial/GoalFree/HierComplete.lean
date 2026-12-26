import Trial.GoalFree.HierOutlook
import Trial.Power.RandMetricSure

/-!
# Trial: the complete metric on hierarchies of models, characterised without goals

The metric of the published note is defined on hierarchies of models: every wait may have any law, a
situation may hand over to a finer or a coarser model, and the coarsest model stops at an edge. Here
its values at the edge are given by prospects, one for each player and each situation there.

* `HierAxioms Φ R`: **the axioms**; none of them names a goal. The five axioms on the power of one
  human, read off a prospect (`ProspectAxioms`); four axioms on groups (`PeopleAxioms`,
  `AxiomPeopleNoComp`); the axioms on the rule for one move with a random time (`LowAxiomsUnit`,
  `AxiomLawOnly`).
* `OutlookMetric`: a power metric on such hierarchies: the power of each player, the power of all
  and long-term power at every situation. `OutlookMetric.Follows`: it reads off the outlooks of the
  players (`Hierarchy.outlook`) with `Φ`, and follows the rule `R` over time.
* **`hier_iff`**: a power metric follows such `Φ` and `R` if and only if it is the metric of the
  note for some numbers `ζ ≥ 1`, `ω_H ≥ 0`, `ξ`, `η`, `ω_r`, `κ > 0`.
* **`hier_iff_unique`**: then there is exactly one choice of them.

So the whole metric of the note with `ζ ≥ 1` has a list of axioms none of which names a goal, on the
domain on which the note defines it, if every play ends and finitely many situations can come next.

**Status**: definitions, for review; theorems proved with the standard axioms only; no `sorry`.
-/

namespace SafeAgents

open MeasureTheory WholeAgg WholeLow WholeMetric GoalFree

variable {H A Ar : Type}

/-! ### The axioms -/

/-- **The axioms on the complete metric where every wait may have any law.** None of them names a
goal.

* `Φ`: the value of a group, a multiset of numbers of humans with their prospects
* `R`: the rule for one move, which gives long-term power

The result is a proposition, the conjunction of the fields. -/
structure GoalFree.HierAxioms (Φ : Multiset (ℝ × Prospect) → ℝ) (R : MoveRule RandTime) :
    Prop where
  /-- for one human alone: the five axioms -/
  one : ProspectAxioms (alone Φ)
  /-- several persons -/
  people : PeopleAxioms Φ
  /-- no compensation between persons -/
  noComp : AxiomPeopleNoComp Φ
  /-- power over time -/
  time : LowAxiomsUnit R
  /-- only the joint law of the time and of the later value counts -/
  lawOnly : AxiomLawOnly R

/-- **What the axioms force on groups and on moves.**

* `Φ`: the value of a group
* `R`: the rule for one move

The result is the equivalence: the axioms hold exactly if there are numbers with the signs of
`Numbers.Ok` and `ζ ≥ 1` such that `Φ` is the power of all of the note and `R` its rule. -/
theorem GoalFree.hierAxioms_iff (Φ : Multiset (ℝ × Prospect) → ℝ) (R : MoveRule RandTime) :
    HierAxioms Φ R ↔ ∃ n : Numbers, (n.Ok ∧ 1 ≤ n.ζ) ∧
      (∀ m, IsPeople m → Φ m = peoplePower n.ξ (prospectPower n.ζ n.ωH) m) ∧
      ∀ (p : ℝ) (lam : Meas ℝ (RandTime × ℝ)), IsMoveLaw lam →
        R p lam = lowRuleUnit n.η n.κ (RandTime.disc n.ωr) p lam := by
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩
    obtain ⟨ξ, ζ, r, hξ, hζ, hr, e⟩ := (prospect_people_iff Φ).1 ⟨h2, h3, h1⟩
    obtain ⟨η, κ, ω, hη, hκ, hω, e'⟩ := (lowRand_iff R).1 ⟨h4, h5⟩
    exact ⟨⟨ζ, r, ξ, η, ω, κ⟩, ⟨⟨one_pos.trans_le hζ, hr, hξ, hη, hω, hκ⟩, hζ⟩, e, e'⟩
  · rintro ⟨n, ⟨hn, hζ⟩, e, e'⟩
    obtain ⟨h2, h3, h1⟩ := (prospect_people_iff Φ).2
      ⟨n.ξ, n.ζ, n.ωH, hn.ξ_pos, hζ, hn.ωH_nonneg, e⟩
    obtain ⟨h4, h5⟩ := (lowRand_iff R).2 ⟨n.η, n.κ, n.ωr, hn.η_pos, hn.κ_pos, hn.ωr_pos, e'⟩
    exact ⟨h1, h2, h3, h4, h5⟩

/-! ### Metrics on hierarchies whose edge is given by prospects -/

/-- **The hierarchies on which the axioms are read** (for review): the ranks are lawful, the data
are sound, and the edge has sound prospects.

* `H`, `A`, `Ar`: the players, the players' actions and the robot's actions (implicit)
* `ι`, `St`: the nodes and their states
* `Hy`: the hierarchy
* `B`: the prospect of each player at each situation at the edge

The result is a proposition, the conjunction of the fields. -/
structure EdgeClass (ι : Type) (St : ι → Type) (Hy : Hierarchy ℝ RandTime H A Ar ι St)
    (B : H → Sit ι St → Prospect) : Prop where
  /-- hand-overs and moves aimed at a waypoint lower the ranks -/
  lawful : Hy.Lawful
  /-- the data of the models, the numbers of humans, and the entry and exit laws are sound -/
  sound : Hy.Sound
  /-- the moves at which nobody aims lower the rank -/
  flow : Hy.FlowLaw
  /-- the prospects at the edge meet their laws -/
  ok : ∀ h s, (B h s).Ok

/-- such a hierarchy is one on which long-term power follows a rule.

* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `Hy`, `B`: the hierarchy and the prospects at its edge (implicit)
* `h`: it is in the class

The result is `Hy.Timed`. -/
theorem EdgeClass.timed {ι : Type} {St : ι → Type} {Hy : Hierarchy ℝ RandTime H A Ar ι St}
    {B : H → Sit ι St → Prospect} (h : EdgeClass ι St Hy B) : Hy.Timed :=
  ⟨h.lawful, h.sound, h.flow, fun _ _ _ m _ => RandTime.zero_le m.1⟩

/-- **The group of all players at a situation**: the number of humans that each of them stands for,
and the outlook.

* `H`, `A`, `Ar`: the players, the players' actions and the robot's actions (implicit)
* `[Fintype H]`: the players are finitely many
* `ι`, `St`: the nodes of the hierarchy and the states of each node (implicit)
* `Hy`: the hierarchy
* `p₀`: the yardstick, the weight of volume 1
* `B`: the prospect of each player at each situation at the edge
* `s`: the situation

The result is a multiset of pairs. -/
noncomputable def Hierarchy.outlooks [Fintype H] {ι : Type} {St : ι → Type}
    (Hy : Hierarchy ℝ RandTime H A Ar ι St) (p₀ : ℝ) (B : H → Sit ι St → Prospect) (s : Sit ι St) :
    Multiset (ℝ × Prospect) :=
  Finset.univ.val.map fun h => (Hy.humans h, Hy.outlook p₀ h (B h) s)

/-- **A power metric on hierarchies of models whose edge is given by prospects** (for review): three
values at every situation, for every finite type `H` of players, every hierarchy and every choice of
prospects at its edge.

* `A`: the players' actions
* `Ar`: the robot's actions

The result is the type of such metrics. -/
structure OutlookMetric (A Ar : Type) where
  /-- `I`: the power of each player now, in bits -/
  I : (H : Type) → [Fintype H] → (ι : Type) → (St : ι → Type) →
    Hierarchy ℝ RandTime H A Ar ι St → (H → Sit ι St → Prospect) → H → Sit ι St → ℝ
  /-- `P`: the power of all players now -/
  P : (H : Type) → [Fintype H] → (ι : Type) → (St : ι → Type) →
    Hierarchy ℝ RandTime H A Ar ι St → (H → Sit ι St → Prospect) → Sit ι St → ℝ
  /-- `L`: long-term power, from the prospects and the long-term powers at the edge -/
  L : (H : Type) → [Fintype H] → (ι : Type) → (St : ι → Type) →
    Hierarchy ℝ RandTime H A Ar ι St → (H → Sit ι St → Prospect) → (Sit ι St → ℝ) → Sit ι St → ℝ

/-- **A metric reads the outlooks with `Φ` and follows the rule `R`** (for review).

* `A`, `Ar`: the players' actions and the robot's actions
* `M`: the metric
* `p₀`: the yardstick, the weight of volume 1
* `Φ`: the value of a group
* `R`: the rule for one move

The result is a proposition, for every hierarchy of the class with at least one player: the power of
a player is the value of one human with the outlook of this player, the power of all is the value of
the group of all players, long-term power is given at the edge and follows `R` elsewhere. -/
def OutlookMetric.Follows (M : OutlookMetric A Ar) (p₀ : ℝ) (Φ : Multiset (ℝ × Prospect) → ℝ)
    (R : MoveRule RandTime) : Prop :=
  ∀ (H : Type) [Fintype H] [Nonempty H] (ι : Type) (St : ι → Type)
    (Hy : Hierarchy ℝ RandTime H A Ar ι St) (B : H → Sit ι St → Prospect), EdgeClass ι St Hy B →
      (∀ h s, M.I H ι St Hy B h s = alone Φ (Hy.outlook p₀ h (B h) s)) ∧
      (∀ s, M.P H ι St Hy B s = Φ (Hy.outlooks p₀ B s)) ∧
      ∀ Lbar : Sit ι St → ℝ, (∀ s, Hy.IsEdge s → M.L H ι St Hy B Lbar s = Lbar s) ∧
        ∀ s, ¬ Hy.IsEdge s → M.L H ι St Hy B Lbar s =
          R (M.P H ι St Hy B s) (Hy.nextData (M.L H ι St Hy B Lbar) s)

/-- **The metric of the note on such hierarchies**: `timeMetric` with the counts of the given
prospects at the edge.

* `A`, `Ar`: the players' actions and the robot's actions
* `n`: the six numbers `ζ`, `ω_H`, `ξ`, `η`, `ω_r`, `κ`
* `p₀`: the yardstick, the weight of volume 1

The result is a power metric. -/
noncomputable def noteOutlook (n : Numbers) (p₀ : ℝ) : OutlookMetric A Ar where
  I H _ ι St Hy B := (timeMetric n p₀).I H ι St Hy fun h s => prospectValue n.ζ n.ωH (B h s)
  P H _ ι St Hy B := (timeMetric n p₀).P H ι St Hy fun h s => prospectValue n.ζ n.ωH (B h s)
  L H _ ι St Hy B Lbar :=
    (timeMetric n p₀).L H ι St Hy (fun h s => prospectValue n.ζ n.ωH (B h s)) Lbar

/-- **Two power metrics have the same values** on every hierarchy of the class with at least one
player.

* `A`, `Ar`: the players' actions and the robot's actions
* `M`, `M'`: the two metrics

The result is a proposition. -/
def OutlookMetric.Same (M M' : OutlookMetric A Ar) : Prop :=
  ∀ (H : Type) [Fintype H] [Nonempty H] (ι : Type) (St : ι → Type)
    (Hy : Hierarchy ℝ RandTime H A Ar ι St) (B : H → Sit ι St → Prospect), EdgeClass ι St Hy B →
      M.I H ι St Hy B = M'.I H ι St Hy B ∧ M.P H ι St Hy B = M'.P H ι St Hy B ∧
        ∀ Lbar, M.L H ι St Hy B Lbar = M'.L H ι St Hy B Lbar

/-! ### The characterisation -/

section Values

variable {ι : Type} {St : ι → Type} {Hy : Hierarchy ℝ RandTime H A Ar ι St}
  {B : H → Sit ι St → Prospect} {n : Numbers} {p₀ : ℝ}

/-- **The power of a player in the note is the power of the outlook.**

* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `[Fintype H]`: `H` is finite
* `hC`, `hn`, `hp`: `EdgeClass ι St Hy B`; `n.Ok`; `0 < p₀`
* `Hy`, `B`: the hierarchy and the prospects at its edge (implicit), with `hC`: they are in the
  class
* `n`: the numbers (implicit), with `hn`: their signs
* `p₀`: the yardstick (implicit), with `hp`: it is positive
* `h`, `s`: the player and the situation

The result is the equation. -/
theorem EdgeClass.power_outlook [Fintype H] (hC : EdgeClass ι St Hy B) (hn : n.Ok) (hp : 0 < p₀)
    (h : H) (s : Sit ι St) : prospectPower n.ζ n.ωH (Hy.outlook p₀ h (B h) s) =
      (noteOutlook n p₀ : OutlookMetric A Ar).I H ι St Hy B h s :=
  congrArg (levelI n.ζ)
    (Hierarchy.prospectValue_outlook hC.lawful hC.sound hp n.ζ hn.ωH_nonneg hC.ok h s)

/-- **The power of all players in the note is the power of the group of their outlooks.**

* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `[Fintype H]`: `H` is finite
* `hC`, `hn`, `hp`: `EdgeClass ι St Hy B`; `n.Ok`; `0 < p₀`
* `Hy`, `B`: the hierarchy and the prospects at its edge (implicit), with `hC`: they are in the
  class
* `n`: the numbers (implicit), with `hn`: their signs
* `p₀`: the yardstick (implicit), with `hp`: it is positive
* `s`: the situation

The result is the equation. -/
theorem EdgeClass.people_outlooks [Fintype H] (hC : EdgeClass ι St Hy B) (hn : n.Ok) (hp : 0 < p₀)
    (s : Sit ι St) : peoplePower n.ξ (prospectPower n.ζ n.ωH) (Hy.outlooks p₀ B s) =
      (noteOutlook n p₀ : OutlookMetric A Ar).P H ι St Hy B s := by
  rw [peoplePower, Hierarchy.outlooks, Multiset.map_map]
  refine Eq.trans (congrArg (aggOf n.ξ) (Multiset.map_congr rfl fun h _ => ?_))
    (aggOf_profileAt n.ξ Hy ((noteOutlook n p₀ : OutlookMetric A Ar).I H ι St Hy B) s)
  exact congrArg (Prod.mk _) (hC.power_outlook hn hp h s)

/-- the group of all players is a group.

* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `[Fintype H]`, `[Nonempty H]`: `H` is finite; `H` is not empty
* `hC`, `hp`: `EdgeClass ι St Hy B`; `0 < p₀`
* `Hy`, `B`: the hierarchy and the prospects at its edge (implicit), with `hC`: they are in the
  class
* `p₀`: the yardstick (implicit), with `hp`: it is positive
* `s`: the situation

The result is the property. -/
theorem EdgeClass.isPeople_outlooks [Fintype H] [Nonempty H] (hC : EdgeClass ι St Hy B)
    (hp : 0 < p₀) (s : Sit ι St) : IsPeople (Hy.outlooks p₀ B s) := by
  refine ⟨fun e => ?_, fun q hq => ?_⟩
  · have h := Multiset.map_eq_zero.1 e
    exact Finset.univ_nonempty.ne_empty (Finset.val_eq_zero.1 h)
  · obtain ⟨h, -, rfl⟩ := Multiset.mem_map.1 hq
    exact ⟨hC.sound.humans_pos h, Hierarchy.ok_outlook hC.lawful hC.sound hp h (hC.ok h) s⟩

end Values

/-- **The complete metric of the published note on hierarchies of models, characterised without
goals.**

* `A`, `Ar`: the players' actions, the robot's actions (implicit)
* `hp`: `0 < p₀`
* `p₀`: the yardstick (implicit), with `hp`: it is positive
* `M`: a power metric on hierarchies whose edge is given by prospects

The result is the equivalence: `M` reads the outlooks of the players and follows a rule for one move
that meet the axioms, if and only if there are six numbers, with the signs of `Numbers.Ok` and with
`ζ ≥ 1`, for which `M` has the values of the note's metric. -/
theorem hier_iff {p₀ : ℝ} (hp : 0 < p₀) (M : OutlookMetric A Ar) :
    (∃ Φ R, HierAxioms Φ R ∧ M.Follows p₀ Φ R) ↔
      ∃ n : Numbers, (n.Ok ∧ 1 ≤ n.ζ) ∧ M.Same (noteOutlook n p₀) := by
  constructor
  · rintro ⟨Φ, R, hax, hM⟩
    obtain ⟨n, hn, eΦ, eR⟩ := (hierAxioms_iff Φ R).1 hax
    refine ⟨n, hn, fun H _ _ ι St Hy B hC => ?_⟩
    obtain ⟨hI, hP, hL⟩ := hM H ι St Hy B hC
    have eP : M.P H ι St Hy B = (noteOutlook n p₀ : OutlookMetric A Ar).P H ι St Hy B :=
      funext fun s => ((hP s).trans (eΦ _ (hC.isPeople_outlooks hp s))).trans
        (hC.people_outlooks hn.1 hp s)
    refine ⟨funext fun h => funext fun s => ?_, eP, fun Lbar => ?_⟩
    · have hS := Hierarchy.ok_outlook hC.lawful hC.sound hp h (hC.ok h) s
      rw [hI h s, ← hC.power_outlook hn.1 hp h s,
        ← alone_peoplePower hn.1.ξ_pos.ne' (prospectPower n.ζ n.ωH) (Hy.outlook p₀ h (B h) s)]
      exact eΦ _ (isPeople_one one_pos hS)
    · obtain ⟨he, hs⟩ := hL Lbar
      obtain ⟨he', hs'⟩ := longUnit_rule (A := A) (Ar := Ar) hC.timed hn.1.η_pos hn.1.κ_pos
        (RandTime.isDisc_disc hn.1.ωr_pos) (M.P H ι St Hy B) Lbar
      refine (eq_of_rule le_rfl (lowRuleUnit n.η n.κ (RandTime.disc n.ωr)) hC.timed
        (M.P H ι St Hy B) Lbar he (fun s hse => (hs s hse).trans
          (eR _ _ (hC.timed.isMoveLaw_nextData le_rfl _ hse))) he' hs').trans ?_
      rw [eP]
      rfl
  · rintro ⟨n, hn, hM⟩
    refine ⟨peoplePower n.ξ (prospectPower n.ζ n.ωH), lowRuleUnit n.η n.κ (RandTime.disc n.ωr),
      (hierAxioms_iff _ _).2 ⟨n, hn, fun _ _ => rfl, fun _ _ _ => rfl⟩,
      fun H _ _ ι St Hy B hC => ?_⟩
    obtain ⟨eI, eP, eL⟩ := hM H ι St Hy B hC
    refine ⟨fun h s => ?_, fun s => ?_, fun Lbar => ?_⟩
    · rw [eI, alone_peoplePower hn.1.ξ_pos.ne', hC.power_outlook hn.1 hp h s]
    · rw [eP, hC.people_outlooks hn.1 hp s]
    · rw [eL Lbar, eP]
      exact longUnit_rule hC.timed hn.1.η_pos hn.1.κ_pos (RandTime.isDisc_disc hn.1.ωr_pos) _ Lbar

/-! ### Exactly one choice of the numbers -/

section Numbers

variable {n n' : Numbers} {p₀ : ℝ}

/-- a hierarchy of one move is in the class, with any sound prospects at its edge.

* `Ar`: the robot's actions (implicit)
* `hw`, `h`: `∀ (h : H), 0 < w h`; `WholeLow.IsMoveLaw lam`
* `hB`: `∀ (h : H) (s : Sit Unit fun x ↦ Option ↥lam.support), (B h s).Ok`
* `H`, `A`: the players and their actions (implicit)
* `w`: the numbers of humans (implicit), with `hw`: positive
* `ar`: the action of the robot
* `lam`: the law of the move (implicit), with `h`: it is one
* `B`: the prospects (implicit), with `hB`: their laws

The result is `EdgeClass`. -/
theorem oneMove_edgeClass {w : H → ℝ} (hw : ∀ h, 0 < w h) (ar : Ar) {lam : Meas ℝ (RandTime × ℝ)}
    (h : IsMoveLaw lam) {B : H → Sit Unit (fun _ => Option lam.support) → Prospect}
    (hB : ∀ h s, (B h s).Ok) :
    EdgeClass Unit _ (oneMoveHier w ar lam : Hierarchy ℝ RandTime H A Ar Unit _) B :=
  have hT := oneMove_timed (A := A) hw ar h
  ⟨hT.lawful, hT.sound, hT.flow, hB⟩

/-- **At the edge the values show the power of every group.**

* `A`, `Ar`: the players' actions, the robot's actions (implicit)
* `hn`, `hn'`, `hp`, `hm`: `n.Ok`; `n'.Ok`; `0 < p₀`; `GoalFree.IsPeople m`
* `n`, `n'`: two choices of numbers (implicit), with `hn`, `hn'`: their signs
* `p₀`: the yardstick (implicit), with `hp`: it is positive
* `ar`: an action of the robot
* `h`: the two metrics of the note have the same values
* `m`: a group (implicit), with `hm`

The result is that the powers of the group are the same. -/
theorem people_of_same (hn : n.Ok) (hn' : n'.Ok) (hp : 0 < p₀) (ar : Ar)
    (h : (noteOutlook n p₀ : OutlookMetric A Ar).Same (noteOutlook n' p₀))
    {m : Multiset (ℝ × Prospect)} (hm : IsPeople m) :
    peoplePower n.ξ (prospectPower n.ζ n.ωH) m = peoplePower n'.ξ (prospectPower n'.ζ n'.ωH) m := by
  obtain ⟨l, rfl⟩ := Quot.exists_rep m
  have hl : l ≠ [] := fun e => hm.ne_zero (congrArg _ e)
  have hne : Nonempty (Fin l.length) := ⟨⟨0, List.length_pos_iff.2 hl⟩⟩
  have hmem : ∀ i : Fin l.length, 0 < (l.get i).1 ∧ (l.get i).2.Ok := fun i =>
    hm.member _ (Multiset.mem_coe.2 (l.get_mem i))
  have hL : IsMoveLaw (Meas.pure ((0 : RandTime), (0 : ℝ))) := isMoveLaw_pure le_rfl 0
  have hC := oneMove_edgeClass (A := A) (w := fun i : Fin l.length => (l.get i).1)
    (fun i => (hmem i).1) ar hL (B := fun i _ => (l.get i).2) fun i _ => (hmem i).2
  -- a situation at the edge
  have hs0 : ((0 : RandTime), (0 : ℝ)) ∈
      (Meas.pure ((0 : RandTime), (0 : ℝ)) : Meas ℝ (RandTime × ℝ)).support := by
    rw [Finsupp.mem_support_iff, Meas.pure, Finsupp.single_eq_same]
    exact one_ne_zero
  let e : Sit Unit fun _ =>
      Option (Meas.pure ((0 : RandTime), (0 : ℝ)) : Meas ℝ (RandTime × ℝ)).support :=
    [⟨(), some ⟨_, hs0⟩⟩]
  have eo : (oneMoveHier (fun i : Fin l.length => (l.get i).1) ar
      (Meas.pure ((0 : RandTime), (0 : ℝ))) : Hierarchy ℝ RandTime _ A Ar Unit _).outlooks p₀
        (fun i _ => (l.get i).2) e = (l : Multiset (ℝ × Prospect)) := by
    have e1 : ∀ i : Fin l.length, (oneMoveHier (fun i : Fin l.length => (l.get i).1) ar
        (Meas.pure ((0 : RandTime), (0 : ℝ))) : Hierarchy ℝ RandTime _ A Ar Unit _).outlook p₀ i
          (fun _ => (l.get i).2) e = (l.get i).2 := fun i =>
      Hierarchy.outlook_edge hC.lawful p₀ i _ rfl rfl
    rw [Hierarchy.outlooks]
    refine (Multiset.map_congr rfl fun i _ => congrArg (Prod.mk _) (e1 i)).trans ?_
    refine (Fin.univ_val_map fun i : Fin l.length => l.get i).trans ?_
    rw [List.ofFn_get]
  have h1 := hC.people_outlooks hn hp e
  have h2 := hC.people_outlooks hn' hp e
  rw [eo] at h1 h2
  exact h1.trans ((congrFun (h _ _ _ _ _ hC).2.1 e).trans h2.symm)

/-- the rule of the note on a move with sure times.

* `h`: `WholeLow.IsMoveLaw lam`
* `η`, `κ`, `ω`, `p`: the numbers of the rule and the present power
* `lam`: the law of a move with numbers as times (implicit), with `h`: it is one

The result is that sure durations give the rule for numbers. -/
theorem lowRuleUnit_sure (η κ ω p : ℝ) {lam : Meas ℝ (ℝ × ℝ)} (h : IsMoveLaw lam) :
    lowRuleUnit η κ (RandTime.disc ω) p (Meas.map (fun m => (RandTime.sure m.1, m.2)) lam) =
      lowRuleUnit η κ (discExp ω) p lam := by
  rw [lowRuleUnit, lowRuleUnit, Meas.expect_map]
  exact congrArg (levelL η) (Meas.expect_congr fun m hm => by
    simp only [RandTime.disc_sure ω (h.wait_nonneg m hm)])

/-- **At the start of one move the values show the rule.**

* `hn`, `hp`, `h`: `n.Ok`; `0 < p₀`; `WholeLow.IsMoveLaw lam`
* `A`, `Ar`: the actions (implicit)
* `n`: the numbers (implicit), with `hn`: their signs
* `p₀`: the yardstick (implicit), with `hp`: it is positive
* `ar`: an action of the robot
* `lam`: the law of a move (implicit), with `h`: it is one

The result: long-term power at the start of the move, for one human without a waypoint, is the rule
of the note at the present power 0. -/
theorem oneMove_long (hn : n.Ok) (hp : 0 < p₀) (ar : Ar) {lam : Meas ℝ (RandTime × ℝ)}
    (h : IsMoveLaw lam) : (noteOutlook n p₀ : OutlookMetric A Ar).L Unit Unit _
      (oneMoveHier (fun _ : Unit => 1) ar lam) (fun _ _ => Prospect.point 1 1 0)
        (oneMoveEdge lam) (oneMoveStart lam) = lowRuleUnit n.η n.κ (RandTime.disc n.ωr) 0 lam := by
  have hC := oneMove_edgeClass (A := A) (w := fun _ : Unit => 1) (fun _ => one_pos) ar h
    (B := fun _ _ => Prospect.point 1 1 0) fun _ _ => ok_point_one
  have hP : (noteOutlook n p₀ : OutlookMetric A Ar).P Unit Unit _
      (oneMoveHier (fun _ : Unit => 1) ar lam) (fun _ _ => Prospect.point 1 1 0)
        (oneMoveStart lam) = 0 := by
    have hV : prospectValue n.ζ n.ωH ((oneMoveHier (fun _ : Unit => 1) ar lam :
        Hierarchy ℝ RandTime Unit A Ar Unit _).outlook p₀ () (fun _ => Prospect.point 1 1 0)
          (oneMoveStart lam)) = 1 := by
      rw [oneMoveStart, Hierarchy.outlook_move hC.lawful p₀ () _ rfl rfl,
        (hC.sound.model ()).prospectValue_outlook n.ζ hn.ωH_nonneg hp () none
          fun y hy => absurd hy (Finset.notMem_empty y)]
      exact (congrArg (1 + ·) Finset.sum_empty).trans (add_zero 1)
    rw [← hC.people_outlooks hn hp, Hierarchy.outlooks]
    refine (alone_peoplePower hn.ξ_pos.ne' (prospectPower n.ζ n.ωH) _).trans ?_
    rw [prospectPower, hV, Real.logb_one, mul_zero]
  obtain ⟨he, hs⟩ := longUnit_rule (A := A) (Ar := Ar) hC.timed hn.η_pos hn.κ_pos
    (RandTime.isDisc_disc hn.ωr_pos) ((noteOutlook n p₀ : OutlookMetric A Ar).P Unit Unit _
      (oneMoveHier (fun _ : Unit => 1) ar lam) fun _ _ => Prospect.point 1 1 0) (oneMoveEdge lam)
  have hi : ¬ (oneMoveHier (fun _ : Unit => 1) ar lam :
      Hierarchy ℝ RandTime Unit A Ar Unit _).IsEdge (oneMoveStart lam) :=
    fun hs' => Bool.false_ne_true hs'.2
  refine (hs _ hi).trans ?_
  rw [hP, oneMove_data _ ar lam _ he]

/-- **The values determine the six numbers.**

* `[Nonempty Ar]`: `Ar` is not empty
* `hn`, `hn'`, `hp`: `n.Ok ∧ 1 ≤ n.ζ`; `n'.Ok ∧ 1 ≤ n'.ζ`; `0 < p₀`
* `A`, `Ar`: the actions (implicit); `[Nonempty Ar]`: the robot has an action
* `n`, `n'`: two choices of numbers (implicit), with `hn`, `hn'`: their signs and `ζ ≥ 1`
* `p₀`: the yardstick (implicit), with `hp`: it is positive
* `h`: the two metrics of the note have the same values

The result is `n = n'`. -/
theorem noteOutlook_numbers [Nonempty Ar] (hn : n.Ok ∧ 1 ≤ n.ζ) (hn' : n'.Ok ∧ 1 ≤ n'.ζ)
    (hp : 0 < p₀) (h : (noteOutlook n p₀ : OutlookMetric A Ar).Same (noteOutlook n' p₀)) :
    n = n' := by
  obtain ⟨ar⟩ := ‹Nonempty Ar›
  obtain ⟨e1, e2, e3⟩ := prospect_people_numbers hn.1.ξ_pos hn.2 hn.1.ωH_nonneg hn'.1.ξ_pos hn'.2
    hn'.1.ωH_nonneg fun m hm => people_of_same hn.1 hn'.1 hp ar h hm
  obtain ⟨e4, e5, e6⟩ := lowRuleUnit_numbers hn.1.η_pos hn.1.ωr_pos hn.1.κ_pos hn'.1.η_pos
    hn'.1.ωr_pos hn'.1.κ_pos fun lam hlam => by
      have hl : IsMoveLaw (Meas.map (fun m : ℝ × ℝ => (RandTime.sure m.1, m.2)) lam) :=
        ⟨hlam.prob.map _, fun m _ => RandTime.zero_le m.1⟩
      have hC := oneMove_edgeClass (A := A) (w := fun _ : Unit => 1) (fun _ => one_pos) ar hl
        (B := fun _ _ => Prospect.point 1 1 0) fun _ _ => ok_point_one
      rw [← lowRuleUnit_sure _ _ _ _ hlam, ← lowRuleUnit_sure _ _ _ _ hlam,
        ← oneMove_long (A := A) hn.1 hp ar hl, ← oneMove_long (A := A) hn'.1 hp ar hl]
      exact congrFun ((h _ _ _ _ _ hC).2.2 _) _
  exact Numbers.ext e2 e3 e1 e4 e5 e6

end Numbers

/-- **The characterisation with exactly one choice of the numbers.**

* `[Nonempty Ar]`: `Ar` is not empty
* `hp`: `0 < p₀`
* `A`, `Ar`: the actions (implicit); `[Nonempty Ar]`: the robot has an action
* `p₀`: the yardstick (implicit), with `hp`: it is positive
* `M`: a power metric on hierarchies whose edge is given by prospects

The result is the equivalence: `M` reads the outlooks of the players and follows a rule for one move
that meet the axioms, if and only if there is exactly one choice of the six numbers, with the signs
of `Numbers.Ok` and with `ζ ≥ 1`, for which `M` has the values of the note's metric. -/
theorem hier_iff_unique [Nonempty Ar] {p₀ : ℝ} (hp : 0 < p₀) (M : OutlookMetric A Ar) :
    (∃ Φ R, HierAxioms Φ R ∧ M.Follows p₀ Φ R) ↔
      ∃! n : Numbers, (n.Ok ∧ 1 ≤ n.ζ) ∧ M.Same (noteOutlook n p₀) := by
  rw [hier_iff hp M]
  constructor
  · rintro ⟨n, hn, h⟩
    refine ⟨n, ⟨hn, h⟩, fun n' hn' => noteOutlook_numbers (A := A) (Ar := Ar) hn'.1 hn hp
      fun H _ _ ι St Hy B hC => ?_⟩
    obtain ⟨a, b, c⟩ := h H ι St Hy B hC
    obtain ⟨a', b', c'⟩ := hn'.2 H ι St Hy B hC
    exact ⟨a'.symm.trans a, b'.symm.trans b, fun Lbar => (c' Lbar).symm.trans (c Lbar)⟩
  · rintro ⟨n, ⟨hn, h⟩, -⟩
    exact ⟨n, hn, h⟩

end SafeAgents
