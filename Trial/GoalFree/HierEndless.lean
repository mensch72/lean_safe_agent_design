import Trial.Power.EndlessExample
import Trial.GoalFree.HierComplete

/-!
# Trial: the axioms without goals where plays may never end

The complete metric of the published note is characterised on hierarchies of models by axioms none
of which names a goal (`hier_iff_unique`, `HierComplete.lean`), as long as every play ends. This
file drops that condition in the same way as `EndlessAxioms.lean` does for the axioms with goals:

* **where every play ends the metric meets the axioms without goals**
  (`EndlessOutlookMetric.Extends`);
* **elsewhere its values are the limits of its values for plays that are cut after more and more
  steps** (`EndlessOutlookMetric.LimitOfCuts`). At the cut stands the prospect of a player who can
  only stay: one outcome of volume 1 that surely comes at once (`cutProspect`). For long-term power
  any number may stand at the cut.

At the edge of a hierarchy each player has a prospect. Here it is asked that **one can stay** there
(`GoalFree.Prospect.CanStay`): some plan surely brings, at once, one of a few outcomes whose volumes
add up to 1, each with a chance equal to its volume. This is a condition on the prospect alone; it
names none of the six numbers. It is used for one thing only: the count at the edge is then at least
1 for all numbers (`GoalFree.Prospect.CanStay.one_le`), so a play that is cut later has no smaller
count.

* `hierEndless_iff`: a metric meets these axioms if and only if it has the values of the note's
  metric (`endlessOutlook`) for some choice of the six numbers with `ζ ≥ 1`. There the count is the
  least solution of the note's recursion that is at least 1, and it may be `∞`
  (`Hierarchy.Sound.endCount_solves`, `Hierarchy.Sound.endCount_le`, `EndlessRec.lean`).
* There is exactly one such choice: `hierEndless_iff_unique` (`HierEndlessUnique.lean`).

**Status**: every definition is for review; every theorem is proved in Lean, with the standard
axioms only.
-/

namespace SafeAgents

open Filter Topology MeasureTheory WholeLow WholeMetric Endless GoalFree
open scoped ENNReal

variable {A Ar H ι : Type} {St : ι → Type}

/-! ### The metric -/

/-- **One can stay** (for review): some plan surely brings, at once, one of finitely many outcomes
whose volumes add up to 1, each with a chance equal to its volume. A player that can stay where it
is, a single outcome of volume 1, is the simplest case; so is a choice between staying and anything
else.

* `S`: the prospect

The result is a proposition. -/
def GoalFree.Prospect.CanStay (S : Prospect) : Prop :=
  ∃ (a : S.Opt) (Y : Finset S.Out),
    (∀ y ∈ Y, S.law a y = ENNReal.ofReal (S.vol y) • Measure.dirac 0) ∧ ∑ y ∈ Y, S.vol y = 1

/-- **A power metric on hierarchies whose plays may never end and whose edge is given by prospects**
(for review); the counterpart of `OutlookMetric` with values that may be infinite: three values at
every situation, for every finite type `H` of players, every hierarchy and every choice of prospects
at its edge.

* `A`: the players' actions
* `Ar`: the robot's actions

The result is the type of such metrics. -/
structure EndlessOutlookMetric (A Ar : Type) where
  /-- `I`: the power of each player now, in bits; it may be `∞` -/
  I : (H : Type) → [Fintype H] → (ι : Type) → (St : ι → Type) →
    Hierarchy ℝ RandTime H A Ar ι St → (H → Sit ι St → Prospect) → H → Sit ι St → EReal
  /-- `P`: the power of all players now; it may be `∞` -/
  P : (H : Type) → [Fintype H] → (ι : Type) → (St : ι → Type) →
    Hierarchy ℝ RandTime H A Ar ι St → (H → Sit ι St → Prospect) → Sit ι St → EReal
  /-- `L`: long-term power, from the prospects and the long-term powers at the edge -/
  L : (H : Type) → [Fintype H] → (ι : Type) → (St : ι → Type) →
    Hierarchy ℝ RandTime H A Ar ι St → (H → Sit ι St → Prospect) → (Sit ι St → ℝ) →
      Sit ι St → EReal

/-- **The prospects at the edge of the cut hierarchy** (for review): where no step is left, one
outcome of volume 1 that surely comes at once, as for a player that can only stay; elsewhere the
prospect of the hierarchy that was cut.

* `ι`, `St`: the names of the models, the states of each model (implicit)
* `B`: the prospects of one player at the edge of the hierarchy
* `s`: a situation of the cut hierarchy, in which each state carries the number of steps that are
  left

The result is a prospect. -/
noncomputable def cutProspect (B : Sit ι St → Prospect) (s : Sit ι fun i => St i × ℕ) : Prospect :=
  if cutLeft s = 0 then Prospect.point 1 1 0 else B (cutErase s)

/-- **The complete metric of the published note, for plays that may never end, read from prospects**
(for review): the metric `endlessMetric`, where the count at the edge is the count `prospectValue`
of the prospect that stands there.

* `A`, `Ar`: the players' actions, the robot's actions (implicit)
* `n`: the six numbers `ζ`, `ω_H`, `ξ`, `η`, `ω_r`, `κ`
* `p₀`: the yardstick of volumes

The result is a power metric whose values may be infinite. -/
noncomputable def endlessOutlook (n : Numbers) (p₀ : ℝ) : EndlessOutlookMetric A Ar where
  I H _ ι St Hy B := (endlessMetric n p₀).I H ι St Hy fun h s => prospectValue n.ζ n.ωH (B h s)
  P H _ ι St Hy B := (endlessMetric n p₀).P H ι St Hy fun h s => prospectValue n.ζ n.ωH (B h s)
  L H _ ι St Hy B := (endlessMetric n p₀).L H ι St Hy fun h s => prospectValue n.ζ n.ωH (B h s)

/-- **Where every play ends the metric has the values of `M₀`** (for review), if one can stay at the
edge.

* `A`, `Ar`: the players' actions, the robot's actions (implicit)
* `M`: the metric with values that may be infinite
* `M₀`: a metric for plays that end

The result is a proposition: on every hierarchy of `EdgeClass` where one can stay at the edge the
three values agree. -/
def EndlessOutlookMetric.Extends (M : EndlessOutlookMetric A Ar) (M₀ : OutlookMetric A Ar) : Prop :=
  ∀ (H : Type) [Fintype H] [Nonempty H] (ι : Type) (St : ι → Type)
    (Hy : Hierarchy ℝ RandTime H A Ar ι St) (B : H → Sit ι St → Prospect), EdgeClass ι St Hy B →
      (∀ h s, (B h s).CanStay) → ∀ s,
        (∀ h, M.I H ι St Hy B h s = (M₀.I H ι St Hy B h s : EReal)) ∧
        M.P H ι St Hy B s = (M₀.P H ι St Hy B s : EReal) ∧
        ∀ Lbar, M.L H ι St Hy B Lbar s = (M₀.L H ι St Hy B Lbar s : EReal)

/-- **The values are the limits of those for the cut plays** (for review): for every hierarchy with
sound data and with a state in each model, and prospects at the edge at which one can stay, the
values of `M` at the situation with `k` steps to go, on the cut hierarchy, converge to its values at
the situation. For long-term power this is asked where time runs on and the values at the edge are
bounded below, with every number `b` at the cut.

* `A`, `Ar`: the players' actions, the robot's actions (implicit)
* `M`: the metric

The result is a proposition. The limits are taken in `[-∞, ∞]`. -/
def EndlessOutlookMetric.LimitOfCuts (M : EndlessOutlookMetric A Ar) : Prop :=
  ∀ (H : Type) [Fintype H] [Nonempty H] (ι : Type) (St : ι → Type) [∀ i, Nonempty (St i)]
    (Hy : Hierarchy ℝ RandTime H A Ar ι St) (B : H → Sit ι St → Prospect), Hy.Sound →
      (∀ h s, (B h s).Ok ∧ (B h s).CanStay) → ∀ s,
        (∀ h, Tendsto (fun k => M.I H ι (fun i => St i × ℕ) Hy.cut
          (fun h => cutProspect (B h)) h (cutStart k s)) atTop
            (𝓝 (M.I H ι St Hy B h s))) ∧
        Tendsto (fun k => M.P H ι (fun i => St i × ℕ) Hy.cut
          (fun h => cutProspect (B h)) (cutStart k s)) atTop
            (𝓝 (M.P H ι St Hy B s)) ∧
        ∀ (Lbar : Sit ι St → ℝ) (B₀ : ℝ), Hy.RunsOn → (∀ s, B₀ ≤ Lbar s) → ∀ b : ℝ,
          Tendsto (fun k => M.L H ι (fun i => St i × ℕ) Hy.cut
            (fun h => cutProspect (B h)) (cutEdge b Lbar) (cutStart k s)) atTop
              (𝓝 (M.L H ι St Hy B Lbar s))

/-- **The axioms without goals for plays that may never end** (for review): where every play ends
the metric reads the outlooks of the players by a function `Φ` and one move by a rule `R` that meet
the axioms without goals (`GoalFree.HierAxioms`), and its values are the limits of those for the cut
plays.

* `A`, `Ar`: the players' actions, the robot's actions (implicit)
* `M`: the metric
* `p₀`: the yardstick of volumes

The result is a proposition. -/
def EndlessOutlookAxioms (M : EndlessOutlookMetric A Ar) (p₀ : ℝ) : Prop :=
  (∃ (Φ : Multiset (ℝ × Prospect) → ℝ) (R : MoveRule RandTime) (M₀ : OutlookMetric A Ar),
    HierAxioms Φ R ∧ M₀.Follows p₀ Φ R ∧ M.Extends M₀) ∧ M.LimitOfCuts

/-- **Two metrics have the same values** (for review), on every hierarchy with sound data and
prospects at the edge at which one can stay, in which each model has a state or every play ends;
long-term power is compared where every play ends, and where time runs on and the values at the edge
are bounded below.

* `A`, `Ar`: the players' actions, the robot's actions (implicit)
* `M`, `M'`: the two metrics

The result is a proposition. -/
def EndlessOutlookMetric.Same (M M' : EndlessOutlookMetric A Ar) : Prop :=
  ∀ (H : Type) [Fintype H] [Nonempty H] (ι : Type) (St : ι → Type)
    (Hy : Hierarchy ℝ RandTime H A Ar ι St) (B : H → Sit ι St → Prospect), Hy.Sound →
      (∀ h s, (B h s).Ok ∧ (B h s).CanStay) → ((∀ i, Nonempty (St i)) ∨ Hy.Ends) → ∀ s,
        (∀ h, M.I H ι St Hy B h s = M'.I H ι St Hy B h s) ∧
        M.P H ι St Hy B s = M'.P H ι St Hy B s ∧
        ∀ Lbar, (Hy.Ends ∨ Hy.RunsOn ∧ ∃ B₀, ∀ s, B₀ ≤ Lbar s) →
          M.L H ι St Hy B Lbar s = M'.L H ι St Hy B Lbar s

/-! ### Prospects in which one can stay -/

namespace GoalFree

/-- One outcome of volume 1 that surely comes at once is a prospect in which one can stay. -/
theorem canStay_point : (Prospect.point 1 1 0).CanStay :=
  ⟨(), Finset.univ, fun _ _ => rfl, show ∑ _y : Unit, (1 : ℝ) = 1 by simp⟩

/-- **Where one can stay the count is at least 1**, for all numbers.

* `h`, `hS`, `hζ`, `hr`: `S.CanStay`; `S.Ok`; `0 < ζ`; `0 ≤ r`
* `S`: the prospect (implicit), with `h`: one can stay, and `hS`: its laws
* `ζ`, `r`: the exponent and the rate (implicit), with `hζ`: `0 < ζ`, and `hr`: `0 ≤ r`

The result is the inequality. -/
theorem Prospect.CanStay.one_le {S : Prospect} (h : S.CanStay) (hS : S.Ok) {ζ r : ℝ} (hζ : 0 < ζ)
    (hr : 0 ≤ r) : 1 ≤ prospectValue ζ r S := by
  obtain ⟨a, Y, hY, h1⟩ := h
  have hb : ∀ y ∈ Y, S.vol y ≤ S.best r y := fun y hy => by
    have h2 : ENNReal.ofReal (S.vol y) ≤ ENNReal.ofReal (S.best r y) := by
      rw [hS.ofReal_best hr y]
      refine le_iSup_of_le a ?_
      rw [hY y hy, meanDisc_smul, meanDisc_dirac, mul_zero, neg_zero, Real.exp_zero,
        ENNReal.ofReal_one, mul_one]
    exact (ENNReal.ofReal_le_ofReal_iff (S.best_nonneg r y)).1 h2
  rw [← h1]
  refine (Finset.sum_le_sum fun y hy => ?_).trans (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.subset_univ Y) fun y _ _ => mul_nonneg (Real.rpow_nonneg (hS.vol y).le _)
      (Real.rpow_nonneg ENNReal.toReal_nonneg _))
  have hv := hS.vol y
  calc S.vol y = S.vol y ^ (1 - ζ) * S.vol y ^ ζ := by
        rw [← Real.rpow_add hv, sub_add_cancel, Real.rpow_one]
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hv.le (hb y hy) hζ.le)
        (Real.rpow_nonneg hv.le _)

/-- Where one can stay one can still stay if there is something else to choose.

* `h`: `S.CanStay`
* `S`: the prospect (implicit), with `h`: one can stay
* `T`: the other prospect

The result is that one can stay in the choice between the two. -/
theorem Prospect.CanStay.choice {S : Prospect} (h : S.CanStay) (T : Prospect) :
    (S.choice T).CanStay := by
  classical
  obtain ⟨a, Y, hY, h1⟩ := h
  refine ⟨Sum.inl a, Y.map ⟨Sum.inl, Sum.inl_injective⟩, fun y hy => ?_, ?_⟩
  · obtain ⟨z, hz, rfl⟩ := Finset.mem_map.1 hy
    exact hY z hz
  · rw [Finset.sum_map]
    exact h1

end GoalFree

/-! ### The note's metric meets the axioms -/

section Note

variable {n : Numbers} {p₀ : ℝ}

/-- The counts at the edge of the cut hierarchy: 1 at the cut, and those of the prospects elsewhere.

* `ι`, `St`: the names of the models, the states of each model (implicit)
* `ζ`, `r`: the exponent and the rate
* `B`: the prospects of one player
* `s`: a situation of the cut hierarchy

The result is the equation. -/
theorem value_cutProspect (ζ r : ℝ) (B : Sit ι St → Prospect) (s : Sit ι fun i => St i × ℕ) :
    prospectValue ζ r (cutProspect B s) = cutEdge 1 (fun s => prospectValue ζ r (B s)) s := by
  unfold cutProspect cutEdge
  split_ifs
  · exact prospectValue_point_one ζ r
  · rfl

/-- A hierarchy with prospects at which one can stay is one of those of the metric with goals.

* `A`, `Ar`, `H`, `ι`, `St`: the players' actions, the robot's actions, the players, the names of
  the models, the states of each model (implicit)
* `hC`, `hB`, `hn`: `EdgeClass ι St Hy B`; `∀ (h : H) (s : Sit ι St), (B h s).CanStay`; `n.Ok`
* `Hy`, `B`: the hierarchy and the prospects at its edge (implicit), with `hC`: they are in the
  class, and `hB`: one can stay at the edge
* `n`: the six numbers (implicit), with `hn`: their signs

The result is `TimeClass` for the counts of the prospects. -/
theorem EdgeClass.timeClass {Hy : Hierarchy ℝ RandTime H A Ar ι St} {B : H → Sit ι St → Prospect}
    (hC : EdgeClass ι St Hy B) (hB : ∀ h s, (B h s).CanStay) (hn : n.Ok) :
    TimeClass ι St Hy fun h s => prospectValue n.ζ n.ωH (B h s) :=
  ⟨hC.lawful, hC.sound, hC.flow, fun h s => (hB h s).one_le (hC.ok h s) hn.ζ_pos hn.ωH_nonneg⟩

/-- Where every play ends the note's metric for endless plays is the note's metric.

* `hn`, `hp`: `n.Ok`; `0 < p₀`
* `A`, `Ar`: the actions of the players and of the robot (implicit)
* `n`: the six numbers (implicit), with `hn`: their signs
* `p₀`: the yardstick of volumes (implicit), with `hp`: it is positive

The result is `EndlessOutlookMetric.Extends`. -/
theorem endlessOutlook_extends (hn : n.Ok) (hp : 0 < p₀) :
    (endlessOutlook n p₀ : EndlessOutlookMetric A Ar).Extends (noteOutlook n p₀) :=
  fun H _ _ ι St Hy _ hC hB s =>
    (endlessMetric_extends hn hp H ι St Hy _ (hC.timeClass hB hn) s).2

/-- The note's metric is the limit of its values for the cut plays.

* `hn`, `hp`: `n.Ok`; `0 < p₀`
* `A`, `Ar`: the actions of the players and of the robot (implicit)
* `n`: the six numbers (implicit), with `hn`: their signs
* `p₀`: the yardstick of volumes (implicit), with `hp`: it is positive

The result is `EndlessOutlookMetric.LimitOfCuts`. -/
theorem endlessOutlook_limitOfCuts (hn : n.Ok) (hp : 0 < p₀) :
    (endlessOutlook n p₀ : EndlessOutlookMetric A Ar).LimitOfCuts := by
  intro H _ _ ι St _ Hy B hs hB s
  have e : (fun h s => prospectValue n.ζ n.ωH (cutProspect (B h) s)) =
      fun h => cutEdge 1 fun s => prospectValue n.ζ n.ωH (B h s) :=
    funext fun h => funext fun s => value_cutProspect n.ζ n.ωH (B h) s
  have h := (endlessMetric_limitOfCuts (A := A) (Ar := Ar) hn hp H ι St Hy
    (fun h s => prospectValue n.ζ n.ωH (B h s)) hs
      (fun h s => (hB h s).2.one_le (hB h s).1 hn.ζ_pos hn.ωH_nonneg) s).2
  rw [← e] at h
  exact h

end Note

/-! ### The theorem -/

/-- The cut hierarchy, with the prospects of `cutProspect` at its edge, is one whose plays end and
where one can stay at the edge.

* `A`, `Ar`, `H`, `ι`: the players' actions, the robot's actions, the players, the names of the
  models (implicit)
* `[∀ (i : ι), Nonempty (St i)]`: each `St i` is not empty
* `hs`, `hB`: `Hy.Sound`; `∀ (h : H) (s : Sit ι St), (B h s).Ok ∧ (B h s).CanStay`
* `St`: the states of each model, with at least one state in each
* `Hy`: the hierarchy (implicit), with `hs`: its data are sound
* `B`: the prospects at the edge (implicit), with `hB`: they meet their laws, and one can stay there

The result is the pair of the class and of the condition at the edge. -/
theorem cut_edgeClass [∀ i, Nonempty (St i)] {Hy : Hierarchy ℝ RandTime H A Ar ι St} (hs : Hy.Sound)
    {B : H → Sit ι St → Prospect} (hB : ∀ h s, (B h s).Ok ∧ (B h s).CanStay) :
    EdgeClass ι (fun i => St i × ℕ) Hy.cut (fun h => cutProspect (B h)) ∧
      ∀ h s, (cutProspect (B h) s).CanStay := by
  have h1 : ∀ h s, (cutProspect (B h) s).Ok ∧ (cutProspect (B h) s).CanStay := fun h s => by
    unfold cutProspect
    split_ifs
    · exact ⟨ok_point_one, canStay_point⟩
    · exact hB h _
  exact ⟨⟨cut_lawful Hy, cut_sound hs, cut_flowLaw Hy, fun h s => (h1 h s).1⟩,
    fun h s => (h1 h s).2⟩

/-- **Two metrics that agree where every play ends, and whose values are the limits of those for the
cut plays, agree everywhere.**

* `A`, `Ar`: the players' actions, the robot's actions (implicit)
* `h₀`: `M₀.Same M₀'`
* `M`, `M'`: the two metrics (implicit)
* `M₀`, `M₀'`: their values where every play ends (implicit), with `h₀`: these agree
* `h`, `h'`: `M` extends `M₀`, and `M'` extends `M₀'`
* `hl`, `hl'`: the values are the limits of those for the cut plays

The result is `EndlessOutlookMetric.Same`. -/
theorem EndlessOutlookMetric.same_of_limits {M M' : EndlessOutlookMetric A Ar}
    {M₀ M₀' : OutlookMetric A Ar} (h₀ : M₀.Same M₀') (h : M.Extends M₀) (h' : M'.Extends M₀')
    (hl : M.LimitOfCuts) (hl' : M'.LimitOfCuts) : M.Same M' := by
  have key : ∀ (H : Type) [Fintype H] [Nonempty H] (ι : Type) (St : ι → Type)
      (Hy : Hierarchy ℝ RandTime H A Ar ι St) (B : H → Sit ι St → Prospect), EdgeClass ι St Hy B →
      (∀ h s, (B h s).CanStay) → ∀ s, (∀ h, M.I H ι St Hy B h s = M'.I H ι St Hy B h s) ∧
        M.P H ι St Hy B s = M'.P H ι St Hy B s ∧
        ∀ Lbar, M.L H ι St Hy B Lbar s = M'.L H ι St Hy B Lbar s := by
    intro H _ _ ι St Hy B hC hB s
    obtain ⟨b, c, d⟩ := h H ι St Hy B hC hB s
    obtain ⟨b', c', d'⟩ := h' H ι St Hy B hC hB s
    obtain ⟨e2, e3, e4⟩ := h₀ H ι St Hy B hC
    exact ⟨fun h => by rw [b, b', e2], by rw [c, c', e3], fun Lbar => by rw [d, d', e4]⟩
  intro H _ _ ι St Hy B hs hB hc s
  by_cases he : Hy.Ends
  · obtain ⟨b, c, d⟩ := key H ι St Hy B ⟨he.1, hs, he.2, fun h s => (hB h s).1⟩
      (fun h s => (hB h s).2) s
    exact ⟨b, c, fun Lbar _ => d Lbar⟩
  · have hc := hc.resolve_right he
    have hC := cut_edgeClass hs hB
    obtain ⟨b, c, d⟩ := hl H ι St Hy B hs hB s
    obtain ⟨b', c', d'⟩ := hl' H ι St Hy B hs hB s
    have hk := fun k => key H ι _ Hy.cut _ hC.1 hC.2 (cutStart k s)
    refine ⟨fun h => ?_, ?_, fun Lbar hL => ?_⟩
    · exact tendsto_nhds_unique (b h) ((b' h).congr fun k => ((hk k).1 h).symm)
    · exact tendsto_nhds_unique c (c'.congr fun k => (hk k).2.1.symm)
    · obtain ⟨hr, B₀, hB₀⟩ := hL.resolve_left he
      exact tendsto_nhds_unique (d Lbar B₀ hr hB₀ 0)
        ((d' Lbar B₀ hr hB₀ 0).congr fun k => ((hk k).2.2 _).symm)

/-- **The characterisation without goals where plays may never end.**

* `hp`: `0 < p₀`
* `A`, `Ar`: the actions of the players and of the robot (implicit)
* `p₀`: the yardstick of volumes (implicit), with `hp`: it is positive
* `M`: a metric on hierarchies whose edge is given by prospects, with values that may be infinite

The result is the equivalence: `M` meets the axioms if and only if for some numbers, with the signs
of `Numbers.Ok` and with `ζ ≥ 1`, it has the values of the note's metric. -/
theorem hierEndless_iff {p₀ : ℝ} (hp : 0 < p₀) (M : EndlessOutlookMetric A Ar) :
    EndlessOutlookAxioms M p₀ ↔
      ∃ n : Numbers, (n.Ok ∧ 1 ≤ n.ζ) ∧ M.Same (endlessOutlook n p₀) := by
  constructor
  · rintro ⟨⟨Φ, R, M₀, hax, hf, he⟩, hl⟩
    obtain ⟨n, hn, hs⟩ := (hier_iff hp M₀).1 ⟨Φ, R, hax, hf⟩
    exact ⟨n, hn, EndlessOutlookMetric.same_of_limits hs he (endlessOutlook_extends hn.1 hp) hl
      (endlessOutlook_limitOfCuts hn.1 hp)⟩
  · rintro ⟨n, hn, hs⟩
    obtain ⟨Φ, R, hax, hf⟩ := (hier_iff (A := A) (Ar := Ar) hp (noteOutlook n p₀)).2
      ⟨n, hn, fun H _ _ ι St Hy B _ => ⟨rfl, rfl, fun _ => rfl⟩⟩
    refine ⟨⟨Φ, R, noteOutlook n p₀, hax, hf, fun H _ _ ι St Hy B hC hB s => ?_⟩, ?_⟩
    · obtain ⟨b, c, d⟩ := hs H ι St Hy B hC.sound (fun h s => ⟨hC.ok h s, hB h s⟩)
        (Or.inr ⟨hC.lawful, hC.flow⟩) s
      obtain ⟨b', c', d'⟩ := endlessOutlook_extends (A := A) (Ar := Ar) hn.1 hp H ι St Hy B hC hB s
      exact ⟨fun h => (b h).trans (b' h), c.trans c',
        fun Lbar => (d Lbar (Or.inl ⟨hC.lawful, hC.flow⟩)).trans (d' Lbar)⟩
    · intro H _ _ ι St _ Hy B hsd hB s
      have hC := cut_edgeClass hsd hB
      obtain ⟨b, c, d⟩ := hs H ι St Hy B hsd hB (Or.inl inferInstance) s
      have hk := fun k => hs H ι _ Hy.cut _ hC.1.sound (fun h s => ⟨hC.1.ok h s, hC.2 h s⟩)
        (Or.inr ⟨hC.1.lawful, hC.1.flow⟩) (cutStart k s)
      obtain ⟨b', c', d'⟩ := endlessOutlook_limitOfCuts (A := A) (Ar := Ar) hn.1 hp H ι St Hy B
        hsd hB s
      refine ⟨fun h => ?_, ?_, fun Lbar B₀ hr hB₀ b₁ => ?_⟩
      · rw [b h]
        exact (b' h).congr fun k => ((hk k).1 h).symm
      · rw [c]
        exact c'.congr fun k => (hk k).2.1.symm
      · rw [d Lbar (Or.inr ⟨hr, B₀, hB₀⟩)]
        exact (d' Lbar B₀ hr hB₀ b₁).congr fun k =>
          ((hk k).2.2 _ (Or.inl ⟨hC.1.lawful, hC.1.flow⟩)).symm

end SafeAgents
