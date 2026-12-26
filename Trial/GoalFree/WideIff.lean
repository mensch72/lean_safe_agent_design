import Trial.GoalFree.WideUpper

/-!
# Trial: Any set of outcomes: five axioms suffice for finite volume and bounded densities

On wide prospects with a finite volume and bounded densities (`WideBounded.lean`) the five axioms
hold exactly for the metric of the published note.

* `FiveOn.seen_le`: a finite description that leaves no volume out shows no more power than there
  is: only the set to which the outcome belongs is told.
* `FiveOn.widePower_le`: so there is no less power than the metric says, which is the supremum over
  all finite descriptions. That there is no more is `FiveOn.le_widePower` in `WideUpper.lean`.
* `FiveOn.eq_widePower`: whatever meets the five axioms on a class to which all bounded prospects
  belong is on these the metric, for two numbers `ζ ≥ 1` and `r ≥ 0`.
* `bounded_iff`, `bounded_existsUnique`: **asked of the bounded prospects, the five axioms hold
  exactly for the metric**, for exactly one choice of the two numbers.

`Wide.lean` has another list for all wide prospects: the five axioms where there are finitely many
outcomes, and a sixth one, that power is what finite descriptions show. Without the sixth axiom both
conditions on bounded prospects are needed (`WideBeyond.lean`).

**Status**: definitions for review; no `sorry`.
-/

namespace SafeAgents

open MeasureTheory Set ProbabilityTheory Pool

open scoped ENNReal NNReal

namespace GoalFree

variable {D : WideProspect → Prop} {Y : WideProspect → EReal}

/-! ### No less power than the metric -/

section Seen

variable {S : WideProspect} {T : Finset (Set S.Out)}

open Classical in
/-- The set of a finite description to which an outcome belongs.

* `S`: an element of `GoalFree.WideProspect`
* `T`: the sets
* `B₀`: the set for the outcomes that belong to none
* `y`: the outcome

The result is one of the sets. -/
noncomputable def cellOf (T : Finset (Set S.Out)) (B₀ : T) (y : S.Out) : T :=
  if h : ∃ B : T, y ∈ (B : Set S.Out) then h.choose else B₀

/-- An outcome of a set belongs to this set and to no other.

* `hT`, `hy`: `GoalFree.IsCells S.vol T`; `y ∈ ↑B`
* `S`, `T`: the wide prospect and the sets of a finite description (implicit), with `hT`: they are
  disjoint and measurable, each with a volume that is neither 0 nor infinite
* `B₀`: the set for the outcomes that belong to none
* `B`: the set
* `y`: the outcome (implicit), with `hy`: it belongs to `B`

The result is the equation. -/
theorem cellOf_eq (hT : IsCells S.vol T) (B₀ B : T) {y : S.Out} (hy : y ∈ (B : Set S.Out)) :
    cellOf T B₀ y = B := by
  have h : ∃ B : T, y ∈ (B : Set S.Out) := ⟨B, hy⟩
  unfold cellOf
  rw [dite_eq_left h]
  by_contra hne
  have h1 := hT.apart h.choose.2 B.2 fun e => hne (Subtype.ext e)
  exact (disjoint_left.1 h1) h.choose_spec hy

/-- What a finite description leaves out: the outcomes that belong to none of its sets.

* `S`: an element of `GoalFree.WideProspect`
* `T`: the sets

The result is a set of outcomes. -/
def restOf (T : Finset (Set S.Out)) : Set S.Out := (⋃ B ∈ T, B)ᶜ

/-- What is left out is measurable.

* `hT`: `GoalFree.IsCells S.vol T`
* `S`, `T`: the wide prospect and the sets of a finite description (implicit), with `hT`: they are
  disjoint and measurable, each with a volume that is neither 0 nor infinite

The result is this fact. -/
theorem measurableSet_restOf (hT : IsCells S.vol T) : MeasurableSet (restOf T) :=
  (T.measurableSet_biUnion hT.meas).compl

/-- The outcomes that are sent to a set are those of this set, and perhaps what is left out.

* `hT`: `GoalFree.IsCells S.vol T`
* `S`, `T`: the wide prospect and the sets of a finite description (implicit), with `hT`: they are
  disjoint and measurable, each with a volume that is neither 0 nor infinite
* `B₀`: the set for the outcomes that belong to none
* `B`: the set

The result is both inclusions. -/
theorem cellOf_preimage (hT : IsCells S.vol T) (B₀ B : T) :
    (B : Set S.Out) ⊆ cellOf T B₀ ⁻¹' {B} ∧ cellOf T B₀ ⁻¹' {B} ⊆ (B : Set S.Out) ∪ restOf T := by
  refine ⟨fun y hy => cellOf_eq hT B₀ B hy, fun y hy => ?_⟩
  by_cases h : y ∈ restOf T
  · exact Or.inr h
  · left
    unfold restOf at h
    simp only [mem_compl_iff, mem_iUnion, exists_prop, not_exists, not_and, not_forall,
      not_not] at h
    obtain ⟨B', hB', hy'⟩ := h
    have h1 := cellOf_eq hT B₀ ⟨B', hB'⟩ hy'
    have h2 : (⟨B', hB'⟩ : T) = B := h1.symm.trans hy
    rw [← h2]
    exact hy'

/-- Telling only the set is measurable.

* `hT`: `GoalFree.IsCells S.vol T`
* `S`, `T`: the wide prospect and the sets of a finite description (implicit), with `hT`: they are
  disjoint and measurable, each with a volume that is neither 0 nor infinite
* `B₀`: the set for the outcomes that belong to none

The result is this fact. -/
theorem measurable_cellOf (hT : IsCells S.vol T) (B₀ : T) :
    @Measurable S.Out T S.meas ⊤ (cellOf T B₀) := by
  classical
  have h1 : ∀ B : T, MeasurableSet (cellOf T B₀ ⁻¹' {B}) := fun B => by
    have h2 : cellOf T B₀ ⁻¹' {B} = (B : Set S.Out) ∪ (cellOf T B₀ ⁻¹' {B} ∩ restOf T) := by
      ext y
      constructor
      · intro hy
        rcases (cellOf_preimage hT B₀ B).2 hy with h | h
        · exact Or.inl h
        · exact Or.inr ⟨hy, h⟩
      · rintro (h | h)
        · exact (cellOf_preimage hT B₀ B).1 h
        · exact h.1
    have h3 : cellOf T B₀ ⁻¹' {B} ∩ restOf T = if B = B₀ then restOf T else ∅ := by
      ext y
      have h4 : y ∈ restOf T → cellOf T B₀ y = B₀ := fun hy => by
        unfold cellOf
        rw [dite_eq_right]
        rintro ⟨B', hB'⟩
        exact hy (mem_biUnion B'.2 hB')
      by_cases hB : B = B₀
      · rw [ite_eq_left hB]
        exact ⟨fun h => h.2, fun h => ⟨(h4 h).trans hB.symm, h⟩⟩
      · rw [ite_eq_right hB]
        exact ⟨fun h => (hB (h.1.symm.trans (h4 h.2))).elim, fun h => h.elim⟩
    rw [h2, h3]
    refine (hT.meas B B.2).union ?_
    split_ifs
    · exact measurableSet_restOf hT
    · exact MeasurableSet.empty
  intro E _
  have : cellOf T B₀ ⁻¹' E = ⋃ B ∈ E, cellOf T B₀ ⁻¹' {B} := by
    ext y
    simp
  rw [this]
  exact MeasurableSet.biUnion E.to_countable fun B _ => h1 B

/-- The same map, into the outcomes of the finite description as a wide prospect.

* `S`: an element of `GoalFree.WideProspect`
* `T`: the sets
* `B₀`: the set for the outcomes that belong to none

The result is a map between the outcomes of two wide prospects. -/
noncomputable def cellMap (T : Finset (Set S.Out)) (B₀ : T) : S.Out → (S.seen T).wide.Out :=
  cellOf T B₀

/-- This map is measurable.

* `hT`: `GoalFree.IsCells S.vol T`
* `S`, `T`: the wide prospect and the sets of a finite description (implicit), with `hT`: they are
  disjoint and measurable, each with a volume that is neither 0 nor infinite
* `B₀`: the set for the outcomes that belong to none

The result is this fact. -/
theorem measurable_cellMap (hT : IsCells S.vol T) (B₀ : T) :
    Measurable (cellMap (S := S) T B₀) := measurable_cellOf hT B₀

/-- The outcomes that this map sends to a set.

* `hT`: `GoalFree.IsCells S.vol T`
* `S`, `T`: the wide prospect and the sets of a finite description (implicit), with `hT`: they are
  disjoint and measurable, each with a volume that is neither 0 nor infinite
* `B₀`: the set for the outcomes that belong to none
* `B`: the set

The result is both inclusions. -/
theorem cellMap_preimage (hT : IsCells S.vol T) (B₀ : T) (B : (S.seen T).wide.Out) :
    (B : T).1 ⊆ cellMap (S := S) T B₀ ⁻¹' {B} ∧
      cellMap (S := S) T B₀ ⁻¹' {B} ⊆ (B : T).1 ∪ restOf T := cellOf_preimage hT B₀ B

/-- **A finite description that leaves no volume out shows no more power than there is.**

* `hY`, `hS`, `hT`, `h0`: `GoalFree.FiveOn D Y`; `S.Bounded`; `S.Cells T`; `S.vol (GoalFree.restOf
  T) = 0`
* `D`, `Y`: the class of wide prospects and the metric (implicit), with `hY`: the five axioms
* `hD`: every bounded prospect belongs to the class
* `S`: the wide prospect (implicit), with `hS`: it is bounded
* `T`: the sets (implicit), with `hT`: they are a finite description of which something can be
  reached, and `h0`: what they leave out has no volume

The result is the inequality. -/
theorem FiveOn.seen_le (hY : FiveOn D Y) (hD : ∀ S, S.Bounded → D S) (hS : S.Bounded)
    (hT : S.Cells T) (h0 : S.vol (restOf T) = 0) : Y (S.seen T).wide ≤ Y S := by
  obtain ⟨_, B₀, hB₀, _⟩ := hT.some
  have hc := hT.toIsCells
  have hm := measurable_cellMap hc ⟨B₀, hB₀⟩
  have hO := hS.toOk.seen hT
  refine hY.le_of_map hD hS hO.wide_bounded hm
    (Measure.ext_of_singleton fun B => ?_) fun a => ⟨a, fun E hE t => ?_⟩
  · refine (Measure.map_apply hm MeasurableSet.of_discrete).trans ?_
    refine Eq.trans ?_ ((S.seen T).wide_vol_single B).symm
    refine Eq.trans ?_ (ENNReal.ofReal_toReal (hc.fin (B : T).1 (B : T).2)).symm
    refine le_antisymm ?_ (measure_mono (cellMap_preimage hc _ B).1)
    refine (measure_mono (cellMap_preimage hc _ B).2).trans ((measure_union_le _ _).trans ?_)
    rw [h0, add_zero]
  · have hG : Measurable fun p : S.Out × ℝ => (cellMap (S := S) T ⟨B₀, hB₀⟩ p.1, p.2) :=
      (hm.comp measurable_fst).prodMk measurable_snd
    have h1 : ∀ E : Set (S.seen T).wide.Out,
        ((S.law a).map fun p : S.Out × ℝ => (cellMap (S := S) T ⟨B₀, hB₀⟩ p.1, p.2))
          (E ×ˢ Iic t) = S.law a ((cellMap (S := S) T ⟨B₀, hB₀⟩ ⁻¹' E) ×ˢ Iic t) := fun E =>
      Measure.map_apply hG (MeasurableSet.of_discrete.prod measurableSet_Iic)
    rw [← h1 E, law_sum _ E measurableSet_Iic, law_sum _ E measurableSet_Iic]
    refine Finset.sum_le_sum fun B _ => indicator_le_indicator ?_
    rw [h1 {B}]
    refine ((S.seen T).wide_law_single a B measurableSet_Iic).trans_le ?_
    change ((S.law a).restrict ((B : T).1 ×ˢ univ)).map Prod.snd (Iic t) ≤ _
    rw [Measure.map_apply measurable_snd measurableSet_Iic,
      Measure.restrict_apply (measurable_snd measurableSet_Iic)]
    exact measure_mono fun p hp => ⟨(cellMap_preimage hc _ B).1 hp.2.1, hp.1⟩

/-- What a finite description leaves out can be added as one more set, if it has a volume.

* `hS`, `hT`, `h0`: `S.Bounded`; `S.Cells T`; `S.vol (GoalFree.restOf T) ≠ 0`
* `S`: the wide prospect (implicit), with `hS`: it is bounded
* `T`: the sets (implicit), with `hT`: they are a finite description of which something can be
  reached, and `h0`: what they leave out has a volume

The result is that it is a new set, that the sets are a finite description again, and that this one
leaves nothing out. -/
theorem WideProspect.Bounded.cells_insert (hS : S.Bounded) (hT : S.Cells T)
    (h0 : S.vol (restOf T) ≠ 0) :
    restOf T ∉ T ∧ S.Cells (insert (restOf T) T) ∧ restOf (insert (restOf T) T) = ∅ := by
  classical
  have hc := hT.toIsCells
  have apart : ∀ B ∈ T, Disjoint (restOf T) B := fun B hB => disjoint_left.2 fun y hy hy' =>
    hy (mem_biUnion hB hy')
  have hn : restOf T ∉ T := fun h => by
    have : restOf T = ∅ := disjoint_self.1 (apart _ h)
    exact h0 (by rw [this, measure_empty])
  refine ⟨hn, ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩, ?_⟩
  · intro B hB
    rcases Finset.mem_insert.1 hB with rfl | h
    · exact measurableSet_restOf hc
    · exact hc.meas B h
  · rw [Finset.coe_insert]
    exact (pairwiseDisjoint_insert_of_notMem fun h => hn (Finset.mem_coe.1 h)).2
      ⟨hc.apart, fun B hB => apart B (Finset.mem_coe.1 hB)⟩
  · intro B hB
    rcases Finset.mem_insert.1 hB with rfl | h
    · exact h0
    · exact hc.pos B h
  · exact fun B _ => ((measure_mono (subset_univ B)).trans_lt hS.finite.lt_top).ne
  · obtain ⟨a, B, hB, h⟩ := hT.some
    exact ⟨a, B, Finset.mem_insert_of_mem hB, h⟩
  · ext y
    simp only [mem_empty_iff_false, iff_false]
    intro hy
    by_cases h : y ∈ restOf T
    · exact hy (mem_biUnion (Finset.mem_insert_self _ _) h)
    · unfold restOf at h
      simp only [mem_compl_iff, mem_iUnion, exists_prop, not_exists, not_and, not_forall,
        not_not] at h
      obtain ⟨B, hB, hy'⟩ := h
      exact hy (mem_biUnion (Finset.mem_insert_of_mem hB) hy')

/-- **No less power than the metric.** Whatever meets the five axioms gives a bounded prospect at
least the value of the metric with the two numbers that it shows on prospects with finitely many
outcomes.

* `hY`, `hζ`, `hr`, `hS`: `GoalFree.FiveOn D Y`; `1 ≤ ζ`; `0 ≤ r`; `S.Bounded`
* `D`, `Y`: the class of wide prospects and the metric (implicit), with `hY`: the five axioms
* `hD`: every bounded prospect belongs to the class
* `ζ`: the exponent (implicit), with `hζ`: it is at least 1
* `r`: the rate (implicit), with `hr`: it is not negative
* `h`: on prospects with finitely many outcomes `Y` is the metric with these numbers
* `S`: the wide prospect (implicit), with `hS`: it is bounded

The result is the inequality. -/
theorem FiveOn.widePower_le (hY : FiveOn D Y) (hD : ∀ S, S.Bounded → D S) {ζ r : ℝ} (hζ : 1 ≤ ζ)
    (hr : 0 ≤ r) (h : ∀ S : Prospect, S.Ok → Y S.wide = widePower ζ r S.wide)
    (hS : S.Bounded) : widePower ζ r S ≤ Y S := by
  classical
  have h0 : 0 < ζ := one_pos.trans_le hζ
  rw [hS.toOk.power_eq hζ hr]
  refine iSup₂_le fun T hT => ?_
  rw [← widePower_wide h0 hr (hS.toOk.seen hT)]
  by_cases hR : S.vol (restOf T) = 0
  · rw [← h _ (hS.toOk.seen hT)]
    exact hY.seen_le hD hS hT hR
  · obtain ⟨hn, hT', hR'⟩ := hS.cells_insert hT hR
    refine le_trans ?_ (hY.seen_le hD hS hT' (by rw [hR', measure_empty]))
    rw [h _ (hS.toOk.seen hT'), widePower_eq_bitsIso h0, widePower_eq_bitsIso h0,
      (hS.toOk.seen hT).wideValue_wide h0 hr, (hS.toOk.seen hT').wideValue_wide h0 hr,
      hS.toOk.ofReal_value_seen hT h0 hr, hS.toOk.ofReal_value_seen hT' h0 hr]
    exact (bitsIso h0).monotone (Finset.sum_le_sum_of_subset (Finset.subset_insert _ _))

end Seen

/-! ### The theorem -/

/-- **On bounded prospects the five axioms leave two numbers free and nothing else.**

* `hY`: `GoalFree.FiveOn D Y`
* `D`, `Y`: the class of wide prospects and the metric (implicit), with `hY`: the five axioms
* `hD`: every bounded prospect belongs to the class

The result is the two numbers, and that the metric has these values on all bounded prospects. -/
theorem FiveOn.eq_widePower (hY : FiveOn D Y) (hD : ∀ S, S.Bounded → D S) :
    ∃ ζ r : ℝ, 1 ≤ ζ ∧ 0 ≤ r ∧ ∀ S : WideProspect, S.Bounded → Y S = widePower ζ r S := by
  obtain ⟨ζ, r, hζ, hr, h⟩ := (hY.prospectAxioms hD).unique
  have h1 : ∀ S : Prospect, S.Ok → Y S.wide = widePower ζ r S.wide := fun S hS => by
    rw [widePower_wide (one_pos.trans_le hζ) hr hS, ← h S hS,
      EReal.coe_toReal (hY.real S hS).2 (hY.real S hS).1]
  exact ⟨ζ, r, hζ, hr, fun S hS => le_antisymm (hY.le_widePower hD hζ hr h1 hS)
    (hY.widePower_le hD hζ hr h1 hS)⟩

/-- Only the values on the bounded prospects matter, since the constructions do not lead out of
them.

* `hY`, `h`: `GoalFree.FiveOn GoalFree.WideProspect.Bounded Y'`; `∀ (S : GoalFree.WideProspect),
  S.Bounded → Y S = Y' S`
* `Y`, `Y'`: the two metrics (implicit), with `hY`: the second meets the five axioms, and `h`: they
  agree on bounded prospects

The result is the five axioms for the first one. -/
theorem FiveOn.congr {Y' : WideProspect → EReal} (hY : FiveOn WideProspect.Bounded Y')
    (h : ∀ S : WideProspect, S.Bounded → Y S = Y' S) : FiveOn WideProspect.Bounded Y where
  real := fun S hS => by
    rw [h _ hS.wide_bounded]
    exact hY.real S hS
  unsteered := fun S Ω _ κ _ hS hN => by
    rw [h _ hS, h _ hN]
    exact hY.unsteered S Ω κ hS hN
  morePlans := fun Ω _ v A B _ _ P Q hP hQ hle => by
    rw [h _ hP, h _ hQ]
    exact hY.morePlans Ω v A B P Q hP hQ hle
  oneAfterOther := fun S T hS hT => by
    rw [h _ hS, h _ hT, h _ (hS.andThen hT)]
    exact hY.oneAfterOther S T hS hT
  seenLot := by
    obtain ⟨φ, hφ, h1⟩ := hY.seenLot
    refine ⟨φ, hφ, fun C _ γ U hγ hs hU => ?_⟩
    rw [h _ (WideProspect.Bounded.lot hγ hs hU), h1 C γ U hγ hs hU]
    exact Finset.sum_congr rfl fun c _ => by rw [h _ (hU c)]
  lotForChoice := fun S T hS hT => by
    rw [h _ (hS.coin hT), h _ (hS.choice hT)]
    exact hY.lotForChoice S T hS hT

/-- **Five axioms for any number of outcomes.** Asked of all prospects with a finite volume and
bounded densities, the five axioms hold exactly for the metric of the published note.

* `Y`: the metric, an extended real number for each wide prospect

The result is the equivalence. -/
theorem bounded_iff (Y : WideProspect → EReal) : FiveOn WideProspect.Bounded Y ↔
    ∃ ζ r : ℝ, 1 ≤ ζ ∧ 0 ≤ r ∧ ∀ S : WideProspect, S.Bounded → Y S = widePower ζ r S :=
  ⟨fun hY => hY.eq_widePower fun _ h => h, fun ⟨_, _, hζ, hr, h⟩ =>
    (widePower_five hζ hr fun _ hS => hS.toOk).congr h⟩

/-- **… and for exactly one choice of the two numbers.**

* `Y`: the metric, an extended real number for each wide prospect

The result is the equivalence. -/
theorem bounded_existsUnique (Y : WideProspect → EReal) : FiveOn WideProspect.Bounded Y ↔
    ∃! p : ℝ × ℝ, 1 ≤ p.1 ∧ 0 ≤ p.2 ∧
      ∀ S : WideProspect, S.Bounded → Y S = widePower p.1 p.2 S := by
  rw [bounded_iff]
  constructor
  · rintro ⟨ζ, r, hζ, hr, h⟩
    refine ⟨(ζ, r), ⟨hζ, hr, h⟩, ?_⟩
    rintro ⟨ζ', r'⟩ ⟨hζ', hr', h'⟩
    have h1 : ∀ S : Prospect, S.Ok → prospectPower ζ r S = prospectPower ζ' r' S := by
      intro S hS
      have e := (h _ hS.wide_bounded).symm.trans (h' _ hS.wide_bounded)
      rw [widePower_wide (one_pos.trans_le hζ) hr hS,
        widePower_wide (one_pos.trans_le hζ') hr' hS] at e
      exact EReal.coe_injective e
    have h2 := (prospectAxioms_existsUnique (prospectPower ζ r)).1 (prospect_axioms hζ hr)
    exact h2.unique ⟨hζ', hr', h1⟩ ⟨hζ, hr, fun _ _ => rfl⟩
  · rintro ⟨p, ⟨h1, h2, h3⟩, -⟩
    exact ⟨p.1, p.2, h1, h2, h3⟩

end GoalFree

end SafeAgents
