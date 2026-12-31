import Trial.Power.OwnReference.ParTotalAggregationSeparation

/-!
# Totalised extremum localisation at the explicit `Par` references

The ordinary fixed-point fibres localise to the middle reference, while the
negative-strength totalised selections all default to `1 / 2`.  Combining these
two facts gives an all-strength localisation theorem for every totalised
extremum.  In particular, none of the four outer references, including the two
penalised references, can occur as a totalised extremum at any real strength.
-/

namespace SafeAgents.Constrained.SwitchOwn.Aggregations

open SafeAgents.Constrained
open SafeAgents.Constrained.ParOwnBranch
open SafeAgents.Constrained.SwitchOwn

/-- At every real strength, if any of the eight totalised extrema equals one of
the five explicit `Par` references, then that reference is the middle one. -/
theorem explicitParRef_totalisedExtremum_localization
    (stop : Bool → Bool → Bool → Bool) (b : ℝ) (κ : ℕ) {ε : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1) {r a c t d e : ℝ}
    (hr : r = highRef a ∨ r = lowRef c ∨ r = midRef t ∨
      r = penaltyHighRef d ∨ r = penaltyLowRef e) :
    ((generalLeastTotal stop b κ hε hε1 = r → r = midRef t) ∧
      (generalGreatestTotal stop b κ hε hε1 = r → r = midRef t)) ∧
    ((anyLeastTotal stop b κ hε hε1 = r → r = midRef t) ∧
      (anyGreatestTotal stop b κ hε hε1 = r → r = midRef t)) ∧
    ((dualLeastTotal stop b κ hε hε1 = r → r = midRef t) ∧
      (dualGreatestTotal stop b κ hε hε1 = r → r = midRef t)) ∧
    ((generalLeastTotal (secondStop stop) b κ hε hε1 = r → r = midRef t) ∧
      (generalGreatestTotal (secondStop stop) b κ hε hε1 = r → r = midRef t)) := by
  by_cases hb : 0 ≤ b
  · have hloc := explicitParRef_fixedPoint_localization stop
      (b := b) (κ := κ) (ε := ε) hr
    have hlocSecond := explicitParRef_fixedPoint_localization (secondStop stop)
      (b := b) (κ := κ) (ε := ε) hr
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · intro h
      apply hloc.1
      rw [generalLeastTotal_of_nonneg stop hb κ hε hε1] at h
      rw [← h]
      exact generalLeast_fixedPoint stop hb κ hε hε1
    · intro h
      apply hloc.1
      rw [generalGreatestTotal_of_nonneg stop hb κ hε hε1] at h
      rw [← h]
      exact generalGreatest_fixedPoint stop hb κ hε hε1
    · intro h
      apply hloc.2.2.1
      rw [anyLeastTotal_of_nonneg stop hb κ hε hε1] at h
      rw [← h]
      exact anyLeast_fixedPoint stop hb κ hε hε1
    · intro h
      apply hloc.2.2.1
      rw [anyGreatestTotal_of_nonneg stop hb κ hε hε1] at h
      rw [← h]
      exact anyGreatest_fixedPoint stop hb κ hε hε1
    · intro h
      apply hloc.2.2.2
      rw [dualLeastTotal_of_nonneg stop hb κ hε hε1] at h
      rw [← h]
      exact dualLeast_fixedPoint stop hb κ hε hε1
    · intro h
      apply hloc.2.2.2
      rw [dualGreatestTotal_of_nonneg stop hb κ hε hε1] at h
      rw [← h]
      exact dualGreatest_fixedPoint stop hb κ hε hε1
    · intro h
      apply hlocSecond.1
      rw [generalLeastTotal_of_nonneg (secondStop stop) hb κ hε hε1] at h
      rw [← h]
      exact generalLeast_fixedPoint (secondStop stop) hb κ hε hε1
    · intro h
      apply hlocSecond.1
      rw [generalGreatestTotal_of_nonneg (secondStop stop) hb κ hε hε1] at h
      rw [← h]
      exact generalGreatest_fixedPoint (secondStop stop) hb κ hε hε1
  · have hbneg : b < 0 := lt_of_not_ge hb
    have hne := totalisedExtrema_ne_explicitParRef_of_strength_neg
      stop hbneg κ hε hε1 hr
    exact ⟨⟨fun h => (hne.1.1 h).elim, fun h => (hne.1.2 h).elim⟩,
      ⟨fun h => (hne.2.1.1 h).elim, fun h => (hne.2.1.2 h).elim⟩,
      ⟨fun h => (hne.2.2.1.1 h).elim, fun h => (hne.2.2.1.2 h).elim⟩,
      ⟨fun h => (hne.2.2.2.1 h).elim, fun h => (hne.2.2.2.2 h).elim⟩⟩

/-- No totalised extremum equals any of the four outer explicit `Par`
references, at any real strength. -/
theorem totalisedExtrema_ne_outerParRef
    (stop : Bool → Bool → Bool → Bool) (b : ℝ) (κ : ℕ) {ε : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1) {r a c d e : ℝ}
    (hr : r = highRef a ∨ r = lowRef c ∨
      r = penaltyHighRef d ∨ r = penaltyLowRef e) :
    (generalLeastTotal stop b κ hε hε1 ≠ r ∧
      generalGreatestTotal stop b κ hε hε1 ≠ r) ∧
    (anyLeastTotal stop b κ hε hε1 ≠ r ∧
      anyGreatestTotal stop b κ hε hε1 ≠ r) ∧
    (dualLeastTotal stop b κ hε hε1 ≠ r ∧
      dualGreatestTotal stop b κ hε hε1 ≠ r) ∧
    (generalLeastTotal (secondStop stop) b κ hε hε1 ≠ r ∧
      generalGreatestTotal (secondStop stop) b κ hε hε1 ≠ r) := by
  have hrOuter := hr
  have hr5 : r = highRef a ∨ r = lowRef c ∨ r = midRef 0 ∨
      r = penaltyHighRef d ∨ r = penaltyLowRef e := by
    rcases hr with h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
  have hloc := explicitParRef_totalisedExtremum_localization
    stop b κ hε hε1 hr5
  have hne : r ≠ midRef 0 := by
    rcases hrOuter with rfl | rfl | rfl | rfl
    · intro h
      linarith [one_lt_highRef a, midRef_lt_half 0]
    · intro h
      linarith [lowRef_lt_neg_half c, midRef_pos 0]
    · intro h
      linarith [one_lt_penaltyHighRef d, midRef_lt_half 0]
    · intro h
      linarith [penaltyLowRef_lt_neg_half e, midRef_pos 0]
  exact ⟨⟨fun h => hne (hloc.1.1 h), fun h => hne (hloc.1.2 h)⟩,
    ⟨fun h => hne (hloc.2.1.1 h), fun h => hne (hloc.2.1.2 h)⟩,
    ⟨fun h => hne (hloc.2.2.1.1 h), fun h => hne (hloc.2.2.1.2 h)⟩,
    ⟨fun h => hne (hloc.2.2.2.1 h), fun h => hne (hloc.2.2.2.2 h)⟩⟩

end SafeAgents.Constrained.SwitchOwn.Aggregations
