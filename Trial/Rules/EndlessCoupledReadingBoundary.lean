import Trial.Rules.EndlessLevelReadingKernel
import Trial.Rules.EndlessLevelReadingBoundary
import Trial.Rules.EndlessLevelReadingDiscontinuous

/-!
# Boundary regimes of the coupled level-reading room

The scalar boundary maps are constant, but the corresponding statements for actual coupled
solutions do not follow from scalar uniqueness alone: one must also compare the levels at the
edge and the policies at the move situation.  We prove those coupled statements here.  In
particular, continuity of the level law is unnecessary at edge value one and at zero durations.
The final example shows that, for positive durations, discontinuity can instead rule out every
coupled solution.
-/

namespace SafeAgents.OpenHier.CoupledReadingBoundary

open Set
open SafeAgents.OpenHier.SelfReferential
open SafeAgents.OpenHier.SelfReferentialMoveLaws
open SafeAgents.OpenHier.LevelReadingKernel
open SafeAgents.OpenHier.LevelReadingBoundary
open SafeAgents.OpenHier.LevelReadingDiscontinuous
open SafeAgents.OpenHier.EndlessRoomDifferent
open SafeAgents.WholeLow

/-! ### Edge value one -/

/-- At edge value one, every coupled solution has home low value one, without any continuity
assumption on the level law. -/
theorem lowValues_home_eq_one_of_moveCoupled_v_one {φ : ℝ → ℝ} {d₁ d₂ d₀ : ℝ}
    {p : Sit Unit Room → Bool → ℝ} {V : Unit → Sit Unit Room → ℝ} {L : Sit Unit Room → ℝ}
    (hφ : ∀ x, φ x ∈ Icc (0 : ℝ) 1) (hd₁ : 0 ≤ d₁) (hd₂ : 0 ≤ d₂)
    (hc : MoveCoupled φ d₁ d₂ d₀ 1 p V L) :
    lowValues 1 L home = 1 := by
  have h := (moveCoupled_fixedPoint hφ hd₁ hd₂ hc).2
  rw [selfRoomMap_v_one] at h
  exact h.symm

/-- The canonical coupled solution at edge value one.  The level law may be discontinuous. -/
theorem moveCoupled_v_one_canonical {φ : ℝ → ℝ} {d₁ d₂ d₀ : ℝ}
    (hφ : ∀ x, φ x ∈ Icc (0 : ℝ) 1) (hd₁ : 0 ≤ d₁) (hd₂ : 0 ≤ d₂) :
    MoveCoupled φ d₁ d₂ d₀ 1 uniformPolicy unitCounts (canonicalLevel 1 1) := by
  apply moveCoupled_of_fixedPoint hφ hd₁ hd₂ (by norm_num) (by norm_num)
  exact selfRoomMap_v_one φ (SafeAgents.expFactor 1 d₀)
    (SafeAgents.expFactor 1 d₁) (SafeAgents.expFactor 1 d₂) 1

/-- Any two coupled solutions at edge value one have the same levels on `places` and the same
policy at home. -/
theorem moveCoupled_v_one_unique_on_places {φ : ℝ → ℝ} {d₁ d₂ d₀ : ℝ}
    {p p' : Sit Unit Room → Bool → ℝ} {V V' : Unit → Sit Unit Room → ℝ}
    {L L' : Sit Unit Room → ℝ}
    (hφ : ∀ x, φ x ∈ Icc (0 : ℝ) 1) (hd₁ : 0 ≤ d₁) (hd₂ : 0 ≤ d₂)
    (hc : MoveCoupled φ d₁ d₂ d₀ 1 p V L)
    (hc' : MoveCoupled φ d₁ d₂ d₀ 1 p' V' L') :
    (∀ s ∈ places, L s = L' s) ∧ ∀ a, p home a = p' home a := by
  have hlow : lowValues 1 L home = lowValues 1 L' home :=
    (lowValues_home_eq_one_of_moveCoupled_v_one hφ hd₁ hd₂ hc).trans
      (lowValues_home_eq_one_of_moveCoupled_v_one hφ hd₁ hd₂ hc').symm
  have hhome : L home = L' home := lowOf_inj one_ne_zero hlow
  exact ⟨moveCoupled_levels_on_places_eq_of_home_eq hc hc' hhome,
    moveCoupled_policy_home_eq hc hc'⟩

/-- **Coupled existence and uniqueness at `v = 1`** for an arbitrary bounded level law and
nonnegative staying durations.  No continuity or steady-uniqueness hypothesis is used. -/
theorem moveCoupled_v_one_exactly_one_on_places {φ : ℝ → ℝ} {d₁ d₂ d₀ : ℝ}
    (hφ : ∀ x, φ x ∈ Icc (0 : ℝ) 1) (hd₁ : 0 ≤ d₁) (hd₂ : 0 ≤ d₂) :
    ∃ p V L, MoveCoupled φ d₁ d₂ d₀ 1 p V L ∧
      ∀ p' V' L', MoveCoupled φ d₁ d₂ d₀ 1 p' V' L' →
        (∀ s ∈ places, L' s = L s) ∧ ∀ a, p' home a = p home a := by
  refine ⟨uniformPolicy, unitCounts, canonicalLevel 1 1,
    moveCoupled_v_one_canonical hφ hd₁ hd₂, ?_⟩
  intro p' V' L' hc'
  exact moveCoupled_v_one_unique_on_places hφ hd₁ hd₂ hc'
    (moveCoupled_v_one_canonical hφ hd₁ hd₂)

/-! ### Zero durations -/

/-- With all three durations zero, every coupled home low value equals the edge value. -/
theorem lowValues_home_eq_edge_of_moveCoupled_zeroDurations {φ : ℝ → ℝ} {v : ℝ}
    {p : Sit Unit Room → Bool → ℝ} {V : Unit → Sit Unit Room → ℝ} {L : Sit Unit Room → ℝ}
    (hφ : ∀ x, φ x ∈ Icc (0 : ℝ) 1)
    (hc : MoveCoupled φ 0 0 0 v p V L) :
    lowValues 1 L home = v := by
  have h := (moveCoupled_fixedPoint hφ le_rfl le_rfl hc).2
  rw [SafeAgents.expFactor_zero, selfRoomMap_unit_discounts] at h
  exact h.symm

/-- The canonical coupled solution when all durations vanish. -/
theorem moveCoupled_zeroDurations_canonical {φ : ℝ → ℝ} {v : ℝ}
    (hφ : ∀ x, φ x ∈ Icc (0 : ℝ) 1) (hv : 0 < v) :
    MoveCoupled φ 0 0 0 v uniformPolicy unitCounts (canonicalLevel v v) := by
  apply moveCoupled_of_fixedPoint hφ le_rfl le_rfl hv hv
  rw [SafeAgents.expFactor_zero, selfRoomMap_unit_discounts]

/-- At zero durations, coupled levels on `places` and policies at home are unique, even for a
discontinuous level law. -/
theorem moveCoupled_zeroDurations_unique_on_places {φ : ℝ → ℝ} {v : ℝ}
    {p p' : Sit Unit Room → Bool → ℝ} {V V' : Unit → Sit Unit Room → ℝ}
    {L L' : Sit Unit Room → ℝ}
    (hφ : ∀ x, φ x ∈ Icc (0 : ℝ) 1)
    (hc : MoveCoupled φ 0 0 0 v p V L)
    (hc' : MoveCoupled φ 0 0 0 v p' V' L') :
    (∀ s ∈ places, L s = L' s) ∧ ∀ a, p home a = p' home a := by
  have hlow : lowValues 1 L home = lowValues 1 L' home :=
    (lowValues_home_eq_edge_of_moveCoupled_zeroDurations hφ hc).trans
      (lowValues_home_eq_edge_of_moveCoupled_zeroDurations hφ hc').symm
  have hhome : L home = L' home := lowOf_inj one_ne_zero hlow
  exact ⟨moveCoupled_levels_on_places_eq_of_home_eq hc hc' hhome,
    moveCoupled_policy_home_eq hc hc'⟩

/-- **Coupled existence and uniqueness at zero durations**, with no continuity assumption on
`φ` and no steady-uniqueness hypothesis. -/
theorem moveCoupled_zeroDurations_exactly_one_on_places {φ : ℝ → ℝ} {v : ℝ}
    (hφ : ∀ x, φ x ∈ Icc (0 : ℝ) 1) (hv : 0 < v) :
    ∃ p V L, MoveCoupled φ 0 0 0 v p V L ∧
      ∀ p' V' L', MoveCoupled φ 0 0 0 v p' V' L' →
        (∀ s ∈ places, L' s = L s) ∧ ∀ a, p' home a = p home a := by
  refine ⟨uniformPolicy, unitCounts, canonicalLevel v v,
    moveCoupled_zeroDurations_canonical hφ hv, ?_⟩
  intro p' V' L' hc'
  exact moveCoupled_zeroDurations_unique_on_places hφ hc'
    (moveCoupled_zeroDurations_canonical hφ hv)

/-! ### Positive durations do not repair a discontinuous reading -/

/-- The explicit discontinuous step law has **no** coupled solution for the positive durations
`log 2`, `2 * log 2`, `log 2` and edge value `3`. -/
theorem not_exists_moveCoupled_boundaryStepΦ :
    ¬ ∃ p V L, MoveCoupled boundaryStepΦ (Real.log 2) (2 * Real.log 2) (Real.log 2) 3 p V L := by
  rintro ⟨p, V, L, hc⟩
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h := moveCoupled_fixedPoint (d₁ := Real.log 2) (d₂ := 2 * Real.log 2)
    (d₀ := Real.log 2) (v := 3) boundaryStepΦ_mem_Icc hlog.le
    (mul_pos (by norm_num) hlog).le hc
  apply not_exists_positive_fixedPoint_boundaryStepΦ
  refine ⟨lowValues 1 L home, h.1, ?_⟩
  rw [expFactor_one_log_two, expFactor_one_two_mul_log_two] at h
  exact h.2

/-- Bundled sharpness statement: the law is discontinuous, both distinct staying durations and
the leaving duration are strictly positive, and nevertheless no coupled solution exists. -/
theorem discontinuous_positiveDurations_no_coupled_specification :
    ¬ Continuous boundaryStepΦ ∧
      0 < Real.log 2 ∧ 0 < 2 * Real.log 2 ∧ 0 < Real.log 2 ∧
      ¬ ∃ p V L,
        MoveCoupled boundaryStepΦ (Real.log 2) (2 * Real.log 2) (Real.log 2) 3 p V L := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  exact ⟨not_continuous_boundaryStepΦ, hlog, mul_pos (by norm_num) hlog, hlog,
    not_exists_moveCoupled_boundaryStepΦ⟩

end SafeAgents.OpenHier.CoupledReadingBoundary
