import Trial.Rules.RoughBoundaryProfile

/-!
# Numerical certificates for the exact boundary maximum

These lemmas convert the certified rational enclosure of `yStar` into explicit
bounds for the one-variable boundary profile.  They do not assert a global
bound for `pairU` or `pairValue` away from that profile.
-/

namespace SafeAgents.Rough.RootCertificates

open SafeAgents.Rough.ExactSupremum
open SafeAgents.Rough.RootArithmetic
open SafeAgents.Rough.BoundaryProfile
open SafeAgents.Rough.CoordinateBridge

/-- The exact boundary maximum has a tight rational enclosure. -/
lemma boundaryU_yStar_tight_rational_enclosure :
    (87987 / 80000 : ℝ) < boundaryU yStar ∧
      boundaryU yStar < (21997 / 20000 : ℝ) := by
  rw [boundaryU_yStar]
  constructor <;>
    linarith [yStar_tight_rational_enclosure.1, yStar_tight_rational_enclosure.2]

/-- The exact boundary maximum is strictly below `11 / 10`. -/
lemma boundaryU_yStar_lt_eleven_div_ten :
    boundaryU yStar < (11 / 10 : ℝ) := by
  linarith [boundaryU_yStar_tight_rational_enclosure.2]

/-- Every point of the nonnegative boundary profile lies strictly below the
tight rational upper endpoint. -/
lemma boundaryU_lt_tight_upper {y : ℝ} (hy : 0 ≤ y) :
    boundaryU y < (21997 / 20000 : ℝ) := by
  calc
    boundaryU y ≤ (yStar + 2) / 4 := boundaryU_le_max hy
    _ = boundaryU yStar := boundaryU_yStar.symm
    _ < (21997 / 20000 : ℝ) := boundaryU_yStar_tight_rational_enclosure.2

/-- The full nonnegative boundary profile is strictly below `11 / 10`. -/
lemma boundaryU_lt_eleven_div_ten {y : ℝ} (hy : 0 ≤ y) :
    boundaryU y < (11 / 10 : ℝ) := by
  linarith [boundaryU_lt_tight_upper hy]

/-- Non-strict form of the boundary `11 / 10` certificate. -/
lemma boundaryU_le_eleven_div_ten {y : ℝ} (hy : 0 ≤ y) :
    boundaryU y ≤ (11 / 10 : ℝ) :=
  (boundaryU_lt_eleven_div_ten hy).le

/-- Every nonnegative boundary value lies strictly below the tight rational
upper endpoint for `yStar / 2`. -/
lemma boundaryValue_lt_tight_upper {y : ℝ} (hy : 0 ≤ y) :
    boundaryValue y < (11997 / 10000 : ℝ) := by
  exact lt_of_le_of_lt (boundaryValue_le_yStar_half hy)
    yStar_half_tight_rational_enclosure.2

/-- The full nonnegative boundary profile has scalar value strictly below
`6 / 5`. -/
lemma boundaryValue_lt_six_div_five {y : ℝ} (hy : 0 ≤ y) :
    boundaryValue y < (6 / 5 : ℝ) := by
  exact lt_of_le_of_lt (boundaryValue_le_yStar_half hy) yStar_half_lt_six_div_five

/-- Non-strict form of the boundary `6 / 5` certificate. -/
lemma boundaryValue_le_six_div_five {y : ℝ} (hy : 0 ≤ y) :
    boundaryValue y ≤ (6 / 5 : ℝ) :=
  (boundaryValue_lt_six_div_five hy).le

/-- Any certified scalar upper cap bounds the supremum of the attained values. -/
theorem sSup_pairValueSet_le_of_upper {C : ℝ}
    (hcap : ∀ t w : ℝ, 0 < t → 0 < w → w ≤ 1 → pairValue t w ≤ C) :
    sSup PairValueSet ≤ C := by
  apply csSup_le
  · exact ⟨1, one_mem_pairValueSet⟩
  · rintro v ⟨t, w, ht, hw, hw1, rfl⟩
    exact hcap t w ht hw hw1

/-- The same generic supremum bound in the `twoCoeff` coordinates. -/
theorem sSup_twoCoeffValueSet_le_of_upper {C : ℝ}
    (hcap : ∀ t w : ℝ, 0 < t → 0 < w → w ≤ 1 → pairValue t w ≤ C) :
    sSup TwoCoeffValueSet ≤ C := by
  rw [← sSup_pairValueSet_eq_sSup_twoCoeffValueSet]
  exact sSup_pairValueSet_le_of_upper hcap

/-- A global exact-cap hypothesis upgrades the boundary sequence's lower bound
to the exact supremum in the `pairU` coordinates. -/
theorem sSup_pairValueSet_eq_yStar_half_of_upper
    (hcap : ∀ t w : ℝ, 0 < t → 0 < w → w ≤ 1 → pairValue t w ≤ yStar / 2) :
    sSup PairValueSet = yStar / 2 := by
  apply le_antisymm (sSup_pairValueSet_le_of_upper hcap)
  exact yStar_half_le_sSup_pairValueSet

/-- A global exact-cap hypothesis also gives the exact supremum in the
`twoCoeff` coordinates. -/
theorem sSup_twoCoeffValueSet_eq_yStar_half_of_upper
    (hcap : ∀ t w : ℝ, 0 < t → 0 < w → w ≤ 1 → pairValue t w ≤ yStar / 2) :
    sSup TwoCoeffValueSet = yStar / 2 := by
  rw [← sSup_pairValueSet_eq_sSup_twoCoeffValueSet]
  exact sSup_pairValueSet_eq_yStar_half_of_upper hcap

end SafeAgents.Rough.RootCertificates
