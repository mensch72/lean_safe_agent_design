import Trial.Rules.RoughRationalTwoAction

/-!
# Coordinate bridge for the two-action scalar quantities

The open two-action scalar supremum is stated in two equivalent coordinate systems:
`pairU t w` with `t > 0` and `0 < w ≤ 1`, and the pair of coefficients `twoCoeff s x y`
and `twoCoeff s y x` with `s ≥ 1` and `x, y > 0`.  This file records the exact algebraic
correspondence and proves that the two associated value sets, upper-bound statements and
supremum statements coincide.  Thus sharp scalar bounds can be transported in either
direction without redoing the order reduction.
-/

namespace SafeAgents.Rough.CoordinateBridge

open SafeAgents.Rough
open scoped Real

/-- The scalar value attached to `pairU`. -/
noncomputable def pairValue (t w : ℝ) : ℝ :=
  |pairU t w| + |1 - pairU t w|

/-- The scalar value attached to the ordered and swapped `twoCoeff` pair. -/
noncomputable def twoCoeffValue (s x y : ℝ) : ℝ :=
  |twoCoeff s x y| + |twoCoeff s y x|

/-- On ordered positive counts and `s > 1`, the two coefficients are exactly
`pairU (s - 1) (x / y)` and its complement. -/
lemma twoCoeff_pairU_ordered {s x y : ℝ} (hs : 1 < s) (hx : 0 < x) (hy : 0 < y)
    (hxy : x ≤ y) :
    twoCoeff s x y = pairU (s - 1) (x / y) ∧
      twoCoeff s y x = 1 - pairU (s - 1) (x / y) := by
  have hgrad : twoCoeff s x y = pairU (s - 1) (x / y) := by
    rw [m10_twoCoeff_eq_gradFst]
    exact gradFst_eq_pairU (s := s - 1) (by linarith) hx hy hxy
  have hsum := m10_twoCoeff_add_swap (s := s) hx hy
  constructor
  · exact hgrad
  · rw [hgrad] at hsum
    linarith

/-- Conversely, every `pairU` value with `t > 0` and `0 < w ≤ 1` is realized by
`twoCoeff (t + 1) w 1` and its swap. -/
lemma pairU_eq_twoCoeff {t w : ℝ} (ht : 0 < t) (hw : 0 < w) (hw1 : w ≤ 1) :
    pairU t w = twoCoeff (t + 1) w 1 ∧
      1 - pairU t w = twoCoeff (t + 1) 1 w := by
  have h := twoCoeff_pairU_ordered (s := t + 1) (x := w) (y := 1)
    (by linarith) hw zero_lt_one hw1
  have hsub : t + 1 - 1 = t := by ring
  have hdiv : w / 1 = w := by ring
  rw [hsub, hdiv] at h
  constructor
  · exact h.1.symm
  · exact h.2.symm

/-- The boundary value `w = 1` gives `pairU t 1 = 1 / 2`. -/
lemma pairU_one_eq_half (t : ℝ) : pairU t 1 = (1 / 2 : ℝ) := by
  unfold pairU
  rw [Real.one_rpow, Real.one_rpow]
  norm_num
  ring

/-- Hence the value `1` is attained in the `pairU` coordinate system. -/
lemma pairValue_one (t : ℝ) : pairValue t 1 = 1 := by
  unfold pairValue
  rw [pairU_one_eq_half]
  norm_num

/-- At the endpoint `s = 1`, both coefficients are nonnegative and sum to one. -/
lemma twoCoeff_one_value {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    twoCoeffValue 1 x y = 1 := by
  have hfirst : 0 ≤ twoCoeff 1 x y := by
    have hcoeff : twoCoeff 1 x y = twoDenWeight 1 x y := by
      unfold twoCoeff
      norm_num
    rw [hcoeff]
    unfold twoDenWeight
    positivity
  have hsecond : 0 ≤ twoCoeff 1 y x := by
    have hcoeff : twoCoeff 1 y x = twoDenWeight 1 y x := by
      unfold twoCoeff
      norm_num
    rw [hcoeff]
    unfold twoDenWeight
    positivity
  unfold twoCoeffValue
  rw [abs_of_nonneg hfirst, abs_of_nonneg hsecond]
  exact m10_twoCoeff_add_swap (s := 1) hx hy

/-- Translating a `pairU` point to the `twoCoeff` coordinates preserves the value. -/
lemma pairValue_eq_twoCoeffValue {t w : ℝ} (ht : 0 < t) (hw : 0 < w) (hw1 : w ≤ 1) :
    pairValue t w = twoCoeffValue (t + 1) w 1 := by
  obtain ⟨h₁, h₂⟩ := pairU_eq_twoCoeff ht hw hw1
  unfold pairValue twoCoeffValue
  rw [h₂, h₁]

/-- The set of values attained by `|pairU t w| + |1 - pairU t w|`. -/
def PairValueSet : Set ℝ :=
  {v | ∃ t w, 0 < t ∧ 0 < w ∧ w ≤ 1 ∧ v = pairValue t w}

/-- The set of values attained by `|twoCoeff s x y| + |twoCoeff s y x|`. -/
def TwoCoeffValueSet : Set ℝ :=
  {v | ∃ s x y, 1 ≤ s ∧ 0 < x ∧ 0 < y ∧ v = twoCoeffValue s x y}

lemma pairValueSet_subset_twoCoeffValueSet : PairValueSet ⊆ TwoCoeffValueSet := by
  rintro v ⟨t, w, ht, hw, hw1, rfl⟩
  exact ⟨t + 1, w, 1, by linarith, hw, zero_lt_one,
    pairValue_eq_twoCoeffValue ht hw hw1⟩

lemma twoCoeffValueSet_subset_pairValueSet : TwoCoeffValueSet ⊆ PairValueSet := by
  rintro v ⟨s, x, y, hs, hx, hy, rfl⟩
  by_cases hs1 : s = 1
  · subst s
    refine ⟨1, 1, zero_lt_one, zero_lt_one, le_rfl, ?_⟩
    rw [twoCoeff_one_value hx hy, pairValue_one]
  · have hs' : 1 < s := lt_of_le_of_ne hs (Ne.symm hs1)
    have ht : 0 < s - 1 := sub_pos.mpr hs'
    rcases le_total x y with hxy | hyx
    · obtain ⟨h₁, h₂⟩ := twoCoeff_pairU_ordered hs' hx hy hxy
      have hval : twoCoeffValue s x y = pairValue (s - 1) (x / y) := by
        unfold twoCoeffValue pairValue
        rw [h₁, h₂]
      exact ⟨s - 1, x / y, ht, div_pos hx hy, (div_le_one hy).2 hxy, hval⟩
    · obtain ⟨h₁, h₂⟩ := twoCoeff_pairU_ordered hs' hy hx hyx
      have hval : twoCoeffValue s x y = pairValue (s - 1) (y / x) := by
        unfold twoCoeffValue pairValue
        rw [add_comm, h₁, h₂]
      exact ⟨s - 1, y / x, ht, div_pos hy hx, (div_le_one hx).2 hyx, hval⟩

/-- The two coordinate systems attain exactly the same scalar values. -/
theorem pairValueSet_eq_twoCoeffValueSet :
    PairValueSet = TwoCoeffValueSet :=
  Set.Subset.antisymm pairValueSet_subset_twoCoeffValueSet
    twoCoeffValueSet_subset_pairValueSet

/-- A constant bounds the `pairU` scalar expression exactly when it bounds the
`twoCoeff` scalar expression. -/
theorem pairValue_upper_bound_iff_twoCoeffValue_upper_bound (C : ℝ) :
    (∀ t w, 0 < t → 0 < w → w ≤ 1 → pairValue t w ≤ C) ↔
      (∀ s x y, 1 ≤ s → 0 < x → 0 < y → twoCoeffValue s x y ≤ C) := by
  constructor
  · intro h s x y hs hx hy
    have hmem : twoCoeffValue s x y ∈ TwoCoeffValueSet :=
      ⟨s, x, y, hs, hx, hy, rfl⟩
    rw [← pairValueSet_eq_twoCoeffValueSet] at hmem
    obtain ⟨t, w, ht, hw, hw1, hv⟩ := hmem
    rw [hv]
    exact h t w ht hw hw1
  · intro h t w ht hw hw1
    have hmem : pairValue t w ∈ PairValueSet := ⟨t, w, ht, hw, hw1, rfl⟩
    rw [pairValueSet_eq_twoCoeffValueSet] at hmem
    obtain ⟨s, x, y, hs, hx, hy, hv⟩ := hmem
    rw [hv]
    exact h s x y hs hx hy

/-- A constant is the least upper bound in the `pairU` coordinates exactly when
it is the least upper bound in the `twoCoeff` coordinates. -/
theorem isLUB_pairValueSet_iff_isLUB_twoCoeffValueSet (C : ℝ) :
    IsLUB PairValueSet C ↔ IsLUB TwoCoeffValueSet C := by
  rw [pairValueSet_eq_twoCoeffValueSet]

/-- The two scalar suprema are equal. -/
theorem sSup_pairValueSet_eq_sSup_twoCoeffValueSet :
    sSup PairValueSet = sSup TwoCoeffValueSet := by
  rw [pairValueSet_eq_twoCoeffValueSet]

/-- Every scalar value is at least one, by the triangle inequality. -/
lemma one_le_pairValue (t w : ℝ) : 1 ≤ pairValue t w := by
  have h := abs_add_le (pairU t w) (1 - pairU t w)
  have hsum : pairU t w + (1 - pairU t w) = (1 : ℝ) := by ring
  rw [hsum, abs_one] at h
  exact h

lemma pairValue_eq_one_iff {t w : ℝ} (ht : 0 < t) (hw : 0 < w) (hw1 : w ≤ 1) :
    pairValue t w = 1 ↔ 0 ≤ pairU t w ∧ pairU t w ≤ 1 := by
  unfold pairValue
  constructor
  · intro h
    have hlo := pairU_lower ht hw hw1
    have htri : 1 ≤ |pairU t w| + |1 - pairU t w| := by
      have ha := abs_add_le (pairU t w) (1 - pairU t w)
      have hs : pairU t w + (1 - pairU t w) = (1 : ℝ) := by ring
      rw [hs, abs_one] at ha
      exact ha
    -- Equality in the triangle inequality for real numbers gives `u` and `1 - u`
    -- on the same side of zero.
    by_cases hu : 0 ≤ pairU t w
    · refine ⟨hu, ?_⟩
      by_contra hgt
      have hpos : 0 < pairU t w - 1 := sub_pos.mpr (not_le.mp hgt)
      rw [abs_of_nonneg hu, abs_of_neg (by linarith : 1 - pairU t w < 0)] at h
      linarith
    · have hneg : pairU t w < 0 := lt_of_not_ge hu
      rw [abs_of_neg hneg, abs_of_pos (by linarith : 0 < 1 - pairU t w)] at h
      linarith [hlo]
  · rintro ⟨h0, h1⟩
    rw [abs_of_nonneg h0, abs_of_nonneg (sub_nonneg.mpr h1)]
    ring

lemma one_mem_pairValueSet : (1 : ℝ) ∈ PairValueSet := by
  refine ⟨1, 1, zero_lt_one, zero_lt_one, le_rfl, ?_⟩
  exact (pairValue_one 1).symm

lemma pairValue_le_rational {t w : ℝ} (ht : 0 < t) (hw : 0 < w) (hw1 : w ≤ 1) :
    pairValue t w ≤ (39 / 25 : ℝ) :=
  RationalCap.abs_pairU_add_abs_one_sub_pairU_le_rational ht hw hw1

lemma twoCoeffValue_le_rational {s x y : ℝ} (hs : 1 ≤ s) (hx : 0 < x) (hy : 0 < y) :
    twoCoeffValue s x y ≤ (39 / 25 : ℝ) :=
  RationalCap.twoCoeff_bound_rational hs hx hy

lemma pairValue_le_dualScalar {t w : ℝ} (ht : 0 < t) (hw : 0 < w) (hw1 : w ≤ 1) :
    pairValue t w ≤ 1 + 2 * Real.exp (-1) :=
  DualScalar.dualScalar_abs_pairU_add_abs_one_sub_pairU ht hw hw1

lemma twoCoeffValue_le_dualScalar {s x y : ℝ} (hs : 1 ≤ s) (hx : 0 < x) (hy : 0 < y) :
    twoCoeffValue s x y ≤ 1 + 2 * Real.exp (-1) :=
  DualScalar.dualScalar_twoCoeff_bound hs hx hy

/-- The supremum of the two scalar value sets is at most `39/25`. -/
theorem sSup_pairValueSet_le_rational : sSup PairValueSet ≤ (39 / 25 : ℝ) := by
  apply csSup_le
  · exact ⟨1, one_mem_pairValueSet⟩
  · rintro v ⟨t, w, ht, hw, hw1, rfl⟩
    exact pairValue_le_rational ht hw hw1

/-- The supremum of the two scalar value sets is equal, and lies between `1` and `39/25`. -/
theorem sSup_twoCoeffValueSet_eq_sSup_pairValueSet_and_bounds :
    sSup TwoCoeffValueSet = sSup PairValueSet ∧
      1 ≤ sSup PairValueSet ∧ sSup PairValueSet ≤ (39 / 25 : ℝ) := by
  refine ⟨sSup_pairValueSet_eq_sSup_twoCoeffValueSet.symm, ?_, sSup_pairValueSet_le_rational⟩
  apply le_csSup
  · exact ⟨39 / 25, by
      rintro v ⟨t, w, ht, hw, hw1, rfl⟩
      exact pairValue_le_rational ht hw hw1⟩
  · exact one_mem_pairValueSet

end SafeAgents.Rough.CoordinateBridge
