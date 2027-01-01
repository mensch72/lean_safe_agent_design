import Trial.Rules.RoughCapThreeBridge
import Trial.Rules.RoughExactCap
import Trial.Rules.RoughExactCollapse
import Trial.Rules.RoughCoordinateBridge

/-!
# Exponent dependence of the two-action sharp menu constant

The two-action coefficient sum at exponent `s` is the scalar `pairValue` at
`s - 1`.  This gives rational lower bounds at fixed exponents and a uniform
upper bound.  The boundary path then identifies the limit as the exponent tends
to infinity.
-/

namespace SafeAgents.Rough.Cap3.ExponentLimitM10

open scoped Real Topology
open Filter Finset
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.CoordinateBridge SafeAgents.Rough.ExactSupremum
open SafeAgents.Rough.Cap3.SharpBudget SafeAgents.Rough.Cap3.Bridge
open SafeAgents.Rough.MenuNormalize

/-- The ordered two-action input `(w, 1)`. -/
noncomputable def pairQ (w : ℝ) : Fin 2 → ℝ := fun i => if i = 0 then w else 1

lemma pairQ_pos {w : ℝ} (hw : 0 < w) (i : Fin 2) : 0 < pairQ w i := by
  fin_cases i <;> norm_num [pairQ, hw]

/-- On the ordered two-action menu, the finite-menu coefficient sum is exactly
the scalar two-coefficient value. -/
lemma sum_abs_menuCoeff_pairQ (s w : ℝ) :
    (∑ a : Fin 2, |menuCoeff (Finset.univ : Finset (Fin 2)) s (pairQ w) a|) =
      twoCoeffValue s w 1 := by
  simp [pairQ, twoCoeffValue, menuCoeff, menuDenWeight, menuNumWeight,
    twoCoeff, twoDenWeight, twoNumWeight, Fin.sum_univ_two, add_comm]

/-- Every ordered two-action scalar value at `t = s - 1` lower-bounds the sharp
constant at exponent `s`. -/
lemma pairValue_le_sharpMenuConstant_two {s w : ℝ} (hs : 1 < s)
    (hw : 0 < w) (hw1 : w ≤ 1) :
    pairValue (s - 1) w ≤ sharpMenuConstant 2 s := by
  apply le_sharpMenuConstant_of_lowerBound hs.le
  intro d hd
  have hle := coeffSum_le_of_menuMeanBound
    (Ar := Fin 2) (K := 2) (s := s) (t := (Finset.univ : Finset (Fin 2)))
    (by exact ⟨0, by simp⟩) (by simp) (q := pairQ w)
    (fun a _ => pairQ_pos hw a) (hd (Fin 2))
  have hle' : (∑ a : Fin 2,
      |menuCoeff (Finset.univ : Finset (Fin 2)) s (pairQ w) a|) ≤ d := by
    simpa using hle
  rw [sum_abs_menuCoeff_pairQ] at hle'
  have h := pairValue_eq_twoCoeffValue (t := s - 1) (w := w)
    (sub_pos.mpr hs) hw hw1
  rw [show s - 1 + 1 = s by ring] at h
  rwa [← h] at hle'

/-- The exact two-action cap is a uniform upper bound at every exponent `s ≥ 1`,
not only in the regime where `exactFactor` equals `yStar / 2`. -/
lemma sharpMenuConstant_two_le_yStar_half_all {s : ℝ} (hs : 1 ≤ s) :
    sharpMenuConstant 2 s ≤ yStar / 2 := by
  apply sharpMenuConstant_le_of_bound (by norm_num)
  intro Ar
  apply menuMeanBound_mono_factor (c := SafeAgents.Rough.ExactCollapse.exactFactor s)
    (d := yStar / 2) (min_le_right _ _)
  exact SafeAgents.Rough.ExactCollapse.exact_menuMeanBound Ar hs
    SafeAgents.Rough.ExactCap.exactCap

/-- A rational upper bound valid at every exponent, including `s = 2, 3, 4`. -/
lemma sharpMenuConstant_two_lt_six_div_five {s : ℝ} (hs : 1 ≤ s) :
    sharpMenuConstant 2 s < 6 / 5 := by
  apply (sharpMenuConstant_two_le_yStar_half_all hs).trans_lt
  linarith [yStar_lt_twelve_div_five]

/-- Exact rational scalar values used as fixed-exponent witnesses. -/
lemma pairValue_one_quarter : pairValue 1 (1 / 4) = 99 / 85 := by
  norm_num [pairValue, pairU, Real.rpow_neg, Real.rpow_natCast]

lemma pairValue_two_half : pairValue 2 (1 / 2) = 17 / 15 := by
  norm_num [pairValue, pairU, Real.rpow_neg, Real.rpow_natCast]

lemma pairValue_three_half : pairValue 3 (1 / 2) = 61 / 51 := by
  norm_num [pairValue, pairU, Real.rpow_neg, Real.rpow_natCast]

/-- Direct exact coefficient-sum certificates on the ordered two-action menu. -/
lemma witness_coeffSum_two :
    (∑ a : Fin 2, |menuCoeff (Finset.univ : Finset (Fin 2)) 2 (pairQ (1 / 4)) a|) =
      99 / 85 := by
  norm_num [pairQ, menuCoeff, menuDenWeight, menuNumWeight, Fin.sum_univ_two,
    Real.rpow_neg, Real.rpow_natCast]

lemma witness_coeffSum_three :
    (∑ a : Fin 2, |menuCoeff (Finset.univ : Finset (Fin 2)) 3 (pairQ (1 / 2)) a|) =
      17 / 15 := by
  norm_num [pairQ, menuCoeff, menuDenWeight, menuNumWeight, Fin.sum_univ_two,
    Real.rpow_neg, Real.rpow_natCast]

lemma witness_coeffSum_four :
    (∑ a : Fin 2, |menuCoeff (Finset.univ : Finset (Fin 2)) 4 (pairQ (1 / 2)) a|) =
      61 / 51 := by
  norm_num [pairQ, menuCoeff, menuDenWeight, menuNumWeight, Fin.sum_univ_two,
    Real.rpow_neg, Real.rpow_natCast]

/-- Explicit rational lower bound at exponent two. -/
lemma rational_witness_two_le_sharpMenuConstant :
    (99 / 85 : ℝ) ≤ sharpMenuConstant 2 2 := by
  have h := pairValue_le_sharpMenuConstant_two (s := 2) (w := 1 / 4)
    (by norm_num) (by norm_num) (by norm_num)
  norm_num [pairValue_one_quarter] at h
  exact h

/-- Explicit rational lower bound at exponent three. -/
lemma rational_witness_three_le_sharpMenuConstant :
    (17 / 15 : ℝ) ≤ sharpMenuConstant 2 3 := by
  have h := pairValue_le_sharpMenuConstant_two (s := 3) (w := 1 / 2)
    (by norm_num) (by norm_num) (by norm_num)
  norm_num [pairValue_two_half] at h
  exact h

/-- Explicit rational lower bound at exponent four. -/
lemma rational_witness_four_le_sharpMenuConstant :
    (61 / 51 : ℝ) ≤ sharpMenuConstant 2 4 := by
  have h := pairValue_le_sharpMenuConstant_two (s := 4) (w := 1 / 2)
    (by norm_num) (by norm_num) (by norm_num)
  norm_num [pairValue_three_half] at h
  exact h

/-- The real boundary path `w = 1 - yStar / t`. -/
noncomputable def boundaryW (t : ℝ) : ℝ := 1 - yStar / t

/-- The power occurring on the real boundary path. -/
noncomputable def boundaryA (t : ℝ) : ℝ := boundaryW t ^ t

lemma boundaryW_pos_of_three_le {t : ℝ} (ht : 3 ≤ t) : 0 < boundaryW t := by
  have ht0 : 0 < t := by linarith
  have hfrac : yStar / t < 1 := by
    rw [div_lt_one ht0]
    linarith [yStar_lt_twelve_div_five]
  dsimp [boundaryW]
  linarith

lemma boundaryW_le_one_of_pos {t : ℝ} (ht : 0 < t) : boundaryW t ≤ 1 := by
  have hy : 0 ≤ yStar := by linarith [two_lt_yStar]
  have hdiv : 0 ≤ yStar / t := div_nonneg hy ht.le
  dsimp [boundaryW]
  linarith

lemma mul_one_sub_boundaryW {t : ℝ} (ht : t ≠ 0) :
    t * (1 - boundaryW t) = yStar := by
  dsimp [boundaryW]
  field_simp [ht]
  ring

lemma tendsto_boundaryW : Tendsto boundaryW atTop (𝓝 1) := by
  have hdiv := (tendsto_id (x := (atTop : Filter ℝ))).const_div_atTop yStar
  have hconst : Tendsto (fun _ : ℝ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  have h := hconst.sub hdiv
  change Tendsto (fun t : ℝ => 1 - yStar / t) atTop (𝓝 1)
  simpa using h

lemma tendsto_boundaryA : Tendsto boundaryA atTop (𝓝 (Real.exp (-yStar))) := by
  have h := Real.tendsto_one_add_div_rpow_exp (-yStar)
  unfold boundaryA boundaryW
  convert h using 1
  ext t
  congr 2
  ring

/-- The real boundary path has the same limiting `pairU` value as the existing
natural-indexed boundary sequence. -/
lemma tendsto_pairU_boundary :
    Tendsto (fun t : ℝ => pairU t (boundaryW t)) atTop (𝓝 (boundaryU yStar)) := by
  have hconst (c : ℝ) : Tendsto (fun _ : ℝ => c) atTop (𝓝 c) := tendsto_const_nhds
  have hA := tendsto_boundaryA
  have hnum : Tendsto (fun t => 1 + boundaryA t * (1 + yStar)) atTop
      (𝓝 (1 + Real.exp (-yStar) * (1 + yStar))) :=
    (hconst 1).add (hA.mul_const (1 + yStar))
  have hden : Tendsto
      (fun t => (1 + boundaryA t) * (1 + boundaryW t * boundaryA t)) atTop
      (𝓝 ((1 + Real.exp (-yStar)) * (1 + 1 * Real.exp (-yStar)))) :=
    ((hconst 1).add hA).mul ((hconst 1).add (tendsto_boundaryW.mul hA))
  have hden0 : (1 + Real.exp (-yStar)) * (1 + 1 * Real.exp (-yStar)) ≠ 0 := by
    positivity
  have hdiv := hnum.div hden hden0
  have hlimit : (1 + Real.exp (-yStar) * (1 + yStar)) /
      ((1 + Real.exp (-yStar)) * (1 + 1 * Real.exp (-yStar))) = boundaryU yStar := by
    unfold boundaryU
    ring
  rw [hlimit] at hdiv
  apply hdiv.congr'
  filter_upwards [eventually_ge_atTop (3 : ℝ)] with t ht
  have hw : 0 < boundaryW t := boundaryW_pos_of_three_le ht
  have ht0 : t ≠ 0 := by linarith
  rw [RationalCap.pairU_eq_quotient hw, mul_one_sub_boundaryW ht0]
  rfl

/-- The scalar coefficient values on the real boundary path converge to the
exact two-action cap. -/
lemma tendsto_pairValue_boundary :
    Tendsto (fun t : ℝ => pairValue t (boundaryW t)) atTop (𝓝 (yStar / 2)) := by
  have hconst : Tendsto (fun _ : ℝ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  have hsub := hconst.sub tendsto_pairU_boundary
  have h := tendsto_pairU_boundary.abs.add hsub.abs
  rw [boundaryU_yStar] at h
  rw [abs_of_pos (show 0 < (yStar + 2) / 4 by linarith [two_lt_yStar]),
    abs_of_neg (show 1 - (yStar + 2) / 4 < 0 by linarith [two_lt_yStar])] at h
  unfold pairValue
  convert h using 1 <;> ring

/-- Along the shifted real exponent `t + 1`, the lower boundary values and the
uniform upper cap squeeze the sharp two-action constant. -/
lemma tendsto_sharpMenuConstant_two_add_one :
    Tendsto (fun t : ℝ => sharpMenuConstant 2 (t + 1)) atTop (𝓝 (yStar / 2)) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_pairValue_boundary tendsto_const_nhds
  · filter_upwards [eventually_ge_atTop (3 : ℝ)] with t ht
    have hs : 1 < t + 1 := by linarith
    have hw : 0 < boundaryW t := boundaryW_pos_of_three_le ht
    have hw1 : boundaryW t ≤ 1 := boundaryW_le_one_of_pos (by linarith)
    have h := pairValue_le_sharpMenuConstant_two (s := t + 1) (w := boundaryW t)
      hs hw hw1
    simpa using h
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact sharpMenuConstant_two_le_yStar_half_all (by linarith)

/-- **Exact exponent limit for two-action menus.**  The sharp constant tends to
`yStar / 2` as `s → ∞`; the boundary path supplies the matching lower bound. -/
lemma tendsto_sharpMenuConstant_two_atTop :
    Tendsto (sharpMenuConstant 2) atTop (𝓝 (yStar / 2)) := by
  have hshift : Tendsto (fun s : ℝ => s - 1) atTop atTop := by
    simpa [sub_eq_add_neg] using
      (tendsto_atTop_add_const_right atTop (-1)
        (tendsto_id (x := (atTop : Filter ℝ))))
  have h := tendsto_sharpMenuConstant_two_add_one.comp hshift
  convert h using 1
  ext s
  congr 2
  ring

end SafeAgents.Rough.Cap3.ExponentLimitM10
