import Trial.Rules.RoughCapFourFiveThreeSharp
import Trial.Rules.RoughCapFourFiveThreeWitness

/-!
# A sharpened symmetric six-entry exponent-three witness

The symmetric six-entry menu `(1, r, r, r, r, r)` has a rational
exponent-three absolute-coefficient sum.  At `r = 10 / 3` the value is

`10057 / 6583 ≈ 1.5277229227`,

and at the much closer rational `r = 174 / 49` it improves to

`379597425899 / 247608909589 ≈ 1.5330523709`.

The latter is within `2 * 10⁻⁹` of the symmetric maximum and is strictly
larger than both of the existing five-entry exponent-three witnesses.
Hence it is a lower bound for `sharpMenuConstant K 3` for every `K ≥ 6`.
As a corollary, any five-entry exponent-three upper cap below the improved
value (in particular, any cap below the old `10057 / 6583` symmetric value)
immediately yields the strict budget separation `sharpMenuConstant 5 3 <
sharpMenuConstant 6 3` with an explicit rational gap.
-/

namespace SafeAgents.Rough.Cap4.SixThreeWitness.M6

open scoped Real
open Finset
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.FiniteMenuCap
open SafeAgents.Rough.Cap3.SharpBudget

/-- The symmetric six-entry menu `(1, r, r, r, r, r)`. -/
noncomputable def sixQOf (r : ℝ) : Fin 6 → ℝ :=
  fun i => if i = 0 then 1 else r

lemma sixQOf_pos {r : ℝ} (hr : 0 < r) : ∀ i, 0 < sixQOf r i := by
  intro i
  fin_cases i <;> norm_num [sixQOf, hr]

/-- Numerator of the distinguished exponent-three coefficient on
`(1, r, r, r, r, r)`. -/
noncomputable def symNumSix (r : ℝ) : ℝ :=
  r ^ 5 + 15 * r ^ 3 - 10 * r ^ 2

/-- Common denominator of the exponent-three symmetric coefficients. -/
noncomputable def symDenSix (r : ℝ) : ℝ := (r ^ 2 + 5) * (r ^ 3 + 5)

/-- Distinguished exponent-three coefficient on `(1, r, r, r, r, r)`. -/
noncomputable def symFSix (r : ℝ) : ℝ := symNumSix r / symDenSix r

lemma symDenSix_pos {r : ℝ} (hr : 0 < r) : 0 < symDenSix r := by
  unfold symDenSix
  positivity

/-- Exact formula for the exponent-three coefficients of the symmetric
six-entry menu. -/
lemma menuCoeff_sixQOf_apply {r : ℝ} (hr : 0 < r) (a : Fin 6) :
    menuCoeff (Finset.univ : Finset (Fin 6)) 3 (sixQOf r) a =
      if a = 0 then symFSix r
      else (-2 * r ^ 3 + 3 * r ^ 2 + 5) / symDenSix r := by
  fin_cases a <;>
    norm_num [sixQOf, symFSix, symNumSix, symDenSix, menuCoeff, menuDenWeight,
      menuNumWeight, Fin.sum_univ_six, Real.rpow_neg, Real.rpow_natCast] <;>
    field_simp [hr.ne'] <;> ring

/-- On the sign regime where the distinguished coefficient is at least one,
the absolute coefficient sum is `2 * symFSix r - 1`. -/
lemma coeffSum_sixQOf {r : ℝ} (hr : 0 < r) (hpos : 1 ≤ symFSix r) :
    (∑ a : Fin 6, |menuCoeff (Finset.univ : Finset (Fin 6)) 3
      (sixQOf r) a|) =
      (2 * symNumSix r - symDenSix r) / symDenSix r := by
  have hD := symDenSix_pos hr
  have hDN : symDenSix r ≤ symNumSix r := by
    have hmul := mul_le_mul_of_nonneg_right hpos hD.le
    have hcalc : symFSix r * symDenSix r = symNumSix r := by
      unfold symFSix
      field_simp [hD.ne']
    simpa [hcalc] using hmul
  have hother : (-2 * r ^ 3 + 3 * r ^ 2 + 5) =
      (symDenSix r - symNumSix r) / 5 := by
    unfold symDenSix symNumSix
    ring
  have hnum_nonpos : -2 * r ^ 3 + 3 * r ^ 2 + 5 ≤ 0 := by
    rw [hother]
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by norm_num)
  have hcr_nonpos : (-2 * r ^ 3 + 3 * r ^ 2 + 5) / symDenSix r ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg hnum_nonpos hD.le
  have hc0_nonneg : 0 ≤ symFSix r := by
    unfold symFSix
    exact div_nonneg (by linarith) hD.le
  have h0 : menuCoeff (Finset.univ : Finset (Fin 6)) 3 (sixQOf r) 0 =
      symFSix r := by
    simpa using menuCoeff_sixQOf_apply hr 0
  have h1 : menuCoeff (Finset.univ : Finset (Fin 6)) 3 (sixQOf r) 1 =
      (-2 * r ^ 3 + 3 * r ^ 2 + 5) / symDenSix r := by
    simpa using menuCoeff_sixQOf_apply hr 1
  have h2 : menuCoeff (Finset.univ : Finset (Fin 6)) 3 (sixQOf r) 2 =
      (-2 * r ^ 3 + 3 * r ^ 2 + 5) / symDenSix r := by
    simpa using menuCoeff_sixQOf_apply hr 2
  have h3 : menuCoeff (Finset.univ : Finset (Fin 6)) 3 (sixQOf r) 3 =
      (-2 * r ^ 3 + 3 * r ^ 2 + 5) / symDenSix r := by
    simpa using menuCoeff_sixQOf_apply hr 3
  have h4 : menuCoeff (Finset.univ : Finset (Fin 6)) 3 (sixQOf r) 4 =
      (-2 * r ^ 3 + 3 * r ^ 2 + 5) / symDenSix r := by
    simpa using menuCoeff_sixQOf_apply hr 4
  have h5 : menuCoeff (Finset.univ : Finset (Fin 6)) 3 (sixQOf r) 5 =
      (-2 * r ^ 3 + 3 * r ^ 2 + 5) / symDenSix r := by
    simpa using menuCoeff_sixQOf_apply hr 5
  rw [Fin.sum_univ_six, h0, h1, h2, h3, h4, h5,
    abs_of_nonneg hc0_nonneg, abs_of_nonpos hcr_nonpos]
  unfold symFSix
  field_simp [hD.ne']
  unfold symNumSix symDenSix
  ring

/-- Every point in the six-entry sign regime gives a lower bound for the
universal sharp constant at every budget at least six. -/
theorem sixQOf_le_sharpMenuConstant {K : ℕ} (hK : 6 ≤ K)
    {r : ℝ} (hr : 0 < r) (hpos : 1 ≤ symFSix r) :
    (2 * symNumSix r - symDenSix r) / symDenSix r ≤
      sharpMenuConstant K 3 := by
  apply le_sharpMenuConstant_of_lowerBound (by norm_num : (1 : ℝ) ≤ 3)
  intro d hd
  have h6 : MenuMeanBound (Fin 6) 6 3 d :=
    SafeAgents.Rough.MenuNormalize.menuMeanBound_of_embedding (Fin.castLEEmb hK)
      (SafeAgents.Rough.MenuNormalize.menuMeanBound_mono_budget hK (hd (Fin K)))
  have hle := SafeAgents.Rough.Cap3.Bridge.coeffSum_le_of_menuMeanBound
    (t := (Finset.univ : Finset (Fin 6))) (by exact ⟨0, by simp⟩) (by simp)
    (q := sixQOf r) (fun a _ => sixQOf_pos hr a) h6
  rwa [coeffSum_sixQOf hr hpos] at hle

/-- Exact value at `r = 10 / 3`, the symmetric six-entry witness
`10057 / 6583 ≈ 1.5277229227`. -/
lemma coeffSum_sixQ_ten_thirds :
    (∑ a : Fin 6, |menuCoeff (Finset.univ : Finset (Fin 6)) 3
      (sixQOf (10 / 3)) a|) = (10057 / 6583 : ℝ) := by
  rw [coeffSum_sixQOf (by norm_num)
    (by norm_num [symFSix, symNumSix, symDenSix])]
  norm_num [symNumSix, symDenSix]

/-- Exact value at `r = 174 / 49`, the improved symmetric six-entry witness
`379597425899 / 247608909589 ≈ 1.5330523709`. -/
lemma coeffSum_sixQ_174_49 :
    (∑ a : Fin 6, |menuCoeff (Finset.univ : Finset (Fin 6)) 3
      (sixQOf (174 / 49)) a|) = (379597425899 / 247608909589 : ℝ) := by
  rw [coeffSum_sixQOf (by norm_num)
    (by norm_num [symFSix, symNumSix, symDenSix])]
  norm_num [symNumSix, symDenSix]

/-- The old symmetric six-entry value `10057 / 6583` is a lower bound for
`sharpMenuConstant K 3` for every `K ≥ 6`. -/
theorem sixWitnessTenThirds_le_sharpMenuConstant {K : ℕ} (hK : 6 ≤ K) :
    (10057 / 6583 : ℝ) ≤ sharpMenuConstant K 3 := by
  have h := sixQOf_le_sharpMenuConstant hK (r := (10 / 3 : ℝ))
    (by norm_num) (by norm_num [symFSix, symNumSix, symDenSix])
  have hv : (2 * symNumSix (10 / 3 : ℝ) - symDenSix (10 / 3 : ℝ)) /
      symDenSix (10 / 3 : ℝ) = (10057 / 6583 : ℝ) := by
    norm_num [symNumSix, symDenSix]
  rwa [hv] at h

/-- The improved symmetric six-entry value `379597425899 / 247608909589`
is a lower bound for `sharpMenuConstant K 3` for every `K ≥ 6`. -/
theorem sixWitness174_49_le_sharpMenuConstant {K : ℕ} (hK : 6 ≤ K) :
    (379597425899 / 247608909589 : ℝ) ≤ sharpMenuConstant K 3 := by
  have h := sixQOf_le_sharpMenuConstant hK (r := (174 / 49 : ℝ))
    (by norm_num) (by norm_num [symFSix, symNumSix, symDenSix])
  have hv : (2 * symNumSix (174 / 49 : ℝ) - symDenSix (174 / 49 : ℝ)) /
      symDenSix (174 / 49 : ℝ) = (379597425899 / 247608909589 : ℝ) := by
    norm_num [symNumSix, symDenSix]
  rwa [hv] at h

/-- Exact comparison of the old and improved symmetric six-entry values. -/
lemma oldSixValue_lt_improvedSixValue :
    (10057 / 6583 : ℝ) < 379597425899 / 247608909589 := by
  norm_num

/-- A clean midpoint separator between the two six-entry witnesses. -/
lemma oldSixValue_lt_153_100 :
    (10057 / 6583 : ℝ) < 153 / 100 := by
  norm_num

lemma sep153_100_lt_improvedSixValue :
    (153 / 100 : ℝ) < 379597425899 / 247608909589 := by
  norm_num

/-- The improved six-entry witness strictly dominates the refined five-entry
exponent-three witness `(1, 1352/401, ...)`. -/
lemma refinedFiveWitness_lt_oldSixValue :
    (621373400129631 / 421517125610081 : ℝ) < 10057 / 6583 := by
  norm_num

lemma fiveWitness27_8_lt_oldSixValue :
    (31553899 / 21405035 : ℝ) < 10057 / 6583 := by
  norm_num

lemma refinedFiveWitness_lt_improvedSixValue :
    (621373400129631 / 421517125610081 : ℝ) <
      379597425899 / 247608909589 := by
  norm_num

/-- The improved six-entry witness also strictly dominates the earlier
five-entry exponent-three witness `(1, 27/8, ...)`. -/
lemma fiveWitness27_8_lt_improvedSixValue :
    (31553899 / 21405035 : ℝ) < 379597425899 / 247608909589 := by
  norm_num

/-- The clean separator `153 / 100` is a lower bound at every budget
`K ≥ 6`. -/
theorem sep153_100_le_sharpMenuConstant_six {K : ℕ} (hK : 6 ≤ K) :
    (153 / 100 : ℝ) ≤ sharpMenuConstant K 3 :=
  sep153_100_lt_improvedSixValue.le.trans
    (sixWitness174_49_le_sharpMenuConstant hK)

/-- **Conditional five/six separation at exponent three.**  Any universal
five-entry exponent-three cap below the improved six-entry witness yields
strict separation. -/
theorem sharpMenuConstant_five_three_lt_six_of_universalCap {c : ℝ}
    (hcap : UniversalMenuBound 5 3 c)
    (hc : c < 379597425899 / 247608909589) :
    sharpMenuConstant 5 3 < sharpMenuConstant 6 3 :=
  ((sharpMenuConstant_le_of_bound (by norm_num : 0 < 5) hcap).trans_lt hc).trans_le
    (sixWitness174_49_le_sharpMenuConstant (by norm_num))

/-- Specialization of the conditional separation to a cap below the old
symmetric six-entry value `10057 / 6583`. -/
theorem sharpMenuConstant_five_three_lt_six_of_cap_lt_oldSix {c : ℝ}
    (hcap : UniversalMenuBound 5 3 c) (hc : c < 10057 / 6583) :
    sharpMenuConstant 5 3 < sharpMenuConstant 6 3 :=
  sharpMenuConstant_five_three_lt_six_of_universalCap hcap
    (hc.trans oldSixValue_lt_improvedSixValue)

/-- **Conditional five/six separation from a packaged `MenuMeanBound`.** -/
theorem sharpMenuConstant_five_three_lt_six_of_menuMeanBound {c : ℝ}
    (hbound : MenuMeanBound (Fin 5) 5 3 c)
    (hc : c < 379597425899 / 247608909589) :
    sharpMenuConstant 5 3 < sharpMenuConstant 6 3 := by
  have h5 : sharpMenuConstant 5 3 ≤ c :=
    (menuMeanBound_fin_iff_sharpMenuConstant_le (by norm_num : 0 < 5)
      (by norm_num : (1 : ℝ) ≤ 3)).1 hbound
  exact (h5.trans_lt hc).trans_le
    (sixWitness174_49_le_sharpMenuConstant (by norm_num))

/-- Specialization to a packaged five-entry cap below the old symmetric
six-entry value `10057 / 6583`. -/
theorem sharpMenuConstant_five_three_lt_six_of_menuMeanBound_lt_oldSix {c : ℝ}
    (hbound : MenuMeanBound (Fin 5) 5 3 c) (hc : c < 10057 / 6583) :
    sharpMenuConstant 5 3 < sharpMenuConstant 6 3 :=
  sharpMenuConstant_five_three_lt_six_of_menuMeanBound hbound
    (hc.trans oldSixValue_lt_improvedSixValue)

/-- The explicit rational gap between any five-entry cap and the improved
six-entry witness lower-bounds the true constant difference. -/
theorem separation_gap_le_sharpConstant_sub_of_cap {c : ℝ}
    (hcap : UniversalMenuBound 5 3 c)
    (_hc : c < 379597425899 / 247608909589) :
    (379597425899 / 247608909589 : ℝ) - c ≤
      sharpMenuConstant 6 3 - sharpMenuConstant 5 3 := by
  have h5 := sharpMenuConstant_le_of_bound (by norm_num : 0 < 5) hcap
  have h6 := sixWitness174_49_le_sharpMenuConstant (K := 6) (by norm_num)
  linarith

end SafeAgents.Rough.Cap4.SixThreeWitness.M6
