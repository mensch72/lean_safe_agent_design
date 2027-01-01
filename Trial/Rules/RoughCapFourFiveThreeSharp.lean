import Trial.Rules.RoughCapFourFiveWitness
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Sharpened five-entry exponent-three witness and symmetric family certificate

We improve the five-entry exponent-three lower witness from
`(1, 10/3, 10/3, 10/3, 10/3)` (value `6941 / 4709`) to
`(1, 1352/401, 1352/401, 1352/401, 1352/401)`, whose exact coefficient sum is

`621373400129631 / 421517125610081 ≈ 1.47413559824002`.

The same file records the exact one-variable symmetric-family formula and its
derivative/order certificate for `q = (1, r, r, r, r)` at exponent three.
-/

namespace SafeAgents.Rough.Cap4.FiveThreeWitness.M1352_401

open scoped Real Topology
open Finset Set
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.FiniteMenuCap
open SafeAgents.Rough.Cap3.SharpBudget

/-- The refined symmetric ratio `1352 / 401`. -/
noncomputable def witnessR : ℝ := 1352 / 401

/-- The refined five-entry exponent-three witness
`(1, 1352/401, 1352/401, 1352/401, 1352/401)`. -/
noncomputable def witnessQ : Fin 5 → ℝ :=
  fun i => if i = 0 then 1 else witnessR

lemma witnessR_pos : 0 < witnessR := by
  norm_num [witnessR]

lemma witnessQ_pos : ∀ i, 0 < witnessQ i := by
  intro i
  fin_cases i <;> norm_num [witnessQ, witnessR]

/-- The distinguished exponent-three coefficient is
`521445262869856 / 421517125610081`. -/
lemma menuCoeff_witnessQ_zero :
    menuCoeff (Finset.univ : Finset (Fin 5)) 3 witnessQ 0 =
      (521445262869856 / 421517125610081 : ℝ) := by
  norm_num [witnessQ, witnessR, menuCoeff, menuDenWeight, menuNumWeight,
    Fin.sum_univ_five, Real.rpow_neg, Real.rpow_natCast]

/-- Each of the other four exponent-three coefficients is
`-99928137259775 / 1686068502440324`. -/
lemma menuCoeff_witnessQ_one :
    menuCoeff (Finset.univ : Finset (Fin 5)) 3 witnessQ 1 =
      (-99928137259775 / 1686068502440324 : ℝ) := by
  norm_num [witnessQ, witnessR, menuCoeff, menuDenWeight, menuNumWeight,
    Fin.sum_univ_five, Real.rpow_neg, Real.rpow_natCast]

lemma menuCoeff_witnessQ_two :
    menuCoeff (Finset.univ : Finset (Fin 5)) 3 witnessQ 2 =
      (-99928137259775 / 1686068502440324 : ℝ) := by
  norm_num [witnessQ, witnessR, menuCoeff, menuDenWeight, menuNumWeight,
    Fin.sum_univ_five, Real.rpow_neg, Real.rpow_natCast]

lemma menuCoeff_witnessQ_three :
    menuCoeff (Finset.univ : Finset (Fin 5)) 3 witnessQ 3 =
      (-99928137259775 / 1686068502440324 : ℝ) := by
  norm_num [witnessQ, witnessR, menuCoeff, menuDenWeight, menuNumWeight,
    Fin.sum_univ_five, Real.rpow_neg, Real.rpow_natCast]

lemma menuCoeff_witnessQ_four :
    menuCoeff (Finset.univ : Finset (Fin 5)) 3 witnessQ 4 =
      (-99928137259775 / 1686068502440324 : ℝ) := by
  norm_num [witnessQ, witnessR, menuCoeff, menuDenWeight, menuNumWeight,
    Fin.sum_univ_five, Real.rpow_neg, Real.rpow_natCast]

/-- Exact rational absolute-coefficient-sum certificate for the refined
witness. -/
lemma coeffSum_witnessQ :
    (∑ a : Fin 5, |menuCoeff (Finset.univ : Finset (Fin 5)) 3 witnessQ a|) =
      (621373400129631 / 421517125610081 : ℝ) := by
  rw [Fin.sum_univ_five, menuCoeff_witnessQ_zero, menuCoeff_witnessQ_one,
    menuCoeff_witnessQ_two, menuCoeff_witnessQ_three,
    menuCoeff_witnessQ_four]
  norm_num

lemma improved27_8_lt_refined :
    (31553899 / 21405035 : ℝ) < 621373400129631 / 421517125610081 := by
  norm_num

lemma oldFiveWitness_lt_refined :
    (6941 / 4709 : ℝ) < 621373400129631 / 421517125610081 := by
  norm_num

/-- **Sharpened five-entry exponent-three lower bound.** -/
theorem witnessQ_coeffSum_le_sharpMenuConstant {K : ℕ} (hK : 5 ≤ K) :
    (621373400129631 / 421517125610081 : ℝ) ≤ sharpMenuConstant K 3 := by
  apply le_sharpMenuConstant_of_lowerBound (by norm_num : (1 : ℝ) ≤ 3)
  intro d hd
  have h5 : MenuMeanBound (Fin 5) 5 3 d :=
    SafeAgents.Rough.MenuNormalize.menuMeanBound_of_embedding (Fin.castLEEmb hK)
      (SafeAgents.Rough.MenuNormalize.menuMeanBound_mono_budget hK (hd (Fin K)))
  have hle := SafeAgents.Rough.Cap3.Bridge.coeffSum_le_of_menuMeanBound
    (t := (Finset.univ : Finset (Fin 5))) (by exact ⟨0, by simp⟩) (by simp)
    (q := witnessQ) (fun a _ => witnessQ_pos a) h5
  rwa [coeffSum_witnessQ] at hle

/-- Strict separation from the old `6941 / 4709` witness bound. -/
theorem oldFiveWitness_lt_sharpMenuConstant {K : ℕ} (hK : 5 ≤ K) :
    (6941 / 4709 : ℝ) < sharpMenuConstant K 3 :=
  oldFiveWitness_lt_refined.trans_le (witnessQ_coeffSum_le_sharpMenuConstant hK)

/-- The simple rational separator `199 / 135` remains a strict lower bound. -/
theorem sep199_135_lt_sharpMenuConstant {K : ℕ} (hK : 5 ≤ K) :
    (199 / 135 : ℝ) < sharpMenuConstant K 3 := by
  have h : (199 / 135 : ℝ) < 621373400129631 / 421517125610081 := by norm_num
  exact h.trans_le (witnessQ_coeffSum_le_sharpMenuConstant hK)

end SafeAgents.Rough.Cap4.FiveThreeWitness.M1352_401

namespace SafeAgents.Rough.Cap4.FiveThreeWitness.SymmetricFamily

open scoped Real Topology
open Finset Set
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.FiniteMenuCap

/-- The symmetric five-entry family `(1, r, r, r, r)`. -/
noncomputable def witnessQOf (r : ℝ) : Fin 5 → ℝ :=
  fun i => if i = 0 then 1 else r

/-- Numerator of the distinguished coefficient on the symmetric family. -/
noncomputable def symNum (r : ℝ) : ℝ := r ^ 5 + 12 * r ^ 3 - 8 * r ^ 2

/-- Common denominator of the exponent-three symmetric coefficients. -/
noncomputable def symDen (r : ℝ) : ℝ := (r ^ 3 + 4) * (r ^ 2 + 4)

/-- Distinguished exponent-three coefficient on `(1, r, r, r, r)`. -/
noncomputable def symF (r : ℝ) : ℝ := symNum r / symDen r

/-- Critical polynomial for the symmetric family. -/
noncomputable def symCrit (r : ℝ) : ℝ :=
  4 * r ^ 6 - 9 * r ^ 5 - 40 * r ^ 3 - 144 * r + 64

lemma symDen_pos {r : ℝ} (hr : 0 < r) : 0 < symDen r := by
  unfold symDen
  positivity

lemma menuCoeff_witnessQOf_apply {r : ℝ} (hr : 0 < r) (a : Fin 5) :
    menuCoeff (Finset.univ : Finset (Fin 5)) 3 (witnessQOf r) a =
      if a = 0 then symF r
      else (-2 * r ^ 3 + 3 * r ^ 2 + 4) / symDen r := by
  fin_cases a <;>
    norm_num [witnessQOf, symF, symNum, symDen, menuCoeff, menuDenWeight,
      menuNumWeight, Fin.sum_univ_five, Real.rpow_neg, Real.rpow_natCast] <;>
    field_simp [hr.ne'] <;> ring

/-- On the sign regime where the distinguished coefficient is at least one,
the absolute coefficient sum equals `2 * symF r - 1`. -/
lemma coeffSum_witnessQOf {r : ℝ} (hr : 0 < r) (hpos : 1 ≤ symF r) :
    (∑ a : Fin 5, |menuCoeff (Finset.univ : Finset (Fin 5)) 3 (witnessQOf r) a|) =
      (2 * symNum r - symDen r) / symDen r := by
  have hD := symDen_pos hr
  have hDN : symDen r ≤ symNum r := by
    have hmul := mul_le_mul_of_nonneg_right hpos hD.le
    have hcalc : symF r * symDen r = symNum r := by
      unfold symF
      field_simp [hD.ne']
    simpa [hcalc] using hmul
  have hother : (-2 * r ^ 3 + 3 * r ^ 2 + 4) =
      (symDen r - symNum r) / 4 := by
    unfold symDen symNum
    ring
  have hnum_nonpos : -2 * r ^ 3 + 3 * r ^ 2 + 4 ≤ 0 := by
    rw [hother]
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by norm_num)
  have hcr_nonpos : (-2 * r ^ 3 + 3 * r ^ 2 + 4) / symDen r ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg hnum_nonpos hD.le
  have hc0_nonneg : 0 ≤ symF r := by
    unfold symF
    exact div_nonneg (by linarith) hD.le
  have h0 : menuCoeff (Finset.univ : Finset (Fin 5)) 3 (witnessQOf r) 0 =
      symF r := by
    simpa using menuCoeff_witnessQOf_apply hr 0
  have h1 : menuCoeff (Finset.univ : Finset (Fin 5)) 3 (witnessQOf r) 1 =
      (-2 * r ^ 3 + 3 * r ^ 2 + 4) / symDen r := by
    simpa using menuCoeff_witnessQOf_apply hr 1
  have h2 : menuCoeff (Finset.univ : Finset (Fin 5)) 3 (witnessQOf r) 2 =
      (-2 * r ^ 3 + 3 * r ^ 2 + 4) / symDen r := by
    simpa using menuCoeff_witnessQOf_apply hr 2
  have h3 : menuCoeff (Finset.univ : Finset (Fin 5)) 3 (witnessQOf r) 3 =
      (-2 * r ^ 3 + 3 * r ^ 2 + 4) / symDen r := by
    simpa using menuCoeff_witnessQOf_apply hr 3
  have h4 : menuCoeff (Finset.univ : Finset (Fin 5)) 3 (witnessQOf r) 4 =
      (-2 * r ^ 3 + 3 * r ^ 2 + 4) / symDen r := by
    simpa using menuCoeff_witnessQOf_apply hr 4
  rw [Fin.sum_univ_five, h0, h1, h2, h3, h4,
    abs_of_nonneg hc0_nonneg, abs_of_nonpos hcr_nonpos]
  unfold symF
  field_simp [hD.ne']
  unfold symNum symDen
  ring


end SafeAgents.Rough.Cap4.FiveThreeWitness.SymmetricFamily
