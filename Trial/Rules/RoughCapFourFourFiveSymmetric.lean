import Trial.Rules.RoughCapFourFourFiveCap

/-!
# A symmetric four-action exponent-five witness

The symmetric menu `(1, r, r, r)` has exponent-five menu coefficients

* `symZero r = (r^9 + 15 r^5 - 12 r^4) / ((r^5 + 3)(r^4 + 3))` at the
  distinguished action `0`,
* `symOther r = (-4 r^5 + 5 r^4 + 3) / ((r^5 + 3)(r^4 + 3))` at the other
  three actions.

For `r ≥ 3/2` the distinguished coefficient is nonnegative and the other
three are nonpositive, so the absolute-coefficient sum is the rational
function

`(r^9 + 27 r^5 - 27 r^4 - 9) / ((r^5 + 3)(r^4 + 3))`.

Evaluated at the rational ratio `1887 / 1000 ≈ 1.887`, this gives the
positive rational lower bound `witnessValue` for `sharpMenuConstant 4 5`.
Together with the existing cap `71 / 50` from `RoughCapFourFourFiveCap` this
yields an exact rational bracket of width below `7 / 2000`.
-/

namespace SafeAgents.Rough.Cap4.FourFourFiveSymmetricM3

open scoped Real
open Finset
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.FiniteMenuCap
open SafeAgents.Rough.Cap3.SharpBudget
open SafeAgents.Rough.Cap3.Bridge

/-- The symmetric four-entry menu `(1, r, r, r)`. -/
noncomputable def symQ (r : ℝ) : Fin 4 → ℝ :=
  fun i => if i = 0 then 1 else r

lemma symQ_pos {r : ℝ} (hr : 0 < r) : ∀ i, 0 < symQ r i := by
  intro i
  fin_cases i <;> norm_num [symQ, hr]

/-- Common denominator of the exponent-five symmetric coefficients. -/
noncomputable def symDen (r : ℝ) : ℝ := (r ^ 5 + 3) * (r ^ 4 + 3)

/-- Distinguished exponent-five coefficient on the symmetric menu. -/
noncomputable def symZero (r : ℝ) : ℝ :=
  (r ^ 9 + 15 * r ^ 5 - 12 * r ^ 4) / symDen r

/-- Common value of the other three exponent-five coefficients. -/
noncomputable def symOther (r : ℝ) : ℝ :=
  (-4 * r ^ 5 + 5 * r ^ 4 + 3) / symDen r

/-- Absolute coefficient sum in the one-positive/three-negative sign regime. -/
noncomputable def symValue (r : ℝ) : ℝ :=
  (r ^ 9 + 27 * r ^ 5 - 27 * r ^ 4 - 9) / symDen r

lemma symDen_pos {r : ℝ} (hr : 0 < r) : 0 < symDen r := by
  unfold symDen
  positivity

/-- Exact formula for the exponent-five coefficients of `symQ r`. -/
lemma menuCoeff_symQ_apply {r : ℝ} (hr : 0 < r) (a : Fin 4) :
    menuCoeff (Finset.univ : Finset (Fin 4)) 5 (symQ r) a =
      if a = 0 then symZero r else symOther r := by
  fin_cases a <;>
    norm_num [symQ, symZero, symOther, symDen, menuCoeff, menuDenWeight,
      menuNumWeight, Fin.sum_univ_four, Real.rpow_neg, Real.rpow_natCast] <;>
    field_simp [hr.ne'] <;> ring

lemma symZero_nonneg {r : ℝ} (hr : (3 / 2 : ℝ) ≤ r) : 0 ≤ symZero r := by
  have hr0 : 0 < r := by linarith
  have hD := (symDen_pos hr0).le
  apply div_nonneg _ hD
  have h4 : (0 : ℝ) ≤ r ^ 4 := pow_nonneg hr0.le 4
  have h5 : (243 / 32 : ℝ) ≤ r ^ 5 := by
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 3 / 2) hr 5
    norm_num at h ⊢
    exact h
  have hlin : (0 : ℝ) ≤ r ^ 5 + 15 * r - 12 := by linarith
  have hid : r ^ 9 + 15 * r ^ 5 - 12 * r ^ 4 = r ^ 4 * (r ^ 5 + 15 * r - 12) := by
    ring
  rw [hid]
  exact mul_nonneg h4 hlin

lemma symOther_nonpos {r : ℝ} (hr : (3 / 2 : ℝ) ≤ r) : symOther r ≤ 0 := by
  have hr0 : 0 < r := by linarith
  have hD := (symDen_pos hr0).le
  apply div_nonpos_of_nonpos_of_nonneg _ hD
  have h4 : (81 / 16 : ℝ) ≤ r ^ 4 := by
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 3 / 2) hr 4
    norm_num at h ⊢
    exact h
  have hlin : (1 : ℝ) ≤ 4 * r - 5 := by linarith
  have hprod : (81 / 16 : ℝ) ≤ r ^ 4 * (4 * r - 5) := by
    have h := mul_le_mul h4 hlin (by norm_num : (0 : ℝ) ≤ 1) (by positivity : 0 ≤ r ^ 4)
    norm_num at h ⊢
    exact h
  have hid : -4 * r ^ 5 + 5 * r ^ 4 + 3 = 3 - r ^ 4 * (4 * r - 5) := by
    ring
  rw [hid]
  linarith

/-- In the sign regime `r ≥ 3/2` the absolute coefficient sum is `symValue r`. -/
lemma coeffSum_symQ_of_three_halves_le {r : ℝ} (hr : (3 / 2 : ℝ) ≤ r) :
    (∑ a : Fin 4, |menuCoeff (Finset.univ : Finset (Fin 4)) 5 (symQ r) a|) =
      symValue r := by
  have hr0 : 0 < r := by linarith
  have hD := symDen_pos hr0
  have h0 := menuCoeff_symQ_apply hr0 0
  have h1 := menuCoeff_symQ_apply hr0 1
  have h2 := menuCoeff_symQ_apply hr0 2
  have h3 := menuCoeff_symQ_apply hr0 3
  have hz := symZero_nonneg hr
  have ho := symOther_nonpos hr
  rw [Fin.sum_univ_four, h0, h1, h2, h3]
  norm_num only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceEq,
    ite_true, ite_false, reduceCtorEq]
  rw [abs_of_nonneg hz, abs_of_nonpos ho]
  unfold symValue symZero symOther
  field_simp [hD.ne']
  ring

/-- Every point in the symmetric sign regime gives a lower bound for the
sharp constant at every budget at least four. -/
theorem symQ_le_sharpMenuConstant {K : ℕ} (hK : 4 ≤ K) {r : ℝ}
    (hr : (3 / 2 : ℝ) ≤ r) :
    symValue r ≤ sharpMenuConstant K 5 := by
  apply le_sharpMenuConstant_of_lowerBound (by norm_num : (1 : ℝ) ≤ 5)
  intro d hd
  have h4 : MenuMeanBound (Fin 4) 4 5 d :=
    SafeAgents.Rough.MenuNormalize.menuMeanBound_of_embedding (Fin.castLEEmb hK)
      (SafeAgents.Rough.MenuNormalize.menuMeanBound_mono_budget hK (hd (Fin K)))
  have hle := coeffSum_le_of_menuMeanBound
    (t := (Finset.univ : Finset (Fin 4))) (by exact ⟨0, by simp⟩) (by simp)
    (q := symQ r) (fun a _ => symQ_pos (by linarith) a) h4
  rwa [coeffSum_symQ_of_three_halves_le hr] at hle

/-- Rational ratio near the symmetric exponent-five maximizer. -/
noncomputable def witnessR : ℝ := 1887 / 1000

/-- Exact absolute-coefficient sum at `witnessR`. -/
noncomputable def witnessValue : ℝ :=
  66444817211904072064391723303 / 46907293665085520064391723303

lemma witnessR_three_halves_le : (3 / 2 : ℝ) ≤ witnessR := by
  norm_num [witnessR]

lemma symValue_witnessR : symValue witnessR = witnessValue := by
  norm_num [symValue, symDen, witnessR, witnessValue]

/-- Exact rational absolute-coefficient-sum certificate at `witnessR`. -/
lemma coeffSum_witnessR :
    (∑ a : Fin 4, |menuCoeff (Finset.univ : Finset (Fin 4)) 5 (symQ witnessR) a|) =
      witnessValue := by
  rw [coeffSum_symQ_of_three_halves_le witnessR_three_halves_le]
  exact symValue_witnessR

/-- The symmetric witness is a positive rational lower bound for the
four-action exponent-five sharp constant. -/
theorem witnessValue_le_sharpMenuConstant {K : ℕ} (hK : 4 ≤ K) :
    witnessValue ≤ sharpMenuConstant K 5 := by
  have h := symQ_le_sharpMenuConstant hK witnessR_three_halves_le
  rwa [symValue_witnessR] at h

/-- The existing `71 / 50` cap, stated for the sharp constant itself. -/
lemma sharpMenuConstant_four_five_le_71_50 :
    sharpMenuConstant 4 5 ≤ (71 / 50 : ℝ) := by
  have h := SafeAgents.Rough.Cap4.FourFourFiveScalar.M10.sharpMenuConstant_four_five_le_absCap
  have habs : SafeAgents.Rough.Cap4.FourFourFiveScalar.M10.absCap = (71 / 50 : ℝ) := by
    norm_num [SafeAgents.Rough.Cap4.FourFourFiveScalar.M10.absCap]
  rwa [habs] at h

/-- Exact rational bracket for the four-action exponent-five sharp constant. -/
theorem sharpMenuConstant_four_five_bracket :
    witnessValue ≤ sharpMenuConstant 4 5 ∧ sharpMenuConstant 4 5 ≤ (71 / 50 : ℝ) :=
  ⟨witnessValue_le_sharpMenuConstant (by norm_num), sharpMenuConstant_four_five_le_71_50⟩

/-- Exact rational width of the bracket. -/
lemma bracket_width :
    (71 / 50 : ℝ) - witnessValue =
      8176989625868321352226189363 / 2345364683254276003219586165150 := by
  norm_num [witnessValue]

/-- The bracket has positive width below `7 / 2000`. -/
lemma bracket_width_lt :
    0 < (71 / 50 : ℝ) - witnessValue ∧
      (71 / 50 : ℝ) - witnessValue < 7 / 2000 := by
  constructor <;> norm_num [witnessValue]

/-- Clean rational form of the lower endpoint. -/
lemma witnessValue_pos : 0 < witnessValue := by
  norm_num [witnessValue]

end SafeAgents.Rough.Cap4.FourFourFiveSymmetricM3
