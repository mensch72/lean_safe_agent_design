import Trial.Rules.RoughCapFourFourSixCap

/-!
# A symmetric four-action exponent-six witness

For the menu `(1, r, r, r)`, the distinguished exponent-six coefficient is
`(r^11 + 18*r^6 - 15*r^5) / ((r^6 + 3) * (r^5 + 3))`, and each of the other
three coefficients is `(-5*r^6 + 6*r^5 + 3) / ((r^6 + 3) * (r^5 + 3))`.
For `r ≥ 3/2` the first is nonnegative and the others are nonpositive.  The
absolute-coefficient sum is therefore
`(r^11 + 33*r^6 - 33*r^5 - 9) / ((r^6 + 3) * (r^5 + 3))`.

A rational evaluation near the symmetric maximizer gives a positive lower
bound for `sharpMenuConstant 4 6`; together with the existing `77/50` cap it
gives an exact rational bracket.
-/

namespace SafeAgents.Rough.Cap4.FourFourSixSymmetric.M10

open scoped Real
open Finset
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.FiniteMenuCap
open SafeAgents.Rough.Cap3.SharpBudget
open SafeAgents.Rough.Cap3.Bridge

set_option maxHeartbeats 4000000

/-- The symmetric four-entry menu `(1, r, r, r)`. -/
noncomputable def symQ (r : ℝ) : Fin 4 → ℝ :=
  fun i => if i = 0 then 1 else r

lemma symQ_pos {r : ℝ} (hr : 0 < r) : ∀ i, 0 < symQ r i := by
  intro i
  fin_cases i <;> norm_num [symQ, hr]

/-- Common denominator of the exponent-six symmetric coefficients. -/
noncomputable def symDen (r : ℝ) : ℝ := (r ^ 6 + 3) * (r ^ 5 + 3)

/-- Distinguished exponent-six coefficient on the symmetric menu. -/
noncomputable def symZero (r : ℝ) : ℝ :=
  (r ^ 11 + 18 * r ^ 6 - 15 * r ^ 5) / symDen r

/-- Common value of the other three exponent-six coefficients. -/
noncomputable def symOther (r : ℝ) : ℝ :=
  (-5 * r ^ 6 + 6 * r ^ 5 + 3) / symDen r

/-- Absolute coefficient sum in the one-positive/three-negative sign regime. -/
noncomputable def symValue (r : ℝ) : ℝ :=
  (r ^ 11 + 33 * r ^ 6 - 33 * r ^ 5 - 9) / symDen r

lemma symDen_pos {r : ℝ} (hr : 0 < r) : 0 < symDen r := by
  unfold symDen
  positivity

/-- Exact formula for the exponent-six coefficients of `symQ r`. -/
lemma menuCoeff_symQ_apply {r : ℝ} (hr : 0 < r) (a : Fin 4) :
    menuCoeff (Finset.univ : Finset (Fin 4)) 6 (symQ r) a =
      if a = 0 then symZero r else symOther r := by
  fin_cases a <;>
    norm_num [symQ, symZero, symOther, symDen, menuCoeff, menuDenWeight,
      menuNumWeight, Fin.sum_univ_four, Real.rpow_neg, Real.rpow_natCast] <;>
    field_simp [hr.ne'] <;> ring

lemma symZero_nonneg {r : ℝ} (hr : (3 / 2 : ℝ) ≤ r) : 0 ≤ symZero r := by
  have hr0 : 0 < r := by linarith
  have hD := (symDen_pos hr0).le
  apply div_nonneg _ hD
  have h5 : (0 : ℝ) ≤ r ^ 5 := pow_nonneg hr0.le 5
  have h6 : (729 / 64 : ℝ) ≤ r ^ 6 := by
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 3 / 2) hr 6
    norm_num at h ⊢
    exact h
  have hlin : (0 : ℝ) ≤ r ^ 6 + 18 * r - 15 := by linarith
  have hid : r ^ 11 + 18 * r ^ 6 - 15 * r ^ 5 =
      r ^ 5 * (r ^ 6 + 18 * r - 15) := by ring
  rw [hid]
  exact mul_nonneg h5 hlin

lemma symOther_nonpos {r : ℝ} (hr : (3 / 2 : ℝ) ≤ r) : symOther r ≤ 0 := by
  have hr0 : 0 < r := by linarith
  have hD := (symDen_pos hr0).le
  apply div_nonpos_of_nonpos_of_nonneg _ hD
  have h5 : (243 / 32 : ℝ) ≤ r ^ 5 := by
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 3 / 2) hr 5
    norm_num at h ⊢
    exact h
  have hlin : (3 / 2 : ℝ) ≤ 5 * r - 6 := by linarith
  have hprod : (729 / 64 : ℝ) ≤ r ^ 5 * (5 * r - 6) := by
    have h := mul_le_mul h5 hlin (by norm_num : (0 : ℝ) ≤ 3 / 2)
      (by positivity : (0 : ℝ) ≤ r ^ 5)
    norm_num at h ⊢
    exact h
  have hid : -5 * r ^ 6 + 6 * r ^ 5 + 3 = 3 - r ^ 5 * (5 * r - 6) := by
    ring
  rw [hid]
  linarith

/-- In the sign regime `r ≥ 3/2` the absolute coefficient sum is `symValue r`. -/
lemma coeffSum_symQ_of_three_halves_le {r : ℝ} (hr : (3 / 2 : ℝ) ≤ r) :
    (∑ a : Fin 4, |menuCoeff (Finset.univ : Finset (Fin 4)) 6 (symQ r) a|) =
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
    symValue r ≤ sharpMenuConstant K 6 := by
  apply le_sharpMenuConstant_of_lowerBound (by norm_num : (1 : ℝ) ≤ 6)
  intro d hd
  have h4 : MenuMeanBound (Fin 4) 4 6 d :=
    SafeAgents.Rough.MenuNormalize.menuMeanBound_of_embedding (Fin.castLEEmb hK)
      (SafeAgents.Rough.MenuNormalize.menuMeanBound_mono_budget hK (hd (Fin K)))
  have hle := coeffSum_le_of_menuMeanBound
    (t := (Finset.univ : Finset (Fin 4))) (by exact ⟨0, by simp⟩) (by simp)
    (q := symQ r) (fun a _ => symQ_pos (by linarith) a) h4
  rwa [coeffSum_symQ_of_three_halves_le hr] at hle

/-- Rational ratio near the symmetric exponent-six maximizer. -/
noncomputable def witnessR : ℝ := 419961451 / 250000000

/-- Exact absolute-coefficient sum at `witnessR`. -/
noncomputable def witnessValue : ℝ :=
  141068986612643040711592106370696310770305063201747424042081607014552377620393820780572565838451 /
  99450219405039882027738285971048048051504172257718097870206607014552377620393820780572565838451

lemma witnessR_three_halves_le : (3 / 2 : ℝ) ≤ witnessR := by
  norm_num [witnessR]

lemma symValue_witnessR : symValue witnessR = witnessValue := by
  norm_num [symValue, symDen, witnessR, witnessValue]

/-- Exact rational absolute-coefficient-sum certificate at `witnessR`. -/
lemma coeffSum_witnessR :
    (∑ a : Fin 4, |menuCoeff (Finset.univ : Finset (Fin 4)) 6 (symQ witnessR) a|) =
      witnessValue := by
  rw [coeffSum_symQ_of_three_halves_le witnessR_three_halves_le]
  exact symValue_witnessR

/-- The symmetric witness is a positive rational lower bound for the
four-action exponent-six sharp constant. -/
theorem witnessValue_le_sharpMenuConstant {K : ℕ} (hK : 4 ≤ K) :
    witnessValue ≤ sharpMenuConstant K 6 := by
  have h := symQ_le_sharpMenuConstant hK witnessR_three_halves_le
  rwa [symValue_witnessR] at h

lemma witnessValue_pos : 0 < witnessValue := by
  norm_num [witnessValue]

/-- Exact rational bracket against the existing `77/50` cap. -/
theorem sharpMenuConstant_four_six_symmetric_bracket :
    witnessValue ≤ sharpMenuConstant 4 6 ∧
      sharpMenuConstant 4 6 ≤ (77 / 50 : ℝ) := by
  constructor
  · exact witnessValue_le_sharpMenuConstant (by norm_num)
  · exact SafeAgents.Rough.Cap4.FourFourSixCap.M7.sharpMenuConstant_four_six_le_77_50

/-- Exact width of the symmetric-witness bracket. -/
lemma symmetric_bracket_width :
    (77 / 50 : ℝ) - witnessValue =
      604217563555918880556242701235884161450568103756922333901828389392914195750633161075459277638177 /
      4972510970251994101386914298552402402575208612885904893510330350727618881019691039028628291922550 := by
  norm_num [witnessValue]

/-- The bracket has positive width below `0.1215116`. -/
lemma symmetric_bracket_width_lt :
    0 < (77 / 50 : ℝ) - witnessValue ∧
      (77 / 50 : ℝ) - witnessValue < 1215116 / 10000000 := by
  constructor <;> norm_num [witnessValue]

end SafeAgents.Rough.Cap4.FourFourSixSymmetric.M10
