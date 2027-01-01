import Trial.Rules.RoughCapFourTwoCap
import Trial.Rules.RoughCapFourSymmetricMaxTwo

/-!
# A sharper four-entry exponent-two cap

The previous cap used the positive-coefficient bound `118471 / 100000`, which
yields the sign-case cap `68471 / 50000 = 1.36942`.  The one-variable function
`6 / (3 + X^2) - 1 / (1 + X)` has maximum approximately `1.1847094873`, so
the positive bound can be lowered to `94776759 / 80000000 = 1.1847094875`.
The same sign-case argument then gives the absolute-coefficient cap
`54776759 / 40000000 = 1.369418975`, strictly below `68471 / 50000` by
`41 / 40000000` and above the best known symmetric witness by about
`3.6 * 10^-10`.
-/

namespace SafeAgents.Rough.Cap4.TwoCapTighter

open scoped Real
open Finset Set
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.FiniteMenuCap
open SafeAgents.Rough.Cap3.SharpBudget
open SafeAgents.Rough.Cap3.Bridge
open SafeAgents.Rough.Cap3.NegativeBoundM9
open SafeAgents.Rough.Cap4.TwoCap.M7Exact
open SafeAgents.Rough.Cap4.Symmetric
open SafeAgents.Rough.Cap4.SymmetricMax.M7

/-- An exact square-plus-nonnegative-linear certificate for the sharpened
one-variable positive-coefficient bound `94776759 / 80000000`. -/
lemma normalized_le_94776759_80000000 {X : ℝ} (hX : 0 ≤ X) :
    6 / (3 + X ^ 2) - 1 / (1 + X) ≤ 94776759 / 80000000 := by
  have hXden : 0 < 1 + X := by linarith
  have hXsqden : 0 < 3 + X ^ 2 := by positivity
  have hden : 0 < (1 + X) * (3 + X ^ 2) := mul_pos hXden hXsqden
  have hg : 6 / (3 + X ^ 2) - 1 / (1 + X) =
      (-X ^ 2 + 6 * X + 3) / ((1 + X) * (3 + X ^ 2)) := by
    field_simp [hXden.ne', hXsqden.ne']
    ring
  rw [hg, div_le_iff₀ hden]
  have hfac : 0 ≤ 94776759 / 80000000 * X + 1851698427199 / 583280000000 := by
    have h := mul_nonneg (by norm_num : (0 : ℝ) ≤ 94776759 / 80000000) hX
    linarith
  have hprod : 0 ≤ (94776759 / 80000000 * X + 1851698427199 / 583280000000) *
      (X - 27415 / 65619) ^ 2 :=
    mul_nonneg hfac (sq_nonneg _)
  have hlin : 0 ≤ (2372741 / 4784281290000000 : ℝ) * X +
      95647801247 / 156969876984255000000 := by
    have h := mul_nonneg (by norm_num : (0 : ℝ) ≤ 2372741 / 4784281290000000) hX
    linarith
  have hid : 94776759 / 80000000 * ((1 + X) * (3 + X ^ 2)) - (-X ^ 2 + 6 * X + 3) =
      (94776759 / 80000000 * X + 1851698427199 / 583280000000) * (X - 27415 / 65619) ^ 2 +
        (2372741 / 4784281290000000 : ℝ) * X +
          95647801247 / 156969876984255000000 := by
    ring
  nlinarith

/-- Cauchy's inequality in the form needed for the normalized coefficient. -/
lemma normalized_le_94776759_80000000_of_sq_sum_le {X Y : ℝ} (hX : 0 ≤ X)
    (hXY : X ^ 2 ≤ 3 * Y) :
    2 / (1 + Y) - 1 / (1 + X) ≤ 94776759 / 80000000 := by
  have hY : 0 ≤ Y := by nlinarith [sq_nonneg X]
  have hYden : 0 < 1 + Y := by linarith
  have hXsqden : 0 < 3 + X ^ 2 := by positivity
  have hcompare : 2 / (1 + Y) ≤ 6 / (3 + X ^ 2) := by
    apply (div_le_div_iff₀ hYden hXsqden).2
    nlinarith
  exact (sub_le_sub_right hcompare (1 / (1 + X))).trans
    (normalized_le_94776759_80000000 hX)

variable {A : Type} [DecidableEq A]

/-- Every exponent-two coefficient on a menu of cardinality at most four is
at most `94776759 / 80000000`. -/
lemma menuCoeff_two_le_94776759_80000000 {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 4) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a : A}
    (ha : a ∈ t) : menuCoeff t 2 q a ≤ 94776759 / 80000000 := by
  classical
  let X : ℝ := ∑ b ∈ t.erase a, q a / q b
  let Y : ℝ := ∑ b ∈ t.erase a, (q a / q b) ^ 2
  have hX : 0 ≤ X := by
    dsimp [X]
    exact sum_nonneg fun b hb =>
      (div_pos (hq a ha) (hq b (mem_erase.1 hb).2)).le
  have hY : 0 ≤ Y := by
    dsimp [Y]
    exact sum_nonneg fun b _ => sq_nonneg _
  have hcheb : X ^ 2 ≤ ((t.erase a).card : ℝ) * Y := by
    dsimp [X, Y]
    exact sq_sum_le_card_mul_sum_sq
  have hcardErase : (t.erase a).card ≤ 3 := by
    rw [Finset.card_erase_of_mem ha]
    omega
  have hcardEraseR : ((t.erase a).card : ℝ) ≤ 3 := by exact_mod_cast hcardErase
  have hXY : X ^ 2 ≤ 3 * Y :=
    hcheb.trans (mul_le_mul_of_nonneg_right hcardEraseR hY)
  have hneg := neg_menuCoeff_two_eq_sub ht hq ha
  have hcoeff : menuCoeff t 2 q a = 2 / (1 + Y) - 1 / (1 + X) := by
    dsimp [X, Y]
    linarith
  rw [hcoeff]
  exact normalized_le_94776759_80000000_of_sq_sum_le hX hXY

/-- The sharper exact four-entry exponent-two coefficient cap. -/
lemma sum_abs_menuCoeff_two_le_54776759_40000000 {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 4) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) :
    (∑ a ∈ t, |menuCoeff t 2 q a|) ≤ 54776759 / 40000000 := by
  have h := sum_abs_le_two_mul_sub_one_of_card_le_four
    (fun a => menuCoeff t 2 q a) ht hcard (sum_menuCoeff ht hq)
    (by norm_num : (0 : ℝ) ≤ 4499 / 50000)
    (fun a ha => menuCoeff_two_le_94776759_80000000 ht hcard hq ha)
    (fun a ha => neg_menuCoeff_two_le_cap4 ht hq ha)
    (by norm_num : 1 + 4 * (4499 / 50000 : ℝ) ≤ 2 * (94776759 / 80000000) - 1)
  norm_num at h ⊢
  exact h

/-- The sharper cap packaged as a finite menu-mean bound. -/
lemma menuMeanBound_fin_four_two_54776759_40000000 :
    MenuMeanBound (Fin 4) 4 2 (54776759 / 40000000) := by
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_two_le_54776759_40000000 ht hcard hq

/-- The sharper coefficient cap uniformly over all action types. -/
lemma universalMenuBound_four_two_54776759_40000000 :
    UniversalMenuBound 4 2 (54776759 / 40000000) := by
  classical
  intro Ar
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_two_le_54776759_40000000 ht hcard hq

/-- The sharp budget-four exponent-two constant is at most `54776759 / 40000000`. -/
lemma sharpMenuConstant_four_two_le_54776759_40000000 :
    sharpMenuConstant 4 2 ≤ 54776759 / 40000000 :=
  sharpMenuConstant_le_of_bound (by norm_num) universalMenuBound_four_two_54776759_40000000

/-- Exact arithmetic certificates for the improvement, the remaining gap above
the symmetric witness, and the improved symmetric-maximum upper bound. -/
lemma cap_54776759_40000000_certificates :
    (68471 / 50000 : ℝ) - 54776759 / 40000000 = 41 / 40000000 ∧
      (54776759 / 40000000 : ℝ) < 68471 / 50000 ∧
      (10639 / 7769 : ℝ) < 54776759 / 40000000 ∧
      (760671304293288179591 / 555470106944322179591 : ℝ) <
        54776759 / 40000000 ∧
      (54776759 / 40000000 : ℝ) < 91645247558161 / 66922723558161 ∧
      (1 + 4 * (4499 / 50000 : ℝ)) < 54776759 / 40000000 := by
  norm_num

/-- The exact gap between the new cap and the best symmetric witness value. -/
lemma cap_54776759_40000000_gap_above_symmetric :
    (54776759 / 40000000 : ℝ) -
        760671304293288179591 / 555470106944322179591 =
      8061835266170925569 / 22218804277772887183640000000 := by
  norm_num

/-- A tight exact rational bracket against the symmetric four-entry witness. -/
lemma sharpMenuConstant_four_two_bracket_54776759_40000000 :
    (760671304293288179591 / 555470106944322179591 : ℝ) ≤
        sharpMenuConstant 4 2 ∧
      sharpMenuConstant 4 2 ≤ 54776759 / 40000000 :=
  ⟨SafeAgents.Rough.Cap4.SymmetricMax.M7.fourSymmetricTwoWitnessValue_le_sharpMenuConstant
      (by norm_num), sharpMenuConstant_four_two_le_54776759_40000000⟩

/-- The bracket above the earlier small rational symmetric witness `10639 / 7769`. -/
lemma sharpMenuConstant_four_two_bracket_10639_7769 :
    (10639 / 7769 : ℝ) ≤ sharpMenuConstant 4 2 ∧
      sharpMenuConstant 4 2 ≤ 54776759 / 40000000 :=
  ⟨symmetric_36_5_le_sharpMenuConstant (by norm_num),
    sharpMenuConstant_four_two_le_54776759_40000000⟩

/-- The new cap is strictly below the previous `68471 / 50000` cap. -/
lemma cap_54776759_40000000_lt_previous :
    (54776759 / 40000000 : ℝ) < 68471 / 50000 := by
  norm_num

/-- The rational point `71806310407 / 10000000000` is a strict lower bound for
the unique exponent-two critical root, since `critTwo` is negative there. -/
lemma critTwo_point_lt_maximizer {r₀ : ℝ}
    (hr₀ : r₀ ∈ Ioo twoMaximizerLower twoMaximizerUpper)
    (hroot : critTwo r₀ = 0) :
    (71806310407 / 10000000000 : ℝ) < r₀ := by
  have hr₀3 : 3 < r₀ := by
    have hlow : 3 < twoMaximizerLower := by norm_num [twoMaximizerLower]
    exact hlow.trans hr₀.1
  have hr1_3 : 3 < (71806310407 / 10000000000 : ℝ) := by norm_num
  have hneg : critTwo (71806310407 / 10000000000 : ℝ) < 0 := by
    norm_num [critTwo]
  rcases lt_trichotomy (71806310407 / 10000000000 : ℝ) r₀ with h | h | h
  · exact h
  · rw [h, hroot] at hneg
    exact absurd hneg (lt_irrefl 0)
  · have hpos := critTwo_pos_of_root_lt hr1_3 hr₀3 h hroot
    linarith

/-- Every critical point of the symmetric exponent-two family in the sign
regime has value strictly below the new cap `54776759 / 40000000`. -/
lemma fTwo_critical_lt_cap {r : ℝ} (hr : 3 ≤ r) (hroot : critTwo r = 0) :
    fTwo r < 54776759 / 40000000 := by
  obtain ⟨r₀, hr₀, hroot₀, -, -⟩ := exists_fTwo_unique_maximizer
  have hr₀3 : (3 : ℝ) ≤ r₀ := by
    have hlow : 3 ≤ twoMaximizerLower := by norm_num [twoMaximizerLower]
    exact hlow.trans hr₀.1.le
  have hr_eq : r = r₀ := critTwo_root_unique_on_Ici hr hr₀3 hroot hroot₀
  rw [hr_eq]
  have hpoint : (71806310407 / 10000000000 : ℝ) < r₀ :=
    critTwo_point_lt_maximizer hr₀ hroot₀
  have hpoint3 : (3 : ℝ) ≤ 71806310407 / 10000000000 := by norm_num
  calc
    fTwo r₀ = gTwo r₀ := fTwo_eq_gTwo_of_critTwo_eq_zero (by linarith) hroot₀
    _ < gTwo (71806310407 / 10000000000 : ℝ) :=
      strictAntiOn_gTwo hpoint3 hr₀3 hpoint
    _ < 54776759 / 40000000 := by norm_num [gTwo]

/-- Tightened rational bounds for the value at the unique exponent-two
symmetric maximizer: the exact witness value below it and the new cap above. -/
theorem exists_fTwo_maximizer_value_bounds_tighter :
    ∃ r₀ ∈ Ioo twoMaximizerLower twoMaximizerUpper,
      critTwo r₀ = 0 ∧ IsMaxOn fTwo (Set.Ici 3) r₀ ∧
      fourSymmetricTwoWitnessValue < fTwo r₀ ∧
      fTwo r₀ < 54776759 / 40000000 := by
  obtain ⟨r₀, hr₀, hroot, hmax, hlow, -⟩ :=
    exists_fTwo_maximizer_value_bounds
  have hr₀3 : (3 : ℝ) ≤ r₀ := by
    have hlow3 : 3 < twoMaximizerLower := by norm_num [twoMaximizerLower]
    exact hlow3.le.trans hr₀.1.le
  exact ⟨r₀, hr₀, hroot, hmax, hlow, fTwo_critical_lt_cap hr₀3 hroot⟩

end SafeAgents.Rough.Cap4.TwoCapTighter
