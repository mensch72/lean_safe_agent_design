import Trial.Rules.RoughCapFourTwoCapTighter

/-!
# A high-precision four-entry exponent-two cap

The one-variable relaxation used in `RoughCapFourTwoCapTighter` has maximum
`1.184709487318580807...`.  The exact square certificate below raises that
maximum only to `11847094873185809 / 10000000000000000`, giving the absolute
coefficient cap `6847094873185809 / 5000000000000000`.  A nearby rational
symmetric menu supplies a matching lower witness.
-/

namespace SafeAgents.Rough.Cap4.TwoCapSharpM9

open scoped Real
open Finset Set
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.FiniteMenuCap
open SafeAgents.Rough.Cap3.SharpBudget
open SafeAgents.Rough.Cap3.Bridge
open SafeAgents.Rough.Cap3.NegativeBoundM9
open SafeAgents.Rough.Cap4.TwoCap.M7Exact
open SafeAgents.Rough.Cap4.Symmetric

/-- An exact square-plus-nonnegative-linear certificate for the high-precision
one-variable positive-coefficient bound. -/
lemma normalized_le_11847094873185809_10000000000000000 {X : ℝ} (hX : 0 ≤ X) :
    6 / (3 + X ^ 2) - 1 / (1 + X) ≤
      11847094873185809 / 10000000000000000 := by
  have hXden : 0 < 1 + X := by linarith
  have hXsqden : 0 < 3 + X ^ 2 := by positivity
  have hden : 0 < (1 + X) * (3 + X ^ 2) := mul_pos hXden hXsqden
  have hg : 6 / (3 + X ^ 2) - 1 / (1 + X) =
      (-X ^ 2 + 6 * X + 3) / ((1 + X) * (3 + X ^ 2)) := by
    field_simp [hXden.ne', hXsqden.ne']
    ring
  rw [hg, div_le_iff₀ hden]
  have hfac : 0 ≤ (11847094873185809 / 10000000000000000 : ℝ) * X +
      39682880157477862486121229927729 / 12500000000000000000000000000000 := by
    have h := mul_nonneg
      (by norm_num : (0 : ℝ) ≤ 11847094873185809 / 10000000000000000) hX
    linarith
  have hprod : 0 ≤
      ((11847094873185809 / 10000000000000000 : ℝ) * X +
        39682880157477862486121229927729 / 12500000000000000000000000000000) *
      (X - 1044476447470881 / 2500000000000000) ^ 2 :=
    mul_nonneg hfac (sq_nonneg _)
  have hlin : 0 ≤
      (10541427004644196360705385877747 /
        62500000000000000000000000000000000000000000000 : ℝ) * X +
      27037314324921621304528940589060924755863871631 /
        78125000000000000000000000000000000000000000000000000000000000 := by
    have h := mul_nonneg
      (by norm_num : (0 : ℝ) ≤ 10541427004644196360705385877747 /
        62500000000000000000000000000000000000000000000) hX
    linarith
  have hid :
      (11847094873185809 / 10000000000000000 : ℝ) *
          ((1 + X) * (3 + X ^ 2)) - (-X ^ 2 + 6 * X + 3) =
        ((11847094873185809 / 10000000000000000 : ℝ) * X +
          39682880157477862486121229927729 / 12500000000000000000000000000000) *
            (X - 1044476447470881 / 2500000000000000) ^ 2 +
        (10541427004644196360705385877747 /
          62500000000000000000000000000000000000000000000 : ℝ) * X +
        27037314324921621304528940589060924755863871631 /
          78125000000000000000000000000000000000000000000000000000000000 := by
    ring
  nlinarith

/-- Cauchy's inequality in the form needed for the normalized coefficient. -/
lemma normalized_le_11847094873185809_10000000000000000_of_sq_sum_le
    {X Y : ℝ} (hX : 0 ≤ X) (hXY : X ^ 2 ≤ 3 * Y) :
    2 / (1 + Y) - 1 / (1 + X) ≤
      11847094873185809 / 10000000000000000 := by
  have hY : 0 ≤ Y := by nlinarith [sq_nonneg X]
  have hYden : 0 < 1 + Y := by linarith
  have hXsqden : 0 < 3 + X ^ 2 := by positivity
  have hcompare : 2 / (1 + Y) ≤ 6 / (3 + X ^ 2) := by
    apply (div_le_div_iff₀ hYden hXsqden).2
    nlinarith
  exact (sub_le_sub_right hcompare (1 / (1 + X))).trans
    (normalized_le_11847094873185809_10000000000000000 hX)

variable {A : Type} [DecidableEq A]

/-- Every exponent-two coefficient on a menu of cardinality at most four is
at most the new high-precision rational bound. -/
lemma menuCoeff_two_le_11847094873185809_10000000000000000
    {t : Finset A} (ht : t.Nonempty) (hcard : t.card ≤ 4)
    {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a : A} (ha : a ∈ t) :
    menuCoeff t 2 q a ≤ 11847094873185809 / 10000000000000000 := by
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
  exact normalized_le_11847094873185809_10000000000000000_of_sq_sum_le hX hXY

/-- The high-precision exact four-entry exponent-two coefficient cap. -/
lemma sum_abs_menuCoeff_two_le_6847094873185809_5000000000000000
    {t : Finset A} (ht : t.Nonempty) (hcard : t.card ≤ 4)
    {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) :
    (∑ a ∈ t, |menuCoeff t 2 q a|) ≤
      6847094873185809 / 5000000000000000 := by
  have h := sum_abs_le_two_mul_sub_one_of_card_le_four
    (fun a => menuCoeff t 2 q a) ht hcard (sum_menuCoeff ht hq)
    (by norm_num : (0 : ℝ) ≤ 4499 / 50000)
    (fun a ha => menuCoeff_two_le_11847094873185809_10000000000000000
      ht hcard hq ha)
    (fun a ha => neg_menuCoeff_two_le_cap4 ht hq ha)
    (by norm_num : 1 + 4 * (4499 / 50000 : ℝ) ≤
      2 * (11847094873185809 / 10000000000000000) - 1)
  norm_num at h ⊢
  exact h

/-- The high-precision cap packaged as a finite menu-mean bound. -/
lemma menuMeanBound_fin_four_two_6847094873185809_5000000000000000 :
    MenuMeanBound (Fin 4) 4 2 (6847094873185809 / 5000000000000000) := by
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_two_le_6847094873185809_5000000000000000 ht hcard hq

/-- The high-precision coefficient cap uniformly over all action types. -/
lemma universalMenuBound_four_two_6847094873185809_5000000000000000 :
    UniversalMenuBound 4 2 (6847094873185809 / 5000000000000000) := by
  classical
  intro Ar
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_two_le_6847094873185809_5000000000000000 ht hcard hq

/-- The sharp budget-four exponent-two constant is at most the new cap. -/
lemma sharpMenuConstant_four_two_le_6847094873185809_5000000000000000 :
    sharpMenuConstant 4 2 ≤ 6847094873185809 / 5000000000000000 :=
  sharpMenuConstant_le_of_bound (by norm_num)
    universalMenuBound_four_two_6847094873185809_5000000000000000

/-- Exact evaluation of the symmetric exponent-two family at a rational point
within `2 * 10 ^ (-17)` of its maximizer. -/
lemma fTwo_nearMaximizer_eval :
    fTwo (22439472002219 / 3125000000000 : ℝ) =
      23213846297788827799866344746101702269459 /
        16951602634204422298474020477351702269459 := by
  norm_num [fTwo]

/-- The nearby rational symmetric menu improves the previous lower witness. -/
lemma nearMaximizer_le_sharpMenuConstant_four_two :
    (23213846297788827799866344746101702269459 /
      16951602634204422298474020477351702269459 : ℝ) ≤
        sharpMenuConstant 4 2 := by
  rw [← fTwo_nearMaximizer_eval]
  exact fourQ_two_le_sharpMenuConstant (K := 4) (by norm_num)
    (r := (22439472002219 / 3125000000000 : ℝ)) (by norm_num)

/-- Exact arithmetic certificates for the improvement and the narrow bracket. -/
lemma cap_6847094873185809_5000000000000000_certificates :
    (54776759 / 40000000 : ℝ) - 6847094873185809 / 5000000000000000 =
        1814191 / 5000000000000000 ∧
      (6847094873185809 / 5000000000000000 : ℝ) < 54776759 / 40000000 ∧
      (760671304293288179591 / 555470106944322179591 : ℝ) <
        23213846297788827799866344746101702269459 /
          16951602634204422298474020477351702269459 ∧
      (23213846297788827799866344746101702269459 /
        16951602634204422298474020477351702269459 : ℝ) <
        6847094873185809 / 5000000000000000 ∧
      (1 + 4 * (4499 / 50000 : ℝ)) <
        6847094873185809 / 5000000000000000 := by
  norm_num

/-- The exact remaining gap between the new cap and lower witness. -/
lemma cap_6847094873185809_5000000000000000_gap_above_nearMaximizer :
    (6847094873185809 / 5000000000000000 : ℝ) -
        23213846297788827799866344746101702269459 /
          16951602634204422298474020477351702269459 =
      15688335507106520501150616425830692907331 /
        84758013171022111492370102386758511347295000000000000000 := by
  norm_num

/-- A high-precision exact rational bracket for the sharp constant. -/
lemma sharpMenuConstant_four_two_bracket_6847094873185809_5000000000000000 :
    (23213846297788827799866344746101702269459 /
      16951602634204422298474020477351702269459 : ℝ) ≤
        sharpMenuConstant 4 2 ∧
      sharpMenuConstant 4 2 ≤ 6847094873185809 / 5000000000000000 :=
  ⟨nearMaximizer_le_sharpMenuConstant_four_two,
    sharpMenuConstant_four_two_le_6847094873185809_5000000000000000⟩

end SafeAgents.Rough.Cap4.TwoCapSharpM9
