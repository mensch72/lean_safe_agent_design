import Trial.Rules.RoughCapFiveFourTighter

/-!
# First finite cap for six actions at exponent four

For a menu with at most six entries, the normalized positive exponent-four
coefficient has at most five reciprocal ratios.  The five-ratio power-mean
reduction bounds it by `13 / 10`.  Combining this with the existing universal
negative-part bound `3 / 28` and the two-smaller-entry bound `9 / 100` gives
the absolute-coefficient cap `43 / 25`, which packages as
`MenuMeanBound (Fin 6) 6 4 (43 / 25)`.

A symmetric rational six-entry witness `(1, 27/11, ..., 27/11)` has exact
absolute-coefficient sum `6161023702 / 3981291587 > 77 / 50`.  This yields a
lower bound for `sharpMenuConstant K 4` for every `K ≥ 6` and hence strict
five/six budget separation at exponent four.
-/

namespace SafeAgents.Rough.Cap4.SixFourFirstCapM5

open scoped Real
open Finset Set
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.FiniteMenuCap
open SafeAgents.Rough.Cap3.SharpBudget
open SafeAgents.Rough.Cap3.Bridge

variable {A : Type} [DecidableEq A]

/-! ## Positive coefficient bound for six actions -/

/-- Rational upper bound for the five-ratio positive scalar. -/
noncomputable def sixPositiveCap : ℝ := 13 / 10

/-- Resulting absolute-coefficient cap on menus with at most six actions. -/
noncomputable def sixAbsCap : ℝ := 43 / 25

/-- Exact square-plus-linear certificate for the five-ratio scalar cap
polynomial. -/
lemma six_positive_keyPoly_nonneg {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ 325 * t ^ 7 + 215 * t ^ 4 - 135 * t ^ 3 + 3 := by
  have hcert : 325 * t ^ 7 + 215 * t ^ 4 - 135 * t ^ 3 + 3 =
      (325 * t ^ 5 + (1053 / 4) * t ^ 4 + (255879 / 1600) * t ^ 3 +
        (24108733 / 80000) * t ^ 2 + (1060727373 / 12800000) * t +
        113239791639 / 6400000000) * (t - 81 / 200) ^ 2 +
        (1892531019771 / 2560000000000) * t +
        25033727056521 / 256000000000000 := by
    ring
  rw [hcert]
  positivity

/-- The five-ratio scalar is at most `13 / 10`. -/
lemma normalized_five_le_sixPositiveCap {t : ℝ} (ht : 0 ≤ t) :
    4 / (1 + 5 * t ^ 4) - 3 / (1 + 5 * t ^ 3) ≤ sixPositiveCap := by
  have h₄ : 0 < 1 + 5 * t ^ 4 := by positivity
  have h₃ : 0 < 1 + 5 * t ^ 3 := by positivity
  have hg : 4 / (1 + 5 * t ^ 4) - 3 / (1 + 5 * t ^ 3) =
      (1 + 20 * t ^ 3 - 15 * t ^ 4) / ((1 + 5 * t ^ 4) * (1 + 5 * t ^ 3)) := by
    field_simp [h₄.ne', h₃.ne']
    ring
  rw [hg, div_le_iff₀ (mul_pos h₄ h₃)]
  have hpoly := six_positive_keyPoly_nonneg ht
  dsimp [sixPositiveCap] at *
  nlinarith [hpoly]

/-- Power-mean propagation from five equal ratios to arbitrary aggregates. -/
lemma ratio_pos_le_of_power_mean_five {X Y : ℝ} (hX : 0 ≤ X) (hY : 0 ≤ Y)
    (hpow : X ^ 4 ≤ 5 * Y ^ 3) :
    4 / (1 + Y) - 3 / (1 + X) ≤ sixPositiveCap := by
  let t : ℝ := (X / 5) ^ ((3 : ℝ)⁻¹)
  have ht : 0 ≤ t := Real.rpow_nonneg (by linarith) _
  have htn : t ^ 3 = X / 5 := by
    dsimp [t]
    exact Real.rpow_inv_natCast_pow (by linarith) (by norm_num)
  have htX : 5 * t ^ 3 = X := by rw [htn]; ring
  have hpow' : (5 * t ^ 3) ^ 4 ≤ 5 * Y ^ 3 := by rwa [htX]
  have hcube : (5 * t ^ 4) ^ 3 ≤ Y ^ 3 := by
    have hid : (5 * t ^ 3) ^ 4 = 5 * (5 * t ^ 4) ^ 3 := by ring
    rw [hid] at hpow'
    linarith
  have htY : 5 * t ^ 4 ≤ Y :=
    (pow_le_pow_iff_left₀ (by positivity : 0 ≤ 5 * t ^ 4) hY
      (by norm_num : 3 ≠ 0)).mp hcube
  have hdent : 0 < 1 + 5 * t ^ 4 := by positivity
  have hfrac : 4 / (1 + Y) ≤ 4 / (1 + 5 * t ^ 4) :=
    div_le_div_of_nonneg_left (by norm_num) hdent (by linarith)
  calc
    4 / (1 + Y) - 3 / (1 + X) ≤ 4 / (1 + 5 * t ^ 4) - 3 / (1 + X) := by
      linarith
    _ = 4 / (1 + 5 * t ^ 4) - 3 / (1 + 5 * t ^ 3) := by rw [htX]
    _ ≤ sixPositiveCap := normalized_five_le_sixPositiveCap ht

/-- The normalized positive coefficient for at most five nonnegative ratios. -/
lemma normalized_pos_sum_le_sixPositiveCap {s : Finset A} (hcard : s.card ≤ 5)
    {f : A → ℝ} (hf : ∀ a ∈ s, 0 ≤ f a) :
    4 / (1 + ∑ a ∈ s, f a ^ 4) - 3 / (1 + ∑ a ∈ s, f a ^ 3) ≤
      sixPositiveCap := by
  have hX : 0 ≤ ∑ a ∈ s, f a ^ 3 :=
    sum_nonneg fun a ha => pow_nonneg (hf a ha) 3
  have hY : 0 ≤ ∑ a ∈ s, f a ^ 4 :=
    sum_nonneg fun a ha => pow_nonneg (hf a ha) 4
  have hpow : (∑ a ∈ s, f a ^ 3) ^ 4 ≤ 5 * (∑ a ∈ s, f a ^ 4) ^ 3 := by
    have h := SafeAgents.Rough.Cap4.FiveFourMaxRatioM10.sum_cube_fourth_le_card_mul
      (s := s) (f := f) hf
    have hcardR : (s.card : ℝ) ≤ 5 := by exact_mod_cast hcard
    have hY3 : 0 ≤ (∑ a ∈ s, f a ^ 4) ^ 3 := by positivity
    exact h.trans (mul_le_mul_of_nonneg_right hcardR hY3)
  exact ratio_pos_le_of_power_mean_five hX hY hpow

/-- Every exponent-four coefficient on at most six actions is at most
`13 / 10`. -/
lemma menuCoeff_four_le_sixPositiveCap {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 6) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a : A}
    (ha : a ∈ t) : menuCoeff t 4 q a ≤ sixPositiveCap := by
  classical
  rw [SafeAgents.Rough.Cap3.ExponentFourSharpM8.menuCoeff_four_eq_normalized_erase
    ht hq ha]
  have hcardErase : (t.erase a).card ≤ 5 := by
    rw [Finset.card_erase_of_mem ha]
    omega
  have hratio (b : A) (hb : b ∈ t.erase a) : 0 ≤ q a / q b :=
    (div_pos (hq a ha) (hq b (Finset.mem_erase.1 hb).2)).le
  exact normalized_pos_sum_le_sixPositiveCap hcardErase hratio

/-! ## Ordered sign estimates for six actions -/

/-- The ordered sign-case estimate for the absolute coefficient sum on at most
six actions. -/
lemma sum_abs_menuCoeff_four_le_sixAbsCap {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 6) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) :
    (∑ a ∈ t, |menuCoeff t 4 q a|) ≤ sixAbsCap := by
  classical
  let f : A → ℝ := fun a => menuCoeff t 4 q a
  let n : Finset A := t.filter fun a => f a < 0
  let p : Finset A := t.filter fun a => ¬ f a < 0
  change (∑ a ∈ t, |f a|) ≤ sixAbsCap
  have hsum : (∑ a ∈ t, f a) = 1 := by
    dsimp [f]
    exact sum_menuCoeff ht hq
  have hpoint (b : A) : |f b| = f b + 2 * (if f b < 0 then -f b else 0) := by
    split_ifs with h
    · rw [abs_of_neg h]
      ring
    · rw [abs_of_nonneg (le_of_not_gt h)]
      ring
  have habs : (∑ b ∈ t, |f b|) = 1 + 2 * ∑ b ∈ n, -f b := by
    calc
      (∑ b ∈ t, |f b|) = ∑ b ∈ t, (f b + 2 * (if f b < 0 then -f b else 0)) := by
        apply sum_congr rfl
        intro b hb
        exact hpoint b
      _ = (∑ b ∈ t, f b) + 2 * ∑ b ∈ t, (if f b < 0 then -f b else 0) := by
        rw [sum_add_distrib, Finset.mul_sum]
      _ = 1 + 2 * ∑ b ∈ n, -f b := by
        rw [hsum, Finset.sum_filter]
  have hcards : n.card + p.card = t.card := by
    dsimp [n, p]
    exact Finset.card_filter_add_card_filter_not (s := t) (fun a => f a < 0)
  have hex : ∃ a ∈ t, 0 ≤ f a := by
    by_contra! h
    have hlt : (∑ a ∈ t, f a) < ∑ _a ∈ t, (0 : ℝ) :=
      Finset.sum_lt_sum_of_nonempty ht (fun a ha => by simpa using h a ha)
    simp only [sum_const_zero] at hlt
    linarith
  obtain ⟨a₀, ha₀, ha₀0⟩ := hex
  have hpnonempty : p.Nonempty :=
    ⟨a₀, Finset.mem_filter.2 ⟨ha₀, not_lt_of_ge ha₀0⟩⟩
  have hp_pos : 0 < p.card := Finset.card_pos.2 hpnonempty
  by_cases hn2 : n.card ≤ 2
  · have hneg_sum : (∑ b ∈ n, -f b) ≤ (n.card : ℝ) * (3 / 28) := by
      calc
        (∑ b ∈ n, -f b) ≤ ∑ _b ∈ n, (3 / 28 : ℝ) := by
          apply sum_le_sum
          intro b hb
          have hb' := Finset.mem_filter.1 hb
          dsimp [f]
          exact SafeAgents.Rough.Cap4.FiveFourMaxRatioM9.neg_menuCoeff_four_le_three_twentyEighth_any
            ht hq hb'.1
        _ = (n.card : ℝ) * (3 / 28) := by simp [nsmul_eq_mul]
    have hncardR : (n.card : ℝ) ≤ 2 := by exact_mod_cast hn2
    have hmul : (n.card : ℝ) * (3 / 28 : ℝ) ≤ 2 * (3 / 28 : ℝ) :=
      mul_le_mul_of_nonneg_right hncardR (by norm_num : (0 : ℝ) ≤ 3 / 28)
    rw [habs]
    have hcap : 1 + 2 * (2 * (3 / 28 : ℝ)) ≤ sixAbsCap := by
      norm_num [sixAbsCap]
    linarith
  · have hn3 : 3 ≤ n.card := by omega
    have hp_cases : p.card = 1 ∨ 2 ≤ p.card := by omega
    rcases hp_cases with hp1 | hp2
    · obtain ⟨a, ha_eq⟩ := Finset.card_eq_one.1 hp1
      have hap : a ∈ p := by rw [ha_eq]; simp
      have hat : a ∈ t := (Finset.mem_filter.1 hap).1
      have hsum_p : (∑ b ∈ p, f b) = f a := by rw [ha_eq]; simp
      have hsum_split : (∑ b ∈ n, f b) + (∑ b ∈ p, f b) = 1 := by
        calc
          (∑ b ∈ n, f b) + (∑ b ∈ p, f b) = ∑ b ∈ t, f b := by
            simpa only [n, p] using
              (Finset.sum_filter_add_sum_filter_not t (fun a => f a < 0) f)
          _ = 1 := hsum
      rw [hsum_p] at hsum_split
      have hneg_sum : (∑ b ∈ n, -f b) = f a - 1 := by
        rw [Finset.sum_neg_distrib]
        linarith
      rw [habs, hneg_sum]
      have hfa : f a ≤ sixPositiveCap := by
        dsimp [f]
        exact menuCoeff_four_le_sixPositiveCap ht hcard hq hat
      have hcap : 2 * sixPositiveCap - 1 ≤ sixAbsCap := by
        norm_num [sixPositiveCap, sixAbsCap]
      linarith
    · have hn_le : n.card ≤ 4 := by omega
      obtain ⟨b, hbp, c, hcp, hbc⟩ := Finset.one_lt_card.1 hp2
      have hb_t : b ∈ t := (Finset.mem_filter.1 hbp).1
      have hc_t : c ∈ t := (Finset.mem_filter.1 hcp).1
      have hb_nonneg : 0 ≤ f b := le_of_not_gt (Finset.mem_filter.1 hbp).2
      have hc_nonneg : 0 ≤ f c := le_of_not_gt (Finset.mem_filter.1 hcp).2
      have hneg_sum : (∑ x ∈ n, -f x) ≤ (n.card : ℝ) * (9 / 100) := by
        calc
          (∑ x ∈ n, -f x) ≤ ∑ _x ∈ n, (9 / 100 : ℝ) := by
            apply sum_le_sum
            intro x hx
            have hx' := Finset.mem_filter.1 hx
            have hx_t : x ∈ t := hx'.1
            have hx_neg : f x < 0 := hx'.2
            have hbx : b ≠ x := by
              intro h
              subst b
              exact (not_lt_of_ge hb_nonneg) hx_neg
            have hcx : c ≠ x := by
              intro h
              subst c
              exact (not_lt_of_ge hc_nonneg) hx_neg
            have hbq : q b ≤ q x :=
              SafeAgents.Rough.Cap4.FiveFourMaxRatioM9.le_of_menuCoeff_four_neg_of_nonneg
                ht hq hx_t hb_t hx_neg hb_nonneg
            have hcq : q c ≤ q x :=
              SafeAgents.Rough.Cap4.FiveFourMaxRatioM9.le_of_menuCoeff_four_neg_of_nonneg
                ht hq hx_t hc_t hx_neg hc_nonneg
            dsimp [f]
            exact SafeAgents.Rough.Cap4.FiveFourMaxRatioM9.neg_menuCoeff_four_le_nine_hundredth_of_two_smaller
              ht hq hx_t hb_t hc_t hbx hcx hbc hbq hcq
          _ = (n.card : ℝ) * (9 / 100) := by simp [nsmul_eq_mul]
      have hncardR : (n.card : ℝ) ≤ 4 := by exact_mod_cast hn_le
      have hmul : (n.card : ℝ) * (9 / 100 : ℝ) ≤ 4 * (9 / 100 : ℝ) :=
        mul_le_mul_of_nonneg_right hncardR (by norm_num : (0 : ℝ) ≤ 9 / 100)
      rw [habs]
      have hcap : 1 + 2 * (4 * (9 / 100 : ℝ)) ≤ sixAbsCap := by
        norm_num [sixAbsCap]
      linarith

/-- The explicit `43 / 25` cap as a canonical six-action menu bound. -/
lemma menuMeanBound_fin_six_four_sixAbsCap :
    MenuMeanBound (Fin 6) 6 4 sixAbsCap := by
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_four_le_sixAbsCap ht hcard hq

/-- The same explicit cap uniformly over all action types. -/
lemma universalMenuBound_six_four_sixAbsCap :
    UniversalMenuBound 6 4 sixAbsCap := by
  classical
  intro Ar
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_four_le_sixAbsCap ht hcard hq

/-- Upper bound for the six-action exponent-four sharp constant. -/
lemma sharpMenuConstant_six_four_le_sixAbsCap :
    sharpMenuConstant 6 4 ≤ sixAbsCap :=
  sharpMenuConstant_le_of_bound (by norm_num) universalMenuBound_six_four_sixAbsCap

/-- Explicit-fraction form of the canonical finite menu cap. -/
lemma menuMeanBound_fin_six_four_43_25 :
    MenuMeanBound (Fin 6) 6 4 (43 / 25) := by
  change MenuMeanBound (Fin 6) 6 4 sixAbsCap
  exact menuMeanBound_fin_six_four_sixAbsCap

/-- Explicit-fraction form of the universal cap. -/
lemma universalMenuBound_six_four_43_25 :
    UniversalMenuBound 6 4 (43 / 25) := by
  change UniversalMenuBound 6 4 sixAbsCap
  exact universalMenuBound_six_four_sixAbsCap

/-- Explicit-fraction upper bound for the six-action sharp constant. -/
lemma sharpMenuConstant_six_four_le_43_25 :
    sharpMenuConstant 6 4 ≤ 43 / 25 := by
  change sharpMenuConstant 6 4 ≤ sixAbsCap
  exact sharpMenuConstant_six_four_le_sixAbsCap

/-! ## Symmetric rational witness and five/six separation -/

/-- The symmetric six-entry menu `(1, r, r, r, r, r)`. -/
noncomputable def sixFourQ (r : ℝ) : Fin 6 → ℝ :=
  fun i => if i = 0 then 1 else r

lemma sixFourQ_pos {r : ℝ} (hr : 0 < r) : ∀ i, 0 < sixFourQ r i := by
  intro i
  fin_cases i <;> norm_num [sixFourQ, hr]

/-- Common denominator of the exponent-four symmetric coefficients. -/
noncomputable def symDenSixFour (r : ℝ) : ℝ := (r ^ 4 + 5) * (r ^ 3 + 5)

/-- Distinguished exponent-four coefficient on `(1, r, r, r, r, r)`. -/
noncomputable def symZeroSixFour (r : ℝ) : ℝ :=
  (r ^ 7 + 20 * r ^ 4 - 15 * r ^ 3) / symDenSixFour r

/-- Common value of the other five exponent-four coefficients. -/
noncomputable def symOtherSixFour (r : ℝ) : ℝ :=
  (-3 * r ^ 4 + 4 * r ^ 3 + 5) / symDenSixFour r

/-- Absolute coefficient sum in the one-positive/five-negative sign regime. -/
noncomputable def symValueSixFour (r : ℝ) : ℝ :=
  (r ^ 7 + 35 * r ^ 4 - 35 * r ^ 3 - 25) / symDenSixFour r

lemma symDenSixFour_pos {r : ℝ} (hr : 0 < r) : 0 < symDenSixFour r := by
  unfold symDenSixFour
  positivity

/-- Exact formula for the exponent-four coefficients of the symmetric menu. -/
lemma menuCoeff_sixFourQ_apply {r : ℝ} (hr : 0 < r) (a : Fin 6) :
    menuCoeff (Finset.univ : Finset (Fin 6)) 4 (sixFourQ r) a =
      if a = 0 then symZeroSixFour r else symOtherSixFour r := by
  fin_cases a <;>
    norm_num [sixFourQ, symZeroSixFour, symOtherSixFour, symDenSixFour,
      menuCoeff, menuDenWeight, menuNumWeight, Fin.sum_univ_six,
      Real.rpow_neg, Real.rpow_natCast] <;>
    field_simp [hr.ne'] <;> ring

/-- On `r ≥ 2` the distinguished coefficient is nonnegative and all five
other coefficients are nonpositive; their absolute sum is `symValueSixFour`. -/
lemma coeffSum_sixFourQ_of_two_le {r : ℝ} (hr : 2 ≤ r) :
    (∑ a : Fin 6, |menuCoeff (Finset.univ : Finset (Fin 6)) 4
      (sixFourQ r) a|) = symValueSixFour r := by
  have hr0 : 0 < r := by linarith
  have hD := symDenSixFour_pos hr0
  have hx : 0 ≤ r - 2 := by linarith
  have hzeroNum : 0 ≤ r ^ 7 + 20 * r ^ 4 - 15 * r ^ 3 := by
    have hinner : 0 ≤ r ^ 4 + 20 * r - 15 := by
      have heq : r ^ 4 + 20 * r - 15 =
          41 + 52 * (r - 2) + 24 * (r - 2) ^ 2 + 8 * (r - 2) ^ 3 +
            (r - 2) ^ 4 := by ring
      rw [heq]
      positivity
    have hr3 : 0 ≤ r ^ 3 := by positivity
    have heq : r ^ 7 + 20 * r ^ 4 - 15 * r ^ 3 = r ^ 3 * (r ^ 4 + 20 * r - 15) := by
      ring
    rw [heq]
    exact mul_nonneg hr3 hinner
  have hotherNum : -3 * r ^ 4 + 4 * r ^ 3 + 5 ≤ 0 := by
    have heq : -3 * r ^ 4 + 4 * r ^ 3 + 5 =
        -11 - 48 * (r - 2) - 48 * (r - 2) ^ 2 - 20 * (r - 2) ^ 3 -
          3 * (r - 2) ^ 4 := by ring
    rw [heq]
    have hpos : 0 ≤ 11 + 48 * (r - 2) + 48 * (r - 2) ^ 2 +
        20 * (r - 2) ^ 3 + 3 * (r - 2) ^ 4 := by positivity
    linarith
  have hzero : 0 ≤ symZeroSixFour r :=
    div_nonneg hzeroNum hD.le
  have hother : symOtherSixFour r ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg hotherNum hD.le
  have h0 : menuCoeff (Finset.univ : Finset (Fin 6)) 4 (sixFourQ r) 0 =
      symZeroSixFour r := by
    simpa using menuCoeff_sixFourQ_apply hr0 0
  have h1 : menuCoeff (Finset.univ : Finset (Fin 6)) 4 (sixFourQ r) 1 =
      symOtherSixFour r := by
    simpa using menuCoeff_sixFourQ_apply hr0 1
  have h2 : menuCoeff (Finset.univ : Finset (Fin 6)) 4 (sixFourQ r) 2 =
      symOtherSixFour r := by
    simpa using menuCoeff_sixFourQ_apply hr0 2
  have h3 : menuCoeff (Finset.univ : Finset (Fin 6)) 4 (sixFourQ r) 3 =
      symOtherSixFour r := by
    simpa using menuCoeff_sixFourQ_apply hr0 3
  have h4 : menuCoeff (Finset.univ : Finset (Fin 6)) 4 (sixFourQ r) 4 =
      symOtherSixFour r := by
    simpa using menuCoeff_sixFourQ_apply hr0 4
  have h5 : menuCoeff (Finset.univ : Finset (Fin 6)) 4 (sixFourQ r) 5 =
      symOtherSixFour r := by
    simpa using menuCoeff_sixFourQ_apply hr0 5
  rw [Fin.sum_univ_six, h0, h1, h2, h3, h4, h5,
    abs_of_nonneg hzero, abs_of_nonpos hother]
  unfold symValueSixFour symZeroSixFour symOtherSixFour
  field_simp [hD.ne']
  ring

/-- Every point in the symmetric sign regime gives a lower bound for the
sharp constant at every budget at least six. -/
theorem sixFourQ_le_sharpMenuConstant {K : ℕ} (hK : 6 ≤ K)
    {r : ℝ} (hr : 2 ≤ r) :
    symValueSixFour r ≤ sharpMenuConstant K 4 := by
  apply le_sharpMenuConstant_of_lowerBound (by norm_num : (1 : ℝ) ≤ 4)
  intro d hd
  have h6 : MenuMeanBound (Fin 6) 6 4 d :=
    SafeAgents.Rough.MenuNormalize.menuMeanBound_of_embedding (Fin.castLEEmb hK)
      (SafeAgents.Rough.MenuNormalize.menuMeanBound_mono_budget hK (hd (Fin K)))
  have hle := SafeAgents.Rough.Cap3.Bridge.coeffSum_le_of_menuMeanBound
    (t := (Finset.univ : Finset (Fin 6))) (by exact ⟨0, by simp⟩) (by simp)
    (q := sixFourQ r) (fun a _ => sixFourQ_pos (by linarith) a) h6
  rwa [coeffSum_sixFourQ_of_two_le hr] at hle

/-- The rational symmetric witness ratio `27 / 11`. -/
noncomputable def sixFourWitnessR : ℝ := 27 / 11

/-- Exact absolute-coefficient sum at `r = 27 / 11`. -/
noncomputable def sixFourWitnessValue : ℝ :=
  6161023702 / 3981291587

lemma symValue_sixFourWitnessR : symValueSixFour sixFourWitnessR = sixFourWitnessValue := by
  norm_num [symValueSixFour, symDenSixFour, sixFourWitnessR, sixFourWitnessValue]

/-- Exact rational absolute-coefficient-sum certificate at `27 / 11`. -/
lemma coeffSum_sixFourWitnessR :
    (∑ a : Fin 6, |menuCoeff (Finset.univ : Finset (Fin 6)) 4
      (sixFourQ sixFourWitnessR) a|) = sixFourWitnessValue := by
  rw [coeffSum_sixFourQ_of_two_le (by norm_num [sixFourWitnessR])]
  exact symValue_sixFourWitnessR

/-- The symmetric witness value lower-bounds every sharp constant with
`K ≥ 6`. -/
theorem sixFourWitnessValue_le_sharpMenuConstant {K : ℕ} (hK : 6 ≤ K) :
    sixFourWitnessValue ≤ sharpMenuConstant K 4 := by
  have h := sixFourQ_le_sharpMenuConstant hK (r := sixFourWitnessR)
    (by norm_num [sixFourWitnessR])
  rwa [symValue_sixFourWitnessR] at h

/-- The witness is strictly above the five-action cap `77 / 50`. -/
lemma fiveCap_lt_sixFourWitnessValue : (77 / 50 : ℝ) < sixFourWitnessValue := by
  norm_num [sixFourWitnessValue]

/-- Strict five/six budget separation at exponent four. -/
theorem sharpMenuConstant_five_four_lt_of_six_le {K : ℕ} (hK : 6 ≤ K) :
    sharpMenuConstant 5 4 < sharpMenuConstant K 4 :=
  (SafeAgents.Rough.Cap4.FiveFourMaxRatioM9.sharpMenuConstant_five_four_le_seventySeven_fiftieths.trans_lt
    fiveCap_lt_sixFourWitnessValue).trans_le (sixFourWitnessValue_le_sharpMenuConstant hK)

/-- Exact rational bracket for the six-action exponent-four sharp constant. -/
theorem sharpMenuConstant_six_four_bracket :
    sixFourWitnessValue ≤ sharpMenuConstant 6 4 ∧
      sharpMenuConstant 6 4 ≤ sixAbsCap :=
  ⟨sixFourWitnessValue_le_sharpMenuConstant (by norm_num),
    sharpMenuConstant_six_four_le_sixAbsCap⟩

end SafeAgents.Rough.Cap4.SixFourFirstCapM5
