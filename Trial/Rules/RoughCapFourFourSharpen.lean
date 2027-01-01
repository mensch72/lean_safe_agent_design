import Trial.Rules.RoughCapFourFourOrdered

/-!
# Sharper four-action exponent-four cap

The ordered sign-case proof in `RoughCapFourFourOrdered.lean` caps the
normalized positive coefficient by `754 / 625` and hence the absolute
coefficient sum by `883 / 625`.  The exact scalar
`orderedNormFour t = 4 / (1 + 3 t^4) - 3 / (1 + 3 t^3)` has its maximum near
`t = 0.4411173`, with value about `1.2063095672`.

Here we certify the sharper rational positive bound

`1507887 / 1250000 = 1.2063096`

using an exact square-plus-linear certificate for

`13570983 t^7 + 15773661 t^4 - 10476339 t^3 + 257887 ≥ 0` on `t ≥ 0`,

and propagate it through the ordered sign cases.  The resulting cap is

`882887 / 625000 = 1.4126192`,

improving `883 / 625 = 1.4128` and giving bracket width below `10⁻⁷`
against the rational symmetric witness.
-/

namespace SafeAgents.Rough.Cap4.FourFourSharpenM3

open scoped Real
open Finset Set
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.FiniteMenuCap
open SafeAgents.Rough.Cap3.SharpBudget
open SafeAgents.Rough.Cap3.Bridge

variable {A : Type} [DecidableEq A]

/-- The sharpened rational positive-coefficient cap for three reciprocal
ratios. -/
noncomputable def sharpPositiveCap : ℝ := 1507887 / 1250000

/-- The resulting sharpened absolute-coefficient cap on at most four
actions. -/
noncomputable def sharpAbsCap : ℝ := 882887 / 625000

/-- Exact square-plus-linear certificate for the sharpened scalar cap
polynomial. -/
lemma sharp_keyPoly_nonneg {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ 13570983 * t ^ 7 + 15773661 * t ^ 4 - 10476339 * t ^ 3 + 257887 := by
  have hcert : 13570983 * t ^ 7 + 15773661 * t ^ 4 - 10476339 * t ^ 3 + 257887 =
      (13570983 * t ^ 5 + (59863953793059 / 5000000) * t ^ 4 +
        (792210769935568344621 / 100000000000000) * t ^ 3 +
        (5108274836216330273815616811 / 250000000000000000000) * t ^ 2 +
        (12017858161249848262938055855029303 / 2000000000000000000000000000) * t +
        66266064459396250555407757980591526807257 /
          50000000000000000000000000000000000) *
        (t - 4411173 / 10000000) ^ 2 +
        (2840398925465310449153879689855545992409 /
          1000000000000000000000000000000000000000000) * t +
        281184168084727979580659035814368932122011663247 /
          5000000000000000000000000000000000000000000000000 := by
    ring
  rw [hcert]
  positivity

/-- The equalized three-ratio scalar is at most `1507887 / 1250000`. -/
lemma orderedNormFour_le_sharpCap {t : ℝ} (ht : 0 ≤ t) :
    SafeAgents.Rough.Cap4.FourFourOrderedM8.orderedNormFour t ≤ sharpPositiveCap := by
  have h₃ : 0 < 1 + 3 * t ^ 3 := by positivity
  have h₄ : 0 < 1 + 3 * t ^ 4 := by positivity
  have hg : SafeAgents.Rough.Cap4.FourFourOrderedM8.orderedNormFour t =
      (1 + 12 * t ^ 3 - 9 * t ^ 4) / ((1 + 3 * t ^ 4) * (1 + 3 * t ^ 3)) := by
    unfold SafeAgents.Rough.Cap4.FourFourOrderedM8.orderedNormFour
    field_simp [h₃.ne', h₄.ne']
    ring
  rw [hg, div_le_iff₀ (mul_pos h₄ h₃)]
  have hpoly := sharp_keyPoly_nonneg ht
  dsimp [sharpPositiveCap] at *
  nlinarith [hpoly]

/-- Power-mean propagation from three equal ratios to arbitrary aggregates,
with the sharpened scalar cap. -/
lemma ratio_pos_le_of_power_mean_three_sharp {X Y : ℝ} (hX : 0 ≤ X) (hY : 0 ≤ Y)
    (hpow : X ^ 4 ≤ 3 * Y ^ 3) :
    4 / (1 + Y) - 3 / (1 + X) ≤ sharpPositiveCap := by
  let t : ℝ := (X / 3) ^ ((3 : ℝ)⁻¹)
  have ht : 0 ≤ t := Real.rpow_nonneg (by linarith) _
  have htn : t ^ 3 = X / 3 := by
    dsimp [t]
    exact Real.rpow_inv_natCast_pow (by linarith) (by norm_num)
  have htX : 3 * t ^ 3 = X := by rw [htn]; ring
  have hpow' : (3 * t ^ 3) ^ 4 ≤ 3 * Y ^ 3 := by rwa [htX]
  have hcube : (3 * t ^ 4) ^ 3 ≤ Y ^ 3 := by
    have hid : (3 * t ^ 3) ^ 4 = 3 * (3 * t ^ 4) ^ 3 := by ring
    rw [hid] at hpow'
    linarith
  have htY : 3 * t ^ 4 ≤ Y :=
    (pow_le_pow_iff_left₀ (by positivity : 0 ≤ 3 * t ^ 4) hY
      (by norm_num : 3 ≠ 0)).mp hcube
  have hdent : 0 < 1 + 3 * t ^ 4 := by positivity
  have hfrac : 4 / (1 + Y) ≤ 4 / (1 + 3 * t ^ 4) :=
    div_le_div_of_nonneg_left (by norm_num) hdent (by linarith)
  calc
    4 / (1 + Y) - 3 / (1 + X) ≤ 4 / (1 + 3 * t ^ 4) - 3 / (1 + X) := by
      linarith
    _ = 4 / (1 + 3 * t ^ 4) - 3 / (1 + 3 * t ^ 3) := by rw [htX]
    _ = SafeAgents.Rough.Cap4.FourFourOrderedM8.orderedNormFour t := rfl
    _ ≤ sharpPositiveCap := orderedNormFour_le_sharpCap ht

/-- The normalized positive coefficient for at most three nonnegative
ratios, with the sharpened cap. -/
lemma normalized_pos_sum_le_sharpPositiveCap {s : Finset A} (hcard : s.card ≤ 3)
    {f : A → ℝ} (hf : ∀ a ∈ s, 0 ≤ f a) :
    4 / (1 + ∑ a ∈ s, f a ^ 4) - 3 / (1 + ∑ a ∈ s, f a ^ 3) ≤
      sharpPositiveCap := by
  have hX : 0 ≤ ∑ a ∈ s, f a ^ 3 :=
    sum_nonneg fun a ha => pow_nonneg (hf a ha) 3
  have hY : 0 ≤ ∑ a ∈ s, f a ^ 4 :=
    sum_nonneg fun a ha => pow_nonneg (hf a ha) 4
  have hpow : (∑ a ∈ s, f a ^ 3) ^ 4 ≤ 3 * (∑ a ∈ s, f a ^ 4) ^ 3 := by
    have h := SafeAgents.Rough.Cap4.FiveFourMaxRatioM10.sum_cube_fourth_le_card_mul
      (s := s) (f := f) hf
    have hcardR : (s.card : ℝ) ≤ 3 := by exact_mod_cast hcard
    have hY3 : 0 ≤ (∑ a ∈ s, f a ^ 4) ^ 3 := by positivity
    exact h.trans (mul_le_mul_of_nonneg_right hcardR hY3)
  exact ratio_pos_le_of_power_mean_three_sharp hX hY hpow

/-- Every exponent-four coefficient on at most four actions is at most
`1507887 / 1250000`. -/
lemma menuCoeff_four_le_sharpPositiveCap {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 4) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a : A}
    (ha : a ∈ t) : menuCoeff t 4 q a ≤ sharpPositiveCap := by
  classical
  rw [SafeAgents.Rough.Cap3.ExponentFourSharpM8.menuCoeff_four_eq_normalized_erase
    ht hq ha]
  have hcardErase : (t.erase a).card ≤ 3 := by
    rw [Finset.card_erase_of_mem ha]
    omega
  have hratio (b : A) (hb : b ∈ t.erase a) : 0 ≤ q a / q b :=
    (div_pos (hq a ha) (hq b (Finset.mem_erase.1 hb).2)).le
  exact normalized_pos_sum_le_sharpPositiveCap hcardErase hratio

/-- The sharpened ordered sign-case estimate for the absolute coefficient
sum on at most four actions. -/
lemma sum_abs_menuCoeff_four_le_sharpAbsCap {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 4) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) :
    (∑ a ∈ t, |menuCoeff t 4 q a|) ≤ sharpAbsCap := by
  classical
  let f : A → ℝ := fun a => menuCoeff t 4 q a
  let n : Finset A := t.filter fun a => f a < 0
  let p : Finset A := t.filter fun a => ¬ f a < 0
  change (∑ a ∈ t, |f a|) ≤ sharpAbsCap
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
  by_cases hp1 : p.card = 1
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
    have hfa : f a ≤ sharpPositiveCap := by
      dsimp [f]
      exact menuCoeff_four_le_sharpPositiveCap ht hcard hq hat
    have hcap : 2 * sharpPositiveCap - 1 = sharpAbsCap := by
      norm_num [sharpPositiveCap, sharpAbsCap]
    linarith
  · have hp2 : 2 ≤ p.card := by omega
    have hn_le : n.card ≤ 2 := by omega
    by_cases hn1 : n.card ≤ 1
    · have hneg_sum : (∑ b ∈ n, -f b) ≤ (n.card : ℝ) * (3 / 28) := by
        calc
          (∑ b ∈ n, -f b) ≤ ∑ _b ∈ n, (3 / 28 : ℝ) := by
            apply sum_le_sum
            intro b hb
            have hb' := Finset.mem_filter.1 hb
            dsimp [f]
            exact SafeAgents.Rough.Cap4.FiveFourMaxRatioM10.neg_menuCoeff_four_le_three_twentyEighth_any
              ht hq hb'.1
          _ = (n.card : ℝ) * (3 / 28) := by simp [nsmul_eq_mul]
      have hncardR : (n.card : ℝ) ≤ 1 := by exact_mod_cast hn1
      have hmul : (n.card : ℝ) * (3 / 28 : ℝ) ≤ 1 * (3 / 28 : ℝ) :=
        mul_le_mul_of_nonneg_right hncardR (by norm_num)
      rw [habs]
      have hcap : 1 + 2 * (1 * (3 / 28 : ℝ)) ≤ sharpAbsCap := by
        norm_num [sharpAbsCap]
      linarith
    · have hn2 : n.card = 2 := by omega
      obtain ⟨b, hbp, c, hcp, hbc⟩ := Finset.one_lt_card.1 hp2
      have hb_t : b ∈ t := (Finset.mem_filter.1 hbp).1
      have hc_t : c ∈ t := (Finset.mem_filter.1 hcp).1
      have hb_nonneg : 0 ≤ f b := le_of_not_gt (Finset.mem_filter.1 hbp).2
      have hc_nonneg : 0 ≤ f c := le_of_not_gt (Finset.mem_filter.1 hcp).2
      have hneg_sum : (∑ x ∈ n, -f x) ≤ (n.card : ℝ) * (1 / 10) := by
        calc
          (∑ x ∈ n, -f x) ≤ ∑ _x ∈ n, (1 / 10 : ℝ) := by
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
              SafeAgents.Rough.Cap4.FiveFourMaxRatioM10.le_of_menuCoeff_four_neg_of_nonneg
                ht hq hx_t hb_t hx_neg hb_nonneg
            have hcq : q c ≤ q x :=
              SafeAgents.Rough.Cap4.FiveFourMaxRatioM10.le_of_menuCoeff_four_neg_of_nonneg
                ht hq hx_t hc_t hx_neg hc_nonneg
            dsimp [f]
            exact SafeAgents.Rough.Cap4.FiveFourMaxRatioM10.neg_menuCoeff_four_le_one_tenth_of_two_smaller
              ht hq hx_t hb_t hc_t hbx hcx hbc hbq hcq
          _ = (n.card : ℝ) * (1 / 10) := by simp [nsmul_eq_mul]
      have hncardR : (n.card : ℝ) = 2 := by exact_mod_cast hn2
      have hmul : (n.card : ℝ) * (1 / 10 : ℝ) = 1 / 5 := by
        rw [hncardR]
        norm_num
      rw [habs]
      have hcap : 1 + 2 * (1 / 5 : ℝ) ≤ sharpAbsCap := by
        norm_num [sharpAbsCap]
      linarith

/-- The improved `882887 / 625000` cap as a canonical four-action menu
bound. -/
lemma menuMeanBound_fin_four_four_sharpAbsCap :
    MenuMeanBound (Fin 4) 4 4 sharpAbsCap := by
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_four_le_sharpAbsCap ht hcard hq

/-- The same improved cap uniformly over all action types. -/
lemma universalMenuBound_four_four_sharpAbsCap :
    UniversalMenuBound 4 4 sharpAbsCap := by
  classical
  intro Ar
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_four_le_sharpAbsCap ht hcard hq

/-- Upper bound for the four-action exponent-four sharp constant. -/
lemma sharpMenuConstant_four_four_le_sharpAbsCap :
    sharpMenuConstant 4 4 ≤ sharpAbsCap :=
  sharpMenuConstant_le_of_bound (by norm_num) universalMenuBound_four_four_sharpAbsCap

/-- Explicit-fraction form of the improved canonical finite menu cap. -/
lemma menuMeanBound_fin_four_four_882887_625000 :
    MenuMeanBound (Fin 4) 4 4 (882887 / 625000) := by
  change MenuMeanBound (Fin 4) 4 4 sharpAbsCap
  exact menuMeanBound_fin_four_four_sharpAbsCap

/-- Explicit-fraction form of the improved universal cap. -/
lemma universalMenuBound_four_four_882887_625000 :
    UniversalMenuBound 4 4 (882887 / 625000) := by
  change UniversalMenuBound 4 4 sharpAbsCap
  exact universalMenuBound_four_four_sharpAbsCap

/-- Explicit-fraction upper bound for the sharp constant. -/
lemma sharpMenuConstant_four_four_le_882887_625000 :
    sharpMenuConstant 4 4 ≤ 882887 / 625000 := by
  change sharpMenuConstant 4 4 ≤ sharpAbsCap
  exact sharpMenuConstant_four_four_le_sharpAbsCap

/-- The improved cap is strictly below the previous `883 / 625` cap. -/
lemma sharpAbsCap_lt_883_625 : sharpAbsCap < 883 / 625 := by
  norm_num [sharpAbsCap]

/-- Exact rational bracket for the four-action exponent-four sharp
constant, with the improved upper endpoint. -/
theorem sharpMenuConstant_four_four_sharp_bracket :
    SafeAgents.Rough.Cap4.FourFourOrderedM8.orderedWitnessValue ≤
        sharpMenuConstant 4 4 ∧
      sharpMenuConstant 4 4 ≤ sharpAbsCap :=
  ⟨SafeAgents.Rough.Cap4.FourFourOrderedM8.orderedWitnessValue_le_sharpMenuConstant
      (by norm_num),
    sharpMenuConstant_four_four_le_sharpAbsCap⟩

/-- The improved bracket has positive width below `10⁻⁷`. -/
lemma sharp_bracket_width_certificate :
    0 < sharpAbsCap - SafeAgents.Rough.Cap4.FourFourOrderedM8.orderedWitnessValue ∧
      sharpAbsCap - SafeAgents.Rough.Cap4.FourFourOrderedM8.orderedWitnessValue <
        1 / 10000000 := by
  norm_num [sharpAbsCap, SafeAgents.Rough.Cap4.FourFourOrderedM8.orderedWitnessValue]

end SafeAgents.Rough.Cap4.FourFourSharpenM3
