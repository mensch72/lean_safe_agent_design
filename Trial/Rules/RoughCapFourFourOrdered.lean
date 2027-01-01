import Trial.Rules.RoughCapFiveFourCap
import Trial.Rules.RoughCapThreeFourUltra

/-!
# Four-action exponent-four cap by ordered sign cases

For a menu with at most four entries, the exponent-four coefficients are split
according to the number of nonnegative entries.  If there is only one, the
absolute sum is twice that coefficient minus one.  A three-ratio power-mean
reduction bounds the positive coefficient by `754 / 625`.  If there are at
least two nonnegative entries, there are at most two negative entries; the
one-negative case uses the universal `3 / 28` estimate, and the two-negative
case uses the two-smaller-entry `1 / 10` estimate.  The resulting cap is
`883 / 625`.
-/

namespace SafeAgents.Rough.Cap4.FourFourOrderedM8

open scoped Real
open Finset Set
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.FiniteMenuCap
open SafeAgents.Rough.Cap3.SharpBudget
open SafeAgents.Rough.Cap3.Bridge

variable {A : Type} [DecidableEq A]

/-- The positive scalar obtained by equalizing three reciprocal ratios. -/
noncomputable def orderedNormFour (t : ℝ) : ℝ :=
  4 / (1 + 3 * t ^ 4) - 3 / (1 + 3 * t ^ 3)

/-- Exact positive-coefficient cap for three reciprocal ratios. -/
noncomputable def orderedPositiveCap : ℝ := 754 / 625

/-- Resulting absolute-coefficient cap on at most four actions. -/
noncomputable def orderedAbsCap : ℝ := 883 / 625

/-- A square-plus-linear certificate for the scalar cap polynomial. -/
lemma ordered_keyPoly_nonneg {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ 2262 * t ^ 7 + 2629 * t ^ 4 - 1746 * t ^ 3 + 43 := by
  have hcert : 2262 * t ^ 7 + 2629 * t ^ 4 - 1746 * t ^ 3 + 43 =
      (2262 * t ^ 5 + (4988841 / 2500) * t ^ 4 +
        (66017332953 / 50000000) * t ^ 3 +
        (425692485218561 / 125000000000) * t ^ 2 +
        (1001468477299072571 / 1000000000000000) * t +
        5522057156448627332043 / 25000000000000000000) *
        (t - 4411 / 10000) ^ 2 +
        (3711234387838710497237 / 500000000000000000000000) * t +
        57770149494417441998580397 / 2500000000000000000000000000 := by
    ring
  rw [hcert]
  positivity

/-- The equalized three-ratio scalar is at most `754 / 625`. -/
lemma orderedNormFour_le_cap {t : ℝ} (ht : 0 ≤ t) :
    orderedNormFour t ≤ orderedPositiveCap := by
  have h₃ : 0 < 1 + 3 * t ^ 3 := by positivity
  have h₄ : 0 < 1 + 3 * t ^ 4 := by positivity
  have hg : orderedNormFour t =
      (1 + 12 * t ^ 3 - 9 * t ^ 4) / ((1 + 3 * t ^ 4) * (1 + 3 * t ^ 3)) := by
    unfold orderedNormFour
    field_simp [h₃.ne', h₄.ne']
    ring
  rw [hg, div_le_iff₀ (mul_pos h₄ h₃)]
  have hpoly := ordered_keyPoly_nonneg ht
  dsimp [orderedPositiveCap] at *
  nlinarith [hpoly]

/-- Power-mean propagation from three equal ratios to arbitrary aggregates. -/
lemma ratio_pos_le_of_power_mean_three {X Y : ℝ} (hX : 0 ≤ X) (hY : 0 ≤ Y)
    (hpow : X ^ 4 ≤ 3 * Y ^ 3) :
    4 / (1 + Y) - 3 / (1 + X) ≤ orderedPositiveCap := by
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
    _ = orderedNormFour t := rfl
    _ ≤ orderedPositiveCap := orderedNormFour_le_cap ht

/-- The normalized positive coefficient for at most three nonnegative ratios. -/
lemma normalized_pos_sum_le_orderedPositiveCap {s : Finset A} (hcard : s.card ≤ 3)
    {f : A → ℝ} (hf : ∀ a ∈ s, 0 ≤ f a) :
    4 / (1 + ∑ a ∈ s, f a ^ 4) - 3 / (1 + ∑ a ∈ s, f a ^ 3) ≤
      orderedPositiveCap := by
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
  exact ratio_pos_le_of_power_mean_three hX hY hpow

/-- Every exponent-four coefficient on at most four actions is at most
`754 / 625`. -/
lemma menuCoeff_four_le_orderedPositiveCap {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 4) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a : A}
    (ha : a ∈ t) : menuCoeff t 4 q a ≤ orderedPositiveCap := by
  classical
  rw [SafeAgents.Rough.Cap3.ExponentFourSharpM8.menuCoeff_four_eq_normalized_erase
    ht hq ha]
  have hcardErase : (t.erase a).card ≤ 3 := by
    rw [Finset.card_erase_of_mem ha]
    omega
  have hratio (b : A) (hb : b ∈ t.erase a) : 0 ≤ q a / q b :=
    (div_pos (hq a ha) (hq b (Finset.mem_erase.1 hb).2)).le
  exact normalized_pos_sum_le_orderedPositiveCap hcardErase hratio

/-- The ordered sign-case estimate for the absolute coefficient sum on at most
four actions. -/
lemma sum_abs_menuCoeff_four_le_orderedAbsCap {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 4) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) :
    (∑ a ∈ t, |menuCoeff t 4 q a|) ≤ orderedAbsCap := by
  classical
  let f : A → ℝ := fun a => menuCoeff t 4 q a
  let n : Finset A := t.filter fun a => f a < 0
  let p : Finset A := t.filter fun a => ¬ f a < 0
  change (∑ a ∈ t, |f a|) ≤ orderedAbsCap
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
    have hfa : f a ≤ orderedPositiveCap := by
      dsimp [f]
      exact menuCoeff_four_le_orderedPositiveCap ht hcard hq hat
    have hcap : 2 * orderedPositiveCap - 1 = orderedAbsCap := by
      norm_num [orderedPositiveCap, orderedAbsCap]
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
            exact SafeAgents.Rough.Cap4.FiveFourMaxRatioM10.neg_menuCoeff_four_le_three_twentyEighth_any ht hq hb'.1
          _ = (n.card : ℝ) * (3 / 28) := by simp [nsmul_eq_mul]
      have hncardR : (n.card : ℝ) ≤ 1 := by exact_mod_cast hn1
      have hmul : (n.card : ℝ) * (3 / 28 : ℝ) ≤ 1 * (3 / 28 : ℝ) :=
        mul_le_mul_of_nonneg_right hncardR (by norm_num)
      rw [habs]
      have hcap : 1 + 2 * (1 * (3 / 28 : ℝ)) ≤ orderedAbsCap := by
        norm_num [orderedAbsCap]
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
              SafeAgents.Rough.Cap4.FiveFourMaxRatioM10.le_of_menuCoeff_four_neg_of_nonneg ht hq hx_t hb_t hx_neg hb_nonneg
            have hcq : q c ≤ q x :=
              SafeAgents.Rough.Cap4.FiveFourMaxRatioM10.le_of_menuCoeff_four_neg_of_nonneg ht hq hx_t hc_t hx_neg hc_nonneg
            dsimp [f]
            exact SafeAgents.Rough.Cap4.FiveFourMaxRatioM10.neg_menuCoeff_four_le_one_tenth_of_two_smaller ht hq hx_t hb_t hc_t
                hbx hcx hbc hbq hcq
          _ = (n.card : ℝ) * (1 / 10) := by simp [nsmul_eq_mul]
      have hncardR : (n.card : ℝ) = 2 := by exact_mod_cast hn2
      have hmul : (n.card : ℝ) * (1 / 10 : ℝ) = 1 / 5 := by
        rw [hncardR]
        norm_num
      rw [habs]
      have hcap : 1 + 2 * (1 / 5 : ℝ) ≤ orderedAbsCap := by
        norm_num [orderedAbsCap]
      linarith

/-- The explicit `883 / 625` cap as a canonical four-action menu bound. -/
lemma menuMeanBound_fin_four_four_orderedAbsCap :
    MenuMeanBound (Fin 4) 4 4 orderedAbsCap := by
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_four_le_orderedAbsCap ht hcard hq

/-- The same explicit cap uniformly over all action types. -/
lemma universalMenuBound_four_four_orderedAbsCap :
    UniversalMenuBound 4 4 orderedAbsCap := by
  classical
  intro Ar
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_four_le_orderedAbsCap ht hcard hq

/-- Upper bound for the four-action exponent-four sharp constant. -/
lemma sharpMenuConstant_four_four_le_orderedAbsCap :
    sharpMenuConstant 4 4 ≤ orderedAbsCap :=
  sharpMenuConstant_le_of_bound (by norm_num) universalMenuBound_four_four_orderedAbsCap

/-- Explicit-fraction form of the canonical finite menu cap. -/
lemma menuMeanBound_fin_four_four_883_625 :
    MenuMeanBound (Fin 4) 4 4 (883 / 625) := by
  change MenuMeanBound (Fin 4) 4 4 orderedAbsCap
  exact menuMeanBound_fin_four_four_orderedAbsCap

/-- Explicit-fraction form of the universal cap. -/
lemma universalMenuBound_four_four_883_625 :
    UniversalMenuBound 4 4 (883 / 625) := by
  change UniversalMenuBound 4 4 orderedAbsCap
  exact universalMenuBound_four_four_orderedAbsCap

/-- Explicit-fraction upper bound for the sharp constant. -/
lemma sharpMenuConstant_four_four_le_883_625 :
    sharpMenuConstant 4 4 ≤ 883 / 625 := by
  change sharpMenuConstant 4 4 ≤ orderedAbsCap
  exact sharpMenuConstant_four_four_le_orderedAbsCap

/-! ## A symmetric rational witness and budget separation -/

/-- A rational ratio close to the symmetric four-entry maximizer. -/
noncomputable def orderedWitnessR : ℝ := 2267 / 1000

/-- The symmetric four-entry witness `(1, r, r, r)`. -/
noncomputable def orderedWitnessQ : Fin 4 → ℝ :=
  fun i => if i = 0 then 1 else orderedWitnessR

/-- Exact absolute-coefficient sum at the symmetric rational witness. -/
noncomputable def orderedWitnessValue : ℝ :=
  608715472565278952487923 / 430912662817900952487923

lemma orderedWitnessR_pos : 0 < orderedWitnessR := by
  norm_num [orderedWitnessR]

lemma orderedWitnessQ_pos : ∀ i, 0 < orderedWitnessQ i := by
  intro i
  fin_cases i <;> norm_num [orderedWitnessQ, orderedWitnessR]

/-- Exact rational evaluation of all four exponent-four coefficients. -/
lemma coeffSum_orderedWitnessQ :
    (∑ a : Fin 4, |menuCoeff (Finset.univ : Finset (Fin 4)) 4 orderedWitnessQ a|) =
      orderedWitnessValue := by
  norm_num [orderedWitnessQ, orderedWitnessR, orderedWitnessValue, menuCoeff,
    menuDenWeight, menuNumWeight, Fin.sum_univ_four, Real.rpow_neg, Real.rpow_natCast]

/-- The symmetric witness lower-bounds every sharp constant with budget at
least four. -/
theorem orderedWitnessValue_le_sharpMenuConstant {K : ℕ} (hK : 4 ≤ K) :
    orderedWitnessValue ≤ sharpMenuConstant K 4 := by
  apply le_sharpMenuConstant_of_lowerBound (by norm_num : (1 : ℝ) ≤ 4)
  intro d hd
  have h4 : MenuMeanBound (Fin 4) 4 4 d :=
    SafeAgents.Rough.MenuNormalize.menuMeanBound_of_embedding (Fin.castLEEmb hK)
      (SafeAgents.Rough.MenuNormalize.menuMeanBound_mono_budget hK (hd (Fin K)))
  have hle := SafeAgents.Rough.Cap3.Bridge.coeffSum_le_of_menuMeanBound
    (t := (Finset.univ : Finset (Fin 4))) (by exact ⟨0, by simp⟩) (by simp)
    (q := orderedWitnessQ) (fun a _ => orderedWitnessQ_pos a) h4
  rwa [coeffSum_orderedWitnessQ] at hle

/-- Exact rational bracket for the four-action exponent-four sharp constant. -/
theorem sharpMenuConstant_four_four_ordered_bracket :
    orderedWitnessValue ≤ sharpMenuConstant 4 4 ∧
      sharpMenuConstant 4 4 ≤ orderedAbsCap :=
  ⟨orderedWitnessValue_le_sharpMenuConstant (by norm_num),
    sharpMenuConstant_four_four_le_orderedAbsCap⟩

/-- The bracket has positive width below `1 / 5000`. -/
lemma ordered_bracket_width_certificate :
    0 < orderedAbsCap - orderedWitnessValue ∧
      orderedAbsCap - orderedWitnessValue < 1 / 5000 := by
  norm_num [orderedAbsCap, orderedWitnessValue]

/-- The classified three-action cap lies strictly below the new four-entry
witness. -/
lemma threeActionCap_lt_orderedWitnessValue :
    SafeAgents.Rough.Cap4.ThreeActionFourUltraM10.fourCap < orderedWitnessValue := by
  norm_num [SafeAgents.Rough.Cap4.ThreeActionFourUltraM10.fourCap,
    SafeAgents.Rough.Cap4.ThreeActionFourUltraM10.fourMaxUpper, orderedWitnessValue]

/-- Strict budget separation at exponent four, extending the formerly
non-strict monotonicity statement. -/
theorem sharpMenuConstant_three_four_lt_of_four_le {K : ℕ} (hK : 4 ≤ K) :
    sharpMenuConstant 3 4 < sharpMenuConstant K 4 :=
  (SafeAgents.Rough.Cap4.ThreeActionFourUltraM10.sharpMenuConstant_three_four_le_fourCap.trans_lt
    threeActionCap_lt_orderedWitnessValue).trans_le
      (orderedWitnessValue_le_sharpMenuConstant hK)

end SafeAgents.Rough.Cap4.FourFourOrderedM8
