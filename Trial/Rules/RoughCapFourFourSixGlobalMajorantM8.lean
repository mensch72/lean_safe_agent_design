import Trial.Rules.RoughCapFourFourSixCap
import Trial.Rules.RoughCapFourFourSixSymmetricMax

/-!
# A sharper four-action exponent-six global majorant

The positive three-ratio envelope is bounded by `5 / 4` using a new exact
square-plus-linear certificate.  The universal negative-part bound is rounded
up from `(5 / 6) ^ 11` to `13459 / 100000`.  The two sign cases therefore
give the absolute-coefficient cap `38459 / 25000`, strictly below `77 / 50`.
-/

namespace SafeAgents.Rough.Cap4.FourFourSixGlobalMajorant.M8

open scoped Real
open Finset Set
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.FiniteMenuCap
open SafeAgents.Rough.Cap3.SharpBudget
open SafeAgents.Rough.Cap3.Bridge

/-- The sharpened rational positive-coefficient cap. -/
noncomputable def positiveCapM8 : ℝ := 5 / 4

/-- A rational upper bound for the exact universal negative-part constant. -/
noncomputable def negativeCapM8 : ℝ := 13459 / 100000

/-- The resulting absolute-coefficient cap. -/
noncomputable def absCapM8 : ℝ := 38459 / 25000

/-- The equalized three-ratio positive scalar. -/
noncomputable def orderedNormSixM8 (t : ℝ) : ℝ :=
  6 / (1 + 3 * t ^ 6) - 5 / (1 + 3 * t ^ 5)

set_option maxHeartbeats 4000000 in
/-- Exact square-plus-nonnegative-linear certificate for the sharpened
positive-scalar polynomial.  Every coefficient in the displayed factor and
in the residual linear polynomial is positive. -/
lemma positive_keyPoly_nonneg_m8 {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ 45 * t ^ 11 + 75 * t ^ 6 - 57 * t ^ 5 + 1 := by
  have hcert :
      45 * t ^ 11 + 75 * t ^ 6 - 57 * t ^ 5 + 1 =
        (45 * t ^ 9 + (531 / 10) * t ^ 8 +
          (93987 / 2000) * t ^ 7 + (1848411 / 50000) * t ^ 6 +
          (109056249 / 4000000) * t ^ 5 +
          (94302956073 / 1000000000) * t ^ 4 +
          (8957373619383 / 200000000000) * t ^ 3 +
          (50054113363371 / 2500000000000) * t ^ 2 +
          (16070465445950001 / 2000000000000000) * t +
          50240797367894451 / 20000000000000000) *
          (t - 59 / 100) ^ 2 +
        (3342850676763498699 / 20000000000000000000) * t +
        25111784362359416069 / 200000000000000000000 := by
    ring
  rw [hcert]
  positivity

/-- The equalized three-ratio positive scalar is at most `5 / 4`. -/
lemma orderedNormSix_le_positiveCap_m8 {t : ℝ} (ht : 0 ≤ t) :
    orderedNormSixM8 t ≤ positiveCapM8 := by
  have h₆ : 0 < 1 + 3 * t ^ 6 := by positivity
  have h₅ : 0 < 1 + 3 * t ^ 5 := by positivity
  have hg : orderedNormSixM8 t =
      (1 + 18 * t ^ 5 - 15 * t ^ 6) / ((1 + 3 * t ^ 6) * (1 + 3 * t ^ 5)) := by
    unfold orderedNormSixM8
    field_simp [h₆.ne', h₅.ne']
    ring
  rw [hg, div_le_iff₀ (mul_pos h₆ h₅)]
  have hpoly := positive_keyPoly_nonneg_m8 ht
  have hid : positiveCapM8 * ((1 + 3 * t ^ 6) * (1 + 3 * t ^ 5)) -
      (1 + 18 * t ^ 5 - 15 * t ^ 6) =
      (45 * t ^ 11 + 75 * t ^ 6 - 57 * t ^ 5 + 1) / 4 := by
    dsimp [positiveCapM8]
    ring
  have hnonneg : 0 ≤ positiveCapM8 * ((1 + 3 * t ^ 6) * (1 + 3 * t ^ 5)) -
      (1 + 18 * t ^ 5 - 15 * t ^ 6) := by
    rw [hid]
    exact div_nonneg hpoly (by norm_num)
  linarith

variable {A : Type} [DecidableEq A]

/-- Propagate the sharpened equal-ratio scalar bound through the three-term
power mean. -/
lemma ratio_pos_six_le_of_power_mean_three_m8 {X Y : ℝ} (hX : 0 ≤ X) (hY : 0 ≤ Y)
    (hpow : X ^ 6 ≤ 3 * Y ^ 5) :
    6 / (1 + Y) - 5 / (1 + X) ≤ positiveCapM8 := by
  let t : ℝ := (X / 3) ^ ((5 : ℝ)⁻¹)
  have ht : 0 ≤ t := Real.rpow_nonneg (by linarith) _
  have htn : t ^ 5 = X / 3 := by
    dsimp [t]
    exact Real.rpow_inv_natCast_pow (by linarith) (by norm_num)
  have htX : 3 * t ^ 5 = X := by rw [htn]; ring
  have hpow' : (3 * t ^ 5) ^ 6 ≤ 3 * Y ^ 5 := by rwa [htX]
  have hfifth : (3 * t ^ 6) ^ 5 ≤ Y ^ 5 := by
    have hid : (3 * t ^ 6) ^ 5 = (3 * t ^ 5) ^ 6 / 3 := by ring
    rw [hid]
    linarith
  have htY : 3 * t ^ 6 ≤ Y :=
    (pow_le_pow_iff_left₀ (by positivity : 0 ≤ 3 * t ^ 6) hY
      (by norm_num : 5 ≠ 0)).mp hfifth
  have hcompare : 6 / (1 + Y) ≤ 6 / (1 + 3 * t ^ 6) :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
  calc
    6 / (1 + Y) - 5 / (1 + X) ≤ 6 / (1 + 3 * t ^ 6) - 5 / (1 + X) := by
      linarith
    _ = 6 / (1 + 3 * t ^ 6) - 5 / (1 + 3 * t ^ 5) := by rw [htX]
    _ = orderedNormSixM8 t := rfl
    _ ≤ positiveCapM8 := orderedNormSix_le_positiveCap_m8 ht

/-- The normalized positive coefficient for at most three nonnegative ratios. -/
lemma normalized_pos_sum_le_positiveCap_m8 {s : Finset A} (hcard : s.card ≤ 3)
    {f : A → ℝ} (hf : ∀ a ∈ s, 0 ≤ f a) :
    6 / (1 + ∑ a ∈ s, f a ^ 6) - 5 / (1 + ∑ a ∈ s, f a ^ 5) ≤ positiveCapM8 := by
  have hX : 0 ≤ ∑ a ∈ s, f a ^ 5 :=
    sum_nonneg fun a ha => pow_nonneg (hf a ha) 5
  have hY : 0 ≤ ∑ a ∈ s, f a ^ 6 :=
    sum_nonneg fun a ha => pow_nonneg (hf a ha) 6
  have hpow : (∑ a ∈ s, f a ^ 5) ^ 6 ≤ 3 * (∑ a ∈ s, f a ^ 6) ^ 5 := by
    have h := SafeAgents.Rough.Cap4.FourFourSixCap.M7.sum_fifth_sixth_le_card_mul
      (s := s) (f := f) hf
    have hcardR : (s.card : ℝ) ≤ 3 := by exact_mod_cast hcard
    have hY5 : 0 ≤ (∑ a ∈ s, f a ^ 6) ^ 5 := by positivity
    exact h.trans (mul_le_mul_of_nonneg_right hcardR hY5)
  exact ratio_pos_six_le_of_power_mean_three_m8 hX hY hpow

/-- Every exponent-six coefficient on at most four actions is at most `5 / 4`. -/
lemma menuCoeff_six_le_positiveCap_m8 {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 4) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a : A}
    (ha : a ∈ t) : menuCoeff t 6 q a ≤ positiveCapM8 := by
  classical
  rw [SafeAgents.Rough.Cap3.BelowCardSix.M9.menuCoeff_six_eq_normalized_erase
    ht hq ha]
  have hcardErase : (t.erase a).card ≤ 3 := by
    rw [Finset.card_erase_of_mem ha]
    omega
  have hratio (b : A) (hb : b ∈ t.erase a) : 0 ≤ q a / q b :=
    (div_pos (hq a ha) (hq b (Finset.mem_erase.1 hb).2)).le
  exact normalized_pos_sum_le_positiveCap_m8 hcardErase hratio

/-- The exponent-six negative part is at most `13459 / 100000` on every
nonempty menu, without any cardinality restriction. -/
lemma neg_menuCoeff_six_le_negativeCap_m8 {t : Finset A} (ht : t.Nonempty)
    {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a : A} (ha : a ∈ t) :
    -menuCoeff t 6 q a ≤ negativeCapM8 := by
  obtain ⟨a₀, ha₀, hmin⟩ := Finset.exists_min_image t q ht
  apply (SafeAgents.Rough.Cap3.BelowCardSix.M9.neg_menuCoeff_six_le
    ht hq ha₀ hmin ha).trans
  norm_num [negativeCapM8]

/-- The sharpened ordered sign-case estimate for the absolute coefficient sum
on at most four actions. -/
lemma sum_abs_menuCoeff_six_le_absCap_m8 {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 4) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) :
    (∑ a ∈ t, |menuCoeff t 6 q a|) ≤ absCapM8 := by
  classical
  let f : A → ℝ := fun a => menuCoeff t 6 q a
  let n : Finset A := t.filter fun a => f a < 0
  let p : Finset A := t.filter fun a => ¬ f a < 0
  change (∑ a ∈ t, |f a|) ≤ absCapM8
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
    have hfa : f a ≤ positiveCapM8 := by
      dsimp [f]
      exact menuCoeff_six_le_positiveCap_m8 ht hcard hq hat
    have hcap : 2 * positiveCapM8 - 1 ≤ absCapM8 := by
      norm_num [positiveCapM8, absCapM8]
    linarith
  · have hp2 : 2 ≤ p.card := by omega
    have hn_le : n.card ≤ 2 := by omega
    have hneg_sum : (∑ b ∈ n, -f b) ≤ (n.card : ℝ) * negativeCapM8 := by
      calc
        (∑ b ∈ n, -f b) ≤ ∑ _b ∈ n, negativeCapM8 := by
          apply sum_le_sum
          intro b hb
          have hb' := Finset.mem_filter.1 hb
          dsimp [f]
          exact neg_menuCoeff_six_le_negativeCap_m8 ht hq hb'.1
        _ = (n.card : ℝ) * negativeCapM8 := by simp [nsmul_eq_mul]
    have hncardR : (n.card : ℝ) ≤ 2 := by exact_mod_cast hn_le
    have hB : 0 ≤ negativeCapM8 := by norm_num [negativeCapM8]
    have hmul : (n.card : ℝ) * negativeCapM8 ≤ 2 * negativeCapM8 :=
      mul_le_mul_of_nonneg_right hncardR hB
    rw [habs]
    have hcap : 1 + 2 * (2 * negativeCapM8) ≤ absCapM8 := by
      norm_num [negativeCapM8, absCapM8]
    linarith

/-- The explicit `38459 / 25000` cap as a canonical four-action menu bound. -/
lemma menuMeanBound_fin_four_six_absCap_m8 :
    MenuMeanBound (Fin 4) 4 6 absCapM8 := by
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_six_le_absCap_m8 ht hcard hq

/-- Explicit-fraction form of the sharpened canonical finite menu cap. -/
lemma menuMeanBound_fin_four_six_38459_25000 :
    MenuMeanBound (Fin 4) 4 6 (38459 / 25000) := by
  change MenuMeanBound (Fin 4) 4 6 absCapM8
  exact menuMeanBound_fin_four_six_absCap_m8

/-- The same cap uniformly over all action types. -/
lemma universalMenuBound_four_six_absCap_m8 :
    UniversalMenuBound 4 6 absCapM8 := by
  classical
  intro Ar
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_six_le_absCap_m8 ht hcard hq

/-- Upper bound for the four-action exponent-six sharp constant. -/
lemma sharpMenuConstant_four_six_le_absCap_m8 :
    sharpMenuConstant 4 6 ≤ absCapM8 :=
  sharpMenuConstant_le_of_bound (by norm_num) universalMenuBound_four_six_absCap_m8

/-- The new cap is strictly below the audited `77 / 50` cap. -/
lemma absCap_m8_lt_77_50 : absCapM8 < (77 / 50 : ℝ) := by
  norm_num [absCapM8]

/-- The sharp constant itself is strictly below the old cap. -/
lemma sharpMenuConstant_four_six_lt_77_50_m8 :
    sharpMenuConstant 4 6 < (77 / 50 : ℝ) :=
  sharpMenuConstant_four_six_le_absCap_m8.trans_lt absCap_m8_lt_77_50

/-- A sharp-constant bracket using the committed high-precision symmetric
witness and the new upper cap. -/
theorem sharpMenuConstant_four_six_bracket_m8 :
    SafeAgents.Rough.Cap4.FourFourSixSymmetricMax.M7.fourSixSymWitnessValue ≤
      sharpMenuConstant 4 6 ∧ sharpMenuConstant 4 6 ≤ absCapM8 := by
  constructor
  · exact SafeAgents.Rough.Cap4.FourFourSixSymmetricMax.M7.fourSixSymWitnessValue_le_sharpMenuConstant
      (K := 4) (by norm_num)
  · exact sharpMenuConstant_four_six_le_absCap_m8

end SafeAgents.Rough.Cap4.FourFourSixGlobalMajorant.M8
