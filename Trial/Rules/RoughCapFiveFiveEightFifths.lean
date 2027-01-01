import Trial.Rules.RoughCapFourFourFiveCap

namespace SafeAgents.Rough.Cap4.FiveFiveScalar.M7

open scoped Real
open Finset Set
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.FiniteMenuCap
open SafeAgents.Rough.Cap3.SharpBudget
open SafeAgents.Rough.Cap3.Bridge

/-- A short exact certificate for the sharper four-ratio scalar polynomial. -/
lemma positive_keyPoly_nonneg {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ 3 - 148 * t ^ 4 + 212 * t ^ 5 + 208 * t ^ 9 := by
  have hcert : 3 - 148 * t ^ 4 + 212 * t ^ 5 + 208 * t ^ 9 =
      3003 / 81920 + (68 / 45) * t ^ 5 +
        (2368 / 45) * (t - 9 / 16) ^ 2 *
          ((9 / 16) ^ 3 + 2 * (9 / 16) ^ 2 * t + 3 * (9 / 16) * t ^ 2 + 4 * t ^ 3) +
        208 * t ^ 9 := by
    ring
  rw [hcert]
  positivity

/-- The equalized four-ratio positive scalar is at most `13 / 10`. -/
lemma orderedNormFiveFour_le_thirteen_tenths {t : ℝ} (ht : 0 ≤ t) :
    5 / (1 + 4 * t ^ 5) - 4 / (1 + 4 * t ^ 4) ≤ 13 / 10 := by
  have h₅ : 0 < 1 + 4 * t ^ 5 := by positivity
  have h₄ : 0 < 1 + 4 * t ^ 4 := by positivity
  have hg : 5 / (1 + 4 * t ^ 5) - 4 / (1 + 4 * t ^ 4) =
      (1 + 20 * t ^ 4 - 16 * t ^ 5) / ((1 + 4 * t ^ 5) * (1 + 4 * t ^ 4)) := by
    field_simp [h₅.ne', h₄.ne']
    ring
  rw [hg, div_le_iff₀ (mul_pos h₅ h₄)]
  have hpoly := positive_keyPoly_nonneg ht
  have hid : (13 / 10 : ℝ) * ((1 + 4 * t ^ 5) * (1 + 4 * t ^ 4)) -
      (1 + 20 * t ^ 4 - 16 * t ^ 5) =
      (3 - 148 * t ^ 4 + 212 * t ^ 5 + 208 * t ^ 9) / 10 := by
    ring
  have hnonneg : 0 ≤ (13 / 10 : ℝ) * ((1 + 4 * t ^ 5) * (1 + 4 * t ^ 4)) -
      (1 + 20 * t ^ 4 - 16 * t ^ 5) := by
    rw [hid]
    exact div_nonneg hpoly (by norm_num)
  linarith

/-- Power-mean reduction for four nonnegative reciprocal ratios. -/
lemma ratio_pos_le_of_power_mean_four {X Y : ℝ} (hX : 0 ≤ X) (hY : 0 ≤ Y)
    (hpow : X ^ 5 ≤ 4 * Y ^ 4) :
    5 / (1 + Y) - 4 / (1 + X) ≤ 13 / 10 := by
  let t : ℝ := (X / 4) ^ ((4 : ℝ)⁻¹)
  have ht : 0 ≤ t := Real.rpow_nonneg (by linarith) _
  have htn : t ^ 4 = X / 4 := by
    dsimp [t]
    exact Real.rpow_inv_natCast_pow (by linarith) (by norm_num)
  have htX : 4 * t ^ 4 = X := by rw [htn]; ring
  have hpow' : (4 * t ^ 4) ^ 5 ≤ 4 * Y ^ 4 := by rwa [htX]
  have hfour : (4 * t ^ 5) ^ 4 ≤ Y ^ 4 := by
    have hid : (4 * t ^ 5) ^ 4 = (4 * t ^ 4) ^ 5 / 4 := by ring
    rw [hid]
    linarith
  have htY : 4 * t ^ 5 ≤ Y :=
    (pow_le_pow_iff_left₀ (by positivity : 0 ≤ 4 * t ^ 5) hY
      (by norm_num : 4 ≠ 0)).mp hfour
  have hcompare : 5 / (1 + Y) ≤ 5 / (1 + 4 * t ^ 5) :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
  calc
    5 / (1 + Y) - 4 / (1 + X) ≤ 5 / (1 + 4 * t ^ 5) - 4 / (1 + X) := by
      linarith
    _ = 5 / (1 + 4 * t ^ 5) - 4 / (1 + 4 * t ^ 4) := by rw [htX]
    _ ≤ 13 / 10 := orderedNormFiveFour_le_thirteen_tenths ht

variable {A : Type} [DecidableEq A]

/-- The normalized positive coefficient for at most four nonnegative ratios. -/
lemma normalized_pos_sum_le_thirteen_tenths {s : Finset A} (hcard : s.card ≤ 4)
    {f : A → ℝ} (hf : ∀ a ∈ s, 0 ≤ f a) :
    5 / (1 + ∑ a ∈ s, f a ^ 5) - 4 / (1 + ∑ a ∈ s, f a ^ 4) ≤ 13 / 10 := by
  have hX : 0 ≤ ∑ a ∈ s, f a ^ 4 :=
    sum_nonneg fun a ha => pow_nonneg (hf a ha) 4
  have hY : 0 ≤ ∑ a ∈ s, f a ^ 5 :=
    sum_nonneg fun a ha => pow_nonneg (hf a ha) 5
  have hpow : (∑ a ∈ s, f a ^ 4) ^ 5 ≤ 4 * (∑ a ∈ s, f a ^ 5) ^ 4 := by
    have h := SafeAgents.Rough.Cap4.FourFourFiveScalar.M10.sum_fourth_fifth_le_card_mul
      (s := s) (f := f) hf
    have hcardR : (s.card : ℝ) ≤ 4 := by exact_mod_cast hcard
    have hY4 : 0 ≤ (∑ a ∈ s, f a ^ 5) ^ 4 := by positivity
    exact h.trans (mul_le_mul_of_nonneg_right hcardR hY4)
  exact ratio_pos_le_of_power_mean_four hX hY hpow

/-- Every exponent-five coefficient on at most five actions is at most `13 / 10`. -/
lemma menuCoeff_five_le_thirteen_tenths {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 5) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a : A}
    (ha : a ∈ t) : menuCoeff t 5 q a ≤ 13 / 10 := by
  classical
  rw [SafeAgents.Rough.Cap3.BelowCardFive.M8.menuCoeff_five_eq_normalized_erase
    ht hq ha]
  have hcardErase : (t.erase a).card ≤ 4 := by
    rw [Finset.card_erase_of_mem ha]
    omega
  have hratio (b : A) (hb : b ∈ t.erase a) : 0 ≤ q a / q b :=
    (div_pos (hq a ha) (hq b (Finset.mem_erase.1 hb).2)).le
  exact normalized_pos_sum_le_thirteen_tenths hcardErase hratio

/-- The five-action exponent-five absolute-coefficient cap `8 / 5`. -/
lemma sum_abs_menuCoeff_five_le_eight_fifths {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 5) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) :
    (∑ a ∈ t, |menuCoeff t 5 q a|) ≤ (8 / 5 : ℝ) := by
  classical
  let f : A → ℝ := fun a => menuCoeff t 5 q a
  let n : Finset A := t.filter fun a => f a < 0
  let p : Finset A := t.filter fun a => ¬ f a < 0
  change (∑ a ∈ t, |f a|) ≤ (8 / 5 : ℝ)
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
    have hfa : f a ≤ 13 / 10 := by
      dsimp [f]
      exact menuCoeff_five_le_thirteen_tenths ht hcard hq hat
    linarith
  · have hp2 : 2 ≤ p.card := by omega
    have hn_le : n.card ≤ 3 := by omega
    have hneg_sum : (∑ b ∈ n, -f b) ≤ (n.card : ℝ) * (1 / 10) := by
      calc
        (∑ b ∈ n, -f b) ≤ ∑ _b ∈ n, (1 / 10 : ℝ) := by
          apply sum_le_sum
          intro b hb
          have hb' := Finset.mem_filter.1 hb
          dsimp [f]
          exact SafeAgents.Rough.Cap4.FourFourFiveScalar.M10.neg_menuCoeff_five_le_one_tenth_any
            ht hq hb'.1
        _ = (n.card : ℝ) * (1 / 10) := by simp [nsmul_eq_mul]
    have hncardR : (n.card : ℝ) ≤ 3 := by exact_mod_cast hn_le
    have hmul : (n.card : ℝ) * (1 / 10 : ℝ) ≤ 3 * (1 / 10 : ℝ) :=
      mul_le_mul_of_nonneg_right hncardR (by norm_num)
    rw [habs]
    linarith

/-- The explicit `8 / 5` cap as a canonical five-action exponent-five menu bound. -/
lemma menuMeanBound_fin_five_five_eight_fifths :
    MenuMeanBound (Fin 5) 5 5 (8 / 5 : ℝ) := by
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_five_le_eight_fifths ht hcard hq

/-- The same cap uniformly over all action types. -/
lemma universalMenuBound_five_five_eight_fifths :
    UniversalMenuBound 5 5 (8 / 5 : ℝ) := by
  classical
  intro Ar
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_five_le_eight_fifths ht hcard hq

/-- Upper bound for the five-action exponent-five sharp constant. -/
lemma sharpMenuConstant_five_five_le_eight_fifths :
    sharpMenuConstant 5 5 ≤ (8 / 5 : ℝ) :=
  sharpMenuConstant_le_of_bound (by norm_num) universalMenuBound_five_five_eight_fifths

/-- An exact rational bracket, using the audited exponent-five lower witness. -/
theorem sharpMenuConstant_five_five_bracket_eight_fifths :
    (646771187982277 / 488804488366149 : ℝ) ≤ sharpMenuConstant 5 5 ∧
      sharpMenuConstant 5 5 ≤ (8 / 5 : ℝ) :=
  ⟨SafeAgents.Rough.Cap3.HigherExponentWitnessM7.lowerBound_five_47_26 (by norm_num),
    sharpMenuConstant_five_five_le_eight_fifths⟩

/-- The exact bracket has width below `3 / 10`. -/
lemma sharpMenuConstant_five_five_bracket_eight_fifths_width :
    0 < (8 / 5 : ℝ) - 646771187982277 / 488804488366149 ∧
      (8 / 5 : ℝ) - 646771187982277 / 488804488366149 < 3 / 10 := by
  constructor <;> norm_num

end SafeAgents.Rough.Cap4.FiveFiveScalar.M7
