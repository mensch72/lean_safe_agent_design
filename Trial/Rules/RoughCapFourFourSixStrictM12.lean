import Trial.Rules.RoughCapFourFourSixStrictM8

/-!
# Four-action exponent six: strict positive-scalar tightening below `7092449 / 5000000`

This file strictly strengthens the explicit cap `7092449 / 5000000` of
`RoughCapFourFourSixStrictM8` to `70924423 / 50000000 = 1.41848846`.
The one-nonnegative sign case uses the reduced equalized three-ratio
scalar bound `120924423 / 100000000 = 1.20924423`.  The shift
`48511 / 81491` gives an exact square-plus-positive-linear
certificate; every coefficient is strictly positive.  The two-negative
and single-negative branches are reused unchanged and fit strictly below
the new final cap.

All packaged bounds are explicit upper bounds, not claims of optimality.
-/

namespace SafeAgents.Rough.Cap4.FourFourSixStrictM12

open scoped Real
open Finset Set
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.FiniteMenuCap
open SafeAgents.Rough.Cap3.SharpBudget
open SafeAgents.Rough.Cap3.Bridge
open SafeAgents.Rough.Cap4.FourFourSixGlobalMajorant.M8
open SafeAgents.Rough.Cap4.FourFourSixTightenM6
open SafeAgents.Rough.Cap4.FourFourSixRatio3807BootstrapM9
open SafeAgents.Rough.Cap4.FourFourSixRatioHalfM12

set_option maxHeartbeats 4000000

/-- The sharpened rational positive-coefficient cap. -/
noncomputable def positiveCapStrictM12 : ℝ := 120924423 / 100000000

/-- The resulting four-action absolute-coefficient cap. -/
noncomputable def newAbsCapStrictM12 : ℝ := 70924423 / 50000000

/-- Exact square-plus-nonnegative-linear certificate for the sharpened
positive-scalar polynomial, with all coefficients strictly positive. -/
lemma positive_keyPoly_nonneg_StrictM12 {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ positiveCapStrictM12 * ((1 + 3 * t ^ 6) * (1 + 3 * t ^ 5)) -
      (1 + 18 * t ^ 5 - 15 * t ^ 6) := by
  have hcert :
      positiveCapStrictM12 * ((1 + 3 * t ^ 6) * (1 + 3 * t ^ 5)) -
        (1 + 18 * t ^ 5 - 15 * t ^ 6) =
        ((((1088319807 / 100000000) * t ^ 9 +
          (52795482157377 / 4074550000000) * t ^ 8 +
          (7683484904809546941 / 664078308100000000) * t ^ 7 +
          (124244512072405310551617 / 13529101351344275000000) * t ^ 6 +
          (6027225525144454020169492287 / 881999998577917051220000000) * t ^ 5 +
          (8448667623974022841082206418664261 / 359375309420565192104845100000000) * t ^ 4 +
          (40985331563392923047528960714083911717 / 3660731667498909758726991505512500000) * t ^ 3 +
          (11929436542411607428175020077716094898741611 / 2386533474529229241187370118205753100000000) * t ^ 2 +
          (192902966196952437316256799022925258535779864193 / 97240499686430710046799989151352512936050000000) * t ^ 1 +
          (9357915913581160356740681776196472164847473446044561 / 15848451119893849984847555831865735263343301100000000)) *
          (t - 48511 / 81491) ^ 2) +
        ((2920381620653410398435880489386656819424312975159 / 322876532552817432278803043073642658086277237485025000000) * t + (217745186732139447634795908627787481710383116688152503 / 26311531514261645373831938783114213850108818359892172275000000))) := by
    dsimp [positiveCapStrictM12]
    ring
  rw [hcert]
  positivity

/-- The equalized three-ratio positive scalar is at most `120924423 / 100000000`. -/
lemma orderedNormSix_le_positiveCap_StrictM12 {t : ℝ} (ht : 0 ≤ t) :
    orderedNormSixM8 t ≤ positiveCapStrictM12 := by
  have h₆ : 0 < 1 + 3 * t ^ 6 := by positivity
  have h₅ : 0 < 1 + 3 * t ^ 5 := by positivity
  have hg : orderedNormSixM8 t =
      (1 + 18 * t ^ 5 - 15 * t ^ 6) / ((1 + 3 * t ^ 6) * (1 + 3 * t ^ 5)) := by
    unfold orderedNormSixM8
    field_simp [h₆.ne', h₅.ne']
    ring
  rw [hg, div_le_iff₀ (mul_pos h₆ h₅)]
  have hnonneg := positive_keyPoly_nonneg_StrictM12 ht
  linarith

variable {A : Type} [DecidableEq A]

/-- Propagate the sharpened equal-ratio scalar bound through the three-term
power mean. -/
lemma ratio_pos_six_le_of_power_mean_three_StrictM12 {X Y : ℝ} (hX : 0 ≤ X) (hY : 0 ≤ Y)
    (hpow : X ^ 6 ≤ 3 * Y ^ 5) :
    6 / (1 + Y) - 5 / (1 + X) ≤ positiveCapStrictM12 := by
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
    _ ≤ positiveCapStrictM12 := orderedNormSix_le_positiveCap_StrictM12 ht

/-- The normalized positive coefficient for at most three nonnegative ratios. -/
lemma normalized_pos_sum_le_positiveCap_StrictM12 {s : Finset A} (hcard : s.card ≤ 3)
    {f : A → ℝ} (hf : ∀ a ∈ s, 0 ≤ f a) :
    6 / (1 + ∑ a ∈ s, f a ^ 6) - 5 / (1 + ∑ a ∈ s, f a ^ 5) ≤ positiveCapStrictM12 := by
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
  exact ratio_pos_six_le_of_power_mean_three_StrictM12 hX hY hpow

/-- Every exponent-six coefficient on at most four actions is at most
`120924423 / 100000000`. -/
lemma menuCoeff_six_le_positiveCap_StrictM12 {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 4) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a : A}
    (ha : a ∈ t) : menuCoeff t 6 q a ≤ positiveCapStrictM12 := by
  classical
  rw [SafeAgents.Rough.Cap3.BelowCardSix.M9.menuCoeff_six_eq_normalized_erase
    ht hq ha]
  have hcardErase : (t.erase a).card ≤ 3 := by
    rw [Finset.card_erase_of_mem ha]
    omega
  have hratio (b : A) (hb : b ∈ t.erase a) : 0 ≤ q a / q b :=
    (div_pos (hq a ha) (hq b (Finset.mem_erase.1 hb).2)).le
  exact normalized_pos_sum_le_positiveCap_StrictM12 hcardErase hratio



lemma sum_abs_menuCoeff_six_le_newAbsCapStrictM12 {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 4) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) :
    (∑ a ∈ t, |menuCoeff t 6 q a|) ≤ newAbsCapStrictM12 := by
  classical
  let f : A → ℝ := fun a => menuCoeff t 6 q a
  let n : Finset A := t.filter fun a => f a < 0
  let p : Finset A := t.filter fun a => ¬ f a < 0
  have hf : ∀ a ∈ t, f a = menuCoeff t 6 q a := by
    intro a _
    rfl
  have hp_mem : ∀ a ∈ p, a ∈ t ∧ 0 ≤ f a := by
    intro a ha
    have ha' := Finset.mem_filter.1 ha
    exact ⟨ha'.1, le_of_not_gt ha'.2⟩
  change (∑ a ∈ t, |f a|) ≤ newAbsCapStrictM12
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
    have hfa : f a ≤ positiveCapStrictM12 := by
      dsimp [f]
      exact menuCoeff_six_le_positiveCap_StrictM12 ht hcard hq hat
    have hcap : 2 * positiveCapStrictM12 - 1 ≤ newAbsCapStrictM12 := by
      norm_num [positiveCapStrictM12, newAbsCapStrictM12]
    linarith
  · have hp2 : 2 ≤ p.card := by omega
    have hn_le : n.card ≤ 2 := by omega
    obtain ⟨am, ham, hmin⟩ := Finset.exists_min_image t q ht
    by_cases hn2 : n.card = 2
    · obtain ⟨a, b, hab, hn_eq⟩ := Finset.card_eq_two.mp hn2
      have ha_n : a ∈ n := by rw [hn_eq]; simp
      have hb_n : b ∈ n := by rw [hn_eq]; simp
      have ha_f : f a < 0 := (Finset.mem_filter.1 ha_n).2
      have hb_f : f b < 0 := (Finset.mem_filter.1 hb_n).2
      have ha_t : a ∈ t := (Finset.mem_filter.1 ha_n).1
      have hb_t : b ∈ t := (Finset.mem_filter.1 hb_n).1
      have hsum_n : (∑ c ∈ n, -f c) = -f a - f b := by
        rw [hn_eq, Finset.sum_pair hab]
        ring
      have hp2card : p.card = 2 := by omega
      have hamp : am ∈ p := by
        by_contra hnot
        have hamneg : f am < 0 := by
          by_contra! hnonneg
          exact hnot (Finset.mem_filter.2 ⟨ham, not_lt_of_ge hnonneg⟩)
        have hamneg' : menuCoeff t 6 q am < 0 := by
          simpa only [hf am ham] using hamneg
        obtain ⟨hamratio, _⟩ :=
          neg_menuCoeff_six_le_ratio_bound_m6 ht hq ham hmin ham hamneg'
        rw [div_self (hq am ham).ne'] at hamratio
        norm_num at hamratio
      obtain ⟨c, d, hcd, hp_eq⟩ := Finset.card_eq_two.1 hp2card
      have hamcd : am = c ∨ am = d := by
        rw [hp_eq] at hamp
        simpa using hamp
      have hneg_two : (∑ c ∈ n, -f c) ≤ newTwoNegCapRatioHalfM12 := by
        rw [hsum_n, hf a ha_t, hf b hb_t]
        have ha_f' : menuCoeff t 6 q a < 0 := by
          simpa only [hf a ha_t] using ha_f
        have hb_f' : menuCoeff t 6 q b < 0 := by
          simpa only [hf b hb_t] using hb_f
        rcases hamcd with hamc | hamd
        · subst c
          have hd_p : d ∈ p := by rw [hp_eq]; simp
          have hd_t : d ∈ t := (hp_mem d hd_p).1
          have hd_f : 0 ≤ menuCoeff t 6 q d := by
            simpa only [hf d hd_t] using (hp_mem d hd_p).2
          exact neg_sum_two_menuCoeff_six_le_RatioHalfM12 ht hcard hq ham hmin
            ha_t hb_t hd_t hab (Ne.symm hcd) ha_f' hb_f' hd_f
        · subst d
          have hc_p : c ∈ p := by rw [hp_eq]; simp
          have hc_t : c ∈ t := (hp_mem c hc_p).1
          have hc_f : 0 ≤ menuCoeff t 6 q c := by
            simpa only [hf c hc_t] using (hp_mem c hc_p).2
          exact neg_sum_two_menuCoeff_six_le_RatioHalfM12 ht hcard hq ham hmin
            ha_t hb_t hc_t hab hcd ha_f' hb_f' hc_f
      rw [habs]
      have hcap : 1 + 2 * newTwoNegCapRatioHalfM12 ≤ newAbsCapStrictM12 := by
        norm_num [newTwoNegCapRatioHalfM12, newAbsCapStrictM12]
      linarith
    · have hn_le1 : n.card ≤ 1 := by omega
      have hneg_sum : (∑ b ∈ n, -f b) ≤ (n.card : ℝ) * negativeCapTightM6 := by
        calc
          (∑ b ∈ n, -f b) ≤ ∑ _b ∈ n, negativeCapTightM6 := by
            apply sum_le_sum
            intro b hb
            have hb' := Finset.mem_filter.1 hb
            dsimp [f]
            exact neg_menuCoeff_six_le_negativeCap_m6 ht hq ham hmin hb'.1
          _ = (n.card : ℝ) * negativeCapTightM6 := by simp [nsmul_eq_mul]
      have hncardR : (n.card : ℝ) ≤ 1 := by exact_mod_cast hn_le1
      have hB : 0 ≤ negativeCapTightM6 := by norm_num [negativeCapTightM6]
      have hmul : (n.card : ℝ) * negativeCapTightM6 ≤ 1 * negativeCapTightM6 :=
        mul_le_mul_of_nonneg_right hncardR hB
      rw [habs]
      have hcap : 1 + 2 * (1 * negativeCapTightM6) ≤ newAbsCapStrictM12 := by
        norm_num [negativeCapTightM6, newAbsCapStrictM12]
      linarith








/-! The tightened cap as a canonical four-action menu bound. -/
lemma menuMeanBound_fin_four_six_newAbsCapStrictM12 :
    MenuMeanBound (Fin 4) 4 6 newAbsCapStrictM12 := by
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_six_le_newAbsCapStrictM12 ht hcard hq

/-- Explicit-fraction form of the tightened finite menu cap. -/
lemma menuMeanBound_fin_four_six_StrictM12 :
    MenuMeanBound (Fin 4) 4 6 (70924423 / 50000000) := by
  change MenuMeanBound (Fin 4) 4 6 newAbsCapStrictM12
  exact menuMeanBound_fin_four_six_newAbsCapStrictM12

/-- The tightened cap uniformly over all action types. -/
lemma universalMenuBound_four_six_newAbsCapStrictM12 :
    UniversalMenuBound 4 6 newAbsCapStrictM12 := by
  classical
  intro Ar
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_six_le_newAbsCapStrictM12 ht hcard hq

/-- Explicit-fraction form of the universal menu cap. -/
lemma universalMenuBound_four_six_StrictM12 :
    UniversalMenuBound 4 6 (70924423 / 50000000) := by
  change UniversalMenuBound 4 6 newAbsCapStrictM12
  exact universalMenuBound_four_six_newAbsCapStrictM12

/-- Upper bound for the four-action exponent-six sharp constant. -/
lemma sharpMenuConstant_four_six_le_newAbsCapStrictM12 :
    sharpMenuConstant 4 6 ≤ newAbsCapStrictM12 :=
  sharpMenuConstant_le_of_bound (by norm_num)
    universalMenuBound_four_six_newAbsCapStrictM12

/-- Explicit rational upper bound for the sharp constant. -/
lemma sharpMenuConstant_four_six_le_StrictM12 :
    sharpMenuConstant 4 6 ≤ (70924423 / 50000000 : ℝ) := by
  change sharpMenuConstant 4 6 ≤ newAbsCapStrictM12
  exact sharpMenuConstant_four_six_le_newAbsCapStrictM12

/-- The new cap is exactly twice the positive scalar cap minus one. -/
lemma newAbsCapStrictM12_eq_two_positive_sub_one :
    newAbsCapStrictM12 = 2 * positiveCapStrictM12 - 1 := by
  norm_num [newAbsCapStrictM12, positiveCapStrictM12]

/-- The reused two-negative scalar branch fits below the final cap. -/
lemma one_add_two_newTwoNegCap_le_newAbsCapStrictM12 :
    1 + 2 * newTwoNegCapRatioHalfM12 ≤ newAbsCapStrictM12 := by
  norm_num [newTwoNegCapRatioHalfM12, newAbsCapStrictM12]

/-- The single-negative branch fits below the final cap. -/
lemma one_add_two_negativeCapTight_le_newAbsCapStrictM12 :
    1 + 2 * negativeCapTightM6 ≤ newAbsCapStrictM12 := by
  norm_num [negativeCapTightM6, newAbsCapStrictM12]

/-- The new cap strictly improves the committed `StrictM8` cap. -/
lemma newAbsCapStrictM12_lt_StrictM8 :
    newAbsCapStrictM12 < (7092449 / 5000000 : ℝ) := by
  norm_num [newAbsCapStrictM12]

/-- Exact decrease from the committed `StrictM8` cap. -/
lemma StrictM8_cap_sub_newAbsCapStrictM12 :
    (7092449 / 5000000 : ℝ) - newAbsCapStrictM12 = 67 / 50000000 := by
  norm_num [newAbsCapStrictM12]

/-- The sharp constant is strictly below the committed `StrictM8` cap. -/
lemma sharpMenuConstant_four_six_lt_StrictM8 :
    sharpMenuConstant 4 6 < (7092449 / 5000000 : ℝ) :=
  sharpMenuConstant_four_six_le_StrictM12.trans_lt
    newAbsCapStrictM12_lt_StrictM8

end SafeAgents.Rough.Cap4.FourFourSixStrictM12
