import Trial.Rules.RoughCapFourFourFiveTighterM5NextNext
import Trial.Rules.RoughCapFourFourFiveTighterM13

/-!
# A sharpened four-action exponent-five scalar-dual cap

The positive scalar bound is `9768431124799148 / 8084730826818565` and the induced
absolute-coefficient cap is `11452131422779731 / 8084730826818565`, strictly below the committed
`3402536468532253 / 2402049929482911`. The scalar polynomial certificate below is an
exact sum of two squares with nonnegative rational coefficients.
-/

namespace SafeAgents.Rough.Cap4.FourFourFiveScalarDualM9

open scoped Real
open Finset Set
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.FiniteMenuCap
open SafeAgents.Rough.Cap3.SharpBudget
open SafeAgents.Rough.Cap3.Bridge

set_option maxRecDepth 10000

/-- The next upper-convergent positive-coefficient cap. -/
noncomputable def positiveCap : ℝ := 9768431124799148 / 8084730826818565

/-- The induced absolute-coefficient cap, namely `2 * positiveCap - 1`. -/
noncomputable def absCap : ℝ := 11452131422779731 / 8084730826818565

/-- The equalized three-ratio positive scalar. -/
noncomputable def orderedNormFive (t : ℝ) : ℝ :=
  5 / (1 + 3 * t ^ 5) - 4 / (1 + 3 * t ^ 4)

noncomputable def certR : ℝ := (53002096423190082119 / 100000000000000000000 : ℝ)
noncomputable def certS : ℝ := (53002096423190092119 / 100000000000000000000 : ℝ)
noncomputable def certC : ℝ := (800863543327018438084208235278300503858581073227870238921810403631024161507879460408986987076346037555744124787629004372360250635377680141515246926528311973 / 500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ)
noncomputable def certV : ℝ := (20426042860058560088205613546874276138060138017475831589920630142811371391107793270890799710572750591422631150847223365456658270437146585920245108323799421515589357 / 250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ)

noncomputable def certQ (t : ℝ) : ℝ :=
  (2995936601448188269776153733397536194465134740548406790882979619055759796351915099581427311217818996570111845168555817434546532330036821650880096288966981608027 / 500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) +
  (5653997987295363871880615319954947825095389020009215820312543287180803263978011776172819653727270982688392274862436036389639682971932261 / 250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) * t ^ 1 +
  (80006240821375729758899484552777892136108166758268154821789108741105631050072990978595375303518324542912865273509151 / 1250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) * t ^ 2 +
  (805062402891374298629966526620302303969937164430505602734038373828233510107920463804298999889443 / 5000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) * t ^ 3 +
  (3272551429388035342764426146463160448905295606611494219363517544787148048197 / 62500000000000000000000000000000000000000000000000000000000 : ℝ) * t ^ 4 +
  (185231433296071924414244483961445547469084376520614444089 / 2500000000000000000000000000000000000000 : ℝ) * t ^ 5 +
  (1164931488854765084006448703877777877 / 12500000000000000000 : ℝ) * t ^ 6 +
  (87915880123192332 / 1 : ℝ) * t ^ 7

lemma certQ_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ certQ t := by
  unfold certQ
  positivity

lemma certC_nonneg : 0 ≤ certC := by
  unfold certC
  positivity

lemma certV_nonneg : 0 ≤ certV := by
  unfold certV
  positivity

set_option maxHeartbeats 256000000 in
/-- Exact two-square certificate for the sharpened upper convergent. -/
lemma positive_keyPoly_nonneg {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ 87915880123192332 * t ^ 9 +
      126322063296220224 * t ^ 5 -
      91965669027881031 * t ^ 4 +
      1683700297980583 := by
  have hident :
      87915880123192332 * t ^ 9 +
      126322063296220224 * t ^ 5 -
      91965669027881031 * t ^ 4 +
      1683700297980583 =
        certQ t * (t - certR) ^ 2 +
          certC * (t - certS) ^ 2 + certV := by
    unfold certQ certR certS certC certV
    ring
  rw [hident]
  have h1 : 0 ≤ certQ t * (t - certR) ^ 2 :=
    mul_nonneg (certQ_nonneg ht) (sq_nonneg _)
  have h2 : 0 ≤ certC * (t - certS) ^ 2 :=
    mul_nonneg certC_nonneg (sq_nonneg _)
  have h3 : 0 ≤ certV := certV_nonneg
  linarith

/-- The equalized three-ratio positive scalar is at most
`9768431124799148 / 8084730826818565`. -/
lemma orderedNormFive_le_positiveCap {t : ℝ} (ht : 0 ≤ t) :
    orderedNormFive t ≤ positiveCap := by
  have h₅ : 0 < 1 + 3 * t ^ 5 := by positivity
  have h₄ : 0 < 1 + 3 * t ^ 4 := by positivity
  have hg : orderedNormFive t =
      (1 + 15 * t ^ 4 - 12 * t ^ 5) / ((1 + 3 * t ^ 5) * (1 + 3 * t ^ 4)) := by
    unfold orderedNormFive
    field_simp [h₅.ne', h₄.ne']
    ring
  rw [hg, div_le_iff₀ (mul_pos h₅ h₄)]
  have hpoly := positive_keyPoly_nonneg ht
  have hid : positiveCap * ((1 + 3 * t ^ 5) * (1 + 3 * t ^ 4)) -
      (1 + 15 * t ^ 4 - 12 * t ^ 5) =
      (87915880123192332 * t ^ 9 +
      126322063296220224 * t ^ 5 -
      91965669027881031 * t ^ 4 +
      1683700297980583) /
        8084730826818565 := by
    dsimp [positiveCap]
    ring
  have hnonneg : 0 ≤ positiveCap * ((1 + 3 * t ^ 5) * (1 + 3 * t ^ 4)) -
      (1 + 15 * t ^ 4 - 12 * t ^ 5) := by
    rw [hid]
    exact div_nonneg hpoly (by norm_num)
  linarith

variable {A : Type} [DecidableEq A]

/-- Propagate the further tightened equal-ratio scalar bound through the
three-term power mean. -/
lemma ratio_pos_le_of_power_mean_three {X Y : ℝ} (hX : 0 ≤ X) (hY : 0 ≤ Y)
    (hpow : X ^ 5 ≤ 3 * Y ^ 4) :
    5 / (1 + Y) - 4 / (1 + X) ≤ positiveCap := by
  let t : ℝ := (X / 3) ^ ((4 : ℝ)⁻¹)
  have ht : 0 ≤ t := Real.rpow_nonneg (by linarith) _
  have htn : t ^ 4 = X / 3 := by
    dsimp [t]
    exact Real.rpow_inv_natCast_pow (by linarith) (by norm_num)
  have htX : 3 * t ^ 4 = X := by rw [htn]; ring
  have hpow' : (3 * t ^ 4) ^ 5 ≤ 3 * Y ^ 4 := by rwa [htX]
  have hfour : (3 * t ^ 5) ^ 4 ≤ Y ^ 4 := by
    have hid : (3 * t ^ 5) ^ 4 = (3 * t ^ 4) ^ 5 / 3 := by ring
    rw [hid]
    linarith
  have htY : 3 * t ^ 5 ≤ Y :=
    (pow_le_pow_iff_left₀ (by positivity : 0 ≤ 3 * t ^ 5) hY
      (by norm_num : 4 ≠ 0)).mp hfour
  have hcompare : 5 / (1 + Y) ≤ 5 / (1 + 3 * t ^ 5) :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
  calc
    5 / (1 + Y) - 4 / (1 + X) ≤ 5 / (1 + 3 * t ^ 5) - 4 / (1 + X) := by
      linarith
    _ = 5 / (1 + 3 * t ^ 5) - 4 / (1 + 3 * t ^ 4) := by rw [htX]
    _ = orderedNormFive t := rfl
    _ ≤ positiveCap := orderedNormFive_le_positiveCap ht

/-- The normalized positive coefficient for at most three nonnegative ratios. -/
lemma normalized_pos_sum_le_positiveCap {s : Finset A} (hcard : s.card ≤ 3)
    {f : A → ℝ} (hf : ∀ a ∈ s, 0 ≤ f a) :
    5 / (1 + ∑ a ∈ s, f a ^ 5) - 4 / (1 + ∑ a ∈ s, f a ^ 4) ≤ positiveCap := by
  have hX : 0 ≤ ∑ a ∈ s, f a ^ 4 :=
    sum_nonneg fun a ha => pow_nonneg (hf a ha) 4
  have hY : 0 ≤ ∑ a ∈ s, f a ^ 5 :=
    sum_nonneg fun a ha => pow_nonneg (hf a ha) 5
  have hpow : (∑ a ∈ s, f a ^ 4) ^ 5 ≤ 3 * (∑ a ∈ s, f a ^ 5) ^ 4 := by
    have h := SafeAgents.Rough.Cap4.FourFourFiveRefined.M8.sum_fourth_fifth_le_card_mul
      (s := s) (f := f) hf
    have hcardR : (s.card : ℝ) ≤ 3 := by exact_mod_cast hcard
    have hY4 : 0 ≤ (∑ a ∈ s, f a ^ 5) ^ 4 := by positivity
    exact h.trans (mul_le_mul_of_nonneg_right hcardR hY4)
  exact ratio_pos_le_of_power_mean_three hX hY hpow

/-- Every exponent-five coefficient on at most four actions is at most
`9768431124799148 / 8084730826818565`. -/
lemma menuCoeff_five_le_positiveCap {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 4) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a : A}
    (ha : a ∈ t) : menuCoeff t 5 q a ≤ positiveCap := by
  classical
  rw [SafeAgents.Rough.Cap3.BelowCardFive.M8.menuCoeff_five_eq_normalized_erase
    ht hq ha]
  have hcardErase : (t.erase a).card ≤ 3 := by
    rw [Finset.card_erase_of_mem ha]
    omega
  have hratio (b : A) (hb : b ∈ t.erase a) : 0 ≤ q a / q b :=
    (div_pos (hq a ha) (hq b (Finset.mem_erase.1 hb).2)).le
  exact normalized_pos_sum_le_positiveCap hcardErase hratio

/-! ## Ordered sign-count cases and the menu bound -/

/-- The further tightened ordered sign-case estimate for the absolute
coefficient sum on at most four actions. -/
lemma sum_abs_menuCoeff_five_le_absCap {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 4) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) :
    (∑ a ∈ t, |menuCoeff t 5 q a|) ≤ absCap := by
  classical
  let f : A → ℝ := fun a => menuCoeff t 5 q a
  let n : Finset A := t.filter fun a => f a < 0
  let p : Finset A := t.filter fun a => ¬ f a < 0
  change (∑ a ∈ t, |f a|) ≤ absCap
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
    have hfa : f a ≤ positiveCap := by
      dsimp [f]
      exact menuCoeff_five_le_positiveCap ht hcard hq hat
    have hcap : 2 * positiveCap - 1 = absCap := by
      norm_num [positiveCap, absCap]
    linarith
  · have hp2 : 2 ≤ p.card := by omega
    have hn_le : n.card ≤ 2 := by omega
    have hneg_sum : (∑ b ∈ n, -f b) ≤ (n.card : ℝ) * (1 / 10) := by
      calc
        (∑ b ∈ n, -f b) ≤ ∑ _b ∈ n, (1 / 10 : ℝ) := by
          apply sum_le_sum
          intro b hb
          have hb' := Finset.mem_filter.1 hb
          dsimp [f]
          exact SafeAgents.Rough.Cap4.FourFourFiveRefined.M8.neg_menuCoeff_five_le_one_tenth_any
            ht hq hb'.1
        _ = (n.card : ℝ) * (1 / 10) := by simp [nsmul_eq_mul]
    have hncardR : (n.card : ℝ) ≤ 2 := by exact_mod_cast hn_le
    have hmul : (n.card : ℝ) * (1 / 10 : ℝ) ≤ 2 * (1 / 10 : ℝ) :=
      mul_le_mul_of_nonneg_right hncardR (by norm_num)
    rw [habs]
    have hcap : 1 + 2 * (2 * (1 / 10 : ℝ)) ≤ absCap := by
      norm_num [absCap]
    linarith

/-- The tightened cap as a canonical four-action menu bound. -/
lemma menuMeanBound_fin_four_five_absCap :
    MenuMeanBound (Fin 4) 4 5 absCap := by
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_five_le_absCap ht hcard hq

/-- Explicit-fraction form of the sharpened canonical finite menu cap. -/
lemma menuMeanBound_fin_four_five_11452131422779731_8084730826818565 :
    MenuMeanBound (Fin 4) 4 5 (11452131422779731 / 8084730826818565) := by
  change MenuMeanBound (Fin 4) 4 5 absCap
  exact menuMeanBound_fin_four_five_absCap

/-- The same cap uniformly over all action types. -/
lemma universalMenuBound_four_five_absCap :
    UniversalMenuBound 4 5 absCap := by
  classical
  intro Ar
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_five_le_absCap ht hcard hq

/-- Upper bound for the four-action exponent-five sharp constant. -/
lemma sharpMenuConstant_four_five_le_absCap :
    sharpMenuConstant 4 5 ≤ absCap :=
  sharpMenuConstant_le_of_bound (by norm_num) universalMenuBound_four_five_absCap

/-- The new cap strictly improves the committed cap. -/
lemma absCap_lt_3402536468532253_2402049929482911 :
    absCap < (3402536468532253 / 2402049929482911 : ℝ) := by
  norm_num [absCap]

/-- The exact absolute-cap improvement over the committed cap. -/
lemma absCap_gap :
    (3402536468532253 / 2402049929482911 : ℝ) - absCap =
      4/19419927112447850802441665042715 := by
  norm_num [absCap]

/-- The exact positive-scalar-cap improvement over the committed cap. -/
lemma positiveCap_gap :
    (2902293199007582 / 2402049929482911 : ℝ) - positiveCap =
      2/19419927112447850802441665042715 := by
  norm_num [positiveCap]

/-- Explicit-fraction upper bound for the sharp constant. -/
lemma sharpMenuConstant_four_five_le_11452131422779731_8084730826818565 :
    sharpMenuConstant 4 5 ≤ (11452131422779731 / 8084730826818565 : ℝ) := by
  change sharpMenuConstant 4 5 ≤ absCap
  exact sharpMenuConstant_four_five_le_absCap

/-- The sharp constant is strictly below the previously committed cap. -/
theorem sharpMenuConstant_four_five_lt_3402536468532253_2402049929482911 :
    sharpMenuConstant 4 5 < (3402536468532253 / 2402049929482911 : ℝ) :=
  sharpMenuConstant_four_five_le_absCap.trans_lt absCap_lt_3402536468532253_2402049929482911

end SafeAgents.Rough.Cap4.FourFourFiveScalarDualM9


/-! Rational bracket against the audited symmetric witness. -/
namespace SafeAgents.Rough.Cap4.FourFourFiveScalarDualBracketM9

open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.FiniteMenuCap
open SafeAgents.Rough.Cap3.SharpBudget
open SafeAgents.Rough.Cap3.Bridge
open SafeAgents.Rough.Cap4.FourFourFiveScalarDualM9
open SafeAgents.Rough.Cap4.FourFourFiveTighterBracketM13

/-- Rational bracket for the sharpened four-action exponent-five cap. -/
theorem sharpMenuConstant_four_five_scalarDual_bracket :
    tightWitnessValue ≤ sharpMenuConstant 4 5 ∧
      sharpMenuConstant 4 5 ≤ (11452131422779731 / 8084730826818565 : ℝ) := by
  constructor
  · exact tightWitnessValue_le_sharpMenuConstant (by norm_num)
  · exact sharpMenuConstant_four_five_le_11452131422779731_8084730826818565

/-- Rational width of the sharpened bracket. -/
lemma scalarDual_bracket_width :
    (11452131422779731 / 8084730826818565 : ℝ) - tightWitnessValue = (22735245725095325985210645546306698849166167999517434786 / 739839773617730320606728562286374958319042541637331893141255507398115 : ℝ) := by
  norm_num [tightWitnessValue]

/-- The bracket has positive width below `10^-13`. -/
lemma scalarDual_bracket_width_lt :
    0 < (11452131422779731 / 8084730826818565 : ℝ) - tightWitnessValue ∧
      (11452131422779731 / 8084730826818565 : ℝ) - tightWitnessValue < 1 / 10000000000000 := by
  constructor <;> norm_num [tightWitnessValue]

/-- The sharpened bracket is strictly narrower than the committed bracket. -/
lemma scalarDual_bracket_width_lt_previous :
    (11452131422779731 / 8084730826818565 : ℝ) - tightWitnessValue <
      (3402536468532253 / 2402049929482911 : ℝ) - tightWitnessValue := by
  norm_num [tightWitnessValue]

end SafeAgents.Rough.Cap4.FourFourFiveScalarDualBracketM9
