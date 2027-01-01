import Trial.Rules.RoughCapFourFourSharpen

/-!
# Refined four-action exponent-four cap

Starting from the ordered sign-case proof in `RoughCapFourFourOrdered.lean`
and the square-plus-linear scalar certificate in `RoughCapFourFourSharpen.lean`,
this file sharpens the three-ratio scalar bound for

`4 / (1 + 3 t^4) - 3 / (1 + 3 t^3)`

from `1507887 / 1250000 = 1.2063096` to

`1206309567156737 / 1000000000000000 = 1.206309567156737`,

whose square-plus-linear certificate is centered at `t = 4411173070016704 / 10^16`.
Propagating through the ordered sign cases gives the absolute-coefficient cap

`706309567156737 / 500000000000000 = 2 * refinePositiveCap - 1`,

which is strictly below `882887 / 625000` and is paired with the refined
symmetric witness `(1, 22669707 / 10000000, ...)`, whose exact value leaves
a bracket of width below `10^-15` for `sharpMenuConstant 4 4`.
-/

namespace SafeAgents.Rough.Cap4.FourFourRefineM6

open scoped Real
open Finset Set
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.FiniteMenuCap
open SafeAgents.Rough.Cap3.SharpBudget
open SafeAgents.Rough.Cap3.Bridge

variable {A : Type} [DecidableEq A]

/-- The sharpened rational positive-coefficient cap for three reciprocal
ratios. -/
noncomputable def refinePositiveCap : ℝ := 1206309567156737 / 1000000000000000

/-- The resulting sharpened absolute-coefficient cap on at most four
actions. -/
noncomputable def refineAbsCap : ℝ := 706309567156737 / 500000000000000

/-- Exact square-plus-linear certificate for the refined scalar cap
polynomial. -/
lemma refine_keyPoly_nonneg {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ 10856786104410633 * t ^ 7 + 12618928701470211 * t ^ 4 -
      8381071298529789 * t ^ 3 + 206309567156737 := by
  have hcert :
      10856786104410633 * t ^ 7 + 12618928701470211 * t ^ 4 -
      8381071298529789 * t ^ 3 + 206309567156737 =
      (10856786104410633 * t ^ 5 +
        (748299413917308504161584143963 / 78125000000000) * t ^ 4 +
        (154728666702249097211701763701973614591441779 /
          24414062500000000000000000000) * t ^ 3 +
        (15589217618344183921963914207466009274985441641957432153523 /
          953674316406250000000000000000000000000000) * t ^ 2 +
        (573056141172248412229641836825902783138398703624821306549375315192225753 /
          119209289550781250000000000000000000000000000000000000000) * t +
        49372066748959244455857379352061883964157919154154114513664126443905103762142624170849 /
          46566128730773925781250000000000000000000000000000000000000000000000000) *
        (t - 4411173070016704 / 10000000000000000) ^ 2 +
        (3009958461908687717228003686501937742236226858903126860075180560107623755872989890791 /
          14551915228366851806640625000000000000000000000000000000000000000000000000000000000000) * t +
        56954141205161879211155768399551613767094139146343042104942009671618557836996260532203553873845271 /
          1136868377216160297393798828125000000000000000000000000000000000000000000000000000000000000000000000 := by
    ring
  rw [hcert]
  positivity

/-- The equalized three-ratio scalar is at most `1206309567156737 / 1000000000000000`. -/
lemma orderedNormFour_le_refineCap {t : ℝ} (ht : 0 ≤ t) :
    SafeAgents.Rough.Cap4.FourFourOrderedM8.orderedNormFour t ≤ refinePositiveCap := by
  have h₃ : 0 < 1 + 3 * t ^ 3 := by positivity
  have h₄ : 0 < 1 + 3 * t ^ 4 := by positivity
  have hg : SafeAgents.Rough.Cap4.FourFourOrderedM8.orderedNormFour t =
      (1 + 12 * t ^ 3 - 9 * t ^ 4) / ((1 + 3 * t ^ 4) * (1 + 3 * t ^ 3)) := by
    unfold SafeAgents.Rough.Cap4.FourFourOrderedM8.orderedNormFour
    field_simp [h₃.ne', h₄.ne']
    ring
  rw [hg, div_le_iff₀ (mul_pos h₄ h₃)]
  have hpoly := refine_keyPoly_nonneg ht
  dsimp [refinePositiveCap] at *
  nlinarith [hpoly]

/-- Power-mean propagation from three equal ratios to arbitrary aggregates,
with the sharpened scalar cap. -/
lemma ratio_pos_le_of_power_mean_three_refine {X Y : ℝ} (hX : 0 ≤ X) (hY : 0 ≤ Y)
    (hpow : X ^ 4 ≤ 3 * Y ^ 3) :
    4 / (1 + Y) - 3 / (1 + X) ≤ refinePositiveCap := by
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
    _ ≤ refinePositiveCap := orderedNormFour_le_refineCap ht

/-- The normalized positive coefficient for at most three nonnegative
ratios, with the sharpened cap. -/
lemma normalized_pos_sum_le_refinePositiveCap {s : Finset A} (hcard : s.card ≤ 3)
    {f : A → ℝ} (hf : ∀ a ∈ s, 0 ≤ f a) :
    4 / (1 + ∑ a ∈ s, f a ^ 4) - 3 / (1 + ∑ a ∈ s, f a ^ 3) ≤
      refinePositiveCap := by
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
  exact ratio_pos_le_of_power_mean_three_refine hX hY hpow

/-- Every exponent-four coefficient on at most four actions is at most
`1206309567156737 / 1000000000000000`. -/
lemma menuCoeff_four_le_refinePositiveCap {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 4) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a : A}
    (ha : a ∈ t) : menuCoeff t 4 q a ≤ refinePositiveCap := by
  classical
  rw [SafeAgents.Rough.Cap3.ExponentFourSharpM8.menuCoeff_four_eq_normalized_erase
    ht hq ha]
  have hcardErase : (t.erase a).card ≤ 3 := by
    rw [Finset.card_erase_of_mem ha]
    omega
  have hratio (b : A) (hb : b ∈ t.erase a) : 0 ≤ q a / q b :=
    (div_pos (hq a ha) (hq b (Finset.mem_erase.1 hb).2)).le
  exact normalized_pos_sum_le_refinePositiveCap hcardErase hratio

/-- The sharpened ordered sign-case estimate for the absolute coefficient
sum on at most four actions. -/
lemma sum_abs_menuCoeff_four_le_refineAbsCap {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 4) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) :
    (∑ a ∈ t, |menuCoeff t 4 q a|) ≤ refineAbsCap := by
  classical
  let f : A → ℝ := fun a => menuCoeff t 4 q a
  let n : Finset A := t.filter fun a => f a < 0
  let p : Finset A := t.filter fun a => ¬ f a < 0
  change (∑ a ∈ t, |f a|) ≤ refineAbsCap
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
    have hfa : f a ≤ refinePositiveCap := by
      dsimp [f]
      exact menuCoeff_four_le_refinePositiveCap ht hcard hq hat
    have hcap : 2 * refinePositiveCap - 1 = refineAbsCap := by
      norm_num [refinePositiveCap, refineAbsCap]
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
      have hcap : 1 + 2 * (1 * (3 / 28 : ℝ)) ≤ refineAbsCap := by
        norm_num [refineAbsCap]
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
      have hcap : 1 + 2 * (1 / 5 : ℝ) ≤ refineAbsCap := by
        norm_num [refineAbsCap]
      linarith

/-- The improved `706309567156737 / 500000000000000` cap as a canonical four-action menu
bound. -/
lemma menuMeanBound_fin_four_four_refineAbsCap :
    MenuMeanBound (Fin 4) 4 4 refineAbsCap := by
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_four_le_refineAbsCap ht hcard hq

/-- The same improved cap uniformly over all action types. -/
lemma universalMenuBound_four_four_refineAbsCap :
    UniversalMenuBound 4 4 refineAbsCap := by
  classical
  intro Ar
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_four_le_refineAbsCap ht hcard hq

/-- Upper bound for the four-action exponent-four sharp constant. -/
lemma sharpMenuConstant_four_four_le_refineAbsCap :
    sharpMenuConstant 4 4 ≤ refineAbsCap :=
  sharpMenuConstant_le_of_bound (by norm_num) universalMenuBound_four_four_refineAbsCap

/-- Explicit-fraction form of the improved canonical finite menu cap. -/
lemma menuMeanBound_fin_four_four_706309567156737_500000000000000 :
    MenuMeanBound (Fin 4) 4 4 (706309567156737 / 500000000000000) := by
  change MenuMeanBound (Fin 4) 4 4 refineAbsCap
  exact menuMeanBound_fin_four_four_refineAbsCap

/-- Explicit-fraction form of the improved universal cap. -/
lemma universalMenuBound_four_four_706309567156737_500000000000000 :
    UniversalMenuBound 4 4 (706309567156737 / 500000000000000) := by
  change UniversalMenuBound 4 4 refineAbsCap
  exact universalMenuBound_four_four_refineAbsCap

/-- Explicit-fraction upper bound for the sharp constant. -/
lemma sharpMenuConstant_four_four_le_706309567156737_500000000000000 :
    sharpMenuConstant 4 4 ≤ 706309567156737 / 500000000000000 := by
  change sharpMenuConstant 4 4 ≤ refineAbsCap
  exact sharpMenuConstant_four_four_le_refineAbsCap

/-- The refined cap is strictly below the previous `882887 / 625000` cap. -/
lemma refineAbsCap_lt_882887_625000 : refineAbsCap < 882887 / 625000 := by
  norm_num [refineAbsCap]

/-! ## Refined symmetric rational witness -/

/-- A rational ratio closer to the symmetric four-entry maximizer. -/
noncomputable def refineWitnessR : ℝ := 22669707 / 10000000

/-- The refined symmetric four-entry witness `(1, r, r, r)`. -/
noncomputable def refineWitnessQ : Fin 4 → ℝ :=
  fun i => if i = 0 then 1 else refineWitnessR

/-- Exact absolute-coefficient sum at the refined symmetric rational witness. -/
noncomputable def refineWitnessValue : ℝ :=
  676298272739112642655778795501313163328285277755627 /
    478754857775440299859688213899313163328285277755627

lemma refineWitnessR_pos : 0 < refineWitnessR := by
  norm_num [refineWitnessR]

lemma refineWitnessQ_pos : ∀ i, 0 < refineWitnessQ i := by
  intro i
  fin_cases i <;> norm_num [refineWitnessQ, refineWitnessR]

/-- Exact rational evaluation of all four exponent-four coefficients at the
refined witness. -/
lemma coeffSum_refineWitnessQ :
    (∑ a : Fin 4, |menuCoeff (Finset.univ : Finset (Fin 4)) 4 refineWitnessQ a|) =
      refineWitnessValue := by
  norm_num [refineWitnessQ, refineWitnessR, refineWitnessValue, menuCoeff,
    menuDenWeight, menuNumWeight, Fin.sum_univ_four, Real.rpow_neg, Real.rpow_natCast]

/-- The refined symmetric witness lower-bounds every sharp constant with
budget at least four. -/
theorem refineWitnessValue_le_sharpMenuConstant {K : ℕ} (hK : 4 ≤ K) :
    refineWitnessValue ≤ sharpMenuConstant K 4 := by
  apply le_sharpMenuConstant_of_lowerBound (by norm_num : (1 : ℝ) ≤ 4)
  intro d hd
  have h4 : MenuMeanBound (Fin 4) 4 4 d :=
    SafeAgents.Rough.MenuNormalize.menuMeanBound_of_embedding (Fin.castLEEmb hK)
      (SafeAgents.Rough.MenuNormalize.menuMeanBound_mono_budget hK (hd (Fin K)))
  have hle := SafeAgents.Rough.Cap3.Bridge.coeffSum_le_of_menuMeanBound
    (t := (Finset.univ : Finset (Fin 4))) (by exact ⟨0, by simp⟩) (by simp)
    (q := refineWitnessQ) (fun a _ => refineWitnessQ_pos a) h4
  rwa [coeffSum_refineWitnessQ] at hle

/-- Exact rational bracket for the four-action exponent-four sharp constant
with the refined upper and lower endpoints. -/
theorem sharpMenuConstant_four_four_refine_bracket :
    refineWitnessValue ≤ sharpMenuConstant 4 4 ∧
      sharpMenuConstant 4 4 ≤ refineAbsCap :=
  ⟨refineWitnessValue_le_sharpMenuConstant (by norm_num),
    sharpMenuConstant_four_four_le_refineAbsCap⟩

/-- The refined bracket has positive width below `10⁻¹⁵`. -/
lemma refine_bracket_width_certificate :
    0 < refineAbsCap - refineWitnessValue ∧
      refineAbsCap - refineWitnessValue < 1 / 1000000000000000 := by
  norm_num [refineAbsCap, refineWitnessValue]

/-- The refined lower endpoint strictly improves the previous witness value. -/
lemma orderedWitnessValue_lt_refineWitnessValue :
    SafeAgents.Rough.Cap4.FourFourOrderedM8.orderedWitnessValue < refineWitnessValue := by
  norm_num [SafeAgents.Rough.Cap4.FourFourOrderedM8.orderedWitnessValue,
    refineWitnessValue]

/-- The refined upper endpoint strictly improves the previous sharp cap. -/
lemma refineAbsCap_lt_oldSharpAbsCap :
    refineAbsCap < SafeAgents.Rough.Cap4.FourFourSharpenM3.sharpAbsCap := by
  norm_num [refineAbsCap, SafeAgents.Rough.Cap4.FourFourSharpenM3.sharpAbsCap]

/-- Explicit-fraction form of the refined bracket for the sharper constant. -/
theorem sharpMenuConstant_four_four_explicit_bracket :
    (676298272739112642655778795501313163328285277755627 /
        478754857775440299859688213899313163328285277755627) ≤
        sharpMenuConstant 4 4 ∧
      sharpMenuConstant 4 4 ≤ 706309567156737 / 500000000000000 := by
  change refineWitnessValue ≤ sharpMenuConstant 4 4 ∧
    sharpMenuConstant 4 4 ≤ refineAbsCap
  exact sharpMenuConstant_four_four_refine_bracket

end SafeAgents.Rough.Cap4.FourFourRefineM6
