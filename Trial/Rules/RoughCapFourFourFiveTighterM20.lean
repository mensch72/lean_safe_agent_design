import Trial.Rules.RoughCapFourFourFiveMediantM10

/-!
# A strictly sharper four-action exponent-five cap

The positive scalar envelope is bounded by `765751288 / 633765337`.
An exact square-plus-affine polynomial certificate centered at
`2811947286 / 5305351063` proves the bound. The induced absolute-coefficient
cap is `897737239 / 633765337`, strictly below `1176599705 / 830630697`.
-/

namespace SafeAgents.Rough.Cap4.FourFourFiveTighterM20

open scoped Real
open Finset Set
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.FiniteMenuCap
open SafeAgents.Rough.Cap3.SharpBudget
open SafeAgents.Rough.Cap3.Bridge

set_option maxRecDepth 4000

/-- The next upper convergent positive-coefficient cap. -/
noncomputable def positiveCap : ℝ := 765751288 / 633765337

/-- The induced absolute-coefficient cap, namely `2 * positiveCap - 1`. -/
noncomputable def absCap : ℝ := 897737239 / 633765337

/-- The equalized three-ratio positive scalar. -/
noncomputable def orderedNormFive (t : ℝ) : ℝ :=
  5 / (1 + 3 * t ^ 5) - 4 / (1 + 3 * t ^ 4)

set_option maxHeartbeats 128000000 in
/-- Exact square-plus-affine certificate for the tightened upper bound. -/
lemma positive_keyPoly_nonneg {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ 6891761592 * t ^ 9 +
      9902437908 * t ^ 5 -
      7209226191 * t ^ 4 +
      131985951 := by
  have hcert :
      6891761592 * t ^ 9 +
      9902437908 * t ^ 5 -
      7209226191 * t ^ 4 +
      131985951 =
        ((6891761592 : ℝ) * t ^ 7 +
          (38758540608766878624 / 5305351063 : ℝ) * t ^ 6 +
          (163480459611214218230172321696 / 28146749901675229969 : ℝ) * t ^ 5 +
          (612931246290381914822593044407181489408 / 149328389510847826796803607047 : ℝ) * t ^ 4 +
          (9999515697498516635805732320075843568001903932948 / 792239530027454567927661901649035740961 : ℝ) * t ^ 3 +
          (21088583270171513133678993346916329600297126254356642366775 / 4203108832781776511139226777018313221232433991543 : ℝ) * t ^ 2 +
          (39533322994762527412308003450687779091509365344586645605881503798692 / 22298967913903487260400928122452172018732447847109988060209 : ℝ) * t ^ 1 +
          (55582810150841940607422053796326098066189518329488275060441852619878862671924 / 118303853125830758616375021820638224986241048098257036633147126152167 : ℝ)) *
          (t - (2811947286 / 5305351063 : ℝ)) ^ 2 +
        (121768605465265252278611180374515466620478007022012259507812313257696 / 627643472938122087983481631222771202269187104902322097748897046766794293203521 : ℝ) * t +
        (534082062181890185800288493895177065563989456791885195987116751354857797818169 / 3329868966337277752706943798648703187764619819139427052460500854141772816549633812692823 : ℝ) := by
    ring
  rw [hcert]
  positivity

/-- The equalized three-ratio positive scalar is at most `765751288 / 633765337`. -/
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
      (6891761592 * t ^ 9 + 9902437908 * t ^ 5 - 7209226191 * t ^ 4 + 131985951) /
        633765337 := by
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
`765751288 / 633765337`. -/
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

/-- The next-convergent cap as a canonical four-action menu bound. -/
lemma menuMeanBound_fin_four_five_absCap :
    MenuMeanBound (Fin 4) 4 5 absCap := by
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_five_le_absCap ht hcard hq



/-! ## Explicit cap, strict improvement, and canonical bounds -/

/-- Explicit-fraction form of the tightened canonical finite menu cap. -/
lemma menuMeanBound_fin_four_five_897737239_633765337 :
    MenuMeanBound (Fin 4) 4 5 (897737239 / 633765337) := by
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

/-- The tightened cap strictly improves the audited M10 cap. -/
lemma absCap_lt_1176599705_830630697 :
    absCap < (1176599705 / 830630697 : ℝ) := by
  norm_num [absCap]

/-- The exact absolute-cap improvement over M10. -/
lemma absCap_gap :
    (1176599705 / 830630697 : ℝ) - absCap = 2 / 526424943606749889 := by
  norm_num [absCap]

/-- The exact positive-scalar-cap improvement over M10. -/
lemma positiveCap_gap :
    (1003615201 / 830630697 : ℝ) - positiveCap = 1 / 526424943606749889 := by
  norm_num [positiveCap]

/-- Explicit-fraction upper bound for the sharp constant. -/
lemma sharpMenuConstant_four_five_le_897737239_633765337 :
    sharpMenuConstant 4 5 ≤ (897737239 / 633765337 : ℝ) := by
  change sharpMenuConstant 4 5 ≤ absCap
  exact sharpMenuConstant_four_five_le_absCap

/-- The sharp constant is strictly below the previously committed cap. -/
theorem sharpMenuConstant_four_five_lt_1176599705_830630697 :
    sharpMenuConstant 4 5 < (1176599705 / 830630697 : ℝ) :=
  sharpMenuConstant_four_five_le_absCap.trans_lt absCap_lt_1176599705_830630697

end SafeAgents.Rough.Cap4.FourFourFiveTighterM20

/-! ## Exact bracket against the audited symmetric witness -/

namespace SafeAgents.Rough.Cap4.FourFourFiveTighterBracketM20

open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.FiniteMenuCap
open SafeAgents.Rough.Cap3.SharpBudget
open SafeAgents.Rough.Cap3.Bridge
open SafeAgents.Rough.Cap4.FourFourFiveTighterM20
open SafeAgents.Rough.Cap4.FourFourFiveTighterBracketM13

/-- Exact rational bracket for the tightened four-action exponent-five cap. -/
theorem sharpMenuConstant_four_five_tighter_bracket :
    tightWitnessValue ≤ sharpMenuConstant 4 5 ∧
      sharpMenuConstant 4 5 ≤ (897737239 / 633765337 : ℝ) := by
  constructor
  · exact tightWitnessValue_le_sharpMenuConstant (by norm_num)
  · exact sharpMenuConstant_four_five_le_897737239_633765337

/-- Exact width of the tightened bracket. -/
lemma tighter_bracket_width :
    (897737239 / 633765337 : ℝ) - tightWitnessValue =
      1782259767049307345388200786354315420850774229042 / 57996340694172022789632507909813048626813099017690525970282927 := by
  norm_num [tightWitnessValue]

/-- The bracket has positive width below `10^-13`. -/
lemma tighter_bracket_width_lt :
    0 < (897737239 / 633765337 : ℝ) - tightWitnessValue ∧
      (897737239 / 633765337 : ℝ) - tightWitnessValue < 1 / 10000000000000 := by
  constructor <;> norm_num [tightWitnessValue]

/-- The tightened bracket is strictly narrower than the M10 bracket. -/
lemma tighter_bracket_width_lt_M10 :
    (897737239 / 633765337 : ℝ) - tightWitnessValue <
      (1176599705 / 830630697 : ℝ) - tightWitnessValue := by
  norm_num

end SafeAgents.Rough.Cap4.FourFourFiveTighterBracketM20
