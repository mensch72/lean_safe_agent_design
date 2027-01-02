import Trial.Rules.RoughCapFourFourFiveTighterM4Next

/-!
# A further sharpened four-action exponent-five cap

The next upper convergent positive scalar bound is
`185305519811 / 153366004147 = 1.2082568157242086...`, strictly below the
previous positive bound `19195941749 / 15887302682`. An exact
square-plus-affine certificate centered at `171111560118 / 322839230267`
proves positivity of the scalar key polynomial. The induced
absolute-coefficient cap is `217245035475 / 153366004147`, strictly below
`11252290408 / 7943651341` by `1 / 1218286064506128111127`.
-/

namespace SafeAgents.Rough.Cap4.FourFourFiveTighterM3Next

open scoped Real
open Finset Set
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.FiniteMenuCap
open SafeAgents.Rough.Cap3.SharpBudget
open SafeAgents.Rough.Cap3.Bridge

set_option maxRecDepth 4000

/-- The next upper-convergent positive-coefficient cap. -/
noncomputable def positiveCap : ℝ := 185305519811 / 153366004147

/-- The induced absolute-coefficient cap, namely `2 * positiveCap - 1`. -/
noncomputable def absCap : ℝ := 217245035475 / 153366004147

/-- The equalized three-ratio positive scalar. -/
noncomputable def orderedNormFive (t : ℝ) : ℝ :=
  5 / (1 + 3 * t ^ 5) - 4 / (1 + 3 * t ^ 4)

set_option maxHeartbeats 256000000 in
/-- Exact square-plus-affine certificate for the next upper convergent. -/
lemma positive_keyPoly_nonneg {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ 1667749678299 * t ^ 9 +
      2396308609197 * t ^ 5 -
      1744573502772 * t ^ 4 +
      31939515664 := by
  have hcert :
      1667749678299 * t ^ 9 +
      2396308609197 * t ^ 5 -
      1744573502772 * t ^ 4 +
      31939515664 =
        ((1667749678299 : ℝ) * t ^ 7 +
          (570742498680068996958564 / 322839230267 : ℝ) * t ^ 6 +
          (146490959062188242732194924561425828 / 104225168599389048891289 : ℝ) * t ^ 5 +
          (33421728731084133862536997877582520468826570272 / 33647973205075059030532970521444163 : ℝ) * t ^ 4 +
          (33179381871617229236213791543814731000425077319178059863757 / 10862885769571072995376851453908035200140081521 : ℝ) * t ^ 3 +
          (4258031846852483158752763980921395398612559306536889733553599308790720 / 3506965680326673136576732772969669913019565208814270596107 : ℝ) * t ^ 2 +
          (485732314898038160731010102255732785143645374245246888681969458160076257080937452 / 1132186100809449140521338971807280698456305273724612243012235126770569 : ℝ) * t ^ 1 +
          (41557207100965481890092738085535448109755400825380634112356314574507150521307559249114293392 / 365514089304318626166193792746451714556039729702026556667114337789829661469611923 : ℝ)) *
          (t - (171111560118 / 322839230267 : ℝ)) ^ 2 +
        (529458877506233618507656166192871280095508741409423950856557978789883716174878864 / 118002287242749722790404929267417799422754265972872990824403649764148037929894701232525673441 : ℝ) * t +
        (69828285100782799027619518522027493131342844940542648559870870120997328208992344011086322800 / 38095767583194754282181954737935742568336984151772906260304628049163008658325525454270524598008245238747 : ℝ) := by
    ring
  rw [hcert]
  positivity

/-- The equalized three-ratio positive scalar is at most
`185305519811 / 153366004147`. -/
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
      (1667749678299 * t ^ 9 +
      2396308609197 * t ^ 5 -
      1744573502772 * t ^ 4 +
      31939515664) /
        153366004147 := by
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
`185305519811 / 153366004147`. -/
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

/-! ## Explicit cap, strict improvement, and canonical bounds -/

/-- Explicit-fraction form of the sharpened canonical finite menu cap. -/
lemma menuMeanBound_fin_four_five_217245035475_153366004147 :
    MenuMeanBound (Fin 4) 4 5 (217245035475 / 153366004147) := by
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

/-- The new cap strictly improves the previous cap. -/
lemma absCap_lt_11252290408_7943651341 :
    absCap < (11252290408 / 7943651341 : ℝ) := by
  norm_num [absCap]

/-- The exact absolute-cap improvement over the previous cap. -/
lemma absCap_gap :
    (11252290408 / 7943651341 : ℝ) - absCap = 1 / 1218286064506128111127 := by
  norm_num [absCap]

/-- The exact positive-scalar-cap improvement over the previous cap. -/
lemma positiveCap_gap :
    (19195941749 / 15887302682 : ℝ) - positiveCap = 1 / 2436572129012256222254 := by
  norm_num [positiveCap]

/-- Explicit-fraction upper bound for the sharp constant. -/
lemma sharpMenuConstant_four_five_le_217245035475_153366004147 :
    sharpMenuConstant 4 5 ≤ (217245035475 / 153366004147 : ℝ) := by
  change sharpMenuConstant 4 5 ≤ absCap
  exact sharpMenuConstant_four_five_le_absCap

/-- The sharp constant is strictly below the previously committed cap. -/
theorem sharpMenuConstant_four_five_lt_11252290408_7943651341 :
    sharpMenuConstant 4 5 < (11252290408 / 7943651341 : ℝ) :=
  sharpMenuConstant_four_five_le_absCap.trans_lt absCap_lt_11252290408_7943651341

end SafeAgents.Rough.Cap4.FourFourFiveTighterM3Next

/-! ## Exact bracket against the audited symmetric witness -/

namespace SafeAgents.Rough.Cap4.FourFourFiveTighterBracketM3Next

open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.FiniteMenuCap
open SafeAgents.Rough.Cap3.SharpBudget
open SafeAgents.Rough.Cap3.Bridge
open SafeAgents.Rough.Cap4.FourFourFiveTighterM3Next
open SafeAgents.Rough.Cap4.FourFourFiveTighterBracketM13

/-- Exact rational bracket for the next four-action exponent-five cap. -/
theorem sharpMenuConstant_four_five_tighter_bracket :
    tightWitnessValue ≤ sharpMenuConstant 4 5 ∧
      sharpMenuConstant 4 5 ≤ (217245035475 / 153366004147 : ℝ) := by
  constructor
  · exact tightWitnessValue_le_sharpMenuConstant (by norm_num)
  · exact sharpMenuConstant_four_five_le_217245035475_153366004147

/-- Exact width of the next bracket. -/
lemma tighter_bracket_width :
    (217245035475 / 153366004147 : ℝ) - tightWitnessValue =
      431283844734588167647889235818649716273666548760288 / 14034637914274587891963169510961118275382312995355640335881958437 := by
  norm_num [tightWitnessValue]

/-- The bracket has positive width below `10^-13`. -/
lemma tighter_bracket_width_lt :
    0 < (217245035475 / 153366004147 : ℝ) - tightWitnessValue ∧
      (217245035475 / 153366004147 : ℝ) - tightWitnessValue < 1 / 10000000000000 := by
  constructor <;> norm_num [tightWitnessValue]

/-- The next bracket is strictly narrower than the previous bracket. -/
lemma tighter_bracket_width_lt_previous :
    (217245035475 / 153366004147 : ℝ) - tightWitnessValue <
      (11252290408 / 7943651341 : ℝ) - tightWitnessValue := by
  norm_num

end SafeAgents.Rough.Cap4.FourFourFiveTighterBracketM3Next
