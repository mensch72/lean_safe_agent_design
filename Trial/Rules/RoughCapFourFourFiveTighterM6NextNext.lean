import Trial.Rules.RoughCapFourFourFiveTighterM5NextNext
import Trial.Rules.RoughCapFourFourFiveTighterM13

/-!
# A further sharpened four-action exponent-five cap (next upper convergent)

The next upper convergent positive scalar bound is
`248414379566577 / 205597333558331 = 1.20825681572420865897072145009835268...`, strictly below the
previous positive bound `10785346281248 / 8926369080553`. An exact
square-plus-affine certificate centered at `280346462992612 / 528934668459551`
proves positivity of the scalar key polynomial. The induced
absolute-coefficient cap is `291231425574823 / 205597333558331`, strictly below
`12644323481943 / 8926369080553` by
`14 / 1835237681319227540263237043`.
-/

namespace SafeAgents.Rough.Cap4.FourFourFiveTighterM6NextNext

open scoped Real
open Finset Set
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.FiniteMenuCap
open SafeAgents.Rough.Cap3.SharpBudget
open SafeAgents.Rough.Cap3.Bridge

set_option maxRecDepth 4000

/-- The next upper-convergent positive-coefficient cap. -/
noncomputable def positiveCap : ℝ := 248414379566577 / 205597333558331

/-- The induced absolute-coefficient cap, namely `2 * positiveCap - 1`. -/
noncomputable def absCap : ℝ := 291231425574823 / 205597333558331

/-- The equalized three-ratio positive scalar. -/
noncomputable def orderedNormFive (t : ℝ) : ℝ :=
  5 / (1 + 3 * t ^ 5) - 4 / (1 + 3 * t ^ 4)

set_option maxHeartbeats 256000000 in
/-- Exact square-plus-affine certificate for the next upper convergent. -/
lemma positive_keyPoly_nonneg {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ 2235729416099193 * t ^ 9 +
      3212411141399703 * t ^ 5 -
      2338716864675234 * t ^ 4 +
      42817046008246 := by
  have hcert :
      2235729416099193 * t ^ 9 +
      3212411141399703 * t ^ 5 -
      2338716864675234 * t ^ 4 +
      42817046008246 =
        ((2235729416099193 : ℝ) * t ^ 7 +
          (1253557668023892891556436324232 / 528934668459551 : ℝ) * t ^ 6 +
          (527145687581647931380993451550515159778860976 / 279771883498415135439323121601 : ℝ) * t ^ 5 +
          (197044571993764625245433339535074681669104441053175550812416 / 147981048442538337023353583375024943322861151 : ℝ) * t ^ 4 +
          (320493766428262926964202999463854524776042515387560475168959448008886187543 / 78272306796250771163536571186498300481772467443247032803201 : ℝ) * t ^ 3 +
          (67386970372007885146552224007161509953126909185173181903402448631528290152593891399349594 / 41400936644839162150653028125363239473217040603333697323757847444011822751 : ℝ) * t ^ 2 +
          (12594465863720233247891838926563644127705598919460744831502457571815263637962997647048376988736080349664 / 21898390698152877981626307220178417178209352326623193113456949489023284605618108825044801 : ℝ) * t +
          (1765406979087579749390157083228943044549051154487989788664969035808590010427459788325514320051511876646856593903477600 / 11582818023725208072182874138905425100261872400040752281618252928751555281772264789959349430719231344351 : ℝ)) *
          (t - (280346462992612 / 528934668459551 : ℝ)) ^ 2 +
        (18356138684015679623703737948405639716195130414643709577496130201049917454270104206099196375337976317184 / 6126554011206404660511911662727438902214007201224362217859120867379181299108565309578964281124074622575943343995846401 : ℝ) * t +
        (4345350538911905891008949652103316256429689422455249228728728535545421405210016305871113911232831413730219240145377546 / 3240546814716991950985435173512975386750907638880566446544914648338456144280767833165106988402543691654281514322650149168565077425951 : ℝ) := by
    ring
  rw [hcert]
  positivity

/-- The equalized three-ratio positive scalar is at most
`248414379566577 / 205597333558331`. -/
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
      (2235729416099193 * t ^ 9 +
      3212411141399703 * t ^ 5 -
      2338716864675234 * t ^ 4 +
      42817046008246) /
        205597333558331 := by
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
`248414379566577 / 205597333558331`. -/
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
lemma menuMeanBound_fin_four_five_291231425574823_205597333558331 :
    MenuMeanBound (Fin 4) 4 5 (291231425574823 / 205597333558331) := by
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
lemma absCap_lt_12644323481943_8926369080553 :
    absCap < (12644323481943 / 8926369080553 : ℝ) := by
  norm_num [absCap]

/-- The exact absolute-cap improvement over the previous cap. -/
lemma absCap_gap :
    (12644323481943 / 8926369080553 : ℝ) - absCap = 14 / 1835237681319227540263237043 := by
  norm_num [absCap]

/-- The exact positive-scalar-cap improvement over the previous cap. -/
lemma positiveCap_gap :
    (10785346281248 / 8926369080553 : ℝ) - positiveCap = 7 / 1835237681319227540263237043 := by
  norm_num [positiveCap]

/-- Explicit-fraction upper bound for the sharp constant. -/
lemma sharpMenuConstant_four_five_le_291231425574823_205597333558331 :
    sharpMenuConstant 4 5 ≤ (291231425574823 / 205597333558331 : ℝ) := by
  change sharpMenuConstant 4 5 ≤ absCap
  exact sharpMenuConstant_four_five_le_absCap

/-- The sharp constant is strictly below the previously committed cap. -/
theorem sharpMenuConstant_four_five_lt_12644323481943_8926369080553 :
    sharpMenuConstant 4 5 < (12644323481943 / 8926369080553 : ℝ) :=
  sharpMenuConstant_four_five_le_absCap.trans_lt absCap_lt_12644323481943_8926369080553

end SafeAgents.Rough.Cap4.FourFourFiveTighterM6NextNext

/-! ## Exact bracket against the audited symmetric witness -/

namespace SafeAgents.Rough.Cap4.FourFourFiveTighterBracketM6NextNext

open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.FiniteMenuCap
open SafeAgents.Rough.Cap3.SharpBudget
open SafeAgents.Rough.Cap3.Bridge
open SafeAgents.Rough.Cap4.FourFourFiveTighterM6NextNext
open SafeAgents.Rough.Cap4.FourFourFiveTighterBracketM13

/-- Exact rational bracket for the next four-action exponent-five cap. -/
theorem sharpMenuConstant_four_five_tighter_bracket :
    tightWitnessValue ≤ sharpMenuConstant 4 5 ∧
      sharpMenuConstant 4 5 ≤ (291231425574823 / 205597333558331 : ℝ) := by
  constructor
  · exact tightWitnessValue_le_sharpMenuConstant (by norm_num)
  · exact sharpMenuConstant_four_five_le_291231425574823_205597333558331

/-- Exact width of the next bracket. -/
lemma tighter_bracket_width :
    (291231425574823 / 205597333558331 : ℝ) - tightWitnessValue =
      578164690822791334510808763396695514993521123023474932 / 18814365991212756125981410896439221162494588593063549555572453313501 := by
  norm_num [tightWitnessValue]

/-- The bracket has positive width below `10^-13`. -/
lemma tighter_bracket_width_lt :
    0 < (291231425574823 / 205597333558331 : ℝ) - tightWitnessValue ∧
      (291231425574823 / 205597333558331 : ℝ) - tightWitnessValue < 1 / 10000000000000 := by
  constructor <;> norm_num [tightWitnessValue]

/-- The next bracket is strictly narrower than the previous bracket. -/
lemma tighter_bracket_width_lt_previous :
    (291231425574823 / 205597333558331 : ℝ) - tightWitnessValue <
      (12644323481943 / 8926369080553 : ℝ) - tightWitnessValue := by
  norm_num [tightWitnessValue]

end SafeAgents.Rough.Cap4.FourFourFiveTighterBracketM6NextNext
