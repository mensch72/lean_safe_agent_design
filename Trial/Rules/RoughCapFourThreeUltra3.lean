import Trial.Rules.RoughCapFourThreeUltra2
import Trial.Rules.RoughCapFourSymmetricThreeMax

/-!
# An ultra-sharp four-entry exponent-three cap, third refinement

The positive scalar bound is sharpened to the continued-fraction upper
convergent with numerator 4104437475904715305015764639386 and denominator 3415820381791275062183965564663.  The explicit rational
square certificate uses numerator 7215153629713257008357176256684 and denominator 22866748893751642941661654561087.  The resulting
universal cap has numerator 4793054570018155547847563714109 and denominator 3415820381791275062183965564663.

For the lower endpoint we use the reciprocal point with numerator 22866748893751642941661654561087 and
denominator 7215153629713257008357176256684, and the exact symmetric value with numerator 12466783689028468256509142344702318931304497345659446918882902323533979242322826511607436882415864367019006251980993861198918606196007784566374382317775184271 and
denominator 8884583556953986133458847155219261620548293691052330230901201544328167999203479685391986456522646947012607694864536456815020156962319503818779122303071087055.  The exact bracket width has numerator 1013120651823202210499568479586262411228865716198790864392345577888408980085484607848132197468464883778743621928288084479743322 and
denominator 30348141597571049520367519477312259003785023741246761176234492973741256173543689270865063701890107481918796576446661776896452781111128661981326651263435563153202111212612531959102304737465, approximately `3.33832847e-62`, and is proved below
`10⁻⁶¹`.  All arithmetic certificates are exact.
-/

namespace SafeAgents.Rough.Cap4.FourThreeUltra3.M8

open scoped Real
open Finset
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.Cap4.Symmetric
open SafeAgents.Rough.Cap3.SharpBudget

variable {A : Type} [DecidableEq A]

/-- The rational point used in the lower witness; its reciprocal is the
square point in the scalar certificate. -/
noncomputable def witnessRUltra3 : ℝ := (22866748893751642941661654561087 / 7215153629713257008357176256684 : ℝ)

/-- The exact symmetric four-entry exponent-three value at `witnessRUltra3`. -/
noncomputable def lowerWitnessUltra3 : ℝ := (12466783689028468256509142344702318931304497345659446918882902323533979242322826511607436882415864367019006251980993861198918606196007784566374382317775184271 / 8884583556953986133458847155219261620548293691052330230901201544328167999203479685391986456522646947012607694864536456815020156962319503818779122303071087055 : ℝ)

/-- Exact rational square certificate for the third ultra-sharp positive
one-variable bound.  Every coefficient is strictly positive. -/
lemma positive_keyPoly_nonneg {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ 36939937283142437745141881754474 * t ^ 5 + 32808234718461796288151087306136 * t ^ 3 -
      18429071008407329644608396163809 * t ^ 2 + 688617094113440242831799074723 := by
  have hcert : 36939937283142437745141881754474 * t ^ 5 + 32808234718461796288151087306136 * t ^ 3 -
      18429071008407329644608396163809 * t ^ 2 + 688617094113440242831799074723 =
      (((36939937283142437745141881754474 : ℝ)) * t ^ 3 + ((533054645139690458752485835531085356264048405570653563378808432 / 22866748893751642941661654561087 : ℝ)) * t ^ 2 + ((22924145696740102920761705386495337322242492988300559432335123882992221536308347774684434986616 / 522888204969891986257910773142318901695262780431941230614621569 : ℝ)) * t + ((82700616515954947318684099887057746379984387301440846180408820491993250826575975877196909969808442221095358183353588523503969 / 11956753282551059903636404179005045689050678986801401239736220024676829837942890510481298285503 : ℝ))) *
        (t - (7215153629713257008357176256684 / 22866748893751642941661654561087 : ℝ)) ^ 2 + ((43521343216899975953904084850348986147196447381173467174063542148139016104990527954554095214296 / 273412074896635774477473754928592513819493268460191243347020550758751124866415392255800388236010366126677333374539413080021761 : ℝ)) * t + (192547148430188806553388482926986294720614563823606993386300426915115121221373355909399859765556204176407436178751278157517197 / 6252045261180987441718094569895626785089620634546736674566807281970502702410210112066585478435334298356412789120565244815662445986144449724283486082863814207 : ℝ) := by
    ring
  rw [hcert]
  positivity

/-- The third ultra-sharp scalar positive-coefficient estimate. -/
lemma normalized_le_ultra3 {t : ℝ} (ht : 0 ≤ t) :
    3 / (1 + 3 * t ^ 3) - 2 / (1 + 3 * t ^ 2) ≤ (4104437475904715305015764639386 / 3415820381791275062183965564663 : ℝ) := by
  have h₃ : 0 < 1 + 3 * t ^ 3 := by positivity
  have h₂ : 0 < 1 + 3 * t ^ 2 := by positivity
  have hg : 3 / (1 + 3 * t ^ 3) - 2 / (1 + 3 * t ^ 2) =
      (1 + 9 * t ^ 2 - 6 * t ^ 3) / ((1 + 3 * t ^ 3) * (1 + 3 * t ^ 2)) := by
    field_simp [h₃.ne', h₂.ne']
    ring
  rw [hg, div_le_iff₀ (mul_pos h₃ h₂)]
  nlinarith [positive_keyPoly_nonneg ht]

/-- Power-mean relaxation for the third ultra-sharp positive estimate. -/
lemma ratio_le_of_power_mean_three_ultra3 {X Y : ℝ} (hX : 0 ≤ X) (hY : 0 ≤ Y)
    (hpow : X ^ 3 ≤ 3 * Y ^ 2) :
    3 / (1 + Y) - 2 / (1 + X) ≤ (4104437475904715305015764639386 / 3415820381791275062183965564663 : ℝ) := by
  let t : ℝ := Real.sqrt (X / 3)
  have ht : 0 ≤ t := Real.sqrt_nonneg _
  have htsq : t ^ 2 = X / 3 := by
    dsimp [t]
    exact Real.sq_sqrt (by linarith)
  have htX : 3 * t ^ 2 = X := by rw [htsq]; ring
  have ht3 : 0 ≤ 3 * t ^ 3 := by positivity
  have hsq : (3 * t ^ 3) ^ 2 ≤ Y ^ 2 := by
    calc
      (3 * t ^ 3) ^ 2 = X ^ 3 / 3 := by rw [← htX]; ring
      _ ≤ Y ^ 2 := by linarith
  have htY : 3 * t ^ 3 ≤ Y := (sq_le_sq₀ ht3 hY).mp hsq
  have hdent : 0 < 1 + 3 * t ^ 3 := by positivity
  have hfrac : 3 / (1 + Y) ≤ 3 / (1 + 3 * t ^ 3) :=
    div_le_div_of_nonneg_left (by norm_num) hdent (by linarith)
  calc
    3 / (1 + Y) - 2 / (1 + X) ≤ 3 / (1 + 3 * t ^ 3) - 2 / (1 + X) := by
      linarith
    _ = 3 / (1 + 3 * t ^ 3) - 2 / (1 + 3 * t ^ 2) := by rw [htX]
    _ ≤ (4104437475904715305015764639386 / 3415820381791275062183965564663 : ℝ) := normalized_le_ultra3 ht

/-- The third ultra-sharp positive estimate for at most three normalized ratios. -/
lemma normalized_pos_sum_le_ultra3 {s : Finset A} (hcard : s.card ≤ 3)
    {f : A → ℝ} (hf : ∀ a ∈ s, 0 ≤ f a) :
    3 / (1 + ∑ a ∈ s, f a ^ 3) - 2 / (1 + ∑ a ∈ s, f a ^ 2) ≤ (4104437475904715305015764639386 / 3415820381791275062183965564663 : ℝ) := by
  have hX : 0 ≤ ∑ a ∈ s, f a ^ 2 :=
    Finset.sum_nonneg fun a _ => sq_nonneg (f a)
  have hY : 0 ≤ ∑ a ∈ s, f a ^ 3 :=
    Finset.sum_nonneg fun a ha => pow_nonneg (hf a ha) 3
  exact ratio_le_of_power_mean_three_ultra3 hX hY
    (SafeAgents.Rough.Cap4.ThreeSign.M10.PowerTest.sum_sq_cubed_le_three_mul_sum_cube_sq
      hcard hf)

/-- Every exponent-three coefficient on a menu of cardinality at most four is
at most the third ultra-sharp scalar bound. -/
lemma menuCoeff_three_le_ultra3 {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 4) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a : A}
    (ha : a ∈ t) : SafeAgents.Rough.menuCoeff t 3 q a ≤ (4104437475904715305015764639386 / 3415820381791275062183965564663 : ℝ) := by
  classical
  have hsum2 : (∑ b ∈ t, (q a / q b) ^ 2) =
      1 + ∑ b ∈ t.erase a, (q a / q b) ^ 2 := by
    calc
      (∑ b ∈ t, (q a / q b) ^ 2) =
          (q a / q a) ^ 2 + ∑ b ∈ t.erase a, (q a / q b) ^ 2 :=
        (Finset.add_sum_erase t (fun b => (q a / q b) ^ 2) ha).symm
      _ = 1 + ∑ b ∈ t.erase a, (q a / q b) ^ 2 := by
        rw [div_self (hq a ha).ne']
        norm_num
  have hsum3 : (∑ b ∈ t, (q a / q b) ^ 3) =
      1 + ∑ b ∈ t.erase a, (q a / q b) ^ 3 := by
    calc
      (∑ b ∈ t, (q a / q b) ^ 3) =
          (q a / q a) ^ 3 + ∑ b ∈ t.erase a, (q a / q b) ^ 3 :=
        (Finset.add_sum_erase t (fun b => (q a / q b) ^ 3) ha).symm
      _ = 1 + ∑ b ∈ t.erase a, (q a / q b) ^ 3 := by
        rw [div_self (hq a ha).ne']
        norm_num
  rw [SafeAgents.Rough.Cap3.NegativeMassThreeM10.menuCoeff_three_eq_normalized ht hq ha,
    hsum2, hsum3]
  have hcardErase : (t.erase a).card ≤ 3 := by
    rw [Finset.card_erase_of_mem ha]
    omega
  have hratio (b : A) (hb : b ∈ t.erase a) : 0 ≤ q a / q b :=
    (div_pos (hq a ha) (hq b (Finset.mem_erase.1 hb).2)).le
  exact normalized_pos_sum_le_ultra3 hcardErase hratio

/-- The third ultra-sharp absolute-coefficient cap on menus with at most
four entries. -/
lemma sum_abs_menuCoeff_three_le_ultra3 {t : Finset A}
    (ht : t.Nonempty) (hcard : t.card ≤ 4) {q : A → ℝ}
    (hq : ∀ a ∈ t, 0 < q a) :
    (∑ a ∈ t, |SafeAgents.Rough.menuCoeff t 3 q a|) ≤ (4793054570018155547847563714109 / 3415820381791275062183965564663 : ℝ) := by
  have h := SafeAgents.Rough.Cap4.TwoCap.M7Exact.sum_abs_le_two_mul_sub_one_of_card_le_four
    (fun a => SafeAgents.Rough.menuCoeff t 3 q a) ht hcard
    (SafeAgents.Rough.sum_menuCoeff ht hq)
    (by norm_num : (0 : ℝ) ≤ 1 / 10)
    (fun a ha => menuCoeff_three_le_ultra3 ht hcard hq ha)
    (fun a ha => SafeAgents.Rough.Cap4.ThreeBelow27.M10.neg_menuCoeff_three_le_one_tenth ht hq ha)
    (by norm_num : (1 : ℝ) + 4 * (1 / 10) ≤ 2 * (4104437475904715305015764639386 / 3415820381791275062183965564663 : ℝ) - 1)
  norm_num at h ⊢
  exact h

/-- Exact arithmetic for the sign cases, the cap identity, and the strict
improvement over the second ultra cap. -/
lemma sign_case_cap_certificate :
    (1 + 4 * (1 / 10 : ℝ) = 7 / 5) ∧
      (2 * (4104437475904715305015764639386 / 3415820381791275062183965564663 : ℝ) - 1 = (4793054570018155547847563714109 / 3415820381791275062183965564663 : ℝ)) ∧
      (7 / 5 : ℝ) ≤ (4793054570018155547847563714109 / 3415820381791275062183965564663 : ℝ) ∧
      (4793054570018155547847563714109 / 3415820381791275062183965564663 : ℝ) < (7942149297303281 / 5660055617696637 : ℝ) := by
  norm_num

/-- The third ultra-sharp cap packaged as a finite menu-mean bound. -/
lemma menuMeanBound_fin_four_three_ultra3 :
    SafeAgents.Rough.MenuMeanBound (Fin 4) 4 3 (4793054570018155547847563714109 / 3415820381791275062183965564663 : ℝ) := by
  apply SafeAgents.Rough.Cap3.Bridge.menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_three_le_ultra3 ht hcard hq

/-- The third ultra-sharp coefficient cap uniformly over all action types. -/
lemma universalMenuBound_four_three_ultra3 :
    SafeAgents.Rough.Cap3.SharpBudget.UniversalMenuBound 4 3 (4793054570018155547847563714109 / 3415820381791275062183965564663 : ℝ) := by
  classical
  intro Ar
  apply SafeAgents.Rough.Cap3.Bridge.menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_three_le_ultra3 ht hcard hq

/-- The sharp universal exponent-three constant at budget four is at most
the third ultra-sharp cap. -/
lemma sharpMenuConstant_four_three_le_ultra3 :
    SafeAgents.Rough.Cap3.SharpBudget.sharpMenuConstant 4 3 ≤ (4793054570018155547847563714109 / 3415820381791275062183965564663 : ℝ) :=
  SafeAgents.Rough.Cap3.SharpBudget.sharpMenuConstant_le_of_bound
    (by norm_num) universalMenuBound_four_three_ultra3

/-- The algebraic identity relating the symmetric family to the scalar
bound at the reciprocal point. -/
lemma fThree_eq_two_mul_scalar_sub_one {r : ℝ} (hr : 0 < r) :
    fThree r = 2 * (3 / (1 + 3 * (1 / r) ^ 3) -
      2 / (1 + 3 * (1 / r) ^ 2)) - 1 := by
  unfold fThree
  field_simp [hr.ne']
  ring

/-- Exact evaluation of the new symmetric lower witness. -/
lemma fThree_witnessRUltra3 :
    fThree witnessRUltra3 = lowerWitnessUltra3 := by
  norm_num [fThree, witnessRUltra3, lowerWitnessUltra3]

/-- The new rational menu is an exact lower witness for the sharp constant. -/
lemma sum_abs_menuCoeff_fourQ_three_witnessRUltra3 :
    (∑ a : Fin 4, |menuCoeff (Finset.univ : Finset (Fin 4)) 3
      (fourQ witnessRUltra3) a|) = lowerWitnessUltra3 := by
  rw [sum_abs_menuCoeff_fourQ_three_of_two_le
    (by norm_num [witnessRUltra3] : (2 : ℝ) ≤ witnessRUltra3),
    fThree_witnessRUltra3]

/-- The new lower witness applies at every budget at least four. -/
theorem lowerWitnessUltra3_le_sharpMenuConstant {K : ℕ} (hK : 4 ≤ K) :
    lowerWitnessUltra3 ≤ sharpMenuConstant K 3 := by
  have h := fourQ_three_le_sharpMenuConstant hK
    (r := witnessRUltra3) (by norm_num [witnessRUltra3])
  change fThree witnessRUltra3 ≤ sharpMenuConstant K 3 at h
  rwa [fThree_witnessRUltra3] at h

/-- The new lower endpoint strictly improves the previous symmetric witness. -/
lemma witness_tighter_lt_lowerWitnessUltra3 :
    SafeAgents.Rough.Cap4.SymmetricThreeMax.fourSymmetricThreeWitnessTighterValue <
      lowerWitnessUltra3 := by
  norm_num [lowerWitnessUltra3,
    SafeAgents.Rough.Cap4.SymmetricThreeMax.fourSymmetricThreeWitnessTighterValue]

/-- The exact sharp-constant bracket with width below `10⁻⁶¹`. -/
lemma sharpMenuConstant_four_three_bracket_ultra3 :
    lowerWitnessUltra3 ≤ sharpMenuConstant 4 3 ∧
      sharpMenuConstant 4 3 ≤ (4793054570018155547847563714109 / 3415820381791275062183965564663 : ℝ) :=
  ⟨lowerWitnessUltra3_le_sharpMenuConstant (by norm_num),
    sharpMenuConstant_four_three_le_ultra3⟩

/-- Exact bracket width, positivity, and the `10⁻⁶¹` bound. -/
lemma bracket_gap_certificate :
    (0 : ℝ) < (4793054570018155547847563714109 / 3415820381791275062183965564663 : ℝ) - lowerWitnessUltra3 ∧
      ((4793054570018155547847563714109 / 3415820381791275062183965564663 : ℝ) - lowerWitnessUltra3 = (1013120651823202210499568479586262411228865716198790864392345577888408980085484607848132197468464883778743621928288084479743322 / 30348141597571049520367519477312259003785023741246761176234492973741256173543689270865063701890107481918796576446661776896452781111128661981326651263435563153202111212612531959102304737465 : ℝ)) ∧
      ((4793054570018155547847563714109 / 3415820381791275062183965564663 : ℝ) - lowerWitnessUltra3 < 1 / 10000000000000000000000000000000000000000000000000000000000000) := by
  constructor
  · norm_num [lowerWitnessUltra3]
  constructor
  · norm_num [lowerWitnessUltra3]
  · norm_num [lowerWitnessUltra3]

/-- The new bracket is strictly narrower than the second ultra bracket. -/
lemma bracket_width_ultra3_lt_ultra2 :
    (4793054570018155547847563714109 / 3415820381791275062183965564663 : ℝ) - lowerWitnessUltra3 <
      (7942149297303281 / 5660055617696637 : ℝ) - SafeAgents.Rough.Cap4.SymmetricThreeMax.fourSymmetricThreeWitnessTighterValue := by
  norm_num [lowerWitnessUltra3,
    SafeAgents.Rough.Cap4.SymmetricThreeMax.fourSymmetricThreeWitnessTighterValue]

/-- The new sharp-constant upper bound is strictly below the second ultra cap. -/
lemma sharpMenuConstant_four_three_lt_ultra2 :
    sharpMenuConstant 4 3 < (7942149297303281 / 5660055617696637 : ℝ) :=
  sharpMenuConstant_four_three_le_ultra3.trans_lt (by norm_num)

end SafeAgents.Rough.Cap4.FourThreeUltra3.M8
