import Trial.Rules.RoughCapFourTwoBracketUltra
import Trial.Rules.RoughCapFourFiveTwoSeparation

/-!
# A fourth ultra-sharp four-entry exponent-two bracket and cap

The symmetric exponent-two critical polynomial is
`critTwo r = r ^ 4 - 4 r ^ 3 - 18 r ^ 2 - 36 r + 9`; its unique maximizer on
`r ≥ 3` is bracketed by two consecutive continued-fraction convergents

`14110580557974066227184377098346549480315 / 1965089207059258083106012502517894232898 < r₀ < 23113127432376731604572877323567028745607 / 3218815630734748773163302025073079228759`.

The decreasing reduced critical-value function `gTwo` evaluated at the lower
endpoint gives the exact rational cap `ultra4Cap`, while `fTwo` evaluated at
the upper endpoint gives the exact rational lower witness `ultra4WitnessValue`.
The certified value bracket has width about `3.44 * 10^-81`, below `10^-80`.
All arithmetic certificates are exact.
-/

namespace SafeAgents.Rough.Cap4.TwoUltra4.M5

open scoped Real
open Finset Set
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.FiniteMenuCap
open SafeAgents.Rough.Cap3.SharpBudget
open SafeAgents.Rough.Cap3.Bridge
open SafeAgents.Rough.Cap3.NegativeBoundM9
open SafeAgents.Rough.Cap4.TwoCap.M7Exact
open SafeAgents.Rough.Cap4.Symmetric
open SafeAgents.Rough.Cap4.SymmetricMax.M7
open SafeAgents.Rough.Cap4.SymmetricTwoMax.M9
open SafeAgents.Rough.Cap4.TwoCapSharp
open SafeAgents.Rough.Cap4.TwoBracketUltra
open SafeAgents.Rough.Cap4.FiveTwoSeparationM7

/-- Lower continued-fraction convergent bracketing the exponent-two maximizer. -/
noncomputable def ultra4Lower : ℝ :=
  14110580557974066227184377098346549480315 / 1965089207059258083106012502517894232898

/-- Upper continued-fraction convergent bracketing the exponent-two maximizer. -/
noncomputable def ultra4Upper : ℝ :=
  23113127432376731604572877323567028745607 / 3218815630734748773163302025073079228759

/-- The reduced critical-value cap at the lower endpoint. -/
noncomputable def ultra4Cap : ℝ := gTwo ultra4Lower

/-- The exact rational value of `ultra4Cap`. -/
noncomputable def ultra4CapFrac : ℝ :=
  353895054266863606824710343418328633743537320086522110429972732212281197834481233 / 258427158394406576439750499463030241494329402310733533145012138502913479390783369

/-- The exact symmetric value at the upper endpoint. -/
noncomputable def ultra4WitnessValue : ℝ :=
  3170993540943421386886690937350224319210402732893604450999225294531253621586543891639743882370740722501928560612311060481 / 2315575875369772204355642873930983059720526807367681761846259468069656791731978034842545456026545341287847833995940706966

lemma ultra4Cap_eq_ultra4CapFrac : ultra4Cap = ultra4CapFrac := by
  norm_num [ultra4Cap, ultra4CapFrac, gTwo, ultra4Lower]

lemma ultra4Lower_lt_ultra4Upper : ultra4Lower < ultra4Upper := by
  norm_num [ultra4Lower, ultra4Upper]

lemma critTwo_ultra4Lower_neg : critTwo ultra4Lower < 0 := by
  norm_num [critTwo, ultra4Lower]

lemma critTwo_ultra4Upper_pos : 0 < critTwo ultra4Upper := by
  norm_num [critTwo, ultra4Upper]

lemma three_lt_ultra4Lower : (3 : ℝ) < ultra4Lower := by
  norm_num [ultra4Lower]

lemma three_le_ultra4Upper : (3 : ℝ) ≤ ultra4Upper := by
  norm_num [ultra4Upper]

lemma one_lt_ultra4Cap : (1 : ℝ) < ultra4Cap := by
  rw [ultra4Cap_eq_ultra4CapFrac]
  norm_num [ultra4CapFrac]

lemma sign_threshold_lt_ultra4Cap :
    (1 : ℝ) + 4 * (4499 / 50000) ≤ ultra4Cap := by
  rw [ultra4Cap_eq_ultra4CapFrac]
  norm_num [ultra4CapFrac]

/-- The unique exponent-two symmetric maximizer lies between the two
continued-fraction convergents. -/
theorem exists_fTwo_unique_maximizer_ultra4Interval :
    ∃ r₀ ∈ Ioo ultra4Lower ultra4Upper,
      critTwo r₀ = 0 ∧
      IsMaxOn fTwo (Set.Ici 3) r₀ ∧
      ∀ r ∈ Set.Ici 3, r ≠ r₀ → fTwo r < fTwo r₀ := by
  obtain ⟨r₀, hr₀, hroot, hmax, hunique⟩ :=
    exists_fTwo_unique_maximizer_ultraInterval
  have hr₀3 : (3 : ℝ) < r₀ :=
    (by norm_num [ultraLower] : (3 : ℝ) < ultraLower).trans hr₀.1
  have hlow : ultra4Lower < r₀ := by
    by_contra! h
    rcases eq_or_lt_of_le h with heq | hlt
    · rw [heq] at hroot
      exact (ne_of_lt critTwo_ultra4Lower_neg) hroot
    · have hpos := critTwo_pos_of_root_lt (r := ultra4Lower) (r₀ := r₀)
        (by norm_num [ultra4Lower]) hr₀3 hlt hroot
      linarith [critTwo_ultra4Lower_neg]
  have hhigh : r₀ < ultra4Upper := by
    by_contra! h
    rcases eq_or_lt_of_le h with heq | hlt
    · have hz : critTwo ultra4Upper = 0 := by rwa [heq]
      exact (ne_of_gt critTwo_ultra4Upper_pos) hz
    · have hneg := critTwo_neg_of_lt_root (r := ultra4Upper) (r₀ := r₀)
        (by norm_num [ultra4Upper]) hr₀3 hlt hroot
      linarith [critTwo_ultra4Upper_pos]
  exact ⟨r₀, ⟨hlow, hhigh⟩, hroot, hmax, hunique⟩

/-- Every admissible value of the symmetric exponent-two family is at most
`ultra4Cap`. -/
lemma fTwo_le_ultra4Cap {r : ℝ} (hr : r ∈ Set.Ici (3 : ℝ)) :
    fTwo r ≤ ultra4Cap := by
  obtain ⟨r₀, hr₀, hroot, _hmax, hunique⟩ :=
    exists_fTwo_unique_maximizer_ultra4Interval
  have hr₀3 : (3 : ℝ) < r₀ := three_lt_ultra4Lower.trans hr₀.1
  have hcap : fTwo r₀ ≤ ultra4Cap := by
    calc
      fTwo r₀ = gTwo r₀ := fTwo_eq_gTwo_of_critTwo_eq_zero (by linarith) hroot
      _ ≤ gTwo ultra4Lower :=
        le_of_lt (strictAntiOn_gTwo
          (by norm_num [ultra4Lower] : (3 : ℝ) ≤ ultra4Lower)
          hr₀3.le hr₀.1)
      _ = ultra4Cap := rfl
  by_cases h : r = r₀
  · subst r
    exact hcap
  · exact (hunique r hr h).le.trans hcap

/-- The normalized positive-coefficient expression is bounded by half the new
ultra cap plus one half. -/
lemma capNorm_le_ultra4Cap_half {X : ℝ} (hX : 0 ≤ X) :
    capNorm X ≤ (ultra4Cap + 1) / 2 := by
  by_cases hX0 : X = 0
  · subst X
    have h0 : capNorm 0 = 1 := by norm_num [capNorm]
    have h1 : (1 : ℝ) ≤ (ultra4Cap + 1) / 2 := by linarith [one_lt_ultra4Cap]
    rw [h0]
    exact h1
  · have hXpos : 0 < X := lt_of_le_of_ne hX (Ne.symm hX0)
    by_cases hXle : X ≤ 1
    · have hmem : (3 / X) ∈ Set.Ici (3 : ℝ) := by
        rw [Set.mem_Ici, le_div_iff₀ hXpos]
        nlinarith
      have hle : fTwo (3 / X) ≤ ultra4Cap := fTwo_le_ultra4Cap hmem
      have hrel : fTwo (3 / X) = 2 * capNorm X - 1 :=
        fTwo_div_three_eq_capNorm hXpos
      rw [hrel] at hle
      linarith
    · have hXge : (1 : ℝ) ≤ X := le_of_not_ge hXle
      have hle1 : capNorm X ≤ 1 := capNorm_le_one_of_one_le hXge
      have hhalf : (1 : ℝ) ≤ (ultra4Cap + 1) / 2 := by
        linarith [one_lt_ultra4Cap]
      linarith

/-- Cauchy's inequality in the form needed for the normalized coefficient. -/
lemma normalized_le_ultra4Cap_half {X Y : ℝ} (hX : 0 ≤ X)
    (hXY : X ^ 2 ≤ 3 * Y) :
    2 / (1 + Y) - 1 / (1 + X) ≤ (ultra4Cap + 1) / 2 := by
  have hY : 0 ≤ Y := by nlinarith [sq_nonneg X]
  have hYden : 0 < 1 + Y := by linarith
  have hXden : 0 < 1 + X := by linarith
  have hXsqden : 0 < 3 + X ^ 2 := by positivity
  have hcompare : 2 / (1 + Y) ≤ 6 / (3 + X ^ 2) := by
    apply (div_le_div_iff₀ hYden hXsqden).2
    nlinarith
  have h1 : 2 / (1 + Y) - 1 / (1 + X) ≤ capNorm X := by
    dsimp [capNorm]
    exact sub_le_sub_right hcompare (1 / (1 + X))
  exact h1.trans (capNorm_le_ultra4Cap_half hX)

variable {A : Type} [DecidableEq A]

/-- Every exponent-two coefficient on a menu of cardinality at most four is
at most `(ultra4Cap + 1) / 2`. -/
lemma menuCoeff_two_le_ultra4Cap_half {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 4) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a : A}
    (ha : a ∈ t) :
    menuCoeff t 2 q a ≤ (ultra4Cap + 1) / 2 := by
  classical
  let X : ℝ := ∑ b ∈ t.erase a, q a / q b
  let Y : ℝ := ∑ b ∈ t.erase a, (q a / q b) ^ 2
  have hX : 0 ≤ X := by
    dsimp [X]
    exact sum_nonneg fun b hb =>
      (div_pos (hq a ha) (hq b (mem_erase.1 hb).2)).le
  have hY : 0 ≤ Y := by
    dsimp [Y]
    exact sum_nonneg fun b _ => sq_nonneg _
  have hcheb : X ^ 2 ≤ ((t.erase a).card : ℝ) * Y := by
    dsimp [X, Y]
    exact sq_sum_le_card_mul_sum_sq
  have hcardErase : (t.erase a).card ≤ 3 := by
    rw [Finset.card_erase_of_mem ha]
    omega
  have hcardEraseR : ((t.erase a).card : ℝ) ≤ 3 := by exact_mod_cast hcardErase
  have hXY : X ^ 2 ≤ 3 * Y :=
    hcheb.trans (mul_le_mul_of_nonneg_right hcardEraseR hY)
  have hneg := neg_menuCoeff_two_eq_sub ht hq ha
  have hcoeff : menuCoeff t 2 q a = 2 / (1 + Y) - 1 / (1 + X) := by
    dsimp [X, Y]
    linarith
  rw [hcoeff]
  exact normalized_le_ultra4Cap_half hX hXY

/-- The new ultra-sharp exact four-entry exponent-two absolute-coefficient
cap. -/
lemma sum_abs_menuCoeff_two_le_ultra4Cap {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 4) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) :
    (∑ a ∈ t, |menuCoeff t 2 q a|) ≤ ultra4Cap := by
  have h := sum_abs_le_two_mul_sub_one_of_card_le_four
    (fun a => menuCoeff t 2 q a) ht hcard (sum_menuCoeff ht hq)
    (by norm_num : (0 : ℝ) ≤ 4499 / 50000)
    (fun a ha => menuCoeff_two_le_ultra4Cap_half ht hcard hq ha)
    (fun a ha => neg_menuCoeff_two_le_cap4 ht hq ha)
    (by
      have h2 : (1 : ℝ) + 4 * (4499 / 50000) ≤ ultra4Cap :=
        sign_threshold_lt_ultra4Cap
      nlinarith)
  have heq : 2 * ((ultra4Cap + 1) / 2) - 1 = ultra4Cap := by ring
  linarith

/-- The explicit rational cap fraction bounds every four-entry exponent-two
absolute coefficient sum. -/
lemma sum_abs_menuCoeff_two_le_ultra4CapFrac {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 4) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) :
    (∑ a ∈ t, |menuCoeff t 2 q a|) ≤ ultra4CapFrac := by
  rw [← ultra4Cap_eq_ultra4CapFrac]
  exact sum_abs_menuCoeff_two_le_ultra4Cap ht hcard hq

/-- The ultra cap packaged as a finite menu-mean bound. -/
lemma menuMeanBound_fin_four_two_ultra4Cap :
    MenuMeanBound (Fin 4) 4 2 ultra4Cap := by
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_two_le_ultra4Cap ht hcard hq

/-- The explicit rational cap packaged as a finite menu-mean bound. -/
lemma menuMeanBound_fin_four_two_ultra4CapFrac :
    MenuMeanBound (Fin 4) 4 2 ultra4CapFrac := by
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_two_le_ultra4CapFrac ht hcard hq

/-- The ultra cap uniformly over all action types. -/
lemma universalMenuBound_four_two_ultra4Cap :
    UniversalMenuBound 4 2 ultra4Cap := by
  classical
  intro Ar
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_two_le_ultra4Cap ht hcard hq

/-- The explicit rational cap uniformly over all action types. -/
lemma universalMenuBound_four_two_ultra4CapFrac :
    UniversalMenuBound 4 2 ultra4CapFrac := by
  classical
  intro Ar
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_two_le_ultra4CapFrac ht hcard hq

/-- The sharp budget-four exponent-two constant is at most `ultra4Cap`. -/
lemma sharpMenuConstant_four_two_le_ultra4Cap :
    sharpMenuConstant 4 2 ≤ ultra4Cap :=
  sharpMenuConstant_le_of_bound (by norm_num) universalMenuBound_four_two_ultra4Cap

/-- The sharp budget-four exponent-two constant is at most `ultra4CapFrac`. -/
lemma sharpMenuConstant_four_two_le_ultra4CapFrac :
    sharpMenuConstant 4 2 ≤ ultra4CapFrac :=
  sharpMenuConstant_le_of_bound (by norm_num) universalMenuBound_four_two_ultra4CapFrac

/-- Exact evaluation of the symmetric value at the upper endpoint. -/
lemma fTwo_ultra4Upper : fTwo ultra4Upper = ultra4WitnessValue := by
  norm_num [fTwo, ultra4Upper, ultra4WitnessValue]

/-- Sharp strict rational bounds for the unique exponent-two maximum. -/
theorem exists_fTwo_ultra4_value_bounds :
    ∃ r₀ ∈ Ioo ultra4Lower ultra4Upper,
      critTwo r₀ = 0 ∧
      IsMaxOn fTwo (Set.Ici 3) r₀ ∧
      ultra4WitnessValue < fTwo r₀ ∧
      fTwo r₀ < ultra4Cap := by
  obtain ⟨r₀, hr₀, hroot, hmax, hunique⟩ :=
    exists_fTwo_unique_maximizer_ultra4Interval
  have hr₀3 : (3 : ℝ) < r₀ := three_lt_ultra4Lower.trans hr₀.1
  refine ⟨r₀, hr₀, hroot, hmax, ?_, ?_⟩
  · have h := hunique ultra4Upper three_le_ultra4Upper (ne_of_gt hr₀.2)
    rwa [fTwo_ultra4Upper] at h
  · calc
      fTwo r₀ = gTwo r₀ := fTwo_eq_gTwo_of_critTwo_eq_zero (by linarith) hroot
      _ < gTwo ultra4Lower :=
        strictAntiOn_gTwo
          (by norm_num [ultra4Lower] : (3 : ℝ) ≤ ultra4Lower)
          hr₀3.le hr₀.1
      _ = ultra4Cap := rfl

/-- Exact rational certificate for the four-action `menuCoeff` sum at the
upper endpoint. -/
lemma sum_abs_menuCoeff_fourQ_two_ultra4Upper :
    (∑ a : Fin 4, |menuCoeff (Finset.univ : Finset (Fin 4)) 2
      (fourQ ultra4Upper) a|) = ultra4WitnessValue := by
  rw [sum_abs_menuCoeff_fourQ_two_of_three_le three_le_ultra4Upper,
    fTwo_ultra4Upper]

/-- The new exact endpoint value lower-bounds every sharp constant with `K ≥ 4`. -/
theorem ultra4WitnessValue_le_sharpMenuConstant {K : ℕ} (hK : 4 ≤ K) :
    ultra4WitnessValue ≤ sharpMenuConstant K 2 := by
  have h := fourQ_two_le_sharpMenuConstant hK (r := ultra4Upper)
    three_le_ultra4Upper
  change fTwo ultra4Upper ≤ sharpMenuConstant K 2 at h
  rwa [fTwo_ultra4Upper] at h

/-- The new exact endpoint value is strictly below every sharp constant with
`K ≥ 4`. -/
theorem ultra4WitnessValue_lt_sharpMenuConstant {K : ℕ} (hK : 4 ≤ K) :
    ultra4WitnessValue < sharpMenuConstant K 2 := by
  obtain ⟨r₀, hr₀, _hroot, _hmax, hwit, _hup⟩ :=
    exists_fTwo_ultra4_value_bounds
  have hr₀3 : (3 : ℝ) ≤ r₀ := three_lt_ultra4Lower.trans hr₀.1 |>.le
  exact hwit.trans_le (fourQ_two_le_sharpMenuConstant hK hr₀3)

/-- An exact rational bracket for the budget-four exponent-two sharp constant. -/
theorem sharpMenuConstant_four_two_bracket_ultra4 :
    ultra4WitnessValue ≤ sharpMenuConstant 4 2 ∧
      sharpMenuConstant 4 2 ≤ ultra4Cap :=
  ⟨ultra4WitnessValue_le_sharpMenuConstant (by norm_num),
    sharpMenuConstant_four_two_le_ultra4Cap⟩

/-- The same bracket with the explicit rational cap fraction. -/
theorem sharpMenuConstant_four_two_bracket_ultra4CapFrac :
    ultra4WitnessValue ≤ sharpMenuConstant 4 2 ∧
      sharpMenuConstant 4 2 ≤ ultra4CapFrac := by
  refine ⟨ultra4WitnessValue_le_sharpMenuConstant (by norm_num), ?_⟩
  have h := sharpMenuConstant_four_two_le_ultra4Cap
  rwa [ultra4Cap_eq_ultra4CapFrac] at h

/-- Exact bracket width, positivity, and the `10^-80` bound. -/
lemma ultra4_bracket_gap_certificate :
    (0 : ℝ) < ultra4Cap - ultra4WitnessValue ∧
      (ultra4Cap - ultra4WitnessValue =
        2058343615460902897022518889165198488860741283119823817710719750268040444816340001543755949260792510009001893956151428589 / 598407693518450783370094245931218425608271459640751511145655116817009309527919716267482772144949552063213002344408960941577694584655938421983926673045525021727397472491972633604141454277036506415248454) ∧
      (ultra4Cap - ultra4WitnessValue < 1 / 100000000000000000000000000000000000000000000000000000000000000000000000000000000) := by
  rw [ultra4Cap_eq_ultra4CapFrac]
  have hgap :
      ultra4CapFrac - ultra4WitnessValue =
        2058343615460902897022518889165198488860741283119823817710719750268040444816340001543755949260792510009001893956151428589 / 598407693518450783370094245931218425608271459640751511145655116817009309527919716267482772144949552063213002344408960941577694584655938421983926673045525021727397472491972633604141454277036506415248454 := by
    norm_num [ultra4CapFrac, ultra4WitnessValue]
  refine ⟨?_, hgap, ?_⟩
  · rw [hgap]
    norm_num
  · rw [hgap]
    norm_num

/-- The new cap is strictly below the previous ultra-sharp cap. -/
lemma ultra4Cap_lt_ultraCap : ultra4Cap < ultraCap := by
  rw [ultra4Cap_eq_ultra4CapFrac, ultraCap_eq_ultraCapFrac]
  norm_num [ultra4CapFrac, ultraCapFrac]

/-- The new lower witness strictly improves the previous sharp symmetric
witness. -/
lemma twoWitnessValue_lt_ultra4WitnessValue :
    twoWitnessValue < ultra4WitnessValue := by
  norm_num [ultra4WitnessValue, twoWitnessValue]

/-- The new bracket is strictly narrower than the previous ultra bracket. -/
lemma ultra4_bracket_width_lt_previous :
    ultra4Cap - ultra4WitnessValue < ultraCap - twoWitnessValue := by
  have h1 : ultra4Cap < ultraCap := ultra4Cap_lt_ultraCap
  have h2 : twoWitnessValue < ultra4WitnessValue :=
    twoWitnessValue_lt_ultra4WitnessValue
  linarith

/-- The new cap still leaves a strict four/five separation against the
optimized five-entry witness `145071799 / 101351399`. -/
theorem sharpMenuConstant_four_two_lt_five_ultra4 :
    sharpMenuConstant 4 2 < sharpMenuConstant 5 2 := by
  have h4 : sharpMenuConstant 4 2 ≤ ultra4Cap :=
    sharpMenuConstant_four_two_le_ultra4Cap
  have hsep : ultra4Cap < (145071799 / 101351399 : ℝ) := by
    rw [ultra4Cap_eq_ultra4CapFrac]
    norm_num [ultra4CapFrac]
  have h5 := witnessValue_le_sharpMenuConstant (K := 5) (by norm_num)
  exact (h4.trans_lt hsep).trans_le h5

end SafeAgents.Rough.Cap4.TwoUltra4.M5
