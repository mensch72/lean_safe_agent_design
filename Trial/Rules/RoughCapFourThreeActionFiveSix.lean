import Trial.Rules.RoughCapFourThreeActionExact
import Trial.Rules.RoughCapThreeTwoLevelMaxFive
import Trial.Rules.RoughCapThreeTwoLevelMaxSix
import Trial.Rules.RoughCapThreeBetterWitness56

/-!
# Near-exact three-action caps at exponents five and six

The classified two-level maxima bound the normalized positive coefficients on
`0 ≤ t ≤ 5/8` and `0 ≤ t ≤ 2/3`, respectively.  On the complementary regions,
the elementary bounds `8/7` and `23/20` have shifted-polynomial certificates
with entirely nonnegative coefficients.  Power-mean propagation and the
three-number sign-case argument therefore give universal caps equal to the
classified maximum upper endpoints.
-/

namespace SafeAgents.Rough.Cap4.ThreeActionExactFiveSixM8

open scoped Real
open Finset Set
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.Cap3.SharpBudget

/-- The classified exponent-five maximum upper endpoint. -/
noncomputable def fiveCap : ℝ :=
  SafeAgents.Rough.Cap3.TwoLevelMaxFive.M9.fiveMaxUpper

/-- The classified exponent-six maximum upper endpoint. -/
noncomputable def sixCap : ℝ :=
  SafeAgents.Rough.Cap3.TwoLevelMaxSix.M8.maximumUpperSix

/-- Positive-coefficient bound corresponding to `fiveCap`. -/
noncomputable def fivePos : ℝ := (fiveCap + 1) / 2

/-- Positive-coefficient bound corresponding to `sixCap`. -/
noncomputable def sixPos : ℝ := (sixCap + 1) / 2

/-- Normalized exponent-five positive coefficient after power-mean reduction. -/
noncomputable def capNormFive (t : ℝ) : ℝ :=
  5 / (1 + 2 * t ^ 5) - 4 / (1 + 2 * t ^ 4)

/-- Normalized exponent-six positive coefficient after power-mean reduction. -/
noncomputable def capNormSix (t : ℝ) : ℝ :=
  6 / (1 + 2 * t ^ 6) - 5 / (1 + 2 * t ^ 5)

/-- The exponent-five two-level value is twice the normalized coefficient minus one. -/
lemma fFive_inv_eq_capNormFive {t : ℝ} (ht : 0 < t) :
    SafeAgents.Rough.Cap3.ExactCaseFiveSix.M7.fFive (1 / t) =
      2 * capNormFive t - 1 := by
  unfold SafeAgents.Rough.Cap3.ExactCaseFiveSix.M7.fFive
    SafeAgents.Rough.Cap3.ExactCaseFiveSix.M7.fFiveNum
    SafeAgents.Rough.Cap3.ExactCaseFiveSix.M7.fFiveDen capNormFive
  field_simp [ht.ne']
  ring

/-- The exponent-six two-level value is twice the normalized coefficient minus one. -/
lemma fSix_inv_eq_capNormSix {t : ℝ} (ht : 0 < t) :
    SafeAgents.Rough.Cap3.ExactCaseFiveSix.M7.fSix (1 / t) =
      2 * capNormSix t - 1 := by
  unfold SafeAgents.Rough.Cap3.ExactCaseFiveSix.M7.fSix
    SafeAgents.Rough.Cap3.ExactCaseFiveSix.M7.fSixNum
    SafeAgents.Rough.Cap3.ExactCaseFiveSix.M7.fSixDen capNormSix
  field_simp [ht.ne']
  ring

/-- Outside the exponent-five classified region, the normalized coefficient is
at most `8 / 7`.  After clearing denominators and shifting by `5 / 8`, every
coefficient in the displayed certificate is nonnegative. -/
lemma capNormFive_le_eight_sevenths {t : ℝ} (ht : 5 / 8 ≤ t) :
    capNormFive t ≤ 8 / 7 := by
  have ht0 : 0 ≤ t := by linarith
  have h₅ : 0 < 1 + 2 * t ^ 5 := by positivity
  have h₄ : 0 < 1 + 2 * t ^ 4 := by positivity
  have hg : capNormFive t =
      (1 + 10 * t ^ 4 - 8 * t ^ 5) /
        ((1 + 2 * t ^ 5) * (1 + 2 * t ^ 4)) := by
    unfold capNormFive
    field_simp [h₅.ne', h₄.ne']
    ring
  rw [hg, div_le_iff₀ (mul_pos h₅ h₄)]
  have hu : 0 ≤ t - 5 / 8 := by linarith
  have hcert : (8 / 7 : ℝ) *
        ((1 + 2 * t ^ 5) * (1 + 2 * t ^ 4)) -
        (1 + 10 * t ^ 4 - 8 * t ^ 5) =
      55347 / 4194304 + (4667625 / 3670016 : ℝ) * (t - 5 / 8) +
        (1509525 / 114688 : ℝ) * (t - 5 / 8) ^ 2 +
        (627645 / 14336 : ℝ) * (t - 5 / 8) ^ 3 +
        (284427 / 3584 : ℝ) * (t - 5 / 8) ^ 4 +
        (43983 / 448 : ℝ) * (t - 5 / 8) ^ 5 +
        (375 / 4 : ℝ) * (t - 5 / 8) ^ 6 +
        (450 / 7 : ℝ) * (t - 5 / 8) ^ 7 +
        (180 / 7 : ℝ) * (t - 5 / 8) ^ 8 +
        (32 / 7 : ℝ) * (t - 5 / 8) ^ 9 := by
    ring
  have hpoly : 0 ≤ (8 / 7 : ℝ) *
      ((1 + 2 * t ^ 5) * (1 + 2 * t ^ 4)) -
      (1 + 10 * t ^ 4 - 8 * t ^ 5) := by
    rw [hcert]
    positivity
  linarith

/-- Outside the exponent-six classified region, the normalized coefficient is
at most `23 / 20`.  The shifted certificate at `2 / 3` has nonnegative
coefficients throughout. -/
lemma capNormSix_le_twenty_three_twentieths {t : ℝ} (ht : 2 / 3 ≤ t) :
    capNormSix t ≤ 23 / 20 := by
  have ht0 : 0 ≤ t := by linarith
  have h₆ : 0 < 1 + 2 * t ^ 6 := by positivity
  have h₅ : 0 < 1 + 2 * t ^ 5 := by positivity
  have hg : capNormSix t =
      (1 + 12 * t ^ 5 - 10 * t ^ 6) /
        ((1 + 2 * t ^ 6) * (1 + 2 * t ^ 5)) := by
    unfold capNormSix
    field_simp [h₆.ne', h₅.ne']
    ring
  rw [hg, div_le_iff₀ (mul_pos h₆ h₅)]
  have hu : 0 ≤ t - 2 / 3 := by linarith
  have hcert : (23 / 20 : ℝ) *
        ((1 + 2 * t ^ 6) * (1 + 2 * t ^ 5)) -
        (1 + 12 * t ^ 5 - 10 * t ^ 6) =
      20017 / 3542940 + (299896 / 295245 : ℝ) * (t - 2 / 3) +
        (281168 / 19683 : ℝ) * (t - 2 / 3) ^ 2 +
        (129892 / 2187 : ℝ) * (t - 2 / 3) ^ 3 +
        (100975 / 729 : ℝ) * (t - 2 / 3) ^ 4 +
        (549361 / 2430 : ℝ) * (t - 2 / 3) ^ 5 +
        (236651 / 810 : ℝ) * (t - 2 / 3) ^ 6 +
        (8096 / 27 : ℝ) * (t - 2 / 3) ^ 7 +
        (2024 / 9 : ℝ) * (t - 2 / 3) ^ 8 +
        (1012 / 9 : ℝ) * (t - 2 / 3) ^ 9 +
        (506 / 15 : ℝ) * (t - 2 / 3) ^ 10 +
        (23 / 5 : ℝ) * (t - 2 / 3) ^ 11 := by
    ring
  have hpoly : 0 ≤ (23 / 20 : ℝ) *
      ((1 + 2 * t ^ 6) * (1 + 2 * t ^ 5)) -
      (1 + 12 * t ^ 5 - 10 * t ^ 6) := by
    rw [hcert]
    positivity
  linarith

lemma one_le_fivePos : 1 ≤ fivePos := by
  norm_num [fivePos, fiveCap,
    SafeAgents.Rough.Cap3.TwoLevelMaxFive.M9.fiveMaxUpper]

lemma eight_sevenths_le_fivePos : 8 / 7 ≤ fivePos := by
  norm_num [fivePos, fiveCap,
    SafeAgents.Rough.Cap3.TwoLevelMaxFive.M9.fiveMaxUpper]

lemma one_add_negFive_le_fivePos : 1 + 3 / 20 ≤ fivePos := by
  norm_num [fivePos, fiveCap,
    SafeAgents.Rough.Cap3.TwoLevelMaxFive.M9.fiveMaxUpper]

lemma one_le_sixPos : 1 ≤ sixPos := by
  norm_num [sixPos, sixCap,
    SafeAgents.Rough.Cap3.TwoLevelMaxSix.M8.maximumUpperSix]

lemma twenty_three_twentieths_le_sixPos : 23 / 20 ≤ sixPos := by
  norm_num [sixPos, sixCap,
    SafeAgents.Rough.Cap3.TwoLevelMaxSix.M8.maximumUpperSix]

lemma one_add_negSix_le_sixPos : 1 + 27 / 200 ≤ sixPos := by
  norm_num [sixPos, sixCap,
    SafeAgents.Rough.Cap3.TwoLevelMaxSix.M8.maximumUpperSix]

/-- The classified exponent-five maximum and the elementary complementary
bound together bound the normalized coefficient for every `t ≥ 0`. -/
lemma capNormFive_le_fivePos {t : ℝ} (ht : 0 ≤ t) :
    capNormFive t ≤ fivePos := by
  by_cases hsmall : t ≤ 5 / 8
  · by_cases hzero : t = 0
    · subst t
      have h0 : capNormFive 0 = 1 := by norm_num [capNormFive]
      rw [h0]
      exact one_le_fivePos
    · have htpos : 0 < t := lt_of_le_of_ne ht (Ne.symm hzero)
      obtain ⟨r₀, _hr₀, _hroot, hmax, _hunique, _hlower, hup⟩ :=
        SafeAgents.Rough.Cap3.TwoLevelMaxFive.M9.exists_twoLevelFive_maximizer_value_bounds
      have hmem : 1 / t ∈ Set.Ici (8 / 5 : ℝ) := by
        rw [Set.mem_Ici, le_div_iff₀ htpos]
        nlinarith
      have hle : SafeAgents.Rough.Cap3.ExactCaseFiveSix.M7.fFive (1 / t) ≤
          SafeAgents.Rough.Cap3.ExactCaseFiveSix.M7.fFive r₀ := hmax hmem
      rw [fFive_inv_eq_capNormFive htpos] at hle
      have hup' : SafeAgents.Rough.Cap3.ExactCaseFiveSix.M7.fFive r₀ ≤ fiveCap := hup
      dsimp [fivePos]
      linarith
  · have hlarge : 5 / 8 ≤ t := le_of_not_ge hsmall
    exact (capNormFive_le_eight_sevenths hlarge).trans eight_sevenths_le_fivePos

/-- The classified exponent-six maximum and the elementary complementary
bound together bound the normalized coefficient for every `t ≥ 0`. -/
lemma capNormSix_le_sixPos {t : ℝ} (ht : 0 ≤ t) :
    capNormSix t ≤ sixPos := by
  by_cases hsmall : t ≤ 2 / 3
  · by_cases hzero : t = 0
    · subst t
      have h0 : capNormSix 0 = 1 := by norm_num [capNormSix]
      rw [h0]
      exact one_le_sixPos
    · have htpos : 0 < t := lt_of_le_of_ne ht (Ne.symm hzero)
      obtain ⟨r₀, _hr₀, _hroot, hmax, _hunique, _hlower, hup⟩ :=
        SafeAgents.Rough.Cap3.TwoLevelMaxSix.M8.exists_twoLevelSix_unique_maximizer_with_value_bounds
      have hmem : 1 / t ∈ Set.Ici (3 / 2 : ℝ) := by
        rw [Set.mem_Ici, le_div_iff₀ htpos]
        nlinarith
      have hle : SafeAgents.Rough.Cap3.ExactCaseFiveSix.M7.fSix (1 / t) ≤
          SafeAgents.Rough.Cap3.ExactCaseFiveSix.M7.fSix r₀ := hmax hmem
      rw [fSix_inv_eq_capNormSix htpos] at hle
      have hup' : SafeAgents.Rough.Cap3.ExactCaseFiveSix.M7.fSix r₀ ≤ sixCap := hup
      dsimp [sixPos]
      linarith
  · have hlarge : 2 / 3 ≤ t := le_of_not_ge hsmall
    exact (capNormSix_le_twenty_three_twentieths hlarge).trans
      twenty_three_twentieths_le_sixPos

variable {A : Type} [DecidableEq A]

/-- Every exponent-five coefficient on at most three actions is at most `fivePos`. -/
lemma menuCoeff_five_le_fivePos {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 3) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a : A}
    (ha : a ∈ t) : menuCoeff t 5 q a ≤ fivePos := by
  classical
  rw [SafeAgents.Rough.Cap3.BelowCardFive.M8.menuCoeff_five_eq_normalized_erase ht hq ha]
  have hcardErase : (t.erase a).card ≤ 2 := by
    rw [Finset.card_erase_of_mem ha]
    omega
  have hratio (b : A) (hb : b ∈ t.erase a) : 0 ≤ q a / q b :=
    (div_pos (hq a ha) (hq b (Finset.mem_erase.1 hb).2)).le
  simpa [capNormFive] using
    (SafeAgents.Rough.Cap3.PowerMeanPropagation.M9.normalized_pos_sum_le_of_power_mean_general
      (A := A) (s := t.erase a) (f := fun b => q a / q b) (n := 4) (c := fivePos)
      (by norm_num) hcardErase hratio
      (fun u v hu hv => SafeAgents.Rough.Cap3.BelowCardFive.M8.power_mean_five_two hu hv)
      (fun u hu => by simpa [capNormFive] using capNormFive_le_fivePos hu))

/-- Every exponent-six coefficient on at most three actions is at most `sixPos`. -/
lemma menuCoeff_six_le_sixPos {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 3) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a : A}
    (ha : a ∈ t) : menuCoeff t 6 q a ≤ sixPos := by
  classical
  rw [SafeAgents.Rough.Cap3.BelowCardSix.M9.menuCoeff_six_eq_normalized_erase ht hq ha]
  have hcardErase : (t.erase a).card ≤ 2 := by
    rw [Finset.card_erase_of_mem ha]
    omega
  have hratio (b : A) (hb : b ∈ t.erase a) : 0 ≤ q a / q b :=
    (div_pos (hq a ha) (hq b (Finset.mem_erase.1 hb).2)).le
  simpa [capNormSix] using
    (SafeAgents.Rough.Cap3.PowerMeanPropagation.M9.normalized_pos_sum_le_of_power_mean_general
      (A := A) (s := t.erase a) (f := fun b => q a / q b) (n := 5) (c := sixPos)
      (by norm_num) hcardErase hratio
      (fun u v hu hv => SafeAgents.Rough.Cap3.BelowCardSix.M9.power_mean_six_two hu hv)
      (fun u hu => by simpa [capNormSix] using capNormSix_le_sixPos hu))

/-- The classified exponent-five maximum is a universal three-action coefficient cap. -/
lemma sum_abs_menuCoeff_five_le_fiveCap {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 3) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) :
    (∑ a ∈ t, |menuCoeff t 5 q a|) ≤ fiveCap := by
  have heq : 2 * fivePos - 1 = fiveCap := by
    dsimp [fivePos]
    ring
  rw [← heq]
  exact SafeAgents.Rough.Cap4.ThreeActionExactM10.sum_abs_le_two_mul_sub_one_of_card_le_three
    (fun a => menuCoeff t 5 q a) ht hcard (sum_menuCoeff ht hq)
    (P := fivePos) (N := 3 / 20) (by norm_num)
    (fun a ha => menuCoeff_five_le_fivePos ht hcard hq ha)
    (fun a ha => SafeAgents.Rough.Cap3.BelowCardFive.M8.neg_menuCoeff_five_le_three_twentieth
      ht hcard hq ha)
    one_le_fivePos one_add_negFive_le_fivePos

/-- The classified exponent-six maximum is a universal three-action coefficient cap. -/
lemma sum_abs_menuCoeff_six_le_sixCap {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 3) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) :
    (∑ a ∈ t, |menuCoeff t 6 q a|) ≤ sixCap := by
  obtain ⟨a₀, ha₀, hmin⟩ := Finset.exists_min_image t q ht
  have heq : 2 * sixPos - 1 = sixCap := by
    dsimp [sixPos]
    ring
  rw [← heq]
  exact SafeAgents.Rough.Cap4.ThreeActionExactM10.sum_abs_le_two_mul_sub_one_of_card_le_three
    (fun a => menuCoeff t 6 q a) ht hcard (sum_menuCoeff ht hq)
    (P := sixPos) (N := 27 / 200) (by norm_num)
    (fun a ha => menuCoeff_six_le_sixPos ht hcard hq ha)
    (fun a ha => (SafeAgents.Rough.Cap3.BelowCardSix.M9.neg_menuCoeff_six_le
      ht hq ha₀ hmin ha).trans
        SafeAgents.Rough.Cap3.BelowSevenFifths.PositiveSOS.M10.neg_six_constant_le_27_200)
    one_le_sixPos one_add_negSix_le_sixPos

/-- The exponent-five cap as a finite menu-mean bound. -/
lemma menuMeanBound_fin_three_five_fiveCap :
    MenuMeanBound (Fin 3) 3 5 fiveCap := by
  apply SafeAgents.Rough.Cap3.Bridge.menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_five_le_fiveCap ht hcard hq

/-- The exponent-six cap as a finite menu-mean bound. -/
lemma menuMeanBound_fin_three_six_sixCap :
    MenuMeanBound (Fin 3) 3 6 sixCap := by
  apply SafeAgents.Rough.Cap3.Bridge.menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_six_le_sixCap ht hcard hq

/-- The exponent-five cap uniformly over all action types. -/
lemma universalMenuBound_three_five_fiveCap :
    UniversalMenuBound 3 5 fiveCap := by
  classical
  intro Ar
  apply SafeAgents.Rough.Cap3.Bridge.menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_five_le_fiveCap ht hcard hq

/-- The exponent-six cap uniformly over all action types. -/
lemma universalMenuBound_three_six_sixCap :
    UniversalMenuBound 3 6 sixCap := by
  classical
  intro Ar
  apply SafeAgents.Rough.Cap3.Bridge.menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_six_le_sixCap ht hcard hq

/-- Upper bound for the sharp three-action exponent-five constant. -/
lemma sharpMenuConstant_three_five_le_fiveCap :
    sharpMenuConstant 3 5 ≤ fiveCap :=
  sharpMenuConstant_le_of_bound (by norm_num) universalMenuBound_three_five_fiveCap

/-- Upper bound for the sharp three-action exponent-six constant. -/
lemma sharpMenuConstant_three_six_le_sixCap :
    sharpMenuConstant 3 6 ≤ sixCap :=
  sharpMenuConstant_le_of_bound (by norm_num) universalMenuBound_three_six_sixCap

/-- Exact rational form of the exponent-five cap. -/
lemma fiveCap_eq_explicit :
    fiveCap = 98053985464269420781914501671257771429633 /
      74105369464269420781914501671257771429633 := by
  rfl

/-- Exact rational form of the exponent-six cap. -/
lemma sixCap_eq_explicit : sixCap = 13245443 / 10000000 := by
  norm_num [sixCap, SafeAgents.Rough.Cap3.TwoLevelMaxSix.M8.maximumUpperSix]

/-- Exact rational form of the exponent-five positive-coefficient bound. -/
lemma fivePos_eq_explicit :
    fivePos = 86079677464269420781914501671257771429633 /
      74105369464269420781914501671257771429633 := by
  norm_num [fivePos, fiveCap,
    SafeAgents.Rough.Cap3.TwoLevelMaxFive.M9.fiveMaxUpper]

/-- Exact rational form of the exponent-six positive-coefficient bound. -/
lemma sixPos_eq_explicit : sixPos = 23245443 / 20000000 := by
  norm_num [sixPos, sixCap,
    SafeAgents.Rough.Cap3.TwoLevelMaxSix.M8.maximumUpperSix]

/-- Near-exact rational bracket for the three-action exponent-five sharp constant. -/
theorem sharpMenuConstant_three_five_bracket_fiveCap :
    SafeAgents.Rough.Cap3.TwoLevelMaxFive.M9.fiveWitnessValue ≤
        sharpMenuConstant 3 5 ∧ sharpMenuConstant 3 5 ≤ fiveCap :=
  ⟨SafeAgents.Rough.Cap3.TwoLevelMaxFive.M9.fiveWitnessValue_le_sharpMenuConstant
      (by norm_num), sharpMenuConstant_three_five_le_fiveCap⟩

/-- Near-exact rational bracket for the three-action exponent-six sharp constant. -/
theorem sharpMenuConstant_three_six_bracket_sixCap :
    SafeAgents.Rough.Cap3.TwoLevelMaxSix.M8.maximumLowerSix ≤
        sharpMenuConstant 3 6 ∧ sharpMenuConstant 3 6 ≤ sixCap :=
  ⟨SafeAgents.Rough.Cap3.TwoLevelMaxSix.M8.maximumLowerSix_le_sharpMenuConstant,
    sharpMenuConstant_three_six_le_sixCap⟩

/-- The exponent-five bracket has width below `10⁻⁸`. -/
lemma fiveCap_bracket_width_lt :
    fiveCap - SafeAgents.Rough.Cap3.TwoLevelMaxFive.M9.fiveWitnessValue <
      1 / 100000000 := by
  simpa [fiveCap] using
    SafeAgents.Rough.Cap3.TwoLevelMaxFive.M9.fiveMax_bracket_width_lt

/-- The exponent-six bracket has exact width `1 / 50000000`. -/
lemma sixCap_bracket_width :
    sixCap - SafeAgents.Rough.Cap3.TwoLevelMaxSix.M8.maximumLowerSix =
      1 / 50000000 := by
  norm_num [sixCap, SafeAgents.Rough.Cap3.TwoLevelMaxSix.M8.maximumUpperSix,
    SafeAgents.Rough.Cap3.TwoLevelMaxSix.M8.maximumLowerSix]

/-- The new exponent-five cap strictly improves the previous `827 / 625` cap. -/
lemma fiveCap_lt_previous_cap : fiveCap < 827 / 625 := by
  norm_num [fiveCap, SafeAgents.Rough.Cap3.TwoLevelMaxFive.M9.fiveMaxUpper]

/-- The new exponent-six cap strictly improves the previous `264909 / 200000` cap. -/
lemma sixCap_lt_previous_cap : sixCap < 264909 / 200000 := by
  norm_num [sixCap, SafeAgents.Rough.Cap3.TwoLevelMaxSix.M8.maximumUpperSix]

/-- The new exponent-six cap also strictly improves the `6623 / 5000` cap. -/
lemma sixCap_lt_6623_5000 : sixCap < 6623 / 5000 := by
  norm_num [sixCap, SafeAgents.Rough.Cap3.TwoLevelMaxSix.M8.maximumUpperSix]

lemma sharpMenuConstant_three_five_lt_previous_cap :
    sharpMenuConstant 3 5 < 827 / 625 :=
  sharpMenuConstant_three_five_le_fiveCap.trans_lt fiveCap_lt_previous_cap

lemma sharpMenuConstant_three_six_lt_previous_cap :
    sharpMenuConstant 3 6 < 264909 / 200000 :=
  sharpMenuConstant_three_six_le_sixCap.trans_lt sixCap_lt_previous_cap

end SafeAgents.Rough.Cap4.ThreeActionExactFiveSixM8
