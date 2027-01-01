import Trial.Rules.RoughCapFourThreeActionExact
import Trial.Rules.RoughCapFourThreeActionFiveSix
import Trial.Rules.RoughCapThreeTwoLevelMaxFive
import Trial.Rules.RoughCapThreeTwoLevelMaxSix
import Trial.Rules.RoughCapThreeBetterWitness56

/-!
# Ultra-tight three-action caps at exponents five and six

This file sharpens the classified root intervals to width `10⁻⁵⁰` and the
resulting sharp-constant brackets to width `10⁻⁴⁰`.  The scalar propagation,
complementary-region certificates, and finite sign-case argument are imported
from the baseline file in this directory through the source import below.
-/


namespace SafeAgents.Rough.Cap4.ThreeActionExactFiveSixUltraM8

open scoped Real
open Finset Set
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.Cap3.SharpBudget
open SafeAgents.Rough.Cap4.ThreeActionExactFiveSixM8
open SafeAgents.Rough.Cap3.ExactCaseFiveSix.M7
open SafeAgents.Rough.Cap3.TwoLevelMaxFive.M9
open SafeAgents.Rough.Cap3.TwoLevelMaxSix.M8
open SafeAgents.Rough.Cap3.HigherExponentWitnessM7

/-! ## Exponent five: root and value endpoints -/

noncomputable def maximizerLowerFiveUltra : ℝ :=
  180826579720298851880802871201071328299577546891891 /
    100000000000000000000000000000000000000000000000000

noncomputable def maximizerUpperFiveUltra : ℝ :=
  180826579720298851880802871201071328299577546891892 /
    100000000000000000000000000000000000000000000000000

noncomputable def fiveWitnessUltra : ℝ :=
  13231697778869460898986623954762073831915 /
    10000000000000000000000000000000000000000

noncomputable def fiveCapUltra : ℝ :=
  13231697778869460898986623954762073831916 /
    10000000000000000000000000000000000000000

noncomputable def fivePosUltra : ℝ := (fiveCapUltra + 1) / 2

lemma critFive_lowerFiveUltra_neg : critFive maximizerLowerFiveUltra < 0 := by
  norm_num [critFive, maximizerLowerFiveUltra]

lemma critFive_upperFiveUltra_pos : 0 < critFive maximizerUpperFiveUltra := by
  norm_num [critFive, maximizerUpperFiveUltra]

lemma fiveWitnessUltra_lt_fFive_upper :
    fiveWitnessUltra < fFive maximizerUpperFiveUltra := by
  norm_num [fiveWitnessUltra, fFive, fFiveNum, fFiveDen, maximizerUpperFiveUltra]

lemma gFive_lower_lt_fiveCapUltra :
    gFive maximizerLowerFiveUltra < fiveCapUltra := by
  norm_num [gFive, maximizerLowerFiveUltra, fiveCapUltra]

/-- The exponent-five maximizer and its value in the ultra-tight intervals. -/
theorem exists_twoLevelFive_maximizer_value_bounds_ultra :
    ∃ r₀ ∈ Ioo maximizerLowerFiveUltra maximizerUpperFiveUltra,
      critFive r₀ = 0 ∧ IsMaxOn fFive (Set.Ici (8 / 5 : ℝ)) r₀ ∧
      (∀ r ∈ Set.Ici (8 / 5 : ℝ), r ≠ r₀ → fFive r < fFive r₀) ∧
      fiveWitnessUltra < fFive r₀ ∧ fFive r₀ ≤ fiveCapUltra := by
  obtain ⟨r₀, hr₀, hroot, hmax, hunique, _hlower, _hupper⟩ :=
    exists_twoLevelFive_maximizer_value_bounds
  have hr₀8 : 8 / 5 ≤ r₀ :=
    (by norm_num [maximizerLowerFive] : 8 / 5 ≤ maximizerLowerFive).trans hr₀.1.le
  have hL8 : 8 / 5 ≤ maximizerLowerFiveUltra := by
    norm_num [maximizerLowerFiveUltra]
  have hU8 : 8 / 5 ≤ maximizerUpperFiveUltra := by
    norm_num [maximizerUpperFiveUltra]
  have hlow : maximizerLowerFiveUltra < r₀ := by
    by_contra! h
    rcases eq_or_lt_of_le h with heq | hlt
    · rw [heq] at hroot
      exact (ne_of_lt critFive_lowerFiveUltra_neg) hroot
    · have hpos := critFive_pos_of_root_lt (r := maximizerLowerFiveUltra)
        (r₀ := r₀) hL8 hr₀8 hlt hroot
      linarith [critFive_lowerFiveUltra_neg]
  have hhigh : r₀ < maximizerUpperFiveUltra := by
    by_contra! h
    rcases eq_or_lt_of_le h with heq | hlt
    · have hz : critFive maximizerUpperFiveUltra = 0 := by rwa [heq]
      exact (ne_of_gt critFive_upperFiveUltra_pos) hz
    · have hneg := critFive_neg_of_lt_root (r := maximizerUpperFiveUltra)
        (r₀ := r₀) hU8 hr₀8 hlt hroot
      linarith [critFive_upperFiveUltra_pos]
  have hrNew : r₀ ∈ Ioo maximizerLowerFiveUltra maximizerUpperFiveUltra := ⟨hlow, hhigh⟩
  refine ⟨r₀, hrNew, hroot, hmax, hunique, ?_, ?_⟩
  · exact (fiveWitnessUltra_lt_fFive_upper.trans
      (hunique maximizerUpperFiveUltra hU8 (ne_of_gt hhigh)))
  · calc
      fFive r₀ = gFive r₀ := fFive_eq_gFive_of_critFive_eq_zero (by linarith) hroot
      _ ≤ gFive maximizerLowerFiveUltra :=
        strictAntiOn_gFive.antitoneOn hL8 hr₀8 hlow.le
      _ ≤ fiveCapUltra := gFive_lower_lt_fiveCapUltra.le

/-! ## Exponent six: root and value endpoints -/

noncomputable def maximizerLowerSixUltra : ℝ :=
  162255296107486099481058561112622224172123246603668 /
    100000000000000000000000000000000000000000000000000

noncomputable def maximizerUpperSixUltra : ℝ :=
  162255296107486099481058561112622224172123246603669 /
    100000000000000000000000000000000000000000000000000

noncomputable def sixWitnessUltra : ℝ :=
  13245442909126453918050791431394881210551 /
    10000000000000000000000000000000000000000

noncomputable def sixCapUltra : ℝ :=
  13245442909126453918050791431394881210552 /
    10000000000000000000000000000000000000000

noncomputable def sixPosUltra : ℝ := (sixCapUltra + 1) / 2

lemma critSix_lowerSixUltra_neg : critSix maximizerLowerSixUltra < 0 := by
  norm_num [critSix, maximizerLowerSixUltra]

lemma critSix_upperSixUltra_pos : 0 < critSix maximizerUpperSixUltra := by
  norm_num [critSix, maximizerUpperSixUltra]

lemma sixWitnessUltra_lt_fSix_upper :
    sixWitnessUltra < fSix maximizerUpperSixUltra := by
  norm_num [sixWitnessUltra, fSix, fSixNum, fSixDen, maximizerUpperSixUltra]

lemma criticalValueSix_lower_lt_sixCapUltra :
    criticalValueSix maximizerLowerSixUltra < sixCapUltra := by
  norm_num [criticalValueSix, criticalValueSixNum, criticalValueSixDen,
    maximizerLowerSixUltra, sixCapUltra]

/-- The exponent-six maximizer and its value in the ultra-tight intervals. -/
theorem exists_twoLevelSix_maximizer_value_bounds_ultra :
    ∃ r₀ ∈ Ioo maximizerLowerSixUltra maximizerUpperSixUltra,
      critSix r₀ = 0 ∧ IsMaxOn fSix (Set.Ici (3 / 2 : ℝ)) r₀ ∧
      (∀ r ∈ Set.Ici (3 / 2 : ℝ), r ≠ r₀ → fSix r < fSix r₀) ∧
      sixWitnessUltra < fSix r₀ ∧ fSix r₀ ≤ sixCapUltra := by
  obtain ⟨r₀, hr₀, hroot, hmax, hunique, _hlower, _hupper⟩ :=
    exists_twoLevelSix_unique_maximizer_with_value_bounds
  have hr₀32 : 3 / 2 ≤ r₀ :=
    (by norm_num [maximizerLowerSix] : 3 / 2 ≤ maximizerLowerSix).trans hr₀.1.le
  have hL32 : 3 / 2 ≤ maximizerLowerSixUltra := by
    norm_num [maximizerLowerSixUltra]
  have hU32 : 3 / 2 ≤ maximizerUpperSixUltra := by
    norm_num [maximizerUpperSixUltra]
  have hlow : maximizerLowerSixUltra < r₀ := by
    by_contra! h
    rcases eq_or_lt_of_le h with heq | hlt
    · rw [heq] at hroot
      exact (ne_of_lt critSix_lowerSixUltra_neg) hroot
    · have hpos := critSix_pos_of_root_lt (r := maximizerLowerSixUltra)
        (r₀ := r₀) hL32 hr₀32 hlt hroot
      linarith [critSix_lowerSixUltra_neg]
  have hhigh : r₀ < maximizerUpperSixUltra := by
    by_contra! h
    rcases eq_or_lt_of_le h with heq | hlt
    · have hz : critSix maximizerUpperSixUltra = 0 := by rwa [heq]
      exact (ne_of_gt critSix_upperSixUltra_pos) hz
    · have hneg := critSix_neg_of_lt_root (r := maximizerUpperSixUltra)
        (r₀ := r₀) hU32 hr₀32 hlt hroot
      linarith [critSix_upperSixUltra_pos]
  have hrNew : r₀ ∈ Ioo maximizerLowerSixUltra maximizerUpperSixUltra := ⟨hlow, hhigh⟩
  refine ⟨r₀, hrNew, hroot, hmax, hunique, ?_, ?_⟩
  · exact sixWitnessUltra_lt_fSix_upper.trans
      (hunique maximizerUpperSixUltra hU32 (ne_of_gt hhigh))
  · calc
      fSix r₀ = criticalValueSix r₀ :=
        fSix_eq_criticalValueSix_of_critSix_eq_zero (by linarith) hroot
      _ ≤ criticalValueSix maximizerLowerSixUltra :=
        strictAntiOn_criticalValueSix.antitoneOn hL32 hr₀32 hlow.le
      _ ≤ sixCapUltra := criticalValueSix_lower_lt_sixCapUltra.le

/-! ## Global scalar bounds -/

lemma one_le_fivePosUltra : 1 ≤ fivePosUltra := by
  norm_num [fivePosUltra, fiveCapUltra]

lemma eight_sevenths_le_fivePosUltra : 8 / 7 ≤ fivePosUltra := by
  norm_num [fivePosUltra, fiveCapUltra]

lemma one_add_negFive_le_fivePosUltra : 1 + 3 / 20 ≤ fivePosUltra := by
  norm_num [fivePosUltra, fiveCapUltra]

lemma one_le_sixPosUltra : 1 ≤ sixPosUltra := by
  norm_num [sixPosUltra, sixCapUltra]

lemma twenty_three_twentieths_le_sixPosUltra : 23 / 20 ≤ sixPosUltra := by
  norm_num [sixPosUltra, sixCapUltra]

lemma one_add_negSix_le_sixPosUltra : 1 + 27 / 200 ≤ sixPosUltra := by
  norm_num [sixPosUltra, sixCapUltra]

lemma capNormFive_le_fivePosUltra {t : ℝ} (ht : 0 ≤ t) :
    capNormFive t ≤ fivePosUltra := by
  by_cases hsmall : t ≤ 5 / 8
  · by_cases hzero : t = 0
    · subst t
      have h0 : capNormFive 0 = 1 := by norm_num [capNormFive]
      rw [h0]
      exact one_le_fivePosUltra
    · have htpos : 0 < t := lt_of_le_of_ne ht (Ne.symm hzero)
      obtain ⟨r₀, _hr₀, _hroot, hmax, _hunique, _hlower, hup⟩ :=
        exists_twoLevelFive_maximizer_value_bounds_ultra
      have hmem : 1 / t ∈ Set.Ici (8 / 5 : ℝ) := by
        rw [Set.mem_Ici, le_div_iff₀ htpos]
        nlinarith
      have hle : fFive (1 / t) ≤ fFive r₀ := hmax hmem
      rw [fFive_inv_eq_capNormFive htpos] at hle
      dsimp [fivePosUltra]
      linarith
  · have hlarge : 5 / 8 ≤ t := le_of_not_ge hsmall
    exact (capNormFive_le_eight_sevenths hlarge).trans eight_sevenths_le_fivePosUltra

lemma capNormSix_le_sixPosUltra {t : ℝ} (ht : 0 ≤ t) :
    capNormSix t ≤ sixPosUltra := by
  by_cases hsmall : t ≤ 2 / 3
  · by_cases hzero : t = 0
    · subst t
      have h0 : capNormSix 0 = 1 := by norm_num [capNormSix]
      rw [h0]
      exact one_le_sixPosUltra
    · have htpos : 0 < t := lt_of_le_of_ne ht (Ne.symm hzero)
      obtain ⟨r₀, _hr₀, _hroot, hmax, _hunique, _hlower, hup⟩ :=
        exists_twoLevelSix_maximizer_value_bounds_ultra
      have hmem : 1 / t ∈ Set.Ici (3 / 2 : ℝ) := by
        rw [Set.mem_Ici, le_div_iff₀ htpos]
        nlinarith
      have hle : fSix (1 / t) ≤ fSix r₀ := hmax hmem
      rw [fSix_inv_eq_capNormSix htpos] at hle
      dsimp [sixPosUltra]
      linarith
  · have hlarge : 2 / 3 ≤ t := le_of_not_ge hsmall
    exact (capNormSix_le_twenty_three_twentieths hlarge).trans
      twenty_three_twentieths_le_sixPosUltra

/-! ## Menu coefficient and sharp-constant packaging -/

variable {A : Type} [DecidableEq A]

lemma menuCoeff_five_le_fivePosUltra {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 3) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a : A}
    (ha : a ∈ t) : menuCoeff t 5 q a ≤ fivePosUltra := by
  classical
  rw [SafeAgents.Rough.Cap3.BelowCardFive.M8.menuCoeff_five_eq_normalized_erase ht hq ha]
  have hcardErase : (t.erase a).card ≤ 2 := by
    rw [Finset.card_erase_of_mem ha]
    omega
  have hratio (b : A) (hb : b ∈ t.erase a) : 0 ≤ q a / q b :=
    (div_pos (hq a ha) (hq b (Finset.mem_erase.1 hb).2)).le
  simpa [capNormFive] using
    (SafeAgents.Rough.Cap3.PowerMeanPropagation.M9.normalized_pos_sum_le_of_power_mean_general
      (A := A) (s := t.erase a) (f := fun b => q a / q b) (n := 4) (c := fivePosUltra)
      (by norm_num) hcardErase hratio
      (fun u v hu hv => SafeAgents.Rough.Cap3.BelowCardFive.M8.power_mean_five_two hu hv)
      (fun u hu => by simpa [capNormFive] using capNormFive_le_fivePosUltra hu))

lemma menuCoeff_six_le_sixPosUltra {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 3) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a : A}
    (ha : a ∈ t) : menuCoeff t 6 q a ≤ sixPosUltra := by
  classical
  rw [SafeAgents.Rough.Cap3.BelowCardSix.M9.menuCoeff_six_eq_normalized_erase ht hq ha]
  have hcardErase : (t.erase a).card ≤ 2 := by
    rw [Finset.card_erase_of_mem ha]
    omega
  have hratio (b : A) (hb : b ∈ t.erase a) : 0 ≤ q a / q b :=
    (div_pos (hq a ha) (hq b (Finset.mem_erase.1 hb).2)).le
  simpa [capNormSix] using
    (SafeAgents.Rough.Cap3.PowerMeanPropagation.M9.normalized_pos_sum_le_of_power_mean_general
      (A := A) (s := t.erase a) (f := fun b => q a / q b) (n := 5) (c := sixPosUltra)
      (by norm_num) hcardErase hratio
      (fun u v hu hv => SafeAgents.Rough.Cap3.BelowCardSix.M9.power_mean_six_two hu hv)
      (fun u hu => by simpa [capNormSix] using capNormSix_le_sixPosUltra hu))

lemma sum_abs_menuCoeff_five_le_fiveCapUltra {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 3) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) :
    (∑ a ∈ t, |menuCoeff t 5 q a|) ≤ fiveCapUltra := by
  have heq : 2 * fivePosUltra - 1 = fiveCapUltra := by
    dsimp [fivePosUltra]
    ring
  rw [← heq]
  exact SafeAgents.Rough.Cap4.ThreeActionExactM10.sum_abs_le_two_mul_sub_one_of_card_le_three
    (fun a => menuCoeff t 5 q a) ht hcard (sum_menuCoeff ht hq)
    (P := fivePosUltra) (N := 3 / 20) (by norm_num)
    (fun a ha => menuCoeff_five_le_fivePosUltra ht hcard hq ha)
    (fun a ha => SafeAgents.Rough.Cap3.BelowCardFive.M8.neg_menuCoeff_five_le_three_twentieth
      ht hcard hq ha)
    one_le_fivePosUltra one_add_negFive_le_fivePosUltra

lemma sum_abs_menuCoeff_six_le_sixCapUltra {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 3) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) :
    (∑ a ∈ t, |menuCoeff t 6 q a|) ≤ sixCapUltra := by
  obtain ⟨a₀, ha₀, hmin⟩ := Finset.exists_min_image t q ht
  have heq : 2 * sixPosUltra - 1 = sixCapUltra := by
    dsimp [sixPosUltra]
    ring
  rw [← heq]
  exact SafeAgents.Rough.Cap4.ThreeActionExactM10.sum_abs_le_two_mul_sub_one_of_card_le_three
    (fun a => menuCoeff t 6 q a) ht hcard (sum_menuCoeff ht hq)
    (P := sixPosUltra) (N := 27 / 200) (by norm_num)
    (fun a ha => menuCoeff_six_le_sixPosUltra ht hcard hq ha)
    (fun a ha => (SafeAgents.Rough.Cap3.BelowCardSix.M9.neg_menuCoeff_six_le
      ht hq ha₀ hmin ha).trans
        SafeAgents.Rough.Cap3.BelowSevenFifths.PositiveSOS.M10.neg_six_constant_le_27_200)
    one_le_sixPosUltra one_add_negSix_le_sixPosUltra

lemma menuMeanBound_fin_three_five_fiveCapUltra :
    MenuMeanBound (Fin 3) 3 5 fiveCapUltra := by
  apply SafeAgents.Rough.Cap3.Bridge.menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_five_le_fiveCapUltra ht hcard hq

lemma menuMeanBound_fin_three_six_sixCapUltra :
    MenuMeanBound (Fin 3) 3 6 sixCapUltra := by
  apply SafeAgents.Rough.Cap3.Bridge.menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_six_le_sixCapUltra ht hcard hq

lemma universalMenuBound_three_five_fiveCapUltra :
    UniversalMenuBound 3 5 fiveCapUltra := by
  classical
  intro Ar
  apply SafeAgents.Rough.Cap3.Bridge.menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_five_le_fiveCapUltra ht hcard hq

lemma universalMenuBound_three_six_sixCapUltra :
    UniversalMenuBound 3 6 sixCapUltra := by
  classical
  intro Ar
  apply SafeAgents.Rough.Cap3.Bridge.menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_six_le_sixCapUltra ht hcard hq

lemma sharpMenuConstant_three_five_le_fiveCapUltra :
    sharpMenuConstant 3 5 ≤ fiveCapUltra :=
  sharpMenuConstant_le_of_bound (by norm_num) universalMenuBound_three_five_fiveCapUltra

lemma sharpMenuConstant_three_six_le_sixCapUltra :
    sharpMenuConstant 3 6 ≤ sixCapUltra :=
  sharpMenuConstant_le_of_bound (by norm_num) universalMenuBound_three_six_sixCapUltra

/-- Every classified exponent-five two-level value lower-bounds the sharp constant. -/
lemma fFive_le_sharpMenuConstant_ultra {r : ℝ} (hr : 8 / 5 ≤ r) :
    fFive r ≤ sharpMenuConstant 3 5 := by
  exact SafeAgents.Rough.Cap3.ExponentBounds.coeffSum_le_sharpMenuConstant
    (K := 3) (by norm_num) (s := 5) (c := fFive r) (by norm_num)
    (q := witnessQ r) (fun i => witnessQ_pos (by linarith) i)
    (sum_abs_menuCoeff_five_twoLevel_of_eight_fifths_le hr)

lemma fiveWitnessUltra_le_sharpMenuConstant :
    fiveWitnessUltra ≤ sharpMenuConstant 3 5 :=
  fiveWitnessUltra_lt_fFive_upper.le.trans
    (fFive_le_sharpMenuConstant_ultra (by norm_num [maximizerUpperFiveUltra]))

lemma sixWitnessUltra_le_sharpMenuConstant :
    sixWitnessUltra ≤ sharpMenuConstant 3 6 :=
  sixWitnessUltra_lt_fSix_upper.le.trans
    (fSix_le_sharpMenuConstant (by norm_num [maximizerUpperSixUltra]))

theorem sharpMenuConstant_three_five_bracket_fiveCapUltra :
    fiveWitnessUltra ≤ sharpMenuConstant 3 5 ∧
      sharpMenuConstant 3 5 ≤ fiveCapUltra :=
  ⟨fiveWitnessUltra_le_sharpMenuConstant, sharpMenuConstant_three_five_le_fiveCapUltra⟩

theorem sharpMenuConstant_three_six_bracket_sixCapUltra :
    sixWitnessUltra ≤ sharpMenuConstant 3 6 ∧
      sharpMenuConstant 3 6 ≤ sixCapUltra :=
  ⟨sixWitnessUltra_le_sharpMenuConstant, sharpMenuConstant_three_six_le_sixCapUltra⟩

lemma fiveCapUltra_bracket_width :
    fiveCapUltra - fiveWitnessUltra =
      1 / 10000000000000000000000000000000000000000 := by
  norm_num [fiveCapUltra, fiveWitnessUltra]

lemma sixCapUltra_bracket_width :
    sixCapUltra - sixWitnessUltra =
      1 / 10000000000000000000000000000000000000000 := by
  norm_num [sixCapUltra, sixWitnessUltra]

lemma maximizerFiveUltra_interval_width :
    maximizerUpperFiveUltra - maximizerLowerFiveUltra =
      1 / 100000000000000000000000000000000000000000000000000 := by
  norm_num [maximizerUpperFiveUltra, maximizerLowerFiveUltra]

lemma maximizerSixUltra_interval_width :
    maximizerUpperSixUltra - maximizerLowerSixUltra =
      1 / 100000000000000000000000000000000000000000000000000 := by
  norm_num [maximizerUpperSixUltra, maximizerLowerSixUltra]

lemma fivePosUltra_eq_explicit :
    fivePosUltra = 5807924444717365224746655988690518457979 /
      5000000000000000000000000000000000000000 := by
  norm_num [fivePosUltra, fiveCapUltra]

lemma sixPosUltra_eq_explicit :
    sixPosUltra = 2905680363640806739756348928924360151319 /
      2500000000000000000000000000000000000000 := by
  norm_num [sixPosUltra, sixCapUltra]

lemma fiveCapUltra_lt_baseline : fiveCapUltra < fiveCap := by
  norm_num [fiveCapUltra, fiveCap, fiveMaxUpper]

lemma sixCapUltra_lt_baseline : sixCapUltra < sixCap := by
  norm_num [sixCapUltra, sixCap, maximumUpperSix]

lemma fiveCapUltra_lt_previous_cap : fiveCapUltra < 827 / 625 :=
  fiveCapUltra_lt_baseline.trans fiveCap_lt_previous_cap

lemma sixCapUltra_lt_previous_cap : sixCapUltra < 264909 / 200000 :=
  sixCapUltra_lt_baseline.trans sixCap_lt_previous_cap

lemma sharpMenuConstant_three_five_lt_previous_cap_ultra :
    sharpMenuConstant 3 5 < 827 / 625 :=
  sharpMenuConstant_three_five_le_fiveCapUltra.trans_lt fiveCapUltra_lt_previous_cap

lemma sharpMenuConstant_three_six_lt_previous_cap_ultra :
    sharpMenuConstant 3 6 < 264909 / 200000 :=
  sharpMenuConstant_three_six_le_sixCapUltra.trans_lt sixCapUltra_lt_previous_cap

end SafeAgents.Rough.Cap4.ThreeActionExactFiveSixUltraM8
