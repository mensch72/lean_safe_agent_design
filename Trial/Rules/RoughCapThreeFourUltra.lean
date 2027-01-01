import Trial.Rules.RoughCapFourThreeActionExact
import Trial.Rules.RoughCapThreeTwoLevelFour
import Trial.Rules.RoughCapThreeBelow66023

/-!
# Ultra-tight three-action exponent-four cap

Consecutive continued-fraction convergents localize the unique exponent-four
two-level maximizer to an interval of width below `10⁻³⁶`. At a critical
point, `fFour` reduces to the strictly decreasing rational function `gFour`.
This gives an upper bound for the maximum, while evaluation at the upper root
endpoint gives the lower witness; their bracket has width below `10⁻³⁸`.

The normalized positive coefficient is bounded on the symmetric region by
this classified maximum. On the complementary region `t ≥ 1 / 2`, the
elementary bound `29 / 25` has a shifted polynomial certificate with positive
coefficients. Power-mean propagation and the existing negative-part bound
`3 / 28` then package the resulting near-exact universal cap.
-/

namespace SafeAgents.Rough.Cap4.ThreeActionFourUltraM10

open scoped Real Topology
open Finset Set
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.Cap3.SharpBudget
open SafeAgents.Rough.Cap3.Bridge
open SafeAgents.Rough.Cap3.TwoLevelFourM2

/-- Lower continued-fraction endpoint for the exponent-four maximizer. -/
noncomputable def fourLower : ℝ :=
  2927783264069114150 / 1364180038398860691

/-- Upper continued-fraction endpoint for the exponent-four maximizer. -/
noncomputable def fourUpper : ℝ :=
  1920315809561996561 / 894757657431702331

/-- Exact value of `fFour` at the upper endpoint. -/
noncomputable def fourWitnessValue : ℝ :=
  167291604906335458120751096134288096413593424037870266945069772219093278479613194322018058633909524142557829690812524430542759297 /
    126692330044729870214136055052313862687746625400195482599654753159711083977782283418338292759926831499025573392144043459296564229

/-- Reduced critical-value function for the exponent-four maximum. -/
noncomputable def gFour (r : ℝ) : ℝ :=
  (7 * r ^ 4 + 56 * r - 42) / (7 * r ^ 4 + 8 * r + 6)

/-- Exact upper bound for the exponent-four two-level maximum. -/
noncomputable def fourMaxUpper : ℝ :=
  392562437197545374999472694229122860014829619352229949552367269887554212619 /
    297293159955281607449721116097082642887374711813151635850734913867821709683

/-- The near-exact universal exponent-four coefficient cap. -/
noncomputable def fourCap : ℝ := fourMaxUpper

/-- Positive-coefficient bound corresponding to `fourCap`. -/
noncomputable def fourPos : ℝ := (fourCap + 1) / 2

/-- Normalized exponent-four positive coefficient after power-mean reduction. -/
noncomputable def capNormFour (t : ℝ) : ℝ :=
  4 / (1 + 2 * t ^ 4) - 3 / (1 + 2 * t ^ 3)

/-- The continued-fraction root interval has width below `10⁻³⁶`. -/
lemma four_root_interval_width_lt :
    fourUpper - fourLower < (1 : ℝ) / 10 ^ 36 := by
  norm_num [fourUpper, fourLower]

/-- Exact negative sign certificate at the lower root endpoint. -/
lemma critFour_fourLower_neg : critFour fourLower < 0 := by
  norm_num [critFour, fourLower]

/-- Exact positive sign certificate at the upper root endpoint. -/
lemma critFour_fourUpper_pos : 0 < critFour fourUpper := by
  norm_num [critFour, fourUpper]

/-- The old unique maximizer lies in the much sharper continued-fraction
interval. -/
theorem exists_twoLevelFour_unique_maximizer_sharpInterval :
    ∃ r₀ ∈ Ioo fourLower fourUpper,
      critFour r₀ = 0 ∧
      IsMaxOn fFour (Set.Ici 2) r₀ ∧
      ∀ r ∈ Set.Ici 2, r ≠ r₀ → fFour r < fFour r₀ := by
  obtain ⟨r₀, hr₀, hroot, hmax, hunique⟩ :=
    exists_twoLevelFour_unique_maximizer
  have hr₀2 : 2 ≤ r₀ :=
    (by norm_num [maximizerLowerFour] : 2 ≤ maximizerLowerFour).trans hr₀.1.le
  have hlow : fourLower < r₀ := by
    by_contra! h
    rcases eq_or_lt_of_le h with heq | hlt
    · rw [heq] at hroot
      exact (ne_of_lt critFour_fourLower_neg) hroot
    · have hpos := critFour_pos_of_root_lt (r := fourLower) (r₀ := r₀)
        (by norm_num [fourLower]) hr₀2 hlt hroot
      linarith [critFour_fourLower_neg]
  have hhigh : r₀ < fourUpper := by
    by_contra! h
    rcases eq_or_lt_of_le h with heq | hlt
    · have hz : critFour fourUpper = 0 := by rwa [heq]
      exact (ne_of_gt critFour_fourUpper_pos) hz
    · have hneg := critFour_neg_of_lt_root (r := fourUpper) (r₀ := r₀)
        (by norm_num [fourUpper]) hr₀2 hlt hroot
      linarith [critFour_fourUpper_pos]
  exact ⟨r₀, ⟨hlow, hhigh⟩, hroot, hmax, hunique⟩

/-- At an exponent-four critical point, the value reduces to `gFour`. -/
lemma fFour_eq_gFour_of_critFour_eq_zero {r : ℝ} (hr : 0 < r)
    (hroot : critFour r = 0) : fFour r = gFour r := by
  have hD : (r ^ 3 + 2) * (r ^ 4 + 2) ≠ 0 := by positivity
  have hE : 7 * r ^ 4 + 8 * r + 6 ≠ 0 := by positivity
  unfold fFour gFour
  rw [div_eq_div_iff hD hE]
  unfold critFour at hroot
  linear_combination 4 * hroot

/-- The reduced exponent-four critical-value function is strictly decreasing
on `r ≥ 2`. After setting `u = a - 2` and `v = b - a`, the relevant
cross-multiplied polynomial has only positive coefficients in `u, v`. -/
lemma strictAntiOn_gFour : StrictAntiOn gFour (Set.Ici 2) := by
  intro a ha b hb hab
  change 2 ≤ a at ha
  change 2 ≤ b at hb
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  have haD : 0 < 7 * a ^ 4 + 8 * a + 6 := by positivity
  have hbD : 0 < 7 * b ^ 4 + 8 * b + 6 := by positivity
  have hu : 0 ≤ a - 2 := by linarith
  have hv : 0 ≤ b - a := by linarith
  let Q : ℝ := a ^ 3 * b - a ^ 3 + a ^ 2 * b ^ 2 - a ^ 2 * b +
    a * b ^ 3 - a * b ^ 2 - b ^ 3 - 2
  have hQ : 0 < Q := by
    dsimp [Q]
    rw [show a ^ 3 * b - a ^ 3 + a ^ 2 * b ^ 2 - a ^ 2 * b +
        a * b ^ 3 - a * b ^ 2 - b ^ 3 - 2 =
        3 * (a - 2) ^ 4 + 6 * (a - 2) ^ 3 * (b - a) +
        20 * (a - 2) ^ 3 + 4 * (a - 2) ^ 2 * (b - a) ^ 2 +
        30 * (a - 2) ^ 2 * (b - a) + 48 * (a - 2) ^ 2 +
        (a - 2) * (b - a) ^ 3 + 12 * (a - 2) * (b - a) ^ 2 +
        48 * (a - 2) * (b - a) + 48 * (a - 2) +
        (b - a) ^ 3 + 8 * (b - a) ^ 2 + 24 * (b - a) + 14 by ring]
    positivity
  have hfactor : 0 < (b - a) * Q :=
    mul_pos (sub_pos.mpr hab) hQ
  unfold gFour
  rw [div_lt_div_iff₀ hbD haD]
  dsimp [Q] at hfactor
  nlinarith [hfactor]

/-- Exact evaluation of `fFour` at the upper root endpoint. -/
lemma fFour_fourUpper : fFour fourUpper = fourWitnessValue := by
  norm_num [fFour, fourUpper, fourWitnessValue]

/-- Exact evaluation of `gFour` at the lower root endpoint. -/
lemma gFour_fourLower : gFour fourLower = fourMaxUpper := by
  norm_num [gFour, fourLower, fourMaxUpper]

lemma fourWitnessValue_lt_fourMaxUpper :
    fourWitnessValue < fourMaxUpper := by
  norm_num [fourWitnessValue, fourMaxUpper]

lemma witnessFourValue_lt_fourWitnessValue :
    witnessFourValue < fourWitnessValue := by
  norm_num [witnessFourValue, fourWitnessValue]

/-- Sharper rational bounds for the unique exponent-four maximum. -/
theorem exists_twoLevelFour_sharp_maximizer_value_bounds :
    ∃ r₀ ∈ Ioo fourLower fourUpper,
      IsMaxOn fFour (Set.Ici 2) r₀ ∧
      fourWitnessValue < fFour r₀ ∧
      fFour r₀ ≤ fourMaxUpper := by
  obtain ⟨r₀, hr₀, hroot, hmax, hunique⟩ :=
    exists_twoLevelFour_unique_maximizer_sharpInterval
  have hr₀2 : 2 ≤ r₀ :=
    (by norm_num [fourLower] : 2 ≤ fourLower).trans hr₀.1.le
  refine ⟨r₀, hr₀, hmax, ?_, ?_⟩
  · have h := hunique fourUpper
      (by change 2 ≤ fourUpper; norm_num [fourUpper]) (ne_of_gt hr₀.2)
    rwa [fFour_fourUpper] at h
  · calc
      fFour r₀ = gFour r₀ :=
        fFour_eq_gFour_of_critFour_eq_zero (by linarith) hroot
      _ ≤ gFour fourLower :=
        strictAntiOn_gFour.antitoneOn (by norm_num [fourLower] : 2 ≤ fourLower)
          hr₀2 hr₀.1.le
      _ = fourMaxUpper := gFour_fourLower

/-- Exact rational coefficient-sum certificate at the new witness. -/
lemma sum_abs_menuCoeff_four_sharpUpper :
    (∑ a : Fin 3, |menuCoeff (Finset.univ : Finset (Fin 3)) 4
      (twoLevelQ fourUpper) a|) = fourWitnessValue := by
  rw [sum_abs_menuCoeff_four_twoLevel_of_two_le
    (by norm_num [fourUpper] : (2 : ℝ) ≤ fourUpper)]
  exact fFour_fourUpper

/-- The new endpoint value lower-bounds every sharp constant with `K ≥ 3`. -/
theorem fourWitnessValue_le_sharpMenuConstant {K : ℕ} (hK : 3 ≤ K) :
    fourWitnessValue ≤ sharpMenuConstant K 4 := by
  exact SafeAgents.Rough.Cap3.ExponentBounds.coeffSum_le_sharpMenuConstant
    (K := K) hK (s := 4) (c := fourWitnessValue) (by norm_num)
    (q := twoLevelQ fourUpper)
    (fun i => twoLevelQ_pos (by norm_num [fourUpper]) i)
    sum_abs_menuCoeff_four_sharpUpper

/-- The exponent-four two-level value is twice the normalized coefficient
minus one under the reciprocal change of variables. -/
lemma fFour_inv_eq_capNormFour {t : ℝ} (ht : 0 < t) :
    fFour (1 / t) = 2 * capNormFour t - 1 := by
  unfold fFour capNormFour
  field_simp [ht.ne']
  ring

/-- Outside the symmetric region, the normalized exponent-four coefficient is
at most `29 / 25`. After clearing denominators and multiplying by `25`, the
shifted polynomial in `t - 1/2` has entirely positive coefficients. -/
lemma capNormFour_le_twentyNine_twentyFifths {t : ℝ} (ht : 1 / 2 ≤ t) :
    capNormFour t ≤ 29 / 25 := by
  have ht0 : 0 ≤ t := by linarith
  have hden₃ : 0 < 1 + 2 * t ^ 3 := by positivity
  have hden₄ : 0 < 1 + 2 * t ^ 4 := by positivity
  have hg : capNormFour t =
      (1 + 8 * t ^ 3 - 6 * t ^ 4) / ((1 + 2 * t ^ 4) * (1 + 2 * t ^ 3)) := by
    unfold capNormFour
    field_simp [hden₃.ne', hden₄.ne']
    ring
  have hpoly : 0 ≤ 116 * t ^ 7 + 208 * t ^ 4 - 142 * t ^ 3 + 4 := by
    have hu : 0 ≤ t - 1 / 2 := by linarith
    rw [show 116 * t ^ 7 + 208 * t ^ 4 - 142 * t ^ 3 + 4 =
      116 * (t - 1 / 2) ^ 7 + 406 * (t - 1 / 2) ^ 6 +
      609 * (t - 1 / 2) ^ 5 + (1431 / 2 : ℝ) * (t - 1 / 2) ^ 4 +
      (2111 / 4 : ℝ) * (t - 1 / 2) ^ 3 +
      (1401 / 8 : ℝ) * (t - 1 / 2) ^ 2 +
      (163 / 16 : ℝ) * (t - 1 / 2) + 5 / 32 by ring]
    positivity
  rw [hg, div_le_iff₀ (mul_pos hden₄ hden₃)]
  nlinarith [hpoly]

lemma one_le_fourPos : 1 ≤ fourPos := by
  norm_num [fourPos, fourCap, fourMaxUpper]

lemma twentyNine_twentyFifths_le_fourPos : 29 / 25 ≤ fourPos := by
  norm_num [fourPos, fourCap, fourMaxUpper]

lemma one_add_negFour_le_fourPos : 1 + 3 / 28 ≤ fourPos := by
  norm_num [fourPos, fourCap, fourMaxUpper]

/-- The classified exponent-four maximum bounds the normalized coefficient on
`t ≤ 1 / 2`; the elementary estimate handles the complementary region. -/
lemma capNormFour_le_fourPos {t : ℝ} (ht : 0 ≤ t) :
    capNormFour t ≤ fourPos := by
  by_cases hsmall : t ≤ 1 / 2
  · by_cases hzero : t = 0
    · subst t
      have h0 : capNormFour 0 = 1 := by norm_num [capNormFour]
      rw [h0]
      exact one_le_fourPos
    · have htpos : 0 < t := lt_of_le_of_ne ht (Ne.symm hzero)
      obtain ⟨r₀, _hr₀, hmax, _hwit, hup⟩ :=
        exists_twoLevelFour_sharp_maximizer_value_bounds
      have hmem : 1 / t ∈ Set.Ici (2 : ℝ) := by
        rw [Set.mem_Ici, le_div_iff₀ htpos]
        nlinarith
      have hle : fFour (1 / t) ≤ fFour r₀ := hmax hmem
      rw [fFour_inv_eq_capNormFour htpos] at hle
      have hup' : fFour r₀ ≤ fourCap := hup
      dsimp [fourPos]
      linarith
  · have hlarge : 1 / 2 ≤ t := le_of_not_ge hsmall
    exact (capNormFour_le_twentyNine_twentyFifths hlarge).trans
      twentyNine_twentyFifths_le_fourPos

variable {A : Type} [DecidableEq A]

/-- Every exponent-four coefficient on at most three actions is at most
`fourPos`. -/
lemma menuCoeff_four_le_fourPos {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 3) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a : A}
    (ha : a ∈ t) : menuCoeff t 4 q a ≤ fourPos := by
  classical
  rw [SafeAgents.Rough.Cap3.ExponentFourSharpM8.menuCoeff_four_eq_normalized_erase
    ht hq ha]
  have hcardErase : (t.erase a).card ≤ 2 := by
    rw [Finset.card_erase_of_mem ha]
    omega
  have hratio (b : A) (hb : b ∈ t.erase a) : 0 ≤ q a / q b :=
    (div_pos (hq a ha) (hq b (Finset.mem_erase.1 hb).2)).le
  simpa using
    (SafeAgents.Rough.Cap3.PowerMeanPropagation.M9.normalized_pos_sum_le_of_power_mean_general
      (A := A) (s := t.erase a) (f := fun b => q a / q b)
      (n := 3) (c := fourPos) (by norm_num) hcardErase hratio
      (fun u v hu hv => SafeAgents.Rough.Cap3.Below66023.power_mean_four_two hu hv)
      (fun t ht => by simpa [capNormFour] using capNormFour_le_fourPos ht))

/-- The classified exponent-four maximum is a universal three-action
coefficient cap. -/
lemma sum_abs_menuCoeff_four_le_fourCap {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 3) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) :
    (∑ a ∈ t, |menuCoeff t 4 q a|) ≤ fourCap := by
  have heq : 2 * fourPos - 1 = fourCap := by
    dsimp [fourPos]
    ring
  rw [← heq]
  exact SafeAgents.Rough.Cap4.ThreeActionExactM10.sum_abs_le_two_mul_sub_one_of_card_le_three
    (fun a => menuCoeff t 4 q a) ht hcard (sum_menuCoeff ht hq)
    (P := fourPos) (N := 3 / 28) (by norm_num)
    (fun a ha => menuCoeff_four_le_fourPos ht hcard hq ha)
    (fun a ha => SafeAgents.Rough.Cap3.ExponentFourTight.neg_menuCoeff_four_le_three_twentyEighth
      ht hcard hq ha)
    one_le_fourPos one_add_negFour_le_fourPos

/-- The near-exact exponent-four cap as a finite menu-mean bound. -/
lemma menuMeanBound_fin_three_four_fourCap :
    MenuMeanBound (Fin 3) 3 4 fourCap := by
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_four_le_fourCap ht hcard hq

/-- The near-exact exponent-four cap uniformly over all action types. -/
lemma universalMenuBound_three_four_fourCap :
    UniversalMenuBound 3 4 fourCap := by
  classical
  intro Ar
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_four_le_fourCap ht hcard hq

/-- Upper bound for the sharp three-action exponent-four constant. -/
lemma sharpMenuConstant_three_four_le_fourCap :
    sharpMenuConstant 3 4 ≤ fourCap :=
  sharpMenuConstant_le_of_bound (by norm_num) universalMenuBound_three_four_fourCap

/-- The new cap strictly improves the previous `6602279 / 5000000` cap. -/
lemma fourCap_lt_previous_cap : fourCap < 6602279 / 5000000 := by
  norm_num [fourCap, fourMaxUpper]

lemma sharpMenuConstant_three_four_lt_previous_cap :
    sharpMenuConstant 3 4 < 6602279 / 5000000 :=
  sharpMenuConstant_three_four_le_fourCap.trans_lt fourCap_lt_previous_cap

/-- Ultra-tight exact rational bracket for the budget-three exponent-four
constant. -/
theorem sharpMenuConstant_three_four_bracket_fourCap :
    fourWitnessValue ≤ sharpMenuConstant 3 4 ∧
      sharpMenuConstant 3 4 ≤ fourCap :=
  ⟨fourWitnessValue_le_sharpMenuConstant (by norm_num),
    sharpMenuConstant_three_four_le_fourCap⟩

/-- The maximum bracket has width below `10⁻³⁸`. -/
lemma fourCap_bracket_width_lt :
    fourCap - fourWitnessValue < (1 : ℝ) / 10 ^ 38 := by
  norm_num [fourCap, fourMaxUpper, fourWitnessValue]

/-- Exact rational form of the positive-coefficient bound. -/
lemma fourPos_eq_explicit :
    fourPos =
      344927798576413491224596905163102751451102165582690792701551091877687961151 /
        297293159955281607449721116097082642887374711813151635850734913867821709683 := by
  norm_num [fourPos, fourCap, fourMaxUpper]

end SafeAgents.Rough.Cap4.ThreeActionFourUltraM10
