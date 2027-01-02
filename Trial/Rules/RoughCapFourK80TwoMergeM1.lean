import Trial.Rules.RoughCapFourTenTwoMerge

/-!
# Eighty-entry exponent-two cap by merging negative coefficients

For at most eighty entries there are at most seventy-nine negative
coefficients.  Cauchy--Schwarz and the general normalized merge reduce the
absolute coefficient sum to `158 / (79 + X²) - 1 / (1 + X)`.  The exact
square-plus-nonnegative-linear certificate below bounds this scalar envelope.
A rational symmetric witness gives a bracket of width below `10⁻⁶¹`.

All constants are exact rational numbers; the certificate itself needs no
numerical approximation.  The maximizing critical point is the positive root
near `2.187027` of `X⁴ - 316X³ - 474X² - 316X + 6241 = 0`;
`scalarCenterEighty` is the least multiple of `10⁻⁶²` above that root,
and `EightyPosCap` is the least multiple of `10⁻⁶¹` above the envelope
value at that center, so both residual coefficients in the certificate are
nonnegative.  The matching symmetric witness is taken at
`r = 79 / scalarCenterEighty`.
-/

namespace SafeAgents.Rough.Cap4.EightyTwoMergeM1

open scoped Real
open Finset Set
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.FiniteMenuCap
open SafeAgents.Rough.Cap3.SharpBudget
open SafeAgents.Rough.Cap3.Bridge

variable {A : Type} [DecidableEq A]

/-! ## Exponent-two upper bound for `K = 80` -/

/-- Positive scalar cap for the eighty-entry envelope. -/
noncomputable def EightyPosCap : ℝ := (15720500812316437675505977255099660706822290247288526482192227 / 10000000000000000000000000000000000000000000000000000000000000)

/-- Absolute-coefficient cap for eighty entries at exponent two. -/
noncomputable def EightyCap : ℝ := (10720500812316437675505977255099660706822290247288526482192227 / 5000000000000000000000000000000000000000000000000000000000000)

/-- Center of the square in the exact scalar certificate. -/
noncomputable def scalarCenterEighty : ℝ := (109351350485790696275404973095071622176591577115081657035974377 / 50000000000000000000000000000000000000000000000000000000000000)

/-- Linear factor multiplying the square in the scalar certificate. -/
noncomputable def scalarSquareLinearEighty : ℝ := (2362070514447683064308361711173664742552818394783580832603140001244679443261947811724521735210996709090422155125005960567579 / 250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)

/-- Remaining nonnegative linear coefficient in the scalar certificate. -/
noncomputable def scalarLinearCoeffEighty : ℝ := (99407042693192945570125501203524161036178397528676049749352549683737417481039184050563916576362124477370088295053324662769849 / 25000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)

/-- Remaining positive constant in the scalar certificate. -/
noncomputable def scalarConstantEighty : ℝ := (1024475261824037579017988138665717528478679827842623322071157092117847580402999937146573515668948000793498740308990933530076105241425506105606353231824474627506715546023676972775529280309 / 625000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)

/-- Exact square-plus-nonnegative-linear certificate for the `n = 79` scalar
envelope.  Every coefficient on the right is nonnegative on `X ≥ 0`. -/
lemma normalized_eighty_le_eightyPosCap {X : ℝ} (hX : 0 ≤ X) :
    158 / (79 + X ^ 2) - 1 / (1 + X) ≤ EightyPosCap := by
  have hXden : 0 < 1 + X := by linarith
  have hXsqden : 0 < 79 + X ^ 2 := by positivity
  have hden : 0 < (79 + X ^ 2) * (1 + X) := mul_pos hXsqden hXden
  have hg : 158 / (79 + X ^ 2) - 1 / (1 + X) =
      (-X ^ 2 + 158 * X + 79) / ((79 + X ^ 2) * (1 + X)) := by
    field_simp [hXden.ne', hXsqden.ne']
    ring
  rw [hg, div_le_iff₀ hden]
  have hfac : 0 ≤ EightyPosCap * X + scalarSquareLinearEighty := by
    have hmul : 0 ≤ EightyPosCap * X :=
      mul_nonneg (by norm_num [EightyPosCap]) hX
    have hq : 0 ≤ scalarSquareLinearEighty := by
      norm_num [scalarSquareLinearEighty]
    linarith
  have hprod : 0 ≤ (EightyPosCap * X + scalarSquareLinearEighty) *
      (X - scalarCenterEighty) ^ 2 := mul_nonneg hfac (sq_nonneg _)
  have hlin : 0 ≤ scalarLinearCoeffEighty * X :=
    mul_nonneg (by norm_num [scalarLinearCoeffEighty]) hX
  have hconst : 0 ≤ scalarConstantEighty := by
    norm_num [scalarConstantEighty]
  have hid : EightyPosCap * ((79 + X ^ 2) * (1 + X)) -
      (-X ^ 2 + 158 * X + 79) =
      (EightyPosCap * X + scalarSquareLinearEighty) *
          (X - scalarCenterEighty) ^ 2 +
        scalarLinearCoeffEighty * X + scalarConstantEighty := by
    simp only [EightyPosCap, scalarSquareLinearEighty, scalarCenterEighty,
      scalarLinearCoeffEighty, scalarConstantEighty]
    ring_nf
  have hP : 0 ≤ EightyPosCap * ((79 + X ^ 2) * (1 + X)) -
      (-X ^ 2 + 158 * X + 79) := by
    rw [hid]
    exact add_nonneg (add_nonneg hprod hlin) hconst
  linarith

/-- Cauchy reduction for the eighty-entry scalar envelope. -/
lemma normalized_eighty_le_eightyPosCap_of_sq_sum_le {X Y : ℝ}
    (hX : 0 ≤ X) (hXY : X ^ 2 ≤ 79 * Y) :
    2 / (1 + Y) - 1 / (1 + X) ≤ EightyPosCap := by
  have hY : 0 ≤ Y := by nlinarith [sq_nonneg X]
  have hYden : 0 < 1 + Y := by linarith
  have hXsqden : 0 < 79 + X ^ 2 := by positivity
  have hcompare : 2 / (1 + Y) ≤ 158 / (79 + X ^ 2) := by
    apply (div_le_div_iff₀ hYden hXsqden).2
    nlinarith
  exact (sub_le_sub_right hcompare (1 / (1 + X))).trans
    (normalized_eighty_le_eightyPosCap hX)

/-- Eighty-entry exponent-two absolute-coefficient cap. -/
lemma sum_abs_menuCoeff_two_le_EightyCap {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 80) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) :
    (∑ a ∈ t, |SafeAgents.Rough.menuCoeff t 2 q a|) ≤ EightyCap := by
  classical
  let Z1 : ℝ := ∑ b ∈ t, q b ^ (-1 : ℝ)
  let p : A → ℝ := fun a => q a ^ (-1 : ℝ) / Z1
  have hZ1 : 0 < Z1 := by
    dsimp [Z1]
    exact sum_pos (fun b hb => Real.rpow_pos_of_pos (hq b hb) _) ht
  have hp : ∀ a ∈ t, 0 < p a := by
    intro a ha
    dsimp [p]
    exact div_pos (Real.rpow_pos_of_pos (hq a ha) _) hZ1
  have hpsum : (∑ a ∈ t, p a) = 1 := by
    dsimp [p, Z1]
    rw [← Finset.sum_div]
    exact div_self hZ1.ne'
  have hbound := SafeAgents.Rough.Cap4.TenTwoMergeM7.sum_abs_normalized_two_le_of_scalar_of_card_le
    (A := A) (t := t) 80 (by norm_num) ht hcard hp hpsum
    (c := EightyPosCap)
    (fun hX hXY => normalized_eighty_le_eightyPosCap_of_sq_sum_le hX hXY)
  have hsumEq : (∑ a ∈ t, |SafeAgents.Rough.menuCoeff t 2 q a|) =
      ∑ a ∈ t, |2 * ((p a) ^ 2 / (∑ b ∈ t, (p b) ^ 2)) - p a| := by
    apply sum_congr rfl
    intro a ha
    rw [SafeAgents.Rough.Cap4.FiveTwoMergedPositive.M10.menuCoeff_two_eq_normalized_p
      ht hq ha]
    dsimp [p, Z1]
    ring_nf
  rw [hsumEq]
  calc
    (∑ a ∈ t, |2 * ((p a) ^ 2 / (∑ b ∈ t, (p b) ^ 2)) - p a|) ≤
        2 * EightyPosCap - 1 := hbound
    _ = EightyCap := by norm_num [EightyPosCap, EightyCap]

/-- The eighty-entry cap packaged as a finite menu-mean bound. -/
lemma menuMeanBound_fin_eighty_two_EightyCap :
    MenuMeanBound (Fin 80) 80 2 EightyCap := by
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_two_le_EightyCap ht hcard hq

/-- The eighty-entry cap uniformly over all action types. -/
lemma universalMenuBound_eighty_two_EightyCap :
    UniversalMenuBound 80 2 EightyCap := by
  classical
  intro Ar
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_two_le_EightyCap ht hcard hq

/-- Upper bound for the sharp eighty-entry exponent-two constant. -/
lemma sharpMenuConstant_eighty_two_le_EightyCap :
    sharpMenuConstant 80 2 ≤ EightyCap :=
  sharpMenuConstant_le_of_bound (by norm_num) universalMenuBound_eighty_two_EightyCap


/-! ## A matching symmetric eighty-entry witness -/

/-- The symmetric eighty-entry menu `(1, r, ..., r)`. -/
noncomputable def EightyQOfTwo (r : ℝ) : Fin 80 → ℝ :=
  fun i => if i = 0 then 1 else r

lemma EightyQOfTwo_pos {r : ℝ} (hr : 0 < r) : ∀ i, 0 < EightyQOfTwo r i := by
  intro i
  by_cases h : i = 0
  · simp [EightyQOfTwo, h]
  · simp [EightyQOfTwo, h, hr]

lemma sum_univ_Eighty_rpow_neg_two (r : ℝ) :
    (∑ b : Fin 80, (EightyQOfTwo r b) ^ (-2 : ℝ)) =
      1 + 79 * r ^ (-2 : ℝ) := by
  rw [Fin.sum_univ_succ]
  simp [EightyQOfTwo, Finset.sum_const, nsmul_eq_mul]

lemma sum_univ_Eighty_rpow_neg_one (r : ℝ) :
    (∑ b : Fin 80, (EightyQOfTwo r b) ^ (-1 : ℝ)) =
      1 + 79 * r ^ (-1 : ℝ) := by
  rw [Fin.sum_univ_succ]
  simp [EightyQOfTwo, Finset.sum_const, nsmul_eq_mul]

noncomputable def symDenEighty (r : ℝ) : ℝ := (r ^ 2 + 79) * (r + 79)
noncomputable def symZeroEighty (r : ℝ) : ℝ :=
  (r ^ 3 + 158 * r ^ 2 - 79 * r) / symDenEighty r
noncomputable def symOtherEighty (r : ℝ) : ℝ :=
  (-r ^ 2 + 2 * r + 79) / symDenEighty r
noncomputable def symValueEighty (r : ℝ) : ℝ :=
  (r ^ 3 + 237 * r ^ 2 - 237 * r - 6241) / symDenEighty r

lemma symDenEighty_pos {r : ℝ} (hr : 0 < r) : 0 < symDenEighty r := by
  unfold symDenEighty
  positivity

lemma menuCoeff_EightyQOfTwo_zero {r : ℝ} (hr : 0 < r) :
    menuCoeff (Finset.univ : Finset (Fin 80)) 2 (EightyQOfTwo r) 0 =
      symZeroEighty r := by
  unfold menuCoeff menuDenWeight menuNumWeight symZeroEighty symDenEighty
  have h12 : (1 - 2 : ℝ) = -1 := by norm_num
  have h21 : (2 - 1 : ℝ) = 1 := by norm_num
  simp only [h21, h12]
  rw [sum_univ_Eighty_rpow_neg_two, sum_univ_Eighty_rpow_neg_one]
  simp [EightyQOfTwo]
  rw [Real.rpow_neg_one]
  field_simp [hr.ne']
  ring

lemma menuCoeff_EightyQOfTwo_succ {r : ℝ} (hr : 0 < r) (j : Fin 79) :
    menuCoeff (Finset.univ : Finset (Fin 80)) 2 (EightyQOfTwo r) j.succ =
      symOtherEighty r := by
  unfold menuCoeff menuDenWeight menuNumWeight symOtherEighty symDenEighty
  have h12 : (1 - 2 : ℝ) = -1 := by norm_num
  have h21 : (2 - 1 : ℝ) = 1 := by norm_num
  simp only [h21, h12]
  rw [sum_univ_Eighty_rpow_neg_two, sum_univ_Eighty_rpow_neg_one]
  simp [EightyQOfTwo, Fin.succ_ne_zero]
  rw [Real.rpow_neg_one]
  field_simp [hr.ne']
  ring

/-- In the one-positive/seventy-nine-negative sign regime, the absolute sum is
`symValueEighty`. -/
lemma coeffSum_EightyQOfTwo_of_ten_le {r : ℝ} (hr : 10 ≤ r) :
    (∑ a : Fin 80, |menuCoeff (Finset.univ : Finset (Fin 80)) 2
      (EightyQOfTwo r) a|) = symValueEighty r := by
  have hr0 : 0 < r := by linarith
  have hD := symDenEighty_pos hr0
  have hzeroNum : 0 ≤ r ^ 3 + 158 * r ^ 2 - 79 * r := by
    have hfac : 0 ≤ r * (r ^ 2 + 158 * r - 79) := by
      apply mul_nonneg hr0.le
      nlinarith [sq_nonneg r, hr]
    nlinarith [hfac]
  have hotherNum : -r ^ 2 + 2 * r + 79 ≤ 0 := by
    have hnon : 0 ≤ (r - 10) * (r + 8) :=
      mul_nonneg (by linarith) (by linarith)
    nlinarith [hnon]
  have hzero : 0 ≤ symZeroEighty r := div_nonneg hzeroNum hD.le
  have hother : symOtherEighty r ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg hotherNum hD.le
  rw [Fin.sum_univ_succ]
  have h0 : |menuCoeff (Finset.univ : Finset (Fin 80)) 2
      (EightyQOfTwo r) 0| = symZeroEighty r := by
    rw [menuCoeff_EightyQOfTwo_zero hr0]
    exact abs_of_nonneg hzero
  have hsucc : ∀ j : Fin 79,
      |menuCoeff (Finset.univ : Finset (Fin 80)) 2 (EightyQOfTwo r) j.succ| =
        -symOtherEighty r := by
    intro j
    rw [menuCoeff_EightyQOfTwo_succ hr0 j]
    exact abs_of_nonpos hother
  rw [h0, Finset.sum_congr rfl (fun j _ => hsucc j)]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  unfold symValueEighty symZeroEighty symOtherEighty
  field_simp [hD.ne']
  ring

/-- Every point in the symmetric sign regime lower-bounds every sharp
constant with budget at least 80. -/
theorem EightyQOfTwo_le_sharpMenuConstant {K : ℕ} (hK : 80 ≤ K)
    {r : ℝ} (hr : 10 ≤ r) :
    symValueEighty r ≤ sharpMenuConstant K 2 := by
  apply le_sharpMenuConstant_of_lowerBound (by norm_num : (1 : ℝ) ≤ 2)
  intro d hd
  have h80 : MenuMeanBound (Fin 80) 80 2 d :=
    SafeAgents.Rough.MenuNormalize.menuMeanBound_of_embedding (Fin.castLEEmb hK)
      (SafeAgents.Rough.MenuNormalize.menuMeanBound_mono_budget hK (hd (Fin K)))
  have hle := SafeAgents.Rough.Cap3.Bridge.coeffSum_le_of_menuMeanBound
    (t := (Finset.univ : Finset (Fin 80))) (by exact ⟨0, by simp⟩) (by simp)
    (q := EightyQOfTwo r) (fun a _ => EightyQOfTwo_pos (by linarith) a) h80
  rwa [coeffSum_EightyQOfTwo_of_ten_le hr] at hle

/-- The rational symmetric ratio `79 / scalarCenterEighty`. -/
noncomputable def witnessREighty : ℝ := (3950000000000000000000000000000000000000000000000000000000000000 / 109351350485790696275404973095071622176591577115081657035974377)

/-- Exact absolute-coefficient-sum value at `witnessREighty`. -/
noncomputable def witnessValueEighty : ℝ := (71564424888910209218157569288379856793112316196493008332158766106336184244645454166128986159214058166614052978649944945852363900884823583713121787734206894334803934481857420335445544479367 / 33377370209557817124781998277020496360126970831236039975316252092114013560705473498424907205144492061566878138280101674093823199115176416286878212265793105665196065518142579664554455520633)

lemma witnessREighty_eq_79_div_scalarCenterEighty :
    witnessREighty = 79 / scalarCenterEighty := by
  norm_num [witnessREighty, scalarCenterEighty]

lemma witnessREighty_ten_le : 10 ≤ witnessREighty := by
  norm_num [witnessREighty]

lemma symValueEighty_witnessREighty :
    symValueEighty witnessREighty = witnessValueEighty := by
  norm_num [symValueEighty, symDenEighty, witnessREighty,
    witnessValueEighty]

lemma coeffSum_witnessREighty :
    (∑ a : Fin 80, |menuCoeff (Finset.univ : Finset (Fin 80)) 2
      (EightyQOfTwo witnessREighty) a|) = witnessValueEighty := by
  rw [coeffSum_EightyQOfTwo_of_ten_le witnessREighty_ten_le]
  exact symValueEighty_witnessREighty

theorem witnessValueEighty_le_sharpMenuConstant {K : ℕ} (hK : 80 ≤ K) :
    witnessValueEighty ≤ sharpMenuConstant K 2 := by
  have h := EightyQOfTwo_le_sharpMenuConstant hK
    (r := witnessREighty) witnessREighty_ten_le
  rwa [symValueEighty_witnessREighty] at h

/-- Rational bracket for the eighty-entry sharp constant. -/
theorem sharpMenuConstant_eighty_two_bracket :
    witnessValueEighty ≤ sharpMenuConstant 80 2 ∧
      sharpMenuConstant 80 2 ≤ EightyCap :=
  ⟨witnessValueEighty_le_sharpMenuConstant (by norm_num),
    sharpMenuConstant_eighty_two_le_EightyCap⟩

lemma eighty_two_bracket_width_lt_1e61 :
    0 < EightyCap - witnessValueEighty ∧
      EightyCap - witnessValueEighty < 1 / 10 ^ 61 := by
  constructor <;> norm_num [EightyCap, witnessValueEighty]

lemma eighty_two_bracket_width_lt_1e60 :
    0 < EightyCap - witnessValueEighty ∧
      EightyCap - witnessValueEighty < 1 / 10 ^ 60 := by
  rcases eighty_two_bracket_width_lt_1e61 with ⟨hpos, hlt⟩
  refine ⟨hpos, ?_⟩
  have hle : (1 : ℝ) / 10 ^ 61 ≤ 1 / 10 ^ 60 := by norm_num
  linarith

lemma eighty_two_bracket_width_lt_1e59 :
    0 < EightyCap - witnessValueEighty ∧
      EightyCap - witnessValueEighty < 1 / 10 ^ 59 := by
  rcases eighty_two_bracket_width_lt_1e60 with ⟨hpos, hlt⟩
  refine ⟨hpos, ?_⟩
  have hle : (1 : ℝ) / 10 ^ 60 ≤ 1 / 10 ^ 59 := by norm_num
  linarith

lemma eighty_two_bracket_width_lt_1e50 :
    0 < EightyCap - witnessValueEighty ∧
      EightyCap - witnessValueEighty < 1 / 10 ^ 50 := by
  rcases eighty_two_bracket_width_lt_1e59 with ⟨hpos, hlt⟩
  refine ⟨hpos, ?_⟩
  have hle : (1 : ℝ) / 10 ^ 59 ≤ 1 / 10 ^ 50 := by norm_num
  linarith

end SafeAgents.Rough.Cap4.EightyTwoMergeM1
