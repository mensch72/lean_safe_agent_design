import Trial.Rules.RoughCapFourTenTwoMerge

/-!
# Eighty-seven-entry exponent-two cap by merging negative coefficients

For at most eighty-seven entries there are at most eighty-six negative
coefficients.  Cauchy--Schwarz and the general normalized merge reduce the
absolute coefficient sum to `172 / (86 + X²) - 1 / (1 + X)`.  The exact
square-plus-nonnegative-linear certificate below bounds this scalar envelope.
A rational symmetric witness gives an explicit rational bracket of width
strictly below `10⁻⁶²`.

All constants are exact rational numbers; the certificate itself needs no
numerical approximation.  The scalar center is the least multiple of `10⁻⁷⁰`
above the maximizing critical point, the root near `2.26483566474977` of
`X⁴ - 344X³ - 516X² - 344X + 7396 = 0`, and `EightySevenPosCap` is the least
multiple of `5 · 10⁻⁶⁴` above the envelope value at that center.  Both residual
coefficients in the certificate are positive.  The matching symmetric witness
is taken at `r = 86 / scalarCenterEightySeven` and lies in the sign regime
`r ≥ 11`.  This is an explicit rational upper bound and an explicit rational
lower bound, not a claim that either bound is optimal.
-/

namespace SafeAgents.Rough.Cap4.EightySevenTwoMergeM5

open scoped Real
open Finset Set
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.FiniteMenuCap
open SafeAgents.Rough.Cap3.SharpBudget
open SafeAgents.Rough.Cap3.Bridge

variable {A : Type} [DecidableEq A]

/-! ## Exponent-two upper bound for `K = 87` -/

/-- Positive scalar cap for the eighty-seven-entry envelope. -/
noncomputable def EightySevenPosCap : ℝ := (3162260425110398498710278685072977846508964171199942318506731811 / 2000000000000000000000000000000000000000000000000000000000000000)

/-- Absolute-coefficient cap for eighty-seven entries at exponent two. -/
noncomputable def EightySevenCap : ℝ := (2162260425110398498710278685072977846508964171199942318506731811 / 1000000000000000000000000000000000000000000000000000000000000000)

/-- Center of the square in the exact scalar certificate. -/
noncomputable def scalarCenterEightySeven : ℝ := (22648356647497700619604039456778981221060635701645270429110747689931751 / 10000000000000000000000000000000000000000000000000000000000000000000000)

/-- Linear factor multiplying the square in the scalar certificate. -/
noncomputable def scalarSquareLinearEightySeven : ℝ := (97431304045719991013561933155182018462201589022784986455840539412309970056495869639972799603534855093423845830259556853222000650631061 / 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)

/-- Remaining nonnegative linear coefficient in the scalar certificate. -/
noncomputable def scalarLinearCoeffEightySeven : ℝ := (198372756658457913520257266129379225016142178432319415086646073250931356331556180364480307248319653979261087508085097957266523176782512153433 / 200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)

/-- Remaining positive constant in the scalar certificate. -/
noncomputable def scalarConstantEightySeven : ℝ := (539721308357401499655895849272695041934017630278009046436723502432834913326361717473746408643515967583204734656731530136677995670672247000725942162796168904924020296932127910289996575282977451381866450729882939 / 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)

/-- Exact square-plus-nonnegative-linear certificate for the `n = 86` scalar
envelope.  Every coefficient on the right is nonnegative on `X ≥ 0`. -/
lemma normalized_eightySeven_le_eightySevenPosCap {X : ℝ} (hX : 0 ≤ X) :
    172 / (86 + X ^ 2) - 1 / (1 + X) ≤ EightySevenPosCap := by
  have hXden : 0 < 1 + X := by linarith
  have hXsqden : 0 < 86 + X ^ 2 := by positivity
  have hden : 0 < (86 + X ^ 2) * (1 + X) := mul_pos hXsqden hXden
  have hg : 172 / (86 + X ^ 2) - 1 / (1 + X) =
      (-X ^ 2 + 172 * X + 86) / ((86 + X ^ 2) * (1 + X)) := by
    field_simp [hXden.ne', hXsqden.ne']
    ring
  rw [hg, div_le_iff₀ hden]
  have hfac : 0 ≤ EightySevenPosCap * X + scalarSquareLinearEightySeven := by
    have hmul : 0 ≤ EightySevenPosCap * X :=
      mul_nonneg (by norm_num [EightySevenPosCap]) hX
    have hq : 0 ≤ scalarSquareLinearEightySeven := by
      norm_num [scalarSquareLinearEightySeven]
    linarith
  have hprod : 0 ≤ (EightySevenPosCap * X + scalarSquareLinearEightySeven) *
      (X - scalarCenterEightySeven) ^ 2 := mul_nonneg hfac (sq_nonneg _)
  have hlin : 0 ≤ scalarLinearCoeffEightySeven * X :=
    mul_nonneg (by norm_num [scalarLinearCoeffEightySeven]) hX
  have hconst : 0 ≤ scalarConstantEightySeven := by
    norm_num [scalarConstantEightySeven]
  have hid : EightySevenPosCap * ((86 + X ^ 2) * (1 + X)) -
      (-X ^ 2 + 172 * X + 86) =
      (EightySevenPosCap * X + scalarSquareLinearEightySeven) *
          (X - scalarCenterEightySeven) ^ 2 +
        scalarLinearCoeffEightySeven * X + scalarConstantEightySeven := by
    simp only [EightySevenPosCap, scalarSquareLinearEightySeven, scalarCenterEightySeven,
      scalarLinearCoeffEightySeven, scalarConstantEightySeven]
    ring_nf
  have hP : 0 ≤ EightySevenPosCap * ((86 + X ^ 2) * (1 + X)) -
      (-X ^ 2 + 172 * X + 86) := by
    rw [hid]
    exact add_nonneg (add_nonneg hprod hlin) hconst
  linarith

/-- Cauchy reduction for the eighty-seven-entry scalar envelope. -/
lemma normalized_eightySeven_le_eightySevenPosCap_of_sq_sum_le {X Y : ℝ}
    (hX : 0 ≤ X) (hXY : X ^ 2 ≤ 86 * Y) :
    2 / (1 + Y) - 1 / (1 + X) ≤ EightySevenPosCap := by
  have hY : 0 ≤ Y := by nlinarith [sq_nonneg X]
  have hYden : 0 < 1 + Y := by linarith
  have hXsqden : 0 < 86 + X ^ 2 := by positivity
  have hcompare : 2 / (1 + Y) ≤ 172 / (86 + X ^ 2) := by
    apply (div_le_div_iff₀ hYden hXsqden).2
    nlinarith
  exact (sub_le_sub_right hcompare (1 / (1 + X))).trans
    (normalized_eightySeven_le_eightySevenPosCap hX)

/-- Eighty-seven-entry exponent-two absolute-coefficient cap. -/
lemma sum_abs_menuCoeff_two_le_EightySevenCap {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 87) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) :
    (∑ a ∈ t, |SafeAgents.Rough.menuCoeff t 2 q a|) ≤ EightySevenCap := by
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
    (A := A) (t := t) 87 (by norm_num) ht hcard hp hpsum
    (c := EightySevenPosCap)
    (fun hX hXY => normalized_eightySeven_le_eightySevenPosCap_of_sq_sum_le hX hXY)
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
        2 * EightySevenPosCap - 1 := hbound
    _ = EightySevenCap := by norm_num [EightySevenPosCap, EightySevenCap]

/-- The eighty-seven-entry cap packaged as a finite menu-mean bound. -/
lemma menuMeanBound_fin_eightySeven_two_EightySevenCap :
    MenuMeanBound (Fin 87) 87 2 EightySevenCap := by
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_two_le_EightySevenCap ht hcard hq

/-- The eighty-seven-entry cap uniformly over all action types. -/
lemma universalMenuBound_eightySeven_two_EightySevenCap :
    UniversalMenuBound 87 2 EightySevenCap := by
  classical
  intro Ar
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_two_le_EightySevenCap ht hcard hq

/-- Upper bound for the sharp eighty-seven-entry exponent-two constant. -/
lemma sharpMenuConstant_eightySeven_two_le_EightySevenCap :
    sharpMenuConstant 87 2 ≤ EightySevenCap :=
  sharpMenuConstant_le_of_bound (by norm_num) universalMenuBound_eightySeven_two_EightySevenCap


/-! ## A matching symmetric eighty-seven-entry witness -/

/-- The symmetric eighty-seven-entry menu `(1, r, ..., r)`. -/
noncomputable def EightySevenQOfTwo (r : ℝ) : Fin 87 → ℝ :=
  fun i => if i = 0 then 1 else r

lemma EightySevenQOfTwo_pos {r : ℝ} (hr : 0 < r) : ∀ i, 0 < EightySevenQOfTwo r i := by
  intro i
  by_cases h : i = 0
  · simp [EightySevenQOfTwo, h]
  · simp [EightySevenQOfTwo, h, hr]

lemma sum_univ_EightySeven_rpow_neg_two (r : ℝ) :
    (∑ b : Fin 87, (EightySevenQOfTwo r b) ^ (-2 : ℝ)) =
      1 + 86 * r ^ (-2 : ℝ) := by
  rw [Fin.sum_univ_succ]
  simp [EightySevenQOfTwo, Finset.sum_const, nsmul_eq_mul]

lemma sum_univ_EightySeven_rpow_neg_one (r : ℝ) :
    (∑ b : Fin 87, (EightySevenQOfTwo r b) ^ (-1 : ℝ)) =
      1 + 86 * r ^ (-1 : ℝ) := by
  rw [Fin.sum_univ_succ]
  simp [EightySevenQOfTwo, Finset.sum_const, nsmul_eq_mul]

noncomputable def symDenEightySeven (r : ℝ) : ℝ := (r ^ 2 + 86) * (r + 86)
noncomputable def symZeroEightySeven (r : ℝ) : ℝ :=
  (r ^ 3 + 172 * r ^ 2 - 86 * r) / symDenEightySeven r
noncomputable def symOtherEightySeven (r : ℝ) : ℝ :=
  (-r ^ 2 + 2 * r + 86) / symDenEightySeven r
noncomputable def symValueEightySeven (r : ℝ) : ℝ :=
  (r ^ 3 + 258 * r ^ 2 - 258 * r - 7396) / symDenEightySeven r

lemma symDenEightySeven_pos {r : ℝ} (hr : 0 < r) : 0 < symDenEightySeven r := by
  unfold symDenEightySeven
  positivity

lemma menuCoeff_EightySevenQOfTwo_zero {r : ℝ} (hr : 0 < r) :
    menuCoeff (Finset.univ : Finset (Fin 87)) 2 (EightySevenQOfTwo r) 0 =
      symZeroEightySeven r := by
  unfold menuCoeff menuDenWeight menuNumWeight symZeroEightySeven symDenEightySeven
  have h12 : (1 - 2 : ℝ) = -1 := by norm_num
  have h21 : (2 - 1 : ℝ) = 1 := by norm_num
  simp only [h21, h12]
  rw [sum_univ_EightySeven_rpow_neg_two, sum_univ_EightySeven_rpow_neg_one]
  simp [EightySevenQOfTwo]
  rw [Real.rpow_neg_one]
  field_simp [hr.ne']
  ring

lemma menuCoeff_EightySevenQOfTwo_succ {r : ℝ} (hr : 0 < r) (j : Fin 86) :
    menuCoeff (Finset.univ : Finset (Fin 87)) 2 (EightySevenQOfTwo r) j.succ =
      symOtherEightySeven r := by
  unfold menuCoeff menuDenWeight menuNumWeight symOtherEightySeven symDenEightySeven
  have h12 : (1 - 2 : ℝ) = -1 := by norm_num
  have h21 : (2 - 1 : ℝ) = 1 := by norm_num
  simp only [h21, h12]
  rw [sum_univ_EightySeven_rpow_neg_two, sum_univ_EightySeven_rpow_neg_one]
  simp [EightySevenQOfTwo, Fin.succ_ne_zero]
  rw [Real.rpow_neg_one]
  field_simp [hr.ne']
  ring

/-- In the one-positive/eighty-six-negative sign regime, the absolute sum is
`symValueEightySeven`. -/
lemma coeffSum_EightySevenQOfTwo_of_eleven_le {r : ℝ} (hr : 11 ≤ r) :
    (∑ a : Fin 87, |menuCoeff (Finset.univ : Finset (Fin 87)) 2
      (EightySevenQOfTwo r) a|) = symValueEightySeven r := by
  have hr0 : 0 < r := by linarith
  have hD := symDenEightySeven_pos hr0
  have hzeroNum : 0 ≤ r ^ 3 + 172 * r ^ 2 - 86 * r := by
    have hfac : 0 ≤ r * (r ^ 2 + 172 * r - 86) := by
      apply mul_nonneg hr0.le
      nlinarith [sq_nonneg r, hr]
    nlinarith [hfac]
  have hotherNum : -r ^ 2 + 2 * r + 86 ≤ 0 := by
    have hnon : 0 ≤ (r - 11) * (r + 9) :=
      mul_nonneg (by linarith) (by linarith)
    nlinarith [hnon]
  have hzero : 0 ≤ symZeroEightySeven r := div_nonneg hzeroNum hD.le
  have hother : symOtherEightySeven r ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg hotherNum hD.le
  rw [Fin.sum_univ_succ]
  have h0 : |menuCoeff (Finset.univ : Finset (Fin 87)) 2
      (EightySevenQOfTwo r) 0| = symZeroEightySeven r := by
    rw [menuCoeff_EightySevenQOfTwo_zero hr0]
    exact abs_of_nonneg hzero
  have hsucc : ∀ j : Fin 86,
      |menuCoeff (Finset.univ : Finset (Fin 87)) 2 (EightySevenQOfTwo r) j.succ| =
        -symOtherEightySeven r := by
    intro j
    rw [menuCoeff_EightySevenQOfTwo_succ hr0 j]
    exact abs_of_nonpos hother
  rw [h0, Finset.sum_congr rfl (fun j _ => hsucc j)]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  unfold symValueEightySeven symZeroEightySeven symOtherEightySeven
  field_simp [hD.ne']
  ring

/-- Every point in the symmetric sign regime lower-bounds every sharp
constant with budget at least 87. -/
theorem EightySevenQOfTwo_le_sharpMenuConstant {K : ℕ} (hK : 87 ≤ K)
    {r : ℝ} (hr : 11 ≤ r) :
    symValueEightySeven r ≤ sharpMenuConstant K 2 := by
  apply le_sharpMenuConstant_of_lowerBound (by norm_num : (1 : ℝ) ≤ 2)
  intro d hd
  have h87 : MenuMeanBound (Fin 87) 87 2 d :=
    SafeAgents.Rough.MenuNormalize.menuMeanBound_of_embedding (Fin.castLEEmb hK)
      (SafeAgents.Rough.MenuNormalize.menuMeanBound_mono_budget hK (hd (Fin K)))
  have hle := SafeAgents.Rough.Cap3.Bridge.coeffSum_le_of_menuMeanBound
    (t := (Finset.univ : Finset (Fin 87))) (by exact ⟨0, by simp⟩) (by simp)
    (q := EightySevenQOfTwo r) (fun a _ => EightySevenQOfTwo_pos (by linarith) a) h87
  rwa [coeffSum_EightySevenQOfTwo_of_eleven_le hr] at hle

/-- The rational symmetric ratio `86 / scalarCenterEightySeven`. -/
noncomputable def witnessREightySeven : ℝ := (860000000000000000000000000000000000000000000000000000000000000000000000 / 22648356647497700619604039456778981221060635701645270429110747689931751)

/-- Exact absolute-coefficient-sum value at `witnessREightySeven`. -/
noncomputable def witnessValueEightySeven : ℝ := (214440576387466190709996594928967435103858119449763929497929655425486065768428395424208469721243175626493589938377900578565526469419034558357751752448283730285431616975028008227309503213958481052848537611907214083 / 99174259444959087828918403928866647818435588868888673463262752976971145305832813176448405054004753590082363427036211375115756348835531855468908247551716269714568383024971991772690496786041518947151462388092785917)

lemma witnessREightySeven_eq_86_div_scalarCenterEightySeven :
    witnessREightySeven = 86 / scalarCenterEightySeven := by
  norm_num [witnessREightySeven, scalarCenterEightySeven]

lemma witnessREightySeven_eleven_le : 11 ≤ witnessREightySeven := by
  norm_num [witnessREightySeven]

lemma symValueEightySeven_witnessREightySeven :
    symValueEightySeven witnessREightySeven = witnessValueEightySeven := by
  norm_num [symValueEightySeven, symDenEightySeven, witnessREightySeven,
    witnessValueEightySeven]

lemma coeffSum_witnessREightySeven :
    (∑ a : Fin 87, |menuCoeff (Finset.univ : Finset (Fin 87)) 2
      (EightySevenQOfTwo witnessREightySeven) a|) = witnessValueEightySeven := by
  rw [coeffSum_EightySevenQOfTwo_of_eleven_le witnessREightySeven_eleven_le]
  exact symValueEightySeven_witnessREightySeven

theorem witnessValueEightySeven_le_sharpMenuConstant {K : ℕ} (hK : 87 ≤ K) :
    witnessValueEightySeven ≤ sharpMenuConstant K 2 := by
  have h := EightySevenQOfTwo_le_sharpMenuConstant hK
    (r := witnessREightySeven) witnessREightySeven_eleven_le
  rwa [symValueEightySeven_witnessREightySeven] at h

/-- Rational bracket for the eighty-seven-entry sharp constant. -/
theorem sharpMenuConstant_eightySeven_two_bracket :
    witnessValueEightySeven ≤ sharpMenuConstant 87 2 ∧
      sharpMenuConstant 87 2 ≤ EightySevenCap :=
  ⟨witnessValueEightySeven_le_sharpMenuConstant (by norm_num),
    sharpMenuConstant_eightySeven_two_le_EightySevenCap⟩

lemma eightySeven_two_bracket_width_lt_1e62 :
    0 < EightySevenCap - witnessValueEightySeven ∧
      EightySevenCap - witnessValueEightySeven < 1 / 10 ^ 62 := by
  constructor <;> norm_num [EightySevenCap, witnessValueEightySeven]

end SafeAgents.Rough.Cap4.EightySevenTwoMergeM5
