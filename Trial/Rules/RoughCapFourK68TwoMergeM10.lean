import Trial.Rules.RoughCapFourK67TwoMergeM1

/-!
# Sixty-eight-entry exponent-two cap by merging negative coefficients

For at most sixty-eight entries there are at most sixty-seven negative
coefficients.  Cauchy--Schwarz and the general normalized merge reduce the
absolute coefficient sum to `134 / (67 + X²) - 1 / (1 + X)`.  The exact
square-plus-nonnegative-linear certificate below bounds this scalar envelope.
A rational symmetric witness gives a bracket of width below `10⁻⁵⁰`.

All constants are exact rational numbers; the certificate itself needs no
numerical approximation.  The maximizing critical point is a root of
`X⁴ - 268X³ - 402X² - 268X + 4489 = 0`; `scalarCenterSixtyEight` is a
truncation of its positive root near `2`, and the cap is rounded upward.
-/

namespace SafeAgents.Rough.Cap4.SixtyEightTwoMergeM10

open scoped Real
open Finset Set
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.FiniteMenuCap
open SafeAgents.Rough.Cap3.SharpBudget
open SafeAgents.Rough.Cap3.Bridge

variable {A : Type} [DecidableEq A]

/-! ## Exponent-two upper bound for `K = 68` -/

/-- Positive scalar cap for the sixty-eight-entry envelope. -/
noncomputable def SixtyEightPosCap : ℝ := (194261367565611229377908061456572715495574417615423031 / 125000000000000000000000000000000000000000000000000000)

/-- Absolute-coefficient cap for sixty-eight entries at exponent two. -/
noncomputable def SixtyEightCap : ℝ := (131761367565611229377908061456572715495574417615423031 / 62500000000000000000000000000000000000000000000000000)

/-- Center of the square in the exact scalar certificate. -/
noncomputable def scalarCenterSixtyEight : ℝ := (204218311629378470288737119776625731616942509663258193379 / 100000000000000000000000000000000000000000000000000000000)

/-- Linear factor multiplying the square in the scalar certificate. -/
noncomputable def scalarSquareLinearSixtyEight : ℝ := (55634796877343790769727856012223949657348106569168539852841441023738811817494259469222389738980331747888311749 / 6250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)

/-- Remaining nonnegative linear coefficient in the scalar certificate. -/
noncomputable def scalarLinearCoeffSixtyEight : ℝ := (9736511415806576552604984860266978922168197678707886726137599537085048729925996775612118689762151569736239129613 / 1250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)

/-- Remaining positive constant in the scalar certificate. -/
noncomputable def scalarConstantSixtyEight : ℝ := (289159713279988531045251488761478024108389566017816953094813173615409602419579962022421247164915915276914581664391170823276761235114370708323685898117561443318066855891 / 62500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)

/-- Exact square-plus-nonnegative-linear certificate for the `n = 67` scalar
envelope.  Every coefficient on the right is nonnegative on `X ≥ 0`. -/
lemma normalized_sixtyeight_le_sixtyeightPosCap {X : ℝ} (hX : 0 ≤ X) :
    134 / (67 + X ^ 2) - 1 / (1 + X) ≤ SixtyEightPosCap := by
  have hXden : 0 < 1 + X := by linarith
  have hXsqden : 0 < 67 + X ^ 2 := by positivity
  have hden : 0 < (67 + X ^ 2) * (1 + X) := mul_pos hXsqden hXden
  have hg : 134 / (67 + X ^ 2) - 1 / (1 + X) =
      (-X ^ 2 + 134 * X + 67) / ((67 + X ^ 2) * (1 + X)) := by
    field_simp [hXden.ne', hXsqden.ne']
    ring
  rw [hg, div_le_iff₀ hden]
  have hfac : 0 ≤ SixtyEightPosCap * X + scalarSquareLinearSixtyEight := by
    have hmul : 0 ≤ SixtyEightPosCap * X :=
      mul_nonneg (by norm_num [SixtyEightPosCap]) hX
    have hq : 0 ≤ scalarSquareLinearSixtyEight := by
      norm_num [scalarSquareLinearSixtyEight]
    linarith
  have hprod : 0 ≤ (SixtyEightPosCap * X + scalarSquareLinearSixtyEight) *
      (X - scalarCenterSixtyEight) ^ 2 := mul_nonneg hfac (sq_nonneg _)
  have hlin : 0 ≤ scalarLinearCoeffSixtyEight * X :=
    mul_nonneg (by norm_num [scalarLinearCoeffSixtyEight]) hX
  have hconst : 0 ≤ scalarConstantSixtyEight := by
    norm_num [scalarConstantSixtyEight]
  have hid : SixtyEightPosCap * ((67 + X ^ 2) * (1 + X)) -
      (-X ^ 2 + 134 * X + 67) =
      (SixtyEightPosCap * X + scalarSquareLinearSixtyEight) *
          (X - scalarCenterSixtyEight) ^ 2 +
        scalarLinearCoeffSixtyEight * X + scalarConstantSixtyEight := by
    simp only [SixtyEightPosCap, scalarSquareLinearSixtyEight, scalarCenterSixtyEight,
      scalarLinearCoeffSixtyEight, scalarConstantSixtyEight]
    ring_nf
  have hP : 0 ≤ SixtyEightPosCap * ((67 + X ^ 2) * (1 + X)) -
      (-X ^ 2 + 134 * X + 67) := by
    rw [hid]
    exact add_nonneg (add_nonneg hprod hlin) hconst
  linarith

/-- Cauchy reduction for the sixty-eight-entry scalar envelope. -/
lemma normalized_sixtyeight_le_sixtyeightPosCap_of_sq_sum_le {X Y : ℝ}
    (hX : 0 ≤ X) (hXY : X ^ 2 ≤ 67 * Y) :
    2 / (1 + Y) - 1 / (1 + X) ≤ SixtyEightPosCap := by
  have hY : 0 ≤ Y := by nlinarith [sq_nonneg X]
  have hYden : 0 < 1 + Y := by linarith
  have hXsqden : 0 < 67 + X ^ 2 := by positivity
  have hcompare : 2 / (1 + Y) ≤ 134 / (67 + X ^ 2) := by
    apply (div_le_div_iff₀ hYden hXsqden).2
    nlinarith
  exact (sub_le_sub_right hcompare (1 / (1 + X))).trans
    (normalized_sixtyeight_le_sixtyeightPosCap hX)

/-- Sixty-eight-entry exponent-two absolute-coefficient cap. -/
lemma sum_abs_menuCoeff_two_le_sixtyeightCap {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 68) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) :
    (∑ a ∈ t, |SafeAgents.Rough.menuCoeff t 2 q a|) ≤ SixtyEightCap := by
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
    (A := A) (t := t) 68 (by norm_num) ht hcard hp hpsum
    (c := SixtyEightPosCap)
    (fun hX hXY => normalized_sixtyeight_le_sixtyeightPosCap_of_sq_sum_le hX hXY)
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
        2 * SixtyEightPosCap - 1 := hbound
    _ = SixtyEightCap := by norm_num [SixtyEightPosCap, SixtyEightCap]

/-- The sixty-eight-entry cap packaged as a finite menu-mean bound. -/
lemma menuMeanBound_fin_sixtyeight_two_sixtyeightCap :
    MenuMeanBound (Fin 68) 68 2 SixtyEightCap := by
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_two_le_sixtyeightCap ht hcard hq

/-- The sixty-eight-entry cap uniformly over all action types. -/
lemma universalMenuBound_sixtyeight_two_sixtyeightCap :
    UniversalMenuBound 68 2 SixtyEightCap := by
  classical
  intro Ar
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_two_le_sixtyeightCap ht hcard hq

/-- Upper bound for the sharp sixty-eight-entry exponent-two constant. -/
lemma sharpMenuConstant_sixtyeight_two_le_sixtyeightCap :
    sharpMenuConstant 68 2 ≤ SixtyEightCap :=
  sharpMenuConstant_le_of_bound (by norm_num) universalMenuBound_sixtyeight_two_sixtyeightCap


/-! ## A matching symmetric sixty-eight-entry witness -/

/-- The symmetric sixty-eight-entry menu `(1, r, ..., r)`. -/
noncomputable def SixtyEightQOfTwo (r : ℝ) : Fin 68 → ℝ :=
  fun i => if i = 0 then 1 else r

lemma SixtyEightQOfTwo_pos {r : ℝ} (hr : 0 < r) : ∀ i, 0 < SixtyEightQOfTwo r i := by
  intro i
  by_cases h : i = 0
  · simp [SixtyEightQOfTwo, h]
  · simp [SixtyEightQOfTwo, h, hr]

lemma sum_univ_sixtyeight_rpow_neg_two (r : ℝ) :
    (∑ b : Fin 68, (SixtyEightQOfTwo r b) ^ (-2 : ℝ)) =
      1 + 67 * r ^ (-2 : ℝ) := by
  rw [Fin.sum_univ_succ]
  simp [SixtyEightQOfTwo, Finset.sum_const, nsmul_eq_mul]

lemma sum_univ_sixtyeight_rpow_neg_one (r : ℝ) :
    (∑ b : Fin 68, (SixtyEightQOfTwo r b) ^ (-1 : ℝ)) =
      1 + 67 * r ^ (-1 : ℝ) := by
  rw [Fin.sum_univ_succ]
  simp [SixtyEightQOfTwo, Finset.sum_const, nsmul_eq_mul]

noncomputable def symDenSixtyEight (r : ℝ) : ℝ := (r ^ 2 + 67) * (r + 67)
noncomputable def symZeroSixtyEight (r : ℝ) : ℝ :=
  (r ^ 3 + 134 * r ^ 2 - 67 * r) / symDenSixtyEight r
noncomputable def symOtherSixtyEight (r : ℝ) : ℝ :=
  (-r ^ 2 + 2 * r + 67) / symDenSixtyEight r
noncomputable def symValueSixtyEight (r : ℝ) : ℝ :=
  (r ^ 3 + 201 * r ^ 2 - 201 * r - 4489) / symDenSixtyEight r

lemma symDenSixtyEight_pos {r : ℝ} (hr : 0 < r) : 0 < symDenSixtyEight r := by
  unfold symDenSixtyEight
  positivity

lemma menuCoeff_SixtyEightQOfTwo_zero {r : ℝ} (hr : 0 < r) :
    menuCoeff (Finset.univ : Finset (Fin 68)) 2 (SixtyEightQOfTwo r) 0 =
      symZeroSixtyEight r := by
  unfold menuCoeff menuDenWeight menuNumWeight symZeroSixtyEight symDenSixtyEight
  have h12 : (1 - 2 : ℝ) = -1 := by norm_num
  have h21 : (2 - 1 : ℝ) = 1 := by norm_num
  simp only [h21, h12]
  rw [sum_univ_sixtyeight_rpow_neg_two, sum_univ_sixtyeight_rpow_neg_one]
  simp [SixtyEightQOfTwo]
  rw [Real.rpow_neg_one]
  field_simp [hr.ne']
  ring

lemma menuCoeff_SixtyEightQOfTwo_succ {r : ℝ} (hr : 0 < r) (j : Fin 67) :
    menuCoeff (Finset.univ : Finset (Fin 68)) 2 (SixtyEightQOfTwo r) j.succ =
      symOtherSixtyEight r := by
  unfold menuCoeff menuDenWeight menuNumWeight symOtherSixtyEight symDenSixtyEight
  have h12 : (1 - 2 : ℝ) = -1 := by norm_num
  have h21 : (2 - 1 : ℝ) = 1 := by norm_num
  simp only [h21, h12]
  rw [sum_univ_sixtyeight_rpow_neg_two, sum_univ_sixtyeight_rpow_neg_one]
  simp [SixtyEightQOfTwo, Fin.succ_ne_zero]
  rw [Real.rpow_neg_one]
  field_simp [hr.ne']
  ring

/-- In the one-positive/67-negative sign regime, the absolute sum is
`symValueSixtyEight`. -/
lemma coeffSum_SixtyEightQOfTwo_of_ten_le {r : ℝ} (hr : 10 ≤ r) :
    (∑ a : Fin 68, |menuCoeff (Finset.univ : Finset (Fin 68)) 2
      (SixtyEightQOfTwo r) a|) = symValueSixtyEight r := by
  have hr0 : 0 < r := by linarith
  have hD := symDenSixtyEight_pos hr0
  have hzeroNum : 0 ≤ r ^ 3 + 134 * r ^ 2 - 67 * r := by
    have hfac : 0 ≤ r * (r ^ 2 + 134 * r - 67) := by
      apply mul_nonneg hr0.le
      nlinarith [sq_nonneg r, hr]
    nlinarith [hfac]
  have hotherNum : -r ^ 2 + 2 * r + 67 ≤ 0 := by
    have hnon : 0 ≤ (r - 10) * (r + 8) :=
      mul_nonneg (by linarith) (by linarith)
    nlinarith [hnon]
  have hzero : 0 ≤ symZeroSixtyEight r := div_nonneg hzeroNum hD.le
  have hother : symOtherSixtyEight r ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg hotherNum hD.le
  rw [Fin.sum_univ_succ]
  have h0 : |menuCoeff (Finset.univ : Finset (Fin 68)) 2
      (SixtyEightQOfTwo r) 0| = symZeroSixtyEight r := by
    rw [menuCoeff_SixtyEightQOfTwo_zero hr0]
    exact abs_of_nonneg hzero
  have hsucc : ∀ j : Fin 67,
      |menuCoeff (Finset.univ : Finset (Fin 68)) 2 (SixtyEightQOfTwo r) j.succ| =
        -symOtherSixtyEight r := by
    intro j
    rw [menuCoeff_SixtyEightQOfTwo_succ hr0 j]
    exact abs_of_nonpos hother
  rw [h0, Finset.sum_congr rfl (fun j _ => hsucc j)]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  unfold symValueSixtyEight symZeroSixtyEight symOtherSixtyEight
  field_simp [hD.ne']
  ring

/-- Every point in the symmetric sign regime lower-bounds every sharp
constant with budget at least 68. -/
theorem SixtyEightQOfTwo_le_sharpMenuConstant {K : ℕ} (hK : 68 ≤ K)
    {r : ℝ} (hr : 10 ≤ r) :
    symValueSixtyEight r ≤ sharpMenuConstant K 2 := by
  apply le_sharpMenuConstant_of_lowerBound (by norm_num : (1 : ℝ) ≤ 2)
  intro d hd
  have h68 : MenuMeanBound (Fin 68) 68 2 d :=
    SafeAgents.Rough.MenuNormalize.menuMeanBound_of_embedding (Fin.castLEEmb hK)
      (SafeAgents.Rough.MenuNormalize.menuMeanBound_mono_budget hK (hd (Fin K)))
  have hle := SafeAgents.Rough.Cap3.Bridge.coeffSum_le_of_menuMeanBound
    (t := (Finset.univ : Finset (Fin 68))) (by exact ⟨0, by simp⟩) (by simp)
    (q := SixtyEightQOfTwo r) (fun a _ => SixtyEightQOfTwo_pos (by linarith) a) h68
  rwa [coeffSum_SixtyEightQOfTwo_of_ten_le hr] at hle

/-- The rational symmetric ratio `67 / scalarCenterSixtyEight`. -/
noncomputable def witnessRSixtyEight : ℝ := (6700000000000000000000000000000000000000000000000000000000 / 204218311629378470288737119776625731616942509663258193379)

/-- Exact absolute-coefficient-sum value at `witnessRSixtyEight`. -/
noncomputable def witnessValueSixtyEight : ℝ := (456450321785015052135679415252130045650272724565539663101081970228615349703108782612058269598971488734535518720326423450508372124537143600626186736799598744156824530421061 / 216513729620768460686060783207113882719591079250518524391234279704819214584127687991739750518227245884189489392145376549491627875462856399373813263200401255843175469578939)

lemma witnessRSixtyEight_eq_67_div_scalarCenterSixtyEight :
    witnessRSixtyEight = 67 / scalarCenterSixtyEight := by
  norm_num [witnessRSixtyEight, scalarCenterSixtyEight]

lemma witnessRSixtyEight_ten_le : 10 ≤ witnessRSixtyEight := by
  norm_num [witnessRSixtyEight]

lemma symValueSixtyEight_witnessRSixtyEight :
    symValueSixtyEight witnessRSixtyEight = witnessValueSixtyEight := by
  norm_num [symValueSixtyEight, symDenSixtyEight, witnessRSixtyEight,
    witnessValueSixtyEight]

lemma coeffSum_witnessRSixtyEight :
    (∑ a : Fin 68, |menuCoeff (Finset.univ : Finset (Fin 68)) 2
      (SixtyEightQOfTwo witnessRSixtyEight) a|) = witnessValueSixtyEight := by
  rw [coeffSum_SixtyEightQOfTwo_of_ten_le witnessRSixtyEight_ten_le]
  exact symValueSixtyEight_witnessRSixtyEight

theorem witnessValueSixtyEight_le_sharpMenuConstant {K : ℕ} (hK : 68 ≤ K) :
    witnessValueSixtyEight ≤ sharpMenuConstant K 2 := by
  have h := SixtyEightQOfTwo_le_sharpMenuConstant hK
    (r := witnessRSixtyEight) witnessRSixtyEight_ten_le
  rwa [symValueSixtyEight_witnessRSixtyEight] at h

/-- Rational bracket for the sixty-eight-entry sharp constant. -/
theorem sharpMenuConstant_sixtyeight_two_bracket :
    witnessValueSixtyEight ≤ sharpMenuConstant 68 2 ∧
      sharpMenuConstant 68 2 ≤ SixtyEightCap :=
  ⟨witnessValueSixtyEight_le_sharpMenuConstant (by norm_num),
    sharpMenuConstant_sixtyeight_two_le_sixtyeightCap⟩

lemma sixtyeight_two_bracket_width_lt_1e50 :
    0 < SixtyEightCap - witnessValueSixtyEight ∧
      SixtyEightCap - witnessValueSixtyEight < 1 / 10 ^ 50 := by
  constructor <;> norm_num [SixtyEightCap, witnessValueSixtyEight]

end SafeAgents.Rough.Cap4.SixtyEightTwoMergeM10
