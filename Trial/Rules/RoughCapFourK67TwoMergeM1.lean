import Trial.Rules.RoughCapFourK66TwoMergeM1

/-!
# Sixty-seven-entry exponent-two cap by merging negative coefficients

For at most sixty-seven entries there are at most sixty-six negative
coefficients.  Cauchy--Schwarz and the general normalized merge reduce the
absolute coefficient sum to `132 / (66 + X²) - 1 / (1 + X)`.  The exact
square-plus-nonnegative-linear certificate below bounds this scalar envelope.
A rational symmetric witness gives a bracket of width below `10⁻⁵⁰`.

All constants are exact rational numbers; the certificate itself needs no
numerical approximation.  The maximizing critical point is a root of
`X⁴ - 264X³ - 396X² - 264X + 4356 = 0`; `scalarCenterSixtySeven` is a
truncation of its positive root near `2`, and the cap is rounded upward.
-/

namespace SafeAgents.Rough.Cap4.SixtySevenTwoMergeM1

open scoped Real
open Finset Set
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.FiniteMenuCap
open SafeAgents.Rough.Cap3.SharpBudget
open SafeAgents.Rough.Cap3.Bridge

variable {A : Type} [DecidableEq A]

/-! ## Exponent-two upper bound for `K = 67` -/

/-- Positive scalar cap for the sixty-seven-entry envelope. -/
noncomputable def SixtySevenPosCap : ℝ := (1552430023351916032020821825593901235660806338084366679 / 1000000000000000000000000000000000000000000000000000000)

/-- Absolute-coefficient cap for sixty-seven entries at exponent two. -/
noncomputable def SixtySevenCap : ℝ := (1052430023351916032020821825593901235660806338084366679 / 500000000000000000000000000000000000000000000000000000)

/-- Center of the square in the exact scalar certificate. -/
noncomputable def scalarCenterSixtySeven : ℝ := (101467776360480402494221110218457782931246079293074398351 / 50000000000000000000000000000000000000000000000000000000)

/-- Linear factor multiplying the square in the scalar certificate. -/
noncomputable def scalarSquareLinearSixtySeven : ℝ := (221332373008565485570429890345681575527625734309619887446046545803450967954729497784667102462604903326796946329 / 25000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)

/-- Remaining nonnegative linear coefficient in the scalar certificate. -/
noncomputable def scalarLinearCoeffSixtySeven : ℝ := (95077635686947587266504713458810958126302006037858342707402489496444148991633138017131490084334682116947139310437 / 2500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)

/-- Remaining positive constant in the scalar certificate. -/
noncomputable def scalarConstantSixtySeven : ℝ := (1339547843382649230994522630028799132890783630165769663084622026896411491088348603179619631303536340878142470553003397493844872101615325828657128202552699733365070036871 / 62500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)

/-- Exact square-plus-nonnegative-linear certificate for the `n = 66` scalar
envelope.  Every coefficient on the right is nonnegative on `X ≥ 0`. -/
lemma normalized_sixtyseven_le_sixtysevenPosCap {X : ℝ} (hX : 0 ≤ X) :
    132 / (66 + X ^ 2) - 1 / (1 + X) ≤ SixtySevenPosCap := by
  have hXden : 0 < 1 + X := by linarith
  have hXsqden : 0 < 66 + X ^ 2 := by positivity
  have hden : 0 < (66 + X ^ 2) * (1 + X) := mul_pos hXsqden hXden
  have hg : 132 / (66 + X ^ 2) - 1 / (1 + X) =
      (-X ^ 2 + 132 * X + 66) / ((66 + X ^ 2) * (1 + X)) := by
    field_simp [hXden.ne', hXsqden.ne']
    ring
  rw [hg, div_le_iff₀ hden]
  have hfac : 0 ≤ SixtySevenPosCap * X + scalarSquareLinearSixtySeven := by
    have hmul : 0 ≤ SixtySevenPosCap * X :=
      mul_nonneg (by norm_num [SixtySevenPosCap]) hX
    have hq : 0 ≤ scalarSquareLinearSixtySeven := by
      norm_num [scalarSquareLinearSixtySeven]
    linarith
  have hprod : 0 ≤ (SixtySevenPosCap * X + scalarSquareLinearSixtySeven) *
      (X - scalarCenterSixtySeven) ^ 2 := mul_nonneg hfac (sq_nonneg _)
  have hlin : 0 ≤ scalarLinearCoeffSixtySeven * X :=
    mul_nonneg (by norm_num [scalarLinearCoeffSixtySeven]) hX
  have hconst : 0 ≤ scalarConstantSixtySeven := by
    norm_num [scalarConstantSixtySeven]
  have hid : SixtySevenPosCap * ((66 + X ^ 2) * (1 + X)) -
      (-X ^ 2 + 132 * X + 66) =
      (SixtySevenPosCap * X + scalarSquareLinearSixtySeven) *
          (X - scalarCenterSixtySeven) ^ 2 +
        scalarLinearCoeffSixtySeven * X + scalarConstantSixtySeven := by
    simp only [SixtySevenPosCap, scalarSquareLinearSixtySeven, scalarCenterSixtySeven,
      scalarLinearCoeffSixtySeven, scalarConstantSixtySeven]
    ring_nf
  have hP : 0 ≤ SixtySevenPosCap * ((66 + X ^ 2) * (1 + X)) -
      (-X ^ 2 + 132 * X + 66) := by
    rw [hid]
    exact add_nonneg (add_nonneg hprod hlin) hconst
  linarith

/-- Cauchy reduction for the sixty-seven-entry scalar envelope. -/
lemma normalized_sixtyseven_le_sixtysevenPosCap_of_sq_sum_le {X Y : ℝ}
    (hX : 0 ≤ X) (hXY : X ^ 2 ≤ 66 * Y) :
    2 / (1 + Y) - 1 / (1 + X) ≤ SixtySevenPosCap := by
  have hY : 0 ≤ Y := by nlinarith [sq_nonneg X]
  have hYden : 0 < 1 + Y := by linarith
  have hXsqden : 0 < 66 + X ^ 2 := by positivity
  have hcompare : 2 / (1 + Y) ≤ 132 / (66 + X ^ 2) := by
    apply (div_le_div_iff₀ hYden hXsqden).2
    nlinarith
  exact (sub_le_sub_right hcompare (1 / (1 + X))).trans
    (normalized_sixtyseven_le_sixtysevenPosCap hX)

/-- Sixty-seven-entry exponent-two absolute-coefficient cap. -/
lemma sum_abs_menuCoeff_two_le_sixtysevenCap {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 67) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) :
    (∑ a ∈ t, |SafeAgents.Rough.menuCoeff t 2 q a|) ≤ SixtySevenCap := by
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
    (A := A) (t := t) 67 (by norm_num) ht hcard hp hpsum
    (c := SixtySevenPosCap)
    (fun hX hXY => normalized_sixtyseven_le_sixtysevenPosCap_of_sq_sum_le hX hXY)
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
        2 * SixtySevenPosCap - 1 := hbound
    _ = SixtySevenCap := by norm_num [SixtySevenPosCap, SixtySevenCap]

/-- The sixty-seven-entry cap packaged as a finite menu-mean bound. -/
lemma menuMeanBound_fin_sixtyseven_two_sixtysevenCap :
    MenuMeanBound (Fin 67) 67 2 SixtySevenCap := by
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_two_le_sixtysevenCap ht hcard hq

/-- The sixty-seven-entry cap uniformly over all action types. -/
lemma universalMenuBound_sixtyseven_two_sixtysevenCap :
    UniversalMenuBound 67 2 SixtySevenCap := by
  classical
  intro Ar
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_two_le_sixtysevenCap ht hcard hq

/-- Upper bound for the sharp sixty-seven-entry exponent-two constant. -/
lemma sharpMenuConstant_sixtyseven_two_le_sixtysevenCap :
    sharpMenuConstant 67 2 ≤ SixtySevenCap :=
  sharpMenuConstant_le_of_bound (by norm_num) universalMenuBound_sixtyseven_two_sixtysevenCap


/-! ## A matching symmetric sixty-seven-entry witness -/

/-- The symmetric sixty-seven-entry menu `(1, r, ..., r)`. -/
noncomputable def SixtySevenQOfTwo (r : ℝ) : Fin 67 → ℝ :=
  fun i => if i = 0 then 1 else r

lemma SixtySevenQOfTwo_pos {r : ℝ} (hr : 0 < r) : ∀ i, 0 < SixtySevenQOfTwo r i := by
  intro i
  by_cases h : i = 0
  · simp [SixtySevenQOfTwo, h]
  · simp [SixtySevenQOfTwo, h, hr]

lemma sum_univ_sixtyseven_rpow_neg_two (r : ℝ) :
    (∑ b : Fin 67, (SixtySevenQOfTwo r b) ^ (-2 : ℝ)) =
      1 + 66 * r ^ (-2 : ℝ) := by
  rw [Fin.sum_univ_succ]
  simp [SixtySevenQOfTwo, Finset.sum_const, nsmul_eq_mul]

lemma sum_univ_sixtyseven_rpow_neg_one (r : ℝ) :
    (∑ b : Fin 67, (SixtySevenQOfTwo r b) ^ (-1 : ℝ)) =
      1 + 66 * r ^ (-1 : ℝ) := by
  rw [Fin.sum_univ_succ]
  simp [SixtySevenQOfTwo, Finset.sum_const, nsmul_eq_mul]

noncomputable def symDenSixtySeven (r : ℝ) : ℝ := (r ^ 2 + 66) * (r + 66)
noncomputable def symZeroSixtySeven (r : ℝ) : ℝ :=
  (r ^ 3 + 132 * r ^ 2 - 66 * r) / symDenSixtySeven r
noncomputable def symOtherSixtySeven (r : ℝ) : ℝ :=
  (-r ^ 2 + 2 * r + 66) / symDenSixtySeven r
noncomputable def symValueSixtySeven (r : ℝ) : ℝ :=
  (r ^ 3 + 198 * r ^ 2 - 198 * r - 4356) / symDenSixtySeven r

lemma symDenSixtySeven_pos {r : ℝ} (hr : 0 < r) : 0 < symDenSixtySeven r := by
  unfold symDenSixtySeven
  positivity

lemma menuCoeff_SixtySevenQOfTwo_zero {r : ℝ} (hr : 0 < r) :
    menuCoeff (Finset.univ : Finset (Fin 67)) 2 (SixtySevenQOfTwo r) 0 =
      symZeroSixtySeven r := by
  unfold menuCoeff menuDenWeight menuNumWeight symZeroSixtySeven symDenSixtySeven
  have h12 : (1 - 2 : ℝ) = -1 := by norm_num
  have h21 : (2 - 1 : ℝ) = 1 := by norm_num
  simp only [h21, h12]
  rw [sum_univ_sixtyseven_rpow_neg_two, sum_univ_sixtyseven_rpow_neg_one]
  simp [SixtySevenQOfTwo]
  rw [Real.rpow_neg_one]
  field_simp [hr.ne']
  ring

lemma menuCoeff_SixtySevenQOfTwo_succ {r : ℝ} (hr : 0 < r) (j : Fin 66) :
    menuCoeff (Finset.univ : Finset (Fin 67)) 2 (SixtySevenQOfTwo r) j.succ =
      symOtherSixtySeven r := by
  unfold menuCoeff menuDenWeight menuNumWeight symOtherSixtySeven symDenSixtySeven
  have h12 : (1 - 2 : ℝ) = -1 := by norm_num
  have h21 : (2 - 1 : ℝ) = 1 := by norm_num
  simp only [h21, h12]
  rw [sum_univ_sixtyseven_rpow_neg_two, sum_univ_sixtyseven_rpow_neg_one]
  simp [SixtySevenQOfTwo, Fin.succ_ne_zero]
  rw [Real.rpow_neg_one]
  field_simp [hr.ne']
  ring

/-- In the one-positive/66-negative sign regime, the absolute sum is
`symValueSixtySeven`. -/
lemma coeffSum_SixtySevenQOfTwo_of_ten_le {r : ℝ} (hr : 10 ≤ r) :
    (∑ a : Fin 67, |menuCoeff (Finset.univ : Finset (Fin 67)) 2
      (SixtySevenQOfTwo r) a|) = symValueSixtySeven r := by
  have hr0 : 0 < r := by linarith
  have hD := symDenSixtySeven_pos hr0
  have hzeroNum : 0 ≤ r ^ 3 + 132 * r ^ 2 - 66 * r := by
    have hfac : 0 ≤ r * (r ^ 2 + 132 * r - 66) := by
      apply mul_nonneg hr0.le
      nlinarith [sq_nonneg r, hr]
    nlinarith [hfac]
  have hotherNum : -r ^ 2 + 2 * r + 66 ≤ 0 := by
    have hnon : 0 ≤ (r - 10) * (r + 8) :=
      mul_nonneg (by linarith) (by linarith)
    nlinarith [hnon]
  have hzero : 0 ≤ symZeroSixtySeven r := div_nonneg hzeroNum hD.le
  have hother : symOtherSixtySeven r ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg hotherNum hD.le
  rw [Fin.sum_univ_succ]
  have h0 : |menuCoeff (Finset.univ : Finset (Fin 67)) 2
      (SixtySevenQOfTwo r) 0| = symZeroSixtySeven r := by
    rw [menuCoeff_SixtySevenQOfTwo_zero hr0]
    exact abs_of_nonneg hzero
  have hsucc : ∀ j : Fin 66,
      |menuCoeff (Finset.univ : Finset (Fin 67)) 2 (SixtySevenQOfTwo r) j.succ| =
        -symOtherSixtySeven r := by
    intro j
    rw [menuCoeff_SixtySevenQOfTwo_succ hr0 j]
    exact abs_of_nonpos hother
  rw [h0, Finset.sum_congr rfl (fun j _ => hsucc j)]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  unfold symValueSixtySeven symZeroSixtySeven symOtherSixtySeven
  field_simp [hD.ne']
  ring

/-- Every point in the symmetric sign regime lower-bounds every sharp
constant with budget at least 67. -/
theorem SixtySevenQOfTwo_le_sharpMenuConstant {K : ℕ} (hK : 67 ≤ K)
    {r : ℝ} (hr : 10 ≤ r) :
    symValueSixtySeven r ≤ sharpMenuConstant K 2 := by
  apply le_sharpMenuConstant_of_lowerBound (by norm_num : (1 : ℝ) ≤ 2)
  intro d hd
  have h67 : MenuMeanBound (Fin 67) 67 2 d :=
    SafeAgents.Rough.MenuNormalize.menuMeanBound_of_embedding (Fin.castLEEmb hK)
      (SafeAgents.Rough.MenuNormalize.menuMeanBound_mono_budget hK (hd (Fin K)))
  have hle := SafeAgents.Rough.Cap3.Bridge.coeffSum_le_of_menuMeanBound
    (t := (Finset.univ : Finset (Fin 67))) (by exact ⟨0, by simp⟩) (by simp)
    (q := SixtySevenQOfTwo r) (fun a _ => SixtySevenQOfTwo_pos (by linarith) a) h67
  rwa [coeffSum_SixtySevenQOfTwo_of_ten_le hr] at hle

/-- The rational symmetric ratio `66 / scalarCenterSixtySeven`. -/
noncomputable def witnessRSixtySeven : ℝ := (3300000000000000000000000000000000000000000000000000000000 / 101467776360480402494221110218457782931246079293074398351)

/-- Exact absolute-coefficient-sum value at `witnessRSixtySeven`. -/
noncomputable def witnessValueSixtySeven : ℝ := (55887510089329395134561408913801580618414852765139334765762969729220535621925608460892741908620243113502756558476436990403524112837974365624882367632205104804319820762449 / 26551651344633623952095217990917433717310054992598821261899677318286348982117555392286173622459933443817180289603463009596475887162025634375117632367794895195680179237551)

lemma witnessRSixtySeven_eq_66_div_scalarCenterSixtySeven :
    witnessRSixtySeven = 66 / scalarCenterSixtySeven := by
  norm_num [witnessRSixtySeven, scalarCenterSixtySeven]

lemma witnessRSixtySeven_ten_le : 10 ≤ witnessRSixtySeven := by
  norm_num [witnessRSixtySeven]

lemma symValueSixtySeven_witnessRSixtySeven :
    symValueSixtySeven witnessRSixtySeven = witnessValueSixtySeven := by
  norm_num [symValueSixtySeven, symDenSixtySeven, witnessRSixtySeven,
    witnessValueSixtySeven]

lemma coeffSum_witnessRSixtySeven :
    (∑ a : Fin 67, |menuCoeff (Finset.univ : Finset (Fin 67)) 2
      (SixtySevenQOfTwo witnessRSixtySeven) a|) = witnessValueSixtySeven := by
  rw [coeffSum_SixtySevenQOfTwo_of_ten_le witnessRSixtySeven_ten_le]
  exact symValueSixtySeven_witnessRSixtySeven

theorem witnessValueSixtySeven_le_sharpMenuConstant {K : ℕ} (hK : 67 ≤ K) :
    witnessValueSixtySeven ≤ sharpMenuConstant K 2 := by
  have h := SixtySevenQOfTwo_le_sharpMenuConstant hK
    (r := witnessRSixtySeven) witnessRSixtySeven_ten_le
  rwa [symValueSixtySeven_witnessRSixtySeven] at h

/-- Rational bracket for the sixty-seven-entry sharp constant. -/
theorem sharpMenuConstant_sixtyseven_two_bracket :
    witnessValueSixtySeven ≤ sharpMenuConstant 67 2 ∧
      sharpMenuConstant 67 2 ≤ SixtySevenCap :=
  ⟨witnessValueSixtySeven_le_sharpMenuConstant (by norm_num),
    sharpMenuConstant_sixtyseven_two_le_sixtysevenCap⟩

lemma sixtyseven_two_bracket_width_lt_1e50 :
    0 < SixtySevenCap - witnessValueSixtySeven ∧
      SixtySevenCap - witnessValueSixtySeven < 1 / 10 ^ 50 := by
  constructor <;> norm_num [SixtySevenCap, witnessValueSixtySeven]

end SafeAgents.Rough.Cap4.SixtySevenTwoMergeM1
