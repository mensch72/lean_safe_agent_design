import Trial.Rules.RoughCapFourK68TwoMergeM10

/-!
# Sixty-nine-entry exponent-two cap by merging negative coefficients

For at most sixty-nine entries there are at most sixty-eight negative
coefficients.  Cauchy--Schwarz and the general normalized merge reduce the
absolute coefficient sum to `136 / (68 + X²) - 1 / (1 + X)`.  The exact
square-plus-nonnegative-linear certificate below bounds this scalar envelope.
A rational symmetric witness gives a bracket of width below `10⁻⁵⁰`.

All constants are exact rational numbers; the certificate itself needs no
numerical approximation.  The maximizing critical point is a root of
`X⁴ - 272X³ - 408X² - 272X + 4624 = 0`; `scalarCenterSixtyNine` is a
truncation of its positive root near `2`, and the cap is rounded upward.
-/

namespace SafeAgents.Rough.Cap4.SixtyNineTwoMergeM10

open scoped Real
open Finset Set
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.FiniteMenuCap
open SafeAgents.Rough.Cap3.SharpBudget
open SafeAgents.Rough.Cap3.Bridge

variable {A : Type} [DecidableEq A]

/-! ## Exponent-two upper bound for `K = 69` -/

/-- Positive scalar cap for the sixty-nine-entry envelope. -/
noncomputable def SixtyNinePosCap : ℝ := (1555723750701560436530516882191766299024273482224785333 / 1000000000000000000000000000000000000000000000000000000)

/-- Absolute-coefficient cap for sixty-nine entries at exponent two. -/
noncomputable def SixtyNineCap : ℝ := (1055723750701560436530516882191766299024273482224785333 / 500000000000000000000000000000000000000000000000000000)

/-- Center of the square in the exact scalar certificate. -/
noncomputable def scalarCenterSixtyNine : ℝ := (102744194742532578738024719943789669868000935022982961813 / 50000000000000000000000000000000000000000000000000000000)

/-- Linear factor multiplying the square in the scalar certificate. -/
noncomputable def scalarSquareLinearSixtyNine : ℝ := (223734677775203340919300600500211414623979292137774170535700056836681733544178114888439542820327130590461488729 / 25000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)

/-- Remaining nonnegative linear coefficient in the scalar certificate. -/
noncomputable def scalarLinearCoeffSixtyNine : ℝ := (25785247634359665169875904090679496279867668583454354820757401014165772005603402845929715285377206457517210717031 / 2500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)

/-- Remaining positive constant in the scalar certificate. -/
noncomputable def scalarConstantSixtyNine : ℝ := (387824934308612273907532312846686706691911433010189474359393847597832512877754006278054639113057293552487088491150322710040907558170548194098810990778838438400726087599 / 62500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)

/-- Exact square-plus-nonnegative-linear certificate for the `n = 68` scalar
envelope.  Every coefficient on the right is nonnegative on `X ≥ 0`. -/
lemma normalized_sixtynine_le_sixtyninePosCap {X : ℝ} (hX : 0 ≤ X) :
    136 / (68 + X ^ 2) - 1 / (1 + X) ≤ SixtyNinePosCap := by
  have hXden : 0 < 1 + X := by linarith
  have hXsqden : 0 < 68 + X ^ 2 := by positivity
  have hden : 0 < (68 + X ^ 2) * (1 + X) := mul_pos hXsqden hXden
  have hg : 136 / (68 + X ^ 2) - 1 / (1 + X) =
      (-X ^ 2 + 136 * X + 68) / ((68 + X ^ 2) * (1 + X)) := by
    field_simp [hXden.ne', hXsqden.ne']
    ring
  rw [hg, div_le_iff₀ hden]
  have hfac : 0 ≤ SixtyNinePosCap * X + scalarSquareLinearSixtyNine := by
    have hmul : 0 ≤ SixtyNinePosCap * X :=
      mul_nonneg (by norm_num [SixtyNinePosCap]) hX
    have hq : 0 ≤ scalarSquareLinearSixtyNine := by
      norm_num [scalarSquareLinearSixtyNine]
    linarith
  have hprod : 0 ≤ (SixtyNinePosCap * X + scalarSquareLinearSixtyNine) *
      (X - scalarCenterSixtyNine) ^ 2 := mul_nonneg hfac (sq_nonneg _)
  have hlin : 0 ≤ scalarLinearCoeffSixtyNine * X :=
    mul_nonneg (by norm_num [scalarLinearCoeffSixtyNine]) hX
  have hconst : 0 ≤ scalarConstantSixtyNine := by
    norm_num [scalarConstantSixtyNine]
  have hid : SixtyNinePosCap * ((68 + X ^ 2) * (1 + X)) -
      (-X ^ 2 + 136 * X + 68) =
      (SixtyNinePosCap * X + scalarSquareLinearSixtyNine) *
          (X - scalarCenterSixtyNine) ^ 2 +
        scalarLinearCoeffSixtyNine * X + scalarConstantSixtyNine := by
    simp only [SixtyNinePosCap, scalarSquareLinearSixtyNine, scalarCenterSixtyNine,
      scalarLinearCoeffSixtyNine, scalarConstantSixtyNine]
    ring_nf
  have hP : 0 ≤ SixtyNinePosCap * ((68 + X ^ 2) * (1 + X)) -
      (-X ^ 2 + 136 * X + 68) := by
    rw [hid]
    exact add_nonneg (add_nonneg hprod hlin) hconst
  linarith

/-- Cauchy reduction for the sixty-nine-entry scalar envelope. -/
lemma normalized_sixtynine_le_sixtyninePosCap_of_sq_sum_le {X Y : ℝ}
    (hX : 0 ≤ X) (hXY : X ^ 2 ≤ 68 * Y) :
    2 / (1 + Y) - 1 / (1 + X) ≤ SixtyNinePosCap := by
  have hY : 0 ≤ Y := by nlinarith [sq_nonneg X]
  have hYden : 0 < 1 + Y := by linarith
  have hXsqden : 0 < 68 + X ^ 2 := by positivity
  have hcompare : 2 / (1 + Y) ≤ 136 / (68 + X ^ 2) := by
    apply (div_le_div_iff₀ hYden hXsqden).2
    nlinarith
  exact (sub_le_sub_right hcompare (1 / (1 + X))).trans
    (normalized_sixtynine_le_sixtyninePosCap hX)

/-- Sixty-nine-entry exponent-two absolute-coefficient cap. -/
lemma sum_abs_menuCoeff_two_le_sixtynineCap {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 69) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) :
    (∑ a ∈ t, |SafeAgents.Rough.menuCoeff t 2 q a|) ≤ SixtyNineCap := by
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
    (A := A) (t := t) 69 (by norm_num) ht hcard hp hpsum
    (c := SixtyNinePosCap)
    (fun hX hXY => normalized_sixtynine_le_sixtyninePosCap_of_sq_sum_le hX hXY)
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
        2 * SixtyNinePosCap - 1 := hbound
    _ = SixtyNineCap := by norm_num [SixtyNinePosCap, SixtyNineCap]

/-- The sixty-nine-entry cap packaged as a finite menu-mean bound. -/
lemma menuMeanBound_fin_sixtynine_two_sixtynineCap :
    MenuMeanBound (Fin 69) 69 2 SixtyNineCap := by
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_two_le_sixtynineCap ht hcard hq

/-- The sixty-nine-entry cap uniformly over all action types. -/
lemma universalMenuBound_sixtynine_two_sixtynineCap :
    UniversalMenuBound 69 2 SixtyNineCap := by
  classical
  intro Ar
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_two_le_sixtynineCap ht hcard hq

/-- Upper bound for the sharp sixty-nine-entry exponent-two constant. -/
lemma sharpMenuConstant_sixtynine_two_le_sixtynineCap :
    sharpMenuConstant 69 2 ≤ SixtyNineCap :=
  sharpMenuConstant_le_of_bound (by norm_num) universalMenuBound_sixtynine_two_sixtynineCap


/-! ## A matching symmetric sixty-nine-entry witness -/

/-- The symmetric sixty-nine-entry menu `(1, r, ..., r)`. -/
noncomputable def SixtyNineQOfTwo (r : ℝ) : Fin 69 → ℝ :=
  fun i => if i = 0 then 1 else r

lemma SixtyNineQOfTwo_pos {r : ℝ} (hr : 0 < r) : ∀ i, 0 < SixtyNineQOfTwo r i := by
  intro i
  by_cases h : i = 0
  · simp [SixtyNineQOfTwo, h]
  · simp [SixtyNineQOfTwo, h, hr]

lemma sum_univ_sixtynine_rpow_neg_two (r : ℝ) :
    (∑ b : Fin 69, (SixtyNineQOfTwo r b) ^ (-2 : ℝ)) =
      1 + 68 * r ^ (-2 : ℝ) := by
  rw [Fin.sum_univ_succ]
  simp [SixtyNineQOfTwo, Finset.sum_const, nsmul_eq_mul]

lemma sum_univ_sixtynine_rpow_neg_one (r : ℝ) :
    (∑ b : Fin 69, (SixtyNineQOfTwo r b) ^ (-1 : ℝ)) =
      1 + 68 * r ^ (-1 : ℝ) := by
  rw [Fin.sum_univ_succ]
  simp [SixtyNineQOfTwo, Finset.sum_const, nsmul_eq_mul]

noncomputable def symDenSixtyNine (r : ℝ) : ℝ := (r ^ 2 + 68) * (r + 68)
noncomputable def symZeroSixtyNine (r : ℝ) : ℝ :=
  (r ^ 3 + 136 * r ^ 2 - 68 * r) / symDenSixtyNine r
noncomputable def symOtherSixtyNine (r : ℝ) : ℝ :=
  (-r ^ 2 + 2 * r + 68) / symDenSixtyNine r
noncomputable def symValueSixtyNine (r : ℝ) : ℝ :=
  (r ^ 3 + 204 * r ^ 2 - 204 * r - 4624) / symDenSixtyNine r

lemma symDenSixtyNine_pos {r : ℝ} (hr : 0 < r) : 0 < symDenSixtyNine r := by
  unfold symDenSixtyNine
  positivity

lemma menuCoeff_SixtyNineQOfTwo_zero {r : ℝ} (hr : 0 < r) :
    menuCoeff (Finset.univ : Finset (Fin 69)) 2 (SixtyNineQOfTwo r) 0 =
      symZeroSixtyNine r := by
  unfold menuCoeff menuDenWeight menuNumWeight symZeroSixtyNine symDenSixtyNine
  have h12 : (1 - 2 : ℝ) = -1 := by norm_num
  have h21 : (2 - 1 : ℝ) = 1 := by norm_num
  simp only [h21, h12]
  rw [sum_univ_sixtynine_rpow_neg_two, sum_univ_sixtynine_rpow_neg_one]
  simp [SixtyNineQOfTwo]
  rw [Real.rpow_neg_one]
  field_simp [hr.ne']
  ring

lemma menuCoeff_SixtyNineQOfTwo_succ {r : ℝ} (hr : 0 < r) (j : Fin 68) :
    menuCoeff (Finset.univ : Finset (Fin 69)) 2 (SixtyNineQOfTwo r) j.succ =
      symOtherSixtyNine r := by
  unfold menuCoeff menuDenWeight menuNumWeight symOtherSixtyNine symDenSixtyNine
  have h12 : (1 - 2 : ℝ) = -1 := by norm_num
  have h21 : (2 - 1 : ℝ) = 1 := by norm_num
  simp only [h21, h12]
  rw [sum_univ_sixtynine_rpow_neg_two, sum_univ_sixtynine_rpow_neg_one]
  simp [SixtyNineQOfTwo, Fin.succ_ne_zero]
  rw [Real.rpow_neg_one]
  field_simp [hr.ne']
  ring

/-- In the one-positive/68-negative sign regime, the absolute sum is
`symValueSixtyNine`. -/
lemma coeffSum_SixtyNineQOfTwo_of_ten_le {r : ℝ} (hr : 10 ≤ r) :
    (∑ a : Fin 69, |menuCoeff (Finset.univ : Finset (Fin 69)) 2
      (SixtyNineQOfTwo r) a|) = symValueSixtyNine r := by
  have hr0 : 0 < r := by linarith
  have hD := symDenSixtyNine_pos hr0
  have hzeroNum : 0 ≤ r ^ 3 + 136 * r ^ 2 - 68 * r := by
    have hfac : 0 ≤ r * (r ^ 2 + 136 * r - 68) := by
      apply mul_nonneg hr0.le
      nlinarith [sq_nonneg r, hr]
    nlinarith [hfac]
  have hotherNum : -r ^ 2 + 2 * r + 68 ≤ 0 := by
    have hnon : 0 ≤ (r - 10) * (r + 8) :=
      mul_nonneg (by linarith) (by linarith)
    nlinarith [hnon]
  have hzero : 0 ≤ symZeroSixtyNine r := div_nonneg hzeroNum hD.le
  have hother : symOtherSixtyNine r ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg hotherNum hD.le
  rw [Fin.sum_univ_succ]
  have h0 : |menuCoeff (Finset.univ : Finset (Fin 69)) 2
      (SixtyNineQOfTwo r) 0| = symZeroSixtyNine r := by
    rw [menuCoeff_SixtyNineQOfTwo_zero hr0]
    exact abs_of_nonneg hzero
  have hsucc : ∀ j : Fin 68,
      |menuCoeff (Finset.univ : Finset (Fin 69)) 2 (SixtyNineQOfTwo r) j.succ| =
        -symOtherSixtyNine r := by
    intro j
    rw [menuCoeff_SixtyNineQOfTwo_succ hr0 j]
    exact abs_of_nonpos hother
  rw [h0, Finset.sum_congr rfl (fun j _ => hsucc j)]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  unfold symValueSixtyNine symZeroSixtyNine symOtherSixtyNine
  field_simp [hD.ne']
  ring

/-- Every point in the symmetric sign regime lower-bounds every sharp
constant with budget at least 69. -/
theorem SixtyNineQOfTwo_le_sharpMenuConstant {K : ℕ} (hK : 69 ≤ K)
    {r : ℝ} (hr : 10 ≤ r) :
    symValueSixtyNine r ≤ sharpMenuConstant K 2 := by
  apply le_sharpMenuConstant_of_lowerBound (by norm_num : (1 : ℝ) ≤ 2)
  intro d hd
  have h69 : MenuMeanBound (Fin 69) 69 2 d :=
    SafeAgents.Rough.MenuNormalize.menuMeanBound_of_embedding (Fin.castLEEmb hK)
      (SafeAgents.Rough.MenuNormalize.menuMeanBound_mono_budget hK (hd (Fin K)))
  have hle := SafeAgents.Rough.Cap3.Bridge.coeffSum_le_of_menuMeanBound
    (t := (Finset.univ : Finset (Fin 69))) (by exact ⟨0, by simp⟩) (by simp)
    (q := SixtyNineQOfTwo r) (fun a _ => SixtyNineQOfTwo_pos (by linarith) a) h69
  rwa [coeffSum_SixtyNineQOfTwo_of_ten_le hr] at hle

/-- The rational symmetric ratio `68 / scalarCenterSixtyNine`. -/
noncomputable def witnessRSixtyNine : ℝ := (3400000000000000000000000000000000000000000000000000000000 / 102744194742532578738024719943789669868000935022982961813)

/-- Exact absolute-coefficient-sum value at `witnessRSixtyNine`. -/
noncomputable def witnessValueSixtyNine : ℝ := (58231478196540376948876292877943123933570853458033037729818001562805222918674893161310187900547061168832943865984196393740183165625562982596375425312179113469420496005203 / 27578937273052630673609076234559684549460933409376776958814174588408417305010814024786361151449458146797274509318903606259816834374437017403624574687820886530579503994797)

lemma witnessRSixtyNine_eq_68_div_scalarCenterSixtyNine :
    witnessRSixtyNine = 68 / scalarCenterSixtyNine := by
  norm_num [witnessRSixtyNine, scalarCenterSixtyNine]

lemma witnessRSixtyNine_ten_le : 10 ≤ witnessRSixtyNine := by
  norm_num [witnessRSixtyNine]

lemma symValueSixtyNine_witnessRSixtyNine :
    symValueSixtyNine witnessRSixtyNine = witnessValueSixtyNine := by
  norm_num [symValueSixtyNine, symDenSixtyNine, witnessRSixtyNine,
    witnessValueSixtyNine]

lemma coeffSum_witnessRSixtyNine :
    (∑ a : Fin 69, |menuCoeff (Finset.univ : Finset (Fin 69)) 2
      (SixtyNineQOfTwo witnessRSixtyNine) a|) = witnessValueSixtyNine := by
  rw [coeffSum_SixtyNineQOfTwo_of_ten_le witnessRSixtyNine_ten_le]
  exact symValueSixtyNine_witnessRSixtyNine

theorem witnessValueSixtyNine_le_sharpMenuConstant {K : ℕ} (hK : 69 ≤ K) :
    witnessValueSixtyNine ≤ sharpMenuConstant K 2 := by
  have h := SixtyNineQOfTwo_le_sharpMenuConstant hK
    (r := witnessRSixtyNine) witnessRSixtyNine_ten_le
  rwa [symValueSixtyNine_witnessRSixtyNine] at h

/-- Rational bracket for the sixty-nine-entry sharp constant. -/
theorem sharpMenuConstant_sixtynine_two_bracket :
    witnessValueSixtyNine ≤ sharpMenuConstant 69 2 ∧
      sharpMenuConstant 69 2 ≤ SixtyNineCap :=
  ⟨witnessValueSixtyNine_le_sharpMenuConstant (by norm_num),
    sharpMenuConstant_sixtynine_two_le_sixtynineCap⟩

lemma sixtynine_two_bracket_width_lt_1e50 :
    0 < SixtyNineCap - witnessValueSixtyNine ∧
      SixtyNineCap - witnessValueSixtyNine < 1 / 10 ^ 50 := by
  constructor <;> norm_num [SixtyNineCap, witnessValueSixtyNine]

end SafeAgents.Rough.Cap4.SixtyNineTwoMergeM10
