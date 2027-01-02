import Trial.Rules.RoughCapFourK69TwoMergeM10

/-!
# Seventy-entry exponent-two cap by merging negative coefficients

For at most seventy entries there are at most sixty-nine negative
coefficients.  Cauchy--Schwarz and the general normalized merge reduce the
absolute coefficient sum to `138 / (69 + X²) - 1 / (1 + X)`.  The exact
square-plus-nonnegative-linear certificate below bounds this scalar envelope.
A rational symmetric witness gives a bracket of width below `10⁻⁵⁰`.

All constants are exact rational numbers; the certificate itself needs no
numerical approximation.  The maximizing critical point is a root of
`X⁴ - 276X³ - 414X² - 276X + 4761 = 0`; `scalarCenterSeventy` is a
truncation of its positive root near `2`, and the cap is rounded upward.
-/

namespace SafeAgents.Rough.Cap4.SeventyTwoMergeM1

open scoped Real
open Finset Set
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.FiniteMenuCap
open SafeAgents.Rough.Cap3.SharpBudget
open SafeAgents.Rough.Cap3.Bridge

variable {A : Type} [DecidableEq A]

/-! ## Exponent-two upper bound for `K = 70` -/

/-- Positive scalar cap for the seventy-entry envelope. -/
noncomputable def SeventyPosCap : ℝ := (77866465486445382233923097084492452077931970994977125487 / 50000000000000000000000000000000000000000000000000000000)

/-- Absolute-coefficient cap for seventy entries at exponent two. -/
noncomputable def SeventyCap : ℝ := (52866465486445382233923097084492452077931970994977125487 / 25000000000000000000000000000000000000000000000000000000)

/-- Center of the square in the exact scalar certificate. -/
noncomputable def scalarCenterSeventy : ℝ := (103373047182208721335604559267344445838893238132110817537 / 50000000000000000000000000000000000000000000000000000000)

/-- Linear factor multiplying the square in the scalar certificate. -/
noncomputable def scalarSquareLinearSeventy : ℝ := (11245955447803280027656571500896752900979050149537331961743488008696949515396051134437199375137956274701809265519 / 1250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)

/-- Remaining nonnegative linear coefficient in the scalar certificate. -/
noncomputable def scalarLinearCoeffSeventy : ℝ := (48741380898613017215196340951454455137119326666700797180643734662812320369156538584581720324551900448269783820109 / 125000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)

/-- Remaining positive constant in the scalar certificate. -/
noncomputable def scalarConstantSeventy : ℝ := (2604421748154344019616908697718692520252368030496526261256418183343469785329804723033432868703367070023659433612752055848496676062705532015616189225264519816381689849489 / 3125000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)

/-- Exact square-plus-nonnegative-linear certificate for the `n = 69` scalar
envelope.  Every coefficient on the right is nonnegative on `X ≥ 0`. -/
lemma normalized_seventy_le_seventyPosCap {X : ℝ} (hX : 0 ≤ X) :
    138 / (69 + X ^ 2) - 1 / (1 + X) ≤ SeventyPosCap := by
  have hXden : 0 < 1 + X := by linarith
  have hXsqden : 0 < 69 + X ^ 2 := by positivity
  have hden : 0 < (69 + X ^ 2) * (1 + X) := mul_pos hXsqden hXden
  have hg : 138 / (69 + X ^ 2) - 1 / (1 + X) =
      (-X ^ 2 + 138 * X + 69) / ((69 + X ^ 2) * (1 + X)) := by
    field_simp [hXden.ne', hXsqden.ne']
    ring
  rw [hg, div_le_iff₀ hden]
  have hfac : 0 ≤ SeventyPosCap * X + scalarSquareLinearSeventy := by
    have hmul : 0 ≤ SeventyPosCap * X :=
      mul_nonneg (by norm_num [SeventyPosCap]) hX
    have hq : 0 ≤ scalarSquareLinearSeventy := by
      norm_num [scalarSquareLinearSeventy]
    linarith
  have hprod : 0 ≤ (SeventyPosCap * X + scalarSquareLinearSeventy) *
      (X - scalarCenterSeventy) ^ 2 := mul_nonneg hfac (sq_nonneg _)
  have hlin : 0 ≤ scalarLinearCoeffSeventy * X :=
    mul_nonneg (by norm_num [scalarLinearCoeffSeventy]) hX
  have hconst : 0 ≤ scalarConstantSeventy := by
    norm_num [scalarConstantSeventy]
  have hid : SeventyPosCap * ((69 + X ^ 2) * (1 + X)) -
      (-X ^ 2 + 138 * X + 69) =
      (SeventyPosCap * X + scalarSquareLinearSeventy) *
          (X - scalarCenterSeventy) ^ 2 +
        scalarLinearCoeffSeventy * X + scalarConstantSeventy := by
    simp only [SeventyPosCap, scalarSquareLinearSeventy, scalarCenterSeventy,
      scalarLinearCoeffSeventy, scalarConstantSeventy]
    ring_nf
  have hP : 0 ≤ SeventyPosCap * ((69 + X ^ 2) * (1 + X)) -
      (-X ^ 2 + 138 * X + 69) := by
    rw [hid]
    exact add_nonneg (add_nonneg hprod hlin) hconst
  linarith

/-- Cauchy reduction for the seventy-entry scalar envelope. -/
lemma normalized_seventy_le_seventyPosCap_of_sq_sum_le {X Y : ℝ}
    (hX : 0 ≤ X) (hXY : X ^ 2 ≤ 69 * Y) :
    2 / (1 + Y) - 1 / (1 + X) ≤ SeventyPosCap := by
  have hY : 0 ≤ Y := by nlinarith [sq_nonneg X]
  have hYden : 0 < 1 + Y := by linarith
  have hXsqden : 0 < 69 + X ^ 2 := by positivity
  have hcompare : 2 / (1 + Y) ≤ 138 / (69 + X ^ 2) := by
    apply (div_le_div_iff₀ hYden hXsqden).2
    nlinarith
  exact (sub_le_sub_right hcompare (1 / (1 + X))).trans
    (normalized_seventy_le_seventyPosCap hX)

/-- Seventy-entry exponent-two absolute-coefficient cap. -/
lemma sum_abs_menuCoeff_two_le_seventyCap {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 70) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) :
    (∑ a ∈ t, |SafeAgents.Rough.menuCoeff t 2 q a|) ≤ SeventyCap := by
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
    (A := A) (t := t) 70 (by norm_num) ht hcard hp hpsum
    (c := SeventyPosCap)
    (fun hX hXY => normalized_seventy_le_seventyPosCap_of_sq_sum_le hX hXY)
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
        2 * SeventyPosCap - 1 := hbound
    _ = SeventyCap := by norm_num [SeventyPosCap, SeventyCap]

/-- The seventy-entry cap packaged as a finite menu-mean bound. -/
lemma menuMeanBound_fin_seventy_two_seventyCap :
    MenuMeanBound (Fin 70) 70 2 SeventyCap := by
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_two_le_seventyCap ht hcard hq

/-- The seventy-entry cap uniformly over all action types. -/
lemma universalMenuBound_seventy_two_seventyCap :
    UniversalMenuBound 70 2 SeventyCap := by
  classical
  intro Ar
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_two_le_seventyCap ht hcard hq

/-- Upper bound for the sharp seventy-entry exponent-two constant. -/
lemma sharpMenuConstant_seventy_two_le_seventyCap :
    sharpMenuConstant 70 2 ≤ SeventyCap :=
  sharpMenuConstant_le_of_bound (by norm_num) universalMenuBound_seventy_two_seventyCap


/-! ## A matching symmetric seventy-entry witness -/

/-- The symmetric seventy-entry menu `(1, r, ..., r)`. -/
noncomputable def SeventyQOfTwo (r : ℝ) : Fin 70 → ℝ :=
  fun i => if i = 0 then 1 else r

lemma SeventyQOfTwo_pos {r : ℝ} (hr : 0 < r) : ∀ i, 0 < SeventyQOfTwo r i := by
  intro i
  by_cases h : i = 0
  · simp [SeventyQOfTwo, h]
  · simp [SeventyQOfTwo, h, hr]

lemma sum_univ_seventy_rpow_neg_two (r : ℝ) :
    (∑ b : Fin 70, (SeventyQOfTwo r b) ^ (-2 : ℝ)) =
      1 + 69 * r ^ (-2 : ℝ) := by
  rw [Fin.sum_univ_succ]
  simp [SeventyQOfTwo, Finset.sum_const, nsmul_eq_mul]

lemma sum_univ_seventy_rpow_neg_one (r : ℝ) :
    (∑ b : Fin 70, (SeventyQOfTwo r b) ^ (-1 : ℝ)) =
      1 + 69 * r ^ (-1 : ℝ) := by
  rw [Fin.sum_univ_succ]
  simp [SeventyQOfTwo, Finset.sum_const, nsmul_eq_mul]

noncomputable def symDenSeventy (r : ℝ) : ℝ := (r ^ 2 + 69) * (r + 69)
noncomputable def symZeroSeventy (r : ℝ) : ℝ :=
  (r ^ 3 + 138 * r ^ 2 - 69 * r) / symDenSeventy r
noncomputable def symOtherSeventy (r : ℝ) : ℝ :=
  (-r ^ 2 + 2 * r + 69) / symDenSeventy r
noncomputable def symValueSeventy (r : ℝ) : ℝ :=
  (r ^ 3 + 207 * r ^ 2 - 207 * r - 4761) / symDenSeventy r

lemma symDenSeventy_pos {r : ℝ} (hr : 0 < r) : 0 < symDenSeventy r := by
  unfold symDenSeventy
  positivity

lemma menuCoeff_SeventyQOfTwo_zero {r : ℝ} (hr : 0 < r) :
    menuCoeff (Finset.univ : Finset (Fin 70)) 2 (SeventyQOfTwo r) 0 =
      symZeroSeventy r := by
  unfold menuCoeff menuDenWeight menuNumWeight symZeroSeventy symDenSeventy
  have h12 : (1 - 2 : ℝ) = -1 := by norm_num
  have h21 : (2 - 1 : ℝ) = 1 := by norm_num
  simp only [h21, h12]
  rw [sum_univ_seventy_rpow_neg_two, sum_univ_seventy_rpow_neg_one]
  simp [SeventyQOfTwo]
  rw [Real.rpow_neg_one]
  field_simp [hr.ne']
  ring

lemma menuCoeff_SeventyQOfTwo_succ {r : ℝ} (hr : 0 < r) (j : Fin 69) :
    menuCoeff (Finset.univ : Finset (Fin 70)) 2 (SeventyQOfTwo r) j.succ =
      symOtherSeventy r := by
  unfold menuCoeff menuDenWeight menuNumWeight symOtherSeventy symDenSeventy
  have h12 : (1 - 2 : ℝ) = -1 := by norm_num
  have h21 : (2 - 1 : ℝ) = 1 := by norm_num
  simp only [h21, h12]
  rw [sum_univ_seventy_rpow_neg_two, sum_univ_seventy_rpow_neg_one]
  simp [SeventyQOfTwo, Fin.succ_ne_zero]
  rw [Real.rpow_neg_one]
  field_simp [hr.ne']
  ring

/-- In the one-positive/69-negative sign regime, the absolute sum is
`symValueSeventy`. -/
lemma coeffSum_SeventyQOfTwo_of_ten_le {r : ℝ} (hr : 10 ≤ r) :
    (∑ a : Fin 70, |menuCoeff (Finset.univ : Finset (Fin 70)) 2
      (SeventyQOfTwo r) a|) = symValueSeventy r := by
  have hr0 : 0 < r := by linarith
  have hD := symDenSeventy_pos hr0
  have hzeroNum : 0 ≤ r ^ 3 + 138 * r ^ 2 - 69 * r := by
    have hfac : 0 ≤ r * (r ^ 2 + 138 * r - 69) := by
      apply mul_nonneg hr0.le
      nlinarith [sq_nonneg r, hr]
    nlinarith [hfac]
  have hotherNum : -r ^ 2 + 2 * r + 69 ≤ 0 := by
    have hnon : 0 ≤ (r - 10) * (r + 8) :=
      mul_nonneg (by linarith) (by linarith)
    nlinarith [hnon]
  have hzero : 0 ≤ symZeroSeventy r := div_nonneg hzeroNum hD.le
  have hother : symOtherSeventy r ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg hotherNum hD.le
  rw [Fin.sum_univ_succ]
  have h0 : |menuCoeff (Finset.univ : Finset (Fin 70)) 2
      (SeventyQOfTwo r) 0| = symZeroSeventy r := by
    rw [menuCoeff_SeventyQOfTwo_zero hr0]
    exact abs_of_nonneg hzero
  have hsucc : ∀ j : Fin 69,
      |menuCoeff (Finset.univ : Finset (Fin 70)) 2 (SeventyQOfTwo r) j.succ| =
        -symOtherSeventy r := by
    intro j
    rw [menuCoeff_SeventyQOfTwo_succ hr0 j]
    exact abs_of_nonpos hother
  rw [h0, Finset.sum_congr rfl (fun j _ => hsucc j)]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  unfold symValueSeventy symZeroSeventy symOtherSeventy
  field_simp [hD.ne']
  ring

/-- Every point in the symmetric sign regime lower-bounds every sharp
constant with budget at least 70. -/
theorem SeventyQOfTwo_le_sharpMenuConstant {K : ℕ} (hK : 70 ≤ K)
    {r : ℝ} (hr : 10 ≤ r) :
    symValueSeventy r ≤ sharpMenuConstant K 2 := by
  apply le_sharpMenuConstant_of_lowerBound (by norm_num : (1 : ℝ) ≤ 2)
  intro d hd
  have h70 : MenuMeanBound (Fin 70) 70 2 d :=
    SafeAgents.Rough.MenuNormalize.menuMeanBound_of_embedding (Fin.castLEEmb hK)
      (SafeAgents.Rough.MenuNormalize.menuMeanBound_mono_budget hK (hd (Fin K)))
  have hle := SafeAgents.Rough.Cap3.Bridge.coeffSum_le_of_menuMeanBound
    (t := (Finset.univ : Finset (Fin 70))) (by exact ⟨0, by simp⟩) (by simp)
    (q := SeventyQOfTwo r) (fun a _ => SeventyQOfTwo_pos (by linarith) a) h70
  rwa [coeffSum_SeventyQOfTwo_of_ten_le hr] at hle

/-- The rational symmetric ratio `69 / scalarCenterSeventy`. -/
noncomputable def witnessRSeventy : ℝ := (3450000000000000000000000000000000000000000000000000000000 / 103373047182208721335604559267344445838893238132110817537)

/-- Exact absolute-coefficient-sum value at `witnessRSeventy`. -/
noncomputable def witnessValueSeventy : ℝ := (59413010857911923471302618792996174426694690899529030425216316330416542863906054224412361834663562144522676670724854916878415136650059558924361092418536169431029503726847 / 28095793009438579204057454712684396996725722656290304053581935084674930166056488402024693070902888083247872654638245083121584863349940441075638907581463830568970496273153)

lemma witnessRSeventy_eq_69_div_scalarCenterSeventy :
    witnessRSeventy = 69 / scalarCenterSeventy := by
  norm_num [witnessRSeventy, scalarCenterSeventy]

lemma witnessRSeventy_ten_le : 10 ≤ witnessRSeventy := by
  norm_num [witnessRSeventy]

lemma symValueSeventy_witnessRSeventy :
    symValueSeventy witnessRSeventy = witnessValueSeventy := by
  norm_num [symValueSeventy, symDenSeventy, witnessRSeventy,
    witnessValueSeventy]

lemma coeffSum_witnessRSeventy :
    (∑ a : Fin 70, |menuCoeff (Finset.univ : Finset (Fin 70)) 2
      (SeventyQOfTwo witnessRSeventy) a|) = witnessValueSeventy := by
  rw [coeffSum_SeventyQOfTwo_of_ten_le witnessRSeventy_ten_le]
  exact symValueSeventy_witnessRSeventy

theorem witnessValueSeventy_le_sharpMenuConstant {K : ℕ} (hK : 70 ≤ K) :
    witnessValueSeventy ≤ sharpMenuConstant K 2 := by
  have h := SeventyQOfTwo_le_sharpMenuConstant hK
    (r := witnessRSeventy) witnessRSeventy_ten_le
  rwa [symValueSeventy_witnessRSeventy] at h

/-- Rational bracket for the seventy-entry sharp constant. -/
theorem sharpMenuConstant_seventy_two_bracket :
    witnessValueSeventy ≤ sharpMenuConstant 70 2 ∧
      sharpMenuConstant 70 2 ≤ SeventyCap :=
  ⟨witnessValueSeventy_le_sharpMenuConstant (by norm_num),
    sharpMenuConstant_seventy_two_le_seventyCap⟩

lemma seventy_two_bracket_width_lt_1e50 :
    0 < SeventyCap - witnessValueSeventy ∧
      SeventyCap - witnessValueSeventy < 1 / 10 ^ 50 := by
  constructor <;> norm_num [SeventyCap, witnessValueSeventy]

end SafeAgents.Rough.Cap4.SeventyTwoMergeM1
