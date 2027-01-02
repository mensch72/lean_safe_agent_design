import Trial.Rules.RoughCapFourK70TwoMergeM1

/-!
# Seventy-one-entry exponent-two cap by merging negative coefficients

For at most seventy-one entries there are at most seventy negative
coefficients.  Cauchy--Schwarz and the general normalized merge reduce the
absolute coefficient sum to `140 / (70 + X²) - 1 / (1 + X)`.  The exact
square-plus-nonnegative-linear certificate below bounds this scalar envelope.
A rational symmetric witness gives a bracket of width below `10⁻⁵⁰`.

All constants are exact rational numbers; the certificate itself needs no
numerical approximation.  The maximizing critical point is a root of
`X⁴ - 280X³ - 420X² - 280X + 4900 = 0`; `scalarCenterSeventyOne` is a
truncation of its positive root near `2.08`, and the cap is rounded upward.
-/

namespace SafeAgents.Rough.Cap4.SeventyOneTwoMergeM1

open scoped Real
open Finset Set
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.FiniteMenuCap
open SafeAgents.Rough.Cap3.SharpBudget
open SafeAgents.Rough.Cap3.Bridge

variable {A : Type} [DecidableEq A]

/-! ## Exponent-two upper bound for `K = 71` -/

/-- Positive scalar cap for the seventy-one-entry envelope. -/
noncomputable def SeventyOnePosCap : ℝ := (15589084359713813266287459538708747894931368205950293261 / 10000000000000000000000000000000000000000000000000000000)

/-- Absolute-coefficient cap for seventy-one entries at exponent two. -/
noncomputable def SeventyOneCap : ℝ := (10589084359713813266287459538708747894931368205950293261 / 5000000000000000000000000000000000000000000000000000000)

/-- Center of the square in the exact scalar certificate. -/
noncomputable def scalarCenterSeventyOne : ℝ := (103995861277978933283936822029575274473040039477081607011 / 50000000000000000000000000000000000000000000000000000000)

/-- Linear factor multiplying the square in the scalar certificate. -/
noncomputable def scalarSquareLinearSeventyOne : ℝ := (2260927363516354097064522185270327053842551984974013358518256180965656877845537419638035795492595100344603652871 / 250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)

/-- Remaining nonnegative linear coefficient in the scalar certificate. -/
noncomputable def scalarLinearCoeffSeventyOne : ℝ := (12317600527029831131365364309134956528787505538564552390255078522236095794780983445289873612365837687672451635743 / 25000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)

/-- Remaining positive constant in the scalar certificate. -/
noncomputable def scalarConstantSeventyOne : ℝ := (392872870040981125639797179620040484325717638909799900319426049634165029980365702157964618611212443452449366610050006939831745588834916039442904916185318482851317668609 / 625000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)

/-- Exact square-plus-nonnegative-linear certificate for the `n = 70` scalar
envelope.  Every coefficient on the right is nonnegative on `X ≥ 0`. -/
lemma normalized_seventyOne_le_seventyOnePosCap {X : ℝ} (hX : 0 ≤ X) :
    140 / (70 + X ^ 2) - 1 / (1 + X) ≤ SeventyOnePosCap := by
  have hXden : 0 < 1 + X := by linarith
  have hXsqden : 0 < 70 + X ^ 2 := by positivity
  have hden : 0 < (70 + X ^ 2) * (1 + X) := mul_pos hXsqden hXden
  have hg : 140 / (70 + X ^ 2) - 1 / (1 + X) =
      (-X ^ 2 + 140 * X + 70) / ((70 + X ^ 2) * (1 + X)) := by
    field_simp [hXden.ne', hXsqden.ne']
    ring
  rw [hg, div_le_iff₀ hden]
  have hfac : 0 ≤ SeventyOnePosCap * X + scalarSquareLinearSeventyOne := by
    have hmul : 0 ≤ SeventyOnePosCap * X :=
      mul_nonneg (by norm_num [SeventyOnePosCap]) hX
    have hq : 0 ≤ scalarSquareLinearSeventyOne := by
      norm_num [scalarSquareLinearSeventyOne]
    linarith
  have hprod : 0 ≤ (SeventyOnePosCap * X + scalarSquareLinearSeventyOne) *
      (X - scalarCenterSeventyOne) ^ 2 := mul_nonneg hfac (sq_nonneg _)
  have hlin : 0 ≤ scalarLinearCoeffSeventyOne * X :=
    mul_nonneg (by norm_num [scalarLinearCoeffSeventyOne]) hX
  have hconst : 0 ≤ scalarConstantSeventyOne := by
    norm_num [scalarConstantSeventyOne]
  have hid : SeventyOnePosCap * ((70 + X ^ 2) * (1 + X)) -
      (-X ^ 2 + 140 * X + 70) =
      (SeventyOnePosCap * X + scalarSquareLinearSeventyOne) *
          (X - scalarCenterSeventyOne) ^ 2 +
        scalarLinearCoeffSeventyOne * X + scalarConstantSeventyOne := by
    simp only [SeventyOnePosCap, scalarSquareLinearSeventyOne, scalarCenterSeventyOne,
      scalarLinearCoeffSeventyOne, scalarConstantSeventyOne]
    ring_nf
  have hP : 0 ≤ SeventyOnePosCap * ((70 + X ^ 2) * (1 + X)) -
      (-X ^ 2 + 140 * X + 70) := by
    rw [hid]
    exact add_nonneg (add_nonneg hprod hlin) hconst
  linarith

/-- Cauchy reduction for the seventy-one-entry scalar envelope. -/
lemma normalized_seventyOne_le_seventyOnePosCap_of_sq_sum_le {X Y : ℝ}
    (hX : 0 ≤ X) (hXY : X ^ 2 ≤ 70 * Y) :
    2 / (1 + Y) - 1 / (1 + X) ≤ SeventyOnePosCap := by
  have hY : 0 ≤ Y := by nlinarith [sq_nonneg X]
  have hYden : 0 < 1 + Y := by linarith
  have hXsqden : 0 < 70 + X ^ 2 := by positivity
  have hcompare : 2 / (1 + Y) ≤ 140 / (70 + X ^ 2) := by
    apply (div_le_div_iff₀ hYden hXsqden).2
    nlinarith
  exact (sub_le_sub_right hcompare (1 / (1 + X))).trans
    (normalized_seventyOne_le_seventyOnePosCap hX)

/-- Seventy-one-entry exponent-two absolute-coefficient cap. -/
lemma sum_abs_menuCoeff_two_le_seventyOneCap {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 71) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) :
    (∑ a ∈ t, |SafeAgents.Rough.menuCoeff t 2 q a|) ≤ SeventyOneCap := by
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
    (A := A) (t := t) 71 (by norm_num) ht hcard hp hpsum
    (c := SeventyOnePosCap)
    (fun hX hXY => normalized_seventyOne_le_seventyOnePosCap_of_sq_sum_le hX hXY)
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
        2 * SeventyOnePosCap - 1 := hbound
    _ = SeventyOneCap := by norm_num [SeventyOnePosCap, SeventyOneCap]

/-- The seventy-one-entry cap packaged as a finite menu-mean bound. -/
lemma menuMeanBound_fin_seventyOne_two_seventyOneCap :
    MenuMeanBound (Fin 71) 71 2 SeventyOneCap := by
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_two_le_seventyOneCap ht hcard hq

/-- The seventy-one-entry cap uniformly over all action types. -/
lemma universalMenuBound_seventyOne_two_seventyOneCap :
    UniversalMenuBound 71 2 SeventyOneCap := by
  classical
  intro Ar
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_two_le_seventyOneCap ht hcard hq

/-- Upper bound for the sharp seventy-one-entry exponent-two constant. -/
lemma sharpMenuConstant_seventyOne_two_le_seventyOneCap :
    sharpMenuConstant 71 2 ≤ SeventyOneCap :=
  sharpMenuConstant_le_of_bound (by norm_num) universalMenuBound_seventyOne_two_seventyOneCap


/-! ## A matching symmetric seventy-one-entry witness -/

/-- The symmetric seventy-one-entry menu `(1, r, ..., r)`. -/
noncomputable def SeventyOneQOfTwo (r : ℝ) : Fin 71 → ℝ :=
  fun i => if i = 0 then 1 else r

lemma SeventyOneQOfTwo_pos {r : ℝ} (hr : 0 < r) : ∀ i, 0 < SeventyOneQOfTwo r i := by
  intro i
  by_cases h : i = 0
  · simp [SeventyOneQOfTwo, h]
  · simp [SeventyOneQOfTwo, h, hr]

lemma sum_univ_seventyOne_rpow_neg_two (r : ℝ) :
    (∑ b : Fin 71, (SeventyOneQOfTwo r b) ^ (-2 : ℝ)) =
      1 + 70 * r ^ (-2 : ℝ) := by
  rw [Fin.sum_univ_succ]
  simp [SeventyOneQOfTwo, Finset.sum_const, nsmul_eq_mul]

lemma sum_univ_seventyOne_rpow_neg_one (r : ℝ) :
    (∑ b : Fin 71, (SeventyOneQOfTwo r b) ^ (-1 : ℝ)) =
      1 + 70 * r ^ (-1 : ℝ) := by
  rw [Fin.sum_univ_succ]
  simp [SeventyOneQOfTwo, Finset.sum_const, nsmul_eq_mul]

noncomputable def symDenSeventyOne (r : ℝ) : ℝ := (r ^ 2 + 70) * (r + 70)
noncomputable def symZeroSeventyOne (r : ℝ) : ℝ :=
  (r ^ 3 + 140 * r ^ 2 - 70 * r) / symDenSeventyOne r
noncomputable def symOtherSeventyOne (r : ℝ) : ℝ :=
  (-r ^ 2 + 2 * r + 70) / symDenSeventyOne r
noncomputable def symValueSeventyOne (r : ℝ) : ℝ :=
  (r ^ 3 + 210 * r ^ 2 - 210 * r - 4900) / symDenSeventyOne r

lemma symDenSeventyOne_pos {r : ℝ} (hr : 0 < r) : 0 < symDenSeventyOne r := by
  unfold symDenSeventyOne
  positivity

lemma menuCoeff_SeventyOneQOfTwo_zero {r : ℝ} (hr : 0 < r) :
    menuCoeff (Finset.univ : Finset (Fin 71)) 2 (SeventyOneQOfTwo r) 0 =
      symZeroSeventyOne r := by
  unfold menuCoeff menuDenWeight menuNumWeight symZeroSeventyOne symDenSeventyOne
  have h12 : (1 - 2 : ℝ) = -1 := by norm_num
  have h21 : (2 - 1 : ℝ) = 1 := by norm_num
  simp only [h21, h12]
  rw [sum_univ_seventyOne_rpow_neg_two, sum_univ_seventyOne_rpow_neg_one]
  simp [SeventyOneQOfTwo]
  rw [Real.rpow_neg_one]
  field_simp [hr.ne']
  ring

lemma menuCoeff_SeventyOneQOfTwo_succ {r : ℝ} (hr : 0 < r) (j : Fin 70) :
    menuCoeff (Finset.univ : Finset (Fin 71)) 2 (SeventyOneQOfTwo r) j.succ =
      symOtherSeventyOne r := by
  unfold menuCoeff menuDenWeight menuNumWeight symOtherSeventyOne symDenSeventyOne
  have h12 : (1 - 2 : ℝ) = -1 := by norm_num
  have h21 : (2 - 1 : ℝ) = 1 := by norm_num
  simp only [h21, h12]
  rw [sum_univ_seventyOne_rpow_neg_two, sum_univ_seventyOne_rpow_neg_one]
  simp [SeventyOneQOfTwo, Fin.succ_ne_zero]
  rw [Real.rpow_neg_one]
  field_simp [hr.ne']
  ring

/-- In the one-positive/seventy-negative sign regime, the absolute sum is
`symValueSeventyOne`. -/
lemma coeffSum_SeventyOneQOfTwo_of_ten_le {r : ℝ} (hr : 10 ≤ r) :
    (∑ a : Fin 71, |menuCoeff (Finset.univ : Finset (Fin 71)) 2
      (SeventyOneQOfTwo r) a|) = symValueSeventyOne r := by
  have hr0 : 0 < r := by linarith
  have hD := symDenSeventyOne_pos hr0
  have hzeroNum : 0 ≤ r ^ 3 + 140 * r ^ 2 - 70 * r := by
    have hfac : 0 ≤ r * (r ^ 2 + 140 * r - 70) := by
      apply mul_nonneg hr0.le
      nlinarith [sq_nonneg r, hr]
    nlinarith [hfac]
  have hotherNum : -r ^ 2 + 2 * r + 70 ≤ 0 := by
    have hnon : 0 ≤ (r - 10) * (r + 8) :=
      mul_nonneg (by linarith) (by linarith)
    nlinarith [hnon]
  have hzero : 0 ≤ symZeroSeventyOne r := div_nonneg hzeroNum hD.le
  have hother : symOtherSeventyOne r ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg hotherNum hD.le
  rw [Fin.sum_univ_succ]
  have h0 : |menuCoeff (Finset.univ : Finset (Fin 71)) 2
      (SeventyOneQOfTwo r) 0| = symZeroSeventyOne r := by
    rw [menuCoeff_SeventyOneQOfTwo_zero hr0]
    exact abs_of_nonneg hzero
  have hsucc : ∀ j : Fin 70,
      |menuCoeff (Finset.univ : Finset (Fin 71)) 2 (SeventyOneQOfTwo r) j.succ| =
        -symOtherSeventyOne r := by
    intro j
    rw [menuCoeff_SeventyOneQOfTwo_succ hr0 j]
    exact abs_of_nonpos hother
  rw [h0, Finset.sum_congr rfl (fun j _ => hsucc j)]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  unfold symValueSeventyOne symZeroSeventyOne symOtherSeventyOne
  field_simp [hD.ne']
  ring

/-- Every point in the symmetric sign regime lower-bounds every sharp
constant with budget at least 71. -/
theorem SeventyOneQOfTwo_le_sharpMenuConstant {K : ℕ} (hK : 71 ≤ K)
    {r : ℝ} (hr : 10 ≤ r) :
    symValueSeventyOne r ≤ sharpMenuConstant K 2 := by
  apply le_sharpMenuConstant_of_lowerBound (by norm_num : (1 : ℝ) ≤ 2)
  intro d hd
  have h71 : MenuMeanBound (Fin 71) 71 2 d :=
    SafeAgents.Rough.MenuNormalize.menuMeanBound_of_embedding (Fin.castLEEmb hK)
      (SafeAgents.Rough.MenuNormalize.menuMeanBound_mono_budget hK (hd (Fin K)))
  have hle := SafeAgents.Rough.Cap3.Bridge.coeffSum_le_of_menuMeanBound
    (t := (Finset.univ : Finset (Fin 71))) (by exact ⟨0, by simp⟩) (by simp)
    (q := SeventyOneQOfTwo r) (fun a _ => SeventyOneQOfTwo_pos (by linarith) a) h71
  rwa [coeffSum_SeventyOneQOfTwo_of_ten_le hr] at hle

/-- The rational symmetric ratio `70 / scalarCenterSeventyOne`. -/
noncomputable def witnessRSeventyOne : ℝ := (3500000000000000000000000000000000000000000000000000000000 / 103995861277978933283936822029575274473040039477081607011)

/-- Exact absolute-coefficient-sum value at `witnessRSeventyOne`. -/
noncomputable def witnessValueSeventyOne : ℝ := (60600826584404600495602856104180308697686161167680563343413101908176240639594475303472897696934289388388376848798251391396604678284652570587274512125507819570095559657669 / 28614762393885788994080777126240953933314384689032911489770964799864155463456483943737080580171801950991798715789648608603395321715347429412725487874492180429904440342331)

lemma witnessRSeventyOne_eq_70_div_scalarCenterSeventyOne :
    witnessRSeventyOne = 70 / scalarCenterSeventyOne := by
  norm_num [witnessRSeventyOne, scalarCenterSeventyOne]

lemma witnessRSeventyOne_ten_le : 10 ≤ witnessRSeventyOne := by
  norm_num [witnessRSeventyOne]

lemma symValueSeventyOne_witnessRSeventyOne :
    symValueSeventyOne witnessRSeventyOne = witnessValueSeventyOne := by
  norm_num [symValueSeventyOne, symDenSeventyOne, witnessRSeventyOne,
    witnessValueSeventyOne]

lemma coeffSum_witnessRSeventyOne :
    (∑ a : Fin 71, |menuCoeff (Finset.univ : Finset (Fin 71)) 2
      (SeventyOneQOfTwo witnessRSeventyOne) a|) = witnessValueSeventyOne := by
  rw [coeffSum_SeventyOneQOfTwo_of_ten_le witnessRSeventyOne_ten_le]
  exact symValueSeventyOne_witnessRSeventyOne

theorem witnessValueSeventyOne_le_sharpMenuConstant {K : ℕ} (hK : 71 ≤ K) :
    witnessValueSeventyOne ≤ sharpMenuConstant K 2 := by
  have h := SeventyOneQOfTwo_le_sharpMenuConstant hK
    (r := witnessRSeventyOne) witnessRSeventyOne_ten_le
  rwa [symValueSeventyOne_witnessRSeventyOne] at h

/-- Rational bracket for the seventy-one-entry sharp constant. -/
theorem sharpMenuConstant_seventyOne_two_bracket :
    witnessValueSeventyOne ≤ sharpMenuConstant 71 2 ∧
      sharpMenuConstant 71 2 ≤ SeventyOneCap :=
  ⟨witnessValueSeventyOne_le_sharpMenuConstant (by norm_num),
    sharpMenuConstant_seventyOne_two_le_seventyOneCap⟩

lemma seventyOne_two_bracket_width_lt_1e50 :
    0 < SeventyOneCap - witnessValueSeventyOne ∧
      SeventyOneCap - witnessValueSeventyOne < 1 / 10 ^ 50 := by
  constructor <;> norm_num [SeventyOneCap, witnessValueSeventyOne]

end SafeAgents.Rough.Cap4.SeventyOneTwoMergeM1
