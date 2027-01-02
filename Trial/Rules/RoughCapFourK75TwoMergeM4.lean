import Trial.Rules.RoughCapFourK74TwoMergeM8

/-!
# Seventy-five-entry exponent-two cap by merging negative coefficients

For at most seventy-five entries there are at most seventy-four negative
coefficients.  Cauchy--Schwarz and the general normalized merge reduce the
absolute coefficient sum to `148 / (74 + X²) - 1 / (1 + X)`.  The exact
square-plus-nonnegative-linear certificate below bounds this scalar envelope.
A rational symmetric witness gives a bracket of width below `10⁻⁵⁹`.

All constants are exact rational numbers; the certificate itself needs no
numerical approximation.  The maximizing critical point is a root of
`X⁴ - 296X³ - 444X² - 296X + 5476 = 0`; `scalarCenterSeventyFive` is a
truncation of its positive root near `2.13`, and the cap is rounded upward.
-/

namespace SafeAgents.Rough.Cap4.SeventyFiveTwoMergeM4

open scoped Real
open Finset Set
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.FiniteMenuCap
open SafeAgents.Rough.Cap3.SharpBudget
open SafeAgents.Rough.Cap3.Bridge

variable {A : Type} [DecidableEq A]

/-! ## Exponent-two upper bound for `K = 75` -/

/-- Positive scalar cap for the seventy-five-entry envelope. -/
noncomputable def SeventyFivePosCap : ℝ := (1564975783800547895292514090857967531400311534570546907705459 / 1000000000000000000000000000000000000000000000000000000000000)

/-- Absolute-coefficient cap for seventy-five entries at exponent two. -/
noncomputable def SeventyFiveCap : ℝ := (1064975783800547895292514090857967531400311534570546907705459 / 500000000000000000000000000000000000000000000000000000000000)

/-- Center of the square in the exact scalar certificate. -/
noncomputable def scalarCenterSeventyFive : ℝ := (1064295073805270688266136076294754015468636676533545995652797 / 500000000000000000000000000000000000000000000000000000000000)

/-- Linear factor multiplying the square in the scalar certificate. -/
noncomputable def scalarSquareLinearSeventyFive : ℝ := (2306839963273602440024374136413840932397889338672214499806436569715264969634906657944984259614998609213215598796105518823 / 250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)

/-- Remaining nonnegative linear coefficient in the scalar certificate. -/
noncomputable def scalarLinearCoeffSeventyFive : ℝ := (18285293213014090173733385403013639220791133427781938115592216575989777674182499152799028202042017643730282130174768293793 / 250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)

/-- Remaining positive constant in the scalar certificate. -/
noncomputable def scalarConstantSeventyFive : ℝ := (2253485677479405338870889881524579833363226115157421494935897799795710280595651900812501627130798476273166959908090615369868105054798500037507336891486358760881263664687757693936993 / 62500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)

/-- Exact square-plus-nonnegative-linear certificate for the `n = 74` scalar
envelope.  Every coefficient on the right is nonnegative on `X ≥ 0`. -/
lemma normalized_seventyFive_le_seventyFivePosCap {X : ℝ} (hX : 0 ≤ X) :
    148 / (74 + X ^ 2) - 1 / (1 + X) ≤ SeventyFivePosCap := by
  have hXden : 0 < 1 + X := by linarith
  have hXsqden : 0 < 74 + X ^ 2 := by positivity
  have hden : 0 < (74 + X ^ 2) * (1 + X) := mul_pos hXsqden hXden
  have hg : 148 / (74 + X ^ 2) - 1 / (1 + X) =
      (-X ^ 2 + 148 * X + 74) / ((74 + X ^ 2) * (1 + X)) := by
    field_simp [hXden.ne', hXsqden.ne']
    ring
  rw [hg, div_le_iff₀ hden]
  have hfac : 0 ≤ SeventyFivePosCap * X + scalarSquareLinearSeventyFive := by
    have hmul : 0 ≤ SeventyFivePosCap * X :=
      mul_nonneg (by norm_num [SeventyFivePosCap]) hX
    have hq : 0 ≤ scalarSquareLinearSeventyFive := by
      norm_num [scalarSquareLinearSeventyFive]
    linarith
  have hprod : 0 ≤ (SeventyFivePosCap * X + scalarSquareLinearSeventyFive) *
      (X - scalarCenterSeventyFive) ^ 2 := mul_nonneg hfac (sq_nonneg _)
  have hlin : 0 ≤ scalarLinearCoeffSeventyFive * X :=
    mul_nonneg (by norm_num [scalarLinearCoeffSeventyFive]) hX
  have hconst : 0 ≤ scalarConstantSeventyFive := by
    norm_num [scalarConstantSeventyFive]
  have hid : SeventyFivePosCap * ((74 + X ^ 2) * (1 + X)) -
      (-X ^ 2 + 148 * X + 74) =
      (SeventyFivePosCap * X + scalarSquareLinearSeventyFive) *
          (X - scalarCenterSeventyFive) ^ 2 +
        scalarLinearCoeffSeventyFive * X + scalarConstantSeventyFive := by
    simp only [SeventyFivePosCap, scalarSquareLinearSeventyFive, scalarCenterSeventyFive,
      scalarLinearCoeffSeventyFive, scalarConstantSeventyFive]
    ring_nf
  have hP : 0 ≤ SeventyFivePosCap * ((74 + X ^ 2) * (1 + X)) -
      (-X ^ 2 + 148 * X + 74) := by
    rw [hid]
    exact add_nonneg (add_nonneg hprod hlin) hconst
  linarith

/-- Cauchy reduction for the seventy-five-entry scalar envelope. -/
lemma normalized_seventyFive_le_seventyFivePosCap_of_sq_sum_le {X Y : ℝ}
    (hX : 0 ≤ X) (hXY : X ^ 2 ≤ 74 * Y) :
    2 / (1 + Y) - 1 / (1 + X) ≤ SeventyFivePosCap := by
  have hY : 0 ≤ Y := by nlinarith [sq_nonneg X]
  have hYden : 0 < 1 + Y := by linarith
  have hXsqden : 0 < 74 + X ^ 2 := by positivity
  have hcompare : 2 / (1 + Y) ≤ 148 / (74 + X ^ 2) := by
    apply (div_le_div_iff₀ hYden hXsqden).2
    nlinarith
  exact (sub_le_sub_right hcompare (1 / (1 + X))).trans
    (normalized_seventyFive_le_seventyFivePosCap hX)

/-- Seventy-five-entry exponent-two absolute-coefficient cap. -/
lemma sum_abs_menuCoeff_two_le_seventyFiveCap {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 75) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) :
    (∑ a ∈ t, |SafeAgents.Rough.menuCoeff t 2 q a|) ≤ SeventyFiveCap := by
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
    (A := A) (t := t) 75 (by norm_num) ht hcard hp hpsum
    (c := SeventyFivePosCap)
    (fun hX hXY => normalized_seventyFive_le_seventyFivePosCap_of_sq_sum_le hX hXY)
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
        2 * SeventyFivePosCap - 1 := hbound
    _ = SeventyFiveCap := by norm_num [SeventyFivePosCap, SeventyFiveCap]

/-- The seventy-five-entry cap packaged as a finite menu-mean bound. -/
lemma menuMeanBound_fin_seventyFive_two_seventyFiveCap :
    MenuMeanBound (Fin 75) 75 2 SeventyFiveCap := by
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_two_le_seventyFiveCap ht hcard hq

/-- The seventy-five-entry cap uniformly over all action types. -/
lemma universalMenuBound_seventyFive_two_seventyFiveCap :
    UniversalMenuBound 75 2 SeventyFiveCap := by
  classical
  intro Ar
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_two_le_seventyFiveCap ht hcard hq

/-- Upper bound for the sharp seventy-five-entry exponent-two constant. -/
lemma sharpMenuConstant_seventyFive_two_le_seventyFiveCap :
    sharpMenuConstant 75 2 ≤ SeventyFiveCap :=
  sharpMenuConstant_le_of_bound (by norm_num) universalMenuBound_seventyFive_two_seventyFiveCap


/-! ## A matching symmetric seventy-five-entry witness -/

/-- The symmetric seventy-five-entry menu `(1, r, ..., r)`. -/
noncomputable def SeventyFiveQOfTwo (r : ℝ) : Fin 75 → ℝ :=
  fun i => if i = 0 then 1 else r

lemma SeventyFiveQOfTwo_pos {r : ℝ} (hr : 0 < r) : ∀ i, 0 < SeventyFiveQOfTwo r i := by
  intro i
  by_cases h : i = 0
  · simp [SeventyFiveQOfTwo, h]
  · simp [SeventyFiveQOfTwo, h, hr]

lemma sum_univ_seventyFive_rpow_neg_two (r : ℝ) :
    (∑ b : Fin 75, (SeventyFiveQOfTwo r b) ^ (-2 : ℝ)) =
      1 + 74 * r ^ (-2 : ℝ) := by
  rw [Fin.sum_univ_succ]
  simp [SeventyFiveQOfTwo, Finset.sum_const, nsmul_eq_mul]

lemma sum_univ_seventyFive_rpow_neg_one (r : ℝ) :
    (∑ b : Fin 75, (SeventyFiveQOfTwo r b) ^ (-1 : ℝ)) =
      1 + 74 * r ^ (-1 : ℝ) := by
  rw [Fin.sum_univ_succ]
  simp [SeventyFiveQOfTwo, Finset.sum_const, nsmul_eq_mul]

noncomputable def symDenSeventyFive (r : ℝ) : ℝ := (r ^ 2 + 74) * (r + 74)
noncomputable def symZeroSeventyFive (r : ℝ) : ℝ :=
  (r ^ 3 + 148 * r ^ 2 - 74 * r) / symDenSeventyFive r
noncomputable def symOtherSeventyFive (r : ℝ) : ℝ :=
  (-r ^ 2 + 2 * r + 74) / symDenSeventyFive r
noncomputable def symValueSeventyFive (r : ℝ) : ℝ :=
  (r ^ 3 + 222 * r ^ 2 - 222 * r - 5476) / symDenSeventyFive r

lemma symDenSeventyFive_pos {r : ℝ} (hr : 0 < r) : 0 < symDenSeventyFive r := by
  unfold symDenSeventyFive
  positivity

lemma menuCoeff_SeventyFiveQOfTwo_zero {r : ℝ} (hr : 0 < r) :
    menuCoeff (Finset.univ : Finset (Fin 75)) 2 (SeventyFiveQOfTwo r) 0 =
      symZeroSeventyFive r := by
  unfold menuCoeff menuDenWeight menuNumWeight symZeroSeventyFive symDenSeventyFive
  have h12 : (1 - 2 : ℝ) = -1 := by norm_num
  have h21 : (2 - 1 : ℝ) = 1 := by norm_num
  simp only [h21, h12]
  rw [sum_univ_seventyFive_rpow_neg_two, sum_univ_seventyFive_rpow_neg_one]
  simp [SeventyFiveQOfTwo]
  rw [Real.rpow_neg_one]
  field_simp [hr.ne']
  ring

lemma menuCoeff_SeventyFiveQOfTwo_succ {r : ℝ} (hr : 0 < r) (j : Fin 74) :
    menuCoeff (Finset.univ : Finset (Fin 75)) 2 (SeventyFiveQOfTwo r) j.succ =
      symOtherSeventyFive r := by
  unfold menuCoeff menuDenWeight menuNumWeight symOtherSeventyFive symDenSeventyFive
  have h12 : (1 - 2 : ℝ) = -1 := by norm_num
  have h21 : (2 - 1 : ℝ) = 1 := by norm_num
  simp only [h21, h12]
  rw [sum_univ_seventyFive_rpow_neg_two, sum_univ_seventyFive_rpow_neg_one]
  simp [SeventyFiveQOfTwo, Fin.succ_ne_zero]
  rw [Real.rpow_neg_one]
  field_simp [hr.ne']
  ring

/-- In the one-positive/seventy-four-negative sign regime, the absolute sum is
`symValueSeventyFive`. -/
lemma coeffSum_SeventyFiveQOfTwo_of_ten_le {r : ℝ} (hr : 10 ≤ r) :
    (∑ a : Fin 75, |menuCoeff (Finset.univ : Finset (Fin 75)) 2
      (SeventyFiveQOfTwo r) a|) = symValueSeventyFive r := by
  have hr0 : 0 < r := by linarith
  have hD := symDenSeventyFive_pos hr0
  have hzeroNum : 0 ≤ r ^ 3 + 148 * r ^ 2 - 74 * r := by
    have hfac : 0 ≤ r * (r ^ 2 + 148 * r - 74) := by
      apply mul_nonneg hr0.le
      nlinarith [sq_nonneg r, hr]
    nlinarith [hfac]
  have hotherNum : -r ^ 2 + 2 * r + 74 ≤ 0 := by
    have hnon : 0 ≤ (r - 10) * (r + 8) :=
      mul_nonneg (by linarith) (by linarith)
    nlinarith [hnon]
  have hzero : 0 ≤ symZeroSeventyFive r := div_nonneg hzeroNum hD.le
  have hother : symOtherSeventyFive r ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg hotherNum hD.le
  rw [Fin.sum_univ_succ]
  have h0 : |menuCoeff (Finset.univ : Finset (Fin 75)) 2
      (SeventyFiveQOfTwo r) 0| = symZeroSeventyFive r := by
    rw [menuCoeff_SeventyFiveQOfTwo_zero hr0]
    exact abs_of_nonneg hzero
  have hsucc : ∀ j : Fin 74,
      |menuCoeff (Finset.univ : Finset (Fin 75)) 2 (SeventyFiveQOfTwo r) j.succ| =
        -symOtherSeventyFive r := by
    intro j
    rw [menuCoeff_SeventyFiveQOfTwo_succ hr0 j]
    exact abs_of_nonpos hother
  rw [h0, Finset.sum_congr rfl (fun j _ => hsucc j)]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  unfold symValueSeventyFive symZeroSeventyFive symOtherSeventyFive
  field_simp [hD.ne']
  ring

/-- Every point in the symmetric sign regime lower-bounds every sharp
constant with budget at least 75. -/
theorem SeventyFiveQOfTwo_le_sharpMenuConstant {K : ℕ} (hK : 75 ≤ K)
    {r : ℝ} (hr : 10 ≤ r) :
    symValueSeventyFive r ≤ sharpMenuConstant K 2 := by
  apply le_sharpMenuConstant_of_lowerBound (by norm_num : (1 : ℝ) ≤ 2)
  intro d hd
  have h75 : MenuMeanBound (Fin 75) 75 2 d :=
    SafeAgents.Rough.MenuNormalize.menuMeanBound_of_embedding (Fin.castLEEmb hK)
      (SafeAgents.Rough.MenuNormalize.menuMeanBound_mono_budget hK (hd (Fin K)))
  have hle := SafeAgents.Rough.Cap3.Bridge.coeffSum_le_of_menuMeanBound
    (t := (Finset.univ : Finset (Fin 75))) (by exact ⟨0, by simp⟩) (by simp)
    (q := SeventyFiveQOfTwo r) (fun a _ => SeventyFiveQOfTwo_pos (by linarith) a) h75
  rwa [coeffSum_SeventyFiveQOfTwo_of_ten_le hr] at hle

/-- The rational symmetric ratio `74 / scalarCenterSeventyFive`. -/
noncomputable def witnessRSeventyFive : ℝ := (37000000000000000000000000000000000000000000000000000000000000 / 1064295073805270688266136076294754015468636676533545995652797)

/-- Exact absolute-coefficient-sum value at `witnessRSeventyFive`. -/
noncomputable def witnessValueSeventyFive : ℝ := (65413738012430813124895110271606190728517397933144206363328572350422015703016741356836393131536346781375836413840974954193198932868042986756408694688865717795462374204791031495934427 / 30711373445033051225244563415328872320751422003854751342114686578082152861868831475750386524927397416781485110936851122597801067131957013243591305311134282204537625795208968504065573)

lemma witnessRSeventyFive_eq_74_div_scalarCenterSeventyFive :
    witnessRSeventyFive = 74 / scalarCenterSeventyFive := by
  norm_num [witnessRSeventyFive, scalarCenterSeventyFive]

lemma witnessRSeventyFive_ten_le : 10 ≤ witnessRSeventyFive := by
  norm_num [witnessRSeventyFive]

lemma symValueSeventyFive_witnessRSeventyFive :
    symValueSeventyFive witnessRSeventyFive = witnessValueSeventyFive := by
  norm_num [symValueSeventyFive, symDenSeventyFive, witnessRSeventyFive,
    witnessValueSeventyFive]

lemma coeffSum_witnessRSeventyFive :
    (∑ a : Fin 75, |menuCoeff (Finset.univ : Finset (Fin 75)) 2
      (SeventyFiveQOfTwo witnessRSeventyFive) a|) = witnessValueSeventyFive := by
  rw [coeffSum_SeventyFiveQOfTwo_of_ten_le witnessRSeventyFive_ten_le]
  exact symValueSeventyFive_witnessRSeventyFive

theorem witnessValueSeventyFive_le_sharpMenuConstant {K : ℕ} (hK : 75 ≤ K) :
    witnessValueSeventyFive ≤ sharpMenuConstant K 2 := by
  have h := SeventyFiveQOfTwo_le_sharpMenuConstant hK
    (r := witnessRSeventyFive) witnessRSeventyFive_ten_le
  rwa [symValueSeventyFive_witnessRSeventyFive] at h

/-- Rational bracket for the seventy-five-entry sharp constant. -/
theorem sharpMenuConstant_seventyFive_two_bracket :
    witnessValueSeventyFive ≤ sharpMenuConstant 75 2 ∧
      sharpMenuConstant 75 2 ≤ SeventyFiveCap :=
  ⟨witnessValueSeventyFive_le_sharpMenuConstant (by norm_num),
    sharpMenuConstant_seventyFive_two_le_seventyFiveCap⟩

lemma seventyFive_two_bracket_width_lt_1e59 :
    0 < SeventyFiveCap - witnessValueSeventyFive ∧
      SeventyFiveCap - witnessValueSeventyFive < 1 / 10 ^ 59 := by
  constructor <;> norm_num [SeventyFiveCap, witnessValueSeventyFive]

lemma seventyFive_two_bracket_width_lt_1e50 :
    0 < SeventyFiveCap - witnessValueSeventyFive ∧
      SeventyFiveCap - witnessValueSeventyFive < 1 / 10 ^ 50 := by
  rcases seventyFive_two_bracket_width_lt_1e59 with ⟨hpos, hlt⟩
  refine ⟨hpos, ?_⟩
  have hle : (1 : ℝ) / 10 ^ 59 ≤ 1 / 10 ^ 50 := by norm_num
  linarith

end SafeAgents.Rough.Cap4.SeventyFiveTwoMergeM4
