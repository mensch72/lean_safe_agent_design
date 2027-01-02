import Trial.Rules.RoughCapFourK71TwoMergeM1

/-!
# Seventy-two-entry exponent-two cap by merging negative coefficients

For at most seventy-two entries there are at most seventy-one negative
coefficients.  Cauchy--Schwarz and the general normalized merge reduce the
absolute coefficient sum to `142 / (71 + X²) - 1 / (1 + X)`.  The exact
square-plus-nonnegative-linear certificate below bounds this scalar envelope.
A rational symmetric witness gives a bracket of width below `10⁻⁵⁰`.

All constants are exact rational numbers; the certificate itself needs no
numerical approximation.  The maximizing critical point is a root of
`X⁴ - 284X³ - 426X² - 284X + 5041 = 0`; `scalarCenterSeventyTwo` is a
truncation of its positive root near `2.09`, and the cap is rounded upward.
-/

namespace SafeAgents.Rough.Cap4.SeventyTwoTwoMergeM1

open scoped Real
open Finset Set
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.FiniteMenuCap
open SafeAgents.Rough.Cap3.SharpBudget
open SafeAgents.Rough.Cap3.Bridge

variable {A : Type} [DecidableEq A]

/-! ## Exponent-two upper bound for `K = 72` -/

/-- Positive scalar cap for the seventy-two-entry envelope. -/
noncomputable def SeventyTwoPosCap : ℝ := (3901154781106162939918470534873882704821437841419807801 / 2500000000000000000000000000000000000000000000000000000)

/-- Absolute-coefficient cap for seventy-two entries at exponent two. -/
noncomputable def SeventyTwoCap : ℝ := (2651154781106162939918470534873882704821437841419807801 / 1250000000000000000000000000000000000000000000000000000)

/-- Center of the square in the exact scalar certificate. -/
noncomputable def scalarCenterSeventyTwo : ℝ := (104612779585609631557088552379947404767101051842102037093 / 50000000000000000000000000000000000000000000000000000000)

/-- Linear factor multiplying the square in the scalar certificate. -/
noncomputable def scalarSquareLinearSeventyTwo : ℝ := (568139514772860286680397520142693957055108881445917321932725489382914754445655459225678119441995691622632762493 / 62500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)

/-- Remaining nonnegative linear coefficient in the scalar certificate. -/
noncomputable def scalarLinearCoeffSeventyTwo : ℝ := (48015567519769080798951352788197266994237318914917148465510672544419748705222557804538038108486492186592035458547 / 6250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)

/-- Remaining positive constant in the scalar certificate. -/
noncomputable def scalarConstantSeventyTwo : ℝ := (678584168024315587549791528311956931000649791189012274151301534188817140452137372999203418160771682388161674796454652670514970837000159968313209376116148710427647372043 / 156250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)

/-- Exact square-plus-nonnegative-linear certificate for the `n = 71` scalar
envelope.  Every coefficient on the right is nonnegative on `X ≥ 0`. -/
lemma normalized_seventyTwo_le_seventyTwoPosCap {X : ℝ} (hX : 0 ≤ X) :
    142 / (71 + X ^ 2) - 1 / (1 + X) ≤ SeventyTwoPosCap := by
  have hXden : 0 < 1 + X := by linarith
  have hXsqden : 0 < 71 + X ^ 2 := by positivity
  have hden : 0 < (71 + X ^ 2) * (1 + X) := mul_pos hXsqden hXden
  have hg : 142 / (71 + X ^ 2) - 1 / (1 + X) =
      (-X ^ 2 + 142 * X + 71) / ((71 + X ^ 2) * (1 + X)) := by
    field_simp [hXden.ne', hXsqden.ne']
    ring
  rw [hg, div_le_iff₀ hden]
  have hfac : 0 ≤ SeventyTwoPosCap * X + scalarSquareLinearSeventyTwo := by
    have hmul : 0 ≤ SeventyTwoPosCap * X :=
      mul_nonneg (by norm_num [SeventyTwoPosCap]) hX
    have hq : 0 ≤ scalarSquareLinearSeventyTwo := by
      norm_num [scalarSquareLinearSeventyTwo]
    linarith
  have hprod : 0 ≤ (SeventyTwoPosCap * X + scalarSquareLinearSeventyTwo) *
      (X - scalarCenterSeventyTwo) ^ 2 := mul_nonneg hfac (sq_nonneg _)
  have hlin : 0 ≤ scalarLinearCoeffSeventyTwo * X :=
    mul_nonneg (by norm_num [scalarLinearCoeffSeventyTwo]) hX
  have hconst : 0 ≤ scalarConstantSeventyTwo := by
    norm_num [scalarConstantSeventyTwo]
  have hid : SeventyTwoPosCap * ((71 + X ^ 2) * (1 + X)) -
      (-X ^ 2 + 142 * X + 71) =
      (SeventyTwoPosCap * X + scalarSquareLinearSeventyTwo) *
          (X - scalarCenterSeventyTwo) ^ 2 +
        scalarLinearCoeffSeventyTwo * X + scalarConstantSeventyTwo := by
    simp only [SeventyTwoPosCap, scalarSquareLinearSeventyTwo, scalarCenterSeventyTwo,
      scalarLinearCoeffSeventyTwo, scalarConstantSeventyTwo]
    ring_nf
  have hP : 0 ≤ SeventyTwoPosCap * ((71 + X ^ 2) * (1 + X)) -
      (-X ^ 2 + 142 * X + 71) := by
    rw [hid]
    exact add_nonneg (add_nonneg hprod hlin) hconst
  linarith

/-- Cauchy reduction for the seventy-two-entry scalar envelope. -/
lemma normalized_seventyTwo_le_seventyTwoPosCap_of_sq_sum_le {X Y : ℝ}
    (hX : 0 ≤ X) (hXY : X ^ 2 ≤ 71 * Y) :
    2 / (1 + Y) - 1 / (1 + X) ≤ SeventyTwoPosCap := by
  have hY : 0 ≤ Y := by nlinarith [sq_nonneg X]
  have hYden : 0 < 1 + Y := by linarith
  have hXsqden : 0 < 71 + X ^ 2 := by positivity
  have hcompare : 2 / (1 + Y) ≤ 142 / (71 + X ^ 2) := by
    apply (div_le_div_iff₀ hYden hXsqden).2
    nlinarith
  exact (sub_le_sub_right hcompare (1 / (1 + X))).trans
    (normalized_seventyTwo_le_seventyTwoPosCap hX)

/-- Seventy-two-entry exponent-two absolute-coefficient cap. -/
lemma sum_abs_menuCoeff_two_le_seventyTwoCap {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 72) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) :
    (∑ a ∈ t, |SafeAgents.Rough.menuCoeff t 2 q a|) ≤ SeventyTwoCap := by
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
    (A := A) (t := t) 72 (by norm_num) ht hcard hp hpsum
    (c := SeventyTwoPosCap)
    (fun hX hXY => normalized_seventyTwo_le_seventyTwoPosCap_of_sq_sum_le hX hXY)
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
        2 * SeventyTwoPosCap - 1 := hbound
    _ = SeventyTwoCap := by norm_num [SeventyTwoPosCap, SeventyTwoCap]

/-- The seventy-two-entry cap packaged as a finite menu-mean bound. -/
lemma menuMeanBound_fin_seventyTwo_two_seventyTwoCap :
    MenuMeanBound (Fin 72) 72 2 SeventyTwoCap := by
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_two_le_seventyTwoCap ht hcard hq

/-- The seventy-two-entry cap uniformly over all action types. -/
lemma universalMenuBound_seventyTwo_two_seventyTwoCap :
    UniversalMenuBound 72 2 SeventyTwoCap := by
  classical
  intro Ar
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_two_le_seventyTwoCap ht hcard hq

/-- Upper bound for the sharp seventy-two-entry exponent-two constant. -/
lemma sharpMenuConstant_seventyTwo_two_le_seventyTwoCap :
    sharpMenuConstant 72 2 ≤ SeventyTwoCap :=
  sharpMenuConstant_le_of_bound (by norm_num) universalMenuBound_seventyTwo_two_seventyTwoCap


/-! ## A matching symmetric seventy-two-entry witness -/

/-- The symmetric seventy-two-entry menu `(1, r, ..., r)`. -/
noncomputable def SeventyTwoQOfTwo (r : ℝ) : Fin 72 → ℝ :=
  fun i => if i = 0 then 1 else r

lemma SeventyTwoQOfTwo_pos {r : ℝ} (hr : 0 < r) : ∀ i, 0 < SeventyTwoQOfTwo r i := by
  intro i
  by_cases h : i = 0
  · simp [SeventyTwoQOfTwo, h]
  · simp [SeventyTwoQOfTwo, h, hr]

lemma sum_univ_seventyTwo_rpow_neg_two (r : ℝ) :
    (∑ b : Fin 72, (SeventyTwoQOfTwo r b) ^ (-2 : ℝ)) =
      1 + 71 * r ^ (-2 : ℝ) := by
  rw [Fin.sum_univ_succ]
  simp [SeventyTwoQOfTwo, Finset.sum_const, nsmul_eq_mul]

lemma sum_univ_seventyTwo_rpow_neg_one (r : ℝ) :
    (∑ b : Fin 72, (SeventyTwoQOfTwo r b) ^ (-1 : ℝ)) =
      1 + 71 * r ^ (-1 : ℝ) := by
  rw [Fin.sum_univ_succ]
  simp [SeventyTwoQOfTwo, Finset.sum_const, nsmul_eq_mul]

noncomputable def symDenSeventyTwo (r : ℝ) : ℝ := (r ^ 2 + 71) * (r + 71)
noncomputable def symZeroSeventyTwo (r : ℝ) : ℝ :=
  (r ^ 3 + 142 * r ^ 2 - 71 * r) / symDenSeventyTwo r
noncomputable def symOtherSeventyTwo (r : ℝ) : ℝ :=
  (-r ^ 2 + 2 * r + 71) / symDenSeventyTwo r
noncomputable def symValueSeventyTwo (r : ℝ) : ℝ :=
  (r ^ 3 + 213 * r ^ 2 - 213 * r - 5041) / symDenSeventyTwo r

lemma symDenSeventyTwo_pos {r : ℝ} (hr : 0 < r) : 0 < symDenSeventyTwo r := by
  unfold symDenSeventyTwo
  positivity

lemma menuCoeff_SeventyTwoQOfTwo_zero {r : ℝ} (hr : 0 < r) :
    menuCoeff (Finset.univ : Finset (Fin 72)) 2 (SeventyTwoQOfTwo r) 0 =
      symZeroSeventyTwo r := by
  unfold menuCoeff menuDenWeight menuNumWeight symZeroSeventyTwo symDenSeventyTwo
  have h12 : (1 - 2 : ℝ) = -1 := by norm_num
  have h21 : (2 - 1 : ℝ) = 1 := by norm_num
  simp only [h21, h12]
  rw [sum_univ_seventyTwo_rpow_neg_two, sum_univ_seventyTwo_rpow_neg_one]
  simp [SeventyTwoQOfTwo]
  rw [Real.rpow_neg_one]
  field_simp [hr.ne']
  ring

lemma menuCoeff_SeventyTwoQOfTwo_succ {r : ℝ} (hr : 0 < r) (j : Fin 71) :
    menuCoeff (Finset.univ : Finset (Fin 72)) 2 (SeventyTwoQOfTwo r) j.succ =
      symOtherSeventyTwo r := by
  unfold menuCoeff menuDenWeight menuNumWeight symOtherSeventyTwo symDenSeventyTwo
  have h12 : (1 - 2 : ℝ) = -1 := by norm_num
  have h21 : (2 - 1 : ℝ) = 1 := by norm_num
  simp only [h21, h12]
  rw [sum_univ_seventyTwo_rpow_neg_two, sum_univ_seventyTwo_rpow_neg_one]
  simp [SeventyTwoQOfTwo, Fin.succ_ne_zero]
  rw [Real.rpow_neg_one]
  field_simp [hr.ne']
  ring

/-- In the one-positive/seventy-one-negative sign regime, the absolute sum is
`symValueSeventyTwo`. -/
lemma coeffSum_SeventyTwoQOfTwo_of_ten_le {r : ℝ} (hr : 10 ≤ r) :
    (∑ a : Fin 72, |menuCoeff (Finset.univ : Finset (Fin 72)) 2
      (SeventyTwoQOfTwo r) a|) = symValueSeventyTwo r := by
  have hr0 : 0 < r := by linarith
  have hD := symDenSeventyTwo_pos hr0
  have hzeroNum : 0 ≤ r ^ 3 + 142 * r ^ 2 - 71 * r := by
    have hfac : 0 ≤ r * (r ^ 2 + 142 * r - 71) := by
      apply mul_nonneg hr0.le
      nlinarith [sq_nonneg r, hr]
    nlinarith [hfac]
  have hotherNum : -r ^ 2 + 2 * r + 71 ≤ 0 := by
    have hnon : 0 ≤ (r - 10) * (r + 8) :=
      mul_nonneg (by linarith) (by linarith)
    nlinarith [hnon]
  have hzero : 0 ≤ symZeroSeventyTwo r := div_nonneg hzeroNum hD.le
  have hother : symOtherSeventyTwo r ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg hotherNum hD.le
  rw [Fin.sum_univ_succ]
  have h0 : |menuCoeff (Finset.univ : Finset (Fin 72)) 2
      (SeventyTwoQOfTwo r) 0| = symZeroSeventyTwo r := by
    rw [menuCoeff_SeventyTwoQOfTwo_zero hr0]
    exact abs_of_nonneg hzero
  have hsucc : ∀ j : Fin 71,
      |menuCoeff (Finset.univ : Finset (Fin 72)) 2 (SeventyTwoQOfTwo r) j.succ| =
        -symOtherSeventyTwo r := by
    intro j
    rw [menuCoeff_SeventyTwoQOfTwo_succ hr0 j]
    exact abs_of_nonpos hother
  rw [h0, Finset.sum_congr rfl (fun j _ => hsucc j)]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  unfold symValueSeventyTwo symZeroSeventyTwo symOtherSeventyTwo
  field_simp [hD.ne']
  ring

/-- Every point in the symmetric sign regime lower-bounds every sharp
constant with budget at least 72. -/
theorem SeventyTwoQOfTwo_le_sharpMenuConstant {K : ℕ} (hK : 72 ≤ K)
    {r : ℝ} (hr : 10 ≤ r) :
    symValueSeventyTwo r ≤ sharpMenuConstant K 2 := by
  apply le_sharpMenuConstant_of_lowerBound (by norm_num : (1 : ℝ) ≤ 2)
  intro d hd
  have h72 : MenuMeanBound (Fin 72) 72 2 d :=
    SafeAgents.Rough.MenuNormalize.menuMeanBound_of_embedding (Fin.castLEEmb hK)
      (SafeAgents.Rough.MenuNormalize.menuMeanBound_mono_budget hK (hd (Fin K)))
  have hle := SafeAgents.Rough.Cap3.Bridge.coeffSum_le_of_menuMeanBound
    (t := (Finset.univ : Finset (Fin 72))) (by exact ⟨0, by simp⟩) (by simp)
    (q := SeventyTwoQOfTwo r) (fun a _ => SeventyTwoQOfTwo_pos (by linarith) a) h72
  rwa [coeffSum_SeventyTwoQOfTwo_of_ten_le hr] at hle

/-- The rational symmetric ratio `71 / scalarCenterSeventyTwo`. -/
noncomputable def witnessRSeventyTwo : ℝ := (3550000000000000000000000000000000000000000000000000000000 / 104612779585609631557088552379947404767101051842102037093)

/-- Exact absolute-coefficient-sum value at `witnessRSeventyTwo`. -/
noncomputable def witnessValueSeventyTwo : ℝ := (61794865223719145888213577554770239268331927178369975471224459274918846663996582041624573161085047523699997634670165548561461191215656730867561670535588144134051494156643 / 29135824916800958189754804455038845289261162047824920296632082113800901193865866338130083812945111440081967576264934451438538808784343269132438329464411855865948505843357)

lemma witnessRSeventyTwo_eq_71_div_scalarCenterSeventyTwo :
    witnessRSeventyTwo = 71 / scalarCenterSeventyTwo := by
  norm_num [witnessRSeventyTwo, scalarCenterSeventyTwo]

lemma witnessRSeventyTwo_ten_le : 10 ≤ witnessRSeventyTwo := by
  norm_num [witnessRSeventyTwo]

lemma symValueSeventyTwo_witnessRSeventyTwo :
    symValueSeventyTwo witnessRSeventyTwo = witnessValueSeventyTwo := by
  norm_num [symValueSeventyTwo, symDenSeventyTwo, witnessRSeventyTwo,
    witnessValueSeventyTwo]

lemma coeffSum_witnessRSeventyTwo :
    (∑ a : Fin 72, |menuCoeff (Finset.univ : Finset (Fin 72)) 2
      (SeventyTwoQOfTwo witnessRSeventyTwo) a|) = witnessValueSeventyTwo := by
  rw [coeffSum_SeventyTwoQOfTwo_of_ten_le witnessRSeventyTwo_ten_le]
  exact symValueSeventyTwo_witnessRSeventyTwo

theorem witnessValueSeventyTwo_le_sharpMenuConstant {K : ℕ} (hK : 72 ≤ K) :
    witnessValueSeventyTwo ≤ sharpMenuConstant K 2 := by
  have h := SeventyTwoQOfTwo_le_sharpMenuConstant hK
    (r := witnessRSeventyTwo) witnessRSeventyTwo_ten_le
  rwa [symValueSeventyTwo_witnessRSeventyTwo] at h

/-- Rational bracket for the seventy-two-entry sharp constant. -/
theorem sharpMenuConstant_seventyTwo_two_bracket :
    witnessValueSeventyTwo ≤ sharpMenuConstant 72 2 ∧
      sharpMenuConstant 72 2 ≤ SeventyTwoCap :=
  ⟨witnessValueSeventyTwo_le_sharpMenuConstant (by norm_num),
    sharpMenuConstant_seventyTwo_two_le_seventyTwoCap⟩

lemma seventyTwo_two_bracket_width_lt_1e50 :
    0 < SeventyTwoCap - witnessValueSeventyTwo ∧
      SeventyTwoCap - witnessValueSeventyTwo < 1 / 10 ^ 50 := by
  constructor <;> norm_num [SeventyTwoCap, witnessValueSeventyTwo]

end SafeAgents.Rough.Cap4.SeventyTwoTwoMergeM1
