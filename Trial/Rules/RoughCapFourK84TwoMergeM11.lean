import Trial.Rules.RoughCapFourTenTwoMerge

/-!
# Eighty-four-entry exponent-two cap by merging negative coefficients

For at most eighty-four entries there are at most eighty-three negative
coefficients.  Cauchy--Schwarz and the general normalized merge reduce the
absolute coefficient sum to `166 / (83 + X²) - 1 / (1 + X)`.  The exact
square-plus-nonnegative-linear certificate below bounds this scalar envelope.
A rational symmetric witness gives a bracket of width below `10⁻⁶²`.

All constants are exact rational numbers; the certificate itself needs no
numerical approximation.  The maximizing critical point is the positive root
near `2.232026104917` of `X⁴ - 332X³ - 498X² - 332X + 6889 = 0`.
`scalarCenterEightyFour` is the least multiple of `10⁻⁶³` above that root,
and `EightyFourPosCap` is a multiple of `10⁻⁶³` above the envelope value at
that center, chosen large enough that both residual coefficients in the
certificate are positive.  The matching symmetric witness is taken at
`r = 83 / scalarCenterEightyFour` and lies in the sign regime `r ≥ 11`.
-/

namespace SafeAgents.Rough.Cap4.EightyFourTwoMergeM11

open scoped Real
open Finset Set
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.FiniteMenuCap
open SafeAgents.Rough.Cap3.SharpBudget
open SafeAgents.Rough.Cap3.Bridge

variable {A : Type} [DecidableEq A]

/-! ## Exponent-two upper bound for `K = 84` -/

/-- Positive scalar cap for the eighty-four-entry envelope. -/
noncomputable def EightyFourPosCap : ℝ := (394336849031651808411955173114667189764498597408232997692218189 / 250000000000000000000000000000000000000000000000000000000000000)

/-- Absolute-coefficient cap for eighty-four entries at exponent two. -/
noncomputable def EightyFourCap : ℝ := (269336849031651808411955173114667189764498597408232997692218189 / 125000000000000000000000000000000000000000000000000000000000000)

/-- Center of the square in the exact scalar certificate. -/
noncomputable def scalarCenterEightyFour : ℝ := (2232026104917029627561131430762128325424102330382070113584606933 / 1000000000000000000000000000000000000000000000000000000000000000)

/-- Linear factor multiplying the square in the scalar certificate. -/
noncomputable def scalarSquareLinearEightyFour : ℝ := (1202338565685198436621394087988360639372791738593356821456550713750114658473240726887807025045315387695503754422129110438104337 / 125000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)

/-- Remaining nonnegative linear coefficient in the scalar certificate. -/
noncomputable def scalarLinearCoeffEightyFour : ℝ := (47698386251609105563753639036927962962474035422790699289953541165778693788972743301183519263079103205379561900379855631362705263 / 250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)

/-- Remaining positive constant in the scalar certificate. -/
noncomputable def scalarConstantEightyFour : ℝ := (6645962240559050560820275554583108473765282847792706193701718662644786397165628414464276157134786536548868548684569027599994358779761846924768772516185712553513393465094376848721848871537207 / 125000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)

/-- Exact square-plus-nonnegative-linear certificate for the `n = 83` scalar
envelope.  Every coefficient on the right is nonnegative on `X ≥ 0`. -/
lemma normalized_eightyFour_le_eightyFourPosCap {X : ℝ} (hX : 0 ≤ X) :
    166 / (83 + X ^ 2) - 1 / (1 + X) ≤ EightyFourPosCap := by
  have hXden : 0 < 1 + X := by linarith
  have hXsqden : 0 < 83 + X ^ 2 := by positivity
  have hden : 0 < (83 + X ^ 2) * (1 + X) := mul_pos hXsqden hXden
  have hg : 166 / (83 + X ^ 2) - 1 / (1 + X) =
      (-X ^ 2 + 166 * X + 83) / ((83 + X ^ 2) * (1 + X)) := by
    field_simp [hXden.ne', hXsqden.ne']
    ring
  rw [hg, div_le_iff₀ hden]
  have hfac : 0 ≤ EightyFourPosCap * X + scalarSquareLinearEightyFour := by
    have hmul : 0 ≤ EightyFourPosCap * X :=
      mul_nonneg (by norm_num [EightyFourPosCap]) hX
    have hq : 0 ≤ scalarSquareLinearEightyFour := by
      norm_num [scalarSquareLinearEightyFour]
    linarith
  have hprod : 0 ≤ (EightyFourPosCap * X + scalarSquareLinearEightyFour) *
      (X - scalarCenterEightyFour) ^ 2 := mul_nonneg hfac (sq_nonneg _)
  have hlin : 0 ≤ scalarLinearCoeffEightyFour * X :=
    mul_nonneg (by norm_num [scalarLinearCoeffEightyFour]) hX
  have hconst : 0 ≤ scalarConstantEightyFour := by
    norm_num [scalarConstantEightyFour]
  have hid : EightyFourPosCap * ((83 + X ^ 2) * (1 + X)) -
      (-X ^ 2 + 166 * X + 83) =
      (EightyFourPosCap * X + scalarSquareLinearEightyFour) *
          (X - scalarCenterEightyFour) ^ 2 +
        scalarLinearCoeffEightyFour * X + scalarConstantEightyFour := by
    simp only [EightyFourPosCap, scalarSquareLinearEightyFour, scalarCenterEightyFour,
      scalarLinearCoeffEightyFour, scalarConstantEightyFour]
    ring_nf
  have hP : 0 ≤ EightyFourPosCap * ((83 + X ^ 2) * (1 + X)) -
      (-X ^ 2 + 166 * X + 83) := by
    rw [hid]
    exact add_nonneg (add_nonneg hprod hlin) hconst
  linarith

/-- Cauchy reduction for the eighty-four-entry scalar envelope. -/
lemma normalized_eightyFour_le_eightyFourPosCap_of_sq_sum_le {X Y : ℝ}
    (hX : 0 ≤ X) (hXY : X ^ 2 ≤ 83 * Y) :
    2 / (1 + Y) - 1 / (1 + X) ≤ EightyFourPosCap := by
  have hY : 0 ≤ Y := by nlinarith [sq_nonneg X]
  have hYden : 0 < 1 + Y := by linarith
  have hXsqden : 0 < 83 + X ^ 2 := by positivity
  have hcompare : 2 / (1 + Y) ≤ 166 / (83 + X ^ 2) := by
    apply (div_le_div_iff₀ hYden hXsqden).2
    nlinarith
  exact (sub_le_sub_right hcompare (1 / (1 + X))).trans
    (normalized_eightyFour_le_eightyFourPosCap hX)

/-- Eighty-four-entry exponent-two absolute-coefficient cap. -/
lemma sum_abs_menuCoeff_two_le_EightyFourCap {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 84) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) :
    (∑ a ∈ t, |SafeAgents.Rough.menuCoeff t 2 q a|) ≤ EightyFourCap := by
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
    (A := A) (t := t) 84 (by norm_num) ht hcard hp hpsum
    (c := EightyFourPosCap)
    (fun hX hXY => normalized_eightyFour_le_eightyFourPosCap_of_sq_sum_le hX hXY)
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
        2 * EightyFourPosCap - 1 := hbound
    _ = EightyFourCap := by norm_num [EightyFourPosCap, EightyFourCap]

/-- The eighty-four-entry cap packaged as a finite menu-mean bound. -/
lemma menuMeanBound_fin_eightyFour_two_EightyFourCap :
    MenuMeanBound (Fin 84) 84 2 EightyFourCap := by
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_two_le_EightyFourCap ht hcard hq

/-- The eighty-four-entry cap uniformly over all action types. -/
lemma universalMenuBound_eightyFour_two_EightyFourCap :
    UniversalMenuBound 84 2 EightyFourCap := by
  classical
  intro Ar
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_two_le_EightyFourCap ht hcard hq

/-- Upper bound for the sharp eighty-four-entry exponent-two constant. -/
lemma sharpMenuConstant_eightyFour_two_le_EightyFourCap :
    sharpMenuConstant 84 2 ≤ EightyFourCap :=
  sharpMenuConstant_le_of_bound (by norm_num) universalMenuBound_eightyFour_two_EightyFourCap


/-! ## A matching symmetric eighty-four-entry witness -/

/-- The symmetric eighty-four-entry menu `(1, r, ..., r)`. -/
noncomputable def EightyFourQOfTwo (r : ℝ) : Fin 84 → ℝ :=
  fun i => if i = 0 then 1 else r

lemma EightyFourQOfTwo_pos {r : ℝ} (hr : 0 < r) : ∀ i, 0 < EightyFourQOfTwo r i := by
  intro i
  by_cases h : i = 0
  · simp [EightyFourQOfTwo, h]
  · simp [EightyFourQOfTwo, h, hr]

lemma sum_univ_EightyFour_rpow_neg_two (r : ℝ) :
    (∑ b : Fin 84, (EightyFourQOfTwo r b) ^ (-2 : ℝ)) =
      1 + 83 * r ^ (-2 : ℝ) := by
  rw [Fin.sum_univ_succ]
  simp [EightyFourQOfTwo, Finset.sum_const, nsmul_eq_mul]

lemma sum_univ_EightyFour_rpow_neg_one (r : ℝ) :
    (∑ b : Fin 84, (EightyFourQOfTwo r b) ^ (-1 : ℝ)) =
      1 + 83 * r ^ (-1 : ℝ) := by
  rw [Fin.sum_univ_succ]
  simp [EightyFourQOfTwo, Finset.sum_const, nsmul_eq_mul]

noncomputable def symDenEightyFour (r : ℝ) : ℝ := (r ^ 2 + 83) * (r + 83)
noncomputable def symZeroEightyFour (r : ℝ) : ℝ :=
  (r ^ 3 + 166 * r ^ 2 - 83 * r) / symDenEightyFour r
noncomputable def symOtherEightyFour (r : ℝ) : ℝ :=
  (-r ^ 2 + 2 * r + 83) / symDenEightyFour r
noncomputable def symValueEightyFour (r : ℝ) : ℝ :=
  (r ^ 3 + 249 * r ^ 2 - 249 * r - 6889) / symDenEightyFour r

lemma symDenEightyFour_pos {r : ℝ} (hr : 0 < r) : 0 < symDenEightyFour r := by
  unfold symDenEightyFour
  positivity

lemma menuCoeff_EightyFourQOfTwo_zero {r : ℝ} (hr : 0 < r) :
    menuCoeff (Finset.univ : Finset (Fin 84)) 2 (EightyFourQOfTwo r) 0 =
      symZeroEightyFour r := by
  unfold menuCoeff menuDenWeight menuNumWeight symZeroEightyFour symDenEightyFour
  have h12 : (1 - 2 : ℝ) = -1 := by norm_num
  have h21 : (2 - 1 : ℝ) = 1 := by norm_num
  simp only [h21, h12]
  rw [sum_univ_EightyFour_rpow_neg_two, sum_univ_EightyFour_rpow_neg_one]
  simp [EightyFourQOfTwo]
  rw [Real.rpow_neg_one]
  field_simp [hr.ne']
  ring

lemma menuCoeff_EightyFourQOfTwo_succ {r : ℝ} (hr : 0 < r) (j : Fin 83) :
    menuCoeff (Finset.univ : Finset (Fin 84)) 2 (EightyFourQOfTwo r) j.succ =
      symOtherEightyFour r := by
  unfold menuCoeff menuDenWeight menuNumWeight symOtherEightyFour symDenEightyFour
  have h12 : (1 - 2 : ℝ) = -1 := by norm_num
  have h21 : (2 - 1 : ℝ) = 1 := by norm_num
  simp only [h21, h12]
  rw [sum_univ_EightyFour_rpow_neg_two, sum_univ_EightyFour_rpow_neg_one]
  simp [EightyFourQOfTwo, Fin.succ_ne_zero]
  rw [Real.rpow_neg_one]
  field_simp [hr.ne']
  ring

/-- In the one-positive/eighty-three-negative sign regime, the absolute sum is
`symValueEightyFour`. -/
lemma coeffSum_EightyFourQOfTwo_of_eleven_le {r : ℝ} (hr : 11 ≤ r) :
    (∑ a : Fin 84, |menuCoeff (Finset.univ : Finset (Fin 84)) 2
      (EightyFourQOfTwo r) a|) = symValueEightyFour r := by
  have hr0 : 0 < r := by linarith
  have hD := symDenEightyFour_pos hr0
  have hzeroNum : 0 ≤ r ^ 3 + 166 * r ^ 2 - 83 * r := by
    have hfac : 0 ≤ r * (r ^ 2 + 166 * r - 83) := by
      apply mul_nonneg hr0.le
      nlinarith [sq_nonneg r, hr]
    nlinarith [hfac]
  have hotherNum : -r ^ 2 + 2 * r + 83 ≤ 0 := by
    have hnon : 0 ≤ (r - 11) * (r + 9) :=
      mul_nonneg (by linarith) (by linarith)
    nlinarith [hnon]
  have hzero : 0 ≤ symZeroEightyFour r := div_nonneg hzeroNum hD.le
  have hother : symOtherEightyFour r ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg hotherNum hD.le
  rw [Fin.sum_univ_succ]
  have h0 : |menuCoeff (Finset.univ : Finset (Fin 84)) 2
      (EightyFourQOfTwo r) 0| = symZeroEightyFour r := by
    rw [menuCoeff_EightyFourQOfTwo_zero hr0]
    exact abs_of_nonneg hzero
  have hsucc : ∀ j : Fin 83,
      |menuCoeff (Finset.univ : Finset (Fin 84)) 2 (EightyFourQOfTwo r) j.succ| =
        -symOtherEightyFour r := by
    intro j
    rw [menuCoeff_EightyFourQOfTwo_succ hr0 j]
    exact abs_of_nonpos hother
  rw [h0, Finset.sum_congr rfl (fun j _ => hsucc j)]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  unfold symValueEightyFour symZeroEightyFour symOtherEightyFour
  field_simp [hD.ne']
  ring

/-- Every point in the symmetric sign regime lower-bounds every sharp
constant with budget at least 84. -/
theorem EightyFourQOfTwo_le_sharpMenuConstant {K : ℕ} (hK : 84 ≤ K)
    {r : ℝ} (hr : 11 ≤ r) :
    symValueEightyFour r ≤ sharpMenuConstant K 2 := by
  apply le_sharpMenuConstant_of_lowerBound (by norm_num : (1 : ℝ) ≤ 2)
  intro d hd
  have h84 : MenuMeanBound (Fin 84) 84 2 d :=
    SafeAgents.Rough.MenuNormalize.menuMeanBound_of_embedding (Fin.castLEEmb hK)
      (SafeAgents.Rough.MenuNormalize.menuMeanBound_mono_budget hK (hd (Fin K)))
  have hle := SafeAgents.Rough.Cap3.Bridge.coeffSum_le_of_menuMeanBound
    (t := (Finset.univ : Finset (Fin 84))) (by exact ⟨0, by simp⟩) (by simp)
    (q := EightyFourQOfTwo r) (fun a _ => EightyFourQOfTwo_pos (by linarith) a) h84
  rwa [coeffSum_EightyFourQOfTwo_of_eleven_le hr] at hle

/-- The rational symmetric ratio `83 / scalarCenterEightyFour`. -/
noncomputable def witnessREightyFour : ℝ := (83000000000000000000000000000000000000000000000000000000000000000 / 2232026104917029627561131430762128325424102330382070113584606933)

/-- Exact absolute-coefficient-sum value at `witnessREightyFour`. -/
noncomputable def witnessValueEightyFour : ℝ := (612708857202377469022378479779616925262992484366648745619271936917602507114270121198265174910245067601467962240984756591526924387121695691597659362180093835332155137822502656760900047346831763 / 284359928564014193426803895720816107784803055810340977805624205237980631201013030784459818317361882545465113312524139160249742634878304308402340637819906164667844862177497343239099952653168237)

lemma witnessREightyFour_eq_83_div_scalarCenterEightyFour :
    witnessREightyFour = 83 / scalarCenterEightyFour := by
  norm_num [witnessREightyFour, scalarCenterEightyFour]

lemma witnessREightyFour_eleven_le : 11 ≤ witnessREightyFour := by
  norm_num [witnessREightyFour]

lemma symValueEightyFour_witnessREightyFour :
    symValueEightyFour witnessREightyFour = witnessValueEightyFour := by
  norm_num [symValueEightyFour, symDenEightyFour, witnessREightyFour,
    witnessValueEightyFour]

lemma coeffSum_witnessREightyFour :
    (∑ a : Fin 84, |menuCoeff (Finset.univ : Finset (Fin 84)) 2
      (EightyFourQOfTwo witnessREightyFour) a|) = witnessValueEightyFour := by
  rw [coeffSum_EightyFourQOfTwo_of_eleven_le witnessREightyFour_eleven_le]
  exact symValueEightyFour_witnessREightyFour

theorem witnessValueEightyFour_le_sharpMenuConstant {K : ℕ} (hK : 84 ≤ K) :
    witnessValueEightyFour ≤ sharpMenuConstant K 2 := by
  have h := EightyFourQOfTwo_le_sharpMenuConstant hK
    (r := witnessREightyFour) witnessREightyFour_eleven_le
  rwa [symValueEightyFour_witnessREightyFour] at h

/-- Rational bracket for the eighty-four-entry sharp constant. -/
theorem sharpMenuConstant_eightyFour_two_bracket :
    witnessValueEightyFour ≤ sharpMenuConstant 84 2 ∧
      sharpMenuConstant 84 2 ≤ EightyFourCap :=
  ⟨witnessValueEightyFour_le_sharpMenuConstant (by norm_num),
    sharpMenuConstant_eightyFour_two_le_EightyFourCap⟩

lemma eightyFour_two_bracket_width_lt_1e62 :
    0 < EightyFourCap - witnessValueEightyFour ∧
      EightyFourCap - witnessValueEightyFour < 1 / 10 ^ 62 := by
  constructor <;> norm_num [EightyFourCap, witnessValueEightyFour]

end SafeAgents.Rough.Cap4.EightyFourTwoMergeM11
