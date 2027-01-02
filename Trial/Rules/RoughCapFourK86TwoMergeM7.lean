import Trial.Rules.RoughCapFourTenTwoMerge

/-!
# Eighty-six-entry exponent-two cap by merging negative coefficients

For at most eighty-six entries there are at most eighty-five negative
coefficients.  Cauchy--Schwarz and the general normalized merge reduce the
absolute coefficient sum to `170 / (85 + X²) - 1 / (1 + X)`.  The exact
square-plus-nonnegative-linear certificate below bounds this scalar envelope.
A rational symmetric witness gives a bracket of width below `10⁻⁶²`.

All constants are exact rational numbers; the certificate itself needs no
numerical approximation.  The maximizing critical point is the root near
`2.253985112078626595040023131491645046449927660705441045935997672997463348808486616299158694910319655748283464295602675814829771160875042547726200654422286269040092435114588640772764815014787623735576926266512507366396991`
of `X⁴ - 340X³ - 510X² - 340X + 7225 = 0`.
`scalarCenterEightySix` is the least multiple of `10⁻⁶⁵` above that root,
and `EightySixPosCap` is the least multiple of `10⁻⁶³` above the envelope value at
that center; both residual coefficients in the certificate are positive.  The
matching symmetric witness is taken at `r = 85 / scalarCenterEightySix` and lies
in the sign regime `r ≥ 11`.
-/

namespace SafeAgents.Rough.Cap4.EightySixTwoMergeM7

open scoped Real
open Finset Set
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.FiniteMenuCap
open SafeAgents.Rough.Cap3.SharpBudget
open SafeAgents.Rough.Cap3.Bridge

variable {A : Type} [DecidableEq A]

/-! ## Exponent-two upper bound for `K = 86` -/

/-- Positive scalar cap for the eighty-six-entry envelope. -/
noncomputable def EightySixPosCap : ℝ := (24685726286842248128708730091427835924927714722595738727729789 / 15625000000000000000000000000000000000000000000000000000000000)

/-- Absolute-coefficient cap for eighty-six entries at exponent two. -/
noncomputable def EightySixCap : ℝ := (16873226286842248128708730091427835924927714722595738727729789 / 7812500000000000000000000000000000000000000000000000000000000)

/-- Center of the square in the exact scalar certificate. -/
noncomputable def scalarCenterEightySix : ℝ := (2253985112078626595040023131491645046449927660705441045935997673 / 1000000000000000000000000000000000000000000000000000000000000000)

/-- Linear factor multiplying the square in the scalar certificate. -/
noncomputable def scalarSquareLinearEightySix : ℝ := (75796622674811547443098101797869194073627257171536638122419289035909578251192053215564182736742101791257864798660568076780997 / 7812500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)

/-- Remaining nonnegative linear coefficient in the scalar certificate. -/
noncomputable def scalarLinearCoeffEightySix : ℝ := (308374704402999689850687304149986913214746713695180017965023340610724610204840714412159453650489865754649855989640890567859943 / 15625000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)

/-- Remaining positive constant in the scalar certificate. -/
noncomputable def scalarConstantEightySix : ℝ := (82456081479317995536653647174690092841607664066860249534974270816398448194767305799107518674371736106652642525715343399996533868321034736322743312835370464609297828421957573091669920695787 / 7812500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)

/-- Exact square-plus-nonnegative-linear certificate for the `n = 85` scalar
envelope.  Every coefficient on the right is nonnegative on `X ≥ 0`. -/
lemma normalized_eightySix_le_eightySixPosCap {X : ℝ} (hX : 0 ≤ X) :
    170 / (85 + X ^ 2) - 1 / (1 + X) ≤ EightySixPosCap := by
  have hXden : 0 < 1 + X := by linarith
  have hXsqden : 0 < 85 + X ^ 2 := by positivity
  have hden : 0 < (85 + X ^ 2) * (1 + X) := mul_pos hXsqden hXden
  have hg : 170 / (85 + X ^ 2) - 1 / (1 + X) =
      (-X ^ 2 + 170 * X + 85) / ((85 + X ^ 2) * (1 + X)) := by
    field_simp [hXden.ne', hXsqden.ne']
    ring
  rw [hg, div_le_iff₀ hden]
  have hfac : 0 ≤ EightySixPosCap * X + scalarSquareLinearEightySix := by
    have hmul : 0 ≤ EightySixPosCap * X :=
      mul_nonneg (by norm_num [EightySixPosCap]) hX
    have hq : 0 ≤ scalarSquareLinearEightySix := by
      norm_num [scalarSquareLinearEightySix]
    linarith
  have hprod : 0 ≤ (EightySixPosCap * X + scalarSquareLinearEightySix) *
      (X - scalarCenterEightySix) ^ 2 := mul_nonneg hfac (sq_nonneg _)
  have hlin : 0 ≤ scalarLinearCoeffEightySix * X :=
    mul_nonneg (by norm_num [scalarLinearCoeffEightySix]) hX
  have hconst : 0 ≤ scalarConstantEightySix := by
    norm_num [scalarConstantEightySix]
  have hid : EightySixPosCap * ((85 + X ^ 2) * (1 + X)) -
      (-X ^ 2 + 170 * X + 85) =
      (EightySixPosCap * X + scalarSquareLinearEightySix) *
          (X - scalarCenterEightySix) ^ 2 +
        scalarLinearCoeffEightySix * X + scalarConstantEightySix := by
    simp only [EightySixPosCap, scalarSquareLinearEightySix, scalarCenterEightySix,
      scalarLinearCoeffEightySix, scalarConstantEightySix]
    ring_nf
  have hP : 0 ≤ EightySixPosCap * ((85 + X ^ 2) * (1 + X)) -
      (-X ^ 2 + 170 * X + 85) := by
    rw [hid]
    exact add_nonneg (add_nonneg hprod hlin) hconst
  linarith

/-- Cauchy reduction for the eighty-six-entry scalar envelope. -/
lemma normalized_eightySix_le_eightySixPosCap_of_sq_sum_le {X Y : ℝ}
    (hX : 0 ≤ X) (hXY : X ^ 2 ≤ 85 * Y) :
    2 / (1 + Y) - 1 / (1 + X) ≤ EightySixPosCap := by
  have hY : 0 ≤ Y := by nlinarith [sq_nonneg X]
  have hYden : 0 < 1 + Y := by linarith
  have hXsqden : 0 < 85 + X ^ 2 := by positivity
  have hcompare : 2 / (1 + Y) ≤ 170 / (85 + X ^ 2) := by
    apply (div_le_div_iff₀ hYden hXsqden).2
    nlinarith
  exact (sub_le_sub_right hcompare (1 / (1 + X))).trans
    (normalized_eightySix_le_eightySixPosCap hX)

/-- Eighty-six-entry exponent-two absolute-coefficient cap. -/
lemma sum_abs_menuCoeff_two_le_EightySixCap {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 86) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) :
    (∑ a ∈ t, |SafeAgents.Rough.menuCoeff t 2 q a|) ≤ EightySixCap := by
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
    (A := A) (t := t) 86 (by norm_num) ht hcard hp hpsum
    (c := EightySixPosCap)
    (fun hX hXY => normalized_eightySix_le_eightySixPosCap_of_sq_sum_le hX hXY)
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
        2 * EightySixPosCap - 1 := hbound
    _ = EightySixCap := by norm_num [EightySixPosCap, EightySixCap]

/-- The eighty-six-entry cap packaged as a finite menu-mean bound. -/
lemma menuMeanBound_fin_eightySix_two_EightySixCap :
    MenuMeanBound (Fin 86) 86 2 EightySixCap := by
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_two_le_EightySixCap ht hcard hq

/-- The eighty-six-entry cap uniformly over all action types. -/
lemma universalMenuBound_eightySix_two_EightySixCap :
    UniversalMenuBound 86 2 EightySixCap := by
  classical
  intro Ar
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_two_le_EightySixCap ht hcard hq

/-- Upper bound for the sharp eighty-six-entry exponent-two constant. -/
lemma sharpMenuConstant_eightySix_two_le_EightySixCap :
    sharpMenuConstant 86 2 ≤ EightySixCap :=
  sharpMenuConstant_le_of_bound (by norm_num) universalMenuBound_eightySix_two_EightySixCap


/-! ## A matching symmetric eighty-six-entry witness -/

/-- The symmetric eighty-six-entry menu `(1, r, ..., r)`. -/
noncomputable def EightySixQOfTwo (r : ℝ) : Fin 86 → ℝ :=
  fun i => if i = 0 then 1 else r

lemma EightySixQOfTwo_pos {r : ℝ} (hr : 0 < r) : ∀ i, 0 < EightySixQOfTwo r i := by
  intro i
  by_cases h : i = 0
  · simp [EightySixQOfTwo, h]
  · simp [EightySixQOfTwo, h, hr]

lemma sum_univ_EightySix_rpow_neg_two (r : ℝ) :
    (∑ b : Fin 86, (EightySixQOfTwo r b) ^ (-2 : ℝ)) =
      1 + 85 * r ^ (-2 : ℝ) := by
  rw [Fin.sum_univ_succ]
  simp [EightySixQOfTwo, Finset.sum_const, nsmul_eq_mul]

lemma sum_univ_EightySix_rpow_neg_one (r : ℝ) :
    (∑ b : Fin 86, (EightySixQOfTwo r b) ^ (-1 : ℝ)) =
      1 + 85 * r ^ (-1 : ℝ) := by
  rw [Fin.sum_univ_succ]
  simp [EightySixQOfTwo, Finset.sum_const, nsmul_eq_mul]

noncomputable def symDenEightySix (r : ℝ) : ℝ := (r ^ 2 + 85) * (r + 85)
noncomputable def symZeroEightySix (r : ℝ) : ℝ :=
  (r ^ 3 + 170 * r ^ 2 - 85 * r) / symDenEightySix r
noncomputable def symOtherEightySix (r : ℝ) : ℝ :=
  (-r ^ 2 + 2 * r + 85) / symDenEightySix r
noncomputable def symValueEightySix (r : ℝ) : ℝ :=
  (r ^ 3 + 255 * r ^ 2 - 255 * r - 7225) / symDenEightySix r

lemma symDenEightySix_pos {r : ℝ} (hr : 0 < r) : 0 < symDenEightySix r := by
  unfold symDenEightySix
  positivity

lemma menuCoeff_EightySixQOfTwo_zero {r : ℝ} (hr : 0 < r) :
    menuCoeff (Finset.univ : Finset (Fin 86)) 2 (EightySixQOfTwo r) 0 =
      symZeroEightySix r := by
  unfold menuCoeff menuDenWeight menuNumWeight symZeroEightySix symDenEightySix
  have h12 : (1 - 2 : ℝ) = -1 := by norm_num
  have h21 : (2 - 1 : ℝ) = 1 := by norm_num
  simp only [h21, h12]
  rw [sum_univ_EightySix_rpow_neg_two, sum_univ_EightySix_rpow_neg_one]
  simp [EightySixQOfTwo]
  rw [Real.rpow_neg_one]
  field_simp [hr.ne']
  ring

lemma menuCoeff_EightySixQOfTwo_succ {r : ℝ} (hr : 0 < r) (j : Fin 85) :
    menuCoeff (Finset.univ : Finset (Fin 86)) 2 (EightySixQOfTwo r) j.succ =
      symOtherEightySix r := by
  unfold menuCoeff menuDenWeight menuNumWeight symOtherEightySix symDenEightySix
  have h12 : (1 - 2 : ℝ) = -1 := by norm_num
  have h21 : (2 - 1 : ℝ) = 1 := by norm_num
  simp only [h21, h12]
  rw [sum_univ_EightySix_rpow_neg_two, sum_univ_EightySix_rpow_neg_one]
  simp [EightySixQOfTwo, Fin.succ_ne_zero]
  rw [Real.rpow_neg_one]
  field_simp [hr.ne']
  ring

/-- In the one-positive/eighty-five-negative sign regime, the absolute sum is
`symValueEightySix`. -/
lemma coeffSum_EightySixQOfTwo_of_eleven_le {r : ℝ} (hr : 11 ≤ r) :
    (∑ a : Fin 86, |menuCoeff (Finset.univ : Finset (Fin 86)) 2
      (EightySixQOfTwo r) a|) = symValueEightySix r := by
  have hr0 : 0 < r := by linarith
  have hD := symDenEightySix_pos hr0
  have hzeroNum : 0 ≤ r ^ 3 + 170 * r ^ 2 - 85 * r := by
    have hfac : 0 ≤ r * (r ^ 2 + 170 * r - 85) := by
      apply mul_nonneg hr0.le
      nlinarith [sq_nonneg r, hr]
    nlinarith [hfac]
  have hotherNum : -r ^ 2 + 2 * r + 85 ≤ 0 := by
    have hnon : 0 ≤ (r - 11) * (r + 9) :=
      mul_nonneg (by linarith) (by linarith)
    nlinarith [hnon]
  have hzero : 0 ≤ symZeroEightySix r := div_nonneg hzeroNum hD.le
  have hother : symOtherEightySix r ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg hotherNum hD.le
  rw [Fin.sum_univ_succ]
  have h0 : |menuCoeff (Finset.univ : Finset (Fin 86)) 2
      (EightySixQOfTwo r) 0| = symZeroEightySix r := by
    rw [menuCoeff_EightySixQOfTwo_zero hr0]
    exact abs_of_nonneg hzero
  have hsucc : ∀ j : Fin 85,
      |menuCoeff (Finset.univ : Finset (Fin 86)) 2 (EightySixQOfTwo r) j.succ| =
        -symOtherEightySix r := by
    intro j
    rw [menuCoeff_EightySixQOfTwo_succ hr0 j]
    exact abs_of_nonpos hother
  rw [h0, Finset.sum_congr rfl (fun j _ => hsucc j)]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  unfold symValueEightySix symZeroEightySix symOtherEightySix
  field_simp [hD.ne']
  ring

/-- Every point in the symmetric sign regime lower-bounds every sharp
constant with budget at least 86. -/
theorem EightySixQOfTwo_le_sharpMenuConstant {K : ℕ} (hK : 86 ≤ K)
    {r : ℝ} (hr : 11 ≤ r) :
    symValueEightySix r ≤ sharpMenuConstant K 2 := by
  apply le_sharpMenuConstant_of_lowerBound (by norm_num : (1 : ℝ) ≤ 2)
  intro d hd
  have h86 : MenuMeanBound (Fin 86) 86 2 d :=
    SafeAgents.Rough.MenuNormalize.menuMeanBound_of_embedding (Fin.castLEEmb hK)
      (SafeAgents.Rough.MenuNormalize.menuMeanBound_mono_budget hK (hd (Fin K)))
  have hle := SafeAgents.Rough.Cap3.Bridge.coeffSum_le_of_menuMeanBound
    (t := (Finset.univ : Finset (Fin 86))) (by exact ⟨0, by simp⟩) (by simp)
    (q := EightySixQOfTwo r) (fun a _ => EightySixQOfTwo_pos (by linarith) a) h86
  rwa [coeffSum_EightySixQOfTwo_of_eleven_le hr] at hle

/-- The rational symmetric ratio `85 / scalarCenterEightySix`. -/
noncomputable def witnessREightySix : ℝ := (85000000000000000000000000000000000000000000000000000000000000000 / 2253985112078626595040023131491645046449927660705441045935997673)

/-- Exact absolute-coefficient-sum value at `witnessREightySix`. -/
noncomputable def witnessValueEightySix : ℝ := (633073600773102922661480784715489737750686837107919712758302127812663783974733079331047005793387451481225029475991332155155712397664378798865096210201022529448206005214805216933888476968539783 / 293120439562685921865604854978703257313736920943189343101491261196223641449684507497370589841361598777079081046021731417121457744335621201134903789798977470551793994785194783066111523031460217)

lemma witnessREightySix_eq_85_div_scalarCenterEightySix :
    witnessREightySix = 85 / scalarCenterEightySix := by
  norm_num [witnessREightySix, scalarCenterEightySix]

lemma witnessREightySix_eleven_le : 11 ≤ witnessREightySix := by
  norm_num [witnessREightySix]

lemma symValueEightySix_witnessREightySix :
    symValueEightySix witnessREightySix = witnessValueEightySix := by
  norm_num [symValueEightySix, symDenEightySix, witnessREightySix,
    witnessValueEightySix]

lemma coeffSum_witnessREightySix :
    (∑ a : Fin 86, |menuCoeff (Finset.univ : Finset (Fin 86)) 2
      (EightySixQOfTwo witnessREightySix) a|) = witnessValueEightySix := by
  rw [coeffSum_EightySixQOfTwo_of_eleven_le witnessREightySix_eleven_le]
  exact symValueEightySix_witnessREightySix

theorem witnessValueEightySix_le_sharpMenuConstant {K : ℕ} (hK : 86 ≤ K) :
    witnessValueEightySix ≤ sharpMenuConstant K 2 := by
  have h := EightySixQOfTwo_le_sharpMenuConstant hK
    (r := witnessREightySix) witnessREightySix_eleven_le
  rwa [symValueEightySix_witnessREightySix] at h

/-- Rational bracket for the eighty-six-entry sharp constant. -/
theorem sharpMenuConstant_eightySix_two_bracket :
    witnessValueEightySix ≤ sharpMenuConstant 86 2 ∧
      sharpMenuConstant 86 2 ≤ EightySixCap :=
  ⟨witnessValueEightySix_le_sharpMenuConstant (by norm_num),
    sharpMenuConstant_eightySix_two_le_EightySixCap⟩

lemma eightySix_two_bracket_width_lt_1e62 :
    0 < EightySixCap - witnessValueEightySix ∧
      EightySixCap - witnessValueEightySix < 1 / 10 ^ 62 := by
  constructor <;> norm_num [EightySixCap, witnessValueEightySix]

end SafeAgents.Rough.Cap4.EightySixTwoMergeM7
