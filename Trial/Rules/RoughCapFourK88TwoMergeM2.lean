import Trial.Rules.RoughCapFourTenTwoMerge

/-!
# Eighty-eight-entry exponent-two cap by merging negative coefficients

For at most eighty-eight entries there are at most eighty-seven negative
coefficients.  Cauchy--Schwarz and the general normalized merge reduce the
absolute coefficient sum to `174 / (87 + X²) - 1 / (1 + X)`.  The exact
square-plus-nonnegative-linear certificate below bounds this scalar envelope.
A rational symmetric witness gives an explicit rational bracket of width
strictly below `10⁻⁶²`.

All constants are exact rational numbers; the certificate itself needs no
numerical approximation.  The scalar center is the least multiple of `10⁻⁷⁰`
above the maximizing critical point, the root near `2.275602460434607` of
`X⁴ - 348X³ - 522X² - 348X + 7569 = 0`, and `EightyEightPosCap` is the least
multiple of `5 · 10⁻⁶⁴` above the envelope value at that center.  The residual
coefficients in the certificate are positive.  The matching symmetric witness
is taken at `r = 87 / scalarCenterEightyEight` and lies in the sign regime
`r ≥ 11`.  This is an explicit rational upper bound and an explicit rational
lower bound, not a claim that either bound is optimal.
-/

namespace SafeAgents.Rough.Cap4.EightyEightTwoMergeM2

open scoped Real
open Finset Set
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.FiniteMenuCap
open SafeAgents.Rough.Cap3.SharpBudget
open SafeAgents.Rough.Cap3.Bridge

variable {A : Type} [DecidableEq A]

/-! ## Exponent-two upper bound for `K = 88` -/

/-- Positive scalar cap for the eighty-eight-entry envelope. -/
noncomputable def EightyEightPosCap : ℝ := (3164714586435605727502618135442440658614445113338677627220156319 / 2000000000000000000000000000000000000000000000000000000000000000)

/-- Absolute-coefficient cap for eighty-eight entries at exponent two. -/
noncomputable def EightyEightCap : ℝ := (2164714586435605727502618135442440658614445113338677627220156319 / 1000000000000000000000000000000000000000000000000000000000000000)

/-- Center of the square in the exact scalar certificate. -/
noncomputable def scalarCenterEightyEight : ℝ := (11378012302173036389734862726131118437878675438005730044740447348769869 / 5000000000000000000000000000000000000000000000000000000000000000000000)

/-- Linear factor multiplying the square in the scalar certificate. -/
noncomputable def scalarSquareLinearEightyEight : ℝ := (48919947963419789403681070605408248984638206541417466768013727595113965095888620012657286215049816174801607335257779800739346537152211 / 5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)

/-- Remaining nonnegative linear coefficient in the scalar certificate. -/
noncomputable def scalarLinearCoeffEightyEight : ℝ := (1837209706937047414494227523369173332791813659547736276020965919830458388063335766504219224142932307146764196646086611191490066259491790591077 / 50000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)

/-- Remaining positive constant in the scalar certificate. -/
noncomputable def scalarConstantEightyEight : ℝ := (2498556198733756962567911759226739468643006470989521811153946291407221615591629363021880921547219570976427243870953977002036672645411994061859768567505635826877630465200348403443447251327366930182999185214047029 / 125000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)

/-- Exact square-plus-nonnegative-linear certificate for the `n = 87` scalar
envelope.  Every coefficient on the right is nonnegative on `X ≥ 0`. -/
lemma normalized_eightyEight_le_eightyEightPosCap {X : ℝ} (hX : 0 ≤ X) :
    174 / (87 + X ^ 2) - 1 / (1 + X) ≤ EightyEightPosCap := by
  have hXden : 0 < 1 + X := by linarith
  have hXsqden : 0 < 87 + X ^ 2 := by positivity
  have hden : 0 < (87 + X ^ 2) * (1 + X) := mul_pos hXsqden hXden
  have hg : 174 / (87 + X ^ 2) - 1 / (1 + X) =
      (-X ^ 2 + 174 * X + 87) / ((87 + X ^ 2) * (1 + X)) := by
    field_simp [hXden.ne', hXsqden.ne']
    ring
  rw [hg, div_le_iff₀ hden]
  have hfac : 0 ≤ EightyEightPosCap * X + scalarSquareLinearEightyEight := by
    have hmul : 0 ≤ EightyEightPosCap * X :=
      mul_nonneg (by norm_num [EightyEightPosCap]) hX
    have hq : 0 ≤ scalarSquareLinearEightyEight := by
      norm_num [scalarSquareLinearEightyEight]
    linarith
  have hprod : 0 ≤ (EightyEightPosCap * X + scalarSquareLinearEightyEight) *
      (X - scalarCenterEightyEight) ^ 2 := mul_nonneg hfac (sq_nonneg _)
  have hlin : 0 ≤ scalarLinearCoeffEightyEight * X :=
    mul_nonneg (by norm_num [scalarLinearCoeffEightyEight]) hX
  have hconst : 0 ≤ scalarConstantEightyEight := by
    norm_num [scalarConstantEightyEight]
  have hid : EightyEightPosCap * ((87 + X ^ 2) * (1 + X)) -
      (-X ^ 2 + 174 * X + 87) =
      (EightyEightPosCap * X + scalarSquareLinearEightyEight) *
          (X - scalarCenterEightyEight) ^ 2 +
        scalarLinearCoeffEightyEight * X + scalarConstantEightyEight := by
    simp only [EightyEightPosCap, scalarSquareLinearEightyEight, scalarCenterEightyEight,
      scalarLinearCoeffEightyEight, scalarConstantEightyEight]
    ring_nf
  have hP : 0 ≤ EightyEightPosCap * ((87 + X ^ 2) * (1 + X)) -
      (-X ^ 2 + 174 * X + 87) := by
    rw [hid]
    exact add_nonneg (add_nonneg hprod hlin) hconst
  linarith

/-- Cauchy reduction for the eighty-eight-entry scalar envelope. -/
lemma normalized_eightyEight_le_eightyEightPosCap_of_sq_sum_le {X Y : ℝ}
    (hX : 0 ≤ X) (hXY : X ^ 2 ≤ 87 * Y) :
    2 / (1 + Y) - 1 / (1 + X) ≤ EightyEightPosCap := by
  have hY : 0 ≤ Y := by nlinarith [sq_nonneg X]
  have hYden : 0 < 1 + Y := by linarith
  have hXsqden : 0 < 87 + X ^ 2 := by positivity
  have hcompare : 2 / (1 + Y) ≤ 174 / (87 + X ^ 2) := by
    apply (div_le_div_iff₀ hYden hXsqden).2
    nlinarith
  exact (sub_le_sub_right hcompare (1 / (1 + X))).trans
    (normalized_eightyEight_le_eightyEightPosCap hX)

/-- Eighty-eight-entry exponent-two absolute-coefficient cap. -/
lemma sum_abs_menuCoeff_two_le_EightyEightCap {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 88) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) :
    (∑ a ∈ t, |SafeAgents.Rough.menuCoeff t 2 q a|) ≤ EightyEightCap := by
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
    (A := A) (t := t) 88 (by norm_num) ht hcard hp hpsum
    (c := EightyEightPosCap)
    (fun hX hXY => normalized_eightyEight_le_eightyEightPosCap_of_sq_sum_le hX hXY)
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
        2 * EightyEightPosCap - 1 := hbound
    _ = EightyEightCap := by norm_num [EightyEightPosCap, EightyEightCap]

/-- The eighty-eight-entry cap packaged as a finite menu-mean bound. -/
lemma menuMeanBound_fin_eightyEight_two_EightyEightCap :
    MenuMeanBound (Fin 88) 88 2 EightyEightCap := by
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_two_le_EightyEightCap ht hcard hq

/-- The eighty-eight-entry cap uniformly over all action types. -/
lemma universalMenuBound_eightyEight_two_EightyEightCap :
    UniversalMenuBound 88 2 EightyEightCap := by
  classical
  intro Ar
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_two_le_EightyEightCap ht hcard hq

/-- Upper bound for the sharp eighty-eight-entry exponent-two constant. -/
lemma sharpMenuConstant_eightyEight_two_le_EightyEightCap :
    sharpMenuConstant 88 2 ≤ EightyEightCap :=
  sharpMenuConstant_le_of_bound (by norm_num) universalMenuBound_eightyEight_two_EightyEightCap


/-! ## A matching symmetric eighty-eight-entry witness -/

/-- The symmetric eighty-eight-entry menu `(1, r, ..., r)`. -/
noncomputable def EightyEightQOfTwo (r : ℝ) : Fin 88 → ℝ :=
  fun i => if i = 0 then 1 else r

lemma EightyEightQOfTwo_pos {r : ℝ} (hr : 0 < r) : ∀ i, 0 < EightyEightQOfTwo r i := by
  intro i
  by_cases h : i = 0
  · simp [EightyEightQOfTwo, h]
  · simp [EightyEightQOfTwo, h, hr]

lemma sum_univ_EightyEight_rpow_neg_two (r : ℝ) :
    (∑ b : Fin 88, (EightyEightQOfTwo r b) ^ (-2 : ℝ)) =
      1 + 87 * r ^ (-2 : ℝ) := by
  rw [Fin.sum_univ_succ]
  simp [EightyEightQOfTwo, Finset.sum_const, nsmul_eq_mul]

lemma sum_univ_EightyEight_rpow_neg_one (r : ℝ) :
    (∑ b : Fin 88, (EightyEightQOfTwo r b) ^ (-1 : ℝ)) =
      1 + 87 * r ^ (-1 : ℝ) := by
  rw [Fin.sum_univ_succ]
  simp [EightyEightQOfTwo, Finset.sum_const, nsmul_eq_mul]

noncomputable def symDenEightyEight (r : ℝ) : ℝ := (r ^ 2 + 87) * (r + 87)
noncomputable def symZeroEightyEight (r : ℝ) : ℝ :=
  (r ^ 3 + 174 * r ^ 2 - 87 * r) / symDenEightyEight r
noncomputable def symOtherEightyEight (r : ℝ) : ℝ :=
  (-r ^ 2 + 2 * r + 87) / symDenEightyEight r
noncomputable def symValueEightyEight (r : ℝ) : ℝ :=
  (r ^ 3 + 261 * r ^ 2 - 261 * r - 7569) / symDenEightyEight r

lemma symDenEightyEight_pos {r : ℝ} (hr : 0 < r) : 0 < symDenEightyEight r := by
  unfold symDenEightyEight
  positivity

lemma menuCoeff_EightyEightQOfTwo_zero {r : ℝ} (hr : 0 < r) :
    menuCoeff (Finset.univ : Finset (Fin 88)) 2 (EightyEightQOfTwo r) 0 =
      symZeroEightyEight r := by
  unfold menuCoeff menuDenWeight menuNumWeight symZeroEightyEight symDenEightyEight
  have h12 : (1 - 2 : ℝ) = -1 := by norm_num
  have h21 : (2 - 1 : ℝ) = 1 := by norm_num
  simp only [h21, h12]
  rw [sum_univ_EightyEight_rpow_neg_two, sum_univ_EightyEight_rpow_neg_one]
  simp [EightyEightQOfTwo]
  rw [Real.rpow_neg_one]
  field_simp [hr.ne']
  ring

lemma menuCoeff_EightyEightQOfTwo_succ {r : ℝ} (hr : 0 < r) (j : Fin 87) :
    menuCoeff (Finset.univ : Finset (Fin 88)) 2 (EightyEightQOfTwo r) j.succ =
      symOtherEightyEight r := by
  unfold menuCoeff menuDenWeight menuNumWeight symOtherEightyEight symDenEightyEight
  have h12 : (1 - 2 : ℝ) = -1 := by norm_num
  have h21 : (2 - 1 : ℝ) = 1 := by norm_num
  simp only [h21, h12]
  rw [sum_univ_EightyEight_rpow_neg_two, sum_univ_EightyEight_rpow_neg_one]
  simp [EightyEightQOfTwo, Fin.succ_ne_zero]
  rw [Real.rpow_neg_one]
  field_simp [hr.ne']
  ring

/-- In the one-positive/eighty-seven-negative sign regime, the absolute sum is
`symValueEightyEight`. -/
lemma coeffSum_EightyEightQOfTwo_of_eleven_le {r : ℝ} (hr : 11 ≤ r) :
    (∑ a : Fin 88, |menuCoeff (Finset.univ : Finset (Fin 88)) 2
      (EightyEightQOfTwo r) a|) = symValueEightyEight r := by
  have hr0 : 0 < r := by linarith
  have hD := symDenEightyEight_pos hr0
  have hzeroNum : 0 ≤ r ^ 3 + 174 * r ^ 2 - 87 * r := by
    have hfac : 0 ≤ r * (r ^ 2 + 174 * r - 87) := by
      apply mul_nonneg hr0.le
      nlinarith [sq_nonneg r, hr]
    nlinarith [hfac]
  have hotherNum : -r ^ 2 + 2 * r + 87 ≤ 0 := by
    have hnon : 0 ≤ (r - 11) * (r + 9) :=
      mul_nonneg (by linarith) (by linarith)
    nlinarith [hnon]
  have hzero : 0 ≤ symZeroEightyEight r := div_nonneg hzeroNum hD.le
  have hother : symOtherEightyEight r ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg hotherNum hD.le
  rw [Fin.sum_univ_succ]
  have h0 : |menuCoeff (Finset.univ : Finset (Fin 88)) 2
      (EightyEightQOfTwo r) 0| = symZeroEightyEight r := by
    rw [menuCoeff_EightyEightQOfTwo_zero hr0]
    exact abs_of_nonneg hzero
  have hsucc : ∀ j : Fin 87,
      |menuCoeff (Finset.univ : Finset (Fin 88)) 2 (EightyEightQOfTwo r) j.succ| =
        -symOtherEightyEight r := by
    intro j
    rw [menuCoeff_EightyEightQOfTwo_succ hr0 j]
    exact abs_of_nonpos hother
  rw [h0, Finset.sum_congr rfl (fun j _ => hsucc j)]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  unfold symValueEightyEight symZeroEightyEight symOtherEightyEight
  field_simp [hD.ne']
  ring

/-- Every point in the symmetric sign regime lower-bounds every sharp
constant with budget at least 88. -/
theorem EightyEightQOfTwo_le_sharpMenuConstant {K : ℕ} (hK : 88 ≤ K)
    {r : ℝ} (hr : 11 ≤ r) :
    symValueEightyEight r ≤ sharpMenuConstant K 2 := by
  apply le_sharpMenuConstant_of_lowerBound (by norm_num : (1 : ℝ) ≤ 2)
  intro d hd
  have h88 : MenuMeanBound (Fin 88) 88 2 d :=
    SafeAgents.Rough.MenuNormalize.menuMeanBound_of_embedding (Fin.castLEEmb hK)
      (SafeAgents.Rough.MenuNormalize.menuMeanBound_mono_budget hK (hd (Fin K)))
  have hle := SafeAgents.Rough.Cap3.Bridge.coeffSum_le_of_menuMeanBound
    (t := (Finset.univ : Finset (Fin 88))) (by exact ⟨0, by simp⟩) (by simp)
    (q := EightyEightQOfTwo r) (fun a _ => EightyEightQOfTwo_pos (by linarith) a) h88
  rwa [coeffSum_EightyEightQOfTwo_of_eleven_le hr] at hle

/-- The rational symmetric ratio `87 / scalarCenterEightyEight`. -/
noncomputable def witnessREightyEight : ℝ := (435000000000000000000000000000000000000000000000000000000000000000000000 / 11378012302173036389734862726131118437878675438005730044740447348769869)

/-- Exact absolute-coefficient-sum value at `witnessREightyEight`. -/
noncomputable def witnessValueEightyEight : ℝ := (81701654852419105892533358269923804090936408960827424190455359261559455199200063672567178027984953331021610287095944596883919405754789750235556721039759006663889701603496253962831184134127467531197477712976338091 / 37742460537002301102697709339171179116517806785717532974703726546107293974406938251270279412442517035314841309525257646448192594012135026992833278960240993336110298396503746037168815865872532468802522287023661909)

lemma witnessREightyEight_eq_87_div_scalarCenterEightyEight :
    witnessREightyEight = 87 / scalarCenterEightyEight := by
  norm_num [witnessREightyEight, scalarCenterEightyEight]

lemma witnessREightyEight_eleven_le : 11 ≤ witnessREightyEight := by
  norm_num [witnessREightyEight]

lemma symValueEightyEight_witnessREightyEight :
    symValueEightyEight witnessREightyEight = witnessValueEightyEight := by
  norm_num [symValueEightyEight, symDenEightyEight, witnessREightyEight,
    witnessValueEightyEight]

lemma coeffSum_witnessREightyEight :
    (∑ a : Fin 88, |menuCoeff (Finset.univ : Finset (Fin 88)) 2
      (EightyEightQOfTwo witnessREightyEight) a|) = witnessValueEightyEight := by
  rw [coeffSum_EightyEightQOfTwo_of_eleven_le witnessREightyEight_eleven_le]
  exact symValueEightyEight_witnessREightyEight

theorem witnessValueEightyEight_le_sharpMenuConstant {K : ℕ} (hK : 88 ≤ K) :
    witnessValueEightyEight ≤ sharpMenuConstant K 2 := by
  have h := EightyEightQOfTwo_le_sharpMenuConstant hK
    (r := witnessREightyEight) witnessREightyEight_eleven_le
  rwa [symValueEightyEight_witnessREightyEight] at h

/-- Rational bracket for the eighty-eight-entry sharp constant. -/
theorem sharpMenuConstant_eightyEight_two_bracket :
    witnessValueEightyEight ≤ sharpMenuConstant 88 2 ∧
      sharpMenuConstant 88 2 ≤ EightyEightCap :=
  ⟨witnessValueEightyEight_le_sharpMenuConstant (by norm_num),
    sharpMenuConstant_eightyEight_two_le_EightyEightCap⟩

lemma eightyEight_two_bracket_width_lt_1e62 :
    0 < EightyEightCap - witnessValueEightyEight ∧
      EightyEightCap - witnessValueEightyEight < 1 / 10 ^ 62 := by
  constructor <;> norm_num [EightyEightCap, witnessValueEightyEight]

end SafeAgents.Rough.Cap4.EightyEightTwoMergeM2
