import Trial.Rules.RoughCapFourTenTwoMerge

/-!
# Ninety-two-entry exponent-two cap by merging negative coefficients

For at most ninety-two entries there are at most ninety-one negative
coefficients.  Cauchy--Schwarz and the general normalized merge reduce the
absolute coefficient sum to `182 / (91 + X²) - 1 / (1 + X)`.  The exact
square-plus-nonnegative-linear certificate below bounds this scalar envelope.
A rational symmetric witness gives an explicit rational bracket of width
strictly below `10⁻⁶²`.

All constants are exact rational numbers; the certificate itself needs no
numerical approximation.  The scalar center is the truncation to `10⁻⁷⁰` of
the maximizing critical point, the root near `2.3178632576601569` of
`X⁴ - 364X³ - 546X² - 364X + 8281 = 0`, and `NinetyTwoPosCap` is the least
multiple of `10⁻⁶⁵` above the envelope value at that center.  The residual
coefficients in the certificate are positive.  The matching symmetric witness
is taken at `r = 91 / scalarCenterNinetyTwo` and lies in the sign regime
`r ≥ 11`.  This is an explicit rational upper bound and an explicit rational
lower bound, not a claim that either bound is optimal.
-/

namespace SafeAgents.Rough.Cap4.NinetyTwoTwoMergeM2

open scoped Real
open Finset Set
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.FiniteMenuCap
open SafeAgents.Rough.Cap3.SharpBudget
open SafeAgents.Rough.Cap3.Bridge

variable {A : Type} [DecidableEq A]

/-! ## Exponent-two upper bound for `K = 92` -/

/-- Positive scalar cap for the ninety-two-entry envelope. -/
noncomputable def NinetyTwoPosCap : ℝ := (158710693410629468185426728350706075898091900173128645126339491507 / 100000000000000000000000000000000000000000000000000000000000000000)

/-- Absolute-coefficient cap for ninety-two entries at exponent two. -/
noncomputable def NinetyTwoCap : ℝ := (108710693410629468185426728350706075898091900173128645126339491507 / 50000000000000000000000000000000000000000000000000000000000000000)

/-- Center of the square in the exact scalar certificate. -/
noncomputable def scalarCenterNinetyTwo : ℝ := (11589316288300784418043884429702036665211235626317762011735887450050753 / 5000000000000000000000000000000000000000000000000000000000000000000000)

/-- Linear factor multiplying the square in the scalar certificate. -/
noncomputable def scalarSquareLinearNinetyTwo : ℝ := (2486125157797893741992568155851897848697413922374752889051159458514513425274025646383954338408125575923167869665445434942479995362454771 / 250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)

/-- Remaining nonnegative linear coefficient in the scalar certificate. -/
noncomputable def scalarLinearCoeffNinetyTwo : ℝ := (813287233785167001417852935376968722876873178295500881233008847261627888720131951729155743283913531886004773676826401657286506128463850977689 / 2500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)

/-- Remaining positive constant in the scalar certificate. -/
noncomputable def scalarConstantNinetyTwo : ℝ := (1104772866491263893223611093016420010016218888344995895522828319885641945286476058117283915224924065618795733491986570484632984720282818417580964621311570655081807279131976325317114382204776489577169689426450061 / 6250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)

/-- Exact square-plus-nonnegative-linear certificate for the `n = 91` scalar
envelope.  Every coefficient on the right is nonnegative on `X ≥ 0`. -/
lemma normalized_ninetytwo_le_ninetyTwoPosCap {X : ℝ} (hX : 0 ≤ X) :
    182 / (91 + X ^ 2) - 1 / (1 + X) ≤ NinetyTwoPosCap := by
  have hXden : 0 < 1 + X := by linarith
  have hXsqden : 0 < 91 + X ^ 2 := by positivity
  have hden : 0 < (91 + X ^ 2) * (1 + X) := mul_pos hXsqden hXden
  have hg : 182 / (91 + X ^ 2) - 1 / (1 + X) =
      (-X ^ 2 + 182 * X + 91) / ((91 + X ^ 2) * (1 + X)) := by
    field_simp [hXden.ne', hXsqden.ne']
    ring
  rw [hg, div_le_iff₀ hden]
  have hfac : 0 ≤ NinetyTwoPosCap * X + scalarSquareLinearNinetyTwo := by
    have hmul : 0 ≤ NinetyTwoPosCap * X :=
      mul_nonneg (by norm_num [NinetyTwoPosCap]) hX
    have hq : 0 ≤ scalarSquareLinearNinetyTwo := by
      norm_num [scalarSquareLinearNinetyTwo]
    linarith
  have hprod : 0 ≤ (NinetyTwoPosCap * X + scalarSquareLinearNinetyTwo) *
      (X - scalarCenterNinetyTwo) ^ 2 := mul_nonneg hfac (sq_nonneg _)
  have hlin : 0 ≤ scalarLinearCoeffNinetyTwo * X :=
    mul_nonneg (by norm_num [scalarLinearCoeffNinetyTwo]) hX
  have hconst : 0 ≤ scalarConstantNinetyTwo := by
    norm_num [scalarConstantNinetyTwo]
  have hid : NinetyTwoPosCap * ((91 + X ^ 2) * (1 + X)) -
      (-X ^ 2 + 182 * X + 91) =
      (NinetyTwoPosCap * X + scalarSquareLinearNinetyTwo) *
          (X - scalarCenterNinetyTwo) ^ 2 +
        scalarLinearCoeffNinetyTwo * X + scalarConstantNinetyTwo := by
    simp only [NinetyTwoPosCap, scalarSquareLinearNinetyTwo,
      scalarCenterNinetyTwo, scalarLinearCoeffNinetyTwo,
      scalarConstantNinetyTwo]
    ring_nf
  have hP : 0 ≤ NinetyTwoPosCap * ((91 + X ^ 2) * (1 + X)) -
      (-X ^ 2 + 182 * X + 91) := by
    rw [hid]
    exact add_nonneg (add_nonneg hprod hlin) hconst
  linarith

/-- Cauchy reduction for the ninety-two-entry scalar envelope. -/
lemma normalized_ninetytwo_le_ninetyTwoPosCap_of_sq_sum_le {X Y : ℝ}
    (hX : 0 ≤ X) (hXY : X ^ 2 ≤ 91 * Y) :
    2 / (1 + Y) - 1 / (1 + X) ≤ NinetyTwoPosCap := by
  have hY : 0 ≤ Y := by nlinarith [sq_nonneg X]
  have hYden : 0 < 1 + Y := by linarith
  have hXsqden : 0 < 91 + X ^ 2 := by positivity
  have hcompare : 2 / (1 + Y) ≤ 182 / (91 + X ^ 2) := by
    apply (div_le_div_iff₀ hYden hXsqden).2
    nlinarith
  exact (sub_le_sub_right hcompare (1 / (1 + X))).trans
    (normalized_ninetytwo_le_ninetyTwoPosCap hX)

/-- Ninety-two-entry exponent-two absolute-coefficient cap. -/
lemma sum_abs_menuCoeff_two_le_NinetyTwoCap {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 92) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) :
    (∑ a ∈ t, |SafeAgents.Rough.menuCoeff t 2 q a|) ≤ NinetyTwoCap := by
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
    (A := A) (t := t) 92 (by norm_num) ht hcard hp hpsum
    (c := NinetyTwoPosCap)
    (fun hX hXY => normalized_ninetytwo_le_ninetyTwoPosCap_of_sq_sum_le hX hXY)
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
        2 * NinetyTwoPosCap - 1 := hbound
    _ = NinetyTwoCap := by norm_num [NinetyTwoPosCap, NinetyTwoCap]

/-- The ninety-two-entry cap packaged as a finite menu-mean bound. -/
lemma menuMeanBound_fin_ninetytwo_two_NinetyTwoCap :
    MenuMeanBound (Fin 92) 92 2 NinetyTwoCap := by
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_two_le_NinetyTwoCap ht hcard hq

/-- The ninety-two-entry cap uniformly over all action types. -/
lemma universalMenuBound_ninetytwo_two_NinetyTwoCap :
    UniversalMenuBound 92 2 NinetyTwoCap := by
  classical
  intro Ar
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_two_le_NinetyTwoCap ht hcard hq

/-- Upper bound for the ninety-two-entry exponent-two menu constant. -/
lemma sharpMenuConstant_ninetytwo_two_le_NinetyTwoCap :
    sharpMenuConstant 92 2 ≤ NinetyTwoCap :=
  sharpMenuConstant_le_of_bound (by norm_num) universalMenuBound_ninetytwo_two_NinetyTwoCap


/-! ## A matching symmetric ninety-two-entry witness -/

/-- The symmetric ninety-two-entry menu `(1, r, ..., r)`. -/
noncomputable def NinetyTwoQOfTwo (r : ℝ) : Fin 92 → ℝ :=
  fun i => if i = 0 then 1 else r

lemma NinetyTwoQOfTwo_pos {r : ℝ} (hr : 0 < r) : ∀ i, 0 < NinetyTwoQOfTwo r i := by
  intro i
  by_cases h : i = 0
  · simp [NinetyTwoQOfTwo, h]
  · simp [NinetyTwoQOfTwo, h, hr]

lemma sum_univ_NinetyTwo_rpow_neg_two (r : ℝ) :
    (∑ b : Fin 92, (NinetyTwoQOfTwo r b) ^ (-2 : ℝ)) =
      1 + 91 * r ^ (-2 : ℝ) := by
  rw [Fin.sum_univ_succ]
  simp [NinetyTwoQOfTwo, Finset.sum_const, nsmul_eq_mul]

lemma sum_univ_NinetyTwo_rpow_neg_one (r : ℝ) :
    (∑ b : Fin 92, (NinetyTwoQOfTwo r b) ^ (-1 : ℝ)) =
      1 + 91 * r ^ (-1 : ℝ) := by
  rw [Fin.sum_univ_succ]
  simp [NinetyTwoQOfTwo, Finset.sum_const, nsmul_eq_mul]

noncomputable def symDenNinetyTwo (r : ℝ) : ℝ := (r ^ 2 + 91) * (r + 91)
noncomputable def symZeroNinetyTwo (r : ℝ) : ℝ :=
  (r ^ 3 + 182 * r ^ 2 - 91 * r) / symDenNinetyTwo r
noncomputable def symOtherNinetyTwo (r : ℝ) : ℝ :=
  (-r ^ 2 + 2 * r + 91) / symDenNinetyTwo r
noncomputable def symValueNinetyTwo (r : ℝ) : ℝ :=
  (r ^ 3 + 273 * r ^ 2 - 273 * r - 8281) / symDenNinetyTwo r

lemma symDenNinetyTwo_pos {r : ℝ} (hr : 0 < r) : 0 < symDenNinetyTwo r := by
  unfold symDenNinetyTwo
  positivity

lemma menuCoeff_NinetyTwoQOfTwo_zero {r : ℝ} (hr : 0 < r) :
    menuCoeff (Finset.univ : Finset (Fin 92)) 2 (NinetyTwoQOfTwo r) 0 =
      symZeroNinetyTwo r := by
  unfold menuCoeff menuDenWeight menuNumWeight symZeroNinetyTwo symDenNinetyTwo
  have h12 : (1 - 2 : ℝ) = -1 := by norm_num
  have h21 : (2 - 1 : ℝ) = 1 := by norm_num
  simp only [h21, h12]
  rw [sum_univ_NinetyTwo_rpow_neg_two, sum_univ_NinetyTwo_rpow_neg_one]
  simp [NinetyTwoQOfTwo]
  rw [Real.rpow_neg_one]
  field_simp [hr.ne']
  ring

lemma menuCoeff_NinetyTwoQOfTwo_succ {r : ℝ} (hr : 0 < r) (j : Fin 91) :
    menuCoeff (Finset.univ : Finset (Fin 92)) 2 (NinetyTwoQOfTwo r) j.succ =
      symOtherNinetyTwo r := by
  unfold menuCoeff menuDenWeight menuNumWeight symOtherNinetyTwo symDenNinetyTwo
  have h12 : (1 - 2 : ℝ) = -1 := by norm_num
  have h21 : (2 - 1 : ℝ) = 1 := by norm_num
  simp only [h21, h12]
  rw [sum_univ_NinetyTwo_rpow_neg_two, sum_univ_NinetyTwo_rpow_neg_one]
  simp [NinetyTwoQOfTwo, Fin.succ_ne_zero]
  rw [Real.rpow_neg_one]
  field_simp [hr.ne']
  ring

/-- In the one-positive/ninety-one-negative sign regime, the absolute sum is
`symValueNinetyTwo`. -/
lemma coeffSum_NinetyTwoQOfTwo_of_eleven_le {r : ℝ} (hr : 11 ≤ r) :
    (∑ a : Fin 92, |menuCoeff (Finset.univ : Finset (Fin 92)) 2
      (NinetyTwoQOfTwo r) a|) = symValueNinetyTwo r := by
  have hr0 : 0 < r := by linarith
  have hD := symDenNinetyTwo_pos hr0
  have hzeroNum : 0 ≤ r ^ 3 + 182 * r ^ 2 - 91 * r := by
    have hfac : 0 ≤ r * (r ^ 2 + 182 * r - 91) := by
      apply mul_nonneg hr0.le
      nlinarith [sq_nonneg r, hr]
    nlinarith [hfac]
  have hotherNum : -r ^ 2 + 2 * r + 91 ≤ 0 := by
    have hnon : 0 ≤ (r - 11) * (r + 9) :=
      mul_nonneg (by linarith) (by linarith)
    nlinarith [hnon]
  have hzero : 0 ≤ symZeroNinetyTwo r := div_nonneg hzeroNum hD.le
  have hother : symOtherNinetyTwo r ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg hotherNum hD.le
  rw [Fin.sum_univ_succ]
  have h0 : |menuCoeff (Finset.univ : Finset (Fin 92)) 2
      (NinetyTwoQOfTwo r) 0| = symZeroNinetyTwo r := by
    rw [menuCoeff_NinetyTwoQOfTwo_zero hr0]
    exact abs_of_nonneg hzero
  have hsucc : ∀ j : Fin 91,
      |menuCoeff (Finset.univ : Finset (Fin 92)) 2
        (NinetyTwoQOfTwo r) j.succ| = -symOtherNinetyTwo r := by
    intro j
    rw [menuCoeff_NinetyTwoQOfTwo_succ hr0 j]
    exact abs_of_nonpos hother
  rw [h0, Finset.sum_congr rfl (fun j _ => hsucc j)]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  unfold symValueNinetyTwo symZeroNinetyTwo symOtherNinetyTwo
  field_simp [hD.ne']
  ring

/-- Every point in the symmetric sign regime lower-bounds `sharpMenuConstant K 2`
for budget at least 92. -/
theorem NinetyTwoQOfTwo_le_sharpMenuConstant {K : ℕ} (hK : 92 ≤ K)
    {r : ℝ} (hr : 11 ≤ r) :
    symValueNinetyTwo r ≤ sharpMenuConstant K 2 := by
  apply le_sharpMenuConstant_of_lowerBound (by norm_num : (1 : ℝ) ≤ 2)
  intro d hd
  have h92 : MenuMeanBound (Fin 92) 92 2 d :=
    SafeAgents.Rough.MenuNormalize.menuMeanBound_of_embedding (Fin.castLEEmb hK)
      (SafeAgents.Rough.MenuNormalize.menuMeanBound_mono_budget hK (hd (Fin K)))
  have hle := SafeAgents.Rough.Cap3.Bridge.coeffSum_le_of_menuMeanBound
    (t := (Finset.univ : Finset (Fin 92))) (by exact ⟨0, by simp⟩) (by simp)
    (q := NinetyTwoQOfTwo r) (fun a _ => NinetyTwoQOfTwo_pos (by linarith) a) h92
  rwa [coeffSum_NinetyTwoQOfTwo_of_eleven_le hr] at hle

/-- The rational symmetric ratio `91 / scalarCenterNinetyTwo`. -/
noncomputable def witnessRNinetyTwo : ℝ := (5000000000000000000000000000000000000000000000000000000000000000000000 / 127355124047261367231251477249472930386936655234261121008086675275283)

/-- Exact absolute-coefficient-sum value at `witnessRNinetyTwo`. -/
noncomputable def witnessValueNinetyTwo : ℝ := (954953985901383873931971063223584931862979196816461899928806334463601838794123175512317295180452435534689713607933030237343655589649931975565690880589058478915451589360618640863992856921647959416933987427161453 / 439218054793499637053239835449255129465714931103658107926062079093502838157187500828558269830933815542873587781408742840696919631064103643444309119410941521084548410639381359136007143078352040583066012572838547)

lemma witnessRNinetyTwo_eq_91_div_scalarCenterNinetyTwo :
    witnessRNinetyTwo = 91 / scalarCenterNinetyTwo := by
  norm_num [witnessRNinetyTwo, scalarCenterNinetyTwo]

lemma witnessRNinetyTwo_eleven_le : 11 ≤ witnessRNinetyTwo := by
  norm_num [witnessRNinetyTwo]

lemma symValueNinetyTwo_witnessRNinetyTwo :
    symValueNinetyTwo witnessRNinetyTwo = witnessValueNinetyTwo := by
  norm_num [symValueNinetyTwo, symDenNinetyTwo, witnessRNinetyTwo,
    witnessValueNinetyTwo]

lemma coeffSum_witnessRNinetyTwo :
    (∑ a : Fin 92, |menuCoeff (Finset.univ : Finset (Fin 92)) 2
      (NinetyTwoQOfTwo witnessRNinetyTwo) a|) = witnessValueNinetyTwo := by
  rw [coeffSum_NinetyTwoQOfTwo_of_eleven_le witnessRNinetyTwo_eleven_le]
  exact symValueNinetyTwo_witnessRNinetyTwo

theorem witnessValueNinetyTwo_le_sharpMenuConstant {K : ℕ} (hK : 92 ≤ K) :
    witnessValueNinetyTwo ≤ sharpMenuConstant K 2 := by
  have h := NinetyTwoQOfTwo_le_sharpMenuConstant hK
    (r := witnessRNinetyTwo) witnessRNinetyTwo_eleven_le
  rwa [symValueNinetyTwo_witnessRNinetyTwo] at h

/-- Explicit rational bracket for the ninety-two-entry exponent-two constant. -/
theorem sharpMenuConstant_ninetytwo_two_bracket :
    witnessValueNinetyTwo ≤ sharpMenuConstant 92 2 ∧
      sharpMenuConstant 92 2 ≤ NinetyTwoCap :=
  ⟨witnessValueNinetyTwo_le_sharpMenuConstant (by norm_num),
    sharpMenuConstant_ninetytwo_two_le_NinetyTwoCap⟩

lemma ninetytwo_two_bracket_width_lt_1e62 :
    0 < NinetyTwoCap - witnessValueNinetyTwo ∧
      NinetyTwoCap - witnessValueNinetyTwo < 1 / 10 ^ 62 := by
  constructor <;> norm_num [NinetyTwoCap, witnessValueNinetyTwo]

end SafeAgents.Rough.Cap4.NinetyTwoTwoMergeM2
