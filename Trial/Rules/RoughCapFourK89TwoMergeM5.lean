import Trial.Rules.RoughCapFourTenTwoMerge

/-!
# Eighty-nine-entry exponent-two cap by merging negative coefficients

For at most eighty-nine entries there are at most eighty-eight negative
coefficients.  Cauchy--Schwarz and the general normalized merge reduce the
absolute coefficient sum to `176 / (88 + X²) - 1 / (1 + X)`.  The exact
square-plus-nonnegative-linear certificate below bounds this scalar envelope.
A rational symmetric witness gives an explicit rational bracket of width
strictly below `10⁻⁶²`.

All constants are exact rational numbers; the certificate itself needs no
numerical approximation.  The scalar center is the least multiple of `10⁻⁷⁰`
above the maximizing critical point, the root near `2.286287093748307` of
`X⁴ - 352X³ - 528X² - 352X + 7744 = 0`, and `EightyNinePosCap` is the least
multiple of `10⁻⁶³` above the envelope value at that center.  The residual
coefficients in the certificate are positive.  The matching symmetric witness
is taken at `r = 88 / scalarCenterEightyNine` and lies in the sign regime
`r ≥ 11`.  This is an explicit rational upper bound and an explicit rational
lower bound, not a claim that either bound is optimal.
-/

namespace SafeAgents.Rough.Cap4.EightyNineTwoMergeM5

open scoped Real
open Finset Set
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.FiniteMenuCap
open SafeAgents.Rough.Cap3.SharpBudget
open SafeAgents.Rough.Cap3.Bridge

variable {A : Type} [DecidableEq A]

/-! ## Exponent-two upper bound for `K = 89` -/

/-- Positive scalar cap for the eighty-nine-entry envelope. -/
noncomputable def EightyNinePosCap : ℝ := (791784062633355946997634928400430563536980405163893343138950003 / 500000000000000000000000000000000000000000000000000000000000000)

/-- Absolute-coefficient cap for eighty-nine entries at exponent two. -/
noncomputable def EightyNineCap : ℝ := (541784062633355946997634928400430563536980405163893343138950003 / 250000000000000000000000000000000000000000000000000000000000000)

/-- Center of the square in the exact scalar certificate. -/
noncomputable def scalarCenterEightyNine : ℝ := (457257418749661480217080710120048688115776111998220946820513310480939 / 200000000000000000000000000000000000000000000000000000000000000000000)

/-- Linear factor multiplying the square in the scalar certificate. -/
noncomputable def scalarSquareLinearEightyNine : ℝ := (491227542950184228104862255478273379496346302362465886888286150671358468449902789122330286414194900445122652986386195441943405492817 / 50000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)

/-- Remaining nonnegative linear coefficient in the scalar certificate. -/
noncomputable def scalarLinearCoeffEightyNine : ℝ := (122570029267636771767175786148419335940534130885392517866530644427743016017626513616834440087880511287697972307551606604354832165739745489 / 20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)

/-- Remaining positive constant in the scalar certificate. -/
noncomputable def scalarConstantEightyNine : ℝ := (6665697456202575760734338922139229993961915989697589800571039889959888459738651672989821133282272569118926840607013295902566888211129572303618098828181653301550412471322092873074435224597203101444651421943 / 2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)

/-- Exact square-plus-nonnegative-linear certificate for the `n = 88` scalar
envelope.  Every coefficient on the right is nonnegative on `X ≥ 0`. -/
lemma normalized_eightyNine_le_eightyNinePosCap {X : ℝ} (hX : 0 ≤ X) :
    176 / (88 + X ^ 2) - 1 / (1 + X) ≤ EightyNinePosCap := by
  have hXden : 0 < 1 + X := by linarith
  have hXsqden : 0 < 88 + X ^ 2 := by positivity
  have hden : 0 < (88 + X ^ 2) * (1 + X) := mul_pos hXsqden hXden
  have hg : 176 / (88 + X ^ 2) - 1 / (1 + X) =
      (-X ^ 2 + 176 * X + 88) / ((88 + X ^ 2) * (1 + X)) := by
    field_simp [hXden.ne', hXsqden.ne']
    ring
  rw [hg, div_le_iff₀ hden]
  have hfac : 0 ≤ EightyNinePosCap * X + scalarSquareLinearEightyNine := by
    have hmul : 0 ≤ EightyNinePosCap * X :=
      mul_nonneg (by norm_num [EightyNinePosCap]) hX
    have hq : 0 ≤ scalarSquareLinearEightyNine := by
      norm_num [scalarSquareLinearEightyNine]
    linarith
  have hprod : 0 ≤ (EightyNinePosCap * X + scalarSquareLinearEightyNine) *
      (X - scalarCenterEightyNine) ^ 2 := mul_nonneg hfac (sq_nonneg _)
  have hlin : 0 ≤ scalarLinearCoeffEightyNine * X :=
    mul_nonneg (by norm_num [scalarLinearCoeffEightyNine]) hX
  have hconst : 0 ≤ scalarConstantEightyNine := by
    norm_num [scalarConstantEightyNine]
  have hid : EightyNinePosCap * ((88 + X ^ 2) * (1 + X)) -
      (-X ^ 2 + 176 * X + 88) =
      (EightyNinePosCap * X + scalarSquareLinearEightyNine) *
          (X - scalarCenterEightyNine) ^ 2 +
        scalarLinearCoeffEightyNine * X + scalarConstantEightyNine := by
    simp only [EightyNinePosCap, scalarSquareLinearEightyNine, scalarCenterEightyNine,
      scalarLinearCoeffEightyNine, scalarConstantEightyNine]
    ring_nf
  have hP : 0 ≤ EightyNinePosCap * ((88 + X ^ 2) * (1 + X)) -
      (-X ^ 2 + 176 * X + 88) := by
    rw [hid]
    exact add_nonneg (add_nonneg hprod hlin) hconst
  linarith

/-- Cauchy reduction for the eighty-nine-entry scalar envelope. -/
lemma normalized_eightyNine_le_eightyNinePosCap_of_sq_sum_le {X Y : ℝ}
    (hX : 0 ≤ X) (hXY : X ^ 2 ≤ 88 * Y) :
    2 / (1 + Y) - 1 / (1 + X) ≤ EightyNinePosCap := by
  have hY : 0 ≤ Y := by nlinarith [sq_nonneg X]
  have hYden : 0 < 1 + Y := by linarith
  have hXsqden : 0 < 88 + X ^ 2 := by positivity
  have hcompare : 2 / (1 + Y) ≤ 176 / (88 + X ^ 2) := by
    apply (div_le_div_iff₀ hYden hXsqden).2
    nlinarith
  exact (sub_le_sub_right hcompare (1 / (1 + X))).trans
    (normalized_eightyNine_le_eightyNinePosCap hX)

/-- Eighty-nine-entry exponent-two absolute-coefficient cap. -/
lemma sum_abs_menuCoeff_two_le_EightyNineCap {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 89) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) :
    (∑ a ∈ t, |SafeAgents.Rough.menuCoeff t 2 q a|) ≤ EightyNineCap := by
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
    (A := A) (t := t) 89 (by norm_num) ht hcard hp hpsum
    (c := EightyNinePosCap)
    (fun hX hXY => normalized_eightyNine_le_eightyNinePosCap_of_sq_sum_le hX hXY)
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
        2 * EightyNinePosCap - 1 := hbound
    _ = EightyNineCap := by norm_num [EightyNinePosCap, EightyNineCap]

/-- The eighty-nine-entry cap packaged as a finite menu-mean bound. -/
lemma menuMeanBound_fin_eightyNine_two_EightyNineCap :
    MenuMeanBound (Fin 89) 89 2 EightyNineCap := by
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_two_le_EightyNineCap ht hcard hq

/-- The eighty-nine-entry cap uniformly over all action types. -/
lemma universalMenuBound_eightyNine_two_EightyNineCap :
    UniversalMenuBound 89 2 EightyNineCap := by
  classical
  intro Ar
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_two_le_EightyNineCap ht hcard hq

/-- Upper bound for the eighty-nine-entry exponent-two menu constant. -/
lemma sharpMenuConstant_eightyNine_two_le_EightyNineCap :
    sharpMenuConstant 89 2 ≤ EightyNineCap :=
  sharpMenuConstant_le_of_bound (by norm_num) universalMenuBound_eightyNine_two_EightyNineCap


/-! ## A matching symmetric eighty-nine-entry witness -/

/-- The symmetric eighty-nine-entry menu `(1, r, ..., r)`. -/
noncomputable def EightyNineQOfTwo (r : ℝ) : Fin 89 → ℝ :=
  fun i => if i = 0 then 1 else r

lemma EightyNineQOfTwo_pos {r : ℝ} (hr : 0 < r) : ∀ i, 0 < EightyNineQOfTwo r i := by
  intro i
  by_cases h : i = 0
  · simp [EightyNineQOfTwo, h]
  · simp [EightyNineQOfTwo, h, hr]

lemma sum_univ_EightyNine_rpow_neg_two (r : ℝ) :
    (∑ b : Fin 89, (EightyNineQOfTwo r b) ^ (-2 : ℝ)) =
      1 + 88 * r ^ (-2 : ℝ) := by
  rw [Fin.sum_univ_succ]
  simp [EightyNineQOfTwo, Finset.sum_const, nsmul_eq_mul]

lemma sum_univ_EightyNine_rpow_neg_one (r : ℝ) :
    (∑ b : Fin 89, (EightyNineQOfTwo r b) ^ (-1 : ℝ)) =
      1 + 88 * r ^ (-1 : ℝ) := by
  rw [Fin.sum_univ_succ]
  simp [EightyNineQOfTwo, Finset.sum_const, nsmul_eq_mul]

noncomputable def symDenEightyNine (r : ℝ) : ℝ := (r ^ 2 + 88) * (r + 88)
noncomputable def symZeroEightyNine (r : ℝ) : ℝ :=
  (r ^ 3 + 176 * r ^ 2 - 88 * r) / symDenEightyNine r
noncomputable def symOtherEightyNine (r : ℝ) : ℝ :=
  (-r ^ 2 + 2 * r + 88) / symDenEightyNine r
noncomputable def symValueEightyNine (r : ℝ) : ℝ :=
  (r ^ 3 + 264 * r ^ 2 - 264 * r - 7744) / symDenEightyNine r

lemma symDenEightyNine_pos {r : ℝ} (hr : 0 < r) : 0 < symDenEightyNine r := by
  unfold symDenEightyNine
  positivity

lemma menuCoeff_EightyNineQOfTwo_zero {r : ℝ} (hr : 0 < r) :
    menuCoeff (Finset.univ : Finset (Fin 89)) 2 (EightyNineQOfTwo r) 0 =
      symZeroEightyNine r := by
  unfold menuCoeff menuDenWeight menuNumWeight symZeroEightyNine symDenEightyNine
  have h12 : (1 - 2 : ℝ) = -1 := by norm_num
  have h21 : (2 - 1 : ℝ) = 1 := by norm_num
  simp only [h21, h12]
  rw [sum_univ_EightyNine_rpow_neg_two, sum_univ_EightyNine_rpow_neg_one]
  simp [EightyNineQOfTwo]
  rw [Real.rpow_neg_one]
  field_simp [hr.ne']
  ring

lemma menuCoeff_EightyNineQOfTwo_succ {r : ℝ} (hr : 0 < r) (j : Fin 88) :
    menuCoeff (Finset.univ : Finset (Fin 89)) 2 (EightyNineQOfTwo r) j.succ =
      symOtherEightyNine r := by
  unfold menuCoeff menuDenWeight menuNumWeight symOtherEightyNine symDenEightyNine
  have h12 : (1 - 2 : ℝ) = -1 := by norm_num
  have h21 : (2 - 1 : ℝ) = 1 := by norm_num
  simp only [h21, h12]
  rw [sum_univ_EightyNine_rpow_neg_two, sum_univ_EightyNine_rpow_neg_one]
  simp [EightyNineQOfTwo, Fin.succ_ne_zero]
  rw [Real.rpow_neg_one]
  field_simp [hr.ne']
  ring

/-- In the one-positive/eighty-eight-negative sign regime, the absolute sum is
`symValueEightyNine`. -/
lemma coeffSum_EightyNineQOfTwo_of_eleven_le {r : ℝ} (hr : 11 ≤ r) :
    (∑ a : Fin 89, |menuCoeff (Finset.univ : Finset (Fin 89)) 2
      (EightyNineQOfTwo r) a|) = symValueEightyNine r := by
  have hr0 : 0 < r := by linarith
  have hD := symDenEightyNine_pos hr0
  have hzeroNum : 0 ≤ r ^ 3 + 176 * r ^ 2 - 88 * r := by
    have hfac : 0 ≤ r * (r ^ 2 + 176 * r - 88) := by
      apply mul_nonneg hr0.le
      nlinarith [sq_nonneg r, hr]
    nlinarith [hfac]
  have hotherNum : -r ^ 2 + 2 * r + 88 ≤ 0 := by
    have hnon : 0 ≤ (r - 11) * (r + 9) :=
      mul_nonneg (by linarith) (by linarith)
    nlinarith [hnon]
  have hzero : 0 ≤ symZeroEightyNine r := div_nonneg hzeroNum hD.le
  have hother : symOtherEightyNine r ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg hotherNum hD.le
  rw [Fin.sum_univ_succ]
  have h0 : |menuCoeff (Finset.univ : Finset (Fin 89)) 2
      (EightyNineQOfTwo r) 0| = symZeroEightyNine r := by
    rw [menuCoeff_EightyNineQOfTwo_zero hr0]
    exact abs_of_nonneg hzero
  have hsucc : ∀ j : Fin 88,
      |menuCoeff (Finset.univ : Finset (Fin 89)) 2 (EightyNineQOfTwo r) j.succ| =
        -symOtherEightyNine r := by
    intro j
    rw [menuCoeff_EightyNineQOfTwo_succ hr0 j]
    exact abs_of_nonpos hother
  rw [h0, Finset.sum_congr rfl (fun j _ => hsucc j)]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  unfold symValueEightyNine symZeroEightyNine symOtherEightyNine
  field_simp [hD.ne']
  ring

/-- Every point in the symmetric sign regime lower-bounds `sharpMenuConstant K 2`
for budget at least 89. -/
theorem EightyNineQOfTwo_le_sharpMenuConstant {K : ℕ} (hK : 89 ≤ K)
    {r : ℝ} (hr : 11 ≤ r) :
    symValueEightyNine r ≤ sharpMenuConstant K 2 := by
  apply le_sharpMenuConstant_of_lowerBound (by norm_num : (1 : ℝ) ≤ 2)
  intro d hd
  have h89 : MenuMeanBound (Fin 89) 89 2 d :=
    SafeAgents.Rough.MenuNormalize.menuMeanBound_of_embedding (Fin.castLEEmb hK)
      (SafeAgents.Rough.MenuNormalize.menuMeanBound_mono_budget hK (hd (Fin K)))
  have hle := SafeAgents.Rough.Cap3.Bridge.coeffSum_le_of_menuMeanBound
    (t := (Finset.univ : Finset (Fin 89))) (by exact ⟨0, by simp⟩) (by simp)
    (q := EightyNineQOfTwo r) (fun a _ => EightyNineQOfTwo_pos (by linarith) a) h89
  rwa [coeffSum_EightyNineQOfTwo_of_eleven_le hr] at hle

/-- The rational symmetric ratio `88 / scalarCenterEightyNine`. -/
noncomputable def witnessREightyNine : ℝ := (17600000000000000000000000000000000000000000000000000000000000000000000 / 457257418749661480217080710120048688115776111998220946820513310480939)

/-- Exact absolute-coefficient-sum value at `witnessREightyNine`. -/
noncomputable def witnessValueEightyNine : ℝ := (5311582364984551634718788327459483258021361822241829633457237801213191913747167391489768327104820069246046345718161908406513890810210599892300768695057382314195221585543257615337848989759292139109873163823981 / 2450968352210040698658414813056616526957793223015978284444515704359719948431359767239827373586137729630056303578858339684294988458796471419299231304942617685804778414456742384662151010240707860890126836176019)

lemma witnessREightyNine_eq_88_div_scalarCenterEightyNine :
    witnessREightyNine = 88 / scalarCenterEightyNine := by
  norm_num [witnessREightyNine, scalarCenterEightyNine]

lemma witnessREightyNine_eleven_le : 11 ≤ witnessREightyNine := by
  norm_num [witnessREightyNine]

lemma symValueEightyNine_witnessREightyNine :
    symValueEightyNine witnessREightyNine = witnessValueEightyNine := by
  norm_num [symValueEightyNine, symDenEightyNine, witnessREightyNine,
    witnessValueEightyNine]

lemma coeffSum_witnessREightyNine :
    (∑ a : Fin 89, |menuCoeff (Finset.univ : Finset (Fin 89)) 2
      (EightyNineQOfTwo witnessREightyNine) a|) = witnessValueEightyNine := by
  rw [coeffSum_EightyNineQOfTwo_of_eleven_le witnessREightyNine_eleven_le]
  exact symValueEightyNine_witnessREightyNine

theorem witnessValueEightyNine_le_sharpMenuConstant {K : ℕ} (hK : 89 ≤ K) :
    witnessValueEightyNine ≤ sharpMenuConstant K 2 := by
  have h := EightyNineQOfTwo_le_sharpMenuConstant hK
    (r := witnessREightyNine) witnessREightyNine_eleven_le
  rwa [symValueEightyNine_witnessREightyNine] at h

/-- Explicit rational bracket for the eighty-nine-entry exponent-two constant. -/
theorem sharpMenuConstant_eightyNine_two_bracket :
    witnessValueEightyNine ≤ sharpMenuConstant 89 2 ∧
      sharpMenuConstant 89 2 ≤ EightyNineCap :=
  ⟨witnessValueEightyNine_le_sharpMenuConstant (by norm_num),
    sharpMenuConstant_eightyNine_two_le_EightyNineCap⟩

lemma eightyNine_two_bracket_width_lt_1e62 :
    0 < EightyNineCap - witnessValueEightyNine ∧
      EightyNineCap - witnessValueEightyNine < 1 / 10 ^ 62 := by
  constructor <;> norm_num [EightyNineCap, witnessValueEightyNine]

end SafeAgents.Rough.Cap4.EightyNineTwoMergeM5
