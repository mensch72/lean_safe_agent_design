import Trial.Rules.RoughCapFourEighteenTwoMerge

/-!
# Nineteen-entry exponent-two cap by merging negative coefficients

For at most nineteen entries there are at most eighteen negative coefficients.
Cauchy--Schwarz and the general normalized merge reduce the absolute
coefficient sum to `36 / (18 + X²) - 1 / (1 + X)`.  The exact
square-plus-nonnegative-linear certificate below bounds this scalar envelope.
A rational symmetric witness gives a sharp-constant bracket of width below
`10⁻³⁰`.

The maximizing critical point satisfies
`X⁴ - 72X³ - 108X² - 72X + 324 = 0`.  The rational center used below is a
35-digit truncation of its relevant positive root; all subsequent constants
are exact rational numbers, and the certificate itself needs no numerical
approximation.
-/

namespace SafeAgents.Rough.Cap4.NineteenTwoMergeM4

open scoped Real
open Finset Set
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.FiniteMenuCap
open SafeAgents.Rough.Cap3.SharpBudget
open SafeAgents.Rough.Cap3.Bridge

variable {A : Type} [DecidableEq A]

/-! ## Exponent-two upper bound for `K = 19` -/

/-- Positive scalar cap for the nineteen-entry envelope. -/
noncomputable def NineteenPosCap : ℝ := (1747549647578378310006395710373 / 1250000000000000000000000000000)

/-- Absolute-coefficient cap for nineteen entries at exponent two. -/
noncomputable def NineteenCap : ℝ := (1122549647578378310006395710373 / 625000000000000000000000000000)

/-- Center of the square in the exact scalar certificate. -/
noncomputable def scalarCenterNineteen : ℝ := (28355378172448713251284902738052223 / 25000000000000000000000000000000000)

/-- Linear factor multiplying the square in the scalar certificate. -/
noncomputable def scalarSquareLinearNineteen : ℝ := (87021801726944118549940228574235631163516043838503186704456809179 / 15625000000000000000000000000000000000000000000000000000000000000)

/-- Remaining nonnegative linear coefficient in the scalar certificate. -/
noncomputable def scalarLinearCoeffNineteen : ℝ := (2546615710835310050346772363424094598817553684996473758322440143264751 / 781250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)

/-- Remaining positive constant in the scalar certificate. -/
noncomputable def scalarConstantNineteen : ℝ := (18204640337920642178797369259242281507336365081923217017755183752548668251488270497448795463203348969509 / 9765625000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)

/-- Exact square-plus-nonnegative-linear certificate for the `n = 18` scalar
envelope.  Every coefficient on the right is nonnegative on `X ≥ 0`. -/
lemma normalized_nineteen_le_nineteenPosCap {X : ℝ} (hX : 0 ≤ X) :
    36 / (18 + X ^ 2) - 1 / (1 + X) ≤ NineteenPosCap := by
  have hXden : 0 < 1 + X := by linarith
  have hXsqden : 0 < 18 + X ^ 2 := by positivity
  have hden : 0 < (18 + X ^ 2) * (1 + X) := mul_pos hXsqden hXden
  have hg : 36 / (18 + X ^ 2) - 1 / (1 + X) =
      (-X ^ 2 + 36 * X + 18) / ((18 + X ^ 2) * (1 + X)) := by
    field_simp [hXden.ne', hXsqden.ne']
    ring
  rw [hg, div_le_iff₀ hden]
  have hfac : 0 ≤ NineteenPosCap * X + scalarSquareLinearNineteen := by
    have hmul : 0 ≤ NineteenPosCap * X :=
      mul_nonneg (by norm_num [NineteenPosCap]) hX
    have hq : 0 ≤ scalarSquareLinearNineteen := by
      norm_num [scalarSquareLinearNineteen]
    linarith
  have hprod : 0 ≤ (NineteenPosCap * X + scalarSquareLinearNineteen) *
      (X - scalarCenterNineteen) ^ 2 := mul_nonneg hfac (sq_nonneg _)
  have hlin : 0 ≤ scalarLinearCoeffNineteen * X :=
    mul_nonneg (by norm_num [scalarLinearCoeffNineteen]) hX
  have hconst : 0 ≤ scalarConstantNineteen := by
    norm_num [scalarConstantNineteen]
  have hid : NineteenPosCap * ((18 + X ^ 2) * (1 + X)) -
      (-X ^ 2 + 36 * X + 18) =
      (NineteenPosCap * X + scalarSquareLinearNineteen) *
          (X - scalarCenterNineteen) ^ 2 +
        scalarLinearCoeffNineteen * X + scalarConstantNineteen := by
    simp only [NineteenPosCap, scalarSquareLinearNineteen, scalarCenterNineteen,
      scalarLinearCoeffNineteen, scalarConstantNineteen]
    ring
  have hP : 0 ≤ NineteenPosCap * ((18 + X ^ 2) * (1 + X)) -
      (-X ^ 2 + 36 * X + 18) := by
    rw [hid]
    exact add_nonneg (add_nonneg hprod hlin) hconst
  linarith

/-- Cauchy reduction for the nineteen-entry scalar envelope. -/
lemma normalized_nineteen_le_nineteenPosCap_of_sq_sum_le {X Y : ℝ}
    (hX : 0 ≤ X) (hXY : X ^ 2 ≤ 18 * Y) :
    2 / (1 + Y) - 1 / (1 + X) ≤ NineteenPosCap := by
  have hY : 0 ≤ Y := by nlinarith [sq_nonneg X]
  have hYden : 0 < 1 + Y := by linarith
  have hXsqden : 0 < 18 + X ^ 2 := by positivity
  have hcompare : 2 / (1 + Y) ≤ 36 / (18 + X ^ 2) := by
    apply (div_le_div_iff₀ hYden hXsqden).2
    nlinarith
  exact (sub_le_sub_right hcompare (1 / (1 + X))).trans
    (normalized_nineteen_le_nineteenPosCap hX)

/-- Nineteen-entry exponent-two absolute-coefficient cap. -/
lemma sum_abs_menuCoeff_two_le_nineteenCap {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 19) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) :
    (∑ a ∈ t, |SafeAgents.Rough.menuCoeff t 2 q a|) ≤ NineteenCap := by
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
    (A := A) (t := t) 19 (by norm_num) ht hcard hp hpsum
    (c := NineteenPosCap)
    (fun hX hXY => normalized_nineteen_le_nineteenPosCap_of_sq_sum_le hX hXY)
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
        2 * NineteenPosCap - 1 := hbound
    _ = NineteenCap := by norm_num [NineteenPosCap, NineteenCap]

/-- The nineteen-entry cap packaged as a finite menu-mean bound. -/
lemma menuMeanBound_fin_nineteen_two_nineteenCap :
    MenuMeanBound (Fin 19) 19 2 NineteenCap := by
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_two_le_nineteenCap ht hcard hq

/-- The nineteen-entry cap uniformly over all action types. -/
lemma universalMenuBound_nineteen_two_nineteenCap :
    UniversalMenuBound 19 2 NineteenCap := by
  classical
  intro Ar
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_two_le_nineteenCap ht hcard hq

/-- Upper bound for the sharp nineteen-entry exponent-two constant. -/
lemma sharpMenuConstant_nineteen_two_le_nineteenCap :
    sharpMenuConstant 19 2 ≤ NineteenCap :=
  sharpMenuConstant_le_of_bound (by norm_num) universalMenuBound_nineteen_two_nineteenCap


/-! ## A matching symmetric nineteen-entry witness -/

/-- Expansion of a finite sum over `Fin 19`. -/
lemma sum_univ_nineteen {M : Type} [AddCommMonoid M] (f : Fin 19 → M) :
    ∑ i, f i = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 + f 11 + f 12 + f 13 + f 14 + f 15 + f 16 + f 17 + f 18 := by
  rw [Fin.sum_univ_castSucc,
    SafeAgents.Rough.Cap4.EighteenTwoMergeM1.sum_univ_eighteen]
  rfl

/-- The symmetric nineteen-entry menu `(1, r, ..., r)`. -/
noncomputable def NineteenQOfTwo (r : ℝ) : Fin 19 → ℝ :=
  fun i => if i = 0 then 1 else r

lemma NineteenQOfTwo_pos {r : ℝ} (hr : 0 < r) : ∀ i, 0 < NineteenQOfTwo r i := by
  intro i
  fin_cases i <;> norm_num [NineteenQOfTwo, hr]

noncomputable def symDenNineteenTwo (r : ℝ) : ℝ := (r ^ 2 + 18) * (r + 18)
noncomputable def symZeroNineteenTwo (r : ℝ) : ℝ :=
  (r ^ 3 + 36 * r ^ 2 - 18 * r) / symDenNineteenTwo r
noncomputable def symOtherNineteenTwo (r : ℝ) : ℝ :=
  (-r ^ 2 + 2 * r + 18) / symDenNineteenTwo r
noncomputable def symValueNineteenTwo (r : ℝ) : ℝ :=
  (r ^ 3 + 54 * r ^ 2 - 54 * r - 324) / symDenNineteenTwo r

lemma symDenNineteenTwo_pos {r : ℝ} (hr : 0 < r) : 0 < symDenNineteenTwo r := by
  unfold symDenNineteenTwo
  positivity

/-- Exact formula for the exponent-two coefficients of the symmetric menu. -/
lemma menuCoeff_NineteenQOfTwo_apply {r : ℝ} (hr : 0 < r) (a : Fin 19) :
    menuCoeff (Finset.univ : Finset (Fin 19)) 2 (NineteenQOfTwo r) a =
      if a = 0 then symZeroNineteenTwo r else symOtherNineteenTwo r := by
  fin_cases a <;>
    norm_num [NineteenQOfTwo, symZeroNineteenTwo, symOtherNineteenTwo,
      symDenNineteenTwo, menuCoeff, menuDenWeight, menuNumWeight, sum_univ_nineteen,
      Real.rpow_neg, Real.rpow_neg_one, Real.rpow_natCast] <;>
    field_simp [hr.ne'] <;> ring

/-- In the one-positive/18-negative sign regime, the absolute sum is
`symValueNineteenTwo`. -/
lemma coeffSum_NineteenQOfTwo_of_six_le {r : ℝ} (hr : 6 ≤ r) :
    (∑ a : Fin 19, |menuCoeff (Finset.univ : Finset (Fin 19)) 2
      (NineteenQOfTwo r) a|) = symValueNineteenTwo r := by
  have hr0 : 0 < r := by linarith
  have hD := symDenNineteenTwo_pos hr0
  have hzeroNum : 0 ≤ r ^ 3 + 36 * r ^ 2 - 18 * r := by
    rw [show r ^ 3 + 36 * r ^ 2 - 18 * r =
      r * (r ^ 2 + 36 * r - 18) by ring]
    exact mul_nonneg hr0.le (by nlinarith [sq_nonneg (r - 6), hr])
  have hotherNum : -r ^ 2 + 2 * r + 18 ≤ 0 := by
    have hnon : 0 ≤ (r - 6) * (r + 4) := mul_nonneg (by linarith) (by linarith)
    nlinarith
  have hzero : 0 ≤ symZeroNineteenTwo r := div_nonneg hzeroNum hD.le
  have hother : symOtherNineteenTwo r ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg hotherNum hD.le
  have h0 : menuCoeff (Finset.univ : Finset (Fin 19)) 2 (NineteenQOfTwo r) 0 =
      symZeroNineteenTwo r := by
    simpa using menuCoeff_NineteenQOfTwo_apply hr0 0
  have h1 : menuCoeff (Finset.univ : Finset (Fin 19)) 2 (NineteenQOfTwo r) 1 =
      symOtherNineteenTwo r := by
    simpa using menuCoeff_NineteenQOfTwo_apply hr0 1
  have h2 : menuCoeff (Finset.univ : Finset (Fin 19)) 2 (NineteenQOfTwo r) 2 =
      symOtherNineteenTwo r := by
    simpa using menuCoeff_NineteenQOfTwo_apply hr0 2
  have h3 : menuCoeff (Finset.univ : Finset (Fin 19)) 2 (NineteenQOfTwo r) 3 =
      symOtherNineteenTwo r := by
    simpa using menuCoeff_NineteenQOfTwo_apply hr0 3
  have h4 : menuCoeff (Finset.univ : Finset (Fin 19)) 2 (NineteenQOfTwo r) 4 =
      symOtherNineteenTwo r := by
    simpa using menuCoeff_NineteenQOfTwo_apply hr0 4
  have h5 : menuCoeff (Finset.univ : Finset (Fin 19)) 2 (NineteenQOfTwo r) 5 =
      symOtherNineteenTwo r := by
    simpa using menuCoeff_NineteenQOfTwo_apply hr0 5
  have h6 : menuCoeff (Finset.univ : Finset (Fin 19)) 2 (NineteenQOfTwo r) 6 =
      symOtherNineteenTwo r := by
    simpa using menuCoeff_NineteenQOfTwo_apply hr0 6
  have h7 : menuCoeff (Finset.univ : Finset (Fin 19)) 2 (NineteenQOfTwo r) 7 =
      symOtherNineteenTwo r := by
    simpa using menuCoeff_NineteenQOfTwo_apply hr0 7
  have h8 : menuCoeff (Finset.univ : Finset (Fin 19)) 2 (NineteenQOfTwo r) 8 =
      symOtherNineteenTwo r := by
    simpa using menuCoeff_NineteenQOfTwo_apply hr0 8
  have h9 : menuCoeff (Finset.univ : Finset (Fin 19)) 2 (NineteenQOfTwo r) 9 =
      symOtherNineteenTwo r := by
    simpa using menuCoeff_NineteenQOfTwo_apply hr0 9
  have h10 : menuCoeff (Finset.univ : Finset (Fin 19)) 2 (NineteenQOfTwo r) 10 =
      symOtherNineteenTwo r := by
    simpa using menuCoeff_NineteenQOfTwo_apply hr0 10
  have h11 : menuCoeff (Finset.univ : Finset (Fin 19)) 2 (NineteenQOfTwo r) 11 =
      symOtherNineteenTwo r := by
    simpa using menuCoeff_NineteenQOfTwo_apply hr0 11
  have h12 : menuCoeff (Finset.univ : Finset (Fin 19)) 2 (NineteenQOfTwo r) 12 =
      symOtherNineteenTwo r := by
    simpa using menuCoeff_NineteenQOfTwo_apply hr0 12
  have h13 : menuCoeff (Finset.univ : Finset (Fin 19)) 2 (NineteenQOfTwo r) 13 =
      symOtherNineteenTwo r := by
    simpa using menuCoeff_NineteenQOfTwo_apply hr0 13
  have h14 : menuCoeff (Finset.univ : Finset (Fin 19)) 2 (NineteenQOfTwo r) 14 =
      symOtherNineteenTwo r := by
    simpa using menuCoeff_NineteenQOfTwo_apply hr0 14
  have h15 : menuCoeff (Finset.univ : Finset (Fin 19)) 2 (NineteenQOfTwo r) 15 =
      symOtherNineteenTwo r := by
    simpa using menuCoeff_NineteenQOfTwo_apply hr0 15
  have h16 : menuCoeff (Finset.univ : Finset (Fin 19)) 2 (NineteenQOfTwo r) 16 =
      symOtherNineteenTwo r := by
    simpa using menuCoeff_NineteenQOfTwo_apply hr0 16
  have h17 : menuCoeff (Finset.univ : Finset (Fin 19)) 2 (NineteenQOfTwo r) 17 =
      symOtherNineteenTwo r := by
    simpa using menuCoeff_NineteenQOfTwo_apply hr0 17
  have h18 : menuCoeff (Finset.univ : Finset (Fin 19)) 2 (NineteenQOfTwo r) 18 =
      symOtherNineteenTwo r := by
    simpa using menuCoeff_NineteenQOfTwo_apply hr0 18
  rw [sum_univ_nineteen, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18]
  simp only [abs_of_nonneg hzero, abs_of_nonpos hother]
  unfold symValueNineteenTwo symZeroNineteenTwo symOtherNineteenTwo
  field_simp [hD.ne']
  ring

/-- Every point in the symmetric sign regime lower-bounds every sharp
constant with budget at least 19. -/
theorem NineteenQOfTwo_le_sharpMenuConstant {K : ℕ} (hK : 19 ≤ K)
    {r : ℝ} (hr : 6 ≤ r) :
    symValueNineteenTwo r ≤ sharpMenuConstant K 2 := by
  apply le_sharpMenuConstant_of_lowerBound (by norm_num : (1 : ℝ) ≤ 2)
  intro d hd
  have h19 : MenuMeanBound (Fin 19) 19 2 d :=
    SafeAgents.Rough.MenuNormalize.menuMeanBound_of_embedding (Fin.castLEEmb hK)
      (SafeAgents.Rough.MenuNormalize.menuMeanBound_mono_budget hK (hd (Fin K)))
  have hle := SafeAgents.Rough.Cap3.Bridge.coeffSum_le_of_menuMeanBound
    (t := (Finset.univ : Finset (Fin 19))) (by exact ⟨0, by simp⟩) (by simp)
    (q := NineteenQOfTwo r) (fun a _ => NineteenQOfTwo_pos (by linarith) a) h19
  rwa [coeffSum_NineteenQOfTwo_of_six_le hr] at hle

/-- The rational symmetric ratio `18 / scalarCenterNineteen`. -/
noncomputable def witnessRNineteen : ℝ := (450000000000000000000000000000000000 / 28355378172448713251284902738052223)

/-- Exact absolute-coefficient-sum value at `witnessRNineteen`. -/
noncomputable def witnessValueNineteen : ℝ := (1155143449962628165047553494743880401770371821633252026563372490839401677199644240052291836681713249186433 / 643147194232434884787959953084204796031165462849229793456858715398511872800355759947708163318286750813567)

lemma witnessRNineteen_eq_18_div_scalarCenterNineteen :
    witnessRNineteen = 18 / scalarCenterNineteen := by
  norm_num [witnessRNineteen, scalarCenterNineteen]

lemma witnessRNineteen_six_le : 6 ≤ witnessRNineteen := by
  norm_num [witnessRNineteen]

lemma symValueNineteenTwo_witnessRNineteen :
    symValueNineteenTwo witnessRNineteen = witnessValueNineteen := by
  norm_num [symValueNineteenTwo, symDenNineteenTwo, witnessRNineteen,
    witnessValueNineteen]

lemma coeffSum_witnessRNineteen :
    (∑ a : Fin 19, |menuCoeff (Finset.univ : Finset (Fin 19)) 2
      (NineteenQOfTwo witnessRNineteen) a|) = witnessValueNineteen := by
  rw [coeffSum_NineteenQOfTwo_of_six_le witnessRNineteen_six_le]
  exact symValueNineteenTwo_witnessRNineteen

theorem witnessValueNineteen_le_sharpMenuConstant {K : ℕ} (hK : 19 ≤ K) :
    witnessValueNineteen ≤ sharpMenuConstant K 2 := by
  have h := NineteenQOfTwo_le_sharpMenuConstant hK
    (r := witnessRNineteen) witnessRNineteen_six_le
  rwa [symValueNineteenTwo_witnessRNineteen] at h

/-- Near-optimal exact rational bracket for the nineteen-entry sharp constant. -/
theorem sharpMenuConstant_nineteen_two_bracket :
    witnessValueNineteen ≤ sharpMenuConstant 19 2 ∧
      sharpMenuConstant 19 2 ≤ NineteenCap :=
  ⟨witnessValueNineteen_le_sharpMenuConstant (by norm_num),
    sharpMenuConstant_nineteen_two_le_nineteenCap⟩

lemma nineteen_two_bracket_width_lt :
    0 < NineteenCap - witnessValueNineteen ∧
      NineteenCap - witnessValueNineteen < 1 / 10 ^ 30 := by
  constructor <;> norm_num [NineteenCap, witnessValueNineteen]

lemma nineteen_two_bracket_width_lt_1e20 :
    0 < NineteenCap - witnessValueNineteen ∧
      NineteenCap - witnessValueNineteen < 1 / 10 ^ 20 := by
  have h := nineteen_two_bracket_width_lt
  exact ⟨h.1, lt_trans h.2 (by norm_num)⟩

end SafeAgents.Rough.Cap4.NineteenTwoMergeM4
