import Trial.Rules.RoughCapFourEightTwoMergeTight

/-!
# Ten-entry exponent-two cap by merging negative coefficients

For at most ten entries there are at most nine negative coefficients.
Cauchy--Schwarz and the general normalized merge reduce the absolute
coefficient sum to `18 / (9 + X²) - 1 / (1 + X)`.  The exact
square-plus-nonnegative-linear certificate below bounds this scalar envelope.
A rational symmetric witness gives a sharp-constant bracket of width below
`10⁻³⁰`.
-/

namespace SafeAgents.Rough.Cap4.TenTwoMergeM7

open scoped Real
open Finset Set
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.FiniteMenuCap
open SafeAgents.Rough.Cap3.SharpBudget
open SafeAgents.Rough.Cap3.Bridge

variable {A : Type} [DecidableEq A]

omit [DecidableEq A] in
/-- The general-K normalized nonnegative-coefficient merge. -/
lemma sum_abs_normalized_two_le_of_scalar_of_card_le
    (K : ℕ) (hK : 1 ≤ K) {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ K) {p : A → ℝ} (hp : ∀ a ∈ t, 0 < p a)
    (hpsum : ∑ a ∈ t, p a = 1) {c : ℝ}
    (hscalar : ∀ {X Y : ℝ}, 0 ≤ X →
      X ^ 2 ≤ ((K - 1 : ℕ) : ℝ) * Y →
        2 / (1 + Y) - 1 / (1 + X) ≤ c) :
    (∑ a ∈ t, |2 * ((p a) ^ 2 / (∑ b ∈ t, (p b) ^ 2)) - p a|) ≤
      2 * c - 1 := by
  refine SafeAgents.Rough.Cap4.SixTwoMergedNearOptimal.M7.sum_abs_normalized_two_le_of_scalar_of_card_le_succ
    (K - 1) ht (by omega) hp hpsum ?_
  intro X Y hX hXY
  exact hscalar hX hXY

/-- Positive scalar cap for the ten-entry envelope. -/
noncomputable def tenPosCap : ℝ := 13116656455770005745918471263073 / 10000000000000000000000000000000

/-- Absolute-coefficient cap for ten entries at exponent two. -/
noncomputable def tenCap : ℝ := 8116656455770005745918471263073 / 5000000000000000000000000000000

/-- Center of the square in the exact scalar certificate. -/
noncomputable def scalarCenter : ℝ := 797978816914990026767578190519 / 1000000000000000000000000000000

/-- Linear factor multiplying the square in the scalar certificate. -/
noncomputable def scalarSquareLinear : ℝ := 22025142228340718267966578998030909243733750151706273763404887 / 5000000000000000000000000000000000000000000000000000000000000

/-- Remaining nonnegative linear coefficient in the scalar certificate. -/
noncomputable def scalarLinearCoeff : ℝ := 13115888442945371556768343357601238614472281054288451464999059 / 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

/-- Remaining positive constant in the scalar certificate. -/
noncomputable def scalarConstant : ℝ := 335871869948010952523582158195635270325483058672454530042426734291164578343977876914092793 / 5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

/-- Exact square-plus-nonnegative-linear certificate on `X ≥ 0`. -/
lemma normalized_ten_le_tenPosCap {X : ℝ} (hX : 0 ≤ X) :
    18 / (9 + X ^ 2) - 1 / (1 + X) ≤ tenPosCap := by
  have hXden : 0 < 1 + X := by linarith
  have hXsqden : 0 < 9 + X ^ 2 := by positivity
  have hden : 0 < (9 + X ^ 2) * (1 + X) := mul_pos hXsqden hXden
  have hg : 18 / (9 + X ^ 2) - 1 / (1 + X) =
      (-X ^ 2 + 18 * X + 9) / ((9 + X ^ 2) * (1 + X)) := by
    field_simp [hXden.ne', hXsqden.ne']
    ring
  rw [hg, div_le_iff₀ hden]
  have hfac : 0 ≤ tenPosCap * X + scalarSquareLinear := by
    have hmul : 0 ≤ tenPosCap * X :=
      mul_nonneg (by norm_num [tenPosCap]) hX
    have hq : 0 ≤ scalarSquareLinear := by norm_num [scalarSquareLinear]
    linarith
  have hprod : 0 ≤ (tenPosCap * X + scalarSquareLinear) *
      (X - scalarCenter) ^ 2 := mul_nonneg hfac (sq_nonneg _)
  have hlin : 0 ≤ scalarLinearCoeff * X :=
    mul_nonneg (by norm_num [scalarLinearCoeff]) hX
  have hconst : 0 ≤ scalarConstant := by norm_num [scalarConstant]
  have hid : tenPosCap * ((9 + X ^ 2) * (1 + X)) -
      (-X ^ 2 + 18 * X + 9) =
      (tenPosCap * X + scalarSquareLinear) * (X - scalarCenter) ^ 2 +
        scalarLinearCoeff * X + scalarConstant := by
    simp only [tenPosCap, scalarSquareLinear, scalarCenter,
      scalarLinearCoeff, scalarConstant]
    ring
  have hP : 0 ≤ tenPosCap * ((9 + X ^ 2) * (1 + X)) -
      (-X ^ 2 + 18 * X + 9) := by
    rw [hid]
    exact add_nonneg (add_nonneg hprod hlin) hconst
  linarith

/-- Cauchy reduction for the ten-entry scalar envelope. -/
lemma normalized_ten_le_tenPosCap_of_sq_sum_le {X Y : ℝ}
    (hX : 0 ≤ X) (hXY : X ^ 2 ≤ 9 * Y) :
    2 / (1 + Y) - 1 / (1 + X) ≤ tenPosCap := by
  have hY : 0 ≤ Y := by nlinarith [sq_nonneg X]
  have hYden : 0 < 1 + Y := by linarith
  have hXsqden : 0 < 9 + X ^ 2 := by positivity
  have hcompare : 2 / (1 + Y) ≤ 18 / (9 + X ^ 2) := by
    apply (div_le_div_iff₀ hYden hXsqden).2
    nlinarith
  exact (sub_le_sub_right hcompare (1 / (1 + X))).trans
    (normalized_ten_le_tenPosCap hX)

/-- Ten-entry exponent-two absolute-coefficient cap. -/
lemma sum_abs_menuCoeff_two_le_tenCap {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 10) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) :
    (∑ a ∈ t, |SafeAgents.Rough.menuCoeff t 2 q a|) ≤ tenCap := by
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
  have hbound := sum_abs_normalized_two_le_of_scalar_of_card_le
    (A := A) (t := t) 10 (by norm_num) ht hcard hp hpsum
    (c := tenPosCap)
    (fun hX hXY => normalized_ten_le_tenPosCap_of_sq_sum_le hX hXY)
  have hsumEq : (∑ a ∈ t, |SafeAgents.Rough.menuCoeff t 2 q a|) =
      ∑ a ∈ t, |2 * ((p a) ^ 2 / (∑ b ∈ t, (p b) ^ 2)) - p a| := by
    apply sum_congr rfl
    intro a ha
    rw [SafeAgents.Rough.Cap4.FiveTwoMergedPositive.M10.menuCoeff_two_eq_normalized_p
      ht hq ha]
    dsimp [p, Z1]
    ring
  rw [hsumEq]
  calc
    (∑ a ∈ t, |2 * ((p a) ^ 2 / (∑ b ∈ t, (p b) ^ 2)) - p a|) ≤
        2 * tenPosCap - 1 := hbound
    _ = tenCap := by norm_num [tenPosCap, tenCap]

/-- The ten-entry cap packaged as a finite menu-mean bound. -/
lemma menuMeanBound_fin_ten_two_tenCap :
    MenuMeanBound (Fin 10) 10 2 tenCap := by
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_two_le_tenCap ht hcard hq

/-- The ten-entry cap uniformly over all action types. -/
lemma universalMenuBound_ten_two_tenCap :
    UniversalMenuBound 10 2 tenCap := by
  classical
  intro Ar
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_two_le_tenCap ht hcard hq

/-- Upper bound for the sharp ten-entry exponent-two constant. -/
lemma sharpMenuConstant_ten_two_le_tenCap :
    sharpMenuConstant 10 2 ≤ tenCap :=
  sharpMenuConstant_le_of_bound (by norm_num) universalMenuBound_ten_two_tenCap

lemma tenPosCap_eq_explicit : tenPosCap = 13116656455770005745918471263073 / 10000000000000000000000000000000 := by rfl
lemma tenCap_eq_explicit : tenCap = 8116656455770005745918471263073 / 5000000000000000000000000000000 := by rfl

/-! ## A matching symmetric ten-entry witness -/

/-- Expansion of a finite sum over `Fin 9`. -/
lemma sum_univ_nine {M : Type} [AddCommMonoid M] (f : Fin 9 → M) :
    ∑ i, f i = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 := by
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_eight]
  rfl

/-- Expansion of a finite sum over `Fin 10`. -/
lemma sum_univ_ten {M : Type} [AddCommMonoid M] (f : Fin 10 → M) :
    ∑ i, f i = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 := by
  rw [Fin.sum_univ_castSucc, sum_univ_nine]
  rfl

/-- The symmetric ten-entry menu `(1, r, ..., r)`. -/
noncomputable def tenQOfTwo (r : ℝ) : Fin 10 → ℝ :=
  fun i => if i = 0 then 1 else r

lemma tenQOfTwo_pos {r : ℝ} (hr : 0 < r) : ∀ i, 0 < tenQOfTwo r i := by
  intro i
  fin_cases i <;> norm_num [tenQOfTwo, hr]

noncomputable def symDenTenTwo (r : ℝ) : ℝ := (r ^ 2 + 9) * (r + 9)
noncomputable def symZeroTenTwo (r : ℝ) : ℝ :=
  (r ^ 3 + 18 * r ^ 2 - 9 * r) / symDenTenTwo r
noncomputable def symOtherTenTwo (r : ℝ) : ℝ :=
  (-r ^ 2 + 2 * r + 9) / symDenTenTwo r
noncomputable def symValueTenTwo (r : ℝ) : ℝ :=
  (r ^ 3 + 27 * r ^ 2 - 27 * r - 81) / symDenTenTwo r

lemma symDenTenTwo_pos {r : ℝ} (hr : 0 < r) : 0 < symDenTenTwo r := by
  unfold symDenTenTwo
  positivity

/-- Exact formula for the exponent-two coefficients of the symmetric menu. -/
lemma menuCoeff_tenQOfTwo_apply {r : ℝ} (hr : 0 < r) (a : Fin 10) :
    menuCoeff (Finset.univ : Finset (Fin 10)) 2 (tenQOfTwo r) a =
      if a = 0 then symZeroTenTwo r else symOtherTenTwo r := by
  fin_cases a <;>
    norm_num [tenQOfTwo, symZeroTenTwo, symOtherTenTwo, symDenTenTwo,
      menuCoeff, menuDenWeight, menuNumWeight, sum_univ_ten,
      Real.rpow_neg, Real.rpow_neg_one, Real.rpow_natCast] <;>
    field_simp [hr.ne'] <;> ring

/-- In the one-positive/eight-negative sign regime, the absolute sum is
`symValueTenTwo`. -/
lemma coeffSum_tenQOfTwo_of_five_le {r : ℝ} (hr : 5 ≤ r) :
    (∑ a : Fin 10, |menuCoeff (Finset.univ : Finset (Fin 10)) 2
      (tenQOfTwo r) a|) = symValueTenTwo r := by
  have hr0 : 0 < r := by linarith
  have hD := symDenTenTwo_pos hr0
  have hzeroNum : 0 ≤ r ^ 3 + 18 * r ^ 2 - 9 * r := by
    rw [show r ^ 3 + 18 * r ^ 2 - 9 * r = r * (r ^ 2 + 18 * r - 9) by ring]
    exact mul_nonneg hr0.le (by nlinarith)
  have hotherNum : -r ^ 2 + 2 * r + 9 ≤ 0 := by
    have hnon : 0 ≤ (r - 5) * r := mul_nonneg (by linarith) (by linarith)
    nlinarith
  have hzero : 0 ≤ symZeroTenTwo r := div_nonneg hzeroNum hD.le
  have hother : symOtherTenTwo r ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg hotherNum hD.le
  have h0 : menuCoeff (Finset.univ : Finset (Fin 10)) 2 (tenQOfTwo r) 0 =
      symZeroTenTwo r := by
    simpa using menuCoeff_tenQOfTwo_apply hr0 0
  have h1 : menuCoeff (Finset.univ : Finset (Fin 10)) 2
      (tenQOfTwo r) 1 = symOtherTenTwo r := by
    simpa using menuCoeff_tenQOfTwo_apply hr0 1
  have h2 : menuCoeff (Finset.univ : Finset (Fin 10)) 2
      (tenQOfTwo r) 2 = symOtherTenTwo r := by
    simpa using menuCoeff_tenQOfTwo_apply hr0 2
  have h3 : menuCoeff (Finset.univ : Finset (Fin 10)) 2
      (tenQOfTwo r) 3 = symOtherTenTwo r := by
    simpa using menuCoeff_tenQOfTwo_apply hr0 3
  have h4 : menuCoeff (Finset.univ : Finset (Fin 10)) 2
      (tenQOfTwo r) 4 = symOtherTenTwo r := by
    simpa using menuCoeff_tenQOfTwo_apply hr0 4
  have h5 : menuCoeff (Finset.univ : Finset (Fin 10)) 2
      (tenQOfTwo r) 5 = symOtherTenTwo r := by
    simpa using menuCoeff_tenQOfTwo_apply hr0 5
  have h6 : menuCoeff (Finset.univ : Finset (Fin 10)) 2
      (tenQOfTwo r) 6 = symOtherTenTwo r := by
    simpa using menuCoeff_tenQOfTwo_apply hr0 6
  have h7 : menuCoeff (Finset.univ : Finset (Fin 10)) 2
      (tenQOfTwo r) 7 = symOtherTenTwo r := by
    simpa using menuCoeff_tenQOfTwo_apply hr0 7
  have h8 : menuCoeff (Finset.univ : Finset (Fin 10)) 2
      (tenQOfTwo r) 8 = symOtherTenTwo r := by
    simpa using menuCoeff_tenQOfTwo_apply hr0 8
  have h9 : menuCoeff (Finset.univ : Finset (Fin 10)) 2
      (tenQOfTwo r) 9 = symOtherTenTwo r := by
    simpa using menuCoeff_tenQOfTwo_apply hr0 9
  rw [sum_univ_ten, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9,
    abs_of_nonneg hzero, abs_of_nonpos hother]
  unfold symValueTenTwo symZeroTenTwo symOtherTenTwo
  field_simp [hD.ne']
  ring

/-- Every point in the symmetric sign regime lower-bounds every sharp
constant with budget at least ten. -/
theorem tenQOfTwo_le_sharpMenuConstant {K : ℕ} (hK : 10 ≤ K)
    {r : ℝ} (hr : 5 ≤ r) :
    symValueTenTwo r ≤ sharpMenuConstant K 2 := by
  apply le_sharpMenuConstant_of_lowerBound (by norm_num : (1 : ℝ) ≤ 2)
  intro d hd
  have h9 : MenuMeanBound (Fin 10) 10 2 d :=
    SafeAgents.Rough.MenuNormalize.menuMeanBound_of_embedding (Fin.castLEEmb hK)
      (SafeAgents.Rough.MenuNormalize.menuMeanBound_mono_budget hK (hd (Fin K)))
  have hle := SafeAgents.Rough.Cap3.Bridge.coeffSum_le_of_menuMeanBound
    (t := (Finset.univ : Finset (Fin 10))) (by exact ⟨0, by simp⟩) (by simp)
    (q := tenQOfTwo r) (fun a _ => tenQOfTwo_pos (by linarith) a) h9
  rwa [coeffSum_tenQOfTwo_of_five_le hr] at hle

/-- The rational symmetric ratio `9 / scalarCenter`. -/
noncomputable def witnessR : ℝ := 9000000000000000000000000000000 / 797978816914990026767578190519

/-- Exact absolute-coefficient-sum value at `witnessR`. -/
noncomputable def witnessValue : ℝ := 28126988355315155702512291173371059337330163445593609364680837320710757125977272425650431641 / 17326708669134390914598908780513577573475432943309546112340440679289242874022727574349568359

lemma witnessR_eq_nine_div_scalarCenter : witnessR = 9 / scalarCenter := by
  norm_num [witnessR, scalarCenter]

lemma witnessR_five_le : 5 ≤ witnessR := by
  norm_num [witnessR]

lemma symValue_witnessR : symValueTenTwo witnessR = witnessValue := by
  norm_num [symValueTenTwo, symDenTenTwo, witnessR, witnessValue]

lemma coeffSum_witnessR :
    (∑ a : Fin 10, |menuCoeff (Finset.univ : Finset (Fin 10)) 2
      (tenQOfTwo witnessR) a|) = witnessValue := by
  rw [coeffSum_tenQOfTwo_of_five_le witnessR_five_le]
  exact symValue_witnessR

theorem witnessValue_le_sharpMenuConstant {K : ℕ} (hK : 10 ≤ K) :
    witnessValue ≤ sharpMenuConstant K 2 := by
  have h := tenQOfTwo_le_sharpMenuConstant hK (r := witnessR) witnessR_five_le
  rwa [symValue_witnessR] at h

/-- Near-optimal exact rational bracket for the ten-entry sharp constant. -/
theorem sharpMenuConstant_ten_two_bracket :
    witnessValue ≤ sharpMenuConstant 10 2 ∧
      sharpMenuConstant 10 2 ≤ tenCap :=
  ⟨witnessValue_le_sharpMenuConstant (by norm_num),
    sharpMenuConstant_ten_two_le_tenCap⟩

lemma ten_two_bracket_width_lt :
    0 < tenCap - witnessValue ∧ tenCap - witnessValue < 1 / 10 ^ 30 := by
  constructor <;> norm_num [tenCap, witnessValue]

/-- Strict eight/ten separation at exponent two. -/
lemma eightCap_lt_tenWitnessValue :
    SafeAgents.Rough.Cap4.EightTwoMergeM8.eightCap < witnessValue := by
  norm_num [SafeAgents.Rough.Cap4.EightTwoMergeM8.eightCap, witnessValue]

theorem sharpMenuConstant_eight_two_lt_ten :
    sharpMenuConstant 8 2 < sharpMenuConstant 10 2 :=
  (SafeAgents.Rough.Cap4.EightTwoMergeM8.sharpMenuConstant_eight_two_le_eightCap.trans_lt
    eightCap_lt_tenWitnessValue).trans_le
      (witnessValue_le_sharpMenuConstant (K := 10) (by norm_num))

end SafeAgents.Rough.Cap4.TenTwoMergeM7
