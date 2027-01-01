import Trial.Rules.RoughCapFourElevenTwoMerge

/-!
# Twelve-entry exponent-two cap by merging negative coefficients

For at most twelve entries there are at most eleven negative coefficients.
Cauchy--Schwarz and the general normalized merge reduce the absolute
coefficient sum to `22 / (11 + X²) - 1 / (1 + X)`.  The exact
square-plus-nonnegative-linear certificate below bounds this scalar envelope.
A rational symmetric witness gives a sharp-constant bracket of width below
`10⁻²⁶`.
-/

namespace SafeAgents.Rough.Cap4.TwelveTwoMergeM5

open scoped Real
open Finset Set
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.FiniteMenuCap
open SafeAgents.Rough.Cap3.SharpBudget
open SafeAgents.Rough.Cap3.Bridge

variable {A : Type} [DecidableEq A]

/-! ## Exponent-two upper bound for `K = 12` -/

/-- Positive scalar cap for the twelve-entry envelope. -/
noncomputable def TwelvePosCap : ℝ := (33413948305829526116298827 / 25000000000000000000000000)

/-- Absolute-coefficient cap for twelve entries at exponent two. -/
noncomputable def TwelveCap : ℝ := (20913948305829526116298827 / 12500000000000000000000000)

/-- Center of the square in the exact scalar certificate. -/
noncomputable def scalarCenterTwelve : ℝ := (4434203238014897149288096095348067 / 5000000000000000000000000000000000)

/-- Linear factor multiplying the square in the scalar certificate. -/
noncomputable def scalarSquareLinearTwelve : ℝ := (294199108537145486847861558815227365909115596578502348817409 / 62500000000000000000000000000000000000000000000000000000000)

/-- Remaining nonnegative linear coefficient in the scalar certificate. -/
noncomputable def scalarLinearCoeffTwelve : ℝ := (228009974861354686607038241610315824824991561933891052295209 / 625000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)

/-- Remaining positive constant in the scalar certificate. -/
noncomputable def scalarConstantTwelve : ℝ := (120360843210164460493537248500586486370184810845690244762881895168710197185661493743841614330636162999 / 1562500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)

/-- Exact square-plus-nonnegative-linear certificate for the `n = 11` scalar
envelope.  Every coefficient on the right is nonnegative on `X ≥ 0`. -/
lemma normalized_twelve_le_twelvePosCap {X : ℝ} (hX : 0 ≤ X) :
    22 / (11 + X ^ 2) - 1 / (1 + X) ≤ TwelvePosCap := by
  have hXden : 0 < 1 + X := by linarith
  have hXsqden : 0 < 11 + X ^ 2 := by positivity
  have hden : 0 < (11 + X ^ 2) * (1 + X) := mul_pos hXsqden hXden
  have hg : 22 / (11 + X ^ 2) - 1 / (1 + X) =
      (-X ^ 2 + 22 * X + 11) / ((11 + X ^ 2) * (1 + X)) := by
    field_simp [hXden.ne', hXsqden.ne']
    ring
  rw [hg, div_le_iff₀ hden]
  have hfac : 0 ≤ TwelvePosCap * X + scalarSquareLinearTwelve := by
    have hmul : 0 ≤ TwelvePosCap * X :=
      mul_nonneg (by norm_num [TwelvePosCap]) hX
    have hq : 0 ≤ scalarSquareLinearTwelve := by norm_num [scalarSquareLinearTwelve]
    linarith
  have hprod : 0 ≤ (TwelvePosCap * X + scalarSquareLinearTwelve) *
      (X - scalarCenterTwelve) ^ 2 := mul_nonneg hfac (sq_nonneg _)
  have hlin : 0 ≤ scalarLinearCoeffTwelve * X :=
    mul_nonneg (by norm_num [scalarLinearCoeffTwelve]) hX
  have hconst : 0 ≤ scalarConstantTwelve := by norm_num [scalarConstantTwelve]
  have hid : TwelvePosCap * ((11 + X ^ 2) * (1 + X)) -
      (-X ^ 2 + 22 * X + 11) =
      (TwelvePosCap * X + scalarSquareLinearTwelve) * (X - scalarCenterTwelve) ^ 2 +
        scalarLinearCoeffTwelve * X + scalarConstantTwelve := by
    simp only [TwelvePosCap, scalarSquareLinearTwelve, scalarCenterTwelve,
      scalarLinearCoeffTwelve, scalarConstantTwelve]
    ring
  have hP : 0 ≤ TwelvePosCap * ((11 + X ^ 2) * (1 + X)) -
      (-X ^ 2 + 22 * X + 11) := by
    rw [hid]
    exact add_nonneg (add_nonneg hprod hlin) hconst
  linarith

/-- Cauchy reduction for the twelve-entry scalar envelope. -/
lemma normalized_twelve_le_twelvePosCap_of_sq_sum_le {X Y : ℝ}
    (hX : 0 ≤ X) (hXY : X ^ 2 ≤ 11 * Y) :
    2 / (1 + Y) - 1 / (1 + X) ≤ TwelvePosCap := by
  have hY : 0 ≤ Y := by nlinarith [sq_nonneg X]
  have hYden : 0 < 1 + Y := by linarith
  have hXsqden : 0 < 11 + X ^ 2 := by positivity
  have hcompare : 2 / (1 + Y) ≤ 22 / (11 + X ^ 2) := by
    apply (div_le_div_iff₀ hYden hXsqden).2
    nlinarith
  exact (sub_le_sub_right hcompare (1 / (1 + X))).trans
    (normalized_twelve_le_twelvePosCap hX)

/-- Twelve-entry exponent-two absolute-coefficient cap. -/
lemma sum_abs_menuCoeff_two_le_twelveCap {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 12) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) :
    (∑ a ∈ t, |SafeAgents.Rough.menuCoeff t 2 q a|) ≤ TwelveCap := by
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
    (A := A) (t := t) 12 (by norm_num) ht hcard hp hpsum
    (c := TwelvePosCap)
    (fun hX hXY => normalized_twelve_le_twelvePosCap_of_sq_sum_le hX hXY)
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
        2 * TwelvePosCap - 1 := hbound
    _ = TwelveCap := by norm_num [TwelvePosCap, TwelveCap]

/-- The twelve-entry cap packaged as a finite menu-mean bound. -/
lemma menuMeanBound_fin_twelve_two_twelveCap :
    MenuMeanBound (Fin 12) 12 2 TwelveCap := by
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_two_le_twelveCap ht hcard hq

/-- The twelve-entry cap uniformly over all action types. -/
lemma universalMenuBound_twelve_two_twelveCap :
    UniversalMenuBound 12 2 TwelveCap := by
  classical
  intro Ar
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_two_le_twelveCap ht hcard hq

/-- Upper bound for the sharp twelve-entry exponent-two constant. -/
lemma sharpMenuConstant_twelve_two_le_twelveCap :
    sharpMenuConstant 12 2 ≤ TwelveCap :=
  sharpMenuConstant_le_of_bound (by norm_num) universalMenuBound_twelve_two_twelveCap

lemma TwelvePosCap_eq_explicit : TwelvePosCap = (33413948305829526116298827 / 25000000000000000000000000) := by rfl
lemma TwelveCap_eq_explicit : TwelveCap = (20913948305829526116298827 / 12500000000000000000000000) := by rfl

/-! ## A matching symmetric twelve-entry witness -/

/-- Expansion of a finite sum over `Fin 12`. -/
lemma sum_univ_twelve {M : Type} [AddCommMonoid M] (f : Fin 12 → M) :
    ∑ i, f i = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 + f 11 := by
  rw [Fin.sum_univ_castSucc, SafeAgents.Rough.Cap4.ElevenTwoMergeM2.sum_univ_eleven]
  rfl

/-- The symmetric twelve-entry menu `(1, r, ..., r)`. -/
noncomputable def TwelveQOfTwo (r : ℝ) : Fin 12 → ℝ :=
  fun i => if i = 0 then 1 else r

lemma TwelveQOfTwo_pos {r : ℝ} (hr : 0 < r) : ∀ i, 0 < TwelveQOfTwo r i := by
  intro i
  fin_cases i <;> norm_num [TwelveQOfTwo, hr]

noncomputable def symDenTwelveTwo (r : ℝ) : ℝ := (r ^ 2 + 11) * (r + 11)
noncomputable def symZeroTwelveTwo (r : ℝ) : ℝ :=
  (r ^ 3 + 22 * r ^ 2 - 11 * r) / symDenTwelveTwo r
noncomputable def symOtherTwelveTwo (r : ℝ) : ℝ :=
  (-r ^ 2 + 2 * r + 11) / symDenTwelveTwo r
noncomputable def symValueTwelveTwo (r : ℝ) : ℝ :=
  (r ^ 3 + 33 * r ^ 2 - 33 * r - 121) / symDenTwelveTwo r

lemma symDenTwelveTwo_pos {r : ℝ} (hr : 0 < r) : 0 < symDenTwelveTwo r := by
  unfold symDenTwelveTwo
  positivity

/-- Exact formula for the exponent-two coefficients of the symmetric menu. -/
lemma menuCoeff_TwelveQOfTwo_apply {r : ℝ} (hr : 0 < r) (a : Fin 12) :
    menuCoeff (Finset.univ : Finset (Fin 12)) 2 (TwelveQOfTwo r) a =
      if a = 0 then symZeroTwelveTwo r else symOtherTwelveTwo r := by
  fin_cases a <;>
    norm_num [TwelveQOfTwo, symZeroTwelveTwo, symOtherTwelveTwo, symDenTwelveTwo,
      menuCoeff, menuDenWeight, menuNumWeight, sum_univ_twelve,
      Real.rpow_neg, Real.rpow_neg_one, Real.rpow_natCast] <;>
    field_simp [hr.ne'] <;> ring

/-- In the one-positive/11-negative sign regime, the absolute sum is
`symValueTwelveTwo`. -/
lemma coeffSum_TwelveQOfTwo_of_five_le {r : ℝ} (hr : 5 ≤ r) :
    (∑ a : Fin 12, |menuCoeff (Finset.univ : Finset (Fin 12)) 2
      (TwelveQOfTwo r) a|) = symValueTwelveTwo r := by
  have hr0 : 0 < r := by linarith
  have hD := symDenTwelveTwo_pos hr0
  have hzeroNum : 0 ≤ r ^ 3 + 22 * r ^ 2 - 11 * r := by
    rw [show r ^ 3 + 22 * r ^ 2 - 11 * r = r * (r ^ 2 + 22 * r - 11) by ring]
    exact mul_nonneg hr0.le (by nlinarith)
  have hotherNum : -r ^ 2 + 2 * r + 11 ≤ 0 := by
    have hnon : 0 ≤ (r - 5) * (r + 3) := mul_nonneg (by linarith) (by linarith)
    nlinarith
  have hzero : 0 ≤ symZeroTwelveTwo r := div_nonneg hzeroNum hD.le
  have hother : symOtherTwelveTwo r ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg hotherNum hD.le
  have h0 : menuCoeff (Finset.univ : Finset (Fin 12)) 2 (TwelveQOfTwo r) 0 =
      symZeroTwelveTwo r := by
    simpa using menuCoeff_TwelveQOfTwo_apply hr0 0
  have h1 : menuCoeff (Finset.univ : Finset (Fin 12)) 2 (TwelveQOfTwo r) 1 =
      symOtherTwelveTwo r := by
    simpa using menuCoeff_TwelveQOfTwo_apply hr0 1
  have h2 : menuCoeff (Finset.univ : Finset (Fin 12)) 2 (TwelveQOfTwo r) 2 =
      symOtherTwelveTwo r := by
    simpa using menuCoeff_TwelveQOfTwo_apply hr0 2
  have h3 : menuCoeff (Finset.univ : Finset (Fin 12)) 2 (TwelveQOfTwo r) 3 =
      symOtherTwelveTwo r := by
    simpa using menuCoeff_TwelveQOfTwo_apply hr0 3
  have h4 : menuCoeff (Finset.univ : Finset (Fin 12)) 2 (TwelveQOfTwo r) 4 =
      symOtherTwelveTwo r := by
    simpa using menuCoeff_TwelveQOfTwo_apply hr0 4
  have h5 : menuCoeff (Finset.univ : Finset (Fin 12)) 2 (TwelveQOfTwo r) 5 =
      symOtherTwelveTwo r := by
    simpa using menuCoeff_TwelveQOfTwo_apply hr0 5
  have h6 : menuCoeff (Finset.univ : Finset (Fin 12)) 2 (TwelveQOfTwo r) 6 =
      symOtherTwelveTwo r := by
    simpa using menuCoeff_TwelveQOfTwo_apply hr0 6
  have h7 : menuCoeff (Finset.univ : Finset (Fin 12)) 2 (TwelveQOfTwo r) 7 =
      symOtherTwelveTwo r := by
    simpa using menuCoeff_TwelveQOfTwo_apply hr0 7
  have h8 : menuCoeff (Finset.univ : Finset (Fin 12)) 2 (TwelveQOfTwo r) 8 =
      symOtherTwelveTwo r := by
    simpa using menuCoeff_TwelveQOfTwo_apply hr0 8
  have h9 : menuCoeff (Finset.univ : Finset (Fin 12)) 2 (TwelveQOfTwo r) 9 =
      symOtherTwelveTwo r := by
    simpa using menuCoeff_TwelveQOfTwo_apply hr0 9
  have h10 : menuCoeff (Finset.univ : Finset (Fin 12)) 2 (TwelveQOfTwo r) 10 =
      symOtherTwelveTwo r := by
    simpa using menuCoeff_TwelveQOfTwo_apply hr0 10
  have h11 : menuCoeff (Finset.univ : Finset (Fin 12)) 2 (TwelveQOfTwo r) 11 =
      symOtherTwelveTwo r := by
    simpa using menuCoeff_TwelveQOfTwo_apply hr0 11
  rw [sum_univ_twelve, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]
  simp only [abs_of_nonneg hzero, abs_of_nonpos hother]
  unfold symValueTwelveTwo symZeroTwelveTwo symOtherTwelveTwo
  field_simp [hD.ne']
  ring

/-- Every point in the symmetric sign regime lower-bounds every sharp
constant with budget at least 12. -/
theorem TwelveQOfTwo_le_sharpMenuConstant {K : ℕ} (hK : 12 ≤ K)
    {r : ℝ} (hr : 5 ≤ r) :
    symValueTwelveTwo r ≤ sharpMenuConstant K 2 := by
  apply le_sharpMenuConstant_of_lowerBound (by norm_num : (1 : ℝ) ≤ 2)
  intro d hd
  have h11 : MenuMeanBound (Fin 12) 12 2 d :=
    SafeAgents.Rough.MenuNormalize.menuMeanBound_of_embedding (Fin.castLEEmb hK)
      (SafeAgents.Rough.MenuNormalize.menuMeanBound_mono_budget hK (hd (Fin K)))
  have hle := SafeAgents.Rough.Cap3.Bridge.coeffSum_le_of_menuMeanBound
    (t := (Finset.univ : Finset (Fin 12))) (by exact ⟨0, by simp⟩) (by simp)
    (q := TwelveQOfTwo r) (fun a _ => TwelveQOfTwo_pos (by linarith) a) h11
  rwa [coeffSum_TwelveQOfTwo_of_five_le hr] at hle

/-- The rational symmetric ratio `11 / scalarCenterTwelve`. -/
noncomputable def witnessRTwelve : ℝ := (55000000000000000000000000000000000 / 4434203238014897149288096095348067)

/-- Exact absolute-coefficient-sum value at `witnessRTwelve`. -/
noncomputable def witnessValueTwelve : ℝ := (1550366429924443214176693447727333825276332658370531316015785675361319585029369224117794356743348061079 / 926634229494279745164872746811117332460726248022546122277154722517050414970630775882205643256651938921)

lemma witnessRTwelve_eq_11_div_scalarCenterTwelve :
    witnessRTwelve = 11 / scalarCenterTwelve := by
  norm_num [witnessRTwelve, scalarCenterTwelve]

lemma witnessRTwelve_five_le : 5 ≤ witnessRTwelve := by
  norm_num [witnessRTwelve]

lemma symValueTwelveTwo_witnessRTwelve :
    symValueTwelveTwo witnessRTwelve = witnessValueTwelve := by
  norm_num [symValueTwelveTwo, symDenTwelveTwo, witnessRTwelve, witnessValueTwelve]

lemma coeffSum_witnessRTwelve :
    (∑ a : Fin 12, |menuCoeff (Finset.univ : Finset (Fin 12)) 2
      (TwelveQOfTwo witnessRTwelve) a|) = witnessValueTwelve := by
  rw [coeffSum_TwelveQOfTwo_of_five_le witnessRTwelve_five_le]
  exact symValueTwelveTwo_witnessRTwelve

theorem witnessValueTwelve_le_sharpMenuConstant {K : ℕ} (hK : 12 ≤ K) :
    witnessValueTwelve ≤ sharpMenuConstant K 2 := by
  have h := TwelveQOfTwo_le_sharpMenuConstant hK (r := witnessRTwelve) witnessRTwelve_five_le
  rwa [symValueTwelveTwo_witnessRTwelve] at h

/-- Near-optimal exact rational bracket for the twelve-entry sharp constant. -/
theorem sharpMenuConstant_twelve_two_bracket :
    witnessValueTwelve ≤ sharpMenuConstant 12 2 ∧
      sharpMenuConstant 12 2 ≤ TwelveCap :=
  ⟨witnessValueTwelve_le_sharpMenuConstant (by norm_num),
    sharpMenuConstant_twelve_two_le_twelveCap⟩

lemma twelve_two_bracket_width_lt :
    0 < TwelveCap - witnessValueTwelve ∧ TwelveCap - witnessValueTwelve < 1 / 10 ^ 26 := by
  constructor <;> norm_num [TwelveCap, witnessValueTwelve]

lemma twelve_two_bracket_width_lt_1e20 :
    0 < TwelveCap - witnessValueTwelve ∧ TwelveCap - witnessValueTwelve < 1 / 10 ^ 20 := by
  have h := twelve_two_bracket_width_lt
  exact ⟨h.1, lt_trans h.2 (by norm_num)⟩

end SafeAgents.Rough.Cap4.TwelveTwoMergeM5
