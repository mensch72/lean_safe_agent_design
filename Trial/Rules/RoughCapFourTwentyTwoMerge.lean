import Trial.Rules.RoughCapFourNineteenTwoMerge

/-!
# Twenty-entry exponent-two cap by merging negative coefficients

For at most twenty entries there are at most nineteen negative coefficients.
Cauchy--Schwarz and the general normalized merge reduce the absolute
coefficient sum to `38 / (19 + X²) - 1 / (1 + X)`.  The exact
square-plus-nonnegative-linear certificate below bounds this scalar envelope.
A rational symmetric witness gives a sharp-constant bracket of width below
`10⁻³⁰`.

The maximizing critical point satisfies
`X⁴ - 76X³ - 114X² - 76X + 361 = 0`.  The rational center used below is a
35-digit truncation of its relevant positive root; all subsequent constants
are exact rational numbers, and the certificate itself needs no numerical
approximation.
-/

namespace SafeAgents.Rough.Cap4.TwentyTwoMergeM3

open scoped Real
open Finset Set
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.FiniteMenuCap
open SafeAgents.Rough.Cap3.SharpBudget
open SafeAgents.Rough.Cap3.Bridge

variable {A : Type} [DecidableEq A]

/-! ## Exponent-two upper bound for `K = 20` -/

/-- Positive scalar cap for the twenty-entry envelope. -/
noncomputable def TwentyPosCap : ℝ := (7023827546544715205496088701213 / 5000000000000000000000000000000)

/-- Absolute-coefficient cap for twenty entries at exponent two. -/
noncomputable def TwentyCap : ℝ := (4523827546544715205496088701213 / 2500000000000000000000000000000)

/-- Center of the square in the exact scalar certificate. -/
noncomputable def scalarCenterTwenty : ℝ := (14551049627679583108810732991212191 / 12500000000000000000000000000000000)

/-- Linear factor multiplying the square in the scalar certificate. -/
noncomputable def scalarSquareLinearTwenty : ℝ := (177352985371939547923936965165220260403688907205709141375682087683 / 31250000000000000000000000000000000000000000000000000000000000000)

/-- Remaining nonnegative linear coefficient in the scalar certificate. -/
noncomputable def scalarLinearCoeffTwenty : ℝ := (1444928917936494735991520324043097833113151142930642382030623161630359 / 781250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)

/-- Remaining positive constant in the scalar certificate. -/
noncomputable def scalarConstantTwenty : ℝ := (5157673425915107272920079944543548918351429921707110088345225525503783371237237858838770217412241164477 / 4882812500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)

/-- Exact square-plus-nonnegative-linear certificate for the `n = 19` scalar
envelope.  Every coefficient on the right is nonnegative on `X ≥ 0`. -/
lemma normalized_twenty_le_twentyPosCap {X : ℝ} (hX : 0 ≤ X) :
    38 / (19 + X ^ 2) - 1 / (1 + X) ≤ TwentyPosCap := by
  have hXden : 0 < 1 + X := by linarith
  have hXsqden : 0 < 19 + X ^ 2 := by positivity
  have hden : 0 < (19 + X ^ 2) * (1 + X) := mul_pos hXsqden hXden
  have hg : 38 / (19 + X ^ 2) - 1 / (1 + X) =
      (-X ^ 2 + 38 * X + 19) / ((19 + X ^ 2) * (1 + X)) := by
    field_simp [hXden.ne', hXsqden.ne']
    ring
  rw [hg, div_le_iff₀ hden]
  have hfac : 0 ≤ TwentyPosCap * X + scalarSquareLinearTwenty := by
    have hmul : 0 ≤ TwentyPosCap * X :=
      mul_nonneg (by norm_num [TwentyPosCap]) hX
    have hq : 0 ≤ scalarSquareLinearTwenty := by
      norm_num [scalarSquareLinearTwenty]
    linarith
  have hprod : 0 ≤ (TwentyPosCap * X + scalarSquareLinearTwenty) *
      (X - scalarCenterTwenty) ^ 2 := mul_nonneg hfac (sq_nonneg _)
  have hlin : 0 ≤ scalarLinearCoeffTwenty * X :=
    mul_nonneg (by norm_num [scalarLinearCoeffTwenty]) hX
  have hconst : 0 ≤ scalarConstantTwenty := by
    norm_num [scalarConstantTwenty]
  have hid : TwentyPosCap * ((19 + X ^ 2) * (1 + X)) -
      (-X ^ 2 + 38 * X + 19) =
      (TwentyPosCap * X + scalarSquareLinearTwenty) *
          (X - scalarCenterTwenty) ^ 2 +
        scalarLinearCoeffTwenty * X + scalarConstantTwenty := by
    simp only [TwentyPosCap, scalarSquareLinearTwenty, scalarCenterTwenty,
      scalarLinearCoeffTwenty, scalarConstantTwenty]
    ring
  have hP : 0 ≤ TwentyPosCap * ((19 + X ^ 2) * (1 + X)) -
      (-X ^ 2 + 38 * X + 19) := by
    rw [hid]
    exact add_nonneg (add_nonneg hprod hlin) hconst
  linarith

/-- Cauchy reduction for the twenty-entry scalar envelope. -/
lemma normalized_twenty_le_twentyPosCap_of_sq_sum_le {X Y : ℝ}
    (hX : 0 ≤ X) (hXY : X ^ 2 ≤ 19 * Y) :
    2 / (1 + Y) - 1 / (1 + X) ≤ TwentyPosCap := by
  have hY : 0 ≤ Y := by nlinarith [sq_nonneg X]
  have hYden : 0 < 1 + Y := by linarith
  have hXsqden : 0 < 19 + X ^ 2 := by positivity
  have hcompare : 2 / (1 + Y) ≤ 38 / (19 + X ^ 2) := by
    apply (div_le_div_iff₀ hYden hXsqden).2
    nlinarith
  exact (sub_le_sub_right hcompare (1 / (1 + X))).trans
    (normalized_twenty_le_twentyPosCap hX)

/-- Twenty-entry exponent-two absolute-coefficient cap. -/
lemma sum_abs_menuCoeff_two_le_twentyCap {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 20) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) :
    (∑ a ∈ t, |SafeAgents.Rough.menuCoeff t 2 q a|) ≤ TwentyCap := by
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
    (A := A) (t := t) 20 (by norm_num) ht hcard hp hpsum
    (c := TwentyPosCap)
    (fun hX hXY => normalized_twenty_le_twentyPosCap_of_sq_sum_le hX hXY)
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
        2 * TwentyPosCap - 1 := hbound
    _ = TwentyCap := by norm_num [TwentyPosCap, TwentyCap]

/-- The twenty-entry cap packaged as a finite menu-mean bound. -/
lemma menuMeanBound_fin_twenty_two_twentyCap :
    MenuMeanBound (Fin 20) 20 2 TwentyCap := by
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_two_le_twentyCap ht hcard hq

/-- The twenty-entry cap uniformly over all action types. -/
lemma universalMenuBound_twenty_two_twentyCap :
    UniversalMenuBound 20 2 TwentyCap := by
  classical
  intro Ar
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_two_le_twentyCap ht hcard hq

/-- Upper bound for the sharp twenty-entry exponent-two constant. -/
lemma sharpMenuConstant_twenty_two_le_twentyCap :
    sharpMenuConstant 20 2 ≤ TwentyCap :=
  sharpMenuConstant_le_of_bound (by norm_num) universalMenuBound_twenty_two_twentyCap


/-! ## A matching symmetric twenty-entry witness -/

/-- Expansion of a finite sum over `Fin 20`. -/
lemma sum_univ_twenty {M : Type} [AddCommMonoid M] (f : Fin 20 → M) :
    ∑ i, f i = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 + f 11 + f 12 + f 13 + f 14 + f 15 + f 16 + f 17 + f 18 + f 19 := by
  rw [Fin.sum_univ_castSucc,
    SafeAgents.Rough.Cap4.NineteenTwoMergeM4.sum_univ_nineteen]
  rfl

/-- The symmetric twenty-entry menu `(1, r, ..., r)`. -/
noncomputable def TwentyQOfTwo (r : ℝ) : Fin 20 → ℝ :=
  fun i => if i = 0 then 1 else r

lemma TwentyQOfTwo_pos {r : ℝ} (hr : 0 < r) : ∀ i, 0 < TwentyQOfTwo r i := by
  intro i
  fin_cases i <;> norm_num [TwentyQOfTwo, hr]

noncomputable def symDenTwentyTwo (r : ℝ) : ℝ := (r ^ 2 + 19) * (r + 19)
noncomputable def symZeroTwentyTwo (r : ℝ) : ℝ :=
  (r ^ 3 + 38 * r ^ 2 - 19 * r) / symDenTwentyTwo r
noncomputable def symOtherTwentyTwo (r : ℝ) : ℝ :=
  (-r ^ 2 + 2 * r + 19) / symDenTwentyTwo r
noncomputable def symValueTwentyTwo (r : ℝ) : ℝ :=
  (r ^ 3 + 57 * r ^ 2 - 57 * r - 361) / symDenTwentyTwo r

lemma symDenTwentyTwo_pos {r : ℝ} (hr : 0 < r) : 0 < symDenTwentyTwo r := by
  unfold symDenTwentyTwo
  positivity

/-- Exact formula for the exponent-two coefficients of the symmetric menu. -/
lemma menuCoeff_TwentyQOfTwo_apply {r : ℝ} (hr : 0 < r) (a : Fin 20) :
    menuCoeff (Finset.univ : Finset (Fin 20)) 2 (TwentyQOfTwo r) a =
      if a = 0 then symZeroTwentyTwo r else symOtherTwentyTwo r := by
  fin_cases a <;>
    norm_num [TwentyQOfTwo, symZeroTwentyTwo, symOtherTwentyTwo,
      symDenTwentyTwo, menuCoeff, menuDenWeight, menuNumWeight, sum_univ_twenty,
      Real.rpow_neg, Real.rpow_neg_one, Real.rpow_natCast] <;>
    field_simp [hr.ne'] <;> ring

/-- In the one-positive/19-negative sign regime, the absolute sum is
`symValueTwentyTwo`. -/
lemma coeffSum_TwentyQOfTwo_of_six_le {r : ℝ} (hr : 6 ≤ r) :
    (∑ a : Fin 20, |menuCoeff (Finset.univ : Finset (Fin 20)) 2
      (TwentyQOfTwo r) a|) = symValueTwentyTwo r := by
  have hr0 : 0 < r := by linarith
  have hD := symDenTwentyTwo_pos hr0
  have hzeroNum : 0 ≤ r ^ 3 + 38 * r ^ 2 - 19 * r := by
    rw [show r ^ 3 + 38 * r ^ 2 - 19 * r =
      r * (r ^ 2 + 38 * r - 19) by ring]
    exact mul_nonneg hr0.le (by nlinarith [sq_nonneg (r - 6), hr])
  have hotherNum : -r ^ 2 + 2 * r + 19 ≤ 0 := by
    have hnon : 0 ≤ (r - 6) * (r + 4) := mul_nonneg (by linarith) (by linarith)
    nlinarith
  have hzero : 0 ≤ symZeroTwentyTwo r := div_nonneg hzeroNum hD.le
  have hother : symOtherTwentyTwo r ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg hotherNum hD.le
  have h0 : menuCoeff (Finset.univ : Finset (Fin 20)) 2 (TwentyQOfTwo r) 0 =
      symZeroTwentyTwo r := by
    simpa using menuCoeff_TwentyQOfTwo_apply hr0 0
  have h1 : menuCoeff (Finset.univ : Finset (Fin 20)) 2 (TwentyQOfTwo r) 1 =
      symOtherTwentyTwo r := by
    simpa using menuCoeff_TwentyQOfTwo_apply hr0 1
  have h2 : menuCoeff (Finset.univ : Finset (Fin 20)) 2 (TwentyQOfTwo r) 2 =
      symOtherTwentyTwo r := by
    simpa using menuCoeff_TwentyQOfTwo_apply hr0 2
  have h3 : menuCoeff (Finset.univ : Finset (Fin 20)) 2 (TwentyQOfTwo r) 3 =
      symOtherTwentyTwo r := by
    simpa using menuCoeff_TwentyQOfTwo_apply hr0 3
  have h4 : menuCoeff (Finset.univ : Finset (Fin 20)) 2 (TwentyQOfTwo r) 4 =
      symOtherTwentyTwo r := by
    simpa using menuCoeff_TwentyQOfTwo_apply hr0 4
  have h5 : menuCoeff (Finset.univ : Finset (Fin 20)) 2 (TwentyQOfTwo r) 5 =
      symOtherTwentyTwo r := by
    simpa using menuCoeff_TwentyQOfTwo_apply hr0 5
  have h6 : menuCoeff (Finset.univ : Finset (Fin 20)) 2 (TwentyQOfTwo r) 6 =
      symOtherTwentyTwo r := by
    simpa using menuCoeff_TwentyQOfTwo_apply hr0 6
  have h7 : menuCoeff (Finset.univ : Finset (Fin 20)) 2 (TwentyQOfTwo r) 7 =
      symOtherTwentyTwo r := by
    simpa using menuCoeff_TwentyQOfTwo_apply hr0 7
  have h8 : menuCoeff (Finset.univ : Finset (Fin 20)) 2 (TwentyQOfTwo r) 8 =
      symOtherTwentyTwo r := by
    simpa using menuCoeff_TwentyQOfTwo_apply hr0 8
  have h9 : menuCoeff (Finset.univ : Finset (Fin 20)) 2 (TwentyQOfTwo r) 9 =
      symOtherTwentyTwo r := by
    simpa using menuCoeff_TwentyQOfTwo_apply hr0 9
  have h10 : menuCoeff (Finset.univ : Finset (Fin 20)) 2 (TwentyQOfTwo r) 10 =
      symOtherTwentyTwo r := by
    simpa using menuCoeff_TwentyQOfTwo_apply hr0 10
  have h11 : menuCoeff (Finset.univ : Finset (Fin 20)) 2 (TwentyQOfTwo r) 11 =
      symOtherTwentyTwo r := by
    simpa using menuCoeff_TwentyQOfTwo_apply hr0 11
  have h12 : menuCoeff (Finset.univ : Finset (Fin 20)) 2 (TwentyQOfTwo r) 12 =
      symOtherTwentyTwo r := by
    simpa using menuCoeff_TwentyQOfTwo_apply hr0 12
  have h13 : menuCoeff (Finset.univ : Finset (Fin 20)) 2 (TwentyQOfTwo r) 13 =
      symOtherTwentyTwo r := by
    simpa using menuCoeff_TwentyQOfTwo_apply hr0 13
  have h14 : menuCoeff (Finset.univ : Finset (Fin 20)) 2 (TwentyQOfTwo r) 14 =
      symOtherTwentyTwo r := by
    simpa using menuCoeff_TwentyQOfTwo_apply hr0 14
  have h15 : menuCoeff (Finset.univ : Finset (Fin 20)) 2 (TwentyQOfTwo r) 15 =
      symOtherTwentyTwo r := by
    simpa using menuCoeff_TwentyQOfTwo_apply hr0 15
  have h16 : menuCoeff (Finset.univ : Finset (Fin 20)) 2 (TwentyQOfTwo r) 16 =
      symOtherTwentyTwo r := by
    simpa using menuCoeff_TwentyQOfTwo_apply hr0 16
  have h17 : menuCoeff (Finset.univ : Finset (Fin 20)) 2 (TwentyQOfTwo r) 17 =
      symOtherTwentyTwo r := by
    simpa using menuCoeff_TwentyQOfTwo_apply hr0 17
  have h18 : menuCoeff (Finset.univ : Finset (Fin 20)) 2 (TwentyQOfTwo r) 18 =
      symOtherTwentyTwo r := by
    simpa using menuCoeff_TwentyQOfTwo_apply hr0 18
  have h19 : menuCoeff (Finset.univ : Finset (Fin 20)) 2 (TwentyQOfTwo r) 19 =
      symOtherTwentyTwo r := by
    simpa using menuCoeff_TwentyQOfTwo_apply hr0 19
  rw [sum_univ_twenty, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19]
  simp only [abs_of_nonneg hzero, abs_of_nonpos hother]
  unfold symValueTwentyTwo symZeroTwentyTwo symOtherTwentyTwo
  field_simp [hD.ne']
  ring

/-- Every point in the symmetric sign regime lower-bounds every sharp
constant with budget at least 20. -/
theorem TwentyQOfTwo_le_sharpMenuConstant {K : ℕ} (hK : 20 ≤ K)
    {r : ℝ} (hr : 6 ≤ r) :
    symValueTwentyTwo r ≤ sharpMenuConstant K 2 := by
  apply le_sharpMenuConstant_of_lowerBound (by norm_num : (1 : ℝ) ≤ 2)
  intro d hd
  have h20 : MenuMeanBound (Fin 20) 20 2 d :=
    SafeAgents.Rough.MenuNormalize.menuMeanBound_of_embedding (Fin.castLEEmb hK)
      (SafeAgents.Rough.MenuNormalize.menuMeanBound_mono_budget hK (hd (Fin K)))
  have hle := SafeAgents.Rough.Cap3.Bridge.coeffSum_le_of_menuMeanBound
    (t := (Finset.univ : Finset (Fin 20))) (by exact ⟨0, by simp⟩) (by simp)
    (q := TwentyQOfTwo r) (fun a _ => TwentyQOfTwo_pos (by linarith) a) h20
  rwa [coeffSum_TwentyQOfTwo_of_six_le hr] at hle

/-- The rational symmetric ratio `19 / scalarCenterTwenty`. -/
noncomputable def witnessRTwenty : ℝ := (237500000000000000000000000000000000 / 14551049627679583108810732991212191)

/-- Exact absolute-coefficient-sum value at `witnessRTwenty`. -/
noncomputable def witnessValueTwenty : ℝ := (155683733499498837506719253887758666383357313255404652760638607492542617902640462941651172840929866116129 / 86035404697516358555072858717572842921309810822655869175130602831945357097359537058348827159070133883871)

lemma witnessRTwenty_eq_19_div_scalarCenterTwenty :
    witnessRTwenty = 19 / scalarCenterTwenty := by
  norm_num [witnessRTwenty, scalarCenterTwenty]

lemma witnessRTwenty_six_le : 6 ≤ witnessRTwenty := by
  norm_num [witnessRTwenty]

lemma symValueTwentyTwo_witnessRTwenty :
    symValueTwentyTwo witnessRTwenty = witnessValueTwenty := by
  norm_num [symValueTwentyTwo, symDenTwentyTwo, witnessRTwenty,
    witnessValueTwenty]

lemma coeffSum_witnessRTwenty :
    (∑ a : Fin 20, |menuCoeff (Finset.univ : Finset (Fin 20)) 2
      (TwentyQOfTwo witnessRTwenty) a|) = witnessValueTwenty := by
  rw [coeffSum_TwentyQOfTwo_of_six_le witnessRTwenty_six_le]
  exact symValueTwentyTwo_witnessRTwenty

theorem witnessValueTwenty_le_sharpMenuConstant {K : ℕ} (hK : 20 ≤ K) :
    witnessValueTwenty ≤ sharpMenuConstant K 2 := by
  have h := TwentyQOfTwo_le_sharpMenuConstant hK
    (r := witnessRTwenty) witnessRTwenty_six_le
  rwa [symValueTwentyTwo_witnessRTwenty] at h

/-- Near-optimal exact rational bracket for the twenty-entry sharp constant. -/
theorem sharpMenuConstant_twenty_two_bracket :
    witnessValueTwenty ≤ sharpMenuConstant 20 2 ∧
      sharpMenuConstant 20 2 ≤ TwentyCap :=
  ⟨witnessValueTwenty_le_sharpMenuConstant (by norm_num),
    sharpMenuConstant_twenty_two_le_twentyCap⟩

lemma twenty_two_bracket_width_lt :
    0 < TwentyCap - witnessValueTwenty ∧
      TwentyCap - witnessValueTwenty < 1 / 10 ^ 30 := by
  constructor <;> norm_num [TwentyCap, witnessValueTwenty]

lemma twenty_two_bracket_width_lt_1e20 :
    0 < TwentyCap - witnessValueTwenty ∧
      TwentyCap - witnessValueTwenty < 1 / 10 ^ 20 := by
  have h := twenty_two_bracket_width_lt
  exact ⟨h.1, lt_trans h.2 (by norm_num)⟩

end SafeAgents.Rough.Cap4.TwentyTwoMergeM3
