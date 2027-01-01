import Trial.Rules.RoughCapFourTwentyTwoMerge

/-!
# Twenty-one-entry exponent-two cap by merging negative coefficients

For at most twenty-one entries there are at most twenty negative coefficients.
Cauchy--Schwarz and the general normalized merge reduce the absolute
coefficient sum to `40 / (20 + X²) - 1 / (1 + X)`.  The exact
square-plus-nonnegative-linear certificate below bounds this scalar envelope.
A rational symmetric witness gives a sharp-constant bracket of width below
`10⁻³⁰`.

The maximizing critical point satisfies
`X⁴ - 80X³ - 120X² - 80X + 400 = 0`.  The rational center used below is a
35-digit truncation of its relevant positive root; all subsequent constants
are exact rational numbers, and the certificate itself needs no numerical
approximation.
-/

namespace SafeAgents.Rough.Cap4.TwentyOneTwoMergeM4

open scoped Real
open Finset Set
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.FiniteMenuCap
open SafeAgents.Rough.Cap3.SharpBudget
open SafeAgents.Rough.Cap3.Bridge

variable {A : Type} [DecidableEq A]

/-! ## Exponent-two upper bound for `K = 21` -/

/-- Positive scalar cap for the twenty-one-entry envelope. -/
noncomputable def TwentyOnePosCap : ℝ := (14111340729869836358935795796617 / 10000000000000000000000000000000)

/-- Absolute-coefficient cap for twenty-one entries at exponent two. -/
noncomputable def TwentyOneCap : ℝ := (9111340729869836358935795796617 / 5000000000000000000000000000000)

/-- Center of the square in the exact scalar certificate. -/
noncomputable def scalarCenterTwentyOne : ℝ := (954355352861987456883133379026399 / 800000000000000000000000000000000)

/-- Linear factor multiplying the square in the scalar certificate. -/
noncomputable def scalarSquareLinearTwentyOne : ℝ := (23111769853558597845040767537065507028017241232311914052077892183 / 4000000000000000000000000000000000000000000000000000000000000000)

/-- Remaining nonnegative linear coefficient in the scalar certificate. -/
noncomputable def scalarLinearCoeffTwentyOne : ℝ := (11976013511141730032925194297660346445977008182168685493841898217051 / 6400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)

/-- Remaining positive constant in the scalar certificate. -/
noncomputable def scalarConstantTwentyOne : ℝ := (2728579787555773443126587702606954290353892350948493430603484346855804391851774098397914227879690217 / 2560000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)

/-- Exact square-plus-nonnegative-linear certificate for the `n = 20` scalar
envelope.  Every coefficient on the right is nonnegative on `X ≥ 0`. -/
lemma normalized_twentyone_le_twentyOnePosCap {X : ℝ} (hX : 0 ≤ X) :
    40 / (20 + X ^ 2) - 1 / (1 + X) ≤ TwentyOnePosCap := by
  have hXden : 0 < 1 + X := by linarith
  have hXsqden : 0 < 20 + X ^ 2 := by positivity
  have hden : 0 < (20 + X ^ 2) * (1 + X) := mul_pos hXsqden hXden
  have hg : 40 / (20 + X ^ 2) - 1 / (1 + X) =
      (-X ^ 2 + 40 * X + 20) / ((20 + X ^ 2) * (1 + X)) := by
    field_simp [hXden.ne', hXsqden.ne']
    ring
  rw [hg, div_le_iff₀ hden]
  have hfac : 0 ≤ TwentyOnePosCap * X + scalarSquareLinearTwentyOne := by
    have hmul : 0 ≤ TwentyOnePosCap * X :=
      mul_nonneg (by norm_num [TwentyOnePosCap]) hX
    have hq : 0 ≤ scalarSquareLinearTwentyOne := by
      norm_num [scalarSquareLinearTwentyOne]
    linarith
  have hprod : 0 ≤ (TwentyOnePosCap * X + scalarSquareLinearTwentyOne) *
      (X - scalarCenterTwentyOne) ^ 2 := mul_nonneg hfac (sq_nonneg _)
  have hlin : 0 ≤ scalarLinearCoeffTwentyOne * X :=
    mul_nonneg (by norm_num [scalarLinearCoeffTwentyOne]) hX
  have hconst : 0 ≤ scalarConstantTwentyOne := by
    norm_num [scalarConstantTwentyOne]
  have hid : TwentyOnePosCap * ((20 + X ^ 2) * (1 + X)) -
      (-X ^ 2 + 40 * X + 20) =
      (TwentyOnePosCap * X + scalarSquareLinearTwentyOne) *
          (X - scalarCenterTwentyOne) ^ 2 +
        scalarLinearCoeffTwentyOne * X + scalarConstantTwentyOne := by
    simp only [TwentyOnePosCap, scalarSquareLinearTwentyOne, scalarCenterTwentyOne,
      scalarLinearCoeffTwentyOne, scalarConstantTwentyOne]
    ring
  have hP : 0 ≤ TwentyOnePosCap * ((20 + X ^ 2) * (1 + X)) -
      (-X ^ 2 + 40 * X + 20) := by
    rw [hid]
    exact add_nonneg (add_nonneg hprod hlin) hconst
  linarith

/-- Cauchy reduction for the twenty-one-entry scalar envelope. -/
lemma normalized_twentyone_le_twentyOnePosCap_of_sq_sum_le {X Y : ℝ}
    (hX : 0 ≤ X) (hXY : X ^ 2 ≤ 20 * Y) :
    2 / (1 + Y) - 1 / (1 + X) ≤ TwentyOnePosCap := by
  have hY : 0 ≤ Y := by nlinarith [sq_nonneg X]
  have hYden : 0 < 1 + Y := by linarith
  have hXsqden : 0 < 20 + X ^ 2 := by positivity
  have hcompare : 2 / (1 + Y) ≤ 40 / (20 + X ^ 2) := by
    apply (div_le_div_iff₀ hYden hXsqden).2
    nlinarith
  exact (sub_le_sub_right hcompare (1 / (1 + X))).trans
    (normalized_twentyone_le_twentyOnePosCap hX)

/-- Twenty-one-entry exponent-two absolute-coefficient cap. -/
lemma sum_abs_menuCoeff_two_le_twentyOneCap {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 21) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) :
    (∑ a ∈ t, |SafeAgents.Rough.menuCoeff t 2 q a|) ≤ TwentyOneCap := by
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
    (A := A) (t := t) 21 (by norm_num) ht hcard hp hpsum
    (c := TwentyOnePosCap)
    (fun hX hXY => normalized_twentyone_le_twentyOnePosCap_of_sq_sum_le hX hXY)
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
        2 * TwentyOnePosCap - 1 := hbound
    _ = TwentyOneCap := by norm_num [TwentyOnePosCap, TwentyOneCap]

/-- The twenty-one-entry cap packaged as a finite menu-mean bound. -/
lemma menuMeanBound_fin_twentyone_two_twentyOneCap :
    MenuMeanBound (Fin 21) 21 2 TwentyOneCap := by
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_two_le_twentyOneCap ht hcard hq

/-- The twenty-one-entry cap uniformly over all action types. -/
lemma universalMenuBound_twentyone_two_twentyOneCap :
    UniversalMenuBound 21 2 TwentyOneCap := by
  classical
  intro Ar
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_two_le_twentyOneCap ht hcard hq

/-- Upper bound for the sharp twenty-one-entry exponent-two constant. -/
lemma sharpMenuConstant_twentyone_two_le_twentyOneCap :
    sharpMenuConstant 21 2 ≤ TwentyOneCap :=
  sharpMenuConstant_le_of_bound (by norm_num) universalMenuBound_twentyone_two_twentyOneCap


/-! ## A matching symmetric twenty-one-entry witness -/

/-- Expansion of a finite sum over `Fin 21`. -/
lemma sum_univ_twentyone {M : Type} [AddCommMonoid M] (f : Fin 21 → M) :
    ∑ i, f i = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 + f 11 + f 12 + f 13 + f 14 + f 15 + f 16 + f 17 + f 18 + f 19 + f 20 := by
  rw [Fin.sum_univ_castSucc,
    SafeAgents.Rough.Cap4.TwentyTwoMergeM3.sum_univ_twenty]
  rfl

/-- The symmetric twenty-one-entry menu `(1, r, ..., r)`. -/
noncomputable def TwentyOneQOfTwo (r : ℝ) : Fin 21 → ℝ :=
  fun i => if i = 0 then 1 else r

lemma TwentyOneQOfTwo_pos {r : ℝ} (hr : 0 < r) : ∀ i, 0 < TwentyOneQOfTwo r i := by
  intro i
  fin_cases i <;> norm_num [TwentyOneQOfTwo, hr]

noncomputable def symDenTwentyOneTwo (r : ℝ) : ℝ := (r ^ 2 + 20) * (r + 20)
noncomputable def symZeroTwentyOneTwo (r : ℝ) : ℝ :=
  (r ^ 3 + 40 * r ^ 2 - 20 * r) / symDenTwentyOneTwo r
noncomputable def symOtherTwentyOneTwo (r : ℝ) : ℝ :=
  (-r ^ 2 + 2 * r + 20) / symDenTwentyOneTwo r
noncomputable def symValueTwentyOneTwo (r : ℝ) : ℝ :=
  (r ^ 3 + 60 * r ^ 2 - 60 * r - 400) / symDenTwentyOneTwo r

lemma symDenTwentyOneTwo_pos {r : ℝ} (hr : 0 < r) : 0 < symDenTwentyOneTwo r := by
  unfold symDenTwentyOneTwo
  positivity

set_option maxHeartbeats 1000000 in
/-- Exact formula for the exponent-two coefficients of the symmetric menu. -/
lemma menuCoeff_TwentyOneQOfTwo_apply {r : ℝ} (hr : 0 < r) (a : Fin 21) :
    menuCoeff (Finset.univ : Finset (Fin 21)) 2 (TwentyOneQOfTwo r) a =
      if a = 0 then symZeroTwentyOneTwo r else symOtherTwentyOneTwo r := by
  fin_cases a <;>
    norm_num [TwentyOneQOfTwo, symZeroTwentyOneTwo, symOtherTwentyOneTwo,
      symDenTwentyOneTwo, menuCoeff, menuDenWeight, menuNumWeight,
      sum_univ_twentyone, Real.rpow_neg, Real.rpow_neg_one,
      Real.rpow_natCast] <;>
    field_simp [hr.ne'] <;> ring

/-- In the one-positive/20-negative sign regime, the absolute sum is
`symValueTwentyOneTwo`. -/
lemma coeffSum_TwentyOneQOfTwo_of_six_le {r : ℝ} (hr : 6 ≤ r) :
    (∑ a : Fin 21, |menuCoeff (Finset.univ : Finset (Fin 21)) 2
      (TwentyOneQOfTwo r) a|) = symValueTwentyOneTwo r := by
  have hr0 : 0 < r := by linarith
  have hD := symDenTwentyOneTwo_pos hr0
  have hzeroNum : 0 ≤ r ^ 3 + 40 * r ^ 2 - 20 * r := by
    rw [show r ^ 3 + 40 * r ^ 2 - 20 * r =
      r * (r ^ 2 + 40 * r - 20) by ring]
    exact mul_nonneg hr0.le (by nlinarith [sq_nonneg (r - 6), hr])
  have hotherNum : -r ^ 2 + 2 * r + 20 ≤ 0 := by
    have hnon : 0 ≤ (r - 6) * (r + 4) := mul_nonneg (by linarith) (by linarith)
    nlinarith
  have hzero : 0 ≤ symZeroTwentyOneTwo r := div_nonneg hzeroNum hD.le
  have hother : symOtherTwentyOneTwo r ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg hotherNum hD.le
  have h0 : menuCoeff (Finset.univ : Finset (Fin 21)) 2 (TwentyOneQOfTwo r) 0 =
      symZeroTwentyOneTwo r := by
    simpa using menuCoeff_TwentyOneQOfTwo_apply hr0 0
  have h1 : menuCoeff (Finset.univ : Finset (Fin 21)) 2 (TwentyOneQOfTwo r) 1 =
      symOtherTwentyOneTwo r := by
    simpa using menuCoeff_TwentyOneQOfTwo_apply hr0 1
  have h2 : menuCoeff (Finset.univ : Finset (Fin 21)) 2 (TwentyOneQOfTwo r) 2 =
      symOtherTwentyOneTwo r := by
    simpa using menuCoeff_TwentyOneQOfTwo_apply hr0 2
  have h3 : menuCoeff (Finset.univ : Finset (Fin 21)) 2 (TwentyOneQOfTwo r) 3 =
      symOtherTwentyOneTwo r := by
    simpa using menuCoeff_TwentyOneQOfTwo_apply hr0 3
  have h4 : menuCoeff (Finset.univ : Finset (Fin 21)) 2 (TwentyOneQOfTwo r) 4 =
      symOtherTwentyOneTwo r := by
    simpa using menuCoeff_TwentyOneQOfTwo_apply hr0 4
  have h5 : menuCoeff (Finset.univ : Finset (Fin 21)) 2 (TwentyOneQOfTwo r) 5 =
      symOtherTwentyOneTwo r := by
    simpa using menuCoeff_TwentyOneQOfTwo_apply hr0 5
  have h6 : menuCoeff (Finset.univ : Finset (Fin 21)) 2 (TwentyOneQOfTwo r) 6 =
      symOtherTwentyOneTwo r := by
    simpa using menuCoeff_TwentyOneQOfTwo_apply hr0 6
  have h7 : menuCoeff (Finset.univ : Finset (Fin 21)) 2 (TwentyOneQOfTwo r) 7 =
      symOtherTwentyOneTwo r := by
    simpa using menuCoeff_TwentyOneQOfTwo_apply hr0 7
  have h8 : menuCoeff (Finset.univ : Finset (Fin 21)) 2 (TwentyOneQOfTwo r) 8 =
      symOtherTwentyOneTwo r := by
    simpa using menuCoeff_TwentyOneQOfTwo_apply hr0 8
  have h9 : menuCoeff (Finset.univ : Finset (Fin 21)) 2 (TwentyOneQOfTwo r) 9 =
      symOtherTwentyOneTwo r := by
    simpa using menuCoeff_TwentyOneQOfTwo_apply hr0 9
  have h10 : menuCoeff (Finset.univ : Finset (Fin 21)) 2 (TwentyOneQOfTwo r) 10 =
      symOtherTwentyOneTwo r := by
    simpa using menuCoeff_TwentyOneQOfTwo_apply hr0 10
  have h11 : menuCoeff (Finset.univ : Finset (Fin 21)) 2 (TwentyOneQOfTwo r) 11 =
      symOtherTwentyOneTwo r := by
    simpa using menuCoeff_TwentyOneQOfTwo_apply hr0 11
  have h12 : menuCoeff (Finset.univ : Finset (Fin 21)) 2 (TwentyOneQOfTwo r) 12 =
      symOtherTwentyOneTwo r := by
    simpa using menuCoeff_TwentyOneQOfTwo_apply hr0 12
  have h13 : menuCoeff (Finset.univ : Finset (Fin 21)) 2 (TwentyOneQOfTwo r) 13 =
      symOtherTwentyOneTwo r := by
    simpa using menuCoeff_TwentyOneQOfTwo_apply hr0 13
  have h14 : menuCoeff (Finset.univ : Finset (Fin 21)) 2 (TwentyOneQOfTwo r) 14 =
      symOtherTwentyOneTwo r := by
    simpa using menuCoeff_TwentyOneQOfTwo_apply hr0 14
  have h15 : menuCoeff (Finset.univ : Finset (Fin 21)) 2 (TwentyOneQOfTwo r) 15 =
      symOtherTwentyOneTwo r := by
    simpa using menuCoeff_TwentyOneQOfTwo_apply hr0 15
  have h16 : menuCoeff (Finset.univ : Finset (Fin 21)) 2 (TwentyOneQOfTwo r) 16 =
      symOtherTwentyOneTwo r := by
    simpa using menuCoeff_TwentyOneQOfTwo_apply hr0 16
  have h17 : menuCoeff (Finset.univ : Finset (Fin 21)) 2 (TwentyOneQOfTwo r) 17 =
      symOtherTwentyOneTwo r := by
    simpa using menuCoeff_TwentyOneQOfTwo_apply hr0 17
  have h18 : menuCoeff (Finset.univ : Finset (Fin 21)) 2 (TwentyOneQOfTwo r) 18 =
      symOtherTwentyOneTwo r := by
    simpa using menuCoeff_TwentyOneQOfTwo_apply hr0 18
  have h19 : menuCoeff (Finset.univ : Finset (Fin 21)) 2 (TwentyOneQOfTwo r) 19 =
      symOtherTwentyOneTwo r := by
    simpa using menuCoeff_TwentyOneQOfTwo_apply hr0 19
  have h20 : menuCoeff (Finset.univ : Finset (Fin 21)) 2 (TwentyOneQOfTwo r) 20 =
      symOtherTwentyOneTwo r := by
    simpa using menuCoeff_TwentyOneQOfTwo_apply hr0 20
  rw [sum_univ_twentyone, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20]
  simp only [abs_of_nonneg hzero, abs_of_nonpos hother]
  unfold symValueTwentyOneTwo symZeroTwentyOneTwo symOtherTwentyOneTwo
  field_simp [hD.ne']
  ring

/-- Every point in the symmetric sign regime lower-bounds every sharp
constant with budget at least 21. -/
theorem TwentyOneQOfTwo_le_sharpMenuConstant {K : ℕ} (hK : 21 ≤ K)
    {r : ℝ} (hr : 6 ≤ r) :
    symValueTwentyOneTwo r ≤ sharpMenuConstant K 2 := by
  apply le_sharpMenuConstant_of_lowerBound (by norm_num : (1 : ℝ) ≤ 2)
  intro d hd
  have h21 : MenuMeanBound (Fin 21) 21 2 d :=
    SafeAgents.Rough.MenuNormalize.menuMeanBound_of_embedding (Fin.castLEEmb hK)
      (SafeAgents.Rough.MenuNormalize.menuMeanBound_mono_budget hK (hd (Fin K)))
  have hle := SafeAgents.Rough.Cap3.Bridge.coeffSum_le_of_menuMeanBound
    (t := (Finset.univ : Finset (Fin 21))) (by exact ⟨0, by simp⟩) (by simp)
    (q := TwentyOneQOfTwo r) (fun a _ => TwentyOneQOfTwo_pos (by linarith) a) h21
  rwa [coeffSum_TwentyOneQOfTwo_of_six_le hr] at hle

/-- The rational symmetric ratio `20 / scalarCenterTwentyOne`. -/
noncomputable def witnessRTwentyOne : ℝ := (16000000000000000000000000000000000 / 954355352861987456883133379026399)

/-- Exact absolute-coefficient-sum value at `witnessRTwentyOne`. -/
noncomputable def witnessValueTwentyOne : ℝ := (14610706117530435538186096929636428881099546390352859377113193963637428413011995443234632971936600267 / 8017868363561441811067594054584125467675856581992488187076065285855371586988004556765367028063399733)

lemma witnessRTwentyOne_eq_20_div_scalarCenterTwentyOne :
    witnessRTwentyOne = 20 / scalarCenterTwentyOne := by
  norm_num [witnessRTwentyOne, scalarCenterTwentyOne]

lemma witnessRTwentyOne_six_le : 6 ≤ witnessRTwentyOne := by
  norm_num [witnessRTwentyOne]

lemma symValueTwentyOneTwo_witnessRTwentyOne :
    symValueTwentyOneTwo witnessRTwentyOne = witnessValueTwentyOne := by
  norm_num [symValueTwentyOneTwo, symDenTwentyOneTwo, witnessRTwentyOne,
    witnessValueTwentyOne]

lemma coeffSum_witnessRTwentyOne :
    (∑ a : Fin 21, |menuCoeff (Finset.univ : Finset (Fin 21)) 2
      (TwentyOneQOfTwo witnessRTwentyOne) a|) = witnessValueTwentyOne := by
  rw [coeffSum_TwentyOneQOfTwo_of_six_le witnessRTwentyOne_six_le]
  exact symValueTwentyOneTwo_witnessRTwentyOne

theorem witnessValueTwentyOne_le_sharpMenuConstant {K : ℕ} (hK : 21 ≤ K) :
    witnessValueTwentyOne ≤ sharpMenuConstant K 2 := by
  have h := TwentyOneQOfTwo_le_sharpMenuConstant hK
    (r := witnessRTwentyOne) witnessRTwentyOne_six_le
  rwa [symValueTwentyOneTwo_witnessRTwentyOne] at h

/-- Near-optimal exact rational bracket for the twenty-one-entry sharp constant. -/
theorem sharpMenuConstant_twentyone_two_bracket :
    witnessValueTwentyOne ≤ sharpMenuConstant 21 2 ∧
      sharpMenuConstant 21 2 ≤ TwentyOneCap :=
  ⟨witnessValueTwentyOne_le_sharpMenuConstant (by norm_num),
    sharpMenuConstant_twentyone_two_le_twentyOneCap⟩

lemma twentyone_two_bracket_width_lt_1e30 :
    0 < TwentyOneCap - witnessValueTwentyOne ∧
      TwentyOneCap - witnessValueTwentyOne < 1 / 10 ^ 30 := by
  constructor <;> norm_num [TwentyOneCap, witnessValueTwentyOne]

lemma twentyone_two_bracket_width_lt_1e20 :
    0 < TwentyOneCap - witnessValueTwentyOne ∧
      TwentyOneCap - witnessValueTwentyOne < 1 / 10 ^ 20 := by
  have h := twentyone_two_bracket_width_lt_1e30
  exact ⟨h.1, lt_trans h.2 (by norm_num)⟩

end SafeAgents.Rough.Cap4.TwentyOneTwoMergeM4
