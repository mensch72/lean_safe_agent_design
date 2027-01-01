import Trial.Rules.RoughCapFourK40TwoMerge

/-!
# Forty-one-entry exponent-two cap by merging negative coefficients

For at most forty-one entries there are at most forty negative coefficients.
Cauchy--Schwarz and the general normalized merge reduce the absolute
coefficient sum to `80 / (40 + X²) - 1 / (1 + X)`.  The exact
square-plus-nonnegative-linear certificate below bounds this scalar envelope.
A rational symmetric witness gives a sharp-constant bracket of width below
`10⁻⁵⁰`.

The maximizing critical point satisfies
`X⁴ - 160X³ - 240X² - 160X + 1600 = 0`.  The rational center used below is a
50-decimal truncation of its relevant positive root; all subsequent constants
are exact rational numbers, and the certificate itself needs no numerical
approximation.
-/

namespace SafeAgents.Rough.Cap4.FortyOneTwoMergeM7

open scoped Real
open Finset Set
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.FiniteMenuCap
open SafeAgents.Rough.Cap3.SharpBudget
open SafeAgents.Rough.Cap3.Bridge

variable {A : Type} [DecidableEq A]

/-! ## Exponent-two upper bound for `K = 41` -/

/-- Positive scalar cap for the fortyone-entry envelope. -/
noncomputable def FortyOnePosCap : ℝ := (149520558233105781260377368893592623354106651428803 / 100000000000000000000000000000000000000000000000000)

/-- Absolute-coefficient cap for fortyone entries at exponent two. -/
noncomputable def FortyOneCap : ℝ := (99520558233105781260377368893592623354106651428803 / 50000000000000000000000000000000000000000000000000)

/-- Center of the square in the exact scalar certificate. -/
noncomputable def scalarCenterFortyOne : ℝ := (163710453563847110333310850555655454442675959365983 / 100000000000000000000000000000000000000000000000000)

/-- Linear factor multiplying the square in the scalar certificate. -/
noncomputable def scalarSquareLinearFortyOne : ℝ := (36954106317116650805234383985386625119870049506418154117157301728479750675029947224092102856944608349 / 5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)

/-- Remaining nonnegative linear coefficient in the scalar certificate. -/
noncomputable def scalarLinearCoeffFortyOne : ℝ := (16457375570850165156467407076555520585709313427024623688045732234554869154299365839509998420865176201 / 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)

/-- Remaining positive constant in the scalar certificate. -/
noncomputable def scalarConstantFortyOne : ℝ := (4111251702361255930366378357963647160326229073280578463109548198959260991836063158040547557790007745189465150135012180388307715385661503151616153143139 / 50000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)

/-- Exact square-plus-nonnegative-linear certificate for the `n = 40` scalar
envelope.  Every coefficient on the right is nonnegative on `X ≥ 0`. -/
lemma normalized_fortyone_le_fortyonePosCap {X : ℝ} (hX : 0 ≤ X) :
    80 / (40 + X ^ 2) - 1 / (1 + X) ≤ FortyOnePosCap := by
  have hXden : 0 < 1 + X := by linarith
  have hXsqden : 0 < 40 + X ^ 2 := by positivity
  have hden : 0 < (40 + X ^ 2) * (1 + X) := mul_pos hXsqden hXden
  have hg : 80 / (40 + X ^ 2) - 1 / (1 + X) =
      (-X ^ 2 + 80 * X + 40) / ((40 + X ^ 2) * (1 + X)) := by
    field_simp [hXden.ne', hXsqden.ne']
    ring
  rw [hg, div_le_iff₀ hden]
  have hfac : 0 ≤ FortyOnePosCap * X + scalarSquareLinearFortyOne := by
    have hmul : 0 ≤ FortyOnePosCap * X :=
      mul_nonneg (by norm_num [FortyOnePosCap]) hX
    have hq : 0 ≤ scalarSquareLinearFortyOne := by
      norm_num [scalarSquareLinearFortyOne]
    linarith
  have hprod : 0 ≤ (FortyOnePosCap * X + scalarSquareLinearFortyOne) *
      (X - scalarCenterFortyOne) ^ 2 := mul_nonneg hfac (sq_nonneg _)
  have hlin : 0 ≤ scalarLinearCoeffFortyOne * X :=
    mul_nonneg (by norm_num [scalarLinearCoeffFortyOne]) hX
  have hconst : 0 ≤ scalarConstantFortyOne := by
    norm_num [scalarConstantFortyOne]
  have hid : FortyOnePosCap * ((40 + X ^ 2) * (1 + X)) -
      (-X ^ 2 + 80 * X + 40) =
      (FortyOnePosCap * X + scalarSquareLinearFortyOne) *
          (X - scalarCenterFortyOne) ^ 2 +
        scalarLinearCoeffFortyOne * X + scalarConstantFortyOne := by
    simp only [FortyOnePosCap, scalarSquareLinearFortyOne, scalarCenterFortyOne,
      scalarLinearCoeffFortyOne, scalarConstantFortyOne]
    ring
  have hP : 0 ≤ FortyOnePosCap * ((40 + X ^ 2) * (1 + X)) -
      (-X ^ 2 + 80 * X + 40) := by
    rw [hid]
    exact add_nonneg (add_nonneg hprod hlin) hconst
  linarith

/-- Cauchy reduction for the fortyone-entry scalar envelope. -/
lemma normalized_fortyone_le_fortyonePosCap_of_sq_sum_le {X Y : ℝ}
    (hX : 0 ≤ X) (hXY : X ^ 2 ≤ 40 * Y) :
    2 / (1 + Y) - 1 / (1 + X) ≤ FortyOnePosCap := by
  have hY : 0 ≤ Y := by nlinarith [sq_nonneg X]
  have hYden : 0 < 1 + Y := by linarith
  have hXsqden : 0 < 40 + X ^ 2 := by positivity
  have hcompare : 2 / (1 + Y) ≤ 80 / (40 + X ^ 2) := by
    apply (div_le_div_iff₀ hYden hXsqden).2
    nlinarith
  exact (sub_le_sub_right hcompare (1 / (1 + X))).trans
    (normalized_fortyone_le_fortyonePosCap hX)

/-- FortyOne-entry exponent-two absolute-coefficient cap. -/
lemma sum_abs_menuCoeff_two_le_fortyoneCap {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 41) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) :
    (∑ a ∈ t, |SafeAgents.Rough.menuCoeff t 2 q a|) ≤ FortyOneCap := by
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
    (A := A) (t := t) 41 (by norm_num) ht hcard hp hpsum
    (c := FortyOnePosCap)
    (fun hX hXY => normalized_fortyone_le_fortyonePosCap_of_sq_sum_le hX hXY)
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
        2 * FortyOnePosCap - 1 := hbound
    _ = FortyOneCap := by norm_num [FortyOnePosCap, FortyOneCap]

/-- The fortyone-entry cap packaged as a finite menu-mean bound. -/
lemma menuMeanBound_fin_fortyone_two_fortyoneCap :
    MenuMeanBound (Fin 41) 41 2 FortyOneCap := by
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_two_le_fortyoneCap ht hcard hq

/-- The fortyone-entry cap uniformly over all action types. -/
lemma universalMenuBound_fortyone_two_fortyoneCap :
    UniversalMenuBound 41 2 FortyOneCap := by
  classical
  intro Ar
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_two_le_fortyoneCap ht hcard hq

/-- Upper bound for the sharp fortyone-entry exponent-two constant. -/
lemma sharpMenuConstant_fortyone_two_le_fortyoneCap :
    sharpMenuConstant 41 2 ≤ FortyOneCap :=
  sharpMenuConstant_le_of_bound (by norm_num) universalMenuBound_fortyone_two_fortyoneCap


/-! ## A matching symmetric fortyone-entry witness -/

/-- Expansion of a finite sum over `Fin 41`. -/
lemma sum_univ_fortyone {M : Type} [AddCommMonoid M] (f : Fin 41 → M) :
    ∑ i, f i = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 + f 11 + f 12 + f 13 + f 14 + f 15 + f 16 + f 17 + f 18 + f 19 + f 20 + f 21 + f 22 + f 23 + f 24 + f 25 + f 26 + f 27 + f 28 + f 29 + f 30 + f 31 + f 32 + f 33 + f 34 + f 35 + f 36 + f 37 + f 38 + f 39 + f 40 := by
  rw [Fin.sum_univ_castSucc,
    SafeAgents.Rough.Cap4.FortyTwoMergeM1.sum_univ_forty
      (fun i : Fin 40 => f i.castSucc)]
  rfl

/-- The symmetric fortyone-entry menu `(1, r, ..., r)`. -/
noncomputable def FortyOneQOfTwo (r : ℝ) : Fin 41 → ℝ :=
  fun i => if i = 0 then 1 else r

lemma FortyOneQOfTwo_pos {r : ℝ} (hr : 0 < r) : ∀ i, 0 < FortyOneQOfTwo r i := by
  intro i
  fin_cases i <;> norm_num [FortyOneQOfTwo, hr]

noncomputable def symDenFortyOne (r : ℝ) : ℝ := (r ^ 2 + 40) * (r + 40)
noncomputable def symZeroFortyOne (r : ℝ) : ℝ :=
  (r ^ 3 + 80 * r ^ 2 - 40 * r) / symDenFortyOne r
noncomputable def symOtherFortyOne (r : ℝ) : ℝ :=
  (-r ^ 2 + 2 * r + 40) / symDenFortyOne r
noncomputable def symValueFortyOne (r : ℝ) : ℝ :=
  (r ^ 3 + 120 * r ^ 2 - 120 * r - 1600) / symDenFortyOne r

lemma symDenFortyOne_pos {r : ℝ} (hr : 0 < r) : 0 < symDenFortyOne r := by
  unfold symDenFortyOne
  positivity

set_option maxHeartbeats 8000000 in
/-- Exact formula for the exponent-two coefficients of the symmetric menu. -/
lemma menuCoeff_FortyOneQOfTwo_apply {r : ℝ} (hr : 0 < r) (a : Fin 41) :
    menuCoeff (Finset.univ : Finset (Fin 41)) 2 (FortyOneQOfTwo r) a =
      if a = 0 then symZeroFortyOne r else symOtherFortyOne r := by
  fin_cases a <;>
    norm_num [FortyOneQOfTwo, symZeroFortyOne, symOtherFortyOne,
      symDenFortyOne, menuCoeff, menuDenWeight, menuNumWeight,
      sum_univ_fortyone, Real.rpow_neg, Real.rpow_neg_one,
      Real.rpow_natCast] <;>
    field_simp [hr.ne'] <;> ring

/-- In the one-positive/40-negative sign regime, the absolute sum is
`symValueFortyOne`. -/
lemma coeffSum_FortyOneQOfTwo_of_eight_le {r : ℝ} (hr : 8 ≤ r) :
    (∑ a : Fin 41, |menuCoeff (Finset.univ : Finset (Fin 41)) 2
      (FortyOneQOfTwo r) a|) = symValueFortyOne r := by
  have hr0 : 0 < r := by linarith
  have hD := symDenFortyOne_pos hr0
  have hzeroNum : 0 ≤ r ^ 3 + 80 * r ^ 2 - 40 * r := by
    have hfac : 0 ≤ r * (r ^ 2 + 80 * r - 40) := by
      apply mul_nonneg hr0.le
      nlinarith [sq_nonneg r, hr]
    nlinarith [hfac]
  have hotherNum : -r ^ 2 + 2 * r + 40 ≤ 0 := by
    have hnon : 0 ≤ (r - 8) * (r + 6) :=
      mul_nonneg (by linarith) (by linarith)
    nlinarith [hnon]
  have hzero : 0 ≤ symZeroFortyOne r := div_nonneg hzeroNum hD.le
  have hother : symOtherFortyOne r ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg hotherNum hD.le
  have h0abs : |menuCoeff (Finset.univ : Finset (Fin 41)) 2
      (FortyOneQOfTwo r) 0| = symZeroFortyOne r := by
    rw [menuCoeff_FortyOneQOfTwo_apply hr0 0]
    simp [abs_of_nonneg hzero]
  have hotherAbs : ∀ a ∈ (Finset.univ.erase (0 : Fin 41)),
      |menuCoeff (Finset.univ : Finset (Fin 41)) 2 (FortyOneQOfTwo r) a| =
        -symOtherFortyOne r := by
    intro a ha
    have ha0 : a ≠ 0 := (Finset.mem_erase.mp ha).1
    rw [menuCoeff_FortyOneQOfTwo_apply hr0 a]
    simp [ha0, abs_of_nonpos hother]
  have hsplit : (∑ a : Fin 41, |menuCoeff (Finset.univ : Finset (Fin 41)) 2
      (FortyOneQOfTwo r) a|) =
      |menuCoeff (Finset.univ : Finset (Fin 41)) 2 (FortyOneQOfTwo r) 0| +
        ∑ a ∈ (Finset.univ.erase (0 : Fin 41)),
          |menuCoeff (Finset.univ : Finset (Fin 41)) 2 (FortyOneQOfTwo r) a| := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin 41))]
  rw [hsplit, h0abs, Finset.sum_congr rfl hotherAbs, Finset.sum_const]
  simp only [nsmul_eq_mul]
  have hcard : ((Finset.univ.erase (0 : Fin 41)).card : ℝ) = 40 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _)]
    norm_num
  rw [hcard]
  unfold symValueFortyOne symZeroFortyOne symOtherFortyOne
  field_simp [hD.ne']
  ring

/-- Every point in the symmetric sign regime lower-bounds every sharp
constant with budget at least 41. -/
theorem FortyOneQOfTwo_le_sharpMenuConstant {K : ℕ} (hK : 41 ≤ K)
    {r : ℝ} (hr : 8 ≤ r) :
    symValueFortyOne r ≤ sharpMenuConstant K 2 := by
  apply le_sharpMenuConstant_of_lowerBound (by norm_num : (1 : ℝ) ≤ 2)
  intro d hd
  have h40 : MenuMeanBound (Fin 41) 41 2 d :=
    SafeAgents.Rough.MenuNormalize.menuMeanBound_of_embedding (Fin.castLEEmb hK)
      (SafeAgents.Rough.MenuNormalize.menuMeanBound_mono_budget hK (hd (Fin K)))
  have hle := SafeAgents.Rough.Cap3.Bridge.coeffSum_le_of_menuMeanBound
    (t := (Finset.univ : Finset (Fin 41))) (by exact ⟨0, by simp⟩) (by simp)
    (q := FortyOneQOfTwo r) (fun a _ => FortyOneQOfTwo_pos (by linarith) a) h40
  rwa [coeffSum_FortyOneQOfTwo_of_eight_le hr] at hle

/-- The rational symmetric ratio `40 / scalarCenterFortyOne`. -/
noncomputable def witnessRFortyOne : ℝ := (4000000000000000000000000000000000000000000000000000 / 163710453563847110333310850555655454442675959365983)

/-- Exact absolute-coefficient-sum value at `witnessRFortyOne`. -/
noncomputable def witnessValueFortyOne : ℝ := (224024588194035184268395577263340226504682749833920166278019624242337527198086709067622551052452390896638859929067597565763034135440588952399266985682913 / 112551914986904084059154150725750874190907734138724068899145560087294623165944555523745962519680097845561140070932402434236965864559411047600733014317087)

lemma witnessRFortyOne_eq_40_div_scalarCenterFortyOne :
    witnessRFortyOne = 40 / scalarCenterFortyOne := by
  norm_num [witnessRFortyOne, scalarCenterFortyOne]

lemma witnessRFortyOne_eight_le : 8 ≤ witnessRFortyOne := by
  norm_num [witnessRFortyOne]

lemma symValueFortyOne_witnessRFortyOne :
    symValueFortyOne witnessRFortyOne = witnessValueFortyOne := by
  norm_num [symValueFortyOne, symDenFortyOne, witnessRFortyOne,
    witnessValueFortyOne]

lemma coeffSum_witnessRFortyOne :
    (∑ a : Fin 41, |menuCoeff (Finset.univ : Finset (Fin 41)) 2
      (FortyOneQOfTwo witnessRFortyOne) a|) = witnessValueFortyOne := by
  rw [coeffSum_FortyOneQOfTwo_of_eight_le witnessRFortyOne_eight_le]
  exact symValueFortyOne_witnessRFortyOne

theorem witnessValueFortyOne_le_sharpMenuConstant {K : ℕ} (hK : 41 ≤ K) :
    witnessValueFortyOne ≤ sharpMenuConstant K 2 := by
  have h := FortyOneQOfTwo_le_sharpMenuConstant hK
    (r := witnessRFortyOne) witnessRFortyOne_eight_le
  rwa [symValueFortyOne_witnessRFortyOne] at h

/-- Near-optimal exact rational bracket for the fortyone-entry sharp constant. -/
theorem sharpMenuConstant_fortyone_two_bracket :
    witnessValueFortyOne ≤ sharpMenuConstant 41 2 ∧
      sharpMenuConstant 41 2 ≤ FortyOneCap :=
  ⟨witnessValueFortyOne_le_sharpMenuConstant (by norm_num),
    sharpMenuConstant_fortyone_two_le_fortyoneCap⟩

lemma fortyone_two_bracket_width_lt_1e50 :
    0 < FortyOneCap - witnessValueFortyOne ∧
      FortyOneCap - witnessValueFortyOne < 1 / 10 ^ 50 := by
  constructor <;> norm_num [FortyOneCap, witnessValueFortyOne]

lemma fortyone_two_bracket_width_lt_1e49 :
    0 < FortyOneCap - witnessValueFortyOne ∧
      FortyOneCap - witnessValueFortyOne < 1 / 10 ^ 49 := by
  constructor <;> norm_num [FortyOneCap, witnessValueFortyOne]

lemma fortyone_two_bracket_width_lt_1e48 :
    0 < FortyOneCap - witnessValueFortyOne ∧
      FortyOneCap - witnessValueFortyOne < 1 / 10 ^ 48 := by
  have h := fortyone_two_bracket_width_lt_1e49
  exact ⟨h.1, lt_trans h.2 (by norm_num)⟩

lemma fortyone_two_bracket_width_lt_1e47 :
    0 < FortyOneCap - witnessValueFortyOne ∧
      FortyOneCap - witnessValueFortyOne < 1 / 10 ^ 47 := by
  have h := fortyone_two_bracket_width_lt_1e48
  exact ⟨h.1, lt_trans h.2 (by norm_num)⟩

lemma fortyone_two_bracket_width_lt_1e46 :
    0 < FortyOneCap - witnessValueFortyOne ∧
      FortyOneCap - witnessValueFortyOne < 1 / 10 ^ 46 := by
  have h := fortyone_two_bracket_width_lt_1e47
  exact ⟨h.1, lt_trans h.2 (by norm_num)⟩

lemma fortyone_two_bracket_width_lt_1e43 :
    0 < FortyOneCap - witnessValueFortyOne ∧
      FortyOneCap - witnessValueFortyOne < 1 / 10 ^ 43 := by
  have h := fortyone_two_bracket_width_lt_1e46
  exact ⟨h.1, lt_trans h.2 (by norm_num)⟩

lemma fortyone_two_bracket_width_lt_1e34 :
    0 < FortyOneCap - witnessValueFortyOne ∧
      FortyOneCap - witnessValueFortyOne < 1 / 10 ^ 34 := by
  have h := fortyone_two_bracket_width_lt_1e43
  exact ⟨h.1, lt_trans h.2 (by norm_num)⟩

lemma fortyone_two_bracket_width_lt_1e20 :
    0 < FortyOneCap - witnessValueFortyOne ∧
      FortyOneCap - witnessValueFortyOne < 1 / 10 ^ 20 := by
  have h := fortyone_two_bracket_width_lt_1e34
  exact ⟨h.1, lt_trans h.2 (by norm_num)⟩

end SafeAgents.Rough.Cap4.FortyOneTwoMergeM7
