import Trial.Rules.RoughCapFourK41TwoMerge

/-!
# Forty-two-entry exponent-two cap by merging negative coefficients

For at most forty-two entries there are at most forty-one negative coefficients.
Cauchy--Schwarz and the general normalized merge reduce the absolute
coefficient sum to `82 / (41 + X²) - 1 / (1 + X)`.  The exact
square-plus-nonnegative-linear certificate below bounds this scalar envelope.
A rational symmetric witness gives a sharp-constant bracket of width below
`10⁻⁵⁰`.

The maximizing critical point satisfies
`X⁴ - 164X³ - 246X² - 164X + 1681 = 0`.  The rational center used below is a
50-decimal truncation of its relevant positive root; all subsequent constants
are exact rational numbers, and the certificate itself needs no numerical
approximation.
-/

namespace SafeAgents.Rough.Cap4.FortyTwoTwoMergeM3

open scoped Real
open Finset Set
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.FiniteMenuCap
open SafeAgents.Rough.Cap3.SharpBudget
open SafeAgents.Rough.Cap3.Bridge

variable {A : Type} [DecidableEq A]

/-! ## Exponent-two upper bound for `K = 42` -/

/-- Positive scalar cap for the fortytwo-entry envelope. -/
noncomputable def FortyTwoPosCap : ℝ := (74905408814023567409327486040377269996400320712219 / 50000000000000000000000000000000000000000000000000)

/-- Absolute-coefficient cap for fortytwo entries at exponent two. -/
noncomputable def FortyTwoCap : ℝ := (49905408814023567409327486040377269996400320712219 / 25000000000000000000000000000000000000000000000000)

/-- Center of the square in the exact scalar certificate. -/
noncomputable def scalarCenterFortyTwo : ℝ := (82746878713177250692391696035869306763669665616367 / 50000000000000000000000000000000000000000000000000)

/-- Linear factor multiplying the square in the scalar certificate. -/
noncomputable def scalarSquareLinearFortyTwo : ℝ := (9320823998445555526752556991614965137487737384873208770650243736704784175563522150078121613063288373 / 1250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)

/-- Remaining nonnegative linear coefficient in the scalar certificate. -/
noncomputable def scalarLinearCoeffFortyTwo : ℝ := (1456238832314602649978765474462512350929778465956874885828779812493417594827515645333658854728802673 / 125000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)

/-- Remaining positive constant in the scalar certificate. -/
noncomputable def scalarConstantFortyTwo : ℝ := (1148714635938016966491896426812123437063600125177152552362564744951056626527019189207602503350603292199853615876564012435684738442048450515452512617003 / 3125000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)

/-- Exact square-plus-nonnegative-linear certificate for the `n = 41` scalar
envelope.  Every coefficient on the right is nonnegative on `X ≥ 0`. -/
lemma normalized_fortytwo_le_fortyTwoPosCap {X : ℝ} (hX : 0 ≤ X) :
    82 / (41 + X ^ 2) - 1 / (1 + X) ≤ FortyTwoPosCap := by
  have hXden : 0 < 1 + X := by linarith
  have hXsqden : 0 < 41 + X ^ 2 := by positivity
  have hden : 0 < (41 + X ^ 2) * (1 + X) := mul_pos hXsqden hXden
  have hg : 82 / (41 + X ^ 2) - 1 / (1 + X) =
      (-X ^ 2 + 82 * X + 41) / ((41 + X ^ 2) * (1 + X)) := by
    field_simp [hXden.ne', hXsqden.ne']
    ring
  rw [hg, div_le_iff₀ hden]
  have hfac : 0 ≤ FortyTwoPosCap * X + scalarSquareLinearFortyTwo := by
    have hmul : 0 ≤ FortyTwoPosCap * X :=
      mul_nonneg (by norm_num [FortyTwoPosCap]) hX
    have hq : 0 ≤ scalarSquareLinearFortyTwo := by
      norm_num [scalarSquareLinearFortyTwo]
    linarith
  have hprod : 0 ≤ (FortyTwoPosCap * X + scalarSquareLinearFortyTwo) *
      (X - scalarCenterFortyTwo) ^ 2 := mul_nonneg hfac (sq_nonneg _)
  have hlin : 0 ≤ scalarLinearCoeffFortyTwo * X :=
    mul_nonneg (by norm_num [scalarLinearCoeffFortyTwo]) hX
  have hconst : 0 ≤ scalarConstantFortyTwo := by
    norm_num [scalarConstantFortyTwo]
  have hid : FortyTwoPosCap * ((41 + X ^ 2) * (1 + X)) -
      (-X ^ 2 + 82 * X + 41) =
      (FortyTwoPosCap * X + scalarSquareLinearFortyTwo) *
          (X - scalarCenterFortyTwo) ^ 2 +
        scalarLinearCoeffFortyTwo * X + scalarConstantFortyTwo := by
    simp only [FortyTwoPosCap, scalarSquareLinearFortyTwo, scalarCenterFortyTwo,
      scalarLinearCoeffFortyTwo, scalarConstantFortyTwo]
    ring
  have hP : 0 ≤ FortyTwoPosCap * ((41 + X ^ 2) * (1 + X)) -
      (-X ^ 2 + 82 * X + 41) := by
    rw [hid]
    exact add_nonneg (add_nonneg hprod hlin) hconst
  linarith

/-- Cauchy reduction for the fortytwo-entry scalar envelope. -/
lemma normalized_fortytwo_le_fortyTwoPosCap_of_sq_sum_le {X Y : ℝ}
    (hX : 0 ≤ X) (hXY : X ^ 2 ≤ 41 * Y) :
    2 / (1 + Y) - 1 / (1 + X) ≤ FortyTwoPosCap := by
  have hY : 0 ≤ Y := by nlinarith [sq_nonneg X]
  have hYden : 0 < 1 + Y := by linarith
  have hXsqden : 0 < 41 + X ^ 2 := by positivity
  have hcompare : 2 / (1 + Y) ≤ 82 / (41 + X ^ 2) := by
    apply (div_le_div_iff₀ hYden hXsqden).2
    nlinarith
  exact (sub_le_sub_right hcompare (1 / (1 + X))).trans
    (normalized_fortytwo_le_fortyTwoPosCap hX)

/-- FortyTwo-entry exponent-two absolute-coefficient cap. -/
lemma sum_abs_menuCoeff_two_le_fortyTwoCap {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 42) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) :
    (∑ a ∈ t, |SafeAgents.Rough.menuCoeff t 2 q a|) ≤ FortyTwoCap := by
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
    (A := A) (t := t) 42 (by norm_num) ht hcard hp hpsum
    (c := FortyTwoPosCap)
    (fun hX hXY => normalized_fortytwo_le_fortyTwoPosCap_of_sq_sum_le hX hXY)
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
        2 * FortyTwoPosCap - 1 := hbound
    _ = FortyTwoCap := by norm_num [FortyTwoPosCap, FortyTwoCap]

/-- The fortytwo-entry cap packaged as a finite menu-mean bound. -/
lemma menuMeanBound_fin_fortytwo_two_fortyTwoCap :
    MenuMeanBound (Fin 42) 42 2 FortyTwoCap := by
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_two_le_fortyTwoCap ht hcard hq

/-- The fortytwo-entry cap uniformly over all action types. -/
lemma universalMenuBound_fortytwo_two_fortyTwoCap :
    UniversalMenuBound 42 2 FortyTwoCap := by
  classical
  intro Ar
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_two_le_fortyTwoCap ht hcard hq

/-- Upper bound for the sharp fortytwo-entry exponent-two constant. -/
lemma sharpMenuConstant_fortytwo_two_le_fortyTwoCap :
    sharpMenuConstant 42 2 ≤ FortyTwoCap :=
  sharpMenuConstant_le_of_bound (by norm_num) universalMenuBound_fortytwo_two_fortyTwoCap


/-! ## A matching symmetric fortytwo-entry witness -/

/-- Expansion of a finite sum over `Fin 42`. -/
lemma sum_univ_fortytwo {M : Type} [AddCommMonoid M] (f : Fin 42 → M) :
    ∑ i, f i = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 + f 11 + f 12 + f 13 + f 14 + f 15 + f 16 + f 17 + f 18 + f 19 + f 20 + f 21 + f 22 + f 23 + f 24 + f 25 + f 26 + f 27 + f 28 + f 29 + f 30 + f 31 + f 32 + f 33 + f 34 + f 35 + f 36 + f 37 + f 38 + f 39 + f 40 + f 41 := by
  rw [Fin.sum_univ_castSucc,
    SafeAgents.Rough.Cap4.FortyOneTwoMergeM7.sum_univ_fortyone
      (fun i : Fin 41 => f i.castSucc)]
  rfl

/-- The symmetric fortytwo-entry menu `(1, r, ..., r)`. -/
noncomputable def FortyTwoQOfTwo (r : ℝ) : Fin 42 → ℝ :=
  fun i => if i = 0 then 1 else r

lemma FortyTwoQOfTwo_pos {r : ℝ} (hr : 0 < r) : ∀ i, 0 < FortyTwoQOfTwo r i := by
  intro i
  fin_cases i <;> norm_num [FortyTwoQOfTwo, hr]

noncomputable def symDenFortyTwo (r : ℝ) : ℝ := (r ^ 2 + 41) * (r + 41)
noncomputable def symZeroFortyTwo (r : ℝ) : ℝ :=
  (r ^ 3 + 82 * r ^ 2 - 41 * r) / symDenFortyTwo r
noncomputable def symOtherFortyTwo (r : ℝ) : ℝ :=
  (-r ^ 2 + 2 * r + 41) / symDenFortyTwo r
noncomputable def symValueFortyTwo (r : ℝ) : ℝ :=
  (r ^ 3 + 123 * r ^ 2 - 123 * r - 1681) / symDenFortyTwo r

lemma symDenFortyTwo_pos {r : ℝ} (hr : 0 < r) : 0 < symDenFortyTwo r := by
  unfold symDenFortyTwo
  positivity

set_option maxHeartbeats 8000000 in
/-- Exact formula for the exponent-two coefficients of the symmetric menu. -/
lemma menuCoeff_FortyTwoQOfTwo_apply {r : ℝ} (hr : 0 < r) (a : Fin 42) :
    menuCoeff (Finset.univ : Finset (Fin 42)) 2 (FortyTwoQOfTwo r) a =
      if a = 0 then symZeroFortyTwo r else symOtherFortyTwo r := by
  fin_cases a <;>
    norm_num [FortyTwoQOfTwo, symZeroFortyTwo, symOtherFortyTwo,
      symDenFortyTwo, menuCoeff, menuDenWeight, menuNumWeight,
      sum_univ_fortytwo, Real.rpow_neg, Real.rpow_neg_one,
      Real.rpow_natCast] <;>
    field_simp [hr.ne'] <;> ring

/-- In the one-positive/41-negative sign regime, the absolute sum is
`symValueFortyTwo`. -/
lemma coeffSum_FortyTwoQOfTwo_of_eight_le {r : ℝ} (hr : 8 ≤ r) :
    (∑ a : Fin 42, |menuCoeff (Finset.univ : Finset (Fin 42)) 2
      (FortyTwoQOfTwo r) a|) = symValueFortyTwo r := by
  have hr0 : 0 < r := by linarith
  have hD := symDenFortyTwo_pos hr0
  have hzeroNum : 0 ≤ r ^ 3 + 82 * r ^ 2 - 41 * r := by
    have hfac : 0 ≤ r * (r ^ 2 + 82 * r - 41) := by
      apply mul_nonneg hr0.le
      nlinarith [sq_nonneg r, hr]
    nlinarith [hfac]
  have hotherNum : -r ^ 2 + 2 * r + 41 ≤ 0 := by
    have hnon : 0 ≤ (r - 8) * (r + 6) :=
      mul_nonneg (by linarith) (by linarith)
    nlinarith [hnon]
  have hzero : 0 ≤ symZeroFortyTwo r := div_nonneg hzeroNum hD.le
  have hother : symOtherFortyTwo r ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg hotherNum hD.le
  have h0abs : |menuCoeff (Finset.univ : Finset (Fin 42)) 2
      (FortyTwoQOfTwo r) 0| = symZeroFortyTwo r := by
    rw [menuCoeff_FortyTwoQOfTwo_apply hr0 0]
    simp [abs_of_nonneg hzero]
  have hotherAbs : ∀ a ∈ (Finset.univ.erase (0 : Fin 42)),
      |menuCoeff (Finset.univ : Finset (Fin 42)) 2 (FortyTwoQOfTwo r) a| =
        -symOtherFortyTwo r := by
    intro a ha
    have ha0 : a ≠ 0 := (Finset.mem_erase.mp ha).1
    rw [menuCoeff_FortyTwoQOfTwo_apply hr0 a]
    simp [ha0, abs_of_nonpos hother]
  have hsplit : (∑ a : Fin 42, |menuCoeff (Finset.univ : Finset (Fin 42)) 2
      (FortyTwoQOfTwo r) a|) =
      |menuCoeff (Finset.univ : Finset (Fin 42)) 2 (FortyTwoQOfTwo r) 0| +
        ∑ a ∈ (Finset.univ.erase (0 : Fin 42)),
          |menuCoeff (Finset.univ : Finset (Fin 42)) 2 (FortyTwoQOfTwo r) a| := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin 42))]
  rw [hsplit, h0abs, Finset.sum_congr rfl hotherAbs, Finset.sum_const]
  simp only [nsmul_eq_mul]
  have hcard : ((Finset.univ.erase (0 : Fin 42)).card : ℝ) = 41 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _)]
    norm_num
  rw [hcard]
  unfold symValueFortyTwo symZeroFortyTwo symOtherFortyTwo
  field_simp [hD.ne']
  ring

/-- Every point in the symmetric sign regime lower-bounds every sharp
constant with budget at least 42. -/
theorem FortyTwoQOfTwo_le_sharpMenuConstant {K : ℕ} (hK : 42 ≤ K)
    {r : ℝ} (hr : 8 ≤ r) :
    symValueFortyTwo r ≤ sharpMenuConstant K 2 := by
  apply le_sharpMenuConstant_of_lowerBound (by norm_num : (1 : ℝ) ≤ 2)
  intro d hd
  have h41 : MenuMeanBound (Fin 42) 42 2 d :=
    SafeAgents.Rough.MenuNormalize.menuMeanBound_of_embedding (Fin.castLEEmb hK)
      (SafeAgents.Rough.MenuNormalize.menuMeanBound_mono_budget hK (hd (Fin K)))
  have hle := SafeAgents.Rough.Cap3.Bridge.coeffSum_le_of_menuMeanBound
    (t := (Finset.univ : Finset (Fin 42))) (by exact ⟨0, by simp⟩) (by simp)
    (q := FortyTwoQOfTwo r) (fun a _ => FortyTwoQOfTwo_pos (by linarith) a) h41
  rwa [coeffSum_FortyTwoQOfTwo_of_eight_le hr] at hle

/-- The rational symmetric ratio `41 / scalarCenterFortyTwo`. -/
noncomputable def witnessRFortyTwo : ℝ := (2050000000000000000000000000000000000000000000000000 / 82746878713177250692391696035869306763669665616367)

/-- Exact absolute-coefficient-sum value at `witnessRFortyTwo`. -/
noncomputable def witnessValueFortyTwo : ℝ := (28976036634112284038366587798579226178810133920778424668875118906226983485425511716314338183295222554413479621595808267224862548222265052646266434297137 / 14515479044613062103568078245592706175870778465953552305122683774878546174786723159163883197302949576686520378404191732775137451777734947353733565702863)

lemma witnessRFortyTwo_eq_41_div_scalarCenterFortyTwo :
    witnessRFortyTwo = 41 / scalarCenterFortyTwo := by
  norm_num [witnessRFortyTwo, scalarCenterFortyTwo]

lemma witnessRFortyTwo_eight_le : 8 ≤ witnessRFortyTwo := by
  norm_num [witnessRFortyTwo]

lemma symValueFortyTwo_witnessRFortyTwo :
    symValueFortyTwo witnessRFortyTwo = witnessValueFortyTwo := by
  norm_num [symValueFortyTwo, symDenFortyTwo, witnessRFortyTwo,
    witnessValueFortyTwo]

lemma coeffSum_witnessRFortyTwo :
    (∑ a : Fin 42, |menuCoeff (Finset.univ : Finset (Fin 42)) 2
      (FortyTwoQOfTwo witnessRFortyTwo) a|) = witnessValueFortyTwo := by
  rw [coeffSum_FortyTwoQOfTwo_of_eight_le witnessRFortyTwo_eight_le]
  exact symValueFortyTwo_witnessRFortyTwo

theorem witnessValueFortyTwo_le_sharpMenuConstant {K : ℕ} (hK : 42 ≤ K) :
    witnessValueFortyTwo ≤ sharpMenuConstant K 2 := by
  have h := FortyTwoQOfTwo_le_sharpMenuConstant hK
    (r := witnessRFortyTwo) witnessRFortyTwo_eight_le
  rwa [symValueFortyTwo_witnessRFortyTwo] at h

/-- Near-optimal exact rational bracket for the fortytwo-entry sharp constant. -/
theorem sharpMenuConstant_fortytwo_two_bracket :
    witnessValueFortyTwo ≤ sharpMenuConstant 42 2 ∧
      sharpMenuConstant 42 2 ≤ FortyTwoCap :=
  ⟨witnessValueFortyTwo_le_sharpMenuConstant (by norm_num),
    sharpMenuConstant_fortytwo_two_le_fortyTwoCap⟩

lemma fortytwo_two_bracket_width_lt_1e50 :
    0 < FortyTwoCap - witnessValueFortyTwo ∧
      FortyTwoCap - witnessValueFortyTwo < 1 / 10 ^ 50 := by
  constructor <;> norm_num [FortyTwoCap, witnessValueFortyTwo]

end SafeAgents.Rough.Cap4.FortyTwoTwoMergeM3
