import Trial.Rules.RoughCapFourK44TwoMerge

/-!
# Forty-five-entry exponent-two cap by merging negative coefficients

For at most forty-five entries there are at most forty-four negative coefficients.
Cauchy--Schwarz and the general normalized merge reduce the absolute
coefficient sum to `88 / (44 + X²) - 1 / (1 + X)`.  The exact
square-plus-nonnegative-linear certificate below bounds this scalar envelope.
A rational symmetric witness gives a sharp-constant bracket of width below
`10⁻⁵⁰`.

The maximizing critical point satisfies
`X⁴ - 176X³ - 264X² - 176X + 1936 = 0`.  The rational center used below is a
70-decimal truncation of its relevant positive root; all subsequent constants
are exact rational numbers, and the certificate itself needs no numerical
approximation.
-/

namespace SafeAgents.Rough.Cap4.FortyFiveTwoMerge

open scoped Real
open Finset Set
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.FiniteMenuCap
open SafeAgents.Rough.Cap3.SharpBudget
open SafeAgents.Rough.Cap3.Bridge

variable {A : Type} [DecidableEq A]

/-! ## Exponent-two upper bound for `K = 45` -/

/-- Positive scalar cap for the forty-three-entry envelope. -/
noncomputable def FortyFivePosCap : ℝ := (15063660984887168869972119085746011301543141111940862180323829273674297 / 10000000000000000000000000000000000000000000000000000000000000000000000)

/-- Absolute-coefficient cap for fortyfive entries at exponent two. -/
noncomputable def FortyFiveCap : ℝ := (10063660984887168869972119085746011301543141111940862180323829273674297 / 5000000000000000000000000000000000000000000000000000000000000000000000)

/-- Center of the square in the exact scalar certificate. -/
noncomputable def scalarCenterFortyFive : ℝ := (17067645658739353163171219033723721838681355421674756797075536585700103 / 10000000000000000000000000000000000000000000000000000000000000000000000)

/-- Linear factor multiplying the square in the scalar certificate. -/
noncomputable def scalarSquareLinearFortyFive : ℝ := (382419532937866701131468209303925027050455876455370987801908785006365359709836728629964257337804337327521477485743791757434349643642941352591 / 50000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)

/-- Remaining nonnegative linear coefficient in the scalar certificate. -/
noncomputable def scalarLinearCoeffFortyFive : ℝ := (2005884444615548143299398468790763235838474974319910514005627681239459159660445012329366960575296651634193188933217227898146161077634524050619 / 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)

/-- Remaining positive constant in the scalar certificate. -/
noncomputable def scalarConstantFortyFive : ℝ := (27280200029621266494576403555924409243141611872313174171494864106444167428290690399922759719139855022682232795769119347683617209890122810517818581599945037983391564202239201655579418805848534686279236804158162081 / 5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)

/-- Exact square-plus-nonnegative-linear certificate for the `n = 44` scalar
envelope.  Every coefficient on the right is nonnegative on `X ≥ 0`. -/
lemma normalized_fortyfive_le_fortyThreePosCap {X : ℝ} (hX : 0 ≤ X) :
    88 / (44 + X ^ 2) - 1 / (1 + X) ≤ FortyFivePosCap := by
  have hXden : 0 < 1 + X := by linarith
  have hXsqden : 0 < 44 + X ^ 2 := by positivity
  have hden : 0 < (44 + X ^ 2) * (1 + X) := mul_pos hXsqden hXden
  have hg : 88 / (44 + X ^ 2) - 1 / (1 + X) =
      (-X ^ 2 + 88 * X + 44) / ((44 + X ^ 2) * (1 + X)) := by
    field_simp [hXden.ne', hXsqden.ne']
    ring
  rw [hg, div_le_iff₀ hden]
  have hfac : 0 ≤ FortyFivePosCap * X + scalarSquareLinearFortyFive := by
    have hmul : 0 ≤ FortyFivePosCap * X :=
      mul_nonneg (by norm_num [FortyFivePosCap]) hX
    have hq : 0 ≤ scalarSquareLinearFortyFive := by
      norm_num [scalarSquareLinearFortyFive]
    linarith
  have hprod : 0 ≤ (FortyFivePosCap * X + scalarSquareLinearFortyFive) *
      (X - scalarCenterFortyFive) ^ 2 := mul_nonneg hfac (sq_nonneg _)
  have hlin : 0 ≤ scalarLinearCoeffFortyFive * X :=
    mul_nonneg (by norm_num [scalarLinearCoeffFortyFive]) hX
  have hconst : 0 ≤ scalarConstantFortyFive := by
    norm_num [scalarConstantFortyFive]
  have hid : FortyFivePosCap * ((44 + X ^ 2) * (1 + X)) -
      (-X ^ 2 + 88 * X + 44) =
      (FortyFivePosCap * X + scalarSquareLinearFortyFive) *
          (X - scalarCenterFortyFive) ^ 2 +
        scalarLinearCoeffFortyFive * X + scalarConstantFortyFive := by
    simp only [FortyFivePosCap, scalarSquareLinearFortyFive, scalarCenterFortyFive,
      scalarLinearCoeffFortyFive, scalarConstantFortyFive]
    ring_nf
  have hP : 0 ≤ FortyFivePosCap * ((44 + X ^ 2) * (1 + X)) -
      (-X ^ 2 + 88 * X + 44) := by
    rw [hid]
    exact add_nonneg (add_nonneg hprod hlin) hconst
  linarith

/-- Cauchy reduction for the forty-three-entry scalar envelope. -/
lemma normalized_fortyfive_le_fortyThreePosCap_of_sq_sum_le {X Y : ℝ}
    (hX : 0 ≤ X) (hXY : X ^ 2 ≤ 44 * Y) :
    2 / (1 + Y) - 1 / (1 + X) ≤ FortyFivePosCap := by
  have hY : 0 ≤ Y := by nlinarith [sq_nonneg X]
  have hYden : 0 < 1 + Y := by linarith
  have hXsqden : 0 < 44 + X ^ 2 := by positivity
  have hcompare : 2 / (1 + Y) ≤ 88 / (44 + X ^ 2) := by
    apply (div_le_div_iff₀ hYden hXsqden).2
    nlinarith
  exact (sub_le_sub_right hcompare (1 / (1 + X))).trans
    (normalized_fortyfive_le_fortyThreePosCap hX)

/-- FortyFive-entry exponent-two absolute-coefficient cap. -/
lemma sum_abs_menuCoeff_two_le_fortyThreeCap {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 45) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) :
    (∑ a ∈ t, |SafeAgents.Rough.menuCoeff t 2 q a|) ≤ FortyFiveCap := by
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
    (A := A) (t := t) 45 (by norm_num) ht hcard hp hpsum
    (c := FortyFivePosCap)
    (fun hX hXY => normalized_fortyfive_le_fortyThreePosCap_of_sq_sum_le hX hXY)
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
        2 * FortyFivePosCap - 1 := hbound
    _ = FortyFiveCap := by norm_num [FortyFivePosCap, FortyFiveCap]

/-- The forty-three-entry cap packaged as a finite menu-mean bound. -/
lemma menuMeanBound_fin_fortyfive_two_fortyThreeCap :
    MenuMeanBound (Fin 45) 45 2 FortyFiveCap := by
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_two_le_fortyThreeCap ht hcard hq

/-- The forty-three-entry cap uniformly over all action types. -/
lemma universalMenuBound_fortyfive_two_fortyThreeCap :
    UniversalMenuBound 45 2 FortyFiveCap := by
  classical
  intro Ar
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_two_le_fortyThreeCap ht hcard hq

/-- Upper bound for the sharp forty-three-entry exponent-two constant. -/
lemma sharpMenuConstant_fortyfive_two_le_fortyThreeCap :
    sharpMenuConstant 45 2 ≤ FortyFiveCap :=
  sharpMenuConstant_le_of_bound (by norm_num) universalMenuBound_fortyfive_two_fortyThreeCap


/-! ## A matching symmetric forty-three-entry witness -/

/-- Expansion of a finite sum over `Fin 45`. -/
lemma sum_univ_fortyfive {M : Type} [AddCommMonoid M] (f : Fin 45 → M) :
    ∑ i, f i = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 + f 11 + f 12 + f 13 + f 14 + f 15 + f 16 + f 17 + f 18 + f 19 + f 20 + f 21 + f 22 + f 23 + f 24 + f 25 + f 26 + f 27 + f 28 + f 29 + f 30 + f 31 + f 32 + f 33 + f 34 + f 35 + f 36 + f 37 + f 38 + f 39 + f 40 + f 41 + f 42 + f 43 + f 44 := by
  rw [Fin.sum_univ_castSucc,
    SafeAgents.Rough.Cap4.FortyFourTwoMerge.sum_univ_fortyfour
      (fun i : Fin 44 => f i.castSucc)]
  rfl

/-- The symmetric forty-three-entry menu `(1, r, ..., r)`. -/
noncomputable def FortyFiveQOfTwo (r : ℝ) : Fin 45 → ℝ :=
  fun i => if i = 0 then 1 else r

lemma FortyFiveQOfTwo_pos {r : ℝ} (hr : 0 < r) : ∀ i, 0 < FortyFiveQOfTwo r i := by
  intro i
  fin_cases i <;> norm_num [FortyFiveQOfTwo, hr]

noncomputable def symDenFortyFive (r : ℝ) : ℝ := (r ^ 2 + 44) * (r + 44)
noncomputable def symZeroFortyFive (r : ℝ) : ℝ :=
  (r ^ 3 + 88 * r ^ 2 - 44 * r) / symDenFortyFive r
noncomputable def symOtherFortyFive (r : ℝ) : ℝ :=
  (-r ^ 2 + 2 * r + 44) / symDenFortyFive r
noncomputable def symValueFortyFive (r : ℝ) : ℝ :=
  (r ^ 3 + 132 * r ^ 2 - 132 * r - 1936) / symDenFortyFive r

lemma symDenFortyFive_pos {r : ℝ} (hr : 0 < r) : 0 < symDenFortyFive r := by
  unfold symDenFortyFive
  positivity

set_option maxHeartbeats 8000000 in
/-- Exact formula for the exponent-two coefficients of the symmetric menu. -/
lemma menuCoeff_FortyFiveQOfTwo_apply {r : ℝ} (hr : 0 < r) (a : Fin 45) :
    menuCoeff (Finset.univ : Finset (Fin 45)) 2 (FortyFiveQOfTwo r) a =
      if a = 0 then symZeroFortyFive r else symOtherFortyFive r := by
  fin_cases a <;>
    norm_num [FortyFiveQOfTwo, symZeroFortyFive, symOtherFortyFive,
      symDenFortyFive, menuCoeff, menuDenWeight, menuNumWeight,
      sum_univ_fortyfive, Real.rpow_neg, Real.rpow_neg_one,
      Real.rpow_natCast] <;>
    field_simp [hr.ne'] <;> ring

/-- In the one-positive/44-negative sign regime, the absolute sum is
`symValueFortyFive`. -/
lemma coeffSum_FortyFiveQOfTwo_of_eight_le {r : ℝ} (hr : 8 ≤ r) :
    (∑ a : Fin 45, |menuCoeff (Finset.univ : Finset (Fin 45)) 2
      (FortyFiveQOfTwo r) a|) = symValueFortyFive r := by
  have hr0 : 0 < r := by linarith
  have hD := symDenFortyFive_pos hr0
  have hzeroNum : 0 ≤ r ^ 3 + 88 * r ^ 2 - 44 * r := by
    have hfac : 0 ≤ r * (r ^ 2 + 88 * r - 44) := by
      apply mul_nonneg hr0.le
      nlinarith [sq_nonneg r, hr]
    nlinarith [hfac]
  have hotherNum : -r ^ 2 + 2 * r + 44 ≤ 0 := by
    have hnon : 0 ≤ (r - 8) * (r + 6) :=
      mul_nonneg (by linarith) (by linarith)
    nlinarith [hnon]
  have hzero : 0 ≤ symZeroFortyFive r := div_nonneg hzeroNum hD.le
  have hother : symOtherFortyFive r ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg hotherNum hD.le
  have h0abs : |menuCoeff (Finset.univ : Finset (Fin 45)) 2
      (FortyFiveQOfTwo r) 0| = symZeroFortyFive r := by
    rw [menuCoeff_FortyFiveQOfTwo_apply hr0 0]
    simp [abs_of_nonneg hzero]
  have hotherAbs : ∀ a ∈ (Finset.univ.erase (0 : Fin 45)),
      |menuCoeff (Finset.univ : Finset (Fin 45)) 2 (FortyFiveQOfTwo r) a| =
        -symOtherFortyFive r := by
    intro a ha
    have ha0 : a ≠ 0 := (Finset.mem_erase.mp ha).1
    rw [menuCoeff_FortyFiveQOfTwo_apply hr0 a]
    simp [ha0, abs_of_nonpos hother]
  have hsplit : (∑ a : Fin 45, |menuCoeff (Finset.univ : Finset (Fin 45)) 2
      (FortyFiveQOfTwo r) a|) =
      |menuCoeff (Finset.univ : Finset (Fin 45)) 2 (FortyFiveQOfTwo r) 0| +
        ∑ a ∈ (Finset.univ.erase (0 : Fin 45)),
          |menuCoeff (Finset.univ : Finset (Fin 45)) 2 (FortyFiveQOfTwo r) a| := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin 45))]
  rw [hsplit, h0abs, Finset.sum_congr rfl hotherAbs, Finset.sum_const]
  simp only [nsmul_eq_mul]
  have hcard : ((Finset.univ.erase (0 : Fin 45)).card : ℝ) = 44 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _)]
    norm_num
  rw [hcard]
  unfold symValueFortyFive symZeroFortyFive symOtherFortyFive
  field_simp [hD.ne']
  ring

/-- Every point in the symmetric sign regime lower-bounds every sharp
constant with budget at least 45. -/
theorem FortyFiveQOfTwo_le_sharpMenuConstant {K : ℕ} (hK : 45 ≤ K)
    {r : ℝ} (hr : 8 ≤ r) :
    symValueFortyFive r ≤ sharpMenuConstant K 2 := by
  apply le_sharpMenuConstant_of_lowerBound (by norm_num : (1 : ℝ) ≤ 2)
  intro d hd
  have h42 : MenuMeanBound (Fin 45) 45 2 d :=
    SafeAgents.Rough.MenuNormalize.menuMeanBound_of_embedding (Fin.castLEEmb hK)
      (SafeAgents.Rough.MenuNormalize.menuMeanBound_mono_budget hK (hd (Fin K)))
  have hle := SafeAgents.Rough.Cap3.Bridge.coeffSum_le_of_menuMeanBound
    (t := (Finset.univ : Finset (Fin 45))) (by exact ⟨0, by simp⟩) (by simp)
    (q := FortyFiveQOfTwo r) (fun a _ => FortyFiveQOfTwo_pos (by linarith) a) h42
  rwa [coeffSum_FortyFiveQOfTwo_of_eight_le hr] at hle

/-- The rational symmetric ratio `44 / scalarCenterFortyFive`. -/
noncomputable def witnessRFortyFive : ℝ := (40000000000000000000000000000000000000000000000000000000000000000000000 / 1551604150794486651197383548520338348971032311061341527006866962336373)

/-- Exact absolute-coefficient-sum value at `witnessRFortyFive`. -/
noncomputable def witnessValueFortyFive : ℝ := (2581635397747770770232647525050969252993233768178852368967881965554667321534548914776639159629265080082918907684038889439993885844886529316264006270607431952014161904486529620493340260886754508734641915928535427 / 1282652208587248723709952568378117748537902667312167909981265310440325262302903344230495880593534441441646858502452208179909263447027277913915993729392568047985838095513470379506659739113245491265358084071464573)

lemma witnessRFortyFive_eq_41_div_scalarCenterFortyFive :
    witnessRFortyFive = 44 / scalarCenterFortyFive := by
  norm_num [witnessRFortyFive, scalarCenterFortyFive]

lemma witnessRFortyFive_eight_le : 8 ≤ witnessRFortyFive := by
  norm_num [witnessRFortyFive]

lemma symValueFortyFive_witnessRFortyFive :
    symValueFortyFive witnessRFortyFive = witnessValueFortyFive := by
  norm_num [symValueFortyFive, symDenFortyFive, witnessRFortyFive,
    witnessValueFortyFive]

lemma coeffSum_witnessRFortyFive :
    (∑ a : Fin 45, |menuCoeff (Finset.univ : Finset (Fin 45)) 2
      (FortyFiveQOfTwo witnessRFortyFive) a|) = witnessValueFortyFive := by
  rw [coeffSum_FortyFiveQOfTwo_of_eight_le witnessRFortyFive_eight_le]
  exact symValueFortyFive_witnessRFortyFive

theorem witnessValueFortyFive_le_sharpMenuConstant {K : ℕ} (hK : 45 ≤ K) :
    witnessValueFortyFive ≤ sharpMenuConstant K 2 := by
  have h := FortyFiveQOfTwo_le_sharpMenuConstant hK
    (r := witnessRFortyFive) witnessRFortyFive_eight_le
  rwa [symValueFortyFive_witnessRFortyFive] at h

/-- Near-optimal exact rational bracket for the forty-three-entry sharp constant. -/
theorem sharpMenuConstant_fortyfive_two_bracket :
    witnessValueFortyFive ≤ sharpMenuConstant 45 2 ∧
      sharpMenuConstant 45 2 ≤ FortyFiveCap :=
  ⟨witnessValueFortyFive_le_sharpMenuConstant (by norm_num),
    sharpMenuConstant_fortyfive_two_le_fortyThreeCap⟩

lemma fortyfive_two_bracket_width_lt_1e50 :
    0 < FortyFiveCap - witnessValueFortyFive ∧
      FortyFiveCap - witnessValueFortyFive < 1 / 10 ^ 50 := by
  constructor <;> norm_num [FortyFiveCap, witnessValueFortyFive]

end SafeAgents.Rough.Cap4.FortyFiveTwoMerge
