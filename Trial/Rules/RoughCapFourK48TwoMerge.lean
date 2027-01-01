import Trial.Rules.RoughCapFourK47TwoMerge

/-!
# Forty-eight-entry exponent-two cap by merging negative coefficients

For at most forty-eight entries there are at most forty-seven negative coefficients.
Cauchy--Schwarz and the general normalized merge reduce the absolute
coefficient sum to `94 / (47 + X²) - 1 / (1 + X)`.  The exact
square-plus-nonnegative-linear certificate below bounds this scalar envelope.
A rational symmetric witness gives a sharp-constant bracket of width below
`10⁻⁵⁰`.

The maximizing critical point satisfies
`X⁴ - 188X³ - 282X² - 188X + 2209 = 0`.  The rational center used below is a
70-decimal truncation of its relevant positive root; all subsequent constants
are exact rational numbers, and the certificate itself needs no numerical
approximation.
-/

namespace SafeAgents.Rough.Cap4.FortyEightTwoMerge

open scoped Real
open Finset Set
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.FiniteMenuCap
open SafeAgents.Rough.Cap3.SharpBudget
open SafeAgents.Rough.Cap3.Bridge

variable {A : Type} [DecidableEq A]

/-! ## Exponent-two upper bound for `K = 48` -/

/-- Positive scalar cap for the forty-three-entry envelope. -/
noncomputable def FortyEightPosCap : ℝ := (3785048973895753852648575423881715296664770000083591074273932062354199 / 2500000000000000000000000000000000000000000000000000000000000000000000)

/-- Absolute-coefficient cap for fortyeight entries at exponent two. -/
noncomputable def FortyEightCap : ℝ := (2535048973895753852648575423881715296664770000083591074273932062354199 / 1250000000000000000000000000000000000000000000000000000000000000000000)

/-- Center of the square in the exact scalar certificate. -/
noncomputable def scalarCenterFortyEight : ℝ := (8781487234875423847492826358486105552414580205283596571908266563633681 / 5000000000000000000000000000000000000000000000000000000000000000000000)

/-- Linear factor multiplying the square in the scalar certificate. -/
noncomputable def scalarSquareLinearFortyEight : ℝ := (48950981682383268471137816049955011647227413889098193445391245264256369379734733657955601851021486689077279147752636094158558557552708176519 / 6250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)

/-- Remaining nonnegative linear coefficient in the scalar certificate. -/
noncomputable def scalarLinearCoeffFortyEight : ℝ := (194254309664843757269104860758484837529953224012025963045878980123858061357859749348603165652019183870835691761843713729825459401312605209317 / 62500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)

/-- Remaining positive constant in the scalar certificate. -/
noncomputable def scalarConstantFortyEight : ℝ := (839468004109437230162513078120216549844842330712164466501283925850145030333951184699372493337014296989242361421025228337841268878745544669577672159172042768220834723156389972219985177740065662355859950294598041 / 156250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)

/-- Exact square-plus-nonnegative-linear certificate for the `n = 47` scalar
envelope.  Every coefficient on the right is nonnegative on `X ≥ 0`. -/
lemma normalized_fortyeight_le_fortyThreePosCap {X : ℝ} (hX : 0 ≤ X) :
    94 / (47 + X ^ 2) - 1 / (1 + X) ≤ FortyEightPosCap := by
  have hXden : 0 < 1 + X := by linarith
  have hXsqden : 0 < 47 + X ^ 2 := by positivity
  have hden : 0 < (47 + X ^ 2) * (1 + X) := mul_pos hXsqden hXden
  have hg : 94 / (47 + X ^ 2) - 1 / (1 + X) =
      (-X ^ 2 + 94 * X + 47) / ((47 + X ^ 2) * (1 + X)) := by
    field_simp [hXden.ne', hXsqden.ne']
    ring
  rw [hg, div_le_iff₀ hden]
  have hfac : 0 ≤ FortyEightPosCap * X + scalarSquareLinearFortyEight := by
    have hmul : 0 ≤ FortyEightPosCap * X :=
      mul_nonneg (by norm_num [FortyEightPosCap]) hX
    have hq : 0 ≤ scalarSquareLinearFortyEight := by
      norm_num [scalarSquareLinearFortyEight]
    linarith
  have hprod : 0 ≤ (FortyEightPosCap * X + scalarSquareLinearFortyEight) *
      (X - scalarCenterFortyEight) ^ 2 := mul_nonneg hfac (sq_nonneg _)
  have hlin : 0 ≤ scalarLinearCoeffFortyEight * X :=
    mul_nonneg (by norm_num [scalarLinearCoeffFortyEight]) hX
  have hconst : 0 ≤ scalarConstantFortyEight := by
    norm_num [scalarConstantFortyEight]
  have hid : FortyEightPosCap * ((47 + X ^ 2) * (1 + X)) -
      (-X ^ 2 + 94 * X + 47) =
      (FortyEightPosCap * X + scalarSquareLinearFortyEight) *
          (X - scalarCenterFortyEight) ^ 2 +
        scalarLinearCoeffFortyEight * X + scalarConstantFortyEight := by
    simp only [FortyEightPosCap, scalarSquareLinearFortyEight, scalarCenterFortyEight,
      scalarLinearCoeffFortyEight, scalarConstantFortyEight]
    ring_nf
  have hP : 0 ≤ FortyEightPosCap * ((47 + X ^ 2) * (1 + X)) -
      (-X ^ 2 + 94 * X + 47) := by
    rw [hid]
    exact add_nonneg (add_nonneg hprod hlin) hconst
  linarith

/-- Cauchy reduction for the forty-three-entry scalar envelope. -/
lemma normalized_fortyeight_le_fortyThreePosCap_of_sq_sum_le {X Y : ℝ}
    (hX : 0 ≤ X) (hXY : X ^ 2 ≤ 47 * Y) :
    2 / (1 + Y) - 1 / (1 + X) ≤ FortyEightPosCap := by
  have hY : 0 ≤ Y := by nlinarith [sq_nonneg X]
  have hYden : 0 < 1 + Y := by linarith
  have hXsqden : 0 < 47 + X ^ 2 := by positivity
  have hcompare : 2 / (1 + Y) ≤ 94 / (47 + X ^ 2) := by
    apply (div_le_div_iff₀ hYden hXsqden).2
    nlinarith
  exact (sub_le_sub_right hcompare (1 / (1 + X))).trans
    (normalized_fortyeight_le_fortyThreePosCap hX)

/-- FortyEight-entry exponent-two absolute-coefficient cap. -/
lemma sum_abs_menuCoeff_two_le_fortyThreeCap {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 48) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) :
    (∑ a ∈ t, |SafeAgents.Rough.menuCoeff t 2 q a|) ≤ FortyEightCap := by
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
    (A := A) (t := t) 48 (by norm_num) ht hcard hp hpsum
    (c := FortyEightPosCap)
    (fun hX hXY => normalized_fortyeight_le_fortyThreePosCap_of_sq_sum_le hX hXY)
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
        2 * FortyEightPosCap - 1 := hbound
    _ = FortyEightCap := by norm_num [FortyEightPosCap, FortyEightCap]

/-- The forty-three-entry cap packaged as a finite menu-mean bound. -/
lemma menuMeanBound_fin_fortyeight_two_fortyThreeCap :
    MenuMeanBound (Fin 48) 48 2 FortyEightCap := by
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_two_le_fortyThreeCap ht hcard hq

/-- The forty-three-entry cap uniformly over all action types. -/
lemma universalMenuBound_fortyeight_two_fortyThreeCap :
    UniversalMenuBound 48 2 FortyEightCap := by
  classical
  intro Ar
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_two_le_fortyThreeCap ht hcard hq

/-- Upper bound for the sharp forty-three-entry exponent-two constant. -/
lemma sharpMenuConstant_fortyeight_two_le_fortyThreeCap :
    sharpMenuConstant 48 2 ≤ FortyEightCap :=
  sharpMenuConstant_le_of_bound (by norm_num) universalMenuBound_fortyeight_two_fortyThreeCap


/-! ## A matching symmetric forty-three-entry witness -/

/-- Expansion of a finite sum over `Fin 48`. -/
lemma sum_univ_fortyeight {M : Type} [AddCommMonoid M] (f : Fin 48 → M) :
    ∑ i, f i = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 + f 11 + f 12 + f 13 + f 14 + f 15 + f 16 + f 17 + f 18 + f 19 + f 20 + f 21 + f 22 + f 23 + f 24 + f 25 + f 26 + f 27 + f 28 + f 29 + f 30 + f 31 + f 32 + f 33 + f 34 + f 35 + f 36 + f 37 + f 38 + f 39 + f 40 + f 41 + f 42 + f 43 + f 44 + f 45 + f 46 + f 47 := by
  rw [Fin.sum_univ_castSucc,
    SafeAgents.Rough.Cap4.FortySevenTwoMerge.sum_univ_fortyseven
      (fun i : Fin 47 => f i.castSucc)]
  rfl

/-- The symmetric forty-three-entry menu `(1, r, ..., r)`. -/
noncomputable def FortyEightQOfTwo (r : ℝ) : Fin 48 → ℝ :=
  fun i => if i = 0 then 1 else r

lemma FortyEightQOfTwo_pos {r : ℝ} (hr : 0 < r) : ∀ i, 0 < FortyEightQOfTwo r i := by
  intro i
  fin_cases i <;> norm_num [FortyEightQOfTwo, hr]

noncomputable def symDenFortyEight (r : ℝ) : ℝ := (r ^ 2 + 47) * (r + 47)
noncomputable def symZeroFortyEight (r : ℝ) : ℝ :=
  (r ^ 3 + 94 * r ^ 2 - 47 * r) / symDenFortyEight r
noncomputable def symOtherFortyEight (r : ℝ) : ℝ :=
  (-r ^ 2 + 2 * r + 47) / symDenFortyEight r
noncomputable def symValueFortyEight (r : ℝ) : ℝ :=
  (r ^ 3 + 141 * r ^ 2 - 141 * r - 2209) / symDenFortyEight r

lemma symDenFortyEight_pos {r : ℝ} (hr : 0 < r) : 0 < symDenFortyEight r := by
  unfold symDenFortyEight
  positivity

set_option maxHeartbeats 8000000 in
/-- Exact formula for the exponent-two coefficients of the symmetric menu. -/
lemma menuCoeff_FortyEightQOfTwo_apply {r : ℝ} (hr : 0 < r) (a : Fin 48) :
    menuCoeff (Finset.univ : Finset (Fin 48)) 2 (FortyEightQOfTwo r) a =
      if a = 0 then symZeroFortyEight r else symOtherFortyEight r := by
  fin_cases a <;>
    norm_num [FortyEightQOfTwo, symZeroFortyEight, symOtherFortyEight,
      symDenFortyEight, menuCoeff, menuDenWeight, menuNumWeight,
      sum_univ_fortyeight, Real.rpow_neg, Real.rpow_neg_one,
      Real.rpow_natCast] <;>
    field_simp [hr.ne'] <;> ring

/-- In the one-positive/47-negative sign regime, the absolute sum is
`symValueFortyEight`. -/
lemma coeffSum_FortyEightQOfTwo_of_eight_le {r : ℝ} (hr : 8 ≤ r) :
    (∑ a : Fin 48, |menuCoeff (Finset.univ : Finset (Fin 48)) 2
      (FortyEightQOfTwo r) a|) = symValueFortyEight r := by
  have hr0 : 0 < r := by linarith
  have hD := symDenFortyEight_pos hr0
  have hzeroNum : 0 ≤ r ^ 3 + 94 * r ^ 2 - 47 * r := by
    have hfac : 0 ≤ r * (r ^ 2 + 94 * r - 47) := by
      apply mul_nonneg hr0.le
      nlinarith [sq_nonneg r, hr]
    nlinarith [hfac]
  have hotherNum : -r ^ 2 + 2 * r + 47 ≤ 0 := by
    have hnon : 0 ≤ (r - 8) * (r + 6) :=
      mul_nonneg (by linarith) (by linarith)
    nlinarith [hnon]
  have hzero : 0 ≤ symZeroFortyEight r := div_nonneg hzeroNum hD.le
  have hother : symOtherFortyEight r ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg hotherNum hD.le
  have h0abs : |menuCoeff (Finset.univ : Finset (Fin 48)) 2
      (FortyEightQOfTwo r) 0| = symZeroFortyEight r := by
    rw [menuCoeff_FortyEightQOfTwo_apply hr0 0]
    simp [abs_of_nonneg hzero]
  have hotherAbs : ∀ a ∈ (Finset.univ.erase (0 : Fin 48)),
      |menuCoeff (Finset.univ : Finset (Fin 48)) 2 (FortyEightQOfTwo r) a| =
        -symOtherFortyEight r := by
    intro a ha
    have ha0 : a ≠ 0 := (Finset.mem_erase.mp ha).1
    rw [menuCoeff_FortyEightQOfTwo_apply hr0 a]
    simp [ha0, abs_of_nonpos hother]
  have hsplit : (∑ a : Fin 48, |menuCoeff (Finset.univ : Finset (Fin 48)) 2
      (FortyEightQOfTwo r) a|) =
      |menuCoeff (Finset.univ : Finset (Fin 48)) 2 (FortyEightQOfTwo r) 0| +
        ∑ a ∈ (Finset.univ.erase (0 : Fin 48)),
          |menuCoeff (Finset.univ : Finset (Fin 48)) 2 (FortyEightQOfTwo r) a| := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin 48))]
  rw [hsplit, h0abs, Finset.sum_congr rfl hotherAbs, Finset.sum_const]
  simp only [nsmul_eq_mul]
  have hcard : ((Finset.univ.erase (0 : Fin 48)).card : ℝ) = 47 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _)]
    norm_num
  rw [hcard]
  unfold symValueFortyEight symZeroFortyEight symOtherFortyEight
  field_simp [hD.ne']
  ring

/-- Every point in the symmetric sign regime lower-bounds every sharp
constant with budget at least 48. -/
theorem FortyEightQOfTwo_le_sharpMenuConstant {K : ℕ} (hK : 48 ≤ K)
    {r : ℝ} (hr : 8 ≤ r) :
    symValueFortyEight r ≤ sharpMenuConstant K 2 := by
  apply le_sharpMenuConstant_of_lowerBound (by norm_num : (1 : ℝ) ≤ 2)
  intro d hd
  have h42 : MenuMeanBound (Fin 48) 48 2 d :=
    SafeAgents.Rough.MenuNormalize.menuMeanBound_of_embedding (Fin.castLEEmb hK)
      (SafeAgents.Rough.MenuNormalize.menuMeanBound_mono_budget hK (hd (Fin K)))
  have hle := SafeAgents.Rough.Cap3.Bridge.coeffSum_le_of_menuMeanBound
    (t := (Finset.univ : Finset (Fin 48))) (by exact ⟨0, by simp⟩) (by simp)
    (q := FortyEightQOfTwo r) (fun a _ => FortyEightQOfTwo_pos (by linarith) a) h42
  rwa [coeffSum_FortyEightQOfTwo_of_eight_le hr] at hle

/-- The rational symmetric ratio `47 / scalarCenterFortyEight`. -/
noncomputable def witnessRFortyEight : ℝ := (235000000000000000000000000000000000000000000000000000000000000000000000 / 8781487234875423847492826358486105552414580205283596571908266563633681)

/-- Exact absolute-coefficient-sum value at `witnessRFortyEight`. -/
noncomputable def witnessValueFortyEight : ℝ := (34995844576156875446063876030156416580264955687084566700891419814520206532836040929758810331659812040505714823659410278788858845864023680001093374661038519067560658672372729018666254318290036143871655210046039759 / 17256000247194816462762795834128199213560061268213953741094708501411951876214670033403612880298161328909447789984638835070834779163792743901296625338961480932439341327627270981333745681709963856128344789953960241)

lemma witnessRFortyEight_eq_41_div_scalarCenterFortyEight :
    witnessRFortyEight = 47 / scalarCenterFortyEight := by
  norm_num [witnessRFortyEight, scalarCenterFortyEight]

lemma witnessRFortyEight_eight_le : 8 ≤ witnessRFortyEight := by
  norm_num [witnessRFortyEight]

lemma symValueFortyEight_witnessRFortyEight :
    symValueFortyEight witnessRFortyEight = witnessValueFortyEight := by
  norm_num [symValueFortyEight, symDenFortyEight, witnessRFortyEight,
    witnessValueFortyEight]

lemma coeffSum_witnessRFortyEight :
    (∑ a : Fin 48, |menuCoeff (Finset.univ : Finset (Fin 48)) 2
      (FortyEightQOfTwo witnessRFortyEight) a|) = witnessValueFortyEight := by
  rw [coeffSum_FortyEightQOfTwo_of_eight_le witnessRFortyEight_eight_le]
  exact symValueFortyEight_witnessRFortyEight

theorem witnessValueFortyEight_le_sharpMenuConstant {K : ℕ} (hK : 48 ≤ K) :
    witnessValueFortyEight ≤ sharpMenuConstant K 2 := by
  have h := FortyEightQOfTwo_le_sharpMenuConstant hK
    (r := witnessRFortyEight) witnessRFortyEight_eight_le
  rwa [symValueFortyEight_witnessRFortyEight] at h

/-- Near-optimal exact rational bracket for the forty-three-entry sharp constant. -/
theorem sharpMenuConstant_fortyeight_two_bracket :
    witnessValueFortyEight ≤ sharpMenuConstant 48 2 ∧
      sharpMenuConstant 48 2 ≤ FortyEightCap :=
  ⟨witnessValueFortyEight_le_sharpMenuConstant (by norm_num),
    sharpMenuConstant_fortyeight_two_le_fortyThreeCap⟩

lemma fortyeight_two_bracket_width_lt_1e50 :
    0 < FortyEightCap - witnessValueFortyEight ∧
      FortyEightCap - witnessValueFortyEight < 1 / 10 ^ 50 := by
  constructor <;> norm_num [FortyEightCap, witnessValueFortyEight]

end SafeAgents.Rough.Cap4.FortyEightTwoMerge
