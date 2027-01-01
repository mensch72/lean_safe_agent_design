import Trial.Rules.RoughCapFourK45TwoMerge

/-!
# Forty-six-entry exponent-two cap by merging negative coefficients

For at most forty-six entries there are at most forty-five negative coefficients.
Cauchy--Schwarz and the general normalized merge reduce the absolute
coefficient sum to `90 / (45 + X²) - 1 / (1 + X)`.  The exact
square-plus-nonnegative-linear certificate below bounds this scalar envelope.
A rational symmetric witness gives a sharp-constant bracket of width below
`10⁻⁵⁰`.

The maximizing critical point satisfies
`X⁴ - 180X³ - 270X² - 180X + 2025 = 0`.  The rational center used below is a
70-decimal truncation of its relevant positive root; all subsequent constants
are exact rational numbers, and the certificate itself needs no numerical
approximation.
-/

namespace SafeAgents.Rough.Cap4.FortySixTwoMerge

open scoped Real
open Finset Set
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.FiniteMenuCap
open SafeAgents.Rough.Cap3.SharpBudget
open SafeAgents.Rough.Cap3.Bridge

variable {A : Type} [DecidableEq A]

/-! ## Exponent-two upper bound for `K = 46` -/

/-- Positive scalar cap for the forty-three-entry envelope. -/
noncomputable def FortySixPosCap : ℝ := (3017960656869365414513418228192660636805512967880492047203152285695199 / 2000000000000000000000000000000000000000000000000000000000000000000000)

/-- Absolute-coefficient cap for fortysix entries at exponent two. -/
noncomputable def FortySixCap : ℝ := (2017960656869365414513418228192660636805512967880492047203152285695199 / 1000000000000000000000000000000000000000000000000000000000000000000000)

/-- Center of the square in the exact scalar certificate. -/
noncomputable def scalarCenterFortySix : ℝ := (17235178443239463193158760448293469599015016213915645155098514703808841 / 10000000000000000000000000000000000000000000000000000000000000000000000)

/-- Linear factor multiplying the square in the scalar certificate. -/
noncomputable def scalarSquareLinearFortySix : ℝ := (77104893740166524227599964734612488747078415048541635642033770541461977138504992080670771113487373038714037780362877367151723575924887454359 / 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)

/-- Remaining nonnegative linear coefficient in the scalar certificate. -/
noncomputable def scalarLinearCoeffFortySix : ℝ := (508942106107490998299824059463822490573507804467736857516652309714479898054037573293440461252057032311853825333381547422402182794501544563757 / 200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)

/-- Remaining positive constant in the scalar certificate. -/
noncomputable def scalarConstantFortySix : ℝ := (4292739408359716907139565606792321092617390590722150757220476623006763928042007634749538313066151841499488679807279641951570932551980491471181471132509268997635898520780338883624300701567693574412596924778408121 / 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)

/-- Exact square-plus-nonnegative-linear certificate for the `n = 45` scalar
envelope.  Every coefficient on the right is nonnegative on `X ≥ 0`. -/
lemma normalized_fortysix_le_fortyThreePosCap {X : ℝ} (hX : 0 ≤ X) :
    90 / (45 + X ^ 2) - 1 / (1 + X) ≤ FortySixPosCap := by
  have hXden : 0 < 1 + X := by linarith
  have hXsqden : 0 < 45 + X ^ 2 := by positivity
  have hden : 0 < (45 + X ^ 2) * (1 + X) := mul_pos hXsqden hXden
  have hg : 90 / (45 + X ^ 2) - 1 / (1 + X) =
      (-X ^ 2 + 90 * X + 45) / ((45 + X ^ 2) * (1 + X)) := by
    field_simp [hXden.ne', hXsqden.ne']
    ring
  rw [hg, div_le_iff₀ hden]
  have hfac : 0 ≤ FortySixPosCap * X + scalarSquareLinearFortySix := by
    have hmul : 0 ≤ FortySixPosCap * X :=
      mul_nonneg (by norm_num [FortySixPosCap]) hX
    have hq : 0 ≤ scalarSquareLinearFortySix := by
      norm_num [scalarSquareLinearFortySix]
    linarith
  have hprod : 0 ≤ (FortySixPosCap * X + scalarSquareLinearFortySix) *
      (X - scalarCenterFortySix) ^ 2 := mul_nonneg hfac (sq_nonneg _)
  have hlin : 0 ≤ scalarLinearCoeffFortySix * X :=
    mul_nonneg (by norm_num [scalarLinearCoeffFortySix]) hX
  have hconst : 0 ≤ scalarConstantFortySix := by
    norm_num [scalarConstantFortySix]
  have hid : FortySixPosCap * ((45 + X ^ 2) * (1 + X)) -
      (-X ^ 2 + 90 * X + 45) =
      (FortySixPosCap * X + scalarSquareLinearFortySix) *
          (X - scalarCenterFortySix) ^ 2 +
        scalarLinearCoeffFortySix * X + scalarConstantFortySix := by
    simp only [FortySixPosCap, scalarSquareLinearFortySix, scalarCenterFortySix,
      scalarLinearCoeffFortySix, scalarConstantFortySix]
    ring_nf
  have hP : 0 ≤ FortySixPosCap * ((45 + X ^ 2) * (1 + X)) -
      (-X ^ 2 + 90 * X + 45) := by
    rw [hid]
    exact add_nonneg (add_nonneg hprod hlin) hconst
  linarith

/-- Cauchy reduction for the forty-three-entry scalar envelope. -/
lemma normalized_fortysix_le_fortyThreePosCap_of_sq_sum_le {X Y : ℝ}
    (hX : 0 ≤ X) (hXY : X ^ 2 ≤ 45 * Y) :
    2 / (1 + Y) - 1 / (1 + X) ≤ FortySixPosCap := by
  have hY : 0 ≤ Y := by nlinarith [sq_nonneg X]
  have hYden : 0 < 1 + Y := by linarith
  have hXsqden : 0 < 45 + X ^ 2 := by positivity
  have hcompare : 2 / (1 + Y) ≤ 90 / (45 + X ^ 2) := by
    apply (div_le_div_iff₀ hYden hXsqden).2
    nlinarith
  exact (sub_le_sub_right hcompare (1 / (1 + X))).trans
    (normalized_fortysix_le_fortyThreePosCap hX)

/-- FortySix-entry exponent-two absolute-coefficient cap. -/
lemma sum_abs_menuCoeff_two_le_fortyThreeCap {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 46) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) :
    (∑ a ∈ t, |SafeAgents.Rough.menuCoeff t 2 q a|) ≤ FortySixCap := by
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
    (A := A) (t := t) 46 (by norm_num) ht hcard hp hpsum
    (c := FortySixPosCap)
    (fun hX hXY => normalized_fortysix_le_fortyThreePosCap_of_sq_sum_le hX hXY)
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
        2 * FortySixPosCap - 1 := hbound
    _ = FortySixCap := by norm_num [FortySixPosCap, FortySixCap]

/-- The forty-three-entry cap packaged as a finite menu-mean bound. -/
lemma menuMeanBound_fin_fortysix_two_fortyThreeCap :
    MenuMeanBound (Fin 46) 46 2 FortySixCap := by
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_two_le_fortyThreeCap ht hcard hq

/-- The forty-three-entry cap uniformly over all action types. -/
lemma universalMenuBound_fortysix_two_fortyThreeCap :
    UniversalMenuBound 46 2 FortySixCap := by
  classical
  intro Ar
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_two_le_fortyThreeCap ht hcard hq

/-- Upper bound for the sharp forty-three-entry exponent-two constant. -/
lemma sharpMenuConstant_fortysix_two_le_fortyThreeCap :
    sharpMenuConstant 46 2 ≤ FortySixCap :=
  sharpMenuConstant_le_of_bound (by norm_num) universalMenuBound_fortysix_two_fortyThreeCap


/-! ## A matching symmetric forty-three-entry witness -/

/-- Expansion of a finite sum over `Fin 46`. -/
lemma sum_univ_fortysix {M : Type} [AddCommMonoid M] (f : Fin 46 → M) :
    ∑ i, f i = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 + f 11 + f 12 + f 13 + f 14 + f 15 + f 16 + f 17 + f 18 + f 19 + f 20 + f 21 + f 22 + f 23 + f 24 + f 25 + f 26 + f 27 + f 28 + f 29 + f 30 + f 31 + f 32 + f 33 + f 34 + f 35 + f 36 + f 37 + f 38 + f 39 + f 40 + f 41 + f 42 + f 43 + f 44 + f 45 := by
  rw [Fin.sum_univ_castSucc,
    SafeAgents.Rough.Cap4.FortyFiveTwoMerge.sum_univ_fortyfive
      (fun i : Fin 45 => f i.castSucc)]
  rfl

/-- The symmetric forty-three-entry menu `(1, r, ..., r)`. -/
noncomputable def FortySixQOfTwo (r : ℝ) : Fin 46 → ℝ :=
  fun i => if i = 0 then 1 else r

lemma FortySixQOfTwo_pos {r : ℝ} (hr : 0 < r) : ∀ i, 0 < FortySixQOfTwo r i := by
  intro i
  fin_cases i <;> norm_num [FortySixQOfTwo, hr]

noncomputable def symDenFortySix (r : ℝ) : ℝ := (r ^ 2 + 45) * (r + 45)
noncomputable def symZeroFortySix (r : ℝ) : ℝ :=
  (r ^ 3 + 90 * r ^ 2 - 45 * r) / symDenFortySix r
noncomputable def symOtherFortySix (r : ℝ) : ℝ :=
  (-r ^ 2 + 2 * r + 45) / symDenFortySix r
noncomputable def symValueFortySix (r : ℝ) : ℝ :=
  (r ^ 3 + 135 * r ^ 2 - 135 * r - 2025) / symDenFortySix r

lemma symDenFortySix_pos {r : ℝ} (hr : 0 < r) : 0 < symDenFortySix r := by
  unfold symDenFortySix
  positivity

set_option maxHeartbeats 8000000 in
/-- Exact formula for the exponent-two coefficients of the symmetric menu. -/
lemma menuCoeff_FortySixQOfTwo_apply {r : ℝ} (hr : 0 < r) (a : Fin 46) :
    menuCoeff (Finset.univ : Finset (Fin 46)) 2 (FortySixQOfTwo r) a =
      if a = 0 then symZeroFortySix r else symOtherFortySix r := by
  fin_cases a <;>
    norm_num [FortySixQOfTwo, symZeroFortySix, symOtherFortySix,
      symDenFortySix, menuCoeff, menuDenWeight, menuNumWeight,
      sum_univ_fortysix, Real.rpow_neg, Real.rpow_neg_one,
      Real.rpow_natCast] <;>
    field_simp [hr.ne'] <;> ring

/-- In the one-positive/45-negative sign regime, the absolute sum is
`symValueFortySix`. -/
lemma coeffSum_FortySixQOfTwo_of_eight_le {r : ℝ} (hr : 8 ≤ r) :
    (∑ a : Fin 46, |menuCoeff (Finset.univ : Finset (Fin 46)) 2
      (FortySixQOfTwo r) a|) = symValueFortySix r := by
  have hr0 : 0 < r := by linarith
  have hD := symDenFortySix_pos hr0
  have hzeroNum : 0 ≤ r ^ 3 + 90 * r ^ 2 - 45 * r := by
    have hfac : 0 ≤ r * (r ^ 2 + 90 * r - 45) := by
      apply mul_nonneg hr0.le
      nlinarith [sq_nonneg r, hr]
    nlinarith [hfac]
  have hotherNum : -r ^ 2 + 2 * r + 45 ≤ 0 := by
    have hnon : 0 ≤ (r - 8) * (r + 6) :=
      mul_nonneg (by linarith) (by linarith)
    nlinarith [hnon]
  have hzero : 0 ≤ symZeroFortySix r := div_nonneg hzeroNum hD.le
  have hother : symOtherFortySix r ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg hotherNum hD.le
  have h0abs : |menuCoeff (Finset.univ : Finset (Fin 46)) 2
      (FortySixQOfTwo r) 0| = symZeroFortySix r := by
    rw [menuCoeff_FortySixQOfTwo_apply hr0 0]
    simp [abs_of_nonneg hzero]
  have hotherAbs : ∀ a ∈ (Finset.univ.erase (0 : Fin 46)),
      |menuCoeff (Finset.univ : Finset (Fin 46)) 2 (FortySixQOfTwo r) a| =
        -symOtherFortySix r := by
    intro a ha
    have ha0 : a ≠ 0 := (Finset.mem_erase.mp ha).1
    rw [menuCoeff_FortySixQOfTwo_apply hr0 a]
    simp [ha0, abs_of_nonpos hother]
  have hsplit : (∑ a : Fin 46, |menuCoeff (Finset.univ : Finset (Fin 46)) 2
      (FortySixQOfTwo r) a|) =
      |menuCoeff (Finset.univ : Finset (Fin 46)) 2 (FortySixQOfTwo r) 0| +
        ∑ a ∈ (Finset.univ.erase (0 : Fin 46)),
          |menuCoeff (Finset.univ : Finset (Fin 46)) 2 (FortySixQOfTwo r) a| := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin 46))]
  rw [hsplit, h0abs, Finset.sum_congr rfl hotherAbs, Finset.sum_const]
  simp only [nsmul_eq_mul]
  have hcard : ((Finset.univ.erase (0 : Fin 46)).card : ℝ) = 45 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _)]
    norm_num
  rw [hcard]
  unfold symValueFortySix symZeroFortySix symOtherFortySix
  field_simp [hD.ne']
  ring

/-- Every point in the symmetric sign regime lower-bounds every sharp
constant with budget at least 46. -/
theorem FortySixQOfTwo_le_sharpMenuConstant {K : ℕ} (hK : 46 ≤ K)
    {r : ℝ} (hr : 8 ≤ r) :
    symValueFortySix r ≤ sharpMenuConstant K 2 := by
  apply le_sharpMenuConstant_of_lowerBound (by norm_num : (1 : ℝ) ≤ 2)
  intro d hd
  have h42 : MenuMeanBound (Fin 46) 46 2 d :=
    SafeAgents.Rough.MenuNormalize.menuMeanBound_of_embedding (Fin.castLEEmb hK)
      (SafeAgents.Rough.MenuNormalize.menuMeanBound_mono_budget hK (hd (Fin K)))
  have hle := SafeAgents.Rough.Cap3.Bridge.coeffSum_le_of_menuMeanBound
    (t := (Finset.univ : Finset (Fin 46))) (by exact ⟨0, by simp⟩) (by simp)
    (q := FortySixQOfTwo r) (fun a _ => FortySixQOfTwo_pos (by linarith) a) h42
  rwa [coeffSum_FortySixQOfTwo_of_eight_le hr] at hle

/-- The rational symmetric ratio `45 / scalarCenterFortySix`. -/
noncomputable def witnessRFortySix : ℝ := (450000000000000000000000000000000000000000000000000000000000000000000000 / 17235178443239463193158760448293469599015016213915645155098514703808841)

/-- Exact absolute-coefficient-sum value at `witnessRFortySix`. -/
noncomputable def witnessValueFortySix : ℝ := (263643634232965520549071577932505751304457430111649028754667826288040832991799603589150221716401454906459168745266629082676122260678064425774295968906442961181974519288312466210306976991926865243363019935455032679 / 130648550225938691208220090758158000746652760556649618391018262775657462375466197116736425242528795785591692215074058482073932665893282178960084031093557038818025480711687533789693023008073134756636980064544967321)

lemma witnessRFortySix_eq_41_div_scalarCenterFortySix :
    witnessRFortySix = 45 / scalarCenterFortySix := by
  norm_num [witnessRFortySix, scalarCenterFortySix]

lemma witnessRFortySix_eight_le : 8 ≤ witnessRFortySix := by
  norm_num [witnessRFortySix]

lemma symValueFortySix_witnessRFortySix :
    symValueFortySix witnessRFortySix = witnessValueFortySix := by
  norm_num [symValueFortySix, symDenFortySix, witnessRFortySix,
    witnessValueFortySix]

lemma coeffSum_witnessRFortySix :
    (∑ a : Fin 46, |menuCoeff (Finset.univ : Finset (Fin 46)) 2
      (FortySixQOfTwo witnessRFortySix) a|) = witnessValueFortySix := by
  rw [coeffSum_FortySixQOfTwo_of_eight_le witnessRFortySix_eight_le]
  exact symValueFortySix_witnessRFortySix

theorem witnessValueFortySix_le_sharpMenuConstant {K : ℕ} (hK : 46 ≤ K) :
    witnessValueFortySix ≤ sharpMenuConstant K 2 := by
  have h := FortySixQOfTwo_le_sharpMenuConstant hK
    (r := witnessRFortySix) witnessRFortySix_eight_le
  rwa [symValueFortySix_witnessRFortySix] at h

/-- Near-optimal exact rational bracket for the forty-three-entry sharp constant. -/
theorem sharpMenuConstant_fortysix_two_bracket :
    witnessValueFortySix ≤ sharpMenuConstant 46 2 ∧
      sharpMenuConstant 46 2 ≤ FortySixCap :=
  ⟨witnessValueFortySix_le_sharpMenuConstant (by norm_num),
    sharpMenuConstant_fortysix_two_le_fortyThreeCap⟩

lemma fortysix_two_bracket_width_lt_1e50 :
    0 < FortySixCap - witnessValueFortySix ∧
      FortySixCap - witnessValueFortySix < 1 / 10 ^ 50 := by
  constructor <;> norm_num [FortySixCap, witnessValueFortySix]

end SafeAgents.Rough.Cap4.FortySixTwoMerge
