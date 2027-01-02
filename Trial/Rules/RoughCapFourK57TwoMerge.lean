import Trial.Rules.RoughCapFourK56TwoMerge

/-!
# Fifty-seven-entry exponent-two cap by merging negative coefficients

For at most fifty-seven entries there are at most fifty-six negative coefficients.
Cauchy--Schwarz and the general normalized merge reduce the absolute
coefficient sum to `112 / (56 + X²) - 1 / (1 + X)`.  The exact
square-plus-nonnegative-linear certificate below bounds this scalar envelope.
A rational symmetric witness gives a sharp-constant bracket of width below
`10⁻⁵⁰`.

The maximizing critical point satisfies
`X⁴ - 224X³ - 336X² - 224X + 3136 = 0`.  The rational center used below is a
55-decimal truncation of its relevant positive root; all subsequent constants
are exact rational numbers, and the certificate itself needs no numerical
approximation.
-/

namespace SafeAgents.Rough.Cap4.FiftySevenTwoMerge

open scoped Real
open Finset Set
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.FiniteMenuCap
open SafeAgents.Rough.Cap3.SharpBudget
open SafeAgents.Rough.Cap3.Bridge

variable {A : Type} [DecidableEq A]

/-! ## Exponent-two upper bound for `K = 57` -/

/-- Positive scalar cap for the forty-three-entry envelope. -/
noncomputable def FiftySevenPosCap : ℝ := (15340546951183434000453011509469945906641870490002166997 / 10000000000000000000000000000000000000000000000000000000)

/-- Absolute-coefficient cap for fiftyseven entries at exponent two. -/
noncomputable def FiftySevenCap : ℝ := (10340546951183434000453011509469945906641870490002166997 / 5000000000000000000000000000000000000000000000000000000)

/-- Center of the square in the exact scalar certificate. -/
noncomputable def scalarCenterFiftySeven : ℝ := (9466641749055889709575249616265507766533082860525650149 / 5000000000000000000000000000000000000000000000000000000)

/-- Linear factor multiplying the square in the scalar certificate. -/
noncomputable def scalarSquareLinearFiftySeven : ℝ := (208574829599383724980834215520877863741356735783378768988074027786291487288463457139940594603666713512295932553 / 25000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)

/-- Remaining nonnegative linear coefficient in the scalar certificate. -/
noncomputable def scalarLinearCoeffFiftySeven : ℝ := (1555174495443068735066132069239355708751227256253008966541565621290174868093324885284605214181397035575735201191 / 250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)

/-- Remaining positive constant in the scalar certificate. -/
noncomputable def scalarConstantFiftySeven : ℝ := (2298366273199781445989575601961429808338204850026383567965063827384879316573957542266108143961404303761300692805245272337214488033822067169118039420627601483135290847 / 625000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)

/-- Exact square-plus-nonnegative-linear certificate for the `n = 56` scalar
envelope.  Every coefficient on the right is nonnegative on `X ≥ 0`. -/
lemma normalized_fiftyseven_le_fortyThreePosCap {X : ℝ} (hX : 0 ≤ X) :
    112 / (56 + X ^ 2) - 1 / (1 + X) ≤ FiftySevenPosCap := by
  have hXden : 0 < 1 + X := by linarith
  have hXsqden : 0 < 56 + X ^ 2 := by positivity
  have hden : 0 < (56 + X ^ 2) * (1 + X) := mul_pos hXsqden hXden
  have hg : 112 / (56 + X ^ 2) - 1 / (1 + X) =
      (-X ^ 2 + 112 * X + 56) / ((56 + X ^ 2) * (1 + X)) := by
    field_simp [hXden.ne', hXsqden.ne']
    ring
  rw [hg, div_le_iff₀ hden]
  have hfac : 0 ≤ FiftySevenPosCap * X + scalarSquareLinearFiftySeven := by
    have hmul : 0 ≤ FiftySevenPosCap * X :=
      mul_nonneg (by norm_num [FiftySevenPosCap]) hX
    have hq : 0 ≤ scalarSquareLinearFiftySeven := by
      norm_num [scalarSquareLinearFiftySeven]
    linarith
  have hprod : 0 ≤ (FiftySevenPosCap * X + scalarSquareLinearFiftySeven) *
      (X - scalarCenterFiftySeven) ^ 2 := mul_nonneg hfac (sq_nonneg _)
  have hlin : 0 ≤ scalarLinearCoeffFiftySeven * X :=
    mul_nonneg (by norm_num [scalarLinearCoeffFiftySeven]) hX
  have hconst : 0 ≤ scalarConstantFiftySeven := by
    norm_num [scalarConstantFiftySeven]
  have hid : FiftySevenPosCap * ((56 + X ^ 2) * (1 + X)) -
      (-X ^ 2 + 112 * X + 56) =
      (FiftySevenPosCap * X + scalarSquareLinearFiftySeven) *
          (X - scalarCenterFiftySeven) ^ 2 +
        scalarLinearCoeffFiftySeven * X + scalarConstantFiftySeven := by
    simp only [FiftySevenPosCap, scalarSquareLinearFiftySeven, scalarCenterFiftySeven,
      scalarLinearCoeffFiftySeven, scalarConstantFiftySeven]
    ring_nf
  have hP : 0 ≤ FiftySevenPosCap * ((56 + X ^ 2) * (1 + X)) -
      (-X ^ 2 + 112 * X + 56) := by
    rw [hid]
    exact add_nonneg (add_nonneg hprod hlin) hconst
  linarith

/-- Cauchy reduction for the forty-three-entry scalar envelope. -/
lemma normalized_fiftyseven_le_fortyThreePosCap_of_sq_sum_le {X Y : ℝ}
    (hX : 0 ≤ X) (hXY : X ^ 2 ≤ 56 * Y) :
    2 / (1 + Y) - 1 / (1 + X) ≤ FiftySevenPosCap := by
  have hY : 0 ≤ Y := by nlinarith [sq_nonneg X]
  have hYden : 0 < 1 + Y := by linarith
  have hXsqden : 0 < 56 + X ^ 2 := by positivity
  have hcompare : 2 / (1 + Y) ≤ 112 / (56 + X ^ 2) := by
    apply (div_le_div_iff₀ hYden hXsqden).2
    nlinarith
  exact (sub_le_sub_right hcompare (1 / (1 + X))).trans
    (normalized_fiftyseven_le_fortyThreePosCap hX)

/-- FiftySeven-entry exponent-two absolute-coefficient cap. -/
lemma sum_abs_menuCoeff_two_le_fortyThreeCap {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 57) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) :
    (∑ a ∈ t, |SafeAgents.Rough.menuCoeff t 2 q a|) ≤ FiftySevenCap := by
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
    (A := A) (t := t) 57 (by norm_num) ht hcard hp hpsum
    (c := FiftySevenPosCap)
    (fun hX hXY => normalized_fiftyseven_le_fortyThreePosCap_of_sq_sum_le hX hXY)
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
        2 * FiftySevenPosCap - 1 := hbound
    _ = FiftySevenCap := by norm_num [FiftySevenPosCap, FiftySevenCap]

/-- The forty-three-entry cap packaged as a finite menu-mean bound. -/
lemma menuMeanBound_fin_fiftyseven_two_fortyThreeCap :
    MenuMeanBound (Fin 57) 57 2 FiftySevenCap := by
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_two_le_fortyThreeCap ht hcard hq

/-- The forty-three-entry cap uniformly over all action types. -/
lemma universalMenuBound_fiftyseven_two_fortyThreeCap :
    UniversalMenuBound 57 2 FiftySevenCap := by
  classical
  intro Ar
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_two_le_fortyThreeCap ht hcard hq

/-- Upper bound for the sharp forty-three-entry exponent-two constant. -/
lemma sharpMenuConstant_fiftyseven_two_le_fortyThreeCap :
    sharpMenuConstant 57 2 ≤ FiftySevenCap :=
  sharpMenuConstant_le_of_bound (by norm_num) universalMenuBound_fiftyseven_two_fortyThreeCap


/-! ## A matching symmetric forty-three-entry witness -/

/-- Expansion of a finite sum over `Fin 57`. -/
lemma sum_univ_fiftyseven {M : Type} [AddCommMonoid M] (f : Fin 57 → M) :
    ∑ i, f i = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 + f 11 + f 12 + f 13 + f 14 + f 15 + f 16 + f 17 + f 18 + f 19 + f 20 + f 21 + f 22 + f 23 + f 24 + f 25 + f 26 + f 27 + f 28 + f 29 + f 30 + f 31 + f 32 + f 33 + f 34 + f 35 + f 36 + f 37 + f 38 + f 39 + f 40 + f 41 + f 42 + f 43 + f 44 + f 45 + f 46 + f 47 + f 48 + f 49 + f 50 + f 51 + f 52 + f 53 + f 54 + f 55 + f 56 := by
  rw [Fin.sum_univ_castSucc,
    SafeAgents.Rough.Cap4.FiftySixTwoMerge.sum_univ_fiftysix
      (fun i : Fin 56 => f i.castSucc)]
  rfl

/-- The symmetric forty-three-entry menu `(1, r, ..., r)`. -/
noncomputable def FiftySevenQOfTwo (r : ℝ) : Fin 57 → ℝ :=
  fun i => if i = 0 then 1 else r

lemma FiftySevenQOfTwo_pos {r : ℝ} (hr : 0 < r) : ∀ i, 0 < FiftySevenQOfTwo r i := by
  intro i
  fin_cases i <;> norm_num [FiftySevenQOfTwo, hr]

noncomputable def symDenFiftySeven (r : ℝ) : ℝ := (r ^ 2 + 56) * (r + 56)
noncomputable def symZeroFiftySeven (r : ℝ) : ℝ :=
  (r ^ 3 + 112 * r ^ 2 - 56 * r) / symDenFiftySeven r
noncomputable def symOtherFiftySeven (r : ℝ) : ℝ :=
  (-r ^ 2 + 2 * r + 56) / symDenFiftySeven r
noncomputable def symValueFiftySeven (r : ℝ) : ℝ :=
  (r ^ 3 + 168 * r ^ 2 - 168 * r - 3136) / symDenFiftySeven r

lemma symDenFiftySeven_pos {r : ℝ} (hr : 0 < r) : 0 < symDenFiftySeven r := by
  unfold symDenFiftySeven
  positivity

set_option maxHeartbeats 32000000 in
/-- Exact formula for the exponent-two coefficients of the symmetric menu. -/
lemma menuCoeff_FiftySevenQOfTwo_apply {r : ℝ} (hr : 0 < r) (a : Fin 57) :
    menuCoeff (Finset.univ : Finset (Fin 57)) 2 (FiftySevenQOfTwo r) a =
      if a = 0 then symZeroFiftySeven r else symOtherFiftySeven r := by
  fin_cases a <;>
    norm_num [FiftySevenQOfTwo, symZeroFiftySeven, symOtherFiftySeven,
      symDenFiftySeven, menuCoeff, menuDenWeight, menuNumWeight,
      sum_univ_fiftyseven, Real.rpow_neg, Real.rpow_neg_one,
      Real.rpow_natCast] <;>
    field_simp [hr.ne'] <;> ring

/-- In the one-positive/56-negative sign regime, the absolute sum is
`symValueFiftySeven`. -/
lemma coeffSum_FiftySevenQOfTwo_of_nine_le {r : ℝ} (hr : 9 ≤ r) :
    (∑ a : Fin 57, |menuCoeff (Finset.univ : Finset (Fin 57)) 2
      (FiftySevenQOfTwo r) a|) = symValueFiftySeven r := by
  have hr0 : 0 < r := by linarith
  have hD := symDenFiftySeven_pos hr0
  have hzeroNum : 0 ≤ r ^ 3 + 112 * r ^ 2 - 56 * r := by
    have hfac : 0 ≤ r * (r ^ 2 + 112 * r - 56) := by
      apply mul_nonneg hr0.le
      nlinarith [sq_nonneg r, hr]
    nlinarith [hfac]
  have hotherNum : -r ^ 2 + 2 * r + 56 ≤ 0 := by
    have hnon : 0 ≤ (r - 8) * (r + 6) :=
      mul_nonneg (by linarith) (by linarith)
    nlinarith [hnon]
  have hzero : 0 ≤ symZeroFiftySeven r := div_nonneg hzeroNum hD.le
  have hother : symOtherFiftySeven r ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg hotherNum hD.le
  have h0abs : |menuCoeff (Finset.univ : Finset (Fin 57)) 2
      (FiftySevenQOfTwo r) 0| = symZeroFiftySeven r := by
    rw [menuCoeff_FiftySevenQOfTwo_apply hr0 0]
    simp [abs_of_nonneg hzero]
  have hotherAbs : ∀ a ∈ (Finset.univ.erase (0 : Fin 57)),
      |menuCoeff (Finset.univ : Finset (Fin 57)) 2 (FiftySevenQOfTwo r) a| =
        -symOtherFiftySeven r := by
    intro a ha
    have ha0 : a ≠ 0 := (Finset.mem_erase.mp ha).1
    rw [menuCoeff_FiftySevenQOfTwo_apply hr0 a]
    simp [ha0, abs_of_nonpos hother]
  have hsplit : (∑ a : Fin 57, |menuCoeff (Finset.univ : Finset (Fin 57)) 2
      (FiftySevenQOfTwo r) a|) =
      |menuCoeff (Finset.univ : Finset (Fin 57)) 2 (FiftySevenQOfTwo r) 0| +
        ∑ a ∈ (Finset.univ.erase (0 : Fin 57)),
          |menuCoeff (Finset.univ : Finset (Fin 57)) 2 (FiftySevenQOfTwo r) a| := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin 57))]
  rw [hsplit, h0abs, Finset.sum_congr rfl hotherAbs, Finset.sum_const]
  simp only [nsmul_eq_mul]
  have hcard : ((Finset.univ.erase (0 : Fin 57)).card : ℝ) = 56 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _)]
    norm_num
  rw [hcard]
  unfold symValueFiftySeven symZeroFiftySeven symOtherFiftySeven
  field_simp [hD.ne']
  ring

/-- Every point in the symmetric sign regime lower-bounds every sharp
constant with budget at least 57. -/
theorem FiftySevenQOfTwo_le_sharpMenuConstant {K : ℕ} (hK : 57 ≤ K)
    {r : ℝ} (hr : 9 ≤ r) :
    symValueFiftySeven r ≤ sharpMenuConstant K 2 := by
  apply le_sharpMenuConstant_of_lowerBound (by norm_num : (1 : ℝ) ≤ 2)
  intro d hd
  have h42 : MenuMeanBound (Fin 57) 57 2 d :=
    SafeAgents.Rough.MenuNormalize.menuMeanBound_of_embedding (Fin.castLEEmb hK)
      (SafeAgents.Rough.MenuNormalize.menuMeanBound_mono_budget hK (hd (Fin K)))
  have hle := SafeAgents.Rough.Cap3.Bridge.coeffSum_le_of_menuMeanBound
    (t := (Finset.univ : Finset (Fin 57))) (by exact ⟨0, by simp⟩) (by simp)
    (q := FiftySevenQOfTwo r) (fun a _ => FiftySevenQOfTwo_pos (by linarith) a) h42
  rwa [coeffSum_FiftySevenQOfTwo_of_nine_le hr] at hle

/-- The rational symmetric ratio `56 / scalarCenterFiftySeven`. -/
noncomputable def witnessRFiftySeven : ℝ := (280000000000000000000000000000000000000000000000000000000 / 9466641749055889709575249616265507766533082860525650149)

/-- Exact absolute-coefficient-sum value at `witnessRFiftySeven`. -/
noncomputable def witnessValueFiftySeven : ℝ := (14855753608498556910908040680946001048804662757211590677406123905054235239642735979754796917093468480882302360206525965095841000603050000006720604391054824684209914017 / 7183253303055877364575717903387923527619313754746662636096425711420953617257959110852858669447021517920551899123474034904158999396949999993279395608945175315790085983)

lemma witnessRFiftySeven_eq_41_div_scalarCenterFiftySeven :
    witnessRFiftySeven = 56 / scalarCenterFiftySeven := by
  norm_num [witnessRFiftySeven, scalarCenterFiftySeven]

lemma witnessRFiftySeven_nine_le : 9 ≤ witnessRFiftySeven := by
  norm_num [witnessRFiftySeven]

lemma symValueFiftySeven_witnessRFiftySeven :
    symValueFiftySeven witnessRFiftySeven = witnessValueFiftySeven := by
  norm_num [symValueFiftySeven, symDenFiftySeven, witnessRFiftySeven,
    witnessValueFiftySeven]

lemma coeffSum_witnessRFiftySeven :
    (∑ a : Fin 57, |menuCoeff (Finset.univ : Finset (Fin 57)) 2
      (FiftySevenQOfTwo witnessRFiftySeven) a|) = witnessValueFiftySeven := by
  rw [coeffSum_FiftySevenQOfTwo_of_nine_le witnessRFiftySeven_nine_le]
  exact symValueFiftySeven_witnessRFiftySeven

theorem witnessValueFiftySeven_le_sharpMenuConstant {K : ℕ} (hK : 57 ≤ K) :
    witnessValueFiftySeven ≤ sharpMenuConstant K 2 := by
  have h := FiftySevenQOfTwo_le_sharpMenuConstant hK
    (r := witnessRFiftySeven) witnessRFiftySeven_nine_le
  rwa [symValueFiftySeven_witnessRFiftySeven] at h

/-- Near-optimal exact rational bracket for the forty-three-entry sharp constant. -/
theorem sharpMenuConstant_fiftyseven_two_bracket :
    witnessValueFiftySeven ≤ sharpMenuConstant 57 2 ∧
      sharpMenuConstant 57 2 ≤ FiftySevenCap :=
  ⟨witnessValueFiftySeven_le_sharpMenuConstant (by norm_num),
    sharpMenuConstant_fiftyseven_two_le_fortyThreeCap⟩

lemma fiftyseven_two_bracket_width_lt_1e50 :
    0 < FiftySevenCap - witnessValueFiftySeven ∧
      FiftySevenCap - witnessValueFiftySeven < 1 / 10 ^ 50 := by
  constructor <;> norm_num [FiftySevenCap, witnessValueFiftySeven]

end SafeAgents.Rough.Cap4.FiftySevenTwoMerge
