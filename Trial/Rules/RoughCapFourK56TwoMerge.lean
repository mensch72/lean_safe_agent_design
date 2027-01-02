import Trial.Rules.RoughCapFourK55TwoMerge

/-!
# Fifty-six-entry exponent-two cap by merging negative coefficients

For at most fifty-six entries there are at most fifty-five negative coefficients.
Cauchy--Schwarz and the general normalized merge reduce the absolute
coefficient sum to `110 / (55 + X²) - 1 / (1 + X)`.  The exact
square-plus-nonnegative-linear certificate below bounds this scalar envelope.
A rational symmetric witness gives a sharp-constant bracket of width below
`10⁻⁵⁰`.

The maximizing critical point satisfies
`X⁴ - 220X³ - 330X² - 220X + 3025 = 0`.  The rational center used below is a
60-decimal truncation of its relevant positive root; all subsequent constants
are exact rational numbers, and the certificate itself needs no numerical
approximation.
-/

namespace SafeAgents.Rough.Cap4.FiftySixTwoMerge

open scoped Real
open Finset Set
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.FiniteMenuCap
open SafeAgents.Rough.Cap3.SharpBudget
open SafeAgents.Rough.Cap3.Bridge

variable {A : Type} [DecidableEq A]

/-! ## Exponent-two upper bound for `K = 56` -/

/-- Positive scalar cap for the forty-three-entry envelope. -/
noncomputable def FiftySixPosCap : ℝ := (95750918034113318052413832195564606067998231354509879099019 / 62500000000000000000000000000000000000000000000000000000000)

/-- Absolute-coefficient cap for fiftysix entries at exponent two. -/
noncomputable def FiftySixCap : ℝ := (64500918034113318052413832195564606067998231354509879099019 / 31250000000000000000000000000000000000000000000000000000000)

/-- Center of the square in the exact scalar certificate. -/
noncomputable def scalarCenterFiftySix : ℝ := (375772235142937120878149185366997827003845430368693875058431 / 200000000000000000000000000000000000000000000000000000000000)

/-- Linear factor multiplying the square in the scalar certificate. -/
noncomputable def scalarSquareLinearFiftySix : ℝ := (51805628290078260118298586194453563235579259183172699204438685014140606423495588920763080664496691340244190554259779189 / 6250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)

/-- Remaining nonnegative linear coefficient in the scalar certificate. -/
noncomputable def scalarLinearCoeffFiftySix : ℝ := (50245831137822377816984484425821268488661107239031848399427006226588079027213084175079300009157231000942338161598377377 / 2500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)

/-- Remaining positive constant in the scalar certificate. -/
noncomputable def scalarConstantFiftySix : ℝ := (7447915041193583122180644111272301729646159441929287826970514436726096842187748314264820231218379041420761306989907603618569228429704182184501884878553166569006393347059778828171 / 250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)

/-- Exact square-plus-nonnegative-linear certificate for the `n = 55` scalar
envelope.  Every coefficient on the right is nonnegative on `X ≥ 0`. -/
lemma normalized_fiftysix_le_fortyThreePosCap {X : ℝ} (hX : 0 ≤ X) :
    110 / (55 + X ^ 2) - 1 / (1 + X) ≤ FiftySixPosCap := by
  have hXden : 0 < 1 + X := by linarith
  have hXsqden : 0 < 55 + X ^ 2 := by positivity
  have hden : 0 < (55 + X ^ 2) * (1 + X) := mul_pos hXsqden hXden
  have hg : 110 / (55 + X ^ 2) - 1 / (1 + X) =
      (-X ^ 2 + 110 * X + 55) / ((55 + X ^ 2) * (1 + X)) := by
    field_simp [hXden.ne', hXsqden.ne']
    ring
  rw [hg, div_le_iff₀ hden]
  have hfac : 0 ≤ FiftySixPosCap * X + scalarSquareLinearFiftySix := by
    have hmul : 0 ≤ FiftySixPosCap * X :=
      mul_nonneg (by norm_num [FiftySixPosCap]) hX
    have hq : 0 ≤ scalarSquareLinearFiftySix := by
      norm_num [scalarSquareLinearFiftySix]
    linarith
  have hprod : 0 ≤ (FiftySixPosCap * X + scalarSquareLinearFiftySix) *
      (X - scalarCenterFiftySix) ^ 2 := mul_nonneg hfac (sq_nonneg _)
  have hlin : 0 ≤ scalarLinearCoeffFiftySix * X :=
    mul_nonneg (by norm_num [scalarLinearCoeffFiftySix]) hX
  have hconst : 0 ≤ scalarConstantFiftySix := by
    norm_num [scalarConstantFiftySix]
  have hid : FiftySixPosCap * ((55 + X ^ 2) * (1 + X)) -
      (-X ^ 2 + 110 * X + 55) =
      (FiftySixPosCap * X + scalarSquareLinearFiftySix) *
          (X - scalarCenterFiftySix) ^ 2 +
        scalarLinearCoeffFiftySix * X + scalarConstantFiftySix := by
    simp only [FiftySixPosCap, scalarSquareLinearFiftySix, scalarCenterFiftySix,
      scalarLinearCoeffFiftySix, scalarConstantFiftySix]
    ring_nf
  have hP : 0 ≤ FiftySixPosCap * ((55 + X ^ 2) * (1 + X)) -
      (-X ^ 2 + 110 * X + 55) := by
    rw [hid]
    exact add_nonneg (add_nonneg hprod hlin) hconst
  linarith

/-- Cauchy reduction for the forty-three-entry scalar envelope. -/
lemma normalized_fiftysix_le_fortyThreePosCap_of_sq_sum_le {X Y : ℝ}
    (hX : 0 ≤ X) (hXY : X ^ 2 ≤ 55 * Y) :
    2 / (1 + Y) - 1 / (1 + X) ≤ FiftySixPosCap := by
  have hY : 0 ≤ Y := by nlinarith [sq_nonneg X]
  have hYden : 0 < 1 + Y := by linarith
  have hXsqden : 0 < 55 + X ^ 2 := by positivity
  have hcompare : 2 / (1 + Y) ≤ 110 / (55 + X ^ 2) := by
    apply (div_le_div_iff₀ hYden hXsqden).2
    nlinarith
  exact (sub_le_sub_right hcompare (1 / (1 + X))).trans
    (normalized_fiftysix_le_fortyThreePosCap hX)

/-- FiftySix-entry exponent-two absolute-coefficient cap. -/
lemma sum_abs_menuCoeff_two_le_fortyThreeCap {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 56) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) :
    (∑ a ∈ t, |SafeAgents.Rough.menuCoeff t 2 q a|) ≤ FiftySixCap := by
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
    (A := A) (t := t) 56 (by norm_num) ht hcard hp hpsum
    (c := FiftySixPosCap)
    (fun hX hXY => normalized_fiftysix_le_fortyThreePosCap_of_sq_sum_le hX hXY)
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
        2 * FiftySixPosCap - 1 := hbound
    _ = FiftySixCap := by norm_num [FiftySixPosCap, FiftySixCap]

/-- The forty-three-entry cap packaged as a finite menu-mean bound. -/
lemma menuMeanBound_fin_fiftysix_two_fortyThreeCap :
    MenuMeanBound (Fin 56) 56 2 FiftySixCap := by
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_two_le_fortyThreeCap ht hcard hq

/-- The forty-three-entry cap uniformly over all action types. -/
lemma universalMenuBound_fiftysix_two_fortyThreeCap :
    UniversalMenuBound 56 2 FiftySixCap := by
  classical
  intro Ar
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_two_le_fortyThreeCap ht hcard hq

/-- Upper bound for the sharp forty-three-entry exponent-two constant. -/
lemma sharpMenuConstant_fiftysix_two_le_fortyThreeCap :
    sharpMenuConstant 56 2 ≤ FiftySixCap :=
  sharpMenuConstant_le_of_bound (by norm_num) universalMenuBound_fiftysix_two_fortyThreeCap


/-! ## A matching symmetric forty-three-entry witness -/

/-- Expansion of a finite sum over `Fin 56`. -/
lemma sum_univ_fiftysix {M : Type} [AddCommMonoid M] (f : Fin 56 → M) :
    ∑ i, f i = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 + f 11 + f 12 + f 13 + f 14 + f 15 + f 16 + f 17 + f 18 + f 19 + f 20 + f 21 + f 22 + f 23 + f 24 + f 25 + f 26 + f 27 + f 28 + f 29 + f 30 + f 31 + f 32 + f 33 + f 34 + f 35 + f 36 + f 37 + f 38 + f 39 + f 40 + f 41 + f 42 + f 43 + f 44 + f 45 + f 46 + f 47 + f 48 + f 49 + f 50 + f 51 + f 52 + f 53 + f 54 + f 55 := by
  rw [Fin.sum_univ_castSucc,
    SafeAgents.Rough.Cap4.FiftyFiveTwoMerge.sum_univ_fiftyfive
      (fun i : Fin 55 => f i.castSucc)]
  rfl

/-- The symmetric forty-three-entry menu `(1, r, ..., r)`. -/
noncomputable def FiftySixQOfTwo (r : ℝ) : Fin 56 → ℝ :=
  fun i => if i = 0 then 1 else r

lemma FiftySixQOfTwo_pos {r : ℝ} (hr : 0 < r) : ∀ i, 0 < FiftySixQOfTwo r i := by
  intro i
  fin_cases i <;> norm_num [FiftySixQOfTwo, hr]

noncomputable def symDenFiftySix (r : ℝ) : ℝ := (r ^ 2 + 55) * (r + 55)
noncomputable def symZeroFiftySix (r : ℝ) : ℝ :=
  (r ^ 3 + 110 * r ^ 2 - 55 * r) / symDenFiftySix r
noncomputable def symOtherFiftySix (r : ℝ) : ℝ :=
  (-r ^ 2 + 2 * r + 55) / symDenFiftySix r
noncomputable def symValueFiftySix (r : ℝ) : ℝ :=
  (r ^ 3 + 165 * r ^ 2 - 165 * r - 3025) / symDenFiftySix r

lemma symDenFiftySix_pos {r : ℝ} (hr : 0 < r) : 0 < symDenFiftySix r := by
  unfold symDenFiftySix
  positivity

set_option maxHeartbeats 32000000 in
/-- Exact formula for the exponent-two coefficients of the symmetric menu. -/
lemma menuCoeff_FiftySixQOfTwo_apply {r : ℝ} (hr : 0 < r) (a : Fin 56) :
    menuCoeff (Finset.univ : Finset (Fin 56)) 2 (FiftySixQOfTwo r) a =
      if a = 0 then symZeroFiftySix r else symOtherFiftySix r := by
  fin_cases a <;>
    norm_num [FiftySixQOfTwo, symZeroFiftySix, symOtherFiftySix,
      symDenFiftySix, menuCoeff, menuDenWeight, menuNumWeight,
      sum_univ_fiftysix, Real.rpow_neg, Real.rpow_neg_one,
      Real.rpow_natCast] <;>
    field_simp [hr.ne'] <;> ring

/-- In the one-positive/55-negative sign regime, the absolute sum is
`symValueFiftySix`. -/
lemma coeffSum_FiftySixQOfTwo_of_nine_le {r : ℝ} (hr : 9 ≤ r) :
    (∑ a : Fin 56, |menuCoeff (Finset.univ : Finset (Fin 56)) 2
      (FiftySixQOfTwo r) a|) = symValueFiftySix r := by
  have hr0 : 0 < r := by linarith
  have hD := symDenFiftySix_pos hr0
  have hzeroNum : 0 ≤ r ^ 3 + 110 * r ^ 2 - 55 * r := by
    have hfac : 0 ≤ r * (r ^ 2 + 110 * r - 55) := by
      apply mul_nonneg hr0.le
      nlinarith [sq_nonneg r, hr]
    nlinarith [hfac]
  have hotherNum : -r ^ 2 + 2 * r + 55 ≤ 0 := by
    have hnon : 0 ≤ (r - 8) * (r + 6) :=
      mul_nonneg (by linarith) (by linarith)
    nlinarith [hnon]
  have hzero : 0 ≤ symZeroFiftySix r := div_nonneg hzeroNum hD.le
  have hother : symOtherFiftySix r ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg hotherNum hD.le
  have h0abs : |menuCoeff (Finset.univ : Finset (Fin 56)) 2
      (FiftySixQOfTwo r) 0| = symZeroFiftySix r := by
    rw [menuCoeff_FiftySixQOfTwo_apply hr0 0]
    simp [abs_of_nonneg hzero]
  have hotherAbs : ∀ a ∈ (Finset.univ.erase (0 : Fin 56)),
      |menuCoeff (Finset.univ : Finset (Fin 56)) 2 (FiftySixQOfTwo r) a| =
        -symOtherFiftySix r := by
    intro a ha
    have ha0 : a ≠ 0 := (Finset.mem_erase.mp ha).1
    rw [menuCoeff_FiftySixQOfTwo_apply hr0 a]
    simp [ha0, abs_of_nonpos hother]
  have hsplit : (∑ a : Fin 56, |menuCoeff (Finset.univ : Finset (Fin 56)) 2
      (FiftySixQOfTwo r) a|) =
      |menuCoeff (Finset.univ : Finset (Fin 56)) 2 (FiftySixQOfTwo r) 0| +
        ∑ a ∈ (Finset.univ.erase (0 : Fin 56)),
          |menuCoeff (Finset.univ : Finset (Fin 56)) 2 (FiftySixQOfTwo r) a| := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin 56))]
  rw [hsplit, h0abs, Finset.sum_congr rfl hotherAbs, Finset.sum_const]
  simp only [nsmul_eq_mul]
  have hcard : ((Finset.univ.erase (0 : Fin 56)).card : ℝ) = 55 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _)]
    norm_num
  rw [hcard]
  unfold symValueFiftySix symZeroFiftySix symOtherFiftySix
  field_simp [hD.ne']
  ring

/-- Every point in the symmetric sign regime lower-bounds every sharp
constant with budget at least 56. -/
theorem FiftySixQOfTwo_le_sharpMenuConstant {K : ℕ} (hK : 56 ≤ K)
    {r : ℝ} (hr : 9 ≤ r) :
    symValueFiftySix r ≤ sharpMenuConstant K 2 := by
  apply le_sharpMenuConstant_of_lowerBound (by norm_num : (1 : ℝ) ≤ 2)
  intro d hd
  have h42 : MenuMeanBound (Fin 56) 56 2 d :=
    SafeAgents.Rough.MenuNormalize.menuMeanBound_of_embedding (Fin.castLEEmb hK)
      (SafeAgents.Rough.MenuNormalize.menuMeanBound_mono_budget hK (hd (Fin K)))
  have hle := SafeAgents.Rough.Cap3.Bridge.coeffSum_le_of_menuMeanBound
    (t := (Finset.univ : Finset (Fin 56))) (by exact ⟨0, by simp⟩) (by simp)
    (q := FiftySixQOfTwo r) (fun a _ => FiftySixQOfTwo_pos (by linarith) a) h42
  rwa [coeffSum_FiftySixQOfTwo_of_nine_le hr] at hle

/-- The rational symmetric ratio `55 / scalarCenterFiftySix`. -/
noncomputable def witnessRFiftySix : ℝ := (11000000000000000000000000000000000000000000000000000000000000 / 375772235142937120878149185366997827003845430368693875058431)

/-- Exact absolute-coefficient-sum value at `witnessRFiftySix`. -/
noncomputable def witnessValueFiftySix : ℝ := (2782313055268841417401437225620361405888172143450238449266156139459799703777933848909956934446123126241381747874626150676029405272044004071906383067557471700754403146423264320523009 / 1348000704907277715216625371760216764093142716368083794087140202793966725146089459353443936285580450500113480675908176619570594727955995928093616932442528299245596853576735679476991)

lemma witnessRFiftySix_eq_41_div_scalarCenterFiftySix :
    witnessRFiftySix = 55 / scalarCenterFiftySix := by
  norm_num [witnessRFiftySix, scalarCenterFiftySix]

lemma witnessRFiftySix_nine_le : 9 ≤ witnessRFiftySix := by
  norm_num [witnessRFiftySix]

lemma symValueFiftySix_witnessRFiftySix :
    symValueFiftySix witnessRFiftySix = witnessValueFiftySix := by
  norm_num [symValueFiftySix, symDenFiftySix, witnessRFiftySix,
    witnessValueFiftySix]

lemma coeffSum_witnessRFiftySix :
    (∑ a : Fin 56, |menuCoeff (Finset.univ : Finset (Fin 56)) 2
      (FiftySixQOfTwo witnessRFiftySix) a|) = witnessValueFiftySix := by
  rw [coeffSum_FiftySixQOfTwo_of_nine_le witnessRFiftySix_nine_le]
  exact symValueFiftySix_witnessRFiftySix

theorem witnessValueFiftySix_le_sharpMenuConstant {K : ℕ} (hK : 56 ≤ K) :
    witnessValueFiftySix ≤ sharpMenuConstant K 2 := by
  have h := FiftySixQOfTwo_le_sharpMenuConstant hK
    (r := witnessRFiftySix) witnessRFiftySix_nine_le
  rwa [symValueFiftySix_witnessRFiftySix] at h

/-- Near-optimal exact rational bracket for the forty-three-entry sharp constant. -/
theorem sharpMenuConstant_fiftysix_two_bracket :
    witnessValueFiftySix ≤ sharpMenuConstant 56 2 ∧
      sharpMenuConstant 56 2 ≤ FiftySixCap :=
  ⟨witnessValueFiftySix_le_sharpMenuConstant (by norm_num),
    sharpMenuConstant_fiftysix_two_le_fortyThreeCap⟩

lemma fiftysix_two_bracket_width_lt_1e50 :
    0 < FiftySixCap - witnessValueFiftySix ∧
      FiftySixCap - witnessValueFiftySix < 1 / 10 ^ 50 := by
  constructor <;> norm_num [FiftySixCap, witnessValueFiftySix]

end SafeAgents.Rough.Cap4.FiftySixTwoMerge
