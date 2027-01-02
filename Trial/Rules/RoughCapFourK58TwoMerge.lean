import Trial.Rules.RoughCapFourK57TwoMerge

/-!
# Fifty-eight-entry exponent-two cap by merging negative coefficients

For at most fifty-eight entries there are at most fifty-seven negative coefficients.
Cauchy--Schwarz and the general normalized merge reduce the absolute
coefficient sum to `114 / (57 + X²) - 1 / (1 + X)`.  The exact
square-plus-nonnegative-linear certificate below bounds this scalar envelope.
A rational symmetric witness gives a sharp-constant bracket of width below
`10⁻⁵⁰`.

The maximizing critical point satisfies
`X⁴ - 228X³ - 342X² - 228X + 3249 = 0`.  The rational center used below is a
55-decimal truncation of its relevant positive root; all subsequent constants
are exact rational numbers, and the certificate itself needs no numerical
approximation.
-/

namespace SafeAgents.Rough.Cap4.FiftyEightTwoMerge

open scoped Real
open Finset Set
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.FiniteMenuCap
open SafeAgents.Rough.Cap3.SharpBudget
open SafeAgents.Rough.Cap3.Bridge

variable {A : Type} [DecidableEq A]

/-! ## Exponent-two upper bound for `K = 58` -/

/-- Positive scalar cap for the forty-three-entry envelope. -/
noncomputable def FiftyEightPosCap : ℝ := (3840134748191845938189850608586375007818524318769181901 / 2500000000000000000000000000000000000000000000000000000)

/-- Absolute-coefficient cap for fiftyeight entries at exponent two. -/
noncomputable def FiftyEightCap : ℝ := (2590134748191845938189850608586375007818524318769181901 / 1250000000000000000000000000000000000000000000000000000)

/-- Center of the square in the exact scalar certificate. -/
noncomputable def scalarCenterFiftyEight : ℝ := (9538123888962906077617464079247402653553487336794666283 / 5000000000000000000000000000000000000000000000000000000)

/-- Linear factor multiplying the square in the scalar certificate. -/
noncomputable def scalarSquareLinearFiftyEight : ℝ := (52478017849044814483242950572583987017916235871076774806565574433200854112518024184500995301225318652218543983 / 6250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)

/-- Remaining nonnegative linear coefficient in the scalar certificate. -/
noncomputable def scalarLinearCoeffFiftyEight : ℝ := (30958258428235926507636446204930229290168861042621587943656734290828393014015710229752385850395738015927875567 / 62500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)

/-- Remaining positive constant in the scalar certificate. -/
noncomputable def scalarConstantFiftyEight : ℝ := (898755773571700356740489695400057549351792852436560663175980786870931595443443794636024821115073292782375814793460619730104497434233397826921566708374160271695197513 / 156250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)

/-- Exact square-plus-nonnegative-linear certificate for the `n = 57` scalar
envelope.  Every coefficient on the right is nonnegative on `X ≥ 0`. -/
lemma normalized_fiftyeight_le_fortyThreePosCap {X : ℝ} (hX : 0 ≤ X) :
    114 / (57 + X ^ 2) - 1 / (1 + X) ≤ FiftyEightPosCap := by
  have hXden : 0 < 1 + X := by linarith
  have hXsqden : 0 < 57 + X ^ 2 := by positivity
  have hden : 0 < (57 + X ^ 2) * (1 + X) := mul_pos hXsqden hXden
  have hg : 114 / (57 + X ^ 2) - 1 / (1 + X) =
      (-X ^ 2 + 114 * X + 57) / ((57 + X ^ 2) * (1 + X)) := by
    field_simp [hXden.ne', hXsqden.ne']
    ring
  rw [hg, div_le_iff₀ hden]
  have hfac : 0 ≤ FiftyEightPosCap * X + scalarSquareLinearFiftyEight := by
    have hmul : 0 ≤ FiftyEightPosCap * X :=
      mul_nonneg (by norm_num [FiftyEightPosCap]) hX
    have hq : 0 ≤ scalarSquareLinearFiftyEight := by
      norm_num [scalarSquareLinearFiftyEight]
    linarith
  have hprod : 0 ≤ (FiftyEightPosCap * X + scalarSquareLinearFiftyEight) *
      (X - scalarCenterFiftyEight) ^ 2 := mul_nonneg hfac (sq_nonneg _)
  have hlin : 0 ≤ scalarLinearCoeffFiftyEight * X :=
    mul_nonneg (by norm_num [scalarLinearCoeffFiftyEight]) hX
  have hconst : 0 ≤ scalarConstantFiftyEight := by
    norm_num [scalarConstantFiftyEight]
  have hid : FiftyEightPosCap * ((57 + X ^ 2) * (1 + X)) -
      (-X ^ 2 + 114 * X + 57) =
      (FiftyEightPosCap * X + scalarSquareLinearFiftyEight) *
          (X - scalarCenterFiftyEight) ^ 2 +
        scalarLinearCoeffFiftyEight * X + scalarConstantFiftyEight := by
    simp only [FiftyEightPosCap, scalarSquareLinearFiftyEight, scalarCenterFiftyEight,
      scalarLinearCoeffFiftyEight, scalarConstantFiftyEight]
    ring_nf
  have hP : 0 ≤ FiftyEightPosCap * ((57 + X ^ 2) * (1 + X)) -
      (-X ^ 2 + 114 * X + 57) := by
    rw [hid]
    exact add_nonneg (add_nonneg hprod hlin) hconst
  linarith

/-- Cauchy reduction for the forty-three-entry scalar envelope. -/
lemma normalized_fiftyeight_le_fortyThreePosCap_of_sq_sum_le {X Y : ℝ}
    (hX : 0 ≤ X) (hXY : X ^ 2 ≤ 57 * Y) :
    2 / (1 + Y) - 1 / (1 + X) ≤ FiftyEightPosCap := by
  have hY : 0 ≤ Y := by nlinarith [sq_nonneg X]
  have hYden : 0 < 1 + Y := by linarith
  have hXsqden : 0 < 57 + X ^ 2 := by positivity
  have hcompare : 2 / (1 + Y) ≤ 114 / (57 + X ^ 2) := by
    apply (div_le_div_iff₀ hYden hXsqden).2
    nlinarith
  exact (sub_le_sub_right hcompare (1 / (1 + X))).trans
    (normalized_fiftyeight_le_fortyThreePosCap hX)

/-- FiftyEight-entry exponent-two absolute-coefficient cap. -/
lemma sum_abs_menuCoeff_two_le_fortyThreeCap {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 58) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) :
    (∑ a ∈ t, |SafeAgents.Rough.menuCoeff t 2 q a|) ≤ FiftyEightCap := by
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
    (A := A) (t := t) 58 (by norm_num) ht hcard hp hpsum
    (c := FiftyEightPosCap)
    (fun hX hXY => normalized_fiftyeight_le_fortyThreePosCap_of_sq_sum_le hX hXY)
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
        2 * FiftyEightPosCap - 1 := hbound
    _ = FiftyEightCap := by norm_num [FiftyEightPosCap, FiftyEightCap]

/-- The forty-three-entry cap packaged as a finite menu-mean bound. -/
lemma menuMeanBound_fin_fiftyeight_two_fortyThreeCap :
    MenuMeanBound (Fin 58) 58 2 FiftyEightCap := by
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_two_le_fortyThreeCap ht hcard hq

/-- The forty-three-entry cap uniformly over all action types. -/
lemma universalMenuBound_fiftyeight_two_fortyThreeCap :
    UniversalMenuBound 58 2 FiftyEightCap := by
  classical
  intro Ar
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_two_le_fortyThreeCap ht hcard hq

/-- Upper bound for the sharp forty-three-entry exponent-two constant. -/
lemma sharpMenuConstant_fiftyeight_two_le_fortyThreeCap :
    sharpMenuConstant 58 2 ≤ FiftyEightCap :=
  sharpMenuConstant_le_of_bound (by norm_num) universalMenuBound_fiftyeight_two_fortyThreeCap


/-! ## A matching symmetric forty-three-entry witness -/

/-- Expansion of a finite sum over `Fin 58`. -/
lemma sum_univ_fiftyeight {M : Type} [AddCommMonoid M] (f : Fin 58 → M) :
    ∑ i, f i = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 + f 11 + f 12 + f 13 + f 14 + f 15 + f 16 + f 17 + f 18 + f 19 + f 20 + f 21 + f 22 + f 23 + f 24 + f 25 + f 26 + f 27 + f 28 + f 29 + f 30 + f 31 + f 32 + f 33 + f 34 + f 35 + f 36 + f 37 + f 38 + f 39 + f 40 + f 41 + f 42 + f 43 + f 44 + f 45 + f 46 + f 47 + f 48 + f 49 + f 50 + f 51 + f 52 + f 53 + f 54 + f 55 + f 56 + f 57 := by
  rw [Fin.sum_univ_castSucc,
    SafeAgents.Rough.Cap4.FiftySevenTwoMerge.sum_univ_fiftyseven
      (fun i : Fin 57 => f i.castSucc)]
  rfl

/-- The symmetric forty-three-entry menu `(1, r, ..., r)`. -/
noncomputable def FiftyEightQOfTwo (r : ℝ) : Fin 58 → ℝ :=
  fun i => if i = 0 then 1 else r

lemma FiftyEightQOfTwo_pos {r : ℝ} (hr : 0 < r) : ∀ i, 0 < FiftyEightQOfTwo r i := by
  intro i
  fin_cases i <;> norm_num [FiftyEightQOfTwo, hr]

noncomputable def symDenFiftyEight (r : ℝ) : ℝ := (r ^ 2 + 57) * (r + 57)
noncomputable def symZeroFiftyEight (r : ℝ) : ℝ :=
  (r ^ 3 + 114 * r ^ 2 - 57 * r) / symDenFiftyEight r
noncomputable def symOtherFiftyEight (r : ℝ) : ℝ :=
  (-r ^ 2 + 2 * r + 57) / symDenFiftyEight r
noncomputable def symValueFiftyEight (r : ℝ) : ℝ :=
  (r ^ 3 + 171 * r ^ 2 - 171 * r - 3249) / symDenFiftyEight r

lemma symDenFiftyEight_pos {r : ℝ} (hr : 0 < r) : 0 < symDenFiftyEight r := by
  unfold symDenFiftyEight
  positivity

set_option maxHeartbeats 32000000 in
/-- Exact formula for the exponent-two coefficients of the symmetric menu. -/
lemma menuCoeff_FiftyEightQOfTwo_apply {r : ℝ} (hr : 0 < r) (a : Fin 58) :
    menuCoeff (Finset.univ : Finset (Fin 58)) 2 (FiftyEightQOfTwo r) a =
      if a = 0 then symZeroFiftyEight r else symOtherFiftyEight r := by
  fin_cases a <;>
    norm_num [FiftyEightQOfTwo, symZeroFiftyEight, symOtherFiftyEight,
      symDenFiftyEight, menuCoeff, menuDenWeight, menuNumWeight,
      sum_univ_fiftyeight, Real.rpow_neg, Real.rpow_neg_one,
      Real.rpow_natCast] <;>
    field_simp [hr.ne'] <;> ring

/-- In the one-positive/57-negative sign regime, the absolute sum is
`symValueFiftyEight`. -/
lemma coeffSum_FiftyEightQOfTwo_of_nine_le {r : ℝ} (hr : 9 ≤ r) :
    (∑ a : Fin 58, |menuCoeff (Finset.univ : Finset (Fin 58)) 2
      (FiftyEightQOfTwo r) a|) = symValueFiftyEight r := by
  have hr0 : 0 < r := by linarith
  have hD := symDenFiftyEight_pos hr0
  have hzeroNum : 0 ≤ r ^ 3 + 114 * r ^ 2 - 57 * r := by
    have hfac : 0 ≤ r * (r ^ 2 + 114 * r - 57) := by
      apply mul_nonneg hr0.le
      nlinarith [sq_nonneg r, hr]
    nlinarith [hfac]
  have hotherNum : -r ^ 2 + 2 * r + 57 ≤ 0 := by
    have hnon : 0 ≤ (r - 8) * (r + 6) :=
      mul_nonneg (by linarith) (by linarith)
    nlinarith [hnon]
  have hzero : 0 ≤ symZeroFiftyEight r := div_nonneg hzeroNum hD.le
  have hother : symOtherFiftyEight r ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg hotherNum hD.le
  have h0abs : |menuCoeff (Finset.univ : Finset (Fin 58)) 2
      (FiftyEightQOfTwo r) 0| = symZeroFiftyEight r := by
    rw [menuCoeff_FiftyEightQOfTwo_apply hr0 0]
    simp [abs_of_nonneg hzero]
  have hotherAbs : ∀ a ∈ (Finset.univ.erase (0 : Fin 58)),
      |menuCoeff (Finset.univ : Finset (Fin 58)) 2 (FiftyEightQOfTwo r) a| =
        -symOtherFiftyEight r := by
    intro a ha
    have ha0 : a ≠ 0 := (Finset.mem_erase.mp ha).1
    rw [menuCoeff_FiftyEightQOfTwo_apply hr0 a]
    simp [ha0, abs_of_nonpos hother]
  have hsplit : (∑ a : Fin 58, |menuCoeff (Finset.univ : Finset (Fin 58)) 2
      (FiftyEightQOfTwo r) a|) =
      |menuCoeff (Finset.univ : Finset (Fin 58)) 2 (FiftyEightQOfTwo r) 0| +
        ∑ a ∈ (Finset.univ.erase (0 : Fin 58)),
          |menuCoeff (Finset.univ : Finset (Fin 58)) 2 (FiftyEightQOfTwo r) a| := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin 58))]
  rw [hsplit, h0abs, Finset.sum_congr rfl hotherAbs, Finset.sum_const]
  simp only [nsmul_eq_mul]
  have hcard : ((Finset.univ.erase (0 : Fin 58)).card : ℝ) = 57 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _)]
    norm_num
  rw [hcard]
  unfold symValueFiftyEight symZeroFiftyEight symOtherFiftyEight
  field_simp [hD.ne']
  ring

/-- Every point in the symmetric sign regime lower-bounds every sharp
constant with budget at least 58. -/
theorem FiftyEightQOfTwo_le_sharpMenuConstant {K : ℕ} (hK : 58 ≤ K)
    {r : ℝ} (hr : 9 ≤ r) :
    symValueFiftyEight r ≤ sharpMenuConstant K 2 := by
  apply le_sharpMenuConstant_of_lowerBound (by norm_num : (1 : ℝ) ≤ 2)
  intro d hd
  have h42 : MenuMeanBound (Fin 58) 58 2 d :=
    SafeAgents.Rough.MenuNormalize.menuMeanBound_of_embedding (Fin.castLEEmb hK)
      (SafeAgents.Rough.MenuNormalize.menuMeanBound_mono_budget hK (hd (Fin K)))
  have hle := SafeAgents.Rough.Cap3.Bridge.coeffSum_le_of_menuMeanBound
    (t := (Finset.univ : Finset (Fin 58))) (by exact ⟨0, by simp⟩) (by simp)
    (q := FiftyEightQOfTwo r) (fun a _ => FiftyEightQOfTwo_pos (by linarith) a) h42
  rwa [coeffSum_FiftyEightQOfTwo_of_nine_le hr] at hle

/-- The rational symmetric ratio `57 / scalarCenterFiftyEight`. -/
noncomputable def witnessRFiftyEight : ℝ := (95000000000000000000000000000000000000000000000000000000 / 3179374629654302025872488026415800884517829112264888761)

/-- Exact absolute-coefficient-sum value at `witnessRFiftyEight`. -/
noncomputable def witnessValueFiftyEight : ℝ := (15222701331456759926184333635699981693450867332556784525935767187965988647957177235504487329064020498649901953682231400037272343138463321200774297975926050762972504271 / 7346481366502078716400267379420697340362490139360150026443154396425795107644669248311113504460629905758974592687768599962727656861536678799225702024073949237027495729)

lemma witnessRFiftyEight_eq_41_div_scalarCenterFiftyEight :
    witnessRFiftyEight = 57 / scalarCenterFiftyEight := by
  norm_num [witnessRFiftyEight, scalarCenterFiftyEight]

lemma witnessRFiftyEight_nine_le : 9 ≤ witnessRFiftyEight := by
  norm_num [witnessRFiftyEight]

lemma symValueFiftyEight_witnessRFiftyEight :
    symValueFiftyEight witnessRFiftyEight = witnessValueFiftyEight := by
  norm_num [symValueFiftyEight, symDenFiftyEight, witnessRFiftyEight,
    witnessValueFiftyEight]

lemma coeffSum_witnessRFiftyEight :
    (∑ a : Fin 58, |menuCoeff (Finset.univ : Finset (Fin 58)) 2
      (FiftyEightQOfTwo witnessRFiftyEight) a|) = witnessValueFiftyEight := by
  rw [coeffSum_FiftyEightQOfTwo_of_nine_le witnessRFiftyEight_nine_le]
  exact symValueFiftyEight_witnessRFiftyEight

theorem witnessValueFiftyEight_le_sharpMenuConstant {K : ℕ} (hK : 58 ≤ K) :
    witnessValueFiftyEight ≤ sharpMenuConstant K 2 := by
  have h := FiftyEightQOfTwo_le_sharpMenuConstant hK
    (r := witnessRFiftyEight) witnessRFiftyEight_nine_le
  rwa [symValueFiftyEight_witnessRFiftyEight] at h

/-- Near-optimal exact rational bracket for the forty-three-entry sharp constant. -/
theorem sharpMenuConstant_fiftyeight_two_bracket :
    witnessValueFiftyEight ≤ sharpMenuConstant 58 2 ∧
      sharpMenuConstant 58 2 ≤ FiftyEightCap :=
  ⟨witnessValueFiftyEight_le_sharpMenuConstant (by norm_num),
    sharpMenuConstant_fiftyeight_two_le_fortyThreeCap⟩

lemma fiftyeight_two_bracket_width_lt_1e50 :
    0 < FiftyEightCap - witnessValueFiftyEight ∧
      FiftyEightCap - witnessValueFiftyEight < 1 / 10 ^ 50 := by
  constructor <;> norm_num [FiftyEightCap, witnessValueFiftyEight]

end SafeAgents.Rough.Cap4.FiftyEightTwoMerge
