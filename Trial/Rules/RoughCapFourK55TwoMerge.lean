import Trial.Rules.RoughCapFourK54TwoMerge

/-!
# Fifty-five-entry exponent-two cap by merging negative coefficients

For at most fifty-five entries there are at most fifty-four negative coefficients.
Cauchy--Schwarz and the general normalized merge reduce the absolute
coefficient sum to `108 / (54 + X²) - 1 / (1 + X)`.  The exact
square-plus-nonnegative-linear certificate below bounds this scalar envelope.
A rational symmetric witness gives a sharp-constant bracket of width below
`10⁻⁵⁰`.

The maximizing critical point satisfies
`X⁴ - 216X³ - 324X² - 216X + 2916 = 0`.  The rational center used below is a
55-decimal truncation of its relevant positive root; all subsequent constants
are exact rational numbers, and the certificate itself needs no numerical
approximation.
-/

namespace SafeAgents.Rough.Cap4.FiftyFiveTwoMerge

open scoped Real
open Finset Set
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.FiniteMenuCap
open SafeAgents.Rough.Cap3.SharpBudget
open SafeAgents.Rough.Cap3.Bridge

variable {A : Type} [DecidableEq A]

/-! ## Exponent-two upper bound for `K = 55` -/

/-- Positive scalar cap for the forty-three-entry envelope. -/
noncomputable def FiftyFivePosCap : ℝ := (15299323298035643926229687746651477213062776277447876039 / 10000000000000000000000000000000000000000000000000000000)

/-- Absolute-coefficient cap for fiftyfive entries at exponent two. -/
noncomputable def FiftyFiveCap : ℝ := (10299323298035643926229687746651477213062776277447876039 / 5000000000000000000000000000000000000000000000000000000)

/-- Center of the square in the exact scalar certificate. -/
noncomputable def scalarCenterFiftyFive : ℝ := (9321090399047519846512785068432090525362748101230007487 / 5000000000000000000000000000000000000000000000000000000)

/-- Linear factor multiplying the square in the scalar certificate. -/
noncomputable def scalarSquareLinearFiftyFive : ℝ := (205854683750333187471008556536942876383530857994510837317773109721937794166079477496872829379449652680217903993 / 25000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)

/-- Remaining nonnegative linear coefficient in the scalar certificate. -/
noncomputable def scalarLinearCoeffFiftyFive : ℝ := (735451919326894961726355571336646795927333175945301121077726549375159830280256382661221665961982406008511586773 / 250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)

/-- Remaining positive constant in the scalar certificate. -/
noncomputable def scalarConstantFiftyFive : ℝ := (2622551161282842332318505738649892665930464233289285406282703900121167286245429100379816468795316492283430282892172176207989936875818314908601265164122027080986610183 / 625000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)

/-- Exact square-plus-nonnegative-linear certificate for the `n = 54` scalar
envelope.  Every coefficient on the right is nonnegative on `X ≥ 0`. -/
lemma normalized_fiftyfive_le_fortyThreePosCap {X : ℝ} (hX : 0 ≤ X) :
    108 / (54 + X ^ 2) - 1 / (1 + X) ≤ FiftyFivePosCap := by
  have hXden : 0 < 1 + X := by linarith
  have hXsqden : 0 < 54 + X ^ 2 := by positivity
  have hden : 0 < (54 + X ^ 2) * (1 + X) := mul_pos hXsqden hXden
  have hg : 108 / (54 + X ^ 2) - 1 / (1 + X) =
      (-X ^ 2 + 108 * X + 54) / ((54 + X ^ 2) * (1 + X)) := by
    field_simp [hXden.ne', hXsqden.ne']
    ring
  rw [hg, div_le_iff₀ hden]
  have hfac : 0 ≤ FiftyFivePosCap * X + scalarSquareLinearFiftyFive := by
    have hmul : 0 ≤ FiftyFivePosCap * X :=
      mul_nonneg (by norm_num [FiftyFivePosCap]) hX
    have hq : 0 ≤ scalarSquareLinearFiftyFive := by
      norm_num [scalarSquareLinearFiftyFive]
    linarith
  have hprod : 0 ≤ (FiftyFivePosCap * X + scalarSquareLinearFiftyFive) *
      (X - scalarCenterFiftyFive) ^ 2 := mul_nonneg hfac (sq_nonneg _)
  have hlin : 0 ≤ scalarLinearCoeffFiftyFive * X :=
    mul_nonneg (by norm_num [scalarLinearCoeffFiftyFive]) hX
  have hconst : 0 ≤ scalarConstantFiftyFive := by
    norm_num [scalarConstantFiftyFive]
  have hid : FiftyFivePosCap * ((54 + X ^ 2) * (1 + X)) -
      (-X ^ 2 + 108 * X + 54) =
      (FiftyFivePosCap * X + scalarSquareLinearFiftyFive) *
          (X - scalarCenterFiftyFive) ^ 2 +
        scalarLinearCoeffFiftyFive * X + scalarConstantFiftyFive := by
    simp only [FiftyFivePosCap, scalarSquareLinearFiftyFive, scalarCenterFiftyFive,
      scalarLinearCoeffFiftyFive, scalarConstantFiftyFive]
    ring_nf
  have hP : 0 ≤ FiftyFivePosCap * ((54 + X ^ 2) * (1 + X)) -
      (-X ^ 2 + 108 * X + 54) := by
    rw [hid]
    exact add_nonneg (add_nonneg hprod hlin) hconst
  linarith

/-- Cauchy reduction for the forty-three-entry scalar envelope. -/
lemma normalized_fiftyfive_le_fortyThreePosCap_of_sq_sum_le {X Y : ℝ}
    (hX : 0 ≤ X) (hXY : X ^ 2 ≤ 54 * Y) :
    2 / (1 + Y) - 1 / (1 + X) ≤ FiftyFivePosCap := by
  have hY : 0 ≤ Y := by nlinarith [sq_nonneg X]
  have hYden : 0 < 1 + Y := by linarith
  have hXsqden : 0 < 54 + X ^ 2 := by positivity
  have hcompare : 2 / (1 + Y) ≤ 108 / (54 + X ^ 2) := by
    apply (div_le_div_iff₀ hYden hXsqden).2
    nlinarith
  exact (sub_le_sub_right hcompare (1 / (1 + X))).trans
    (normalized_fiftyfive_le_fortyThreePosCap hX)

/-- FiftyFive-entry exponent-two absolute-coefficient cap. -/
lemma sum_abs_menuCoeff_two_le_fortyThreeCap {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 55) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) :
    (∑ a ∈ t, |SafeAgents.Rough.menuCoeff t 2 q a|) ≤ FiftyFiveCap := by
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
    (A := A) (t := t) 55 (by norm_num) ht hcard hp hpsum
    (c := FiftyFivePosCap)
    (fun hX hXY => normalized_fiftyfive_le_fortyThreePosCap_of_sq_sum_le hX hXY)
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
        2 * FiftyFivePosCap - 1 := hbound
    _ = FiftyFiveCap := by norm_num [FiftyFivePosCap, FiftyFiveCap]

/-- The forty-three-entry cap packaged as a finite menu-mean bound. -/
lemma menuMeanBound_fin_fiftyfive_two_fortyThreeCap :
    MenuMeanBound (Fin 55) 55 2 FiftyFiveCap := by
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_two_le_fortyThreeCap ht hcard hq

/-- The forty-three-entry cap uniformly over all action types. -/
lemma universalMenuBound_fiftyfive_two_fortyThreeCap :
    UniversalMenuBound 55 2 FiftyFiveCap := by
  classical
  intro Ar
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_two_le_fortyThreeCap ht hcard hq

/-- Upper bound for the sharp forty-three-entry exponent-two constant. -/
lemma sharpMenuConstant_fiftyfive_two_le_fortyThreeCap :
    sharpMenuConstant 55 2 ≤ FiftyFiveCap :=
  sharpMenuConstant_le_of_bound (by norm_num) universalMenuBound_fiftyfive_two_fortyThreeCap


/-! ## A matching symmetric forty-three-entry witness -/

/-- Expansion of a finite sum over `Fin 55`. -/
lemma sum_univ_fiftyfive {M : Type} [AddCommMonoid M] (f : Fin 55 → M) :
    ∑ i, f i = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 + f 11 + f 12 + f 13 + f 14 + f 15 + f 16 + f 17 + f 18 + f 19 + f 20 + f 21 + f 22 + f 23 + f 24 + f 25 + f 26 + f 27 + f 28 + f 29 + f 30 + f 31 + f 32 + f 33 + f 34 + f 35 + f 36 + f 37 + f 38 + f 39 + f 40 + f 41 + f 42 + f 43 + f 44 + f 45 + f 46 + f 47 + f 48 + f 49 + f 50 + f 51 + f 52 + f 53 + f 54 := by
  rw [Fin.sum_univ_castSucc,
    SafeAgents.Rough.Cap4.FiftyFourTwoMerge.sum_univ_fiftyfour
      (fun i : Fin 54 => f i.castSucc)]
  rfl

/-- The symmetric forty-three-entry menu `(1, r, ..., r)`. -/
noncomputable def FiftyFiveQOfTwo (r : ℝ) : Fin 55 → ℝ :=
  fun i => if i = 0 then 1 else r

lemma FiftyFiveQOfTwo_pos {r : ℝ} (hr : 0 < r) : ∀ i, 0 < FiftyFiveQOfTwo r i := by
  intro i
  fin_cases i <;> norm_num [FiftyFiveQOfTwo, hr]

noncomputable def symDenFiftyFive (r : ℝ) : ℝ := (r ^ 2 + 54) * (r + 54)
noncomputable def symZeroFiftyFive (r : ℝ) : ℝ :=
  (r ^ 3 + 108 * r ^ 2 - 54 * r) / symDenFiftyFive r
noncomputable def symOtherFiftyFive (r : ℝ) : ℝ :=
  (-r ^ 2 + 2 * r + 54) / symDenFiftyFive r
noncomputable def symValueFiftyFive (r : ℝ) : ℝ :=
  (r ^ 3 + 162 * r ^ 2 - 162 * r - 2916) / symDenFiftyFive r

lemma symDenFiftyFive_pos {r : ℝ} (hr : 0 < r) : 0 < symDenFiftyFive r := by
  unfold symDenFiftyFive
  positivity

set_option maxHeartbeats 32000000 in
/-- Exact formula for the exponent-two coefficients of the symmetric menu. -/
lemma menuCoeff_FiftyFiveQOfTwo_apply {r : ℝ} (hr : 0 < r) (a : Fin 55) :
    menuCoeff (Finset.univ : Finset (Fin 55)) 2 (FiftyFiveQOfTwo r) a =
      if a = 0 then symZeroFiftyFive r else symOtherFiftyFive r := by
  fin_cases a <;>
    norm_num [FiftyFiveQOfTwo, symZeroFiftyFive, symOtherFiftyFive,
      symDenFiftyFive, menuCoeff, menuDenWeight, menuNumWeight,
      sum_univ_fiftyfive, Real.rpow_neg, Real.rpow_neg_one,
      Real.rpow_natCast] <;>
    field_simp [hr.ne'] <;> ring

/-- In the one-positive/54-negative sign regime, the absolute sum is
`symValueFiftyFive`. -/
lemma coeffSum_FiftyFiveQOfTwo_of_nine_le {r : ℝ} (hr : 9 ≤ r) :
    (∑ a : Fin 55, |menuCoeff (Finset.univ : Finset (Fin 55)) 2
      (FiftyFiveQOfTwo r) a|) = symValueFiftyFive r := by
  have hr0 : 0 < r := by linarith
  have hD := symDenFiftyFive_pos hr0
  have hzeroNum : 0 ≤ r ^ 3 + 108 * r ^ 2 - 54 * r := by
    have hfac : 0 ≤ r * (r ^ 2 + 108 * r - 54) := by
      apply mul_nonneg hr0.le
      nlinarith [sq_nonneg r, hr]
    nlinarith [hfac]
  have hotherNum : -r ^ 2 + 2 * r + 54 ≤ 0 := by
    have hnon : 0 ≤ (r - 8) * (r + 6) :=
      mul_nonneg (by linarith) (by linarith)
    nlinarith [hnon]
  have hzero : 0 ≤ symZeroFiftyFive r := div_nonneg hzeroNum hD.le
  have hother : symOtherFiftyFive r ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg hotherNum hD.le
  have h0abs : |menuCoeff (Finset.univ : Finset (Fin 55)) 2
      (FiftyFiveQOfTwo r) 0| = symZeroFiftyFive r := by
    rw [menuCoeff_FiftyFiveQOfTwo_apply hr0 0]
    simp [abs_of_nonneg hzero]
  have hotherAbs : ∀ a ∈ (Finset.univ.erase (0 : Fin 55)),
      |menuCoeff (Finset.univ : Finset (Fin 55)) 2 (FiftyFiveQOfTwo r) a| =
        -symOtherFiftyFive r := by
    intro a ha
    have ha0 : a ≠ 0 := (Finset.mem_erase.mp ha).1
    rw [menuCoeff_FiftyFiveQOfTwo_apply hr0 a]
    simp [ha0, abs_of_nonpos hother]
  have hsplit : (∑ a : Fin 55, |menuCoeff (Finset.univ : Finset (Fin 55)) 2
      (FiftyFiveQOfTwo r) a|) =
      |menuCoeff (Finset.univ : Finset (Fin 55)) 2 (FiftyFiveQOfTwo r) 0| +
        ∑ a ∈ (Finset.univ.erase (0 : Fin 55)),
          |menuCoeff (Finset.univ : Finset (Fin 55)) 2 (FiftyFiveQOfTwo r) a| := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin 55))]
  rw [hsplit, h0abs, Finset.sum_congr rfl hotherAbs, Finset.sum_const]
  simp only [nsmul_eq_mul]
  have hcard : ((Finset.univ.erase (0 : Fin 55)).card : ℝ) = 54 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _)]
    norm_num
  rw [hcard]
  unfold symValueFiftyFive symZeroFiftyFive symOtherFiftyFive
  field_simp [hD.ne']
  ring

/-- Every point in the symmetric sign regime lower-bounds every sharp
constant with budget at least 55. -/
theorem FiftyFiveQOfTwo_le_sharpMenuConstant {K : ℕ} (hK : 55 ≤ K)
    {r : ℝ} (hr : 9 ≤ r) :
    symValueFiftyFive r ≤ sharpMenuConstant K 2 := by
  apply le_sharpMenuConstant_of_lowerBound (by norm_num : (1 : ℝ) ≤ 2)
  intro d hd
  have h42 : MenuMeanBound (Fin 55) 55 2 d :=
    SafeAgents.Rough.MenuNormalize.menuMeanBound_of_embedding (Fin.castLEEmb hK)
      (SafeAgents.Rough.MenuNormalize.menuMeanBound_mono_budget hK (hd (Fin K)))
  have hle := SafeAgents.Rough.Cap3.Bridge.coeffSum_le_of_menuMeanBound
    (t := (Finset.univ : Finset (Fin 55))) (by exact ⟨0, by simp⟩) (by simp)
    (q := FiftyFiveQOfTwo r) (fun a _ => FiftyFiveQOfTwo_pos (by linarith) a) h42
  rwa [coeffSum_FiftyFiveQOfTwo_of_nine_le hr] at hle

/-- The rational symmetric ratio `54 / scalarCenterFiftyFive`. -/
noncomputable def witnessRFiftyFive : ℝ := (270000000000000000000000000000000000000000000000000000000 / 9321090399047519846512785068432090525362748101230007487)

/-- Exact absolute-coefficient-sum value at `witnessRFiftyFive`. -/
noncomputable def witnessValueFiftyFive : ℝ := (42387333477454641755227940903675212894283751878081643120144284889013805798477785619792484549958954083054467687026503957662796977918263463245462083839396469306704949697 / 20577727415129806888229230393857691616573646988859252276791621044982767899423597894421820478948016238764771761283496042337203022081736536754537916160603530693295050303)

lemma witnessRFiftyFive_eq_41_div_scalarCenterFiftyFive :
    witnessRFiftyFive = 54 / scalarCenterFiftyFive := by
  norm_num [witnessRFiftyFive, scalarCenterFiftyFive]

lemma witnessRFiftyFive_nine_le : 9 ≤ witnessRFiftyFive := by
  norm_num [witnessRFiftyFive]

lemma symValueFiftyFive_witnessRFiftyFive :
    symValueFiftyFive witnessRFiftyFive = witnessValueFiftyFive := by
  norm_num [symValueFiftyFive, symDenFiftyFive, witnessRFiftyFive,
    witnessValueFiftyFive]

lemma coeffSum_witnessRFiftyFive :
    (∑ a : Fin 55, |menuCoeff (Finset.univ : Finset (Fin 55)) 2
      (FiftyFiveQOfTwo witnessRFiftyFive) a|) = witnessValueFiftyFive := by
  rw [coeffSum_FiftyFiveQOfTwo_of_nine_le witnessRFiftyFive_nine_le]
  exact symValueFiftyFive_witnessRFiftyFive

theorem witnessValueFiftyFive_le_sharpMenuConstant {K : ℕ} (hK : 55 ≤ K) :
    witnessValueFiftyFive ≤ sharpMenuConstant K 2 := by
  have h := FiftyFiveQOfTwo_le_sharpMenuConstant hK
    (r := witnessRFiftyFive) witnessRFiftyFive_nine_le
  rwa [symValueFiftyFive_witnessRFiftyFive] at h

/-- Near-optimal exact rational bracket for the forty-three-entry sharp constant. -/
theorem sharpMenuConstant_fiftyfive_two_bracket :
    witnessValueFiftyFive ≤ sharpMenuConstant 55 2 ∧
      sharpMenuConstant 55 2 ≤ FiftyFiveCap :=
  ⟨witnessValueFiftyFive_le_sharpMenuConstant (by norm_num),
    sharpMenuConstant_fiftyfive_two_le_fortyThreeCap⟩

lemma fiftyfive_two_bracket_width_lt_1e50 :
    0 < FiftyFiveCap - witnessValueFiftyFive ∧
      FiftyFiveCap - witnessValueFiftyFive < 1 / 10 ^ 50 := by
  constructor <;> norm_num [FiftyFiveCap, witnessValueFiftyFive]

end SafeAgents.Rough.Cap4.FiftyFiveTwoMerge
