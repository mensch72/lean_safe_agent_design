import Trial.Rules.RoughCapFourK58TwoMerge

/-!
# Fifty-nine-entry exponent-two cap by merging negative coefficients

For at most fifty-nine entries there are at most fifty-eight negative coefficients.
Cauchy--Schwarz and the general normalized merge reduce the absolute
coefficient sum to `116 / (58 + X²) - 1 / (1 + X)`.  The exact
square-plus-nonnegative-linear certificate below bounds this scalar envelope.
A rational symmetric witness gives a sharp-constant bracket of width below
`10⁻⁵⁰`.

The maximizing critical point satisfies
`X⁴ - 232X³ - 348X² - 232X + 3364 = 0`.  The rational center used below is a
55-decimal truncation of its relevant positive root; all subsequent constants
are exact rational numbers, and the certificate itself needs no numerical
approximation.
-/

namespace SafeAgents.Rough.Cap4.FiftyNineTwoMerge

open scoped Real
open Finset Set
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.FiniteMenuCap
open SafeAgents.Rough.Cap3.SharpBudget
open SafeAgents.Rough.Cap3.Bridge

variable {A : Type} [DecidableEq A]

/-! ## Exponent-two upper bound for `K = 59` -/

/-- Positive scalar cap for the fifty-nine-entry envelope. -/
noncomputable def FiftyNinePosCap : ℝ := (192251721166731118057736214974067939778972364405857201 / 125000000000000000000000000000000000000000000000000000)

/-- Absolute-coefficient cap for fifty-nine entries at exponent two. -/
noncomputable def FiftyNineCap : ℝ := (129751721166731118057736214974067939778972364405857201 / 62500000000000000000000000000000000000000000000000000)

/-- Center of the square in the exact scalar certificate. -/
noncomputable def scalarCenterFiftyNine : ℝ := (2402194245377316604165279609349074457183277501913861163 / 1250000000000000000000000000000000000000000000000000000)

/-- Linear factor multiplying the square in the scalar certificate. -/
noncomputable def scalarSquareLinearFiftyNine : ℝ := (660108303979812892622355840315373904309283944377271849574627379414703547984423428642407362442931166717784763 / 78125000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)

/-- Remaining nonnegative linear coefficient in the scalar certificate. -/
noncomputable def scalarLinearCoeffFiftyNine : ℝ := (267187526427588959095333460918566790330591907794586413258096430100218797643973314300024755292536817896578107 / 195312500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)

/-- Remaining positive constant in the scalar certificate. -/
noncomputable def scalarConstantFiftyNine : ℝ := (628769130028963356176600675134647680189326834992977452916546027819536187007159775022802858149023858154855395101037864766893786613995375468627362491481103472213853 / 122070312500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)

/-- Exact square-plus-nonnegative-linear certificate for the `n = 58` scalar
envelope.  Every coefficient on the right is nonnegative on `X ≥ 0`. -/
lemma normalized_fiftynine_le_fiftyNinePosCap {X : ℝ} (hX : 0 ≤ X) :
    116 / (58 + X ^ 2) - 1 / (1 + X) ≤ FiftyNinePosCap := by
  have hXden : 0 < 1 + X := by linarith
  have hXsqden : 0 < 58 + X ^ 2 := by positivity
  have hden : 0 < (58 + X ^ 2) * (1 + X) := mul_pos hXsqden hXden
  have hg : 116 / (58 + X ^ 2) - 1 / (1 + X) =
      (-X ^ 2 + 116 * X + 58) / ((58 + X ^ 2) * (1 + X)) := by
    field_simp [hXden.ne', hXsqden.ne']
    ring
  rw [hg, div_le_iff₀ hden]
  have hfac : 0 ≤ FiftyNinePosCap * X + scalarSquareLinearFiftyNine := by
    have hmul : 0 ≤ FiftyNinePosCap * X :=
      mul_nonneg (by norm_num [FiftyNinePosCap]) hX
    have hq : 0 ≤ scalarSquareLinearFiftyNine := by
      norm_num [scalarSquareLinearFiftyNine]
    linarith
  have hprod : 0 ≤ (FiftyNinePosCap * X + scalarSquareLinearFiftyNine) *
      (X - scalarCenterFiftyNine) ^ 2 := mul_nonneg hfac (sq_nonneg _)
  have hlin : 0 ≤ scalarLinearCoeffFiftyNine * X :=
    mul_nonneg (by norm_num [scalarLinearCoeffFiftyNine]) hX
  have hconst : 0 ≤ scalarConstantFiftyNine := by
    norm_num [scalarConstantFiftyNine]
  have hid : FiftyNinePosCap * ((58 + X ^ 2) * (1 + X)) -
      (-X ^ 2 + 116 * X + 58) =
      (FiftyNinePosCap * X + scalarSquareLinearFiftyNine) *
          (X - scalarCenterFiftyNine) ^ 2 +
        scalarLinearCoeffFiftyNine * X + scalarConstantFiftyNine := by
    simp only [FiftyNinePosCap, scalarSquareLinearFiftyNine, scalarCenterFiftyNine,
      scalarLinearCoeffFiftyNine, scalarConstantFiftyNine]
    ring_nf
  have hP : 0 ≤ FiftyNinePosCap * ((58 + X ^ 2) * (1 + X)) -
      (-X ^ 2 + 116 * X + 58) := by
    rw [hid]
    exact add_nonneg (add_nonneg hprod hlin) hconst
  linarith

/-- Cauchy reduction for the fifty-nine-entry scalar envelope. -/
lemma normalized_fiftynine_le_fiftyNinePosCap_of_sq_sum_le {X Y : ℝ}
    (hX : 0 ≤ X) (hXY : X ^ 2 ≤ 58 * Y) :
    2 / (1 + Y) - 1 / (1 + X) ≤ FiftyNinePosCap := by
  have hY : 0 ≤ Y := by nlinarith [sq_nonneg X]
  have hYden : 0 < 1 + Y := by linarith
  have hXsqden : 0 < 58 + X ^ 2 := by positivity
  have hcompare : 2 / (1 + Y) ≤ 116 / (58 + X ^ 2) := by
    apply (div_le_div_iff₀ hYden hXsqden).2
    nlinarith
  exact (sub_le_sub_right hcompare (1 / (1 + X))).trans
    (normalized_fiftynine_le_fiftyNinePosCap hX)

/-- FiftyNine-entry exponent-two absolute-coefficient cap. -/
lemma sum_abs_menuCoeff_two_le_fiftyNineCap {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 59) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) :
    (∑ a ∈ t, |SafeAgents.Rough.menuCoeff t 2 q a|) ≤ FiftyNineCap := by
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
    (A := A) (t := t) 59 (by norm_num) ht hcard hp hpsum
    (c := FiftyNinePosCap)
    (fun hX hXY => normalized_fiftynine_le_fiftyNinePosCap_of_sq_sum_le hX hXY)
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
        2 * FiftyNinePosCap - 1 := hbound
    _ = FiftyNineCap := by norm_num [FiftyNinePosCap, FiftyNineCap]

/-- The fifty-nine-entry cap packaged as a finite menu-mean bound. -/
lemma menuMeanBound_fin_fiftynine_two_fiftyNineCap :
    MenuMeanBound (Fin 59) 59 2 FiftyNineCap := by
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_two_le_fiftyNineCap ht hcard hq

/-- The fifty-nine-entry cap uniformly over all action types. -/
lemma universalMenuBound_fiftynine_two_fiftyNineCap :
    UniversalMenuBound 59 2 FiftyNineCap := by
  classical
  intro Ar
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_two_le_fiftyNineCap ht hcard hq

/-- Upper bound for the sharp fifty-nine-entry exponent-two constant. -/
lemma sharpMenuConstant_fiftynine_two_le_fiftyNineCap :
    sharpMenuConstant 59 2 ≤ FiftyNineCap :=
  sharpMenuConstant_le_of_bound (by norm_num) universalMenuBound_fiftynine_two_fiftyNineCap


/-! ## A matching symmetric fifty-nine-entry witness -/

/-- Expansion of a finite sum over `Fin 59`. -/
lemma sum_univ_fiftynine {M : Type} [AddCommMonoid M] (f : Fin 59 → M) :
    ∑ i, f i = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 + f 11 + f 12 + f 13 + f 14 + f 15 + f 16 + f 17 + f 18 + f 19 + f 20 + f 21 + f 22 + f 23 + f 24 + f 25 + f 26 + f 27 + f 28 + f 29 + f 30 + f 31 + f 32 + f 33 + f 34 + f 35 + f 36 + f 37 + f 38 + f 39 + f 40 + f 41 + f 42 + f 43 + f 44 + f 45 + f 46 + f 47 + f 48 + f 49 + f 50 + f 51 + f 52 + f 53 + f 54 + f 55 + f 56 + f 57 + f 58 := by
  rw [Fin.sum_univ_castSucc,
    SafeAgents.Rough.Cap4.FiftyEightTwoMerge.sum_univ_fiftyeight
      (fun i : Fin 58 => f i.castSucc)]
  rfl

/-- The symmetric fifty-nine-entry menu `(1, r, ..., r)`. -/
noncomputable def FiftyNineQOfTwo (r : ℝ) : Fin 59 → ℝ :=
  fun i => if i = 0 then 1 else r

lemma FiftyNineQOfTwo_pos {r : ℝ} (hr : 0 < r) : ∀ i, 0 < FiftyNineQOfTwo r i := by
  intro i
  fin_cases i <;> norm_num [FiftyNineQOfTwo, hr]

noncomputable def symDenFiftyNine (r : ℝ) : ℝ := (r ^ 2 + 58) * (r + 58)
noncomputable def symZeroFiftyNine (r : ℝ) : ℝ :=
  (r ^ 3 + 116 * r ^ 2 - 58 * r) / symDenFiftyNine r
noncomputable def symOtherFiftyNine (r : ℝ) : ℝ :=
  (-r ^ 2 + 2 * r + 58) / symDenFiftyNine r
noncomputable def symValueFiftyNine (r : ℝ) : ℝ :=
  (r ^ 3 + 174 * r ^ 2 - 174 * r - 3364) / symDenFiftyNine r

lemma symDenFiftyNine_pos {r : ℝ} (hr : 0 < r) : 0 < symDenFiftyNine r := by
  unfold symDenFiftyNine
  positivity

set_option maxHeartbeats 32000000 in
/-- Exact formula for the exponent-two coefficients of the symmetric menu. -/
lemma menuCoeff_FiftyNineQOfTwo_apply {r : ℝ} (hr : 0 < r) (a : Fin 59) :
    menuCoeff (Finset.univ : Finset (Fin 59)) 2 (FiftyNineQOfTwo r) a =
      if a = 0 then symZeroFiftyNine r else symOtherFiftyNine r := by
  fin_cases a <;>
    norm_num [FiftyNineQOfTwo, symZeroFiftyNine, symOtherFiftyNine,
      symDenFiftyNine, menuCoeff, menuDenWeight, menuNumWeight,
      sum_univ_fiftynine, Real.rpow_neg, Real.rpow_neg_one,
      Real.rpow_natCast] <;>
    field_simp [hr.ne'] <;> ring

/-- In the one-positive/58-negative sign regime, the absolute sum is
`symValueFiftyNine`. -/
lemma coeffSum_FiftyNineQOfTwo_of_nine_le {r : ℝ} (hr : 9 ≤ r) :
    (∑ a : Fin 59, |menuCoeff (Finset.univ : Finset (Fin 59)) 2
      (FiftyNineQOfTwo r) a|) = symValueFiftyNine r := by
  have hr0 : 0 < r := by linarith
  have hD := symDenFiftyNine_pos hr0
  have hzeroNum : 0 ≤ r ^ 3 + 116 * r ^ 2 - 58 * r := by
    have hfac : 0 ≤ r * (r ^ 2 + 116 * r - 58) := by
      apply mul_nonneg hr0.le
      nlinarith [sq_nonneg r, hr]
    nlinarith [hfac]
  have hotherNum : -r ^ 2 + 2 * r + 58 ≤ 0 := by
    have hnon : 0 ≤ (r - 8) * (r + 6) :=
      mul_nonneg (by linarith) (by linarith)
    nlinarith [hnon]
  have hzero : 0 ≤ symZeroFiftyNine r := div_nonneg hzeroNum hD.le
  have hother : symOtherFiftyNine r ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg hotherNum hD.le
  have h0abs : |menuCoeff (Finset.univ : Finset (Fin 59)) 2
      (FiftyNineQOfTwo r) 0| = symZeroFiftyNine r := by
    rw [menuCoeff_FiftyNineQOfTwo_apply hr0 0]
    simp [abs_of_nonneg hzero]
  have hotherAbs : ∀ a ∈ (Finset.univ.erase (0 : Fin 59)),
      |menuCoeff (Finset.univ : Finset (Fin 59)) 2 (FiftyNineQOfTwo r) a| =
        -symOtherFiftyNine r := by
    intro a ha
    have ha0 : a ≠ 0 := (Finset.mem_erase.mp ha).1
    rw [menuCoeff_FiftyNineQOfTwo_apply hr0 a]
    simp [ha0, abs_of_nonpos hother]
  have hsplit : (∑ a : Fin 59, |menuCoeff (Finset.univ : Finset (Fin 59)) 2
      (FiftyNineQOfTwo r) a|) =
      |menuCoeff (Finset.univ : Finset (Fin 59)) 2 (FiftyNineQOfTwo r) 0| +
        ∑ a ∈ (Finset.univ.erase (0 : Fin 59)),
          |menuCoeff (Finset.univ : Finset (Fin 59)) 2 (FiftyNineQOfTwo r) a| := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin 59))]
  rw [hsplit, h0abs, Finset.sum_congr rfl hotherAbs, Finset.sum_const]
  simp only [nsmul_eq_mul]
  have hcard : ((Finset.univ.erase (0 : Fin 59)).card : ℝ) = 58 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _)]
    norm_num
  rw [hcard]
  unfold symValueFiftyNine symZeroFiftyNine symOtherFiftyNine
  field_simp [hD.ne']
  ring

/-- Every point in the symmetric sign regime lower-bounds every sharp
constant with budget at least 59. -/
theorem FiftyNineQOfTwo_le_sharpMenuConstant {K : ℕ} (hK : 59 ≤ K)
    {r : ℝ} (hr : 9 ≤ r) :
    symValueFiftyNine r ≤ sharpMenuConstant K 2 := by
  apply le_sharpMenuConstant_of_lowerBound (by norm_num : (1 : ℝ) ≤ 2)
  intro d hd
  have h59 : MenuMeanBound (Fin 59) 59 2 d :=
    SafeAgents.Rough.MenuNormalize.menuMeanBound_of_embedding (Fin.castLEEmb hK)
      (SafeAgents.Rough.MenuNormalize.menuMeanBound_mono_budget hK (hd (Fin K)))
  have hle := SafeAgents.Rough.Cap3.Bridge.coeffSum_le_of_menuMeanBound
    (t := (Finset.univ : Finset (Fin 59))) (by exact ⟨0, by simp⟩) (by simp)
    (q := FiftyNineQOfTwo r) (fun a _ => FiftyNineQOfTwo_pos (by linarith) a) h59
  rwa [coeffSum_FiftyNineQOfTwo_of_nine_le hr] at hle

/-- The rational symmetric ratio `58 / scalarCenterFiftyNine`. -/
noncomputable def witnessRFiftyNine : ℝ := (72500000000000000000000000000000000000000000000000000000 / 2402194245377316604165279609349074457183277501913861163)

/-- Exact absolute-coefficient-sum value at `witnessRFiftyNine`. -/
noncomputable def witnessValueFiftyNine : ℝ := (730876344753376664876524723216107943033526674190473193424961953291171514037043251869568872358596325147610610244948239029509546120606757596234776429958198110907942253 / 352055226214590865195189327091513527665182089129820064290260974885156635484563657457423596730737850974290108332551760970490453879393242403765223570041801889092057747)

lemma witnessRFiftyNine_eq_58_div_scalarCenterFiftyNine :
    witnessRFiftyNine = 58 / scalarCenterFiftyNine := by
  norm_num [witnessRFiftyNine, scalarCenterFiftyNine]

lemma witnessRFiftyNine_nine_le : 9 ≤ witnessRFiftyNine := by
  norm_num [witnessRFiftyNine]

lemma symValueFiftyNine_witnessRFiftyNine :
    symValueFiftyNine witnessRFiftyNine = witnessValueFiftyNine := by
  norm_num [symValueFiftyNine, symDenFiftyNine, witnessRFiftyNine,
    witnessValueFiftyNine]

lemma coeffSum_witnessRFiftyNine :
    (∑ a : Fin 59, |menuCoeff (Finset.univ : Finset (Fin 59)) 2
      (FiftyNineQOfTwo witnessRFiftyNine) a|) = witnessValueFiftyNine := by
  rw [coeffSum_FiftyNineQOfTwo_of_nine_le witnessRFiftyNine_nine_le]
  exact symValueFiftyNine_witnessRFiftyNine

theorem witnessValueFiftyNine_le_sharpMenuConstant {K : ℕ} (hK : 59 ≤ K) :
    witnessValueFiftyNine ≤ sharpMenuConstant K 2 := by
  have h := FiftyNineQOfTwo_le_sharpMenuConstant hK
    (r := witnessRFiftyNine) witnessRFiftyNine_nine_le
  rwa [symValueFiftyNine_witnessRFiftyNine] at h

/-- Near-optimal exact rational bracket for the fifty-nine-entry sharp constant. -/
theorem sharpMenuConstant_fiftynine_two_bracket :
    witnessValueFiftyNine ≤ sharpMenuConstant 59 2 ∧
      sharpMenuConstant 59 2 ≤ FiftyNineCap :=
  ⟨witnessValueFiftyNine_le_sharpMenuConstant (by norm_num),
    sharpMenuConstant_fiftynine_two_le_fiftyNineCap⟩

lemma fiftynine_two_bracket_width_lt_1e50 :
    0 < FiftyNineCap - witnessValueFiftyNine ∧
      FiftyNineCap - witnessValueFiftyNine < 1 / 10 ^ 50 := by
  constructor <;> norm_num [FiftyNineCap, witnessValueFiftyNine]

end SafeAgents.Rough.Cap4.FiftyNineTwoMerge
