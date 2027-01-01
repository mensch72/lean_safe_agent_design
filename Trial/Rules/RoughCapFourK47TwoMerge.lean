import Trial.Rules.RoughCapFourK46TwoMerge

/-!
# Forty-seven-entry exponent-two cap by merging negative coefficients

For at most forty-seven entries there are at most forty-six negative coefficients.
Cauchy--Schwarz and the general normalized merge reduce the absolute
coefficient sum to `92 / (46 + X²) - 1 / (1 + X)`.  The exact
square-plus-nonnegative-linear certificate below bounds this scalar envelope.
A rational symmetric witness gives a sharp-constant bracket of width below
`10⁻⁵⁰`.

The maximizing critical point satisfies
`X⁴ - 184X³ - 276X² - 184X + 2116 = 0`.  The rational center used below is a
70-decimal truncation of its relevant positive root; all subsequent constants
are exact rational numbers, and the certificate itself needs no numerical
approximation.
-/

namespace SafeAgents.Rough.Cap4.FortySevenTwoMerge

open scoped Real
open Finset Set
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.FiniteMenuCap
open SafeAgents.Rough.Cap3.SharpBudget
open SafeAgents.Rough.Cap3.Bridge

variable {A : Type} [DecidableEq A]

/-! ## Exponent-two upper bound for `K = 47` -/

/-- Positive scalar cap for the forty-three-entry envelope. -/
noncomputable def FortySevenPosCap : ℝ := (15115305528112977007465614703215125575136692920616211167653771057916753 / 10000000000000000000000000000000000000000000000000000000000000000000000)

/-- Absolute-coefficient cap for fortyseven entries at exponent two. -/
noncomputable def FortySevenCap : ℝ := (10115305528112977007465614703215125575136692920616211167653771057916753 / 5000000000000000000000000000000000000000000000000000000000000000000000)

/-- Center of the square in the exact scalar certificate. -/
noncomputable def scalarCenterFortySeven : ℝ := (17400258870062712871983359713989651346765939269291965255976017081269457 / 10000000000000000000000000000000000000000000000000000000000000000000000)

/-- Linear factor multiplying the square in the scalar certificate. -/
noncomputable def scalarSquareLinearFortySeven : ℝ := (388586756729820671794161610497183564288750630851697098613289509612949198378770488107096806137119419554764340483753359217609688392011067513121 / 50000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)

/-- Remaining nonnegative linear coefficient in the scalar certificate. -/
noncomputable def scalarLinearCoeffFortySeven : ℝ := (1115325654904034374858926032856860523290871369398324910605256805451517104860549327285377799201353136127334598536142687804749254241516052135891 / 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)

/-- Remaining positive constant in the scalar certificate. -/
noncomputable def scalarConstantFortySeven : ℝ := (8004448843604335375925833990257243993221481239575509021466492662980514033533437716255368780498301199660058779778222410830403976574695329794397854618726675719898487635156426073953542586112201170774219995149406271 / 5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)

/-- Exact square-plus-nonnegative-linear certificate for the `n = 46` scalar
envelope.  Every coefficient on the right is nonnegative on `X ≥ 0`. -/
lemma normalized_fortyseven_le_fortyThreePosCap {X : ℝ} (hX : 0 ≤ X) :
    92 / (46 + X ^ 2) - 1 / (1 + X) ≤ FortySevenPosCap := by
  have hXden : 0 < 1 + X := by linarith
  have hXsqden : 0 < 46 + X ^ 2 := by positivity
  have hden : 0 < (46 + X ^ 2) * (1 + X) := mul_pos hXsqden hXden
  have hg : 92 / (46 + X ^ 2) - 1 / (1 + X) =
      (-X ^ 2 + 92 * X + 46) / ((46 + X ^ 2) * (1 + X)) := by
    field_simp [hXden.ne', hXsqden.ne']
    ring
  rw [hg, div_le_iff₀ hden]
  have hfac : 0 ≤ FortySevenPosCap * X + scalarSquareLinearFortySeven := by
    have hmul : 0 ≤ FortySevenPosCap * X :=
      mul_nonneg (by norm_num [FortySevenPosCap]) hX
    have hq : 0 ≤ scalarSquareLinearFortySeven := by
      norm_num [scalarSquareLinearFortySeven]
    linarith
  have hprod : 0 ≤ (FortySevenPosCap * X + scalarSquareLinearFortySeven) *
      (X - scalarCenterFortySeven) ^ 2 := mul_nonneg hfac (sq_nonneg _)
  have hlin : 0 ≤ scalarLinearCoeffFortySeven * X :=
    mul_nonneg (by norm_num [scalarLinearCoeffFortySeven]) hX
  have hconst : 0 ≤ scalarConstantFortySeven := by
    norm_num [scalarConstantFortySeven]
  have hid : FortySevenPosCap * ((46 + X ^ 2) * (1 + X)) -
      (-X ^ 2 + 92 * X + 46) =
      (FortySevenPosCap * X + scalarSquareLinearFortySeven) *
          (X - scalarCenterFortySeven) ^ 2 +
        scalarLinearCoeffFortySeven * X + scalarConstantFortySeven := by
    simp only [FortySevenPosCap, scalarSquareLinearFortySeven, scalarCenterFortySeven,
      scalarLinearCoeffFortySeven, scalarConstantFortySeven]
    ring_nf
  have hP : 0 ≤ FortySevenPosCap * ((46 + X ^ 2) * (1 + X)) -
      (-X ^ 2 + 92 * X + 46) := by
    rw [hid]
    exact add_nonneg (add_nonneg hprod hlin) hconst
  linarith

/-- Cauchy reduction for the forty-three-entry scalar envelope. -/
lemma normalized_fortyseven_le_fortyThreePosCap_of_sq_sum_le {X Y : ℝ}
    (hX : 0 ≤ X) (hXY : X ^ 2 ≤ 46 * Y) :
    2 / (1 + Y) - 1 / (1 + X) ≤ FortySevenPosCap := by
  have hY : 0 ≤ Y := by nlinarith [sq_nonneg X]
  have hYden : 0 < 1 + Y := by linarith
  have hXsqden : 0 < 46 + X ^ 2 := by positivity
  have hcompare : 2 / (1 + Y) ≤ 92 / (46 + X ^ 2) := by
    apply (div_le_div_iff₀ hYden hXsqden).2
    nlinarith
  exact (sub_le_sub_right hcompare (1 / (1 + X))).trans
    (normalized_fortyseven_le_fortyThreePosCap hX)

/-- FortySeven-entry exponent-two absolute-coefficient cap. -/
lemma sum_abs_menuCoeff_two_le_fortyThreeCap {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 47) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) :
    (∑ a ∈ t, |SafeAgents.Rough.menuCoeff t 2 q a|) ≤ FortySevenCap := by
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
    (A := A) (t := t) 47 (by norm_num) ht hcard hp hpsum
    (c := FortySevenPosCap)
    (fun hX hXY => normalized_fortyseven_le_fortyThreePosCap_of_sq_sum_le hX hXY)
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
        2 * FortySevenPosCap - 1 := hbound
    _ = FortySevenCap := by norm_num [FortySevenPosCap, FortySevenCap]

/-- The forty-three-entry cap packaged as a finite menu-mean bound. -/
lemma menuMeanBound_fin_fortyseven_two_fortyThreeCap :
    MenuMeanBound (Fin 47) 47 2 FortySevenCap := by
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_two_le_fortyThreeCap ht hcard hq

/-- The forty-three-entry cap uniformly over all action types. -/
lemma universalMenuBound_fortyseven_two_fortyThreeCap :
    UniversalMenuBound 47 2 FortySevenCap := by
  classical
  intro Ar
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_two_le_fortyThreeCap ht hcard hq

/-- Upper bound for the sharp forty-three-entry exponent-two constant. -/
lemma sharpMenuConstant_fortyseven_two_le_fortyThreeCap :
    sharpMenuConstant 47 2 ≤ FortySevenCap :=
  sharpMenuConstant_le_of_bound (by norm_num) universalMenuBound_fortyseven_two_fortyThreeCap


/-! ## A matching symmetric forty-three-entry witness -/

/-- Expansion of a finite sum over `Fin 47`. -/
lemma sum_univ_fortyseven {M : Type} [AddCommMonoid M] (f : Fin 47 → M) :
    ∑ i, f i = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 + f 11 + f 12 + f 13 + f 14 + f 15 + f 16 + f 17 + f 18 + f 19 + f 20 + f 21 + f 22 + f 23 + f 24 + f 25 + f 26 + f 27 + f 28 + f 29 + f 30 + f 31 + f 32 + f 33 + f 34 + f 35 + f 36 + f 37 + f 38 + f 39 + f 40 + f 41 + f 42 + f 43 + f 44 + f 45 + f 46 := by
  rw [Fin.sum_univ_castSucc,
    SafeAgents.Rough.Cap4.FortySixTwoMerge.sum_univ_fortysix
      (fun i : Fin 46 => f i.castSucc)]
  rfl

/-- The symmetric forty-three-entry menu `(1, r, ..., r)`. -/
noncomputable def FortySevenQOfTwo (r : ℝ) : Fin 47 → ℝ :=
  fun i => if i = 0 then 1 else r

lemma FortySevenQOfTwo_pos {r : ℝ} (hr : 0 < r) : ∀ i, 0 < FortySevenQOfTwo r i := by
  intro i
  fin_cases i <;> norm_num [FortySevenQOfTwo, hr]

noncomputable def symDenFortySeven (r : ℝ) : ℝ := (r ^ 2 + 46) * (r + 46)
noncomputable def symZeroFortySeven (r : ℝ) : ℝ :=
  (r ^ 3 + 92 * r ^ 2 - 46 * r) / symDenFortySeven r
noncomputable def symOtherFortySeven (r : ℝ) : ℝ :=
  (-r ^ 2 + 2 * r + 46) / symDenFortySeven r
noncomputable def symValueFortySeven (r : ℝ) : ℝ :=
  (r ^ 3 + 138 * r ^ 2 - 138 * r - 2116) / symDenFortySeven r

lemma symDenFortySeven_pos {r : ℝ} (hr : 0 < r) : 0 < symDenFortySeven r := by
  unfold symDenFortySeven
  positivity

set_option maxHeartbeats 8000000 in
/-- Exact formula for the exponent-two coefficients of the symmetric menu. -/
lemma menuCoeff_FortySevenQOfTwo_apply {r : ℝ} (hr : 0 < r) (a : Fin 47) :
    menuCoeff (Finset.univ : Finset (Fin 47)) 2 (FortySevenQOfTwo r) a =
      if a = 0 then symZeroFortySeven r else symOtherFortySeven r := by
  fin_cases a <;>
    norm_num [FortySevenQOfTwo, symZeroFortySeven, symOtherFortySeven,
      symDenFortySeven, menuCoeff, menuDenWeight, menuNumWeight,
      sum_univ_fortyseven, Real.rpow_neg, Real.rpow_neg_one,
      Real.rpow_natCast] <;>
    field_simp [hr.ne'] <;> ring

/-- In the one-positive/46-negative sign regime, the absolute sum is
`symValueFortySeven`. -/
lemma coeffSum_FortySevenQOfTwo_of_eight_le {r : ℝ} (hr : 8 ≤ r) :
    (∑ a : Fin 47, |menuCoeff (Finset.univ : Finset (Fin 47)) 2
      (FortySevenQOfTwo r) a|) = symValueFortySeven r := by
  have hr0 : 0 < r := by linarith
  have hD := symDenFortySeven_pos hr0
  have hzeroNum : 0 ≤ r ^ 3 + 92 * r ^ 2 - 46 * r := by
    have hfac : 0 ≤ r * (r ^ 2 + 92 * r - 46) := by
      apply mul_nonneg hr0.le
      nlinarith [sq_nonneg r, hr]
    nlinarith [hfac]
  have hotherNum : -r ^ 2 + 2 * r + 46 ≤ 0 := by
    have hnon : 0 ≤ (r - 8) * (r + 6) :=
      mul_nonneg (by linarith) (by linarith)
    nlinarith [hnon]
  have hzero : 0 ≤ symZeroFortySeven r := div_nonneg hzeroNum hD.le
  have hother : symOtherFortySeven r ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg hotherNum hD.le
  have h0abs : |menuCoeff (Finset.univ : Finset (Fin 47)) 2
      (FortySevenQOfTwo r) 0| = symZeroFortySeven r := by
    rw [menuCoeff_FortySevenQOfTwo_apply hr0 0]
    simp [abs_of_nonneg hzero]
  have hotherAbs : ∀ a ∈ (Finset.univ.erase (0 : Fin 47)),
      |menuCoeff (Finset.univ : Finset (Fin 47)) 2 (FortySevenQOfTwo r) a| =
        -symOtherFortySeven r := by
    intro a ha
    have ha0 : a ≠ 0 := (Finset.mem_erase.mp ha).1
    rw [menuCoeff_FortySevenQOfTwo_apply hr0 a]
    simp [ha0, abs_of_nonpos hother]
  have hsplit : (∑ a : Fin 47, |menuCoeff (Finset.univ : Finset (Fin 47)) 2
      (FortySevenQOfTwo r) a|) =
      |menuCoeff (Finset.univ : Finset (Fin 47)) 2 (FortySevenQOfTwo r) 0| +
        ∑ a ∈ (Finset.univ.erase (0 : Fin 47)),
          |menuCoeff (Finset.univ : Finset (Fin 47)) 2 (FortySevenQOfTwo r) a| := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin 47))]
  rw [hsplit, h0abs, Finset.sum_congr rfl hotherAbs, Finset.sum_const]
  simp only [nsmul_eq_mul]
  have hcard : ((Finset.univ.erase (0 : Fin 47)).card : ℝ) = 46 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _)]
    norm_num
  rw [hcard]
  unfold symValueFortySeven symZeroFortySeven symOtherFortySeven
  field_simp [hD.ne']
  ring

/-- Every point in the symmetric sign regime lower-bounds every sharp
constant with budget at least 47. -/
theorem FortySevenQOfTwo_le_sharpMenuConstant {K : ℕ} (hK : 47 ≤ K)
    {r : ℝ} (hr : 8 ≤ r) :
    symValueFortySeven r ≤ sharpMenuConstant K 2 := by
  apply le_sharpMenuConstant_of_lowerBound (by norm_num : (1 : ℝ) ≤ 2)
  intro d hd
  have h42 : MenuMeanBound (Fin 47) 47 2 d :=
    SafeAgents.Rough.MenuNormalize.menuMeanBound_of_embedding (Fin.castLEEmb hK)
      (SafeAgents.Rough.MenuNormalize.menuMeanBound_mono_budget hK (hd (Fin K)))
  have hle := SafeAgents.Rough.Cap3.Bridge.coeffSum_le_of_menuMeanBound
    (t := (Finset.univ : Finset (Fin 47))) (by exact ⟨0, by simp⟩) (by simp)
    (q := FortySevenQOfTwo r) (fun a _ => FortySevenQOfTwo_pos (by linarith) a) h42
  rwa [coeffSum_FortySevenQOfTwo_of_eight_le hr] at hle

/-- The rational symmetric ratio `46 / scalarCenterFortySeven`. -/
noncomputable def witnessRFortySeven : ℝ := (460000000000000000000000000000000000000000000000000000000000000000000000 / 17400258870062712871983359713989651346765939269291965255976017081269457)

/-- Exact absolute-coefficient-sum value at `witnessRFortySeven`. -/
noncomputable def witnessValueFortySeven : ℝ := (271772243014510860289682515896784053829007082993069535748093135830101745169138710972763847856115512853012052900917308295210782835947827931169738389237518699091457396276181050489813247135570702880277096028125413007 / 134337140019739134208531559008309319168820399215975726956628259448609500378178490346048754840098029516234077736058674488461960767446919247333281610762481300908542603723818949510186752864429297119722903971874586993)

lemma witnessRFortySeven_eq_41_div_scalarCenterFortySeven :
    witnessRFortySeven = 46 / scalarCenterFortySeven := by
  norm_num [witnessRFortySeven, scalarCenterFortySeven]

lemma witnessRFortySeven_eight_le : 8 ≤ witnessRFortySeven := by
  norm_num [witnessRFortySeven]

lemma symValueFortySeven_witnessRFortySeven :
    symValueFortySeven witnessRFortySeven = witnessValueFortySeven := by
  norm_num [symValueFortySeven, symDenFortySeven, witnessRFortySeven,
    witnessValueFortySeven]

lemma coeffSum_witnessRFortySeven :
    (∑ a : Fin 47, |menuCoeff (Finset.univ : Finset (Fin 47)) 2
      (FortySevenQOfTwo witnessRFortySeven) a|) = witnessValueFortySeven := by
  rw [coeffSum_FortySevenQOfTwo_of_eight_le witnessRFortySeven_eight_le]
  exact symValueFortySeven_witnessRFortySeven

theorem witnessValueFortySeven_le_sharpMenuConstant {K : ℕ} (hK : 47 ≤ K) :
    witnessValueFortySeven ≤ sharpMenuConstant K 2 := by
  have h := FortySevenQOfTwo_le_sharpMenuConstant hK
    (r := witnessRFortySeven) witnessRFortySeven_eight_le
  rwa [symValueFortySeven_witnessRFortySeven] at h

/-- Near-optimal exact rational bracket for the forty-three-entry sharp constant. -/
theorem sharpMenuConstant_fortyseven_two_bracket :
    witnessValueFortySeven ≤ sharpMenuConstant 47 2 ∧
      sharpMenuConstant 47 2 ≤ FortySevenCap :=
  ⟨witnessValueFortySeven_le_sharpMenuConstant (by norm_num),
    sharpMenuConstant_fortyseven_two_le_fortyThreeCap⟩

lemma fortyseven_two_bracket_width_lt_1e50 :
    0 < FortySevenCap - witnessValueFortySeven ∧
      FortySevenCap - witnessValueFortySeven < 1 / 10 ^ 50 := by
  constructor <;> norm_num [FortySevenCap, witnessValueFortySeven]

end SafeAgents.Rough.Cap4.FortySevenTwoMerge
