import Trial.Rules.RoughCapFourK49TwoMerge

/-!
# Fifty-entry exponent-two cap by merging negative coefficients

For at most fifty entries there are at most forty-nine negative coefficients.
Cauchy--Schwarz and the general normalized merge reduce the absolute
coefficient sum to `98 / (49 + X²) - 1 / (1 + X)`.  The exact
square-plus-nonnegative-linear certificate below bounds this scalar envelope.
A rational symmetric witness gives a sharp-constant bracket of width below
`10⁻⁵⁰`.

The maximizing critical point satisfies
`X⁴ - 196X³ - 294X² - 196X + 2401 = 0`.  The rational center used below is a
70-decimal truncation of its relevant positive root; all subsequent constants
are exact rational numbers, and the certificate itself needs no numerical
approximation.
-/

namespace SafeAgents.Rough.Cap4.FiftyTwoMerge

open scoped Real
open Finset Set
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.FiniteMenuCap
open SafeAgents.Rough.Cap3.SharpBudget
open SafeAgents.Rough.Cap3.Bridge

variable {A : Type} [DecidableEq A]

/-! ## Exponent-two upper bound for `K = 50` -/

/-- Positive scalar cap for the forty-three-entry envelope. -/
noncomputable def FiftyPosCap : ℝ := (15188244973328909995868072032417288342146175302947160892161819361842213 / 10000000000000000000000000000000000000000000000000000000000000000000000)

/-- Absolute-coefficient cap for fifty entries at exponent two. -/
noncomputable def FiftyCap : ℝ := (10188244973328909995868072032417288342146175302947160892161819361842213 / 5000000000000000000000000000000000000000000000000000000000000000000000)

/-- Center of the square in the exact scalar certificate. -/
noncomputable def scalarCenterFifty : ℝ := (8940818624710736775238939135181744524878043823539237123865634642122533 / 5000000000000000000000000000000000000000000000000000000000000000000000)

/-- Linear factor multiplying the square in the scalar certificate. -/
noncomputable def scalarSquareLinearFifty : ℝ := (198765955967530621012230018179037469237506576344282467895397575845985891665666077908768976363175152394870526210624711493029415722607357885529 / 25000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)

/-- Remaining nonnegative linear coefficient in the scalar certificate. -/
noncomputable def scalarLinearCoeffFifty : ℝ := (326046834024772946333629429976961788827758595668324659815951264475174152724803744413684635592821135636736059356430224358718833060838216574871 / 250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)

/-- Remaining positive constant in the scalar certificate. -/
noncomputable def scalarConstantFifty : ℝ := (2289448058021794693801797352932785413980827302191024220462469797781017101134107097022678130791752685398914662155838070335048108969041458220744386910703517818241556504086169916729965412419766422572128842416443919 / 625000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)

/-- Exact square-plus-nonnegative-linear certificate for the `n = 49` scalar
envelope.  Every coefficient on the right is nonnegative on `X ≥ 0`. -/
lemma normalized_fifty_le_fortyThreePosCap {X : ℝ} (hX : 0 ≤ X) :
    98 / (49 + X ^ 2) - 1 / (1 + X) ≤ FiftyPosCap := by
  have hXden : 0 < 1 + X := by linarith
  have hXsqden : 0 < 49 + X ^ 2 := by positivity
  have hden : 0 < (49 + X ^ 2) * (1 + X) := mul_pos hXsqden hXden
  have hg : 98 / (49 + X ^ 2) - 1 / (1 + X) =
      (-X ^ 2 + 98 * X + 49) / ((49 + X ^ 2) * (1 + X)) := by
    field_simp [hXden.ne', hXsqden.ne']
    ring
  rw [hg, div_le_iff₀ hden]
  have hfac : 0 ≤ FiftyPosCap * X + scalarSquareLinearFifty := by
    have hmul : 0 ≤ FiftyPosCap * X :=
      mul_nonneg (by norm_num [FiftyPosCap]) hX
    have hq : 0 ≤ scalarSquareLinearFifty := by
      norm_num [scalarSquareLinearFifty]
    linarith
  have hprod : 0 ≤ (FiftyPosCap * X + scalarSquareLinearFifty) *
      (X - scalarCenterFifty) ^ 2 := mul_nonneg hfac (sq_nonneg _)
  have hlin : 0 ≤ scalarLinearCoeffFifty * X :=
    mul_nonneg (by norm_num [scalarLinearCoeffFifty]) hX
  have hconst : 0 ≤ scalarConstantFifty := by
    norm_num [scalarConstantFifty]
  have hid : FiftyPosCap * ((49 + X ^ 2) * (1 + X)) -
      (-X ^ 2 + 98 * X + 49) =
      (FiftyPosCap * X + scalarSquareLinearFifty) *
          (X - scalarCenterFifty) ^ 2 +
        scalarLinearCoeffFifty * X + scalarConstantFifty := by
    simp only [FiftyPosCap, scalarSquareLinearFifty, scalarCenterFifty,
      scalarLinearCoeffFifty, scalarConstantFifty]
    ring_nf
  have hP : 0 ≤ FiftyPosCap * ((49 + X ^ 2) * (1 + X)) -
      (-X ^ 2 + 98 * X + 49) := by
    rw [hid]
    exact add_nonneg (add_nonneg hprod hlin) hconst
  linarith

/-- Cauchy reduction for the forty-three-entry scalar envelope. -/
lemma normalized_fifty_le_fortyThreePosCap_of_sq_sum_le {X Y : ℝ}
    (hX : 0 ≤ X) (hXY : X ^ 2 ≤ 49 * Y) :
    2 / (1 + Y) - 1 / (1 + X) ≤ FiftyPosCap := by
  have hY : 0 ≤ Y := by nlinarith [sq_nonneg X]
  have hYden : 0 < 1 + Y := by linarith
  have hXsqden : 0 < 49 + X ^ 2 := by positivity
  have hcompare : 2 / (1 + Y) ≤ 98 / (49 + X ^ 2) := by
    apply (div_le_div_iff₀ hYden hXsqden).2
    nlinarith
  exact (sub_le_sub_right hcompare (1 / (1 + X))).trans
    (normalized_fifty_le_fortyThreePosCap hX)

/-- Fifty-entry exponent-two absolute-coefficient cap. -/
lemma sum_abs_menuCoeff_two_le_fortyThreeCap {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 50) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) :
    (∑ a ∈ t, |SafeAgents.Rough.menuCoeff t 2 q a|) ≤ FiftyCap := by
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
    (A := A) (t := t) 50 (by norm_num) ht hcard hp hpsum
    (c := FiftyPosCap)
    (fun hX hXY => normalized_fifty_le_fortyThreePosCap_of_sq_sum_le hX hXY)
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
        2 * FiftyPosCap - 1 := hbound
    _ = FiftyCap := by norm_num [FiftyPosCap, FiftyCap]

/-- The forty-three-entry cap packaged as a finite menu-mean bound. -/
lemma menuMeanBound_fin_fifty_two_fortyThreeCap :
    MenuMeanBound (Fin 50) 50 2 FiftyCap := by
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_two_le_fortyThreeCap ht hcard hq

/-- The forty-three-entry cap uniformly over all action types. -/
lemma universalMenuBound_fifty_two_fortyThreeCap :
    UniversalMenuBound 50 2 FiftyCap := by
  classical
  intro Ar
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_two_le_fortyThreeCap ht hcard hq

/-- Upper bound for the sharp forty-three-entry exponent-two constant. -/
lemma sharpMenuConstant_fifty_two_le_fortyThreeCap :
    sharpMenuConstant 50 2 ≤ FiftyCap :=
  sharpMenuConstant_le_of_bound (by norm_num) universalMenuBound_fifty_two_fortyThreeCap


/-! ## A matching symmetric forty-three-entry witness -/

/-- Expansion of a finite sum over `Fin 50`. -/
lemma sum_univ_fifty {M : Type} [AddCommMonoid M] (f : Fin 50 → M) :
    ∑ i, f i = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 + f 11 + f 12 + f 13 + f 14 + f 15 + f 16 + f 17 + f 18 + f 19 + f 20 + f 21 + f 22 + f 23 + f 24 + f 25 + f 26 + f 27 + f 28 + f 29 + f 30 + f 31 + f 32 + f 33 + f 34 + f 35 + f 36 + f 37 + f 38 + f 39 + f 40 + f 41 + f 42 + f 43 + f 44 + f 45 + f 46 + f 47 + f 48 + f 49 := by
  rw [Fin.sum_univ_castSucc,
    SafeAgents.Rough.Cap4.FortyNineTwoMerge.sum_univ_fortynine
      (fun i : Fin 49 => f i.castSucc)]
  rfl

/-- The symmetric forty-three-entry menu `(1, r, ..., r)`. -/
noncomputable def FiftyQOfTwo (r : ℝ) : Fin 50 → ℝ :=
  fun i => if i = 0 then 1 else r

lemma FiftyQOfTwo_pos {r : ℝ} (hr : 0 < r) : ∀ i, 0 < FiftyQOfTwo r i := by
  intro i
  fin_cases i <;> norm_num [FiftyQOfTwo, hr]

noncomputable def symDenFifty (r : ℝ) : ℝ := (r ^ 2 + 49) * (r + 49)
noncomputable def symZeroFifty (r : ℝ) : ℝ :=
  (r ^ 3 + 98 * r ^ 2 - 49 * r) / symDenFifty r
noncomputable def symOtherFifty (r : ℝ) : ℝ :=
  (-r ^ 2 + 2 * r + 49) / symDenFifty r
noncomputable def symValueFifty (r : ℝ) : ℝ :=
  (r ^ 3 + 147 * r ^ 2 - 147 * r - 2401) / symDenFifty r

lemma symDenFifty_pos {r : ℝ} (hr : 0 < r) : 0 < symDenFifty r := by
  unfold symDenFifty
  positivity

set_option maxHeartbeats 8000000 in
/-- Exact formula for the exponent-two coefficients of the symmetric menu. -/
lemma menuCoeff_FiftyQOfTwo_apply {r : ℝ} (hr : 0 < r) (a : Fin 50) :
    menuCoeff (Finset.univ : Finset (Fin 50)) 2 (FiftyQOfTwo r) a =
      if a = 0 then symZeroFifty r else symOtherFifty r := by
  fin_cases a <;>
    norm_num [FiftyQOfTwo, symZeroFifty, symOtherFifty,
      symDenFifty, menuCoeff, menuDenWeight, menuNumWeight,
      sum_univ_fifty, Real.rpow_neg, Real.rpow_neg_one,
      Real.rpow_natCast] <;>
    field_simp [hr.ne'] <;> ring

/-- In the one-positive/49-negative sign regime, the absolute sum is
`symValueFifty`. -/
lemma coeffSum_FiftyQOfTwo_of_nine_le {r : ℝ} (hr : 9 ≤ r) :
    (∑ a : Fin 50, |menuCoeff (Finset.univ : Finset (Fin 50)) 2
      (FiftyQOfTwo r) a|) = symValueFifty r := by
  have hr0 : 0 < r := by linarith
  have hD := symDenFifty_pos hr0
  have hzeroNum : 0 ≤ r ^ 3 + 98 * r ^ 2 - 49 * r := by
    have hfac : 0 ≤ r * (r ^ 2 + 98 * r - 49) := by
      apply mul_nonneg hr0.le
      nlinarith [sq_nonneg r, hr]
    nlinarith [hfac]
  have hotherNum : -r ^ 2 + 2 * r + 49 ≤ 0 := by
    have hnon : 0 ≤ (r - 8) * (r + 6) :=
      mul_nonneg (by linarith) (by linarith)
    nlinarith [hnon]
  have hzero : 0 ≤ symZeroFifty r := div_nonneg hzeroNum hD.le
  have hother : symOtherFifty r ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg hotherNum hD.le
  have h0abs : |menuCoeff (Finset.univ : Finset (Fin 50)) 2
      (FiftyQOfTwo r) 0| = symZeroFifty r := by
    rw [menuCoeff_FiftyQOfTwo_apply hr0 0]
    simp [abs_of_nonneg hzero]
  have hotherAbs : ∀ a ∈ (Finset.univ.erase (0 : Fin 50)),
      |menuCoeff (Finset.univ : Finset (Fin 50)) 2 (FiftyQOfTwo r) a| =
        -symOtherFifty r := by
    intro a ha
    have ha0 : a ≠ 0 := (Finset.mem_erase.mp ha).1
    rw [menuCoeff_FiftyQOfTwo_apply hr0 a]
    simp [ha0, abs_of_nonpos hother]
  have hsplit : (∑ a : Fin 50, |menuCoeff (Finset.univ : Finset (Fin 50)) 2
      (FiftyQOfTwo r) a|) =
      |menuCoeff (Finset.univ : Finset (Fin 50)) 2 (FiftyQOfTwo r) 0| +
        ∑ a ∈ (Finset.univ.erase (0 : Fin 50)),
          |menuCoeff (Finset.univ : Finset (Fin 50)) 2 (FiftyQOfTwo r) a| := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin 50))]
  rw [hsplit, h0abs, Finset.sum_congr rfl hotherAbs, Finset.sum_const]
  simp only [nsmul_eq_mul]
  have hcard : ((Finset.univ.erase (0 : Fin 50)).card : ℝ) = 49 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _)]
    norm_num
  rw [hcard]
  unfold symValueFifty symZeroFifty symOtherFifty
  field_simp [hD.ne']
  ring

/-- Every point in the symmetric sign regime lower-bounds every sharp
constant with budget at least 50. -/
theorem FiftyQOfTwo_le_sharpMenuConstant {K : ℕ} (hK : 50 ≤ K)
    {r : ℝ} (hr : 9 ≤ r) :
    symValueFifty r ≤ sharpMenuConstant K 2 := by
  apply le_sharpMenuConstant_of_lowerBound (by norm_num : (1 : ℝ) ≤ 2)
  intro d hd
  have h42 : MenuMeanBound (Fin 50) 50 2 d :=
    SafeAgents.Rough.MenuNormalize.menuMeanBound_of_embedding (Fin.castLEEmb hK)
      (SafeAgents.Rough.MenuNormalize.menuMeanBound_mono_budget hK (hd (Fin K)))
  have hle := SafeAgents.Rough.Cap3.Bridge.coeffSum_le_of_menuMeanBound
    (t := (Finset.univ : Finset (Fin 50))) (by exact ⟨0, by simp⟩) (by simp)
    (q := FiftyQOfTwo r) (fun a _ => FiftyQOfTwo_pos (by linarith) a) h42
  rwa [coeffSum_FiftyQOfTwo_of_nine_le hr] at hle

/-- The rational symmetric ratio `49 / scalarCenterFifty`. -/
noncomputable def witnessRFifty : ℝ := (245000000000000000000000000000000000000000000000000000000000000000000000 / 8940818624710736775238939135181744524878043823539237123865634642122533)

/-- Exact absolute-coefficient-sum value at `witnessRFifty`. -/
noncomputable def witnessValueFifty : ℝ := (37068721596336673162131466888950167718968611637352625194981231446081190127261391799688521319471859782962251007772829413310299109720297540216528854432371981040106854052734984419154448487375334961203116662942006563 / 18191907287946193130837923224406902088619232025112952531973520922937313861990465360685605522579993820495204220054658387185423652447788596422581145567628018959893145947265015580845551512624665038796883337057993437)

lemma witnessRFifty_eq_41_div_scalarCenterFifty :
    witnessRFifty = 49 / scalarCenterFifty := by
  norm_num [witnessRFifty, scalarCenterFifty]

lemma witnessRFifty_nine_le : 9 ≤ witnessRFifty := by
  norm_num [witnessRFifty]

lemma symValueFifty_witnessRFifty :
    symValueFifty witnessRFifty = witnessValueFifty := by
  norm_num [symValueFifty, symDenFifty, witnessRFifty,
    witnessValueFifty]

lemma coeffSum_witnessRFifty :
    (∑ a : Fin 50, |menuCoeff (Finset.univ : Finset (Fin 50)) 2
      (FiftyQOfTwo witnessRFifty) a|) = witnessValueFifty := by
  rw [coeffSum_FiftyQOfTwo_of_nine_le witnessRFifty_nine_le]
  exact symValueFifty_witnessRFifty

theorem witnessValueFifty_le_sharpMenuConstant {K : ℕ} (hK : 50 ≤ K) :
    witnessValueFifty ≤ sharpMenuConstant K 2 := by
  have h := FiftyQOfTwo_le_sharpMenuConstant hK
    (r := witnessRFifty) witnessRFifty_nine_le
  rwa [symValueFifty_witnessRFifty] at h

/-- Near-optimal exact rational bracket for the forty-three-entry sharp constant. -/
theorem sharpMenuConstant_fifty_two_bracket :
    witnessValueFifty ≤ sharpMenuConstant 50 2 ∧
      sharpMenuConstant 50 2 ≤ FiftyCap :=
  ⟨witnessValueFifty_le_sharpMenuConstant (by norm_num),
    sharpMenuConstant_fifty_two_le_fortyThreeCap⟩

lemma fifty_two_bracket_width_lt_1e50 :
    0 < FiftyCap - witnessValueFifty ∧
      FiftyCap - witnessValueFifty < 1 / 10 ^ 50 := by
  constructor <;> norm_num [FiftyCap, witnessValueFifty]

end SafeAgents.Rough.Cap4.FiftyTwoMerge
