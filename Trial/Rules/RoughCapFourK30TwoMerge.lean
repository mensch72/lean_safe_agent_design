import Trial.Rules.RoughCapFourK29TwoMerge

/-!
# Thirty-entry exponent-two cap by merging negative coefficients

For at most thirty entries there are at most twenty-nine negative
coefficients.  Cauchy--Schwarz and the general normalized merge reduce the
absolute coefficient sum to `58 / (29 + X²) - 1 / (1 + X)`.  The exact
square-plus-nonnegative-linear certificate below bounds this scalar envelope.
A rational symmetric witness gives a sharp-constant bracket of width below
`10⁻⁴³`.

The maximizing critical point satisfies
`X⁴ - 116X³ - 174X² - 116X + 841 = 0`.  The rational center used below is a
45-digit truncation of its relevant positive root; all subsequent constants
are exact rational numbers, and the certificate itself needs no numerical
approximation.
-/

namespace SafeAgents.Rough.Cap4.ThirtyTwoMergeM10

open scoped Real
open Finset Set
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.FiniteMenuCap
open SafeAgents.Rough.Cap3.SharpBudget
open SafeAgents.Rough.Cap3.Bridge

variable {A : Type} [DecidableEq A]

/-! ## Exponent-two upper bound for `K = 30` -/

/-- Positive scalar cap for the thirty-entry envelope. -/
noncomputable def ThirtyPosCap : ℝ := (291351160422400658092796188243504480394063539 / 200000000000000000000000000000000000000000000)

/-- Absolute-coefficient cap for thirty entries at exponent two. -/
noncomputable def ThirtyCap : ℝ := (191351160422400658092796188243504480394063539 / 100000000000000000000000000000000000000000000)

/-- Center of the square in the exact scalar certificate. -/
noncomputable def scalarCenterThirty : ℝ := (11077818377339969712342521100411367069673349 / 7812500000000000000000000000000000000000000)

/-- Linear factor multiplying the square in the scalar certificate. -/
noncomputable def scalarSquareLinearThirty : ℝ := (5146875709586598233551719765920062460881907202984425612041262761793822281407059480922111 / 781250000000000000000000000000000000000000000000000000000000000000000000000000000000000)

/-- Remaining nonnegative linear coefficient in the scalar certificate. -/
noncomputable def scalarLinearCoeffThirty : ℝ := (23131052932993815007616250256701831345757435473096612677619978503942556941346244559217 / 12207031250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)

/-- Remaining positive constant in the scalar certificate. -/
noncomputable def scalarConstantThirty : ℝ := (1326915933184562364592547672008988541577867406051680139816694675032336270581698076380671791773625762966075183902973051115774264089 / 47683715820312500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)

/-- Exact square-plus-nonnegative-linear certificate for the `n = 29` scalar
envelope.  Every coefficient on the right is nonnegative on `X ≥ 0`. -/
lemma normalized_thirty_le_thirtyPosCap {X : ℝ} (hX : 0 ≤ X) :
    58 / (29 + X ^ 2) - 1 / (1 + X) ≤ ThirtyPosCap := by
  have hXden : 0 < 1 + X := by linarith
  have hXsqden : 0 < 29 + X ^ 2 := by positivity
  have hden : 0 < (29 + X ^ 2) * (1 + X) := mul_pos hXsqden hXden
  have hg : 58 / (29 + X ^ 2) - 1 / (1 + X) =
      (-X ^ 2 + 58 * X + 29) / ((29 + X ^ 2) * (1 + X)) := by
    field_simp [hXden.ne', hXsqden.ne']
    ring
  rw [hg, div_le_iff₀ hden]
  have hfac : 0 ≤ ThirtyPosCap * X + scalarSquareLinearThirty := by
    have hmul : 0 ≤ ThirtyPosCap * X :=
      mul_nonneg (by norm_num [ThirtyPosCap]) hX
    have hq : 0 ≤ scalarSquareLinearThirty := by
      norm_num [scalarSquareLinearThirty]
    linarith
  have hprod : 0 ≤ (ThirtyPosCap * X + scalarSquareLinearThirty) *
      (X - scalarCenterThirty) ^ 2 := mul_nonneg hfac (sq_nonneg _)
  have hlin : 0 ≤ scalarLinearCoeffThirty * X :=
    mul_nonneg (by norm_num [scalarLinearCoeffThirty]) hX
  have hconst : 0 ≤ scalarConstantThirty := by
    norm_num [scalarConstantThirty]
  have hid : ThirtyPosCap * ((29 + X ^ 2) * (1 + X)) -
      (-X ^ 2 + 58 * X + 29) =
      (ThirtyPosCap * X + scalarSquareLinearThirty) *
          (X - scalarCenterThirty) ^ 2 +
        scalarLinearCoeffThirty * X + scalarConstantThirty := by
    simp only [ThirtyPosCap, scalarSquareLinearThirty, scalarCenterThirty,
      scalarLinearCoeffThirty, scalarConstantThirty]
    ring
  have hP : 0 ≤ ThirtyPosCap * ((29 + X ^ 2) * (1 + X)) -
      (-X ^ 2 + 58 * X + 29) := by
    rw [hid]
    exact add_nonneg (add_nonneg hprod hlin) hconst
  linarith

/-- Cauchy reduction for the thirty-entry scalar envelope. -/
lemma normalized_thirty_le_thirtyPosCap_of_sq_sum_le {X Y : ℝ}
    (hX : 0 ≤ X) (hXY : X ^ 2 ≤ 29 * Y) :
    2 / (1 + Y) - 1 / (1 + X) ≤ ThirtyPosCap := by
  have hY : 0 ≤ Y := by nlinarith [sq_nonneg X]
  have hYden : 0 < 1 + Y := by linarith
  have hXsqden : 0 < 29 + X ^ 2 := by positivity
  have hcompare : 2 / (1 + Y) ≤ 58 / (29 + X ^ 2) := by
    apply (div_le_div_iff₀ hYden hXsqden).2
    nlinarith
  exact (sub_le_sub_right hcompare (1 / (1 + X))).trans
    (normalized_thirty_le_thirtyPosCap hX)

/-- Thirty-entry exponent-two absolute-coefficient cap. -/
lemma sum_abs_menuCoeff_two_le_thirtyCap {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 30) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) :
    (∑ a ∈ t, |SafeAgents.Rough.menuCoeff t 2 q a|) ≤ ThirtyCap := by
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
    (A := A) (t := t) 30 (by norm_num) ht hcard hp hpsum
    (c := ThirtyPosCap)
    (fun hX hXY => normalized_thirty_le_thirtyPosCap_of_sq_sum_le hX hXY)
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
        2 * ThirtyPosCap - 1 := hbound
    _ = ThirtyCap := by norm_num [ThirtyPosCap, ThirtyCap]

/-- The thirty-entry cap packaged as a finite menu-mean bound. -/
lemma menuMeanBound_fin_thirty_two_thirtyCap :
    MenuMeanBound (Fin 30) 30 2 ThirtyCap := by
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_two_le_thirtyCap ht hcard hq

/-- The thirty-entry cap uniformly over all action types. -/
lemma universalMenuBound_thirty_two_thirtyCap :
    UniversalMenuBound 30 2 ThirtyCap := by
  classical
  intro Ar
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_two_le_thirtyCap ht hcard hq

/-- Upper bound for the sharp thirty-entry exponent-two constant. -/
lemma sharpMenuConstant_thirty_two_le_thirtyCap :
    sharpMenuConstant 30 2 ≤ ThirtyCap :=
  sharpMenuConstant_le_of_bound (by norm_num) universalMenuBound_thirty_two_thirtyCap


/-! ## A matching symmetric thirty-entry witness -/

/-- Expansion of a finite sum over `Fin 30`. -/
lemma sum_univ_thirty {M : Type} [AddCommMonoid M] (f : Fin 30 → M) :
    ∑ i, f i = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 + f 11 + f 12 + f 13 + f 14 + f 15 + f 16 + f 17 + f 18 + f 19 + f 20 + f 21 + f 22 + f 23 + f 24 + f 25 + f 26 + f 27 + f 28 + f 29 := by
  rw [Fin.sum_univ_castSucc,
    SafeAgents.Rough.Cap4.TwentyNineTwoMergeM3.sum_univ_twentynine]
  rfl

/-- The symmetric thirty-entry menu `(1, r, ..., r)`. -/
noncomputable def ThirtyQOfTwo (r : ℝ) : Fin 30 → ℝ :=
  fun i => if i = 0 then 1 else r

lemma ThirtyQOfTwo_pos {r : ℝ} (hr : 0 < r) : ∀ i, 0 < ThirtyQOfTwo r i := by
  intro i
  fin_cases i <;> norm_num [ThirtyQOfTwo, hr]

noncomputable def symDenThirtyTwo (r : ℝ) : ℝ := (r ^ 2 + 29) * (r + 29)
noncomputable def symZeroThirtyTwo (r : ℝ) : ℝ :=
  (r ^ 3 + 58 * r ^ 2 - 29 * r) / symDenThirtyTwo r
noncomputable def symOtherThirtyTwo (r : ℝ) : ℝ :=
  (-r ^ 2 + 2 * r + 29) / symDenThirtyTwo r
noncomputable def symValueThirtyTwo (r : ℝ) : ℝ :=
  (r ^ 3 + 87 * r ^ 2 - 87 * r - 841) / symDenThirtyTwo r

lemma symDenThirtyTwo_pos {r : ℝ} (hr : 0 < r) : 0 < symDenThirtyTwo r := by
  unfold symDenThirtyTwo
  positivity

set_option maxHeartbeats 4000000 in
/-- Exact formula for the exponent-two coefficients of the symmetric menu. -/
lemma menuCoeff_ThirtyQOfTwo_apply {r : ℝ} (hr : 0 < r) (a : Fin 30) :
    menuCoeff (Finset.univ : Finset (Fin 30)) 2 (ThirtyQOfTwo r) a =
      if a = 0 then symZeroThirtyTwo r else symOtherThirtyTwo r := by
  fin_cases a <;>
    norm_num [ThirtyQOfTwo, symZeroThirtyTwo, symOtherThirtyTwo,
      symDenThirtyTwo, menuCoeff, menuDenWeight, menuNumWeight,
      sum_univ_thirty, Real.rpow_neg, Real.rpow_neg_one,
      Real.rpow_natCast] <;>
    field_simp [hr.ne'] <;> ring

/-- In the one-positive/29-negative sign regime, the absolute sum is
`symValueThirtyTwo`. -/
lemma coeffSum_ThirtyQOfTwo_of_seven_le {r : ℝ} (hr : 7 ≤ r) :
    (∑ a : Fin 30, |menuCoeff (Finset.univ : Finset (Fin 30)) 2
      (ThirtyQOfTwo r) a|) = symValueThirtyTwo r := by
  have hr0 : 0 < r := by linarith
  have hD := symDenThirtyTwo_pos hr0
  have hzeroNum : 0 ≤ r ^ 3 + 58 * r ^ 2 - 29 * r := by
    rw [show r ^ 3 + 58 * r ^ 2 - 29 * r =
      r * ((r - 7) * (r + 65) + 426) by ring]
    have hfac : 0 ≤ (r - 7) * (r + 65) :=
      mul_nonneg (by linarith) (by linarith)
    exact mul_nonneg hr0.le (by linarith)
  have hotherNum : -r ^ 2 + 2 * r + 29 ≤ 0 := by
    have hnon : 0 ≤ (r - 7) * (r + 5) :=
      mul_nonneg (by linarith) (by linarith)
    nlinarith [hnon]
  have hzero : 0 ≤ symZeroThirtyTwo r := div_nonneg hzeroNum hD.le
  have hother : symOtherThirtyTwo r ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg hotherNum hD.le
  have h0abs : |menuCoeff (Finset.univ : Finset (Fin 30)) 2
      (ThirtyQOfTwo r) 0| = symZeroThirtyTwo r := by
    rw [menuCoeff_ThirtyQOfTwo_apply hr0 0]
    simp [abs_of_nonneg hzero]
  have hotherAbs : ∀ a ∈ (Finset.univ.erase (0 : Fin 30)),
      |menuCoeff (Finset.univ : Finset (Fin 30)) 2 (ThirtyQOfTwo r) a| =
        -symOtherThirtyTwo r := by
    intro a ha
    have ha0 : a ≠ 0 := (Finset.mem_erase.mp ha).1
    rw [menuCoeff_ThirtyQOfTwo_apply hr0 a]
    simp [ha0, abs_of_nonpos hother]
  have hsplit : (∑ a : Fin 30, |menuCoeff (Finset.univ : Finset (Fin 30)) 2
      (ThirtyQOfTwo r) a|) =
      |menuCoeff (Finset.univ : Finset (Fin 30)) 2 (ThirtyQOfTwo r) 0| +
        ∑ a ∈ (Finset.univ.erase (0 : Fin 30)),
          |menuCoeff (Finset.univ : Finset (Fin 30)) 2 (ThirtyQOfTwo r) a| := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin 30))]
  rw [hsplit, h0abs, Finset.sum_congr rfl hotherAbs, Finset.sum_const]
  simp only [nsmul_eq_mul]
  have hcard : ((Finset.univ.erase (0 : Fin 30)).card : ℝ) = 29 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _)]
    norm_num
  rw [hcard]
  unfold symValueThirtyTwo symZeroThirtyTwo symOtherThirtyTwo
  field_simp [hD.ne']
  ring

/-- Every point in the symmetric sign regime lower-bounds every sharp
constant with budget at least 30. -/
theorem ThirtyQOfTwo_le_sharpMenuConstant {K : ℕ} (hK : 30 ≤ K)
    {r : ℝ} (hr : 7 ≤ r) :
    symValueThirtyTwo r ≤ sharpMenuConstant K 2 := by
  apply le_sharpMenuConstant_of_lowerBound (by norm_num : (1 : ℝ) ≤ 2)
  intro d hd
  have h30 : MenuMeanBound (Fin 30) 30 2 d :=
    SafeAgents.Rough.MenuNormalize.menuMeanBound_of_embedding (Fin.castLEEmb hK)
      (SafeAgents.Rough.MenuNormalize.menuMeanBound_mono_budget hK (hd (Fin K)))
  have hle := SafeAgents.Rough.Cap3.Bridge.coeffSum_le_of_menuMeanBound
    (t := (Finset.univ : Finset (Fin 30))) (by exact ⟨0, by simp⟩) (by simp)
    (q := ThirtyQOfTwo r) (fun a _ => ThirtyQOfTwo_pos (by linarith) a) h30
  rwa [coeffSum_ThirtyQOfTwo_of_seven_le hr] at hle

/-- The rational symmetric ratio `29 / scalarCenterThirty`. -/
noncomputable def witnessRThirty : ℝ := (226562500000000000000000000000000000000000000 / 11077818377339969712342521100411367069673349)

/-- Exact absolute-coefficient-sum value at `witnessRThirty`. -/
noncomputable def witnessValueThirty : ℝ := (68416489350890956996008620154796480389782172166256550027440958068325636680260570700227900959619341476421938173640710480128571272451 / 35754415703497208884023669318473767081056222583019974588343467195012809601449717411087708415380658523578061826359289519871428727549)

lemma witnessRThirty_eq_29_div_scalarCenterThirty :
    witnessRThirty = 29 / scalarCenterThirty := by
  norm_num [witnessRThirty, scalarCenterThirty]

lemma witnessRThirty_seven_le : 7 ≤ witnessRThirty := by
  norm_num [witnessRThirty]

lemma symValueThirtyTwo_witnessRThirty :
    symValueThirtyTwo witnessRThirty = witnessValueThirty := by
  norm_num [symValueThirtyTwo, symDenThirtyTwo, witnessRThirty,
    witnessValueThirty]

lemma coeffSum_witnessRThirty :
    (∑ a : Fin 30, |menuCoeff (Finset.univ : Finset (Fin 30)) 2
      (ThirtyQOfTwo witnessRThirty) a|) = witnessValueThirty := by
  rw [coeffSum_ThirtyQOfTwo_of_seven_le witnessRThirty_seven_le]
  exact symValueThirtyTwo_witnessRThirty

theorem witnessValueThirty_le_sharpMenuConstant {K : ℕ} (hK : 30 ≤ K) :
    witnessValueThirty ≤ sharpMenuConstant K 2 := by
  have h := ThirtyQOfTwo_le_sharpMenuConstant hK
    (r := witnessRThirty) witnessRThirty_seven_le
  rwa [symValueThirtyTwo_witnessRThirty] at h

/-- Near-optimal exact rational bracket for the thirty-entry sharp constant. -/
theorem sharpMenuConstant_thirty_two_bracket :
    witnessValueThirty ≤ sharpMenuConstant 30 2 ∧
      sharpMenuConstant 30 2 ≤ ThirtyCap :=
  ⟨witnessValueThirty_le_sharpMenuConstant (by norm_num),
    sharpMenuConstant_thirty_two_le_thirtyCap⟩

lemma thirty_two_bracket_width_lt_1e43 :
    0 < ThirtyCap - witnessValueThirty ∧
      ThirtyCap - witnessValueThirty < 1 / 10 ^ 43 := by
  constructor <;> norm_num [ThirtyCap, witnessValueThirty]

lemma thirty_two_bracket_width_lt_1e34 :
    0 < ThirtyCap - witnessValueThirty ∧
      ThirtyCap - witnessValueThirty < 1 / 10 ^ 34 := by
  have h := thirty_two_bracket_width_lt_1e43
  exact ⟨h.1, lt_trans h.2 (by norm_num)⟩

lemma thirty_two_bracket_width_lt_1e20 :
    0 < ThirtyCap - witnessValueThirty ∧
      ThirtyCap - witnessValueThirty < 1 / 10 ^ 20 := by
  have h := thirty_two_bracket_width_lt_1e34
  exact ⟨h.1, lt_trans h.2 (by norm_num)⟩

end SafeAgents.Rough.Cap4.ThirtyTwoMergeM10
