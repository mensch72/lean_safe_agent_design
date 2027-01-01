import Trial.Rules.RoughCapFourThirteenTwoMerge

/-!
# Fourteen-entry exponent-two cap by merging negative coefficients

For at most fourteen entries there are at most thirteen negative coefficients.
Cauchy--Schwarz and the general normalized merge reduce the absolute
coefficient sum to `26 / (13 + X²) - 1 / (1 + X)`.  The exact
square-plus-nonnegative-linear certificate below bounds this scalar envelope.
A rational symmetric witness gives a sharp-constant bracket of width below
`10⁻³⁰`.

The maximizing critical point satisfies
`X⁴ - 52X³ - 78X² - 52X + 169 = 0`.  The rational center used below is a
30-digit truncation of its relevant positive root; all subsequent constants
are exact rational numbers, and the certificate itself needs no numerical
approximation.
-/

namespace SafeAgents.Rough.Cap4.FourteenTwoMergeM2

open scoped Real
open Finset Set
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.FiniteMenuCap
open SafeAgents.Rough.Cap3.SharpBudget
open SafeAgents.Rough.Cap3.Bridge

variable {A : Type} [DecidableEq A]

/-! ## Exponent-two upper bound for `K = 14` -/

/-- Positive scalar cap for the fourteen-entry envelope. -/
noncomputable def FourteenPosCap : ℝ := (33935136495464799769296677762672755503758681502059 / 25000000000000000000000000000000000000000000000000)

/-- Absolute-coefficient cap for fourteen entries at exponent two. -/
noncomputable def FourteenCap : ℝ := (21435136495464799769296677762672755503758681502059 / 12500000000000000000000000000000000000000000000000)

/-- Center of the square in the exact scalar certificate. -/
noncomputable def scalarCenterFourteen : ℝ := (482968547569249854996636516759 / 500000000000000000000000000000)

/-- Linear factor multiplying the square in the scalar certificate. -/
noncomputable def scalarSquareLinearFourteen : ℝ := (31123387708645077905881726275026084379929994260153316949807085113704567846506781 / 6250000000000000000000000000000000000000000000000000000000000000000000000000000)

/-- Remaining nonnegative linear coefficient in the scalar certificate. -/
noncomputable def scalarLinearCoeffFourteen : ℝ := (1297844168255378438237531790831557147545342169645945140928337 / 6250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)

/-- Remaining positive constant in the scalar certificate. -/
noncomputable def scalarConstantFourteen : ℝ := (801573561770781611298797546905623449048775705221362157920347926423344274392729482615821770914660948227166739 / 1562500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)

/-- Exact square-plus-nonnegative-linear certificate for the `n = 13` scalar
envelope.  Every coefficient on the right is nonnegative on `X ≥ 0`. -/
lemma normalized_fourteen_le_fourteenPosCap {X : ℝ} (hX : 0 ≤ X) :
    26 / (13 + X ^ 2) - 1 / (1 + X) ≤ FourteenPosCap := by
  have hXden : 0 < 1 + X := by linarith
  have hXsqden : 0 < 13 + X ^ 2 := by positivity
  have hden : 0 < (13 + X ^ 2) * (1 + X) := mul_pos hXsqden hXden
  have hg : 26 / (13 + X ^ 2) - 1 / (1 + X) =
      (-X ^ 2 + 26 * X + 13) / ((13 + X ^ 2) * (1 + X)) := by
    field_simp [hXden.ne', hXsqden.ne']
    ring
  rw [hg, div_le_iff₀ hden]
  have hfac : 0 ≤ FourteenPosCap * X + scalarSquareLinearFourteen := by
    have hmul : 0 ≤ FourteenPosCap * X :=
      mul_nonneg (by norm_num [FourteenPosCap]) hX
    have hq : 0 ≤ scalarSquareLinearFourteen := by
      norm_num [scalarSquareLinearFourteen]
    linarith
  have hprod : 0 ≤ (FourteenPosCap * X + scalarSquareLinearFourteen) *
      (X - scalarCenterFourteen) ^ 2 := mul_nonneg hfac (sq_nonneg _)
  have hlin : 0 ≤ scalarLinearCoeffFourteen * X :=
    mul_nonneg (by norm_num [scalarLinearCoeffFourteen]) hX
  have hconst : 0 ≤ scalarConstantFourteen := by
    norm_num [scalarConstantFourteen]
  have hid : FourteenPosCap * ((13 + X ^ 2) * (1 + X)) -
      (-X ^ 2 + 26 * X + 13) =
      (FourteenPosCap * X + scalarSquareLinearFourteen) *
          (X - scalarCenterFourteen) ^ 2 +
        scalarLinearCoeffFourteen * X + scalarConstantFourteen := by
    simp only [FourteenPosCap, scalarSquareLinearFourteen, scalarCenterFourteen,
      scalarLinearCoeffFourteen, scalarConstantFourteen]
    ring
  have hP : 0 ≤ FourteenPosCap * ((13 + X ^ 2) * (1 + X)) -
      (-X ^ 2 + 26 * X + 13) := by
    rw [hid]
    exact add_nonneg (add_nonneg hprod hlin) hconst
  linarith

/-- Cauchy reduction for the fourteen-entry scalar envelope. -/
lemma normalized_fourteen_le_fourteenPosCap_of_sq_sum_le {X Y : ℝ}
    (hX : 0 ≤ X) (hXY : X ^ 2 ≤ 13 * Y) :
    2 / (1 + Y) - 1 / (1 + X) ≤ FourteenPosCap := by
  have hY : 0 ≤ Y := by nlinarith [sq_nonneg X]
  have hYden : 0 < 1 + Y := by linarith
  have hXsqden : 0 < 13 + X ^ 2 := by positivity
  have hcompare : 2 / (1 + Y) ≤ 26 / (13 + X ^ 2) := by
    apply (div_le_div_iff₀ hYden hXsqden).2
    nlinarith
  exact (sub_le_sub_right hcompare (1 / (1 + X))).trans
    (normalized_fourteen_le_fourteenPosCap hX)

/-- Fourteen-entry exponent-two absolute-coefficient cap. -/
lemma sum_abs_menuCoeff_two_le_fourteenCap {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 14) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) :
    (∑ a ∈ t, |SafeAgents.Rough.menuCoeff t 2 q a|) ≤ FourteenCap := by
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
    (A := A) (t := t) 14 (by norm_num) ht hcard hp hpsum
    (c := FourteenPosCap)
    (fun hX hXY => normalized_fourteen_le_fourteenPosCap_of_sq_sum_le hX hXY)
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
        2 * FourteenPosCap - 1 := hbound
    _ = FourteenCap := by norm_num [FourteenPosCap, FourteenCap]

/-- The fourteen-entry cap packaged as a finite menu-mean bound. -/
lemma menuMeanBound_fin_fourteen_two_fourteenCap :
    MenuMeanBound (Fin 14) 14 2 FourteenCap := by
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_two_le_fourteenCap ht hcard hq

/-- The fourteen-entry cap uniformly over all action types. -/
lemma universalMenuBound_fourteen_two_fourteenCap :
    UniversalMenuBound 14 2 FourteenCap := by
  classical
  intro Ar
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_two_le_fourteenCap ht hcard hq

/-- Upper bound for the sharp fourteen-entry exponent-two constant. -/
lemma sharpMenuConstant_fourteen_two_le_fourteenCap :
    sharpMenuConstant 14 2 ≤ FourteenCap :=
  sharpMenuConstant_le_of_bound (by norm_num) universalMenuBound_fourteen_two_fourteenCap

lemma FourteenPosCap_eq_explicit :
    FourteenPosCap = (33935136495464799769296677762672755503758681502059 / 25000000000000000000000000000000000000000000000000) := by rfl
lemma FourteenCap_eq_explicit :
    FourteenCap = (21435136495464799769296677762672755503758681502059 / 12500000000000000000000000000000000000000000000000) := by rfl

/-! ## A matching symmetric fourteen-entry witness -/

/-- Expansion of a finite sum over `Fin 14`. -/
lemma sum_univ_fourteen {M : Type} [AddCommMonoid M] (f : Fin 14 → M) :
    ∑ i, f i = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 + f 11 + f 12 + f 13 := by
  rw [Fin.sum_univ_castSucc,
    SafeAgents.Rough.Cap4.ThirteenTwoMergeM10.sum_univ_thirteen]
  rfl

/-- The symmetric fourteen-entry menu `(1, r, ..., r)`. -/
noncomputable def FourteenQOfTwo (r : ℝ) : Fin 14 → ℝ :=
  fun i => if i = 0 then 1 else r

lemma FourteenQOfTwo_pos {r : ℝ} (hr : 0 < r) : ∀ i, 0 < FourteenQOfTwo r i := by
  intro i
  fin_cases i <;> norm_num [FourteenQOfTwo, hr]

noncomputable def symDenFourteenTwo (r : ℝ) : ℝ := (r ^ 2 + 13) * (r + 13)
noncomputable def symZeroFourteenTwo (r : ℝ) : ℝ :=
  (r ^ 3 + 26 * r ^ 2 - 13 * r) / symDenFourteenTwo r
noncomputable def symOtherFourteenTwo (r : ℝ) : ℝ :=
  (-r ^ 2 + 2 * r + 13) / symDenFourteenTwo r
noncomputable def symValueFourteenTwo (r : ℝ) : ℝ :=
  (r ^ 3 + 39 * r ^ 2 - 39 * r - 169) / symDenFourteenTwo r

lemma symDenFourteenTwo_pos {r : ℝ} (hr : 0 < r) : 0 < symDenFourteenTwo r := by
  unfold symDenFourteenTwo
  positivity

/-- Exact formula for the exponent-two coefficients of the symmetric menu. -/
lemma menuCoeff_FourteenQOfTwo_apply {r : ℝ} (hr : 0 < r) (a : Fin 14) :
    menuCoeff (Finset.univ : Finset (Fin 14)) 2 (FourteenQOfTwo r) a =
      if a = 0 then symZeroFourteenTwo r else symOtherFourteenTwo r := by
  fin_cases a <;>
    norm_num [FourteenQOfTwo, symZeroFourteenTwo, symOtherFourteenTwo,
      symDenFourteenTwo, menuCoeff, menuDenWeight, menuNumWeight, sum_univ_fourteen,
      Real.rpow_neg, Real.rpow_neg_one, Real.rpow_natCast] <;>
    field_simp [hr.ne'] <;> ring

/-- In the one-positive/13-negative sign regime, the absolute sum is
`symValueFourteenTwo`. -/
lemma coeffSum_FourteenQOfTwo_of_five_le {r : ℝ} (hr : 5 ≤ r) :
    (∑ a : Fin 14, |menuCoeff (Finset.univ : Finset (Fin 14)) 2
      (FourteenQOfTwo r) a|) = symValueFourteenTwo r := by
  have hr0 : 0 < r := by linarith
  have hD := symDenFourteenTwo_pos hr0
  have hzeroNum : 0 ≤ r ^ 3 + 26 * r ^ 2 - 13 * r := by
    rw [show r ^ 3 + 26 * r ^ 2 - 13 * r =
      r * (r ^ 2 + 26 * r - 13) by ring]
    exact mul_nonneg hr0.le (by nlinarith)
  have hotherNum : -r ^ 2 + 2 * r + 13 ≤ 0 := by
    have hnon : 0 ≤ (r - 5) * (r + 3) := mul_nonneg (by linarith) (by linarith)
    nlinarith
  have hzero : 0 ≤ symZeroFourteenTwo r := div_nonneg hzeroNum hD.le
  have hother : symOtherFourteenTwo r ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg hotherNum hD.le
  have h0 : menuCoeff (Finset.univ : Finset (Fin 14)) 2 (FourteenQOfTwo r) 0 =
      symZeroFourteenTwo r := by
    simpa using menuCoeff_FourteenQOfTwo_apply hr0 0
  have h1 : menuCoeff (Finset.univ : Finset (Fin 14)) 2 (FourteenQOfTwo r) 1 =
      symOtherFourteenTwo r := by
    simpa using menuCoeff_FourteenQOfTwo_apply hr0 1
  have h2 : menuCoeff (Finset.univ : Finset (Fin 14)) 2 (FourteenQOfTwo r) 2 =
      symOtherFourteenTwo r := by
    simpa using menuCoeff_FourteenQOfTwo_apply hr0 2
  have h3 : menuCoeff (Finset.univ : Finset (Fin 14)) 2 (FourteenQOfTwo r) 3 =
      symOtherFourteenTwo r := by
    simpa using menuCoeff_FourteenQOfTwo_apply hr0 3
  have h4 : menuCoeff (Finset.univ : Finset (Fin 14)) 2 (FourteenQOfTwo r) 4 =
      symOtherFourteenTwo r := by
    simpa using menuCoeff_FourteenQOfTwo_apply hr0 4
  have h5 : menuCoeff (Finset.univ : Finset (Fin 14)) 2 (FourteenQOfTwo r) 5 =
      symOtherFourteenTwo r := by
    simpa using menuCoeff_FourteenQOfTwo_apply hr0 5
  have h6 : menuCoeff (Finset.univ : Finset (Fin 14)) 2 (FourteenQOfTwo r) 6 =
      symOtherFourteenTwo r := by
    simpa using menuCoeff_FourteenQOfTwo_apply hr0 6
  have h7 : menuCoeff (Finset.univ : Finset (Fin 14)) 2 (FourteenQOfTwo r) 7 =
      symOtherFourteenTwo r := by
    simpa using menuCoeff_FourteenQOfTwo_apply hr0 7
  have h8 : menuCoeff (Finset.univ : Finset (Fin 14)) 2 (FourteenQOfTwo r) 8 =
      symOtherFourteenTwo r := by
    simpa using menuCoeff_FourteenQOfTwo_apply hr0 8
  have h9 : menuCoeff (Finset.univ : Finset (Fin 14)) 2 (FourteenQOfTwo r) 9 =
      symOtherFourteenTwo r := by
    simpa using menuCoeff_FourteenQOfTwo_apply hr0 9
  have h10 : menuCoeff (Finset.univ : Finset (Fin 14)) 2 (FourteenQOfTwo r) 10 =
      symOtherFourteenTwo r := by
    simpa using menuCoeff_FourteenQOfTwo_apply hr0 10
  have h11 : menuCoeff (Finset.univ : Finset (Fin 14)) 2 (FourteenQOfTwo r) 11 =
      symOtherFourteenTwo r := by
    simpa using menuCoeff_FourteenQOfTwo_apply hr0 11
  have h12 : menuCoeff (Finset.univ : Finset (Fin 14)) 2 (FourteenQOfTwo r) 12 =
      symOtherFourteenTwo r := by
    simpa using menuCoeff_FourteenQOfTwo_apply hr0 12
  have h13 : menuCoeff (Finset.univ : Finset (Fin 14)) 2 (FourteenQOfTwo r) 13 =
      symOtherFourteenTwo r := by
    simpa using menuCoeff_FourteenQOfTwo_apply hr0 13
  rw [sum_univ_fourteen, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13]
  simp only [abs_of_nonneg hzero, abs_of_nonpos hother]
  unfold symValueFourteenTwo symZeroFourteenTwo symOtherFourteenTwo
  field_simp [hD.ne']
  ring

/-- Every point in the symmetric sign regime lower-bounds every sharp
constant with budget at least 14. -/
theorem FourteenQOfTwo_le_sharpMenuConstant {K : ℕ} (hK : 14 ≤ K)
    {r : ℝ} (hr : 5 ≤ r) :
    symValueFourteenTwo r ≤ sharpMenuConstant K 2 := by
  apply le_sharpMenuConstant_of_lowerBound (by norm_num : (1 : ℝ) ≤ 2)
  intro d hd
  have h14 : MenuMeanBound (Fin 14) 14 2 d :=
    SafeAgents.Rough.MenuNormalize.menuMeanBound_of_embedding (Fin.castLEEmb hK)
      (SafeAgents.Rough.MenuNormalize.menuMeanBound_mono_budget hK (hd (Fin K)))
  have hle := SafeAgents.Rough.Cap3.Bridge.coeffSum_le_of_menuMeanBound
    (t := (Finset.univ : Finset (Fin 14))) (by exact ⟨0, by simp⟩) (by simp)
    (q := FourteenQOfTwo r) (fun a _ => FourteenQOfTwo_pos (by linarith) a) h14
  rwa [coeffSum_FourteenQOfTwo_of_five_le hr] at hle

/-- The rational symmetric ratio `13 / scalarCenterFourteen`. -/
noncomputable def witnessRFourteen : ℝ := (6500000000000000000000000000000 / 482968547569249854996636516759)

/-- Exact absolute-coefficient-sum value at `witnessRFourteen`. -/
noncomputable def witnessValueFourteen : ℝ := (5871398835973411797673839417076928033687497893554231617115574174283278428484156052329366521 / 3423933664485685557263017446603909507660959153536255895020344825716721571515843947670633479)

lemma witnessRFourteen_eq_13_div_scalarCenterFourteen :
    witnessRFourteen = 13 / scalarCenterFourteen := by
  norm_num [witnessRFourteen, scalarCenterFourteen]

lemma witnessRFourteen_five_le : 5 ≤ witnessRFourteen := by
  norm_num [witnessRFourteen]

lemma symValueFourteenTwo_witnessRFourteen :
    symValueFourteenTwo witnessRFourteen = witnessValueFourteen := by
  norm_num [symValueFourteenTwo, symDenFourteenTwo, witnessRFourteen,
    witnessValueFourteen]

lemma coeffSum_witnessRFourteen :
    (∑ a : Fin 14, |menuCoeff (Finset.univ : Finset (Fin 14)) 2
      (FourteenQOfTwo witnessRFourteen) a|) = witnessValueFourteen := by
  rw [coeffSum_FourteenQOfTwo_of_five_le witnessRFourteen_five_le]
  exact symValueFourteenTwo_witnessRFourteen

theorem witnessValueFourteen_le_sharpMenuConstant {K : ℕ} (hK : 14 ≤ K) :
    witnessValueFourteen ≤ sharpMenuConstant K 2 := by
  have h := FourteenQOfTwo_le_sharpMenuConstant hK
    (r := witnessRFourteen) witnessRFourteen_five_le
  rwa [symValueFourteenTwo_witnessRFourteen] at h

/-- Near-optimal exact rational bracket for the fourteen-entry sharp constant. -/
theorem sharpMenuConstant_fourteen_two_bracket :
    witnessValueFourteen ≤ sharpMenuConstant 14 2 ∧
      sharpMenuConstant 14 2 ≤ FourteenCap :=
  ⟨witnessValueFourteen_le_sharpMenuConstant (by norm_num),
    sharpMenuConstant_fourteen_two_le_fourteenCap⟩

lemma fourteen_two_bracket_width_lt :
    0 < FourteenCap - witnessValueFourteen ∧
      FourteenCap - witnessValueFourteen < 1 / 10 ^ 30 := by
  constructor <;> norm_num [FourteenCap, witnessValueFourteen]

lemma fourteen_two_bracket_width_lt_1e20 :
    0 < FourteenCap - witnessValueFourteen ∧
      FourteenCap - witnessValueFourteen < 1 / 10 ^ 20 := by
  have h := fourteen_two_bracket_width_lt
  exact ⟨h.1, lt_trans h.2 (by norm_num)⟩

end SafeAgents.Rough.Cap4.FourteenTwoMergeM2
