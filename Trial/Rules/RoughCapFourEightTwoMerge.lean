import Trial.Rules.RoughCapFourSevenTwoMerge

/-!
# A near-optimal eight-entry exponent-two cap

The general cardinality merge reduces the eight-entry problem to the scalar
Envelope `14 / (7 + X²) - 1 / (1 + X)` on `X ≥ 0`.  The exact square-plus-linear
certificate below bounds that envelope by `eightPosCap`.  A symmetric
one-versus-seven menu supplies the matching lower witness.
-/

namespace SafeAgents.Rough.Cap4.EightTwoMergeM7

open scoped Real
open Finset Set
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.FiniteMenuCap
open SafeAgents.Rough.Cap3.SharpBudget
open SafeAgents.Rough.Cap3.Bridge

variable {A : Type} [DecidableEq A]

/-- Positive scalar cap for the eight-entry envelope. -/
noncomputable def eightPosCap : ℝ := 3202327058793263 / 2500000000000000

/-- Absolute-coefficient cap for eight entries at exponent two. -/
noncomputable def eightCap : ℝ := 1952327058793263 / 1250000000000000

/-- Center of the square in the exact scalar certificate. -/
noncomputable def eightScalarCenter : ℝ :=
  434805645808573 / 625000000000000

/-- Linear factor multiplying the square in the scalar certificate. -/
noncomputable def eightScalarSquareLinear : ℝ :=
  3174367090761767524779280043699 / 781250000000000000000000000000

/-- Remaining nonnegative linear coefficient in the scalar certificate. -/
noncomputable def eightScalarLinearCoeff : ℝ :=
  3108415443998204523550886494581 /
    976562500000000000000000000000000000000000000

/-- Remaining positive constant in the scalar certificate. -/
noncomputable def eightScalarConstant : ℝ :=
  662492237342045994705154297010998614890719029 /
    305175781250000000000000000000000000000000000000000000000000

/-- Exact square-plus-nonnegative-linear certificate for the eight-entry
scalar envelope.  Every coefficient on the right is nonnegative on `X ≥ 0`. -/
lemma normalized_eight_le_eightPosCap {X : ℝ} (hX : 0 ≤ X) :
    14 / (7 + X ^ 2) - 1 / (1 + X) ≤ eightPosCap := by
  have hXden : 0 < 1 + X := by linarith
  have hXsqden : 0 < 7 + X ^ 2 := by positivity
  have hden : 0 < (7 + X ^ 2) * (1 + X) := mul_pos hXsqden hXden
  have hg : 14 / (7 + X ^ 2) - 1 / (1 + X) =
      (-X ^ 2 + 14 * X + 7) / ((7 + X ^ 2) * (1 + X)) := by
    field_simp [hXden.ne', hXsqden.ne']
    ring
  rw [hg, div_le_iff₀ hden]
  have hfac : 0 ≤ eightPosCap * X + eightScalarSquareLinear := by
    have hmul : 0 ≤ eightPosCap * X :=
      mul_nonneg (by norm_num [eightPosCap]) hX
    have hq : 0 ≤ eightScalarSquareLinear := by
      norm_num [eightScalarSquareLinear]
    linarith
  have hprod : 0 ≤ (eightPosCap * X + eightScalarSquareLinear) *
      (X - eightScalarCenter) ^ 2 := mul_nonneg hfac (sq_nonneg _)
  have hlin : 0 ≤ eightScalarLinearCoeff * X :=
    mul_nonneg (by norm_num [eightScalarLinearCoeff]) hX
  have hconst : 0 ≤ eightScalarConstant := by
    norm_num [eightScalarConstant]
  have hid : eightPosCap * ((7 + X ^ 2) * (1 + X)) -
      (-X ^ 2 + 14 * X + 7) =
      (eightPosCap * X + eightScalarSquareLinear) *
          (X - eightScalarCenter) ^ 2 +
        eightScalarLinearCoeff * X + eightScalarConstant := by
    simp only [eightPosCap, eightScalarSquareLinear, eightScalarCenter,
      eightScalarLinearCoeff, eightScalarConstant]
    ring
  have hP : 0 ≤ eightPosCap * ((7 + X ^ 2) * (1 + X)) -
      (-X ^ 2 + 14 * X + 7) := by
    rw [hid]
    exact add_nonneg (add_nonneg hprod hlin) hconst
  linarith

/-- Cauchy reduction for the eight-entry scalar envelope. -/
lemma normalized_eight_le_eightPosCap_of_sq_sum_le {X Y : ℝ}
    (hX : 0 ≤ X) (hXY : X ^ 2 ≤ 7 * Y) :
    2 / (1 + Y) - 1 / (1 + X) ≤ eightPosCap := by
  have hY : 0 ≤ Y := by nlinarith [sq_nonneg X]
  have hYden : 0 < 1 + Y := by linarith
  have hXsqden : 0 < 7 + X ^ 2 := by positivity
  have hcompare : 2 / (1 + Y) ≤ 14 / (7 + X ^ 2) := by
    apply (div_le_div_iff₀ hYden hXsqden).2
    nlinarith
  exact (sub_le_sub_right hcompare (1 / (1 + X))).trans
    (normalized_eight_le_eightPosCap hX)

/-- Eight-entry exponent-two absolute-coefficient cap. -/
lemma sum_abs_menuCoeff_two_le_eightCap {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 8) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) :
    (∑ a ∈ t, |SafeAgents.Rough.menuCoeff t 2 q a|) ≤ eightCap := by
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
  have hbound :=
    SafeAgents.Rough.Cap4.SevenTwoMergeM7.sum_abs_normalized_two_le_of_scalar_of_card_le
      (A := A) (t := t) 8 (by norm_num) ht hcard hp hpsum
      (c := eightPosCap)
      (fun hX hXY => normalized_eight_le_eightPosCap_of_sq_sum_le hX hXY)
  have hsumEq : (∑ a ∈ t, |SafeAgents.Rough.menuCoeff t 2 q a|) =
      ∑ a ∈ t, |2 * ((p a) ^ 2 / (∑ b ∈ t, (p b) ^ 2)) - p a| := by
    apply sum_congr rfl
    intro a ha
    rw [SafeAgents.Rough.Cap4.FiveTwoMergedPositive.M10.menuCoeff_two_eq_normalized_p
      ht hq ha]
    dsimp [p, Z1]
    ring
  rw [hsumEq]
  calc
    (∑ a ∈ t, |2 * ((p a) ^ 2 / (∑ b ∈ t, (p b) ^ 2)) - p a|) ≤
        2 * eightPosCap - 1 := hbound
    _ = eightCap := by norm_num [eightPosCap, eightCap]

/-- The eight-entry cap packaged as a finite menu-mean bound. -/
lemma menuMeanBound_fin_eight_two_eightCap :
    MenuMeanBound (Fin 8) 8 2 eightCap := by
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_two_le_eightCap ht hcard hq

/-- The eight-entry cap uniformly over all action types. -/
lemma universalMenuBound_eight_two_eightCap :
    UniversalMenuBound 8 2 eightCap := by
  classical
  intro Ar
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_two_le_eightCap ht hcard hq

/-- Upper bound for the sharp eight-entry exponent-two constant. -/
lemma sharpMenuConstant_eight_two_le_eightCap :
    sharpMenuConstant 8 2 ≤ eightCap :=
  sharpMenuConstant_le_of_bound (by norm_num) universalMenuBound_eight_two_eightCap

/-- Exact rational form of the positive scalar cap. -/
lemma eightPosCap_eq_explicit :
    eightPosCap = 3202327058793263 / 2500000000000000 := by rfl

/-- Exact rational form of the absolute-coefficient cap. -/
lemma eightCap_eq_explicit :
    eightCap = 1952327058793263 / 1250000000000000 := by rfl

/-! ## A matching symmetric eight-entry witness -/

/-- The symmetric eight-entry menu `(1, r, r, r, r, r, r, r)`. -/
noncomputable def eightQOfTwo (r : ℝ) : Fin 8 → ℝ :=
  fun i => if i = 0 then 1 else r

lemma eightQOfTwo_pos {r : ℝ} (hr : 0 < r) : ∀ i, 0 < eightQOfTwo r i := by
  intro i
  fin_cases i <;> norm_num [eightQOfTwo, hr]

/-- Common denominator of the exponent-two symmetric coefficients. -/
noncomputable def symDenEightTwo (r : ℝ) : ℝ := (r ^ 2 + 7) * (r + 7)

/-- Distinguished exponent-two coefficient on the eight-entry symmetric menu. -/
noncomputable def symZeroEightTwo (r : ℝ) : ℝ :=
  (r ^ 3 + 14 * r ^ 2 - 7 * r) / symDenEightTwo r

/-- Common value of the other seven exponent-two coefficients. -/
noncomputable def symOtherEightTwo (r : ℝ) : ℝ :=
  (-r ^ 2 + 2 * r + 7) / symDenEightTwo r

/-- Absolute coefficient sum in the one-positive/seven-negative sign regime. -/
noncomputable def symValueEightTwo (r : ℝ) : ℝ :=
  (r ^ 3 + 21 * r ^ 2 - 21 * r - 49) / symDenEightTwo r

lemma symDenEightTwo_pos {r : ℝ} (hr : 0 < r) : 0 < symDenEightTwo r := by
  unfold symDenEightTwo
  positivity

/-- Exact formula for the exponent-two coefficients of the symmetric menu. -/
lemma menuCoeff_eightQOfTwo_apply {r : ℝ} (hr : 0 < r) (a : Fin 8) :
    menuCoeff (Finset.univ : Finset (Fin 8)) 2 (eightQOfTwo r) a =
      if a = 0 then symZeroEightTwo r else symOtherEightTwo r := by
  fin_cases a <;>
    norm_num [eightQOfTwo, symZeroEightTwo, symOtherEightTwo, symDenEightTwo,
      menuCoeff, menuDenWeight, menuNumWeight, Fin.sum_univ_eight,
      Real.rpow_neg, Real.rpow_neg_one, Real.rpow_natCast] <;>
    field_simp [hr.ne'] <;> ring

/-- On `r ≥ 4`, the distinguished coefficient is nonnegative and all seven
other coefficients are nonpositive; their absolute sum is `symValueEightTwo`. -/
lemma coeffSum_eightQOfTwo_of_four_le {r : ℝ} (hr : 4 ≤ r) :
    (∑ a : Fin 8, |menuCoeff (Finset.univ : Finset (Fin 8)) 2
      (eightQOfTwo r) a|) = symValueEightTwo r := by
  have hr0 : 0 < r := by linarith
  have hD := symDenEightTwo_pos hr0
  have hzeroNum : 0 ≤ r ^ 3 + 14 * r ^ 2 - 7 * r := by
    rw [show r ^ 3 + 14 * r ^ 2 - 7 * r = r * (r ^ 2 + 14 * r - 7) by ring]
    exact mul_nonneg hr0.le (by nlinarith)
  have hotherNum : -r ^ 2 + 2 * r + 7 ≤ 0 := by
    have hnon : 0 ≤ (r - 4) * r := mul_nonneg (by linarith) (by linarith)
    nlinarith
  have hzero : 0 ≤ symZeroEightTwo r := div_nonneg hzeroNum hD.le
  have hother : symOtherEightTwo r ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg hotherNum hD.le
  have h0 : menuCoeff (Finset.univ : Finset (Fin 8)) 2 (eightQOfTwo r) 0 =
      symZeroEightTwo r := by
    simpa using menuCoeff_eightQOfTwo_apply hr0 0
  have h1 : menuCoeff (Finset.univ : Finset (Fin 8)) 2 (eightQOfTwo r) 1 =
      symOtherEightTwo r := by
    simpa using menuCoeff_eightQOfTwo_apply hr0 1
  have h2 : menuCoeff (Finset.univ : Finset (Fin 8)) 2 (eightQOfTwo r) 2 =
      symOtherEightTwo r := by
    simpa using menuCoeff_eightQOfTwo_apply hr0 2
  have h3 : menuCoeff (Finset.univ : Finset (Fin 8)) 2 (eightQOfTwo r) 3 =
      symOtherEightTwo r := by
    simpa using menuCoeff_eightQOfTwo_apply hr0 3
  have h4 : menuCoeff (Finset.univ : Finset (Fin 8)) 2 (eightQOfTwo r) 4 =
      symOtherEightTwo r := by
    simpa using menuCoeff_eightQOfTwo_apply hr0 4
  have h5 : menuCoeff (Finset.univ : Finset (Fin 8)) 2 (eightQOfTwo r) 5 =
      symOtherEightTwo r := by
    simpa using menuCoeff_eightQOfTwo_apply hr0 5
  have h6 : menuCoeff (Finset.univ : Finset (Fin 8)) 2 (eightQOfTwo r) 6 =
      symOtherEightTwo r := by
    simpa using menuCoeff_eightQOfTwo_apply hr0 6
  have h7 : menuCoeff (Finset.univ : Finset (Fin 8)) 2 (eightQOfTwo r) 7 =
      symOtherEightTwo r := by
    simpa using menuCoeff_eightQOfTwo_apply hr0 7
  rw [Fin.sum_univ_eight, h0, h1, h2, h3, h4, h5, h6, h7,
    abs_of_nonneg hzero, abs_of_nonpos hother]
  unfold symValueEightTwo symZeroEightTwo symOtherEightTwo
  field_simp [hD.ne']
  ring

/-- Every point in the symmetric sign regime gives a lower bound for the
sharp constant at every budget at least eight. -/
theorem eightQOfTwo_le_sharpMenuConstant {K : ℕ} (hK : 8 ≤ K)
    {r : ℝ} (hr : 4 ≤ r) :
    symValueEightTwo r ≤ sharpMenuConstant K 2 := by
  apply le_sharpMenuConstant_of_lowerBound (by norm_num : (1 : ℝ) ≤ 2)
  intro d hd
  have h8 : MenuMeanBound (Fin 8) 8 2 d :=
    SafeAgents.Rough.MenuNormalize.menuMeanBound_of_embedding (Fin.castLEEmb hK)
      (SafeAgents.Rough.MenuNormalize.menuMeanBound_mono_budget hK (hd (Fin K)))
  have hle := SafeAgents.Rough.Cap3.Bridge.coeffSum_le_of_menuMeanBound
    (t := (Finset.univ : Finset (Fin 8))) (by exact ⟨0, by simp⟩) (by simp)
    (q := eightQOfTwo r) (fun a _ => eightQOfTwo_pos (by linarith) a) h8
  rwa [coeffSum_eightQOfTwo_of_four_le hr] at hle

/-- The rational symmetric ratio `7 / eightScalarCenter`. -/
noncomputable def eightWitnessR : ℝ := 4375000000000000 / 434805645808573

/-- Exact absolute-coefficient-sum value at `eightWitnessR`. -/
noncomputable def eightWitnessValue : ℝ :=
  4839066938451280968430271814087296887111371483 /
    3098268625546223425016027815501453112888628517

lemma eightWitnessR_eq_seven_div_scalarCenter :
    eightWitnessR = 7 / eightScalarCenter := by
  norm_num [eightWitnessR, eightScalarCenter]

lemma eightWitnessR_four_le : 4 ≤ eightWitnessR := by
  norm_num [eightWitnessR]

lemma symValue_eightWitnessR : symValueEightTwo eightWitnessR = eightWitnessValue := by
  norm_num [symValueEightTwo, symDenEightTwo, eightWitnessR, eightWitnessValue]

/-- Exact rational absolute-coefficient-sum certificate at `eightWitnessR`. -/
lemma coeffSum_eightWitnessR :
    (∑ a : Fin 8, |menuCoeff (Finset.univ : Finset (Fin 8)) 2
      (eightQOfTwo eightWitnessR) a|) = eightWitnessValue := by
  rw [coeffSum_eightQOfTwo_of_four_le eightWitnessR_four_le]
  exact symValue_eightWitnessR

/-- The symmetric witness lower-bounds every sharp constant with `K ≥ 8`. -/
theorem eightWitnessValue_le_sharpMenuConstant {K : ℕ} (hK : 8 ≤ K) :
    eightWitnessValue ≤ sharpMenuConstant K 2 := by
  have h := eightQOfTwo_le_sharpMenuConstant hK (r := eightWitnessR)
    eightWitnessR_four_le
  rwa [symValue_eightWitnessR] at h

/-- Near-optimal exact rational bracket for the eight-entry sharp constant. -/
theorem sharpMenuConstant_eight_two_bracket :
    eightWitnessValue ≤ sharpMenuConstant 8 2 ∧
      sharpMenuConstant 8 2 ≤ eightCap :=
  ⟨eightWitnessValue_le_sharpMenuConstant (by norm_num),
    sharpMenuConstant_eight_two_le_eightCap⟩

/-- Exact width of the eight-entry witness/cap bracket. -/
lemma eight_two_bracket_width :
    eightCap - eightWitnessValue =
      2676541059253073486914729712841188885109280971 /
        3872835781932779281270034769376816391110785646250000000000000 := by
  norm_num [eightCap, eightWitnessValue]

/-- The bracket width is positive and below `10⁻¹⁵`. -/
lemma eight_two_bracket_width_lt :
    0 < eightCap - eightWitnessValue ∧
      eightCap - eightWitnessValue < 1 / 10 ^ 15 := by
  constructor <;> norm_num [eightCap, eightWitnessValue]

end SafeAgents.Rough.Cap4.EightTwoMergeM7
