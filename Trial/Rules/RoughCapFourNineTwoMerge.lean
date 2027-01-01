import Trial.Rules.RoughCapFourEightTwoMergeTight

/-!
# Nine-entry exponent-two cap by merging negative coefficients

For at most nine entries there are at most eight negative coefficients.
Cauchy--Schwarz and the general normalized merge reduce the absolute
coefficient sum to `16 / (8 + X²) - 1 / (1 + X)`.  The exact
square-plus-nonnegative-linear certificate below bounds this scalar envelope.
A rational symmetric witness gives a sharp-constant bracket of width below
`10⁻³⁰`.
-/

namespace SafeAgents.Rough.Cap4.NineTwoMergeM7

open scoped Real
open Finset Set
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.FiniteMenuCap
open SafeAgents.Rough.Cap3.SharpBudget
open SafeAgents.Rough.Cap3.Bridge

variable {A : Type} [DecidableEq A]

omit [DecidableEq A] in
/-- The general-K normalized nonnegative-coefficient merge. -/
lemma sum_abs_normalized_two_le_of_scalar_of_card_le
    (K : ℕ) (hK : 1 ≤ K) {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ K) {p : A → ℝ} (hp : ∀ a ∈ t, 0 < p a)
    (hpsum : ∑ a ∈ t, p a = 1) {c : ℝ}
    (hscalar : ∀ {X Y : ℝ}, 0 ≤ X →
      X ^ 2 ≤ ((K - 1 : ℕ) : ℝ) * Y →
        2 / (1 + Y) - 1 / (1 + X) ≤ c) :
    (∑ a ∈ t, |2 * ((p a) ^ 2 / (∑ b ∈ t, (p b) ^ 2)) - p a|) ≤
      2 * c - 1 := by
  refine SafeAgents.Rough.Cap4.SixTwoMergedNearOptimal.M7.sum_abs_normalized_two_le_of_scalar_of_card_le_succ
    (K - 1) ht (by omega) hp hpsum ?_
  intro X Y hX hXY
  exact hscalar hX hXY

/-- Positive scalar cap for the nine-entry envelope. -/
noncomputable def ninePosCap : ℝ := 6485925240057583132587400902549 / 5000000000000000000000000000000

/-- Absolute-coefficient cap for nine entries at exponent two. -/
noncomputable def nineCap : ℝ := 3985925240057583132587400902549 / 2500000000000000000000000000000

/-- Center of the square in the exact scalar certificate. -/
noncomputable def scalarCenter : ℝ := 37441221952161879385525014847 / 50000000000000000000000000000

/-- Linear factor multiplying the square in the scalar certificate. -/
noncomputable def scalarSquareLinear : ℝ := 529989097479564367235003049764519123752046232051344425145003 / 125000000000000000000000000000000000000000000000000000000000

/-- Remaining nonnegative linear coefficient in the scalar certificate. -/
noncomputable def scalarLinearCoeff : ℝ := 48092682826534835853776865144676947386612132924885108578623 / 12500000000000000000000000000000000000000000000000000000000000000000000000000000000000000

/-- Remaining positive constant in the scalar certificate. -/
noncomputable def scalarConstant : ℝ := 191773447806845192930190248699480328846335845568199315796218047693212022280053619394773 / 312500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

/-- Exact square-plus-nonnegative-linear certificate on `X ≥ 0`. -/
lemma normalized_nine_le_ninePosCap {X : ℝ} (hX : 0 ≤ X) :
    16 / (8 + X ^ 2) - 1 / (1 + X) ≤ ninePosCap := by
  have hXden : 0 < 1 + X := by linarith
  have hXsqden : 0 < 8 + X ^ 2 := by positivity
  have hden : 0 < (8 + X ^ 2) * (1 + X) := mul_pos hXsqden hXden
  have hg : 16 / (8 + X ^ 2) - 1 / (1 + X) =
      (-X ^ 2 + 16 * X + 8) / ((8 + X ^ 2) * (1 + X)) := by
    field_simp [hXden.ne', hXsqden.ne']
    ring
  rw [hg, div_le_iff₀ hden]
  have hfac : 0 ≤ ninePosCap * X + scalarSquareLinear := by
    have hmul : 0 ≤ ninePosCap * X :=
      mul_nonneg (by norm_num [ninePosCap]) hX
    have hq : 0 ≤ scalarSquareLinear := by norm_num [scalarSquareLinear]
    linarith
  have hprod : 0 ≤ (ninePosCap * X + scalarSquareLinear) *
      (X - scalarCenter) ^ 2 := mul_nonneg hfac (sq_nonneg _)
  have hlin : 0 ≤ scalarLinearCoeff * X :=
    mul_nonneg (by norm_num [scalarLinearCoeff]) hX
  have hconst : 0 ≤ scalarConstant := by norm_num [scalarConstant]
  have hid : ninePosCap * ((8 + X ^ 2) * (1 + X)) -
      (-X ^ 2 + 16 * X + 8) =
      (ninePosCap * X + scalarSquareLinear) * (X - scalarCenter) ^ 2 +
        scalarLinearCoeff * X + scalarConstant := by
    simp only [ninePosCap, scalarSquareLinear, scalarCenter,
      scalarLinearCoeff, scalarConstant]
    ring
  have hP : 0 ≤ ninePosCap * ((8 + X ^ 2) * (1 + X)) -
      (-X ^ 2 + 16 * X + 8) := by
    rw [hid]
    exact add_nonneg (add_nonneg hprod hlin) hconst
  linarith

/-- Cauchy reduction for the nine-entry scalar envelope. -/
lemma normalized_nine_le_ninePosCap_of_sq_sum_le {X Y : ℝ}
    (hX : 0 ≤ X) (hXY : X ^ 2 ≤ 8 * Y) :
    2 / (1 + Y) - 1 / (1 + X) ≤ ninePosCap := by
  have hY : 0 ≤ Y := by nlinarith [sq_nonneg X]
  have hYden : 0 < 1 + Y := by linarith
  have hXsqden : 0 < 8 + X ^ 2 := by positivity
  have hcompare : 2 / (1 + Y) ≤ 16 / (8 + X ^ 2) := by
    apply (div_le_div_iff₀ hYden hXsqden).2
    nlinarith
  exact (sub_le_sub_right hcompare (1 / (1 + X))).trans
    (normalized_nine_le_ninePosCap hX)

/-- Nine-entry exponent-two absolute-coefficient cap. -/
lemma sum_abs_menuCoeff_two_le_nineCap {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 9) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) :
    (∑ a ∈ t, |SafeAgents.Rough.menuCoeff t 2 q a|) ≤ nineCap := by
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
  have hbound := sum_abs_normalized_two_le_of_scalar_of_card_le
    (A := A) (t := t) 9 (by norm_num) ht hcard hp hpsum
    (c := ninePosCap)
    (fun hX hXY => normalized_nine_le_ninePosCap_of_sq_sum_le hX hXY)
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
        2 * ninePosCap - 1 := hbound
    _ = nineCap := by norm_num [ninePosCap, nineCap]

/-- The nine-entry cap packaged as a finite menu-mean bound. -/
lemma menuMeanBound_fin_nine_two_nineCap :
    MenuMeanBound (Fin 9) 9 2 nineCap := by
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_two_le_nineCap ht hcard hq

/-- The nine-entry cap uniformly over all action types. -/
lemma universalMenuBound_nine_two_nineCap :
    UniversalMenuBound 9 2 nineCap := by
  classical
  intro Ar
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_two_le_nineCap ht hcard hq

/-- Upper bound for the sharp nine-entry exponent-two constant. -/
lemma sharpMenuConstant_nine_two_le_nineCap :
    sharpMenuConstant 9 2 ≤ nineCap :=
  sharpMenuConstant_le_of_bound (by norm_num) universalMenuBound_nine_two_nineCap

lemma ninePosCap_eq_explicit : ninePosCap = 6485925240057583132587400902549 / 5000000000000000000000000000000 := by rfl
lemma nineCap_eq_explicit : nineCap = 3985925240057583132587400902549 / 2500000000000000000000000000000 := by rfl

/-! ## A matching symmetric nine-entry witness -/

/-- Expansion of a finite sum over `Fin 9`. -/
lemma sum_univ_nine {M : Type} [AddCommMonoid M] (f : Fin 9 → M) :
    ∑ i, f i = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 := by
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_eight]
  rfl

/-- The symmetric nine-entry menu `(1, r, ..., r)`. -/
noncomputable def nineQOfTwo (r : ℝ) : Fin 9 → ℝ :=
  fun i => if i = 0 then 1 else r

lemma nineQOfTwo_pos {r : ℝ} (hr : 0 < r) : ∀ i, 0 < nineQOfTwo r i := by
  intro i
  fin_cases i <;> norm_num [nineQOfTwo, hr]

noncomputable def symDenNineTwo (r : ℝ) : ℝ := (r ^ 2 + 8) * (r + 8)
noncomputable def symZeroNineTwo (r : ℝ) : ℝ :=
  (r ^ 3 + 16 * r ^ 2 - 8 * r) / symDenNineTwo r
noncomputable def symOtherNineTwo (r : ℝ) : ℝ :=
  (-r ^ 2 + 2 * r + 8) / symDenNineTwo r
noncomputable def symValueNineTwo (r : ℝ) : ℝ :=
  (r ^ 3 + 24 * r ^ 2 - 24 * r - 64) / symDenNineTwo r

lemma symDenNineTwo_pos {r : ℝ} (hr : 0 < r) : 0 < symDenNineTwo r := by
  unfold symDenNineTwo
  positivity

/-- Exact formula for the exponent-two coefficients of the symmetric menu. -/
lemma menuCoeff_nineQOfTwo_apply {r : ℝ} (hr : 0 < r) (a : Fin 9) :
    menuCoeff (Finset.univ : Finset (Fin 9)) 2 (nineQOfTwo r) a =
      if a = 0 then symZeroNineTwo r else symOtherNineTwo r := by
  fin_cases a <;>
    norm_num [nineQOfTwo, symZeroNineTwo, symOtherNineTwo, symDenNineTwo,
      menuCoeff, menuDenWeight, menuNumWeight, sum_univ_nine,
      Real.rpow_neg, Real.rpow_neg_one, Real.rpow_natCast] <;>
    field_simp [hr.ne'] <;> ring

/-- In the one-positive/eight-negative sign regime, the absolute sum is
`symValueNineTwo`. -/
lemma coeffSum_nineQOfTwo_of_five_le {r : ℝ} (hr : 5 ≤ r) :
    (∑ a : Fin 9, |menuCoeff (Finset.univ : Finset (Fin 9)) 2
      (nineQOfTwo r) a|) = symValueNineTwo r := by
  have hr0 : 0 < r := by linarith
  have hD := symDenNineTwo_pos hr0
  have hzeroNum : 0 ≤ r ^ 3 + 16 * r ^ 2 - 8 * r := by
    rw [show r ^ 3 + 16 * r ^ 2 - 8 * r = r * (r ^ 2 + 16 * r - 8) by ring]
    exact mul_nonneg hr0.le (by nlinarith)
  have hotherNum : -r ^ 2 + 2 * r + 8 ≤ 0 := by
    have hnon : 0 ≤ (r - 5) * r := mul_nonneg (by linarith) (by linarith)
    nlinarith
  have hzero : 0 ≤ symZeroNineTwo r := div_nonneg hzeroNum hD.le
  have hother : symOtherNineTwo r ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg hotherNum hD.le
  have h0 : menuCoeff (Finset.univ : Finset (Fin 9)) 2 (nineQOfTwo r) 0 =
      symZeroNineTwo r := by
    simpa using menuCoeff_nineQOfTwo_apply hr0 0
  have h1 : menuCoeff (Finset.univ : Finset (Fin 9)) 2
      (nineQOfTwo r) 1 = symOtherNineTwo r := by
    simpa using menuCoeff_nineQOfTwo_apply hr0 1
  have h2 : menuCoeff (Finset.univ : Finset (Fin 9)) 2
      (nineQOfTwo r) 2 = symOtherNineTwo r := by
    simpa using menuCoeff_nineQOfTwo_apply hr0 2
  have h3 : menuCoeff (Finset.univ : Finset (Fin 9)) 2
      (nineQOfTwo r) 3 = symOtherNineTwo r := by
    simpa using menuCoeff_nineQOfTwo_apply hr0 3
  have h4 : menuCoeff (Finset.univ : Finset (Fin 9)) 2
      (nineQOfTwo r) 4 = symOtherNineTwo r := by
    simpa using menuCoeff_nineQOfTwo_apply hr0 4
  have h5 : menuCoeff (Finset.univ : Finset (Fin 9)) 2
      (nineQOfTwo r) 5 = symOtherNineTwo r := by
    simpa using menuCoeff_nineQOfTwo_apply hr0 5
  have h6 : menuCoeff (Finset.univ : Finset (Fin 9)) 2
      (nineQOfTwo r) 6 = symOtherNineTwo r := by
    simpa using menuCoeff_nineQOfTwo_apply hr0 6
  have h7 : menuCoeff (Finset.univ : Finset (Fin 9)) 2
      (nineQOfTwo r) 7 = symOtherNineTwo r := by
    simpa using menuCoeff_nineQOfTwo_apply hr0 7
  have h8 : menuCoeff (Finset.univ : Finset (Fin 9)) 2
      (nineQOfTwo r) 8 = symOtherNineTwo r := by
    simpa using menuCoeff_nineQOfTwo_apply hr0 8
  rw [sum_univ_nine, h0, h1, h2, h3, h4, h5, h6, h7, h8,
    abs_of_nonneg hzero, abs_of_nonpos hother]
  unfold symValueNineTwo symZeroNineTwo symOtherNineTwo
  field_simp [hD.ne']
  ring

/-- Every point in the symmetric sign regime lower-bounds every sharp
constant with budget at least nine. -/
theorem nineQOfTwo_le_sharpMenuConstant {K : ℕ} (hK : 9 ≤ K)
    {r : ℝ} (hr : 5 ≤ r) :
    symValueNineTwo r ≤ sharpMenuConstant K 2 := by
  apply le_sharpMenuConstant_of_lowerBound (by norm_num : (1 : ℝ) ≤ 2)
  intro d hd
  have h9 : MenuMeanBound (Fin 9) 9 2 d :=
    SafeAgents.Rough.MenuNormalize.menuMeanBound_of_embedding (Fin.castLEEmb hK)
      (SafeAgents.Rough.MenuNormalize.menuMeanBound_mono_budget hK (hd (Fin K)))
  have hle := SafeAgents.Rough.Cap3.Bridge.coeffSum_le_of_menuMeanBound
    (t := (Finset.univ : Finset (Fin 9))) (by exact ⟨0, by simp⟩) (by simp)
    (q := nineQOfTwo r) (fun a _ => nineQOfTwo_pos (by linarith) a) h9
  rwa [coeffSum_nineQOfTwo_of_five_le hr] at hle

/-- The rational symmetric ratio `8 / scalarCenter`. -/
noncomputable def witnessR : ℝ := 400000000000000000000000000000 / 37441221952161879385525014847

/-- Exact absolute-coefficient-sum value at `witnessR`. -/
noncomputable def witnessValue : ℝ := 331523306484423921409030823044694165855235926871172130820624629453805082507634783352953 / 207933720854003355192193563164142471932826605364610419919275370546194917492365216647047

lemma witnessR_eq_eight_div_scalarCenter : witnessR = 8 / scalarCenter := by
  norm_num [witnessR, scalarCenter]

lemma witnessR_five_le : 5 ≤ witnessR := by
  norm_num [witnessR]

lemma symValue_witnessR : symValueNineTwo witnessR = witnessValue := by
  norm_num [symValueNineTwo, symDenNineTwo, witnessR, witnessValue]

lemma coeffSum_witnessR :
    (∑ a : Fin 9, |menuCoeff (Finset.univ : Finset (Fin 9)) 2
      (nineQOfTwo witnessR) a|) = witnessValue := by
  rw [coeffSum_nineQOfTwo_of_five_le witnessR_five_le]
  exact symValue_witnessR

theorem witnessValue_le_sharpMenuConstant {K : ℕ} (hK : 9 ≤ K) :
    witnessValue ≤ sharpMenuConstant K 2 := by
  have h := nineQOfTwo_le_sharpMenuConstant hK (r := witnessR) witnessR_five_le
  rwa [symValue_witnessR] at h

/-- Near-optimal exact rational bracket for the nine-entry sharp constant. -/
theorem sharpMenuConstant_nine_two_bracket :
    witnessValue ≤ sharpMenuConstant 9 2 ∧
      sharpMenuConstant 9 2 ≤ nineCap :=
  ⟨witnessValue_le_sharpMenuConstant (by norm_num),
    sharpMenuConstant_nine_two_le_nineCap⟩

lemma nine_two_bracket_width_lt :
    0 < nineCap - witnessValue ∧ nineCap - witnessValue < 1 / 10 ^ 30 := by
  constructor <;> norm_num [nineCap, witnessValue]

/-- Strict eight/nine separation at exponent two. -/
lemma eightCap_lt_nineWitnessValue :
    SafeAgents.Rough.Cap4.EightTwoMergeM8.eightCap < witnessValue := by
  norm_num [SafeAgents.Rough.Cap4.EightTwoMergeM8.eightCap, witnessValue]

theorem sharpMenuConstant_eight_two_lt_nine :
    sharpMenuConstant 8 2 < sharpMenuConstant 9 2 :=
  (SafeAgents.Rough.Cap4.EightTwoMergeM8.sharpMenuConstant_eight_two_le_eightCap.trans_lt
    eightCap_lt_nineWitnessValue).trans_le
      (witnessValue_le_sharpMenuConstant (K := 9) (by norm_num))

end SafeAgents.Rough.Cap4.NineTwoMergeM7
