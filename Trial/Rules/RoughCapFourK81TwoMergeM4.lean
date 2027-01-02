import Trial.Rules.RoughCapFourTenTwoMerge

/-!
# Eighty-one-entry exponent-two cap by merging negative coefficients

For at most eighty-one entries there are at most eighty negative
coefficients.  Cauchy--Schwarz and the general normalized merge reduce the
absolute coefficient sum to `160 / (80 + X²) - 1 / (1 + X)`.  The exact
square-plus-nonnegative-linear certificate below bounds this scalar envelope.
A rational symmetric witness gives a bracket of width below `10⁻⁶¹`.

All constants are exact rational numbers; the certificate itself needs no
numerical approximation.  The maximizing critical point is the positive root
near `2.198416553595` of `X⁴ - 320X³ - 480X² - 320X + 6400 = 0`;
`scalarCenterEightyOne` is the least multiple of `10⁻⁶²` above that root,
and `EightyOnePosCap` is the least multiple of `10⁻⁶¹` above the envelope
value at that center, so both residual coefficients in the certificate are
nonnegative.  The matching symmetric witness is taken at
`r = 80 / scalarCenterEightyOne`.
-/

namespace SafeAgents.Rough.Cap4.EightyOneTwoMergeM4

open scoped Real
open Finset Set
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.FiniteMenuCap
open SafeAgents.Rough.Cap3.SharpBudget
open SafeAgents.Rough.Cap3.Bridge

variable {A : Type} [DecidableEq A]

/-! ## Exponent-two upper bound for `K = 81` -/

/-- Positive scalar cap for the eighty-one-entry envelope. -/
noncomputable def EightyOnePosCap : ℝ := (1966753744533775588601540019111855478554678245533676038196687 / 1250000000000000000000000000000000000000000000000000000000000)

/-- Absolute-coefficient cap for eighty-one entries at exponent two. -/
noncomputable def EightyOneCap : ℝ := (1341753744533775588601540019111855478554678245533676038196687 / 625000000000000000000000000000000000000000000000000000000000)

/-- Center of the square in the exact scalar certificate. -/
noncomputable def scalarCenterEightyOne : ℝ := (219841655359547469478810477472505878979007488484546028373266671 / 100000000000000000000000000000000000000000000000000000000000000)

/-- Linear factor multiplying the square in the scalar certificate. -/
noncomputable def scalarSquareLinearEightyOne : ℝ := (593212086109582540161932591692599614813335769511684024450850247066956868901927565344424720991484694525712841779382199718977 / 62500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)

/-- Remaining nonnegative linear coefficient in the scalar certificate. -/
noncomputable def scalarLinearCoeffEightyOne : ℝ := (43460718656352146555896791015247592167718191439015781239653352212951967889374661121322238432434358496661346195097347040946701 / 12500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)

/-- Remaining positive constant in the scalar certificate. -/
noncomputable def scalarConstantEightyOne : ℝ := (798875030081078089028222463373589079696833014769091909834315238155878067375192674021681997334036397360175596765072950030153902263760745047198846723816822911127073817377139946832076432543 / 625000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)

/-- Exact square-plus-nonnegative-linear certificate for the `n = 80` scalar
envelope.  Every coefficient on the right is nonnegative on `X ≥ 0`. -/
lemma normalized_eightyOne_le_eightyOnePosCap {X : ℝ} (hX : 0 ≤ X) :
    160 / (80 + X ^ 2) - 1 / (1 + X) ≤ EightyOnePosCap := by
  have hXden : 0 < 1 + X := by linarith
  have hXsqden : 0 < 80 + X ^ 2 := by positivity
  have hden : 0 < (80 + X ^ 2) * (1 + X) := mul_pos hXsqden hXden
  have hg : 160 / (80 + X ^ 2) - 1 / (1 + X) =
      (-X ^ 2 + 160 * X + 80) / ((80 + X ^ 2) * (1 + X)) := by
    field_simp [hXden.ne', hXsqden.ne']
    ring
  rw [hg, div_le_iff₀ hden]
  have hfac : 0 ≤ EightyOnePosCap * X + scalarSquareLinearEightyOne := by
    have hmul : 0 ≤ EightyOnePosCap * X :=
      mul_nonneg (by norm_num [EightyOnePosCap]) hX
    have hq : 0 ≤ scalarSquareLinearEightyOne := by
      norm_num [scalarSquareLinearEightyOne]
    linarith
  have hprod : 0 ≤ (EightyOnePosCap * X + scalarSquareLinearEightyOne) *
      (X - scalarCenterEightyOne) ^ 2 := mul_nonneg hfac (sq_nonneg _)
  have hlin : 0 ≤ scalarLinearCoeffEightyOne * X :=
    mul_nonneg (by norm_num [scalarLinearCoeffEightyOne]) hX
  have hconst : 0 ≤ scalarConstantEightyOne := by
    norm_num [scalarConstantEightyOne]
  have hid : EightyOnePosCap * ((80 + X ^ 2) * (1 + X)) -
      (-X ^ 2 + 160 * X + 80) =
      (EightyOnePosCap * X + scalarSquareLinearEightyOne) *
          (X - scalarCenterEightyOne) ^ 2 +
        scalarLinearCoeffEightyOne * X + scalarConstantEightyOne := by
    simp only [EightyOnePosCap, scalarSquareLinearEightyOne, scalarCenterEightyOne,
      scalarLinearCoeffEightyOne, scalarConstantEightyOne]
    ring_nf
  have hP : 0 ≤ EightyOnePosCap * ((80 + X ^ 2) * (1 + X)) -
      (-X ^ 2 + 160 * X + 80) := by
    rw [hid]
    exact add_nonneg (add_nonneg hprod hlin) hconst
  linarith

/-- Cauchy reduction for the eighty-one-entry scalar envelope. -/
lemma normalized_eightyOne_le_eightyOnePosCap_of_sq_sum_le {X Y : ℝ}
    (hX : 0 ≤ X) (hXY : X ^ 2 ≤ 80 * Y) :
    2 / (1 + Y) - 1 / (1 + X) ≤ EightyOnePosCap := by
  have hY : 0 ≤ Y := by nlinarith [sq_nonneg X]
  have hYden : 0 < 1 + Y := by linarith
  have hXsqden : 0 < 80 + X ^ 2 := by positivity
  have hcompare : 2 / (1 + Y) ≤ 160 / (80 + X ^ 2) := by
    apply (div_le_div_iff₀ hYden hXsqden).2
    nlinarith
  exact (sub_le_sub_right hcompare (1 / (1 + X))).trans
    (normalized_eightyOne_le_eightyOnePosCap hX)

/-- Eighty-one-entry exponent-two absolute-coefficient cap. -/
lemma sum_abs_menuCoeff_two_le_EightyOneCap {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 81) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) :
    (∑ a ∈ t, |SafeAgents.Rough.menuCoeff t 2 q a|) ≤ EightyOneCap := by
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
    (A := A) (t := t) 81 (by norm_num) ht hcard hp hpsum
    (c := EightyOnePosCap)
    (fun hX hXY => normalized_eightyOne_le_eightyOnePosCap_of_sq_sum_le hX hXY)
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
        2 * EightyOnePosCap - 1 := hbound
    _ = EightyOneCap := by norm_num [EightyOnePosCap, EightyOneCap]

/-- The eighty-one-entry cap packaged as a finite menu-mean bound. -/
lemma menuMeanBound_fin_eightyOne_two_EightyOneCap :
    MenuMeanBound (Fin 81) 81 2 EightyOneCap := by
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_two_le_EightyOneCap ht hcard hq

/-- The eighty-one-entry cap uniformly over all action types. -/
lemma universalMenuBound_eightyOne_two_EightyOneCap :
    UniversalMenuBound 81 2 EightyOneCap := by
  classical
  intro Ar
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_two_le_EightyOneCap ht hcard hq

/-- Upper bound for the sharp eighty-one-entry exponent-two constant. -/
lemma sharpMenuConstant_eightyOne_two_le_EightyOneCap :
    sharpMenuConstant 81 2 ≤ EightyOneCap :=
  sharpMenuConstant_le_of_bound (by norm_num) universalMenuBound_eightyOne_two_EightyOneCap


/-! ## A matching symmetric eighty-one-entry witness -/

/-- The symmetric eighty-one-entry menu `(1, r, ..., r)`. -/
noncomputable def EightyOneQOfTwo (r : ℝ) : Fin 81 → ℝ :=
  fun i => if i = 0 then 1 else r

lemma EightyOneQOfTwo_pos {r : ℝ} (hr : 0 < r) : ∀ i, 0 < EightyOneQOfTwo r i := by
  intro i
  by_cases h : i = 0
  · simp [EightyOneQOfTwo, h]
  · simp [EightyOneQOfTwo, h, hr]

lemma sum_univ_EightyOne_rpow_neg_two (r : ℝ) :
    (∑ b : Fin 81, (EightyOneQOfTwo r b) ^ (-2 : ℝ)) =
      1 + 80 * r ^ (-2 : ℝ) := by
  rw [Fin.sum_univ_succ]
  simp [EightyOneQOfTwo, Finset.sum_const, nsmul_eq_mul]

lemma sum_univ_EightyOne_rpow_neg_one (r : ℝ) :
    (∑ b : Fin 81, (EightyOneQOfTwo r b) ^ (-1 : ℝ)) =
      1 + 80 * r ^ (-1 : ℝ) := by
  rw [Fin.sum_univ_succ]
  simp [EightyOneQOfTwo, Finset.sum_const, nsmul_eq_mul]

noncomputable def symDenEightyOne (r : ℝ) : ℝ := (r ^ 2 + 80) * (r + 80)
noncomputable def symZeroEightyOne (r : ℝ) : ℝ :=
  (r ^ 3 + 160 * r ^ 2 - 80 * r) / symDenEightyOne r
noncomputable def symOtherEightyOne (r : ℝ) : ℝ :=
  (-r ^ 2 + 2 * r + 80) / symDenEightyOne r
noncomputable def symValueEightyOne (r : ℝ) : ℝ :=
  (r ^ 3 + 240 * r ^ 2 - 240 * r - 6400) / symDenEightyOne r

lemma symDenEightyOne_pos {r : ℝ} (hr : 0 < r) : 0 < symDenEightyOne r := by
  unfold symDenEightyOne
  positivity

lemma menuCoeff_EightyOneQOfTwo_zero {r : ℝ} (hr : 0 < r) :
    menuCoeff (Finset.univ : Finset (Fin 81)) 2 (EightyOneQOfTwo r) 0 =
      symZeroEightyOne r := by
  unfold menuCoeff menuDenWeight menuNumWeight symZeroEightyOne symDenEightyOne
  have h12 : (1 - 2 : ℝ) = -1 := by norm_num
  have h21 : (2 - 1 : ℝ) = 1 := by norm_num
  simp only [h21, h12]
  rw [sum_univ_EightyOne_rpow_neg_two, sum_univ_EightyOne_rpow_neg_one]
  simp [EightyOneQOfTwo]
  rw [Real.rpow_neg_one]
  field_simp [hr.ne']
  ring

lemma menuCoeff_EightyOneQOfTwo_succ {r : ℝ} (hr : 0 < r) (j : Fin 80) :
    menuCoeff (Finset.univ : Finset (Fin 81)) 2 (EightyOneQOfTwo r) j.succ =
      symOtherEightyOne r := by
  unfold menuCoeff menuDenWeight menuNumWeight symOtherEightyOne symDenEightyOne
  have h12 : (1 - 2 : ℝ) = -1 := by norm_num
  have h21 : (2 - 1 : ℝ) = 1 := by norm_num
  simp only [h21, h12]
  rw [sum_univ_EightyOne_rpow_neg_two, sum_univ_EightyOne_rpow_neg_one]
  simp [EightyOneQOfTwo, Fin.succ_ne_zero]
  rw [Real.rpow_neg_one]
  field_simp [hr.ne']
  ring

/-- In the one-positive/eighty-negative sign regime, the absolute sum is
`symValueEightyOne`. -/
lemma coeffSum_EightyOneQOfTwo_of_ten_le {r : ℝ} (hr : 10 ≤ r) :
    (∑ a : Fin 81, |menuCoeff (Finset.univ : Finset (Fin 81)) 2
      (EightyOneQOfTwo r) a|) = symValueEightyOne r := by
  have hr0 : 0 < r := by linarith
  have hD := symDenEightyOne_pos hr0
  have hzeroNum : 0 ≤ r ^ 3 + 160 * r ^ 2 - 80 * r := by
    have hfac : 0 ≤ r * (r ^ 2 + 160 * r - 80) := by
      apply mul_nonneg hr0.le
      nlinarith [sq_nonneg r, hr]
    nlinarith [hfac]
  have hotherNum : -r ^ 2 + 2 * r + 80 ≤ 0 := by
    have hnon : 0 ≤ (r - 10) * (r + 8) :=
      mul_nonneg (by linarith) (by linarith)
    nlinarith [hnon]
  have hzero : 0 ≤ symZeroEightyOne r := div_nonneg hzeroNum hD.le
  have hother : symOtherEightyOne r ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg hotherNum hD.le
  rw [Fin.sum_univ_succ]
  have h0 : |menuCoeff (Finset.univ : Finset (Fin 81)) 2
      (EightyOneQOfTwo r) 0| = symZeroEightyOne r := by
    rw [menuCoeff_EightyOneQOfTwo_zero hr0]
    exact abs_of_nonneg hzero
  have hsucc : ∀ j : Fin 80,
      |menuCoeff (Finset.univ : Finset (Fin 81)) 2 (EightyOneQOfTwo r) j.succ| =
        -symOtherEightyOne r := by
    intro j
    rw [menuCoeff_EightyOneQOfTwo_succ hr0 j]
    exact abs_of_nonpos hother
  rw [h0, Finset.sum_congr rfl (fun j _ => hsucc j)]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  unfold symValueEightyOne symZeroEightyOne symOtherEightyOne
  field_simp [hD.ne']
  ring

/-- Every point in the symmetric sign regime lower-bounds every sharp
constant with budget at least 81. -/
theorem EightyOneQOfTwo_le_sharpMenuConstant {K : ℕ} (hK : 81 ≤ K)
    {r : ℝ} (hr : 10 ≤ r) :
    symValueEightyOne r ≤ sharpMenuConstant K 2 := by
  apply le_sharpMenuConstant_of_lowerBound (by norm_num : (1 : ℝ) ≤ 2)
  intro d hd
  have h81 : MenuMeanBound (Fin 81) 81 2 d :=
    SafeAgents.Rough.MenuNormalize.menuMeanBound_of_embedding (Fin.castLEEmb hK)
      (SafeAgents.Rough.MenuNormalize.menuMeanBound_mono_budget hK (hd (Fin K)))
  have hle := SafeAgents.Rough.Cap3.Bridge.coeffSum_le_of_menuMeanBound
    (t := (Finset.univ : Finset (Fin 81))) (by exact ⟨0, by simp⟩) (by simp)
    (q := EightyOneQOfTwo r) (fun a _ => EightyOneQOfTwo_pos (by linarith) a) h81
  rwa [coeffSum_EightyOneQOfTwo_of_ten_le hr] at hle

/-- The rational symmetric ratio `80 / scalarCenterEightyOne`. -/
noncomputable def witnessREightyOne : ℝ := (8000000000000000000000000000000000000000000000000000000000000000 / 219841655359547469478810477472505878979007488484546028373266671)

/-- Exact absolute-coefficient-sum value at `witnessREightyOne`. -/
noncomputable def witnessValueEightyOne : ℝ := (582495841931113393724124318615349345182626281866211040545628140396837689828206665714714583055392369057660085144283260270032864424531255362732781589063375407429884478420849762213380898570289 / 271331384533193299285700859615387873409187497656703043317307277120238130096530058440467573230818393047945625700718022994082687375468744637267218410936624592570115521579150237786619101429711)

lemma witnessREightyOne_eq_80_div_scalarCenterEightyOne :
    witnessREightyOne = 80 / scalarCenterEightyOne := by
  norm_num [witnessREightyOne, scalarCenterEightyOne]

lemma witnessREightyOne_ten_le : 10 ≤ witnessREightyOne := by
  norm_num [witnessREightyOne]

lemma symValueEightyOne_witnessREightyOne :
    symValueEightyOne witnessREightyOne = witnessValueEightyOne := by
  norm_num [symValueEightyOne, symDenEightyOne, witnessREightyOne,
    witnessValueEightyOne]

lemma coeffSum_witnessREightyOne :
    (∑ a : Fin 81, |menuCoeff (Finset.univ : Finset (Fin 81)) 2
      (EightyOneQOfTwo witnessREightyOne) a|) = witnessValueEightyOne := by
  rw [coeffSum_EightyOneQOfTwo_of_ten_le witnessREightyOne_ten_le]
  exact symValueEightyOne_witnessREightyOne

theorem witnessValueEightyOne_le_sharpMenuConstant {K : ℕ} (hK : 81 ≤ K) :
    witnessValueEightyOne ≤ sharpMenuConstant K 2 := by
  have h := EightyOneQOfTwo_le_sharpMenuConstant hK
    (r := witnessREightyOne) witnessREightyOne_ten_le
  rwa [symValueEightyOne_witnessREightyOne] at h

/-- Rational bracket for the eighty-one-entry sharp constant. -/
theorem sharpMenuConstant_eightyOne_two_bracket :
    witnessValueEightyOne ≤ sharpMenuConstant 81 2 ∧
      sharpMenuConstant 81 2 ≤ EightyOneCap :=
  ⟨witnessValueEightyOne_le_sharpMenuConstant (by norm_num),
    sharpMenuConstant_eightyOne_two_le_EightyOneCap⟩

lemma eightyOne_two_bracket_width_lt_1e61 :
    0 < EightyOneCap - witnessValueEightyOne ∧
      EightyOneCap - witnessValueEightyOne < 1 / 10 ^ 61 := by
  constructor <;> norm_num [EightyOneCap, witnessValueEightyOne]

lemma eightyOne_two_bracket_width_lt_1e60 :
    0 < EightyOneCap - witnessValueEightyOne ∧
      EightyOneCap - witnessValueEightyOne < 1 / 10 ^ 60 := by
  rcases eightyOne_two_bracket_width_lt_1e61 with ⟨hpos, hlt⟩
  refine ⟨hpos, ?_⟩
  have hle : (1 : ℝ) / 10 ^ 61 ≤ 1 / 10 ^ 60 := by norm_num
  linarith

lemma eightyOne_two_bracket_width_lt_1e59 :
    0 < EightyOneCap - witnessValueEightyOne ∧
      EightyOneCap - witnessValueEightyOne < 1 / 10 ^ 59 := by
  rcases eightyOne_two_bracket_width_lt_1e60 with ⟨hpos, hlt⟩
  refine ⟨hpos, ?_⟩
  have hle : (1 : ℝ) / 10 ^ 60 ≤ 1 / 10 ^ 59 := by norm_num
  linarith

lemma eightyOne_two_bracket_width_lt_1e50 :
    0 < EightyOneCap - witnessValueEightyOne ∧
      EightyOneCap - witnessValueEightyOne < 1 / 10 ^ 50 := by
  rcases eightyOne_two_bracket_width_lt_1e59 with ⟨hpos, hlt⟩
  refine ⟨hpos, ?_⟩
  have hle : (1 : ℝ) / 10 ^ 59 ≤ 1 / 10 ^ 50 := by norm_num
  linarith

end SafeAgents.Rough.Cap4.EightyOneTwoMergeM4
