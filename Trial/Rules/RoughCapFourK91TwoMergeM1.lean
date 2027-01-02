import Trial.Rules.RoughCapFourTenTwoMerge

/-!
# Ninety-one-entry exponent-two cap by merging negative coefficients

For at most ninety-one entries there are at most ninety negative
coefficients.  Cauchy--Schwarz and the general normalized merge reduce the
absolute coefficient sum to `180 / (90 + X²) - 1 / (1 + X)`.  The exact
square-plus-nonnegative-linear certificate below bounds this scalar envelope.
A rational symmetric witness gives an explicit rational bracket of width
strictly below `10⁻⁶²`.

All constants are exact rational numbers; the certificate itself needs no
numerical approximation.  The scalar center is the least multiple of `10⁻⁷⁰`
above the maximizing critical point, the root near `2.3074160138108257` of
`X⁴ - 360X³ - 540X² - 360X + 8100 = 0`, and `NinetyOnePosCap` is the least
multiple of `10⁻⁶³` above the envelope value at that center.  The residual
coefficients in the certificate are positive.  The matching symmetric witness
is taken at `r = 90 / scalarCenterNinetyOne` and lies in the sign regime
`r ≥ 11`.  This is an explicit rational upper bound and an explicit rational
lower bound, not a claim that either bound is optimal.
-/

namespace SafeAgents.Rough.Cap4.NinetyOneTwoMergeM1

open scoped Real
open Finset Set
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.FiniteMenuCap
open SafeAgents.Rough.Cap3.SharpBudget
open SafeAgents.Rough.Cap3.Bridge

variable {A : Type} [DecidableEq A]

/-! ## Exponent-two upper bound for `K = 91` -/

/-- Positive scalar cap for the ninety-one-entry envelope. -/
noncomputable def NinetyOnePosCap : ℝ := (396485644578335714286549076246924203745219749714076408240898127 / 250000000000000000000000000000000000000000000000000000000000000)

/-- Absolute-coefficient cap for ninety-one entries at exponent two. -/
noncomputable def NinetyOneCap : ℝ := (271485644578335714286549076246924203745219749714076408240898127 / 125000000000000000000000000000000000000000000000000000000000000)

/-- Center of the square in the exact scalar certificate. -/
noncomputable def scalarCenterNinetyOne : ℝ := (23074160138108256633767097817454580977276645065835089831406763786466047 / 10000000000000000000000000000000000000000000000000000000000000000000000)

/-- Linear factor multiplying the square in the scalar certificate. -/
noncomputable def scalarSquareLinearNinetyOne : ℝ := (12381001478353270529624221787732547969786118804510720435724929352774512059934970703091331505456581492259790445168992027010274671393969 / 1250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)

/-- Remaining nonnegative linear coefficient in the scalar certificate. -/
noncomputable def scalarLinearCoeffNinetyOne : ℝ := (2089691471566322594577037988444913509425421280902941188515041453054154735727521792106569818448421811146319416208563425760232239623357337211629 / 25000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)

/-- Remaining positive constant in the scalar certificate. -/
noncomputable def scalarConstantNinetyOne : ℝ := (5678875114471757866822405055623764283560438134734866626173546437591978340777314338957765581076717054410860269809511433225074024901819212515870325010064218453003365626039943396797880413570242686824429265712646479 / 125000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)

/-- Exact square-plus-nonnegative-linear certificate for the `n = 90` scalar
envelope.  Every coefficient on the right is nonnegative on `X ≥ 0`. -/
lemma normalized_ninetyone_le_ninetyOnePosCap {X : ℝ} (hX : 0 ≤ X) :
    180 / (90 + X ^ 2) - 1 / (1 + X) ≤ NinetyOnePosCap := by
  have hXden : 0 < 1 + X := by linarith
  have hXsqden : 0 < 90 + X ^ 2 := by positivity
  have hden : 0 < (90 + X ^ 2) * (1 + X) := mul_pos hXsqden hXden
  have hg : 180 / (90 + X ^ 2) - 1 / (1 + X) =
      (-X ^ 2 + 180 * X + 90) / ((90 + X ^ 2) * (1 + X)) := by
    field_simp [hXden.ne', hXsqden.ne']
    ring
  rw [hg, div_le_iff₀ hden]
  have hfac : 0 ≤ NinetyOnePosCap * X + scalarSquareLinearNinetyOne := by
    have hmul : 0 ≤ NinetyOnePosCap * X :=
      mul_nonneg (by norm_num [NinetyOnePosCap]) hX
    have hq : 0 ≤ scalarSquareLinearNinetyOne := by
      norm_num [scalarSquareLinearNinetyOne]
    linarith
  have hprod : 0 ≤ (NinetyOnePosCap * X + scalarSquareLinearNinetyOne) *
      (X - scalarCenterNinetyOne) ^ 2 := mul_nonneg hfac (sq_nonneg _)
  have hlin : 0 ≤ scalarLinearCoeffNinetyOne * X :=
    mul_nonneg (by norm_num [scalarLinearCoeffNinetyOne]) hX
  have hconst : 0 ≤ scalarConstantNinetyOne := by
    norm_num [scalarConstantNinetyOne]
  have hid : NinetyOnePosCap * ((90 + X ^ 2) * (1 + X)) -
      (-X ^ 2 + 180 * X + 90) =
      (NinetyOnePosCap * X + scalarSquareLinearNinetyOne) *
          (X - scalarCenterNinetyOne) ^ 2 +
        scalarLinearCoeffNinetyOne * X + scalarConstantNinetyOne := by
    simp only [NinetyOnePosCap, scalarSquareLinearNinetyOne,
      scalarCenterNinetyOne, scalarLinearCoeffNinetyOne,
      scalarConstantNinetyOne]
    ring_nf
  have hP : 0 ≤ NinetyOnePosCap * ((90 + X ^ 2) * (1 + X)) -
      (-X ^ 2 + 180 * X + 90) := by
    rw [hid]
    exact add_nonneg (add_nonneg hprod hlin) hconst
  linarith

/-- Cauchy reduction for the ninety-one-entry scalar envelope. -/
lemma normalized_ninetyone_le_ninetyOnePosCap_of_sq_sum_le {X Y : ℝ}
    (hX : 0 ≤ X) (hXY : X ^ 2 ≤ 90 * Y) :
    2 / (1 + Y) - 1 / (1 + X) ≤ NinetyOnePosCap := by
  have hY : 0 ≤ Y := by nlinarith [sq_nonneg X]
  have hYden : 0 < 1 + Y := by linarith
  have hXsqden : 0 < 90 + X ^ 2 := by positivity
  have hcompare : 2 / (1 + Y) ≤ 180 / (90 + X ^ 2) := by
    apply (div_le_div_iff₀ hYden hXsqden).2
    nlinarith
  exact (sub_le_sub_right hcompare (1 / (1 + X))).trans
    (normalized_ninetyone_le_ninetyOnePosCap hX)

/-- Ninety-one-entry exponent-two absolute-coefficient cap. -/
lemma sum_abs_menuCoeff_two_le_NinetyOneCap {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 91) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) :
    (∑ a ∈ t, |SafeAgents.Rough.menuCoeff t 2 q a|) ≤ NinetyOneCap := by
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
    (A := A) (t := t) 91 (by norm_num) ht hcard hp hpsum
    (c := NinetyOnePosCap)
    (fun hX hXY => normalized_ninetyone_le_ninetyOnePosCap_of_sq_sum_le hX hXY)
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
        2 * NinetyOnePosCap - 1 := hbound
    _ = NinetyOneCap := by norm_num [NinetyOnePosCap, NinetyOneCap]

/-- The ninety-one-entry cap packaged as a finite menu-mean bound. -/
lemma menuMeanBound_fin_ninetyone_two_NinetyOneCap :
    MenuMeanBound (Fin 91) 91 2 NinetyOneCap := by
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_two_le_NinetyOneCap ht hcard hq

/-- The ninety-one-entry cap uniformly over all action types. -/
lemma universalMenuBound_ninetyone_two_NinetyOneCap :
    UniversalMenuBound 91 2 NinetyOneCap := by
  classical
  intro Ar
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_two_le_NinetyOneCap ht hcard hq

/-- Upper bound for the ninety-one-entry exponent-two menu constant. -/
lemma sharpMenuConstant_ninetyone_two_le_NinetyOneCap :
    sharpMenuConstant 91 2 ≤ NinetyOneCap :=
  sharpMenuConstant_le_of_bound (by norm_num) universalMenuBound_ninetyone_two_NinetyOneCap


/-! ## A matching symmetric ninety-one-entry witness -/

/-- The symmetric ninety-one-entry menu `(1, r, ..., r)`. -/
noncomputable def NinetyOneQOfTwo (r : ℝ) : Fin 91 → ℝ :=
  fun i => if i = 0 then 1 else r

lemma NinetyOneQOfTwo_pos {r : ℝ} (hr : 0 < r) : ∀ i, 0 < NinetyOneQOfTwo r i := by
  intro i
  by_cases h : i = 0
  · simp [NinetyOneQOfTwo, h]
  · simp [NinetyOneQOfTwo, h, hr]

lemma sum_univ_NinetyOne_rpow_neg_two (r : ℝ) :
    (∑ b : Fin 91, (NinetyOneQOfTwo r b) ^ (-2 : ℝ)) =
      1 + 90 * r ^ (-2 : ℝ) := by
  rw [Fin.sum_univ_succ]
  simp [NinetyOneQOfTwo, Finset.sum_const, nsmul_eq_mul]

lemma sum_univ_NinetyOne_rpow_neg_one (r : ℝ) :
    (∑ b : Fin 91, (NinetyOneQOfTwo r b) ^ (-1 : ℝ)) =
      1 + 90 * r ^ (-1 : ℝ) := by
  rw [Fin.sum_univ_succ]
  simp [NinetyOneQOfTwo, Finset.sum_const, nsmul_eq_mul]

noncomputable def symDenNinetyOne (r : ℝ) : ℝ := (r ^ 2 + 90) * (r + 90)
noncomputable def symZeroNinetyOne (r : ℝ) : ℝ :=
  (r ^ 3 + 180 * r ^ 2 - 90 * r) / symDenNinetyOne r
noncomputable def symOtherNinetyOne (r : ℝ) : ℝ :=
  (-r ^ 2 + 2 * r + 90) / symDenNinetyOne r
noncomputable def symValueNinetyOne (r : ℝ) : ℝ :=
  (r ^ 3 + 270 * r ^ 2 - 270 * r - 8100) / symDenNinetyOne r

lemma symDenNinetyOne_pos {r : ℝ} (hr : 0 < r) : 0 < symDenNinetyOne r := by
  unfold symDenNinetyOne
  positivity

lemma menuCoeff_NinetyOneQOfTwo_zero {r : ℝ} (hr : 0 < r) :
    menuCoeff (Finset.univ : Finset (Fin 91)) 2 (NinetyOneQOfTwo r) 0 =
      symZeroNinetyOne r := by
  unfold menuCoeff menuDenWeight menuNumWeight symZeroNinetyOne symDenNinetyOne
  have h12 : (1 - 2 : ℝ) = -1 := by norm_num
  have h21 : (2 - 1 : ℝ) = 1 := by norm_num
  simp only [h21, h12]
  rw [sum_univ_NinetyOne_rpow_neg_two, sum_univ_NinetyOne_rpow_neg_one]
  simp [NinetyOneQOfTwo]
  rw [Real.rpow_neg_one]
  field_simp [hr.ne']
  ring

lemma menuCoeff_NinetyOneQOfTwo_succ {r : ℝ} (hr : 0 < r) (j : Fin 90) :
    menuCoeff (Finset.univ : Finset (Fin 91)) 2 (NinetyOneQOfTwo r) j.succ =
      symOtherNinetyOne r := by
  unfold menuCoeff menuDenWeight menuNumWeight symOtherNinetyOne symDenNinetyOne
  have h12 : (1 - 2 : ℝ) = -1 := by norm_num
  have h21 : (2 - 1 : ℝ) = 1 := by norm_num
  simp only [h21, h12]
  rw [sum_univ_NinetyOne_rpow_neg_two, sum_univ_NinetyOne_rpow_neg_one]
  simp [NinetyOneQOfTwo, Fin.succ_ne_zero]
  rw [Real.rpow_neg_one]
  field_simp [hr.ne']
  ring

/-- In the one-positive/ninety-negative sign regime, the absolute sum is
`symValueNinetyOne`. -/
lemma coeffSum_NinetyOneQOfTwo_of_eleven_le {r : ℝ} (hr : 11 ≤ r) :
    (∑ a : Fin 91, |menuCoeff (Finset.univ : Finset (Fin 91)) 2
      (NinetyOneQOfTwo r) a|) = symValueNinetyOne r := by
  have hr0 : 0 < r := by linarith
  have hD := symDenNinetyOne_pos hr0
  have hzeroNum : 0 ≤ r ^ 3 + 180 * r ^ 2 - 90 * r := by
    have hfac : 0 ≤ r * (r ^ 2 + 180 * r - 90) := by
      apply mul_nonneg hr0.le
      nlinarith [sq_nonneg r, hr]
    nlinarith [hfac]
  have hotherNum : -r ^ 2 + 2 * r + 90 ≤ 0 := by
    have hnon : 0 ≤ (r - 11) * (r + 9) :=
      mul_nonneg (by linarith) (by linarith)
    nlinarith [hnon]
  have hzero : 0 ≤ symZeroNinetyOne r := div_nonneg hzeroNum hD.le
  have hother : symOtherNinetyOne r ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg hotherNum hD.le
  rw [Fin.sum_univ_succ]
  have h0 : |menuCoeff (Finset.univ : Finset (Fin 91)) 2
      (NinetyOneQOfTwo r) 0| = symZeroNinetyOne r := by
    rw [menuCoeff_NinetyOneQOfTwo_zero hr0]
    exact abs_of_nonneg hzero
  have hsucc : ∀ j : Fin 90,
      |menuCoeff (Finset.univ : Finset (Fin 91)) 2
        (NinetyOneQOfTwo r) j.succ| = -symOtherNinetyOne r := by
    intro j
    rw [menuCoeff_NinetyOneQOfTwo_succ hr0 j]
    exact abs_of_nonpos hother
  rw [h0, Finset.sum_congr rfl (fun j _ => hsucc j)]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  unfold symValueNinetyOne symZeroNinetyOne symOtherNinetyOne
  field_simp [hD.ne']
  ring

/-- Every point in the symmetric sign regime lower-bounds `sharpMenuConstant K 2`
for budget at least 91. -/
theorem NinetyOneQOfTwo_le_sharpMenuConstant {K : ℕ} (hK : 91 ≤ K)
    {r : ℝ} (hr : 11 ≤ r) :
    symValueNinetyOne r ≤ sharpMenuConstant K 2 := by
  apply le_sharpMenuConstant_of_lowerBound (by norm_num : (1 : ℝ) ≤ 2)
  intro d hd
  have h91 : MenuMeanBound (Fin 91) 91 2 d :=
    SafeAgents.Rough.MenuNormalize.menuMeanBound_of_embedding (Fin.castLEEmb hK)
      (SafeAgents.Rough.MenuNormalize.menuMeanBound_mono_budget hK (hd (Fin K)))
  have hle := SafeAgents.Rough.Cap3.Bridge.coeffSum_le_of_menuMeanBound
    (t := (Finset.univ : Finset (Fin 91))) (by exact ⟨0, by simp⟩) (by simp)
    (q := NinetyOneQOfTwo r) (fun a _ => NinetyOneQOfTwo_pos (by linarith) a) h91
  rwa [coeffSum_NinetyOneQOfTwo_of_eleven_le hr] at hle

/-- The rational symmetric ratio `90 / scalarCenterNinetyOne`. -/
noncomputable def witnessRNinetyOne : ℝ := (300000000000000000000000000000000000000000000000000000000000000000000000 / 7691386712702752211255699272484860325758881688611696610468921262155349)

/-- Exact absolute-coefficient-sum value at `witnessRNinetyOne`. -/
noncomputable def witnessValueNinetyOne : ℝ := (10868964217752586450487945672928366639019591895907104166713657894566242119750481969191022874427973127076289569065603747390894410315486629308198314590037344148635458397154746033145822504272280550158609860953868479 / 5004391776696873200283380893880705294165117444268970006538600508778677275157897415914157054233412012768158714569388230599290888135127629800941685409962655851364541602845253966854177495727719449841390139046131521)

lemma witnessRNinetyOne_eq_90_div_scalarCenterNinetyOne :
    witnessRNinetyOne = 90 / scalarCenterNinetyOne := by
  norm_num [witnessRNinetyOne, scalarCenterNinetyOne]

lemma witnessRNinetyOne_eleven_le : 11 ≤ witnessRNinetyOne := by
  norm_num [witnessRNinetyOne]

lemma symValueNinetyOne_witnessRNinetyOne :
    symValueNinetyOne witnessRNinetyOne = witnessValueNinetyOne := by
  norm_num [symValueNinetyOne, symDenNinetyOne, witnessRNinetyOne,
    witnessValueNinetyOne]

lemma coeffSum_witnessRNinetyOne :
    (∑ a : Fin 91, |menuCoeff (Finset.univ : Finset (Fin 91)) 2
      (NinetyOneQOfTwo witnessRNinetyOne) a|) = witnessValueNinetyOne := by
  rw [coeffSum_NinetyOneQOfTwo_of_eleven_le witnessRNinetyOne_eleven_le]
  exact symValueNinetyOne_witnessRNinetyOne

theorem witnessValueNinetyOne_le_sharpMenuConstant {K : ℕ} (hK : 91 ≤ K) :
    witnessValueNinetyOne ≤ sharpMenuConstant K 2 := by
  have h := NinetyOneQOfTwo_le_sharpMenuConstant hK
    (r := witnessRNinetyOne) witnessRNinetyOne_eleven_le
  rwa [symValueNinetyOne_witnessRNinetyOne] at h

/-- Explicit rational bracket for the ninety-one-entry exponent-two constant. -/
theorem sharpMenuConstant_ninetyone_two_bracket :
    witnessValueNinetyOne ≤ sharpMenuConstant 91 2 ∧
      sharpMenuConstant 91 2 ≤ NinetyOneCap :=
  ⟨witnessValueNinetyOne_le_sharpMenuConstant (by norm_num),
    sharpMenuConstant_ninetyone_two_le_NinetyOneCap⟩

lemma ninetyone_two_bracket_width_lt_1e62 :
    0 < NinetyOneCap - witnessValueNinetyOne ∧
      NinetyOneCap - witnessValueNinetyOne < 1 / 10 ^ 62 := by
  constructor <;> norm_num [NinetyOneCap, witnessValueNinetyOne]

end SafeAgents.Rough.Cap4.NinetyOneTwoMergeM1
