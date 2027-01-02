import Trial.Rules.RoughCapFourTenTwoMerge

/-!
# Ninety-three-entry exponent-two cap by merging negative coefficients

For at most ninety-three entries there are at most ninety-two negative
coefficients.  Cauchy--Schwarz and the general normalized merge reduce the
absolute coefficient sum to `184 / (92 + X²) - 1 / (1 + X)`.  The exact
square-plus-nonnegative-linear certificate below bounds this scalar envelope.
A rational symmetric witness gives an explicit rational bracket of width
strictly below `10⁻⁶²`.

All constants are exact rational numbers; the certificate itself needs no
numerical approximation.  The scalar center is the truncation to `10⁻⁷⁰` of
the maximizing critical point, the root near `2.3282342569651746` of
`X⁴ - 368X³ - 552X² - 368X + 8464 = 0`, and `NinetyThreePosCap` is the least
multiple of `10⁻⁶⁵` above the envelope value at that center.  The residual
coefficients in the certificate are positive.  The matching symmetric witness
is taken at `r = 92 / scalarCenterNinetyThree` and lies in the sign regime
`r ≥ 11`.  This is an explicit rational upper bound and an explicit rational
lower bound, not a claim that either bound is optimal.
-/

namespace SafeAgents.Rough.Cap4.NinetyThreeTwoMergeM4

open scoped Real
open Finset Set
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.FiniteMenuCap
open SafeAgents.Rough.Cap3.SharpBudget
open SafeAgents.Rough.Cap3.Bridge

variable {A : Type} [DecidableEq A]

/-! ## Exponent-two upper bound for `K = 93` -/

/-- Positive scalar cap for the ninety-three-entry envelope. -/
noncomputable def NinetyThreePosCap : ℝ := (79412825601438948217871991621535970073704675775799964501509513883 / 50000000000000000000000000000000000000000000000000000000000000000)

/-- Absolute-coefficient cap for ninety-three entries at exponent two. -/
noncomputable def NinetyThreeCap : ℝ := (54412825601438948217871991621535970073704675775799964501509513883 / 25000000000000000000000000000000000000000000000000000000000000000)

/-- Center of the square in the exact scalar certificate. -/
noncomputable def scalarCenterNinetyThree : ℝ := (5820585642412936427668135817907819785439158301412831188501501398088967 / 2500000000000000000000000000000000000000000000000000000000000000000000)

/-- Linear factor multiplying the square in the scalar certificate. -/
noncomputable def scalarSquareLinearNinetyThree : ℝ := (623995184520976690323758070274491068095033162409619073117894096327352366641616767198319158045583374792957893848224372768430705355628861 / 62500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)

/-- Remaining nonnegative linear coefficient in the scalar certificate. -/
noncomputable def scalarLinearCoeffNinetyThree : ℝ := (202084240336181710022642629022043227601198578558996751604950606686945624861783980544836386392627779176387283222010478843339410572065732629761 / 312500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)

/-- Remaining positive constant in the scalar certificate. -/
noncomputable def scalarConstantNinetyThree : ℝ := (137218667099188316878692121732538614367497192215516111971428034929197416708085772840405741668212663662412311115680018626330713414453941437335368537905717482581924716895179161975499175554026737282556686416684371 / 390625000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)

/-- Exact square-plus-nonnegative-linear certificate for the `n = 92` scalar
envelope.  Every coefficient on the right is nonnegative on `X ≥ 0`. -/
lemma normalized_ninetythree_le_ninetyThreePosCap {X : ℝ} (hX : 0 ≤ X) :
    184 / (92 + X ^ 2) - 1 / (1 + X) ≤ NinetyThreePosCap := by
  have hXden : 0 < 1 + X := by linarith
  have hXsqden : 0 < 92 + X ^ 2 := by positivity
  have hden : 0 < (92 + X ^ 2) * (1 + X) := mul_pos hXsqden hXden
  have hg : 184 / (92 + X ^ 2) - 1 / (1 + X) =
      (-X ^ 2 + 184 * X + 92) / ((92 + X ^ 2) * (1 + X)) := by
    field_simp [hXden.ne', hXsqden.ne']
    ring
  rw [hg, div_le_iff₀ hden]
  have hfac : 0 ≤ NinetyThreePosCap * X + scalarSquareLinearNinetyThree := by
    have hmul : 0 ≤ NinetyThreePosCap * X :=
      mul_nonneg (by norm_num [NinetyThreePosCap]) hX
    have hq : 0 ≤ scalarSquareLinearNinetyThree := by
      norm_num [scalarSquareLinearNinetyThree]
    linarith
  have hprod : 0 ≤ (NinetyThreePosCap * X + scalarSquareLinearNinetyThree) *
      (X - scalarCenterNinetyThree) ^ 2 := mul_nonneg hfac (sq_nonneg _)
  have hlin : 0 ≤ scalarLinearCoeffNinetyThree * X :=
    mul_nonneg (by norm_num [scalarLinearCoeffNinetyThree]) hX
  have hconst : 0 ≤ scalarConstantNinetyThree := by
    norm_num [scalarConstantNinetyThree]
  have hid : NinetyThreePosCap * ((92 + X ^ 2) * (1 + X)) -
      (-X ^ 2 + 184 * X + 92) =
      (NinetyThreePosCap * X + scalarSquareLinearNinetyThree) *
          (X - scalarCenterNinetyThree) ^ 2 +
        scalarLinearCoeffNinetyThree * X + scalarConstantNinetyThree := by
    simp only [NinetyThreePosCap, scalarSquareLinearNinetyThree,
      scalarCenterNinetyThree, scalarLinearCoeffNinetyThree,
      scalarConstantNinetyThree]
    ring_nf
  have hP : 0 ≤ NinetyThreePosCap * ((92 + X ^ 2) * (1 + X)) -
      (-X ^ 2 + 184 * X + 92) := by
    rw [hid]
    exact add_nonneg (add_nonneg hprod hlin) hconst
  linarith

/-- Cauchy reduction for the ninety-three-entry scalar envelope. -/
lemma normalized_ninetythree_le_ninetyThreePosCap_of_sq_sum_le {X Y : ℝ}
    (hX : 0 ≤ X) (hXY : X ^ 2 ≤ 92 * Y) :
    2 / (1 + Y) - 1 / (1 + X) ≤ NinetyThreePosCap := by
  have hY : 0 ≤ Y := by nlinarith [sq_nonneg X]
  have hYden : 0 < 1 + Y := by linarith
  have hXsqden : 0 < 92 + X ^ 2 := by positivity
  have hcompare : 2 / (1 + Y) ≤ 184 / (92 + X ^ 2) := by
    apply (div_le_div_iff₀ hYden hXsqden).2
    nlinarith
  exact (sub_le_sub_right hcompare (1 / (1 + X))).trans
    (normalized_ninetythree_le_ninetyThreePosCap hX)

/-- Ninety-three-entry exponent-two absolute-coefficient cap. -/
lemma sum_abs_menuCoeff_two_le_NinetyThreeCap {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 93) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) :
    (∑ a ∈ t, |SafeAgents.Rough.menuCoeff t 2 q a|) ≤ NinetyThreeCap := by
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
    (A := A) (t := t) 93 (by norm_num) ht hcard hp hpsum
    (c := NinetyThreePosCap)
    (fun hX hXY => normalized_ninetythree_le_ninetyThreePosCap_of_sq_sum_le hX hXY)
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
        2 * NinetyThreePosCap - 1 := hbound
    _ = NinetyThreeCap := by norm_num [NinetyThreePosCap, NinetyThreeCap]

/-- The ninety-three-entry cap packaged as a finite menu-mean bound. -/
lemma menuMeanBound_fin_ninetythree_two_NinetyThreeCap :
    MenuMeanBound (Fin 93) 93 2 NinetyThreeCap := by
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_two_le_NinetyThreeCap ht hcard hq

/-- The ninety-three-entry cap uniformly over all action types. -/
lemma universalMenuBound_ninetythree_two_NinetyThreeCap :
    UniversalMenuBound 93 2 NinetyThreeCap := by
  classical
  intro Ar
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_two_le_NinetyThreeCap ht hcard hq

/-- Upper bound for the ninety-three-entry exponent-two menu constant. -/
lemma sharpMenuConstant_ninetythree_two_le_NinetyThreeCap :
    sharpMenuConstant 93 2 ≤ NinetyThreeCap :=
  sharpMenuConstant_le_of_bound (by norm_num) universalMenuBound_ninetythree_two_NinetyThreeCap


/-! ## A matching symmetric ninety-three-entry witness -/

/-- The symmetric ninety-three-entry menu `(1, r, ..., r)`. -/
noncomputable def NinetyThreeQOfTwo (r : ℝ) : Fin 93 → ℝ :=
  fun i => if i = 0 then 1 else r

lemma NinetyThreeQOfTwo_pos {r : ℝ} (hr : 0 < r) : ∀ i, 0 < NinetyThreeQOfTwo r i := by
  intro i
  by_cases h : i = 0
  · simp [NinetyThreeQOfTwo, h]
  · simp [NinetyThreeQOfTwo, h, hr]

lemma sum_univ_NinetyThree_rpow_neg_two (r : ℝ) :
    (∑ b : Fin 93, (NinetyThreeQOfTwo r b) ^ (-2 : ℝ)) =
      1 + 92 * r ^ (-2 : ℝ) := by
  rw [Fin.sum_univ_succ]
  simp [NinetyThreeQOfTwo, Finset.sum_const, nsmul_eq_mul]

lemma sum_univ_NinetyThree_rpow_neg_one (r : ℝ) :
    (∑ b : Fin 93, (NinetyThreeQOfTwo r b) ^ (-1 : ℝ)) =
      1 + 92 * r ^ (-1 : ℝ) := by
  rw [Fin.sum_univ_succ]
  simp [NinetyThreeQOfTwo, Finset.sum_const, nsmul_eq_mul]

noncomputable def symDenNinetyThree (r : ℝ) : ℝ := (r ^ 2 + 92) * (r + 92)
noncomputable def symZeroNinetyThree (r : ℝ) : ℝ :=
  (r ^ 3 + 184 * r ^ 2 - 92 * r) / symDenNinetyThree r
noncomputable def symOtherNinetyThree (r : ℝ) : ℝ :=
  (-r ^ 2 + 2 * r + 92) / symDenNinetyThree r
noncomputable def symValueNinetyThree (r : ℝ) : ℝ :=
  (r ^ 3 + 276 * r ^ 2 - 276 * r - 8464) / symDenNinetyThree r

lemma symDenNinetyThree_pos {r : ℝ} (hr : 0 < r) : 0 < symDenNinetyThree r := by
  unfold symDenNinetyThree
  positivity

lemma menuCoeff_NinetyThreeQOfTwo_zero {r : ℝ} (hr : 0 < r) :
    menuCoeff (Finset.univ : Finset (Fin 93)) 2 (NinetyThreeQOfTwo r) 0 =
      symZeroNinetyThree r := by
  unfold menuCoeff menuDenWeight menuNumWeight symZeroNinetyThree symDenNinetyThree
  have h12 : (1 - 2 : ℝ) = -1 := by norm_num
  have h21 : (2 - 1 : ℝ) = 1 := by norm_num
  simp only [h21, h12]
  rw [sum_univ_NinetyThree_rpow_neg_two, sum_univ_NinetyThree_rpow_neg_one]
  simp [NinetyThreeQOfTwo]
  rw [Real.rpow_neg_one]
  field_simp [hr.ne']
  ring

lemma menuCoeff_NinetyThreeQOfTwo_succ {r : ℝ} (hr : 0 < r) (j : Fin 92) :
    menuCoeff (Finset.univ : Finset (Fin 93)) 2 (NinetyThreeQOfTwo r) j.succ =
      symOtherNinetyThree r := by
  unfold menuCoeff menuDenWeight menuNumWeight symOtherNinetyThree symDenNinetyThree
  have h12 : (1 - 2 : ℝ) = -1 := by norm_num
  have h21 : (2 - 1 : ℝ) = 1 := by norm_num
  simp only [h21, h12]
  rw [sum_univ_NinetyThree_rpow_neg_two, sum_univ_NinetyThree_rpow_neg_one]
  simp [NinetyThreeQOfTwo, Fin.succ_ne_zero]
  rw [Real.rpow_neg_one]
  field_simp [hr.ne']
  ring

/-- In the one-positive/ninety-two-negative sign regime, the absolute sum is
`symValueNinetyThree`. -/
lemma coeffSum_NinetyThreeQOfTwo_of_eleven_le {r : ℝ} (hr : 11 ≤ r) :
    (∑ a : Fin 93, |menuCoeff (Finset.univ : Finset (Fin 93)) 2
      (NinetyThreeQOfTwo r) a|) = symValueNinetyThree r := by
  have hr0 : 0 < r := by linarith
  have hD := symDenNinetyThree_pos hr0
  have hzeroNum : 0 ≤ r ^ 3 + 184 * r ^ 2 - 92 * r := by
    have hfac : 0 ≤ r * (r ^ 2 + 184 * r - 92) := by
      apply mul_nonneg hr0.le
      nlinarith [sq_nonneg r, hr]
    nlinarith [hfac]
  have hotherNum : -r ^ 2 + 2 * r + 92 ≤ 0 := by
    have hnon : 0 ≤ (r - 11) * (r + 9) :=
      mul_nonneg (by linarith) (by linarith)
    nlinarith [hnon]
  have hzero : 0 ≤ symZeroNinetyThree r := div_nonneg hzeroNum hD.le
  have hother : symOtherNinetyThree r ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg hotherNum hD.le
  rw [Fin.sum_univ_succ]
  have h0 : |menuCoeff (Finset.univ : Finset (Fin 93)) 2
      (NinetyThreeQOfTwo r) 0| = symZeroNinetyThree r := by
    rw [menuCoeff_NinetyThreeQOfTwo_zero hr0]
    exact abs_of_nonneg hzero
  have hsucc : ∀ j : Fin 92,
      |menuCoeff (Finset.univ : Finset (Fin 93)) 2
        (NinetyThreeQOfTwo r) j.succ| = -symOtherNinetyThree r := by
    intro j
    rw [menuCoeff_NinetyThreeQOfTwo_succ hr0 j]
    exact abs_of_nonpos hother
  rw [h0, Finset.sum_congr rfl (fun j _ => hsucc j)]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  unfold symValueNinetyThree symZeroNinetyThree symOtherNinetyThree
  field_simp [hD.ne']
  ring

/-- Every point in the symmetric sign regime lower-bounds `sharpMenuConstant K 2`
for budget at least 93. -/
theorem NinetyThreeQOfTwo_le_sharpMenuConstant {K : ℕ} (hK : 93 ≤ K)
    {r : ℝ} (hr : 11 ≤ r) :
    symValueNinetyThree r ≤ sharpMenuConstant K 2 := by
  apply le_sharpMenuConstant_of_lowerBound (by norm_num : (1 : ℝ) ≤ 2)
  intro d hd
  have h93 : MenuMeanBound (Fin 93) 93 2 d :=
    SafeAgents.Rough.MenuNormalize.menuMeanBound_of_embedding (Fin.castLEEmb hK)
      (SafeAgents.Rough.MenuNormalize.menuMeanBound_mono_budget hK (hd (Fin K)))
  have hle := SafeAgents.Rough.Cap3.Bridge.coeffSum_le_of_menuMeanBound
    (t := (Finset.univ : Finset (Fin 93))) (by exact ⟨0, by simp⟩) (by simp)
    (q := NinetyThreeQOfTwo r) (fun a _ => NinetyThreeQOfTwo_pos (by linarith) a) h93
  rwa [coeffSum_NinetyThreeQOfTwo_of_eleven_le hr] at hle

/-- The rational symmetric ratio `92 / scalarCenterNinetyThree`. -/
noncomputable def witnessRNinetyThree : ℝ := (230000000000000000000000000000000000000000000000000000000000000000000000 / 5820585642412936427668135817907819785439158301412831188501501398088967)

/-- Exact absolute-coefficient-sum value at `witnessRNinetyThree`. -/
noncomputable def witnessValueNinetyThree : ℝ := (11026719218676554467818790789406901403251655609471481991984755550391896126085195619886361722194863019447140753100561241424610012322789506579000816427856586165850423992286948137520952602985265884519848303622272937 / 5066231672769881236577629780488405672210693824508895123126901033082550624334277380952874755599649887374401732052963278550936084908412257785554183572143413834149576007713051862479047397014734115480151696377727063)

lemma witnessRNinetyThree_eq_92_div_scalarCenterNinetyThree :
    witnessRNinetyThree = 92 / scalarCenterNinetyThree := by
  norm_num [witnessRNinetyThree, scalarCenterNinetyThree]

lemma witnessRNinetyThree_eleven_le : 11 ≤ witnessRNinetyThree := by
  norm_num [witnessRNinetyThree]

lemma symValueNinetyThree_witnessRNinetyThree :
    symValueNinetyThree witnessRNinetyThree = witnessValueNinetyThree := by
  norm_num [symValueNinetyThree, symDenNinetyThree, witnessRNinetyThree,
    witnessValueNinetyThree]

lemma coeffSum_witnessRNinetyThree :
    (∑ a : Fin 93, |menuCoeff (Finset.univ : Finset (Fin 93)) 2
      (NinetyThreeQOfTwo witnessRNinetyThree) a|) = witnessValueNinetyThree := by
  rw [coeffSum_NinetyThreeQOfTwo_of_eleven_le witnessRNinetyThree_eleven_le]
  exact symValueNinetyThree_witnessRNinetyThree

theorem witnessValueNinetyThree_le_sharpMenuConstant {K : ℕ} (hK : 93 ≤ K) :
    witnessValueNinetyThree ≤ sharpMenuConstant K 2 := by
  have h := NinetyThreeQOfTwo_le_sharpMenuConstant hK
    (r := witnessRNinetyThree) witnessRNinetyThree_eleven_le
  rwa [symValueNinetyThree_witnessRNinetyThree] at h

/-- Explicit rational bracket for the ninety-three-entry exponent-two constant. -/
theorem sharpMenuConstant_ninetythree_two_bracket :
    witnessValueNinetyThree ≤ sharpMenuConstant 93 2 ∧
      sharpMenuConstant 93 2 ≤ NinetyThreeCap :=
  ⟨witnessValueNinetyThree_le_sharpMenuConstant (by norm_num),
    sharpMenuConstant_ninetythree_two_le_NinetyThreeCap⟩

lemma ninetythree_two_bracket_width_lt_1e62 :
    0 < NinetyThreeCap - witnessValueNinetyThree ∧
      NinetyThreeCap - witnessValueNinetyThree < 1 / 10 ^ 62 := by
  constructor <;> norm_num [NinetyThreeCap, witnessValueNinetyThree]

end SafeAgents.Rough.Cap4.NinetyThreeTwoMergeM4
