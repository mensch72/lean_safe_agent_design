import Trial.Rules.RoughCapFourTenTwoMerge

/-!
# Eighty-three-entry exponent-two cap by merging negative coefficients

For at most eighty-three entries there are at most eighty-two negative
coefficients.  Cauchy--Schwarz and the general normalized merge reduce the
absolute coefficient sum to `164 / (82 + X²) - 1 / (1 + X)`.  The exact
square-plus-nonnegative-linear certificate below bounds this scalar envelope.
A rational symmetric witness gives a bracket of width below `10⁻⁶²`.

All constants are exact rational numbers; the certificate itself needs no
numerical approximation.  The maximizing critical point is the positive root
near `2.220914202124` of `X⁴ - 328X³ - 492X² - 328X + 6724 = 0`.
`scalarCenterEightyThree` is the least multiple of `10⁻⁶³` above that root,
and `EightyThreePosCap` is the least multiple of `10⁻⁶³` above the envelope
value at that center.  Both residual coefficients in the certificate are
positive.  The matching symmetric witness is taken at
`r = 82 / scalarCenterEightyThree` and lies in the sign regime `r ≥ 11`.
-/

namespace SafeAgents.Rough.Cap4.EightyThreeTwoMergeM10

open scoped Real
open Finset Set
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.FiniteMenuCap
open SafeAgents.Rough.Cap3.SharpBudget
open SafeAgents.Rough.Cap3.Bridge

variable {A : Type} [DecidableEq A]

/-! ## Exponent-two upper bound for `K = 83` -/

/-- Positive scalar cap for the eighty-three-entry envelope. -/
noncomputable def EightyThreePosCap : ℝ := (788025581272977553457994526952091574335622650725118093876623057 / 500000000000000000000000000000000000000000000000000000000000000)

/-- Absolute-coefficient cap for eighty-three entries at exponent two. -/
noncomputable def EightyThreeCap : ℝ := (538025581272977553457994526952091574335622650725118093876623057 / 250000000000000000000000000000000000000000000000000000000000000)

/-- Center of the square in the exact scalar certificate. -/
noncomputable def scalarCenterEightyThree : ℝ := (1110457101061809227822574097187593308966031274472769110739905537 / 500000000000000000000000000000000000000000000000000000000000000)

/-- Linear factor multiplying the square in the scalar certificate. -/
noncomputable def scalarSquareLinearEightyThree : ℝ := (1197074997861182184698453609055046635666163780974097706899470501700102483794127127950067099620917558072564093101568464736166609 / 125000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)

/-- Remaining nonnegative linear coefficient in the scalar certificate. -/
noncomputable def scalarLinearCoeffEightyThree : ℝ := (3051848283439577850576959443585675211393868101414500643091411243893912260991517268234046961282251674357443246974580724460842099 / 125000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)

/-- Remaining positive constant in the scalar certificate. -/
noncomputable def scalarConstantEightyThree : ℝ := (113276781696632535943749950103257416678006061852915034342743846642684721921664506836405871006951550807800678615504148347441352407262811881097587610184249627966784887979182907729900422399279 / 31250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)

/-- Exact square-plus-nonnegative-linear certificate for the `n = 82` scalar
envelope.  Every coefficient on the right is nonnegative on `X ≥ 0`. -/
lemma normalized_eightyThree_le_eightyThreePosCap {X : ℝ} (hX : 0 ≤ X) :
    164 / (82 + X ^ 2) - 1 / (1 + X) ≤ EightyThreePosCap := by
  have hXden : 0 < 1 + X := by linarith
  have hXsqden : 0 < 82 + X ^ 2 := by positivity
  have hden : 0 < (82 + X ^ 2) * (1 + X) := mul_pos hXsqden hXden
  have hg : 164 / (82 + X ^ 2) - 1 / (1 + X) =
      (-X ^ 2 + 164 * X + 82) / ((82 + X ^ 2) * (1 + X)) := by
    field_simp [hXden.ne', hXsqden.ne']
    ring
  rw [hg, div_le_iff₀ hden]
  have hfac : 0 ≤ EightyThreePosCap * X + scalarSquareLinearEightyThree := by
    have hmul : 0 ≤ EightyThreePosCap * X :=
      mul_nonneg (by norm_num [EightyThreePosCap]) hX
    have hq : 0 ≤ scalarSquareLinearEightyThree := by
      norm_num [scalarSquareLinearEightyThree]
    linarith
  have hprod : 0 ≤ (EightyThreePosCap * X + scalarSquareLinearEightyThree) *
      (X - scalarCenterEightyThree) ^ 2 := mul_nonneg hfac (sq_nonneg _)
  have hlin : 0 ≤ scalarLinearCoeffEightyThree * X :=
    mul_nonneg (by norm_num [scalarLinearCoeffEightyThree]) hX
  have hconst : 0 ≤ scalarConstantEightyThree := by
    norm_num [scalarConstantEightyThree]
  have hid : EightyThreePosCap * ((82 + X ^ 2) * (1 + X)) -
      (-X ^ 2 + 164 * X + 82) =
      (EightyThreePosCap * X + scalarSquareLinearEightyThree) *
          (X - scalarCenterEightyThree) ^ 2 +
        scalarLinearCoeffEightyThree * X + scalarConstantEightyThree := by
    simp only [EightyThreePosCap, scalarSquareLinearEightyThree, scalarCenterEightyThree,
      scalarLinearCoeffEightyThree, scalarConstantEightyThree]
    ring_nf
  have hP : 0 ≤ EightyThreePosCap * ((82 + X ^ 2) * (1 + X)) -
      (-X ^ 2 + 164 * X + 82) := by
    rw [hid]
    exact add_nonneg (add_nonneg hprod hlin) hconst
  linarith

/-- Cauchy reduction for the eighty-three-entry scalar envelope. -/
lemma normalized_eightyThree_le_eightyThreePosCap_of_sq_sum_le {X Y : ℝ}
    (hX : 0 ≤ X) (hXY : X ^ 2 ≤ 82 * Y) :
    2 / (1 + Y) - 1 / (1 + X) ≤ EightyThreePosCap := by
  have hY : 0 ≤ Y := by nlinarith [sq_nonneg X]
  have hYden : 0 < 1 + Y := by linarith
  have hXsqden : 0 < 82 + X ^ 2 := by positivity
  have hcompare : 2 / (1 + Y) ≤ 164 / (82 + X ^ 2) := by
    apply (div_le_div_iff₀ hYden hXsqden).2
    nlinarith
  exact (sub_le_sub_right hcompare (1 / (1 + X))).trans
    (normalized_eightyThree_le_eightyThreePosCap hX)

/-- Eighty-three-entry exponent-two absolute-coefficient cap. -/
lemma sum_abs_menuCoeff_two_le_EightyThreeCap {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 83) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) :
    (∑ a ∈ t, |SafeAgents.Rough.menuCoeff t 2 q a|) ≤ EightyThreeCap := by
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
    (A := A) (t := t) 83 (by norm_num) ht hcard hp hpsum
    (c := EightyThreePosCap)
    (fun hX hXY => normalized_eightyThree_le_eightyThreePosCap_of_sq_sum_le hX hXY)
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
        2 * EightyThreePosCap - 1 := hbound
    _ = EightyThreeCap := by norm_num [EightyThreePosCap, EightyThreeCap]

/-- The eighty-three-entry cap packaged as a finite menu-mean bound. -/
lemma menuMeanBound_fin_eightyThree_two_EightyThreeCap :
    MenuMeanBound (Fin 83) 83 2 EightyThreeCap := by
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_two_le_EightyThreeCap ht hcard hq

/-- The eighty-three-entry cap uniformly over all action types. -/
lemma universalMenuBound_eightyThree_two_EightyThreeCap :
    UniversalMenuBound 83 2 EightyThreeCap := by
  classical
  intro Ar
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_two_le_EightyThreeCap ht hcard hq

/-- Upper bound for the sharp eighty-three-entry exponent-two constant. -/
lemma sharpMenuConstant_eightyThree_two_le_EightyThreeCap :
    sharpMenuConstant 83 2 ≤ EightyThreeCap :=
  sharpMenuConstant_le_of_bound (by norm_num) universalMenuBound_eightyThree_two_EightyThreeCap


/-! ## A matching symmetric eighty-three-entry witness -/

/-- The symmetric eighty-three-entry menu `(1, r, ..., r)`. -/
noncomputable def EightyThreeQOfTwo (r : ℝ) : Fin 83 → ℝ :=
  fun i => if i = 0 then 1 else r

lemma EightyThreeQOfTwo_pos {r : ℝ} (hr : 0 < r) : ∀ i, 0 < EightyThreeQOfTwo r i := by
  intro i
  by_cases h : i = 0
  · simp [EightyThreeQOfTwo, h]
  · simp [EightyThreeQOfTwo, h, hr]

lemma sum_univ_EightyThree_rpow_neg_two (r : ℝ) :
    (∑ b : Fin 83, (EightyThreeQOfTwo r b) ^ (-2 : ℝ)) =
      1 + 82 * r ^ (-2 : ℝ) := by
  rw [Fin.sum_univ_succ]
  simp [EightyThreeQOfTwo, Finset.sum_const, nsmul_eq_mul]

lemma sum_univ_EightyThree_rpow_neg_one (r : ℝ) :
    (∑ b : Fin 83, (EightyThreeQOfTwo r b) ^ (-1 : ℝ)) =
      1 + 82 * r ^ (-1 : ℝ) := by
  rw [Fin.sum_univ_succ]
  simp [EightyThreeQOfTwo, Finset.sum_const, nsmul_eq_mul]

noncomputable def symDenEightyThree (r : ℝ) : ℝ := (r ^ 2 + 82) * (r + 82)
noncomputable def symZeroEightyThree (r : ℝ) : ℝ :=
  (r ^ 3 + 164 * r ^ 2 - 82 * r) / symDenEightyThree r
noncomputable def symOtherEightyThree (r : ℝ) : ℝ :=
  (-r ^ 2 + 2 * r + 82) / symDenEightyThree r
noncomputable def symValueEightyThree (r : ℝ) : ℝ :=
  (r ^ 3 + 246 * r ^ 2 - 246 * r - 6724) / symDenEightyThree r

lemma symDenEightyThree_pos {r : ℝ} (hr : 0 < r) : 0 < symDenEightyThree r := by
  unfold symDenEightyThree
  positivity

lemma menuCoeff_EightyThreeQOfTwo_zero {r : ℝ} (hr : 0 < r) :
    menuCoeff (Finset.univ : Finset (Fin 83)) 2 (EightyThreeQOfTwo r) 0 =
      symZeroEightyThree r := by
  unfold menuCoeff menuDenWeight menuNumWeight symZeroEightyThree symDenEightyThree
  have h12 : (1 - 2 : ℝ) = -1 := by norm_num
  have h21 : (2 - 1 : ℝ) = 1 := by norm_num
  simp only [h21, h12]
  rw [sum_univ_EightyThree_rpow_neg_two, sum_univ_EightyThree_rpow_neg_one]
  simp [EightyThreeQOfTwo]
  rw [Real.rpow_neg_one]
  field_simp [hr.ne']
  ring

lemma menuCoeff_EightyThreeQOfTwo_succ {r : ℝ} (hr : 0 < r) (j : Fin 82) :
    menuCoeff (Finset.univ : Finset (Fin 83)) 2 (EightyThreeQOfTwo r) j.succ =
      symOtherEightyThree r := by
  unfold menuCoeff menuDenWeight menuNumWeight symOtherEightyThree symDenEightyThree
  have h12 : (1 - 2 : ℝ) = -1 := by norm_num
  have h21 : (2 - 1 : ℝ) = 1 := by norm_num
  simp only [h21, h12]
  rw [sum_univ_EightyThree_rpow_neg_two, sum_univ_EightyThree_rpow_neg_one]
  simp [EightyThreeQOfTwo, Fin.succ_ne_zero]
  rw [Real.rpow_neg_one]
  field_simp [hr.ne']
  ring

/-- In the one-positive/eighty-two-negative sign regime, the absolute sum is
`symValueEightyThree`. -/
lemma coeffSum_EightyThreeQOfTwo_of_eleven_le {r : ℝ} (hr : 11 ≤ r) :
    (∑ a : Fin 83, |menuCoeff (Finset.univ : Finset (Fin 83)) 2
      (EightyThreeQOfTwo r) a|) = symValueEightyThree r := by
  have hr0 : 0 < r := by linarith
  have hD := symDenEightyThree_pos hr0
  have hzeroNum : 0 ≤ r ^ 3 + 164 * r ^ 2 - 82 * r := by
    have hfac : 0 ≤ r * (r ^ 2 + 164 * r - 82) := by
      apply mul_nonneg hr0.le
      nlinarith [sq_nonneg r, hr]
    nlinarith [hfac]
  have hotherNum : -r ^ 2 + 2 * r + 82 ≤ 0 := by
    have hnon : 0 ≤ (r - 11) * (r + 9) :=
      mul_nonneg (by linarith) (by linarith)
    nlinarith [hnon]
  have hzero : 0 ≤ symZeroEightyThree r := div_nonneg hzeroNum hD.le
  have hother : symOtherEightyThree r ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg hotherNum hD.le
  rw [Fin.sum_univ_succ]
  have h0 : |menuCoeff (Finset.univ : Finset (Fin 83)) 2
      (EightyThreeQOfTwo r) 0| = symZeroEightyThree r := by
    rw [menuCoeff_EightyThreeQOfTwo_zero hr0]
    exact abs_of_nonneg hzero
  have hsucc : ∀ j : Fin 82,
      |menuCoeff (Finset.univ : Finset (Fin 83)) 2 (EightyThreeQOfTwo r) j.succ| =
        -symOtherEightyThree r := by
    intro j
    rw [menuCoeff_EightyThreeQOfTwo_succ hr0 j]
    exact abs_of_nonpos hother
  rw [h0, Finset.sum_congr rfl (fun j _ => hsucc j)]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  unfold symValueEightyThree symZeroEightyThree symOtherEightyThree
  field_simp [hD.ne']
  ring

/-- Every point in the symmetric sign regime lower-bounds every sharp
constant with budget at least 83. -/
theorem EightyThreeQOfTwo_le_sharpMenuConstant {K : ℕ} (hK : 83 ≤ K)
    {r : ℝ} (hr : 11 ≤ r) :
    symValueEightyThree r ≤ sharpMenuConstant K 2 := by
  apply le_sharpMenuConstant_of_lowerBound (by norm_num : (1 : ℝ) ≤ 2)
  intro d hd
  have h83 : MenuMeanBound (Fin 83) 83 2 d :=
    SafeAgents.Rough.MenuNormalize.menuMeanBound_of_embedding (Fin.castLEEmb hK)
      (SafeAgents.Rough.MenuNormalize.menuMeanBound_mono_budget hK (hd (Fin K)))
  have hle := SafeAgents.Rough.Cap3.Bridge.coeffSum_le_of_menuMeanBound
    (t := (Finset.univ : Finset (Fin 83))) (by exact ⟨0, by simp⟩) (by simp)
    (q := EightyThreeQOfTwo r) (fun a _ => EightyThreeQOfTwo_pos (by linarith) a) h83
  rwa [coeffSum_EightyThreeQOfTwo_of_eleven_le hr] at hle

/-- The rational symmetric ratio `82 / scalarCenterEightyThree`. -/
noncomputable def witnessREightyThree : ℝ := (41000000000000000000000000000000000000000000000000000000000000000 / 1110457101061809227822574097187593308966031274472769110739905537)

/-- Exact absolute-coefficient-sum value at `witnessREightyThree`. -/
noncomputable def witnessValueEightyThree : ℝ := (75324117976828301191254868582854155561861276535976494914019180440576525034254529808875160886128636346067634389712071030668546601054934803232141104956962000253429325168003402971064568575310847 / 35000249336941458297306578657243218667399050999538729859190791667477897298689926945131371952349324172767036269317344625648195029945065196767858895043037999746570674831996597028935431424689153)

lemma witnessREightyThree_eq_82_div_scalarCenterEightyThree :
    witnessREightyThree = 82 / scalarCenterEightyThree := by
  norm_num [witnessREightyThree, scalarCenterEightyThree]

lemma witnessREightyThree_eleven_le : 11 ≤ witnessREightyThree := by
  norm_num [witnessREightyThree]

lemma symValueEightyThree_witnessREightyThree :
    symValueEightyThree witnessREightyThree = witnessValueEightyThree := by
  norm_num [symValueEightyThree, symDenEightyThree, witnessREightyThree,
    witnessValueEightyThree]

lemma coeffSum_witnessREightyThree :
    (∑ a : Fin 83, |menuCoeff (Finset.univ : Finset (Fin 83)) 2
      (EightyThreeQOfTwo witnessREightyThree) a|) = witnessValueEightyThree := by
  rw [coeffSum_EightyThreeQOfTwo_of_eleven_le witnessREightyThree_eleven_le]
  exact symValueEightyThree_witnessREightyThree

theorem witnessValueEightyThree_le_sharpMenuConstant {K : ℕ} (hK : 83 ≤ K) :
    witnessValueEightyThree ≤ sharpMenuConstant K 2 := by
  have h := EightyThreeQOfTwo_le_sharpMenuConstant hK
    (r := witnessREightyThree) witnessREightyThree_eleven_le
  rwa [symValueEightyThree_witnessREightyThree] at h

/-- Rational bracket for the eighty-three-entry sharp constant. -/
theorem sharpMenuConstant_eightyThree_two_bracket :
    witnessValueEightyThree ≤ sharpMenuConstant 83 2 ∧
      sharpMenuConstant 83 2 ≤ EightyThreeCap :=
  ⟨witnessValueEightyThree_le_sharpMenuConstant (by norm_num),
    sharpMenuConstant_eightyThree_two_le_EightyThreeCap⟩

lemma eightyThree_two_bracket_width_lt_1e62 :
    0 < EightyThreeCap - witnessValueEightyThree ∧
      EightyThreeCap - witnessValueEightyThree < 1 / 10 ^ 62 := by
  constructor <;> norm_num [EightyThreeCap, witnessValueEightyThree]

end SafeAgents.Rough.Cap4.EightyThreeTwoMergeM10
