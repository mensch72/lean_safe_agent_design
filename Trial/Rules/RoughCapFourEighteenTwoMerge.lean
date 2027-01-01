import Trial.Rules.RoughCapSeventeenTwoMerge

/-!
# Eighteen-entry exponent-two cap by merging negative coefficients

For at most eighteen entries there are at most seventeen negative coefficients.
Cauchy--Schwarz and the general normalized merge reduce the absolute
coefficient sum to `34 / (17 + X²) - 1 / (1 + X)`.  The exact
square-plus-nonnegative-linear certificate below bounds this scalar envelope.
A rational symmetric witness gives a sharp-constant bracket of width below
`10⁻³⁰`.

The maximizing critical point satisfies
`X⁴ - 68X³ - 102X² - 68X + 289 = 0`.  The rational center used below is a
35-digit truncation of its relevant positive root; all subsequent constants
are exact rational numbers, and the certificate itself needs no numerical
approximation.
-/

namespace SafeAgents.Rough.Cap4.EighteenTwoMergeM1

open scoped Real
open Finset Set
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.FiniteMenuCap
open SafeAgents.Rough.Cap3.SharpBudget
open SafeAgents.Rough.Cap3.Bridge

variable {A : Type} [DecidableEq A]

/-! ## Exponent-two upper bound for `K = 18` -/

/-- Positive scalar cap for the eighteen-entry envelope. -/
noncomputable def EighteenPosCap : ℝ := (6954587173428161923568502961497 / 5000000000000000000000000000000)

/-- Absolute-coefficient cap for eighteen entries at exponent two. -/
noncomputable def EighteenCap : ℝ := (4454587173428161923568502961497 / 2500000000000000000000000000000)

/-- Center of the square in the exact scalar certificate. -/
noncomputable def scalarCenterEighteen : ℝ := (55162266777826819912992017356931411 / 50000000000000000000000000000000000)

/-- Linear factor multiplying the square in the scalar certificate. -/
noncomputable def scalarSquareLinearEighteen : ℝ := (682495472326000872923481091000337031270913887046399286653802882267 / 125000000000000000000000000000000000000000000000000000000000000000)

/-- Remaining nonnegative linear coefficient in the scalar certificate. -/
noncomputable def scalarLinearCoeffEighteen : ℝ := (49572998749194241981869604025556836243784383464138187291581467281566211 / 12500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)

/-- Remaining positive constant in the scalar certificate. -/
noncomputable def scalarConstantEighteen : ℝ := (710181647109958476710349985753785319848591589472566971434104237057252423516002912601369187267550339282093 / 312500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)

/-- Exact square-plus-nonnegative-linear certificate for the `n = 17` scalar
envelope.  Every coefficient on the right is nonnegative on `X ≥ 0`. -/
lemma normalized_eighteen_le_eighteenPosCap {X : ℝ} (hX : 0 ≤ X) :
    34 / (17 + X ^ 2) - 1 / (1 + X) ≤ EighteenPosCap := by
  have hXden : 0 < 1 + X := by linarith
  have hXsqden : 0 < 17 + X ^ 2 := by positivity
  have hden : 0 < (17 + X ^ 2) * (1 + X) := mul_pos hXsqden hXden
  have hg : 34 / (17 + X ^ 2) - 1 / (1 + X) =
      (-X ^ 2 + 34 * X + 17) / ((17 + X ^ 2) * (1 + X)) := by
    field_simp [hXden.ne', hXsqden.ne']
    ring
  rw [hg, div_le_iff₀ hden]
  have hfac : 0 ≤ EighteenPosCap * X + scalarSquareLinearEighteen := by
    have hmul : 0 ≤ EighteenPosCap * X :=
      mul_nonneg (by norm_num [EighteenPosCap]) hX
    have hq : 0 ≤ scalarSquareLinearEighteen := by
      norm_num [scalarSquareLinearEighteen]
    linarith
  have hprod : 0 ≤ (EighteenPosCap * X + scalarSquareLinearEighteen) *
      (X - scalarCenterEighteen) ^ 2 := mul_nonneg hfac (sq_nonneg _)
  have hlin : 0 ≤ scalarLinearCoeffEighteen * X :=
    mul_nonneg (by norm_num [scalarLinearCoeffEighteen]) hX
  have hconst : 0 ≤ scalarConstantEighteen := by
    norm_num [scalarConstantEighteen]
  have hid : EighteenPosCap * ((17 + X ^ 2) * (1 + X)) -
      (-X ^ 2 + 34 * X + 17) =
      (EighteenPosCap * X + scalarSquareLinearEighteen) *
          (X - scalarCenterEighteen) ^ 2 +
        scalarLinearCoeffEighteen * X + scalarConstantEighteen := by
    simp only [EighteenPosCap, scalarSquareLinearEighteen, scalarCenterEighteen,
      scalarLinearCoeffEighteen, scalarConstantEighteen]
    ring
  have hP : 0 ≤ EighteenPosCap * ((17 + X ^ 2) * (1 + X)) -
      (-X ^ 2 + 34 * X + 17) := by
    rw [hid]
    exact add_nonneg (add_nonneg hprod hlin) hconst
  linarith

/-- Cauchy reduction for the eighteen-entry scalar envelope. -/
lemma normalized_eighteen_le_eighteenPosCap_of_sq_sum_le {X Y : ℝ}
    (hX : 0 ≤ X) (hXY : X ^ 2 ≤ 17 * Y) :
    2 / (1 + Y) - 1 / (1 + X) ≤ EighteenPosCap := by
  have hY : 0 ≤ Y := by nlinarith [sq_nonneg X]
  have hYden : 0 < 1 + Y := by linarith
  have hXsqden : 0 < 17 + X ^ 2 := by positivity
  have hcompare : 2 / (1 + Y) ≤ 34 / (17 + X ^ 2) := by
    apply (div_le_div_iff₀ hYden hXsqden).2
    nlinarith
  exact (sub_le_sub_right hcompare (1 / (1 + X))).trans
    (normalized_eighteen_le_eighteenPosCap hX)

/-- Eighteen-entry exponent-two absolute-coefficient cap. -/
lemma sum_abs_menuCoeff_two_le_eighteenCap {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 18) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) :
    (∑ a ∈ t, |SafeAgents.Rough.menuCoeff t 2 q a|) ≤ EighteenCap := by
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
    (A := A) (t := t) 18 (by norm_num) ht hcard hp hpsum
    (c := EighteenPosCap)
    (fun hX hXY => normalized_eighteen_le_eighteenPosCap_of_sq_sum_le hX hXY)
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
        2 * EighteenPosCap - 1 := hbound
    _ = EighteenCap := by norm_num [EighteenPosCap, EighteenCap]

/-- The eighteen-entry cap packaged as a finite menu-mean bound. -/
lemma menuMeanBound_fin_eighteen_two_eighteenCap :
    MenuMeanBound (Fin 18) 18 2 EighteenCap := by
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_two_le_eighteenCap ht hcard hq

/-- The eighteen-entry cap uniformly over all action types. -/
lemma universalMenuBound_eighteen_two_eighteenCap :
    UniversalMenuBound 18 2 EighteenCap := by
  classical
  intro Ar
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_two_le_eighteenCap ht hcard hq

/-- Upper bound for the sharp eighteen-entry exponent-two constant. -/
lemma sharpMenuConstant_eighteen_two_le_eighteenCap :
    sharpMenuConstant 18 2 ≤ EighteenCap :=
  sharpMenuConstant_le_of_bound (by norm_num) universalMenuBound_eighteen_two_eighteenCap


/-! ## A matching symmetric eighteen-entry witness -/

/-- Expansion of a finite sum over `Fin 18`. -/
lemma sum_univ_eighteen {M : Type} [AddCommMonoid M] (f : Fin 18 → M) :
    ∑ i, f i = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 + f 11 + f 12 + f 13 + f 14 + f 15 + f 16 + f 17 := by
  rw [Fin.sum_univ_castSucc,
    SafeAgents.Rough.Cap4.SeventeenTwoMergeM10.sum_univ_seventeen]
  rfl

/-- The symmetric eighteen-entry menu `(1, r, ..., r)`. -/
noncomputable def EighteenQOfTwo (r : ℝ) : Fin 18 → ℝ :=
  fun i => if i = 0 then 1 else r

lemma EighteenQOfTwo_pos {r : ℝ} (hr : 0 < r) : ∀ i, 0 < EighteenQOfTwo r i := by
  intro i
  fin_cases i <;> norm_num [EighteenQOfTwo, hr]

noncomputable def symDenEighteenTwo (r : ℝ) : ℝ := (r ^ 2 + 17) * (r + 17)
noncomputable def symZeroEighteenTwo (r : ℝ) : ℝ :=
  (r ^ 3 + 34 * r ^ 2 - 17 * r) / symDenEighteenTwo r
noncomputable def symOtherEighteenTwo (r : ℝ) : ℝ :=
  (-r ^ 2 + 2 * r + 17) / symDenEighteenTwo r
noncomputable def symValueEighteenTwo (r : ℝ) : ℝ :=
  (r ^ 3 + 51 * r ^ 2 - 51 * r - 289) / symDenEighteenTwo r

lemma symDenEighteenTwo_pos {r : ℝ} (hr : 0 < r) : 0 < symDenEighteenTwo r := by
  unfold symDenEighteenTwo
  positivity

/-- Exact formula for the exponent-two coefficients of the symmetric menu. -/
lemma menuCoeff_EighteenQOfTwo_apply {r : ℝ} (hr : 0 < r) (a : Fin 18) :
    menuCoeff (Finset.univ : Finset (Fin 18)) 2 (EighteenQOfTwo r) a =
      if a = 0 then symZeroEighteenTwo r else symOtherEighteenTwo r := by
  fin_cases a <;>
    norm_num [EighteenQOfTwo, symZeroEighteenTwo, symOtherEighteenTwo,
      symDenEighteenTwo, menuCoeff, menuDenWeight, menuNumWeight, sum_univ_eighteen,
      Real.rpow_neg, Real.rpow_neg_one, Real.rpow_natCast] <;>
    field_simp [hr.ne'] <;> ring

/-- In the one-positive/17-negative sign regime, the absolute sum is
`symValueEighteenTwo`. -/
lemma coeffSum_EighteenQOfTwo_of_six_le {r : ℝ} (hr : 6 ≤ r) :
    (∑ a : Fin 18, |menuCoeff (Finset.univ : Finset (Fin 18)) 2
      (EighteenQOfTwo r) a|) = symValueEighteenTwo r := by
  have hr0 : 0 < r := by linarith
  have hD := symDenEighteenTwo_pos hr0
  have hzeroNum : 0 ≤ r ^ 3 + 34 * r ^ 2 - 17 * r := by
    rw [show r ^ 3 + 34 * r ^ 2 - 17 * r =
      r * (r ^ 2 + 34 * r - 17) by ring]
    exact mul_nonneg hr0.le (by nlinarith [sq_nonneg (r - 6)])
  have hotherNum : -r ^ 2 + 2 * r + 17 ≤ 0 := by
    have hnon : 0 ≤ (r - 6) * (r + 4) := mul_nonneg (by linarith) (by linarith)
    nlinarith
  have hzero : 0 ≤ symZeroEighteenTwo r := div_nonneg hzeroNum hD.le
  have hother : symOtherEighteenTwo r ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg hotherNum hD.le
  have h0 : menuCoeff (Finset.univ : Finset (Fin 18)) 2 (EighteenQOfTwo r) 0 =
      symZeroEighteenTwo r := by
    simpa using menuCoeff_EighteenQOfTwo_apply hr0 0
  have h1 : menuCoeff (Finset.univ : Finset (Fin 18)) 2 (EighteenQOfTwo r) 1 =
      symOtherEighteenTwo r := by
    simpa using menuCoeff_EighteenQOfTwo_apply hr0 1
  have h2 : menuCoeff (Finset.univ : Finset (Fin 18)) 2 (EighteenQOfTwo r) 2 =
      symOtherEighteenTwo r := by
    simpa using menuCoeff_EighteenQOfTwo_apply hr0 2
  have h3 : menuCoeff (Finset.univ : Finset (Fin 18)) 2 (EighteenQOfTwo r) 3 =
      symOtherEighteenTwo r := by
    simpa using menuCoeff_EighteenQOfTwo_apply hr0 3
  have h4 : menuCoeff (Finset.univ : Finset (Fin 18)) 2 (EighteenQOfTwo r) 4 =
      symOtherEighteenTwo r := by
    simpa using menuCoeff_EighteenQOfTwo_apply hr0 4
  have h5 : menuCoeff (Finset.univ : Finset (Fin 18)) 2 (EighteenQOfTwo r) 5 =
      symOtherEighteenTwo r := by
    simpa using menuCoeff_EighteenQOfTwo_apply hr0 5
  have h6 : menuCoeff (Finset.univ : Finset (Fin 18)) 2 (EighteenQOfTwo r) 6 =
      symOtherEighteenTwo r := by
    simpa using menuCoeff_EighteenQOfTwo_apply hr0 6
  have h7 : menuCoeff (Finset.univ : Finset (Fin 18)) 2 (EighteenQOfTwo r) 7 =
      symOtherEighteenTwo r := by
    simpa using menuCoeff_EighteenQOfTwo_apply hr0 7
  have h8 : menuCoeff (Finset.univ : Finset (Fin 18)) 2 (EighteenQOfTwo r) 8 =
      symOtherEighteenTwo r := by
    simpa using menuCoeff_EighteenQOfTwo_apply hr0 8
  have h9 : menuCoeff (Finset.univ : Finset (Fin 18)) 2 (EighteenQOfTwo r) 9 =
      symOtherEighteenTwo r := by
    simpa using menuCoeff_EighteenQOfTwo_apply hr0 9
  have h10 : menuCoeff (Finset.univ : Finset (Fin 18)) 2 (EighteenQOfTwo r) 10 =
      symOtherEighteenTwo r := by
    simpa using menuCoeff_EighteenQOfTwo_apply hr0 10
  have h11 : menuCoeff (Finset.univ : Finset (Fin 18)) 2 (EighteenQOfTwo r) 11 =
      symOtherEighteenTwo r := by
    simpa using menuCoeff_EighteenQOfTwo_apply hr0 11
  have h12 : menuCoeff (Finset.univ : Finset (Fin 18)) 2 (EighteenQOfTwo r) 12 =
      symOtherEighteenTwo r := by
    simpa using menuCoeff_EighteenQOfTwo_apply hr0 12
  have h13 : menuCoeff (Finset.univ : Finset (Fin 18)) 2 (EighteenQOfTwo r) 13 =
      symOtherEighteenTwo r := by
    simpa using menuCoeff_EighteenQOfTwo_apply hr0 13
  have h14 : menuCoeff (Finset.univ : Finset (Fin 18)) 2 (EighteenQOfTwo r) 14 =
      symOtherEighteenTwo r := by
    simpa using menuCoeff_EighteenQOfTwo_apply hr0 14
  have h15 : menuCoeff (Finset.univ : Finset (Fin 18)) 2 (EighteenQOfTwo r) 15 =
      symOtherEighteenTwo r := by
    simpa using menuCoeff_EighteenQOfTwo_apply hr0 15
  have h16 : menuCoeff (Finset.univ : Finset (Fin 18)) 2 (EighteenQOfTwo r) 16 =
      symOtherEighteenTwo r := by
    simpa using menuCoeff_EighteenQOfTwo_apply hr0 16
  have h17 : menuCoeff (Finset.univ : Finset (Fin 18)) 2 (EighteenQOfTwo r) 17 =
      symOtherEighteenTwo r := by
    simpa using menuCoeff_EighteenQOfTwo_apply hr0 17
  rw [sum_univ_eighteen, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17]
  simp only [abs_of_nonneg hzero, abs_of_nonpos hother]
  unfold symValueEighteenTwo symZeroEighteenTwo symOtherEighteenTwo
  field_simp [hD.ne']
  ring

/-- Every point in the symmetric sign regime lower-bounds every sharp
constant with budget at least 18. -/
theorem EighteenQOfTwo_le_sharpMenuConstant {K : ℕ} (hK : 18 ≤ K)
    {r : ℝ} (hr : 6 ≤ r) :
    symValueEighteenTwo r ≤ sharpMenuConstant K 2 := by
  apply le_sharpMenuConstant_of_lowerBound (by norm_num : (1 : ℝ) ≤ 2)
  intro d hd
  have h18 : MenuMeanBound (Fin 18) 18 2 d :=
    SafeAgents.Rough.MenuNormalize.menuMeanBound_of_embedding (Fin.castLEEmb hK)
      (SafeAgents.Rough.MenuNormalize.menuMeanBound_mono_budget hK (hd (Fin K)))
  have hle := SafeAgents.Rough.Cap3.Bridge.coeffSum_le_of_menuMeanBound
    (t := (Finset.univ : Finset (Fin 18))) (by exact ⟨0, by simp⟩) (by simp)
    (q := EighteenQOfTwo r) (fun a _ => EighteenQOfTwo_pos (by linarith) a) h18
  rwa [coeffSum_EighteenQOfTwo_of_six_le hr] at hle

/-- The rational symmetric ratio `17 / scalarCenterEighteen`. -/
noncomputable def witnessREighteen : ℝ := (850000000000000000000000000000000000 / 55162266777826819912992017356931411)

/-- Exact absolute-coefficient-sum value at `witnessREighteen`. -/
noncomputable def witnessValueEighteen : ℝ := (8533905742947668375926734000704031662464127653586528674787135879199505585819821302591782882345766193220469 / 4789392041676077360385540268914563210086015366803214840563663504955402314180178697408217117654233806779531)

lemma witnessREighteen_eq_17_div_scalarCenterEighteen :
    witnessREighteen = 17 / scalarCenterEighteen := by
  norm_num [witnessREighteen, scalarCenterEighteen]

lemma witnessREighteen_six_le : 6 ≤ witnessREighteen := by
  norm_num [witnessREighteen]

lemma symValueEighteenTwo_witnessREighteen :
    symValueEighteenTwo witnessREighteen = witnessValueEighteen := by
  norm_num [symValueEighteenTwo, symDenEighteenTwo, witnessREighteen,
    witnessValueEighteen]

lemma coeffSum_witnessREighteen :
    (∑ a : Fin 18, |menuCoeff (Finset.univ : Finset (Fin 18)) 2
      (EighteenQOfTwo witnessREighteen) a|) = witnessValueEighteen := by
  rw [coeffSum_EighteenQOfTwo_of_six_le witnessREighteen_six_le]
  exact symValueEighteenTwo_witnessREighteen

theorem witnessValueEighteen_le_sharpMenuConstant {K : ℕ} (hK : 18 ≤ K) :
    witnessValueEighteen ≤ sharpMenuConstant K 2 := by
  have h := EighteenQOfTwo_le_sharpMenuConstant hK
    (r := witnessREighteen) witnessREighteen_six_le
  rwa [symValueEighteenTwo_witnessREighteen] at h

/-- Near-optimal exact rational bracket for the eighteen-entry sharp constant. -/
theorem sharpMenuConstant_eighteen_two_bracket :
    witnessValueEighteen ≤ sharpMenuConstant 18 2 ∧
      sharpMenuConstant 18 2 ≤ EighteenCap :=
  ⟨witnessValueEighteen_le_sharpMenuConstant (by norm_num),
    sharpMenuConstant_eighteen_two_le_eighteenCap⟩

lemma eighteen_two_bracket_width_lt :
    0 < EighteenCap - witnessValueEighteen ∧
      EighteenCap - witnessValueEighteen < 1 / 10 ^ 30 := by
  constructor <;> norm_num [EighteenCap, witnessValueEighteen]

lemma eighteen_two_bracket_width_lt_1e20 :
    0 < EighteenCap - witnessValueEighteen ∧
      EighteenCap - witnessValueEighteen < 1 / 10 ^ 20 := by
  have h := eighteen_two_bracket_width_lt
  exact ⟨h.1, lt_trans h.2 (by norm_num)⟩

end SafeAgents.Rough.Cap4.EighteenTwoMergeM1
