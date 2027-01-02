import Trial.Rules.RoughCapFourTenTwoMerge

/-!
# Eighty-two-entry exponent-two cap by merging negative coefficients

For at most eighty-two entries there are at most eighty-one negative
coefficients.  Cauchy--Schwarz and the general normalized merge reduce the
absolute coefficient sum to `162 / (81 + X²) - 1 / (1 + X)`.  The exact
square-plus-nonnegative-linear certificate below bounds this scalar envelope.
A rational symmetric witness gives a bracket of width below `10⁻⁶²`.

All constants are exact rational numbers; the certificate itself needs no
numerical approximation.  The maximizing critical point is the positive root
near `2.209711640995` of `X⁴ - 324X³ - 486X² - 324X + 6561 = 0`.
`scalarCenterEightyTwo` is the least multiple of `10⁻⁶³` above that root,
and `EightyTwoPosCap` is the least multiple of `10⁻⁶¹` above the envelope
value at that center.  Both residual coefficients in the certificate are
positive.  The matching symmetric witness is taken at
`r = 81 / scalarCenterEightyTwo` and lies in the sign regime `r ≥ 11`.
-/

namespace SafeAgents.Rough.Cap4.EightyTwoTwoMergeM10

open scoped Real
open Finset Set
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.FiniteMenuCap
open SafeAgents.Rough.Cap3.SharpBudget
open SafeAgents.Rough.Cap3.Bridge

variable {A : Type} [DecidableEq A]

/-! ## Exponent-two upper bound for `K = 82` -/

/-- Positive scalar cap for the eighty-two-entry envelope. -/
noncomputable def EightyTwoPosCap : ℝ := (15747365227970675989391952678770861339035773054335352539158713 / 10000000000000000000000000000000000000000000000000000000000000)

/-- Absolute-coefficient cap for eighty-two entries at exponent two. -/
noncomputable def EightyTwoCap : ℝ := (10747365227970675989391952678770861339035773054335352539158713 / 5000000000000000000000000000000000000000000000000000000000000)

/-- Center of the square in the exact scalar certificate. -/
noncomputable def scalarCenterEightyTwo : ℝ := (2209711640994777365212318392331684007613440636153664924045795353 / 1000000000000000000000000000000000000000000000000000000000000000)

/-- Linear factor multiplying the square in the scalar certificate. -/
noncomputable def scalarSquareLinearEightyTwo : ℝ := (47670818873228516797640639322653275058590153987704603522559830992036347911066784227459501056519612532755674306993031584860689 / 5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)

/-- Remaining nonnegative linear coefficient in the scalar certificate. -/
noncomputable def scalarLinearCoeffEightyTwo : ℝ := (2571601749668251393253993369288163310549746233320130536723793558028300663144112817972708329652798377198651592727224442125734651 / 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)

/-- Remaining positive constant in the scalar certificate. -/
noncomputable def scalarConstantEightyTwo : ℝ := (555876022625800084749693194788461624837517087101913110980539381190443604203389692026323184441323141888994802102031640036203006206456190043812206133783201941556763093391024790847462424374399 / 5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)

/-- Exact square-plus-nonnegative-linear certificate for the `n = 81` scalar
envelope.  Every coefficient on the right is nonnegative on `X ≥ 0`. -/
lemma normalized_eightyTwo_le_eightyTwoPosCap {X : ℝ} (hX : 0 ≤ X) :
    162 / (81 + X ^ 2) - 1 / (1 + X) ≤ EightyTwoPosCap := by
  have hXden : 0 < 1 + X := by linarith
  have hXsqden : 0 < 81 + X ^ 2 := by positivity
  have hden : 0 < (81 + X ^ 2) * (1 + X) := mul_pos hXsqden hXden
  have hg : 162 / (81 + X ^ 2) - 1 / (1 + X) =
      (-X ^ 2 + 162 * X + 81) / ((81 + X ^ 2) * (1 + X)) := by
    field_simp [hXden.ne', hXsqden.ne']
    ring
  rw [hg, div_le_iff₀ hden]
  have hfac : 0 ≤ EightyTwoPosCap * X + scalarSquareLinearEightyTwo := by
    have hmul : 0 ≤ EightyTwoPosCap * X :=
      mul_nonneg (by norm_num [EightyTwoPosCap]) hX
    have hq : 0 ≤ scalarSquareLinearEightyTwo := by
      norm_num [scalarSquareLinearEightyTwo]
    linarith
  have hprod : 0 ≤ (EightyTwoPosCap * X + scalarSquareLinearEightyTwo) *
      (X - scalarCenterEightyTwo) ^ 2 := mul_nonneg hfac (sq_nonneg _)
  have hlin : 0 ≤ scalarLinearCoeffEightyTwo * X :=
    mul_nonneg (by norm_num [scalarLinearCoeffEightyTwo]) hX
  have hconst : 0 ≤ scalarConstantEightyTwo := by
    norm_num [scalarConstantEightyTwo]
  have hid : EightyTwoPosCap * ((81 + X ^ 2) * (1 + X)) -
      (-X ^ 2 + 162 * X + 81) =
      (EightyTwoPosCap * X + scalarSquareLinearEightyTwo) *
          (X - scalarCenterEightyTwo) ^ 2 +
        scalarLinearCoeffEightyTwo * X + scalarConstantEightyTwo := by
    simp only [EightyTwoPosCap, scalarSquareLinearEightyTwo, scalarCenterEightyTwo,
      scalarLinearCoeffEightyTwo, scalarConstantEightyTwo]
    ring_nf
  have hP : 0 ≤ EightyTwoPosCap * ((81 + X ^ 2) * (1 + X)) -
      (-X ^ 2 + 162 * X + 81) := by
    rw [hid]
    exact add_nonneg (add_nonneg hprod hlin) hconst
  linarith

/-- Cauchy reduction for the eighty-two-entry scalar envelope. -/
lemma normalized_eightyTwo_le_eightyTwoPosCap_of_sq_sum_le {X Y : ℝ}
    (hX : 0 ≤ X) (hXY : X ^ 2 ≤ 81 * Y) :
    2 / (1 + Y) - 1 / (1 + X) ≤ EightyTwoPosCap := by
  have hY : 0 ≤ Y := by nlinarith [sq_nonneg X]
  have hYden : 0 < 1 + Y := by linarith
  have hXsqden : 0 < 81 + X ^ 2 := by positivity
  have hcompare : 2 / (1 + Y) ≤ 162 / (81 + X ^ 2) := by
    apply (div_le_div_iff₀ hYden hXsqden).2
    nlinarith
  exact (sub_le_sub_right hcompare (1 / (1 + X))).trans
    (normalized_eightyTwo_le_eightyTwoPosCap hX)

/-- Eighty-two-entry exponent-two absolute-coefficient cap. -/
lemma sum_abs_menuCoeff_two_le_EightyTwoCap {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 82) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) :
    (∑ a ∈ t, |SafeAgents.Rough.menuCoeff t 2 q a|) ≤ EightyTwoCap := by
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
    (A := A) (t := t) 82 (by norm_num) ht hcard hp hpsum
    (c := EightyTwoPosCap)
    (fun hX hXY => normalized_eightyTwo_le_eightyTwoPosCap_of_sq_sum_le hX hXY)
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
        2 * EightyTwoPosCap - 1 := hbound
    _ = EightyTwoCap := by norm_num [EightyTwoPosCap, EightyTwoCap]

/-- The eighty-two-entry cap packaged as a finite menu-mean bound. -/
lemma menuMeanBound_fin_eightyTwo_two_EightyTwoCap :
    MenuMeanBound (Fin 82) 82 2 EightyTwoCap := by
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_two_le_EightyTwoCap ht hcard hq

/-- The eighty-two-entry cap uniformly over all action types. -/
lemma universalMenuBound_eightyTwo_two_EightyTwoCap :
    UniversalMenuBound 82 2 EightyTwoCap := by
  classical
  intro Ar
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_two_le_EightyTwoCap ht hcard hq

/-- Upper bound for the sharp eighty-two-entry exponent-two constant. -/
lemma sharpMenuConstant_eightyTwo_two_le_EightyTwoCap :
    sharpMenuConstant 82 2 ≤ EightyTwoCap :=
  sharpMenuConstant_le_of_bound (by norm_num) universalMenuBound_eightyTwo_two_EightyTwoCap


/-! ## A matching symmetric eighty-two-entry witness -/

/-- The symmetric eighty-two-entry menu `(1, r, ..., r)`. -/
noncomputable def EightyTwoQOfTwo (r : ℝ) : Fin 82 → ℝ :=
  fun i => if i = 0 then 1 else r

lemma EightyTwoQOfTwo_pos {r : ℝ} (hr : 0 < r) : ∀ i, 0 < EightyTwoQOfTwo r i := by
  intro i
  by_cases h : i = 0
  · simp [EightyTwoQOfTwo, h]
  · simp [EightyTwoQOfTwo, h, hr]

lemma sum_univ_EightyTwo_rpow_neg_two (r : ℝ) :
    (∑ b : Fin 82, (EightyTwoQOfTwo r b) ^ (-2 : ℝ)) =
      1 + 81 * r ^ (-2 : ℝ) := by
  rw [Fin.sum_univ_succ]
  simp [EightyTwoQOfTwo, Finset.sum_const, nsmul_eq_mul]

lemma sum_univ_EightyTwo_rpow_neg_one (r : ℝ) :
    (∑ b : Fin 82, (EightyTwoQOfTwo r b) ^ (-1 : ℝ)) =
      1 + 81 * r ^ (-1 : ℝ) := by
  rw [Fin.sum_univ_succ]
  simp [EightyTwoQOfTwo, Finset.sum_const, nsmul_eq_mul]

noncomputable def symDenEightyTwo (r : ℝ) : ℝ := (r ^ 2 + 81) * (r + 81)
noncomputable def symZeroEightyTwo (r : ℝ) : ℝ :=
  (r ^ 3 + 162 * r ^ 2 - 81 * r) / symDenEightyTwo r
noncomputable def symOtherEightyTwo (r : ℝ) : ℝ :=
  (-r ^ 2 + 2 * r + 81) / symDenEightyTwo r
noncomputable def symValueEightyTwo (r : ℝ) : ℝ :=
  (r ^ 3 + 243 * r ^ 2 - 243 * r - 6561) / symDenEightyTwo r

lemma symDenEightyTwo_pos {r : ℝ} (hr : 0 < r) : 0 < symDenEightyTwo r := by
  unfold symDenEightyTwo
  positivity

lemma menuCoeff_EightyTwoQOfTwo_zero {r : ℝ} (hr : 0 < r) :
    menuCoeff (Finset.univ : Finset (Fin 82)) 2 (EightyTwoQOfTwo r) 0 =
      symZeroEightyTwo r := by
  unfold menuCoeff menuDenWeight menuNumWeight symZeroEightyTwo symDenEightyTwo
  have h12 : (1 - 2 : ℝ) = -1 := by norm_num
  have h21 : (2 - 1 : ℝ) = 1 := by norm_num
  simp only [h21, h12]
  rw [sum_univ_EightyTwo_rpow_neg_two, sum_univ_EightyTwo_rpow_neg_one]
  simp [EightyTwoQOfTwo]
  rw [Real.rpow_neg_one]
  field_simp [hr.ne']
  ring

lemma menuCoeff_EightyTwoQOfTwo_succ {r : ℝ} (hr : 0 < r) (j : Fin 81) :
    menuCoeff (Finset.univ : Finset (Fin 82)) 2 (EightyTwoQOfTwo r) j.succ =
      symOtherEightyTwo r := by
  unfold menuCoeff menuDenWeight menuNumWeight symOtherEightyTwo symDenEightyTwo
  have h12 : (1 - 2 : ℝ) = -1 := by norm_num
  have h21 : (2 - 1 : ℝ) = 1 := by norm_num
  simp only [h21, h12]
  rw [sum_univ_EightyTwo_rpow_neg_two, sum_univ_EightyTwo_rpow_neg_one]
  simp [EightyTwoQOfTwo, Fin.succ_ne_zero]
  rw [Real.rpow_neg_one]
  field_simp [hr.ne']
  ring

/-- In the one-positive/eighty-one-negative sign regime, the absolute sum is
`symValueEightyTwo`. -/
lemma coeffSum_EightyTwoQOfTwo_of_eleven_le {r : ℝ} (hr : 11 ≤ r) :
    (∑ a : Fin 82, |menuCoeff (Finset.univ : Finset (Fin 82)) 2
      (EightyTwoQOfTwo r) a|) = symValueEightyTwo r := by
  have hr0 : 0 < r := by linarith
  have hD := symDenEightyTwo_pos hr0
  have hzeroNum : 0 ≤ r ^ 3 + 162 * r ^ 2 - 81 * r := by
    have hfac : 0 ≤ r * (r ^ 2 + 162 * r - 81) := by
      apply mul_nonneg hr0.le
      nlinarith [sq_nonneg r, hr]
    nlinarith [hfac]
  have hotherNum : -r ^ 2 + 2 * r + 81 ≤ 0 := by
    have hnon : 0 ≤ (r - 11) * (r + 9) :=
      mul_nonneg (by linarith) (by linarith)
    nlinarith [hnon]
  have hzero : 0 ≤ symZeroEightyTwo r := div_nonneg hzeroNum hD.le
  have hother : symOtherEightyTwo r ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg hotherNum hD.le
  rw [Fin.sum_univ_succ]
  have h0 : |menuCoeff (Finset.univ : Finset (Fin 82)) 2
      (EightyTwoQOfTwo r) 0| = symZeroEightyTwo r := by
    rw [menuCoeff_EightyTwoQOfTwo_zero hr0]
    exact abs_of_nonneg hzero
  have hsucc : ∀ j : Fin 81,
      |menuCoeff (Finset.univ : Finset (Fin 82)) 2 (EightyTwoQOfTwo r) j.succ| =
        -symOtherEightyTwo r := by
    intro j
    rw [menuCoeff_EightyTwoQOfTwo_succ hr0 j]
    exact abs_of_nonpos hother
  rw [h0, Finset.sum_congr rfl (fun j _ => hsucc j)]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  unfold symValueEightyTwo symZeroEightyTwo symOtherEightyTwo
  field_simp [hD.ne']
  ring

/-- Every point in the symmetric sign regime lower-bounds every sharp
constant with budget at least 82. -/
theorem EightyTwoQOfTwo_le_sharpMenuConstant {K : ℕ} (hK : 82 ≤ K)
    {r : ℝ} (hr : 11 ≤ r) :
    symValueEightyTwo r ≤ sharpMenuConstant K 2 := by
  apply le_sharpMenuConstant_of_lowerBound (by norm_num : (1 : ℝ) ≤ 2)
  intro d hd
  have h82 : MenuMeanBound (Fin 82) 82 2 d :=
    SafeAgents.Rough.MenuNormalize.menuMeanBound_of_embedding (Fin.castLEEmb hK)
      (SafeAgents.Rough.MenuNormalize.menuMeanBound_mono_budget hK (hd (Fin K)))
  have hle := SafeAgents.Rough.Cap3.Bridge.coeffSum_le_of_menuMeanBound
    (t := (Finset.univ : Finset (Fin 82))) (by exact ⟨0, by simp⟩) (by simp)
    (q := EightyTwoQOfTwo r) (fun a _ => EightyTwoQOfTwo_pos (by linarith) a) h82
  rwa [coeffSum_EightyTwoQOfTwo_of_eleven_le hr] at hle

/-- The rational symmetric ratio `81 / scalarCenterEightyTwo`. -/
noncomputable def witnessREightyTwo : ℝ := (81000000000000000000000000000000000000000000000000000000000000000 / 2209711640994777365212318392331684007613440636153664924045795353)

/-- Exact absolute-coefficient-sum value at `witnessREightyTwo`. -/
noncomputable def witnessValueEightyTwo : ℝ := (592521815724073032761498041147367277325052269200142753842066590486852549443180151760929004897432730381541371846388770453046546983705400797061645514879985795280757437440891941810248093073548023 / 275659104885539169872841189863735180998452269845143673256194363778243170416375761817090199154829788338813970011853842430240663798294599202938354485120014204719242562559108058189751906926451977)

lemma witnessREightyTwo_eq_81_div_scalarCenterEightyTwo :
    witnessREightyTwo = 81 / scalarCenterEightyTwo := by
  norm_num [witnessREightyTwo, scalarCenterEightyTwo]

lemma witnessREightyTwo_eleven_le : 11 ≤ witnessREightyTwo := by
  norm_num [witnessREightyTwo]

lemma symValueEightyTwo_witnessREightyTwo :
    symValueEightyTwo witnessREightyTwo = witnessValueEightyTwo := by
  norm_num [symValueEightyTwo, symDenEightyTwo, witnessREightyTwo,
    witnessValueEightyTwo]

lemma coeffSum_witnessREightyTwo :
    (∑ a : Fin 82, |menuCoeff (Finset.univ : Finset (Fin 82)) 2
      (EightyTwoQOfTwo witnessREightyTwo) a|) = witnessValueEightyTwo := by
  rw [coeffSum_EightyTwoQOfTwo_of_eleven_le witnessREightyTwo_eleven_le]
  exact symValueEightyTwo_witnessREightyTwo

theorem witnessValueEightyTwo_le_sharpMenuConstant {K : ℕ} (hK : 82 ≤ K) :
    witnessValueEightyTwo ≤ sharpMenuConstant K 2 := by
  have h := EightyTwoQOfTwo_le_sharpMenuConstant hK
    (r := witnessREightyTwo) witnessREightyTwo_eleven_le
  rwa [symValueEightyTwo_witnessREightyTwo] at h

/-- Rational bracket for the eighty-two-entry sharp constant. -/
theorem sharpMenuConstant_eightyTwo_two_bracket :
    witnessValueEightyTwo ≤ sharpMenuConstant 82 2 ∧
      sharpMenuConstant 82 2 ≤ EightyTwoCap :=
  ⟨witnessValueEightyTwo_le_sharpMenuConstant (by norm_num),
    sharpMenuConstant_eightyTwo_two_le_EightyTwoCap⟩

lemma eightyTwo_two_bracket_width_lt_1e62 :
    0 < EightyTwoCap - witnessValueEightyTwo ∧
      EightyTwoCap - witnessValueEightyTwo < 1 / 10 ^ 62 := by
  constructor <;> norm_num [EightyTwoCap, witnessValueEightyTwo]

end SafeAgents.Rough.Cap4.EightyTwoTwoMergeM10
