import Trial.Rules.RoughCapFourFourteenTwoMerge

/-!
# Fifteen-entry exponent-two cap by merging negative coefficients

For at most fifteen entries there are at most fourteen negative coefficients.
Cauchy--Schwarz and the general normalized merge reduce the absolute
coefficient sum to `28 / (14 + X²) - 1 / (1 + X)`.  The exact
square-plus-nonnegative-linear certificate below bounds this scalar envelope.
A rational symmetric witness gives a sharp-constant bracket of width below
`10⁻³⁰`.

The maximizing critical point satisfies
`X⁴ - 56X³ - 84X² - 56X + 196 = 0`.  The rational center used below is a
30-digit truncation of its relevant positive root; all subsequent constants
are exact rational numbers, and the certificate itself needs no numerical
approximation.
-/

namespace SafeAgents.Rough.Cap4.FifteenTwoMergeM9

open scoped Real
open Finset Set
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.FiniteMenuCap
open SafeAgents.Rough.Cap3.SharpBudget
open SafeAgents.Rough.Cap3.Bridge

variable {A : Type} [DecidableEq A]

/-! ## Exponent-two upper bound for `K = 15` -/

/-- Positive scalar cap for the fifteen-entry envelope. -/
noncomputable def FifteenPosCap : ℝ := (136666809540138445485561360186940306081513322348031 / 100000000000000000000000000000000000000000000000000)

/-- Absolute-coefficient cap for fifteen entries at exponent two. -/
noncomputable def FifteenCap : ℝ := (86666809540138445485561360186940306081513322348031 / 50000000000000000000000000000000000000000000000000)

/-- Center of the square in the exact scalar certificate. -/
noncomputable def scalarCenterFifteen : ℝ := (1002573119489550620133551255447 / 1000000000000000000000000000000)

/-- Linear factor multiplying the square in the scalar certificate. -/
noncomputable def scalarSquareLinearFifteen : ℝ := (255351874341410101087100117307287609836061772910246801163259985146455541918474857 / 50000000000000000000000000000000000000000000000000000000000000000000000000000000)

/-- Remaining nonnegative linear coefficient in the scalar certificate. -/
noncomputable def scalarLinearCoeffFifteen : ℝ := (31296074970611588450750614180928945286145452433176227561388237 / 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)

/-- Remaining positive constant in the scalar certificate. -/
noncomputable def scalarConstantFifteen : ℝ := (289324211620910165762371444009205786606880739564840837994484620248150814162505014053719863817108099228824007687 / 50000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)

/-- Exact square-plus-nonnegative-linear certificate for the `n = 14` scalar
envelope.  Every coefficient on the right is nonnegative on `X ≥ 0`. -/
lemma normalized_fifteen_le_fifteenPosCap {X : ℝ} (hX : 0 ≤ X) :
    28 / (14 + X ^ 2) - 1 / (1 + X) ≤ FifteenPosCap := by
  have hXden : 0 < 1 + X := by linarith
  have hXsqden : 0 < 14 + X ^ 2 := by positivity
  have hden : 0 < (14 + X ^ 2) * (1 + X) := mul_pos hXsqden hXden
  have hg : 28 / (14 + X ^ 2) - 1 / (1 + X) =
      (-X ^ 2 + 28 * X + 14) / ((14 + X ^ 2) * (1 + X)) := by
    field_simp [hXden.ne', hXsqden.ne']
    ring
  rw [hg, div_le_iff₀ hden]
  have hfac : 0 ≤ FifteenPosCap * X + scalarSquareLinearFifteen := by
    have hmul : 0 ≤ FifteenPosCap * X :=
      mul_nonneg (by norm_num [FifteenPosCap]) hX
    have hq : 0 ≤ scalarSquareLinearFifteen := by
      norm_num [scalarSquareLinearFifteen]
    linarith
  have hprod : 0 ≤ (FifteenPosCap * X + scalarSquareLinearFifteen) *
      (X - scalarCenterFifteen) ^ 2 := mul_nonneg hfac (sq_nonneg _)
  have hlin : 0 ≤ scalarLinearCoeffFifteen * X :=
    mul_nonneg (by norm_num [scalarLinearCoeffFifteen]) hX
  have hconst : 0 ≤ scalarConstantFifteen := by
    norm_num [scalarConstantFifteen]
  have hid : FifteenPosCap * ((14 + X ^ 2) * (1 + X)) -
      (-X ^ 2 + 28 * X + 14) =
      (FifteenPosCap * X + scalarSquareLinearFifteen) *
          (X - scalarCenterFifteen) ^ 2 +
        scalarLinearCoeffFifteen * X + scalarConstantFifteen := by
    simp only [FifteenPosCap, scalarSquareLinearFifteen, scalarCenterFifteen,
      scalarLinearCoeffFifteen, scalarConstantFifteen]
    ring
  have hP : 0 ≤ FifteenPosCap * ((14 + X ^ 2) * (1 + X)) -
      (-X ^ 2 + 28 * X + 14) := by
    rw [hid]
    exact add_nonneg (add_nonneg hprod hlin) hconst
  linarith

/-- Cauchy reduction for the fifteen-entry scalar envelope. -/
lemma normalized_fifteen_le_fifteenPosCap_of_sq_sum_le {X Y : ℝ}
    (hX : 0 ≤ X) (hXY : X ^ 2 ≤ 14 * Y) :
    2 / (1 + Y) - 1 / (1 + X) ≤ FifteenPosCap := by
  have hY : 0 ≤ Y := by nlinarith [sq_nonneg X]
  have hYden : 0 < 1 + Y := by linarith
  have hXsqden : 0 < 14 + X ^ 2 := by positivity
  have hcompare : 2 / (1 + Y) ≤ 28 / (14 + X ^ 2) := by
    apply (div_le_div_iff₀ hYden hXsqden).2
    nlinarith
  exact (sub_le_sub_right hcompare (1 / (1 + X))).trans
    (normalized_fifteen_le_fifteenPosCap hX)

/-- Fifteen-entry exponent-two absolute-coefficient cap. -/
lemma sum_abs_menuCoeff_two_le_fifteenCap {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 15) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) :
    (∑ a ∈ t, |SafeAgents.Rough.menuCoeff t 2 q a|) ≤ FifteenCap := by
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
    (A := A) (t := t) 15 (by norm_num) ht hcard hp hpsum
    (c := FifteenPosCap)
    (fun hX hXY => normalized_fifteen_le_fifteenPosCap_of_sq_sum_le hX hXY)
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
        2 * FifteenPosCap - 1 := hbound
    _ = FifteenCap := by norm_num [FifteenPosCap, FifteenCap]

/-- The fifteen-entry cap packaged as a finite menu-mean bound. -/
lemma menuMeanBound_fin_fifteen_two_fifteenCap :
    MenuMeanBound (Fin 15) 15 2 FifteenCap := by
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_two_le_fifteenCap ht hcard hq

/-- The fifteen-entry cap uniformly over all action types. -/
lemma universalMenuBound_fifteen_two_fifteenCap :
    UniversalMenuBound 15 2 FifteenCap := by
  classical
  intro Ar
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_two_le_fifteenCap ht hcard hq

/-- Upper bound for the sharp fifteen-entry exponent-two constant. -/
lemma sharpMenuConstant_fifteen_two_le_fifteenCap :
    sharpMenuConstant 15 2 ≤ FifteenCap :=
  sharpMenuConstant_le_of_bound (by norm_num) universalMenuBound_fifteen_two_fifteenCap

lemma FifteenPosCap_eq_explicit :
    FifteenPosCap = (136666809540138445485561360186940306081513322348031 / 100000000000000000000000000000000000000000000000000) := by rfl
lemma FifteenCap_eq_explicit :
    FifteenCap = (86666809540138445485561360186940306081513322348031 / 50000000000000000000000000000000000000000000000000) := by rfl

/-! ## A matching symmetric fifteen-entry witness -/

/-- Expansion of a finite sum over `Fin 15`. -/
lemma sum_univ_fifteen {M : Type} [AddCommMonoid M] (f : Fin 15 → M) :
    ∑ i, f i = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 + f 11 + f 12 + f 13 + f 14 := by
  rw [Fin.sum_univ_castSucc,
    SafeAgents.Rough.Cap4.FourteenTwoMergeM2.sum_univ_fourteen]
  rfl

/-- The symmetric fifteen-entry menu `(1, r, ..., r)`. -/
noncomputable def FifteenQOfTwo (r : ℝ) : Fin 15 → ℝ :=
  fun i => if i = 0 then 1 else r

lemma FifteenQOfTwo_pos {r : ℝ} (hr : 0 < r) : ∀ i, 0 < FifteenQOfTwo r i := by
  intro i
  fin_cases i <;> norm_num [FifteenQOfTwo, hr]

noncomputable def symDenFifteenTwo (r : ℝ) : ℝ := (r ^ 2 + 14) * (r + 14)
noncomputable def symZeroFifteenTwo (r : ℝ) : ℝ :=
  (r ^ 3 + 28 * r ^ 2 - 14 * r) / symDenFifteenTwo r
noncomputable def symOtherFifteenTwo (r : ℝ) : ℝ :=
  (-r ^ 2 + 2 * r + 14) / symDenFifteenTwo r
noncomputable def symValueFifteenTwo (r : ℝ) : ℝ :=
  (r ^ 3 + 42 * r ^ 2 - 42 * r - 196) / symDenFifteenTwo r

lemma symDenFifteenTwo_pos {r : ℝ} (hr : 0 < r) : 0 < symDenFifteenTwo r := by
  unfold symDenFifteenTwo
  positivity

/-- Exact formula for the exponent-two coefficients of the symmetric menu. -/
lemma menuCoeff_FifteenQOfTwo_apply {r : ℝ} (hr : 0 < r) (a : Fin 15) :
    menuCoeff (Finset.univ : Finset (Fin 15)) 2 (FifteenQOfTwo r) a =
      if a = 0 then symZeroFifteenTwo r else symOtherFifteenTwo r := by
  fin_cases a <;>
    norm_num [FifteenQOfTwo, symZeroFifteenTwo, symOtherFifteenTwo,
      symDenFifteenTwo, menuCoeff, menuDenWeight, menuNumWeight, sum_univ_fifteen,
      Real.rpow_neg, Real.rpow_neg_one, Real.rpow_natCast] <;>
    field_simp [hr.ne'] <;> ring

/-- In the one-positive/14-negative sign regime, the absolute sum is
`symValueFifteenTwo`. -/
lemma coeffSum_FifteenQOfTwo_of_five_le {r : ℝ} (hr : 5 ≤ r) :
    (∑ a : Fin 15, |menuCoeff (Finset.univ : Finset (Fin 15)) 2
      (FifteenQOfTwo r) a|) = symValueFifteenTwo r := by
  have hr0 : 0 < r := by linarith
  have hD := symDenFifteenTwo_pos hr0
  have hzeroNum : 0 ≤ r ^ 3 + 28 * r ^ 2 - 14 * r := by
    rw [show r ^ 3 + 28 * r ^ 2 - 14 * r =
      r * (r ^ 2 + 28 * r - 14) by ring]
    exact mul_nonneg hr0.le (by nlinarith)
  have hotherNum : -r ^ 2 + 2 * r + 14 ≤ 0 := by
    have hnon : 0 ≤ (r - 5) * (r + 3) := mul_nonneg (by linarith) (by linarith)
    nlinarith
  have hzero : 0 ≤ symZeroFifteenTwo r := div_nonneg hzeroNum hD.le
  have hother : symOtherFifteenTwo r ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg hotherNum hD.le
  have h0 : menuCoeff (Finset.univ : Finset (Fin 15)) 2 (FifteenQOfTwo r) 0 =
      symZeroFifteenTwo r := by
    simpa using menuCoeff_FifteenQOfTwo_apply hr0 0
  have h1 : menuCoeff (Finset.univ : Finset (Fin 15)) 2 (FifteenQOfTwo r) 1 =
      symOtherFifteenTwo r := by
    simpa using menuCoeff_FifteenQOfTwo_apply hr0 1
  have h2 : menuCoeff (Finset.univ : Finset (Fin 15)) 2 (FifteenQOfTwo r) 2 =
      symOtherFifteenTwo r := by
    simpa using menuCoeff_FifteenQOfTwo_apply hr0 2
  have h3 : menuCoeff (Finset.univ : Finset (Fin 15)) 2 (FifteenQOfTwo r) 3 =
      symOtherFifteenTwo r := by
    simpa using menuCoeff_FifteenQOfTwo_apply hr0 3
  have h4 : menuCoeff (Finset.univ : Finset (Fin 15)) 2 (FifteenQOfTwo r) 4 =
      symOtherFifteenTwo r := by
    simpa using menuCoeff_FifteenQOfTwo_apply hr0 4
  have h5 : menuCoeff (Finset.univ : Finset (Fin 15)) 2 (FifteenQOfTwo r) 5 =
      symOtherFifteenTwo r := by
    simpa using menuCoeff_FifteenQOfTwo_apply hr0 5
  have h6 : menuCoeff (Finset.univ : Finset (Fin 15)) 2 (FifteenQOfTwo r) 6 =
      symOtherFifteenTwo r := by
    simpa using menuCoeff_FifteenQOfTwo_apply hr0 6
  have h7 : menuCoeff (Finset.univ : Finset (Fin 15)) 2 (FifteenQOfTwo r) 7 =
      symOtherFifteenTwo r := by
    simpa using menuCoeff_FifteenQOfTwo_apply hr0 7
  have h8 : menuCoeff (Finset.univ : Finset (Fin 15)) 2 (FifteenQOfTwo r) 8 =
      symOtherFifteenTwo r := by
    simpa using menuCoeff_FifteenQOfTwo_apply hr0 8
  have h9 : menuCoeff (Finset.univ : Finset (Fin 15)) 2 (FifteenQOfTwo r) 9 =
      symOtherFifteenTwo r := by
    simpa using menuCoeff_FifteenQOfTwo_apply hr0 9
  have h10 : menuCoeff (Finset.univ : Finset (Fin 15)) 2 (FifteenQOfTwo r) 10 =
      symOtherFifteenTwo r := by
    simpa using menuCoeff_FifteenQOfTwo_apply hr0 10
  have h11 : menuCoeff (Finset.univ : Finset (Fin 15)) 2 (FifteenQOfTwo r) 11 =
      symOtherFifteenTwo r := by
    simpa using menuCoeff_FifteenQOfTwo_apply hr0 11
  have h12 : menuCoeff (Finset.univ : Finset (Fin 15)) 2 (FifteenQOfTwo r) 12 =
      symOtherFifteenTwo r := by
    simpa using menuCoeff_FifteenQOfTwo_apply hr0 12
  have h13 : menuCoeff (Finset.univ : Finset (Fin 15)) 2 (FifteenQOfTwo r) 13 =
      symOtherFifteenTwo r := by
    simpa using menuCoeff_FifteenQOfTwo_apply hr0 13
  have h14 : menuCoeff (Finset.univ : Finset (Fin 15)) 2 (FifteenQOfTwo r) 14 =
      symOtherFifteenTwo r := by
    simpa using menuCoeff_FifteenQOfTwo_apply hr0 14
  rw [sum_univ_fifteen, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14]
  simp only [abs_of_nonneg hzero, abs_of_nonpos hother]
  unfold symValueFifteenTwo symZeroFifteenTwo symOtherFifteenTwo
  field_simp [hD.ne']
  ring

/-- Every point in the symmetric sign regime lower-bounds every sharp
constant with budget at least 15. -/
theorem FifteenQOfTwo_le_sharpMenuConstant {K : ℕ} (hK : 15 ≤ K)
    {r : ℝ} (hr : 5 ≤ r) :
    symValueFifteenTwo r ≤ sharpMenuConstant K 2 := by
  apply le_sharpMenuConstant_of_lowerBound (by norm_num : (1 : ℝ) ≤ 2)
  intro d hd
  have h15 : MenuMeanBound (Fin 15) 15 2 d :=
    SafeAgents.Rough.MenuNormalize.menuMeanBound_of_embedding (Fin.castLEEmb hK)
      (SafeAgents.Rough.MenuNormalize.menuMeanBound_mono_budget hK (hd (Fin K)))
  have hle := SafeAgents.Rough.Cap3.Bridge.coeffSum_le_of_menuMeanBound
    (t := (Finset.univ : Finset (Fin 15))) (by exact ⟨0, by simp⟩) (by simp)
    (q := FifteenQOfTwo r) (fun a _ => FifteenQOfTwo_pos (by linarith) a) h15
  rwa [coeffSum_FifteenQOfTwo_of_five_le hr] at hle

/-- The rational symmetric ratio `14 / scalarCenterFifteen`. -/
noncomputable def witnessRFifteen : ℝ := (14000000000000000000000000000000 / 1002573119489550620133551255447)

/-- Exact absolute-coefficient-sum value at `witnessRFifteen`. -/
noncomputable def witnessValueFifteen : ℝ := (17361624400151748541773507329117093345355978905048578890876362918279287945170135596084933459 / 10016305257037857203712104661151657549166987500210441211010431081720712054829864403915066541)

lemma witnessRFifteen_eq_14_div_scalarCenterFifteen :
    witnessRFifteen = 14 / scalarCenterFifteen := by
  norm_num [witnessRFifteen, scalarCenterFifteen]

lemma witnessRFifteen_five_le : 5 ≤ witnessRFifteen := by
  norm_num [witnessRFifteen]

lemma symValueFifteenTwo_witnessRFifteen :
    symValueFifteenTwo witnessRFifteen = witnessValueFifteen := by
  norm_num [symValueFifteenTwo, symDenFifteenTwo, witnessRFifteen,
    witnessValueFifteen]

lemma coeffSum_witnessRFifteen :
    (∑ a : Fin 15, |menuCoeff (Finset.univ : Finset (Fin 15)) 2
      (FifteenQOfTwo witnessRFifteen) a|) = witnessValueFifteen := by
  rw [coeffSum_FifteenQOfTwo_of_five_le witnessRFifteen_five_le]
  exact symValueFifteenTwo_witnessRFifteen

theorem witnessValueFifteen_le_sharpMenuConstant {K : ℕ} (hK : 15 ≤ K) :
    witnessValueFifteen ≤ sharpMenuConstant K 2 := by
  have h := FifteenQOfTwo_le_sharpMenuConstant hK
    (r := witnessRFifteen) witnessRFifteen_five_le
  rwa [symValueFifteenTwo_witnessRFifteen] at h

/-- Near-optimal exact rational bracket for the fifteen-entry sharp constant. -/
theorem sharpMenuConstant_fifteen_two_bracket :
    witnessValueFifteen ≤ sharpMenuConstant 15 2 ∧
      sharpMenuConstant 15 2 ≤ FifteenCap :=
  ⟨witnessValueFifteen_le_sharpMenuConstant (by norm_num),
    sharpMenuConstant_fifteen_two_le_fifteenCap⟩

lemma fifteen_two_bracket_width_lt :
    0 < FifteenCap - witnessValueFifteen ∧
      FifteenCap - witnessValueFifteen < 1 / 10 ^ 30 := by
  constructor <;> norm_num [FifteenCap, witnessValueFifteen]

lemma fifteen_two_bracket_width_lt_1e20 :
    0 < FifteenCap - witnessValueFifteen ∧
      FifteenCap - witnessValueFifteen < 1 / 10 ^ 20 := by
  have h := fifteen_two_bracket_width_lt
  exact ⟨h.1, lt_trans h.2 (by norm_num)⟩

end SafeAgents.Rough.Cap4.FifteenTwoMergeM9
