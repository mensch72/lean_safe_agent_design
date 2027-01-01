import Trial.Rules.RoughCapFourFifteenTwoMerge

/-!
# Sixteen-entry exponent-two cap by merging negative coefficients

For at most sixteen entries there are at most fifteen negative coefficients.
Cauchy--Schwarz and the general normalized merge reduce the absolute
coefficient sum to `30 / (15 + X²) - 1 / (1 + X)`.  The exact
square-plus-nonnegative-linear certificate below bounds this scalar envelope.
A rational symmetric witness gives a sharp-constant bracket of width below
`10⁻³⁰`.

The maximizing critical point satisfies
`X⁴ - 60X³ - 90X² - 60X + 225 = 0`.  The rational center used below is a
30-digit truncation of its relevant positive root; all subsequent constants
are exact rational numbers, and the certificate itself needs no numerical
approximation.
-/

namespace SafeAgents.Rough.Cap4.SixteenTwoMergeM1

open scoped Real
open Finset Set
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.FiniteMenuCap
open SafeAgents.Rough.Cap3.SharpBudget
open SafeAgents.Rough.Cap3.Bridge

variable {A : Type} [DecidableEq A]

/-! ## Exponent-two upper bound for `K = 16` -/

/-- Positive scalar cap for the sixteen-entry envelope. -/
noncomputable def SixteenPosCap : ℝ := (6876455761137181905283837120003872760658851274373 / 5000000000000000000000000000000000000000000000000)

/-- Absolute-coefficient cap for sixteen entries at exponent two. -/
noncomputable def SixteenCap : ℝ := (4376455761137181905283837120003872760658851274373 / 2500000000000000000000000000000000000000000000000)

/-- Center of the square in the exact scalar certificate. -/
noncomputable def scalarCenterSixteen : ℝ := (1037559164619604068886368675191 / 1000000000000000000000000000000)

/-- Linear factor multiplying the square in the scalar certificate. -/
noncomputable def scalarSquareLinearSixteen : ℝ := (13072957575637749068721852982523861921842411143766760697635012777737898059180243 / 2500000000000000000000000000000000000000000000000000000000000000000000000000000)

/-- Remaining nonnegative linear coefficient in the scalar certificate. -/
noncomputable def scalarLinearCoeffSixteen : ℝ := (513170540889061710654833938911890882398845731378310174354239 / 5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)

/-- Remaining positive constant in the scalar certificate. -/
noncomputable def scalarConstantSixteen : ℝ := (5621245588502624380999265385164168400176139880244468665758355061709777421438324980439583331627034984545005117 / 2500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)

/-- Exact square-plus-nonnegative-linear certificate for the `n = 15` scalar
envelope.  Every coefficient on the right is nonnegative on `X ≥ 0`. -/
lemma normalized_sixteen_le_sixteenPosCap {X : ℝ} (hX : 0 ≤ X) :
    30 / (15 + X ^ 2) - 1 / (1 + X) ≤ SixteenPosCap := by
  have hXden : 0 < 1 + X := by linarith
  have hXsqden : 0 < 15 + X ^ 2 := by positivity
  have hden : 0 < (15 + X ^ 2) * (1 + X) := mul_pos hXsqden hXden
  have hg : 30 / (15 + X ^ 2) - 1 / (1 + X) =
      (-X ^ 2 + 30 * X + 15) / ((15 + X ^ 2) * (1 + X)) := by
    field_simp [hXden.ne', hXsqden.ne']
    ring
  rw [hg, div_le_iff₀ hden]
  have hfac : 0 ≤ SixteenPosCap * X + scalarSquareLinearSixteen := by
    have hmul : 0 ≤ SixteenPosCap * X :=
      mul_nonneg (by norm_num [SixteenPosCap]) hX
    have hq : 0 ≤ scalarSquareLinearSixteen := by
      norm_num [scalarSquareLinearSixteen]
    linarith
  have hprod : 0 ≤ (SixteenPosCap * X + scalarSquareLinearSixteen) *
      (X - scalarCenterSixteen) ^ 2 := mul_nonneg hfac (sq_nonneg _)
  have hlin : 0 ≤ scalarLinearCoeffSixteen * X :=
    mul_nonneg (by norm_num [scalarLinearCoeffSixteen]) hX
  have hconst : 0 ≤ scalarConstantSixteen := by
    norm_num [scalarConstantSixteen]
  have hid : SixteenPosCap * ((15 + X ^ 2) * (1 + X)) -
      (-X ^ 2 + 30 * X + 15) =
      (SixteenPosCap * X + scalarSquareLinearSixteen) *
          (X - scalarCenterSixteen) ^ 2 +
        scalarLinearCoeffSixteen * X + scalarConstantSixteen := by
    simp only [SixteenPosCap, scalarSquareLinearSixteen, scalarCenterSixteen,
      scalarLinearCoeffSixteen, scalarConstantSixteen]
    ring
  have hP : 0 ≤ SixteenPosCap * ((15 + X ^ 2) * (1 + X)) -
      (-X ^ 2 + 30 * X + 15) := by
    rw [hid]
    exact add_nonneg (add_nonneg hprod hlin) hconst
  linarith

/-- Cauchy reduction for the sixteen-entry scalar envelope. -/
lemma normalized_sixteen_le_sixteenPosCap_of_sq_sum_le {X Y : ℝ}
    (hX : 0 ≤ X) (hXY : X ^ 2 ≤ 15 * Y) :
    2 / (1 + Y) - 1 / (1 + X) ≤ SixteenPosCap := by
  have hY : 0 ≤ Y := by nlinarith [sq_nonneg X]
  have hYden : 0 < 1 + Y := by linarith
  have hXsqden : 0 < 15 + X ^ 2 := by positivity
  have hcompare : 2 / (1 + Y) ≤ 30 / (15 + X ^ 2) := by
    apply (div_le_div_iff₀ hYden hXsqden).2
    nlinarith
  exact (sub_le_sub_right hcompare (1 / (1 + X))).trans
    (normalized_sixteen_le_sixteenPosCap hX)

/-- Sixteen-entry exponent-two absolute-coefficient cap. -/
lemma sum_abs_menuCoeff_two_le_sixteenCap {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 16) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) :
    (∑ a ∈ t, |SafeAgents.Rough.menuCoeff t 2 q a|) ≤ SixteenCap := by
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
    (A := A) (t := t) 16 (by norm_num) ht hcard hp hpsum
    (c := SixteenPosCap)
    (fun hX hXY => normalized_sixteen_le_sixteenPosCap_of_sq_sum_le hX hXY)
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
        2 * SixteenPosCap - 1 := hbound
    _ = SixteenCap := by norm_num [SixteenPosCap, SixteenCap]

/-- The sixteen-entry cap packaged as a finite menu-mean bound. -/
lemma menuMeanBound_fin_sixteen_two_sixteenCap :
    MenuMeanBound (Fin 16) 16 2 SixteenCap := by
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_two_le_sixteenCap ht hcard hq

/-- The sixteen-entry cap uniformly over all action types. -/
lemma universalMenuBound_sixteen_two_sixteenCap :
    UniversalMenuBound 16 2 SixteenCap := by
  classical
  intro Ar
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_two_le_sixteenCap ht hcard hq

/-- Upper bound for the sharp sixteen-entry exponent-two constant. -/
lemma sharpMenuConstant_sixteen_two_le_sixteenCap :
    sharpMenuConstant 16 2 ≤ SixteenCap :=
  sharpMenuConstant_le_of_bound (by norm_num) universalMenuBound_sixteen_two_sixteenCap

lemma SixteenPosCap_eq_explicit :
    SixteenPosCap = (6876455761137181905283837120003872760658851274373 / 5000000000000000000000000000000000000000000000000) := by rfl
lemma SixteenCap_eq_explicit :
    SixteenCap = (4376455761137181905283837120003872760658851274373 / 2500000000000000000000000000000000000000000000000) := by rfl

/-! ## A matching symmetric sixteen-entry witness -/

/-- Expansion of a finite sum over `Fin 16`. -/
lemma sum_univ_sixteen {M : Type} [AddCommMonoid M] (f : Fin 16 → M) :
    ∑ i, f i = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 + f 11 + f 12 + f 13 + f 14 + f 15 := by
  rw [Fin.sum_univ_castSucc,
    SafeAgents.Rough.Cap4.FifteenTwoMergeM9.sum_univ_fifteen]
  rfl

/-- The symmetric sixteen-entry menu `(1, r, ..., r)`. -/
noncomputable def SixteenQOfTwo (r : ℝ) : Fin 16 → ℝ :=
  fun i => if i = 0 then 1 else r

lemma SixteenQOfTwo_pos {r : ℝ} (hr : 0 < r) : ∀ i, 0 < SixteenQOfTwo r i := by
  intro i
  fin_cases i <;> norm_num [SixteenQOfTwo, hr]

noncomputable def symDenSixteenTwo (r : ℝ) : ℝ := (r ^ 2 + 15) * (r + 15)
noncomputable def symZeroSixteenTwo (r : ℝ) : ℝ :=
  (r ^ 3 + 30 * r ^ 2 - 15 * r) / symDenSixteenTwo r
noncomputable def symOtherSixteenTwo (r : ℝ) : ℝ :=
  (-r ^ 2 + 2 * r + 15) / symDenSixteenTwo r
noncomputable def symValueSixteenTwo (r : ℝ) : ℝ :=
  (r ^ 3 + 45 * r ^ 2 - 45 * r - 225) / symDenSixteenTwo r

lemma symDenSixteenTwo_pos {r : ℝ} (hr : 0 < r) : 0 < symDenSixteenTwo r := by
  unfold symDenSixteenTwo
  positivity

/-- Exact formula for the exponent-two coefficients of the symmetric menu. -/
lemma menuCoeff_SixteenQOfTwo_apply {r : ℝ} (hr : 0 < r) (a : Fin 16) :
    menuCoeff (Finset.univ : Finset (Fin 16)) 2 (SixteenQOfTwo r) a =
      if a = 0 then symZeroSixteenTwo r else symOtherSixteenTwo r := by
  fin_cases a <;>
    norm_num [SixteenQOfTwo, symZeroSixteenTwo, symOtherSixteenTwo,
      symDenSixteenTwo, menuCoeff, menuDenWeight, menuNumWeight, sum_univ_sixteen,
      Real.rpow_neg, Real.rpow_neg_one, Real.rpow_natCast] <;>
    field_simp [hr.ne'] <;> ring

/-- In the one-positive/15-negative sign regime, the absolute sum is
`symValueSixteenTwo`. -/
lemma coeffSum_SixteenQOfTwo_of_five_le {r : ℝ} (hr : 5 ≤ r) :
    (∑ a : Fin 16, |menuCoeff (Finset.univ : Finset (Fin 16)) 2
      (SixteenQOfTwo r) a|) = symValueSixteenTwo r := by
  have hr0 : 0 < r := by linarith
  have hD := symDenSixteenTwo_pos hr0
  have hzeroNum : 0 ≤ r ^ 3 + 30 * r ^ 2 - 15 * r := by
    rw [show r ^ 3 + 30 * r ^ 2 - 15 * r =
      r * (r ^ 2 + 30 * r - 15) by ring]
    exact mul_nonneg hr0.le (by nlinarith)
  have hotherNum : -r ^ 2 + 2 * r + 15 ≤ 0 := by
    have hnon : 0 ≤ (r - 5) * (r + 3) := mul_nonneg (by linarith) (by linarith)
    nlinarith
  have hzero : 0 ≤ symZeroSixteenTwo r := div_nonneg hzeroNum hD.le
  have hother : symOtherSixteenTwo r ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg hotherNum hD.le
  have h0 : menuCoeff (Finset.univ : Finset (Fin 16)) 2 (SixteenQOfTwo r) 0 =
      symZeroSixteenTwo r := by
    simpa using menuCoeff_SixteenQOfTwo_apply hr0 0
  have h1 : menuCoeff (Finset.univ : Finset (Fin 16)) 2 (SixteenQOfTwo r) 1 =
      symOtherSixteenTwo r := by
    simpa using menuCoeff_SixteenQOfTwo_apply hr0 1
  have h2 : menuCoeff (Finset.univ : Finset (Fin 16)) 2 (SixteenQOfTwo r) 2 =
      symOtherSixteenTwo r := by
    simpa using menuCoeff_SixteenQOfTwo_apply hr0 2
  have h3 : menuCoeff (Finset.univ : Finset (Fin 16)) 2 (SixteenQOfTwo r) 3 =
      symOtherSixteenTwo r := by
    simpa using menuCoeff_SixteenQOfTwo_apply hr0 3
  have h4 : menuCoeff (Finset.univ : Finset (Fin 16)) 2 (SixteenQOfTwo r) 4 =
      symOtherSixteenTwo r := by
    simpa using menuCoeff_SixteenQOfTwo_apply hr0 4
  have h5 : menuCoeff (Finset.univ : Finset (Fin 16)) 2 (SixteenQOfTwo r) 5 =
      symOtherSixteenTwo r := by
    simpa using menuCoeff_SixteenQOfTwo_apply hr0 5
  have h6 : menuCoeff (Finset.univ : Finset (Fin 16)) 2 (SixteenQOfTwo r) 6 =
      symOtherSixteenTwo r := by
    simpa using menuCoeff_SixteenQOfTwo_apply hr0 6
  have h7 : menuCoeff (Finset.univ : Finset (Fin 16)) 2 (SixteenQOfTwo r) 7 =
      symOtherSixteenTwo r := by
    simpa using menuCoeff_SixteenQOfTwo_apply hr0 7
  have h8 : menuCoeff (Finset.univ : Finset (Fin 16)) 2 (SixteenQOfTwo r) 8 =
      symOtherSixteenTwo r := by
    simpa using menuCoeff_SixteenQOfTwo_apply hr0 8
  have h9 : menuCoeff (Finset.univ : Finset (Fin 16)) 2 (SixteenQOfTwo r) 9 =
      symOtherSixteenTwo r := by
    simpa using menuCoeff_SixteenQOfTwo_apply hr0 9
  have h10 : menuCoeff (Finset.univ : Finset (Fin 16)) 2 (SixteenQOfTwo r) 10 =
      symOtherSixteenTwo r := by
    simpa using menuCoeff_SixteenQOfTwo_apply hr0 10
  have h11 : menuCoeff (Finset.univ : Finset (Fin 16)) 2 (SixteenQOfTwo r) 11 =
      symOtherSixteenTwo r := by
    simpa using menuCoeff_SixteenQOfTwo_apply hr0 11
  have h12 : menuCoeff (Finset.univ : Finset (Fin 16)) 2 (SixteenQOfTwo r) 12 =
      symOtherSixteenTwo r := by
    simpa using menuCoeff_SixteenQOfTwo_apply hr0 12
  have h13 : menuCoeff (Finset.univ : Finset (Fin 16)) 2 (SixteenQOfTwo r) 13 =
      symOtherSixteenTwo r := by
    simpa using menuCoeff_SixteenQOfTwo_apply hr0 13
  have h14 : menuCoeff (Finset.univ : Finset (Fin 16)) 2 (SixteenQOfTwo r) 14 =
      symOtherSixteenTwo r := by
    simpa using menuCoeff_SixteenQOfTwo_apply hr0 14
  have h15 : menuCoeff (Finset.univ : Finset (Fin 16)) 2 (SixteenQOfTwo r) 15 =
      symOtherSixteenTwo r := by
    simpa using menuCoeff_SixteenQOfTwo_apply hr0 15
  rw [sum_univ_sixteen, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15]
  simp only [abs_of_nonneg hzero, abs_of_nonpos hother]
  unfold symValueSixteenTwo symZeroSixteenTwo symOtherSixteenTwo
  field_simp [hD.ne']
  ring

/-- Every point in the symmetric sign regime lower-bounds every sharp
constant with budget at least 16. -/
theorem SixteenQOfTwo_le_sharpMenuConstant {K : ℕ} (hK : 16 ≤ K)
    {r : ℝ} (hr : 5 ≤ r) :
    symValueSixteenTwo r ≤ sharpMenuConstant K 2 := by
  apply le_sharpMenuConstant_of_lowerBound (by norm_num : (1 : ℝ) ≤ 2)
  intro d hd
  have h15 : MenuMeanBound (Fin 16) 16 2 d :=
    SafeAgents.Rough.MenuNormalize.menuMeanBound_of_embedding (Fin.castLEEmb hK)
      (SafeAgents.Rough.MenuNormalize.menuMeanBound_mono_budget hK (hd (Fin K)))
  have hle := SafeAgents.Rough.Cap3.Bridge.coeffSum_le_of_menuMeanBound
    (t := (Finset.univ : Finset (Fin 16))) (by exact ⟨0, by simp⟩) (by simp)
    (q := SixteenQOfTwo r) (fun a _ => SixteenQOfTwo_pos (by linarith) a) h15
  rwa [coeffSum_SixteenQOfTwo_of_five_le hr] at hle

/-- The rational symmetric ratio `15 / scalarCenterSixteen`. -/
noncomputable def witnessRSixteen : ℝ := (15000000000000000000000000000000 / 1037559164619604068886368675191)

/-- Exact absolute-coefficient-sum value at `witnessRSixteen`. -/
noncomputable def witnessValueSixteen : ℝ := (57343612796854464440005545206149547578738024379903450464200504384713679524065142804970007129 / 32756879040149518381509800526441518622810219655424852618026533615286320475934857195029992871)

lemma witnessRSixteen_eq_15_div_scalarCenterSixteen :
    witnessRSixteen = 15 / scalarCenterSixteen := by
  norm_num [witnessRSixteen, scalarCenterSixteen]

lemma witnessRSixteen_five_le : 5 ≤ witnessRSixteen := by
  norm_num [witnessRSixteen]

lemma symValueSixteenTwo_witnessRSixteen :
    symValueSixteenTwo witnessRSixteen = witnessValueSixteen := by
  norm_num [symValueSixteenTwo, symDenSixteenTwo, witnessRSixteen,
    witnessValueSixteen]

lemma coeffSum_witnessRSixteen :
    (∑ a : Fin 16, |menuCoeff (Finset.univ : Finset (Fin 16)) 2
      (SixteenQOfTwo witnessRSixteen) a|) = witnessValueSixteen := by
  rw [coeffSum_SixteenQOfTwo_of_five_le witnessRSixteen_five_le]
  exact symValueSixteenTwo_witnessRSixteen

theorem witnessValueSixteen_le_sharpMenuConstant {K : ℕ} (hK : 16 ≤ K) :
    witnessValueSixteen ≤ sharpMenuConstant K 2 := by
  have h := SixteenQOfTwo_le_sharpMenuConstant hK
    (r := witnessRSixteen) witnessRSixteen_five_le
  rwa [symValueSixteenTwo_witnessRSixteen] at h

/-- Near-optimal exact rational bracket for the sixteen-entry sharp constant. -/
theorem sharpMenuConstant_sixteen_two_bracket :
    witnessValueSixteen ≤ sharpMenuConstant 16 2 ∧
      sharpMenuConstant 16 2 ≤ SixteenCap :=
  ⟨witnessValueSixteen_le_sharpMenuConstant (by norm_num),
    sharpMenuConstant_sixteen_two_le_sixteenCap⟩

lemma sixteen_two_bracket_width_lt :
    0 < SixteenCap - witnessValueSixteen ∧
      SixteenCap - witnessValueSixteen < 1 / 10 ^ 30 := by
  constructor <;> norm_num [SixteenCap, witnessValueSixteen]

lemma sixteen_two_bracket_width_lt_1e20 :
    0 < SixteenCap - witnessValueSixteen ∧
      SixteenCap - witnessValueSixteen < 1 / 10 ^ 20 := by
  have h := sixteen_two_bracket_width_lt
  exact ⟨h.1, lt_trans h.2 (by norm_num)⟩

end SafeAgents.Rough.Cap4.SixteenTwoMergeM1
