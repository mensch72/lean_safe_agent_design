import Trial.Rules.RoughCapFourFifteenTwoMerge

/-!
# Seventeen-entry exponent-two cap by merging negative coefficients

For at most seventeen entries there are at most sixteen negative coefficients.
Cauchy--Schwarz and the general normalized merge reduce the absolute
coefficient sum to `32 / (16 + X²) - 1 / (1 + X)`.  The exact
square-plus-nonnegative-linear certificate below bounds this scalar envelope.
A rational symmetric witness gives a sharp-constant bracket of width below
`10⁻³⁰`.

The maximizing critical point satisfies
`X⁴ - 64X³ - 96X² - 64X + 256 = 0`.  The rational center used below is a
30-digit truncation of its relevant positive root; all subsequent constants
are exact rational numbers, and the certificate itself needs no numerical
approximation.
-/

namespace SafeAgents.Rough.Cap4.SeventeenTwoMergeM10

open scoped Real
open Finset Set
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.FiniteMenuCap
open SafeAgents.Rough.Cap3.SharpBudget
open SafeAgents.Rough.Cap3.Bridge

variable {A : Type} [DecidableEq A]

/-! ## Exponent-two upper bound for `K = 17` -/

/-- Positive scalar cap for the seventeen-entry envelope. -/
noncomputable def SeventeenPosCap : ℝ := (5533410722831074225691467122873863694951222957003 / 4000000000000000000000000000000000000000000000000)

/-- Absolute-coefficient cap for seventeen entries at exponent two. -/
noncomputable def SeventeenCap : ℝ := (3533410722831074225691467122873863694951222957003 / 2000000000000000000000000000000000000000000000000)

/-- Center of the square in the exact scalar certificate. -/
noncomputable def scalarCenterSeventeen : ℝ := (1071068022252521133938343832883 / 1000000000000000000000000000000)

/-- Linear factor multiplying the square in the scalar certificate. -/
noncomputable def scalarSquareLinearSeventeen : ℝ := (10693364640629109174168168492667380722896590164941385040567839089601496126529649 / 2000000000000000000000000000000000000000000000000000000000000000000000000000000)

/-- Remaining nonnegative linear coefficient in the scalar certificate. -/
noncomputable def scalarLinearCoeffSeventeen : ℝ := (10269714953661097522829679024082543709240037508151831804352403974277352001944201 / 4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)

/-- Remaining positive constant in the scalar certificate. -/
noncomputable def scalarConstantSeventeen : ℝ := (15808012395624660979002587408309729452253423094790696500157546559432110705510707229970065847698724055255012839 / 2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)

/-- Exact square-plus-nonnegative-linear certificate for the `n = 16` scalar
envelope.  Every coefficient on the right is nonnegative on `X ≥ 0`. -/
lemma normalized_seventeen_le_seventeenPosCap {X : ℝ} (hX : 0 ≤ X) :
    32 / (16 + X ^ 2) - 1 / (1 + X) ≤ SeventeenPosCap := by
  have hXden : 0 < 1 + X := by linarith
  have hXsqden : 0 < 16 + X ^ 2 := by positivity
  have hden : 0 < (16 + X ^ 2) * (1 + X) := mul_pos hXsqden hXden
  have hg : 32 / (16 + X ^ 2) - 1 / (1 + X) =
      (-X ^ 2 + 32 * X + 16) / ((16 + X ^ 2) * (1 + X)) := by
    field_simp [hXden.ne', hXsqden.ne']
    ring
  rw [hg, div_le_iff₀ hden]
  have hfac : 0 ≤ SeventeenPosCap * X + scalarSquareLinearSeventeen := by
    have hmul : 0 ≤ SeventeenPosCap * X :=
      mul_nonneg (by norm_num [SeventeenPosCap]) hX
    have hq : 0 ≤ scalarSquareLinearSeventeen := by
      norm_num [scalarSquareLinearSeventeen]
    linarith
  have hprod : 0 ≤ (SeventeenPosCap * X + scalarSquareLinearSeventeen) *
      (X - scalarCenterSeventeen) ^ 2 := mul_nonneg hfac (sq_nonneg _)
  have hlin : 0 ≤ scalarLinearCoeffSeventeen * X :=
    mul_nonneg (by norm_num [scalarLinearCoeffSeventeen]) hX
  have hconst : 0 ≤ scalarConstantSeventeen := by
    norm_num [scalarConstantSeventeen]
  have hid : SeventeenPosCap * ((16 + X ^ 2) * (1 + X)) -
      (-X ^ 2 + 32 * X + 16) =
      (SeventeenPosCap * X + scalarSquareLinearSeventeen) *
          (X - scalarCenterSeventeen) ^ 2 +
        scalarLinearCoeffSeventeen * X + scalarConstantSeventeen := by
    simp only [SeventeenPosCap, scalarSquareLinearSeventeen, scalarCenterSeventeen,
      scalarLinearCoeffSeventeen, scalarConstantSeventeen]
    ring
  have hP : 0 ≤ SeventeenPosCap * ((16 + X ^ 2) * (1 + X)) -
      (-X ^ 2 + 32 * X + 16) := by
    rw [hid]
    exact add_nonneg (add_nonneg hprod hlin) hconst
  linarith

/-- Cauchy reduction for the seventeen-entry scalar envelope. -/
lemma normalized_seventeen_le_seventeenPosCap_of_sq_sum_le {X Y : ℝ}
    (hX : 0 ≤ X) (hXY : X ^ 2 ≤ 16 * Y) :
    2 / (1 + Y) - 1 / (1 + X) ≤ SeventeenPosCap := by
  have hY : 0 ≤ Y := by nlinarith [sq_nonneg X]
  have hYden : 0 < 1 + Y := by linarith
  have hXsqden : 0 < 16 + X ^ 2 := by positivity
  have hcompare : 2 / (1 + Y) ≤ 32 / (16 + X ^ 2) := by
    apply (div_le_div_iff₀ hYden hXsqden).2
    nlinarith
  exact (sub_le_sub_right hcompare (1 / (1 + X))).trans
    (normalized_seventeen_le_seventeenPosCap hX)

/-- Seventeen-entry exponent-two absolute-coefficient cap. -/
lemma sum_abs_menuCoeff_two_le_seventeenCap {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 17) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) :
    (∑ a ∈ t, |SafeAgents.Rough.menuCoeff t 2 q a|) ≤ SeventeenCap := by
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
    (A := A) (t := t) 17 (by norm_num) ht hcard hp hpsum
    (c := SeventeenPosCap)
    (fun hX hXY => normalized_seventeen_le_seventeenPosCap_of_sq_sum_le hX hXY)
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
        2 * SeventeenPosCap - 1 := hbound
    _ = SeventeenCap := by norm_num [SeventeenPosCap, SeventeenCap]

/-- The seventeen-entry cap packaged as a finite menu-mean bound. -/
lemma menuMeanBound_fin_seventeen_two_seventeenCap :
    MenuMeanBound (Fin 17) 17 2 SeventeenCap := by
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_two_le_seventeenCap ht hcard hq

/-- The seventeen-entry cap uniformly over all action types. -/
lemma universalMenuBound_seventeen_two_seventeenCap :
    UniversalMenuBound 17 2 SeventeenCap := by
  classical
  intro Ar
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_two_le_seventeenCap ht hcard hq

/-- Upper bound for the sharp seventeen-entry exponent-two constant. -/
lemma sharpMenuConstant_seventeen_two_le_seventeenCap :
    sharpMenuConstant 17 2 ≤ SeventeenCap :=
  sharpMenuConstant_le_of_bound (by norm_num) universalMenuBound_seventeen_two_seventeenCap


/-! ## A matching symmetric seventeen-entry witness -/

/-- Expansion of a finite sum over `Fin 17`. -/
lemma sum_univ_seventeen {M : Type} [AddCommMonoid M] (f : Fin 17 → M) :
    ∑ i, f i = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 + f 11 + f 12 + f 13 + f 14 + f 15 + f 16 := by
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc,
    SafeAgents.Rough.Cap4.FifteenTwoMergeM9.sum_univ_fifteen]
  rfl

/-- The symmetric seventeen-entry menu `(1, r, ..., r)`. -/
noncomputable def SeventeenQOfTwo (r : ℝ) : Fin 17 → ℝ :=
  fun i => if i = 0 then 1 else r

lemma SeventeenQOfTwo_pos {r : ℝ} (hr : 0 < r) : ∀ i, 0 < SeventeenQOfTwo r i := by
  intro i
  fin_cases i <;> norm_num [SeventeenQOfTwo, hr]

noncomputable def symDenSeventeenTwo (r : ℝ) : ℝ := (r ^ 2 + 16) * (r + 16)
noncomputable def symZeroSeventeenTwo (r : ℝ) : ℝ :=
  (r ^ 3 + 32 * r ^ 2 - 16 * r) / symDenSeventeenTwo r
noncomputable def symOtherSeventeenTwo (r : ℝ) : ℝ :=
  (-r ^ 2 + 2 * r + 16) / symDenSeventeenTwo r
noncomputable def symValueSeventeenTwo (r : ℝ) : ℝ :=
  (r ^ 3 + 48 * r ^ 2 - 48 * r - 256) / symDenSeventeenTwo r

lemma symDenSeventeenTwo_pos {r : ℝ} (hr : 0 < r) : 0 < symDenSeventeenTwo r := by
  unfold symDenSeventeenTwo
  positivity

/-- Exact formula for the exponent-two coefficients of the symmetric menu. -/
lemma menuCoeff_SeventeenQOfTwo_apply {r : ℝ} (hr : 0 < r) (a : Fin 17) :
    menuCoeff (Finset.univ : Finset (Fin 17)) 2 (SeventeenQOfTwo r) a =
      if a = 0 then symZeroSeventeenTwo r else symOtherSeventeenTwo r := by
  fin_cases a <;>
    norm_num [SeventeenQOfTwo, symZeroSeventeenTwo, symOtherSeventeenTwo,
      symDenSeventeenTwo, menuCoeff, menuDenWeight, menuNumWeight, sum_univ_seventeen,
      Real.rpow_neg, Real.rpow_neg_one, Real.rpow_natCast] <;>
    field_simp [hr.ne'] <;> ring

/-- In the one-positive/16-negative sign regime, the absolute sum is
`symValueSeventeenTwo`. -/
lemma coeffSum_SeventeenQOfTwo_of_six_le {r : ℝ} (hr : 6 ≤ r) :
    (∑ a : Fin 17, |menuCoeff (Finset.univ : Finset (Fin 17)) 2
      (SeventeenQOfTwo r) a|) = symValueSeventeenTwo r := by
  have hr0 : 0 < r := by linarith
  have hD := symDenSeventeenTwo_pos hr0
  have hzeroNum : 0 ≤ r ^ 3 + 32 * r ^ 2 - 16 * r := by
    rw [show r ^ 3 + 32 * r ^ 2 - 16 * r =
      r * (r ^ 2 + 32 * r - 16) by ring]
    exact mul_nonneg hr0.le (by nlinarith [sq_nonneg (r - 6)])
  have hotherNum : -r ^ 2 + 2 * r + 16 ≤ 0 := by
    have hnon : 0 ≤ (r - 6) * (r + 4) := mul_nonneg (by linarith) (by linarith)
    nlinarith
  have hzero : 0 ≤ symZeroSeventeenTwo r := div_nonneg hzeroNum hD.le
  have hother : symOtherSeventeenTwo r ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg hotherNum hD.le
  have h0 : menuCoeff (Finset.univ : Finset (Fin 17)) 2 (SeventeenQOfTwo r) 0 =
      symZeroSeventeenTwo r := by
    simpa using menuCoeff_SeventeenQOfTwo_apply hr0 0
  have h1 : menuCoeff (Finset.univ : Finset (Fin 17)) 2 (SeventeenQOfTwo r) 1 =
      symOtherSeventeenTwo r := by
    simpa using menuCoeff_SeventeenQOfTwo_apply hr0 1
  have h2 : menuCoeff (Finset.univ : Finset (Fin 17)) 2 (SeventeenQOfTwo r) 2 =
      symOtherSeventeenTwo r := by
    simpa using menuCoeff_SeventeenQOfTwo_apply hr0 2
  have h3 : menuCoeff (Finset.univ : Finset (Fin 17)) 2 (SeventeenQOfTwo r) 3 =
      symOtherSeventeenTwo r := by
    simpa using menuCoeff_SeventeenQOfTwo_apply hr0 3
  have h4 : menuCoeff (Finset.univ : Finset (Fin 17)) 2 (SeventeenQOfTwo r) 4 =
      symOtherSeventeenTwo r := by
    simpa using menuCoeff_SeventeenQOfTwo_apply hr0 4
  have h5 : menuCoeff (Finset.univ : Finset (Fin 17)) 2 (SeventeenQOfTwo r) 5 =
      symOtherSeventeenTwo r := by
    simpa using menuCoeff_SeventeenQOfTwo_apply hr0 5
  have h6 : menuCoeff (Finset.univ : Finset (Fin 17)) 2 (SeventeenQOfTwo r) 6 =
      symOtherSeventeenTwo r := by
    simpa using menuCoeff_SeventeenQOfTwo_apply hr0 6
  have h7 : menuCoeff (Finset.univ : Finset (Fin 17)) 2 (SeventeenQOfTwo r) 7 =
      symOtherSeventeenTwo r := by
    simpa using menuCoeff_SeventeenQOfTwo_apply hr0 7
  have h8 : menuCoeff (Finset.univ : Finset (Fin 17)) 2 (SeventeenQOfTwo r) 8 =
      symOtherSeventeenTwo r := by
    simpa using menuCoeff_SeventeenQOfTwo_apply hr0 8
  have h9 : menuCoeff (Finset.univ : Finset (Fin 17)) 2 (SeventeenQOfTwo r) 9 =
      symOtherSeventeenTwo r := by
    simpa using menuCoeff_SeventeenQOfTwo_apply hr0 9
  have h10 : menuCoeff (Finset.univ : Finset (Fin 17)) 2 (SeventeenQOfTwo r) 10 =
      symOtherSeventeenTwo r := by
    simpa using menuCoeff_SeventeenQOfTwo_apply hr0 10
  have h11 : menuCoeff (Finset.univ : Finset (Fin 17)) 2 (SeventeenQOfTwo r) 11 =
      symOtherSeventeenTwo r := by
    simpa using menuCoeff_SeventeenQOfTwo_apply hr0 11
  have h12 : menuCoeff (Finset.univ : Finset (Fin 17)) 2 (SeventeenQOfTwo r) 12 =
      symOtherSeventeenTwo r := by
    simpa using menuCoeff_SeventeenQOfTwo_apply hr0 12
  have h13 : menuCoeff (Finset.univ : Finset (Fin 17)) 2 (SeventeenQOfTwo r) 13 =
      symOtherSeventeenTwo r := by
    simpa using menuCoeff_SeventeenQOfTwo_apply hr0 13
  have h14 : menuCoeff (Finset.univ : Finset (Fin 17)) 2 (SeventeenQOfTwo r) 14 =
      symOtherSeventeenTwo r := by
    simpa using menuCoeff_SeventeenQOfTwo_apply hr0 14
  have h15 : menuCoeff (Finset.univ : Finset (Fin 17)) 2 (SeventeenQOfTwo r) 15 =
      symOtherSeventeenTwo r := by
    simpa using menuCoeff_SeventeenQOfTwo_apply hr0 15
  have h16 : menuCoeff (Finset.univ : Finset (Fin 17)) 2 (SeventeenQOfTwo r) 16 =
      symOtherSeventeenTwo r := by
    simpa using menuCoeff_SeventeenQOfTwo_apply hr0 16
  rw [sum_univ_seventeen, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16]
  simp only [abs_of_nonneg hzero, abs_of_nonpos hother]
  unfold symValueSeventeenTwo symZeroSeventeenTwo symOtherSeventeenTwo
  field_simp [hD.ne']
  ring

/-- Every point in the symmetric sign regime lower-bounds every sharp
constant with budget at least 17. -/
theorem SeventeenQOfTwo_le_sharpMenuConstant {K : ℕ} (hK : 17 ≤ K)
    {r : ℝ} (hr : 6 ≤ r) :
    symValueSeventeenTwo r ≤ sharpMenuConstant K 2 := by
  apply le_sharpMenuConstant_of_lowerBound (by norm_num : (1 : ℝ) ≤ 2)
  intro d hd
  have h17 : MenuMeanBound (Fin 17) 17 2 d :=
    SafeAgents.Rough.MenuNormalize.menuMeanBound_of_embedding (Fin.castLEEmb hK)
      (SafeAgents.Rough.MenuNormalize.menuMeanBound_mono_budget hK (hd (Fin K)))
  have hle := SafeAgents.Rough.Cap3.Bridge.coeffSum_le_of_menuMeanBound
    (t := (Finset.univ : Finset (Fin 17))) (by exact ⟨0, by simp⟩) (by simp)
    (q := SeventeenQOfTwo r) (fun a _ => SeventeenQOfTwo_pos (by linarith) a) h17
  rwa [coeffSum_SeventeenQOfTwo_of_six_le hr] at hle

/-- The rational symmetric ratio `16 / scalarCenterSeventeen`. -/
noncomputable def witnessRSeventeen : ℝ := (16000000000000000000000000000000 / 1071068022252521133938343832883)

/-- Exact absolute-coefficient-sum value at `witnessRSeventeen`. -/
noncomputable def witnessValueSeventeen : ℝ := (3690646467320036403222676364786610244648249312817025310223712249085389331215169928814752389 / 2088999415478639970786989250635355200013063065819732403647853750914610668784830071185247611)

lemma witnessRSeventeen_eq_16_div_scalarCenterSeventeen :
    witnessRSeventeen = 16 / scalarCenterSeventeen := by
  norm_num [witnessRSeventeen, scalarCenterSeventeen]

lemma witnessRSeventeen_six_le : 6 ≤ witnessRSeventeen := by
  norm_num [witnessRSeventeen]

lemma symValueSeventeenTwo_witnessRSeventeen :
    symValueSeventeenTwo witnessRSeventeen = witnessValueSeventeen := by
  norm_num [symValueSeventeenTwo, symDenSeventeenTwo, witnessRSeventeen,
    witnessValueSeventeen]

lemma coeffSum_witnessRSeventeen :
    (∑ a : Fin 17, |menuCoeff (Finset.univ : Finset (Fin 17)) 2
      (SeventeenQOfTwo witnessRSeventeen) a|) = witnessValueSeventeen := by
  rw [coeffSum_SeventeenQOfTwo_of_six_le witnessRSeventeen_six_le]
  exact symValueSeventeenTwo_witnessRSeventeen

theorem witnessValueSeventeen_le_sharpMenuConstant {K : ℕ} (hK : 17 ≤ K) :
    witnessValueSeventeen ≤ sharpMenuConstant K 2 := by
  have h := SeventeenQOfTwo_le_sharpMenuConstant hK
    (r := witnessRSeventeen) witnessRSeventeen_six_le
  rwa [symValueSeventeenTwo_witnessRSeventeen] at h

/-- Near-optimal exact rational bracket for the seventeen-entry sharp constant. -/
theorem sharpMenuConstant_seventeen_two_bracket :
    witnessValueSeventeen ≤ sharpMenuConstant 17 2 ∧
      sharpMenuConstant 17 2 ≤ SeventeenCap :=
  ⟨witnessValueSeventeen_le_sharpMenuConstant (by norm_num),
    sharpMenuConstant_seventeen_two_le_seventeenCap⟩

lemma seventeen_two_bracket_width_lt :
    0 < SeventeenCap - witnessValueSeventeen ∧
      SeventeenCap - witnessValueSeventeen < 1 / 10 ^ 30 := by
  constructor <;> norm_num [SeventeenCap, witnessValueSeventeen]

lemma seventeen_two_bracket_width_lt_1e20 :
    0 < SeventeenCap - witnessValueSeventeen ∧
      SeventeenCap - witnessValueSeventeen < 1 / 10 ^ 20 := by
  have h := seventeen_two_bracket_width_lt
  exact ⟨h.1, lt_trans h.2 (by norm_num)⟩

end SafeAgents.Rough.Cap4.SeventeenTwoMergeM10
