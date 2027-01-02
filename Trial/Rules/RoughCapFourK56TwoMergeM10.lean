import Trial.Rules.RoughCapFourK55TwoMerge

/-!
# Fifty-six-entry exponent-two cap by merging negative coefficients

For at most fifty-six entries there are at most fifty-five negative coefficients.
Cauchy--Schwarz and the general normalized merge reduce the absolute
coefficient sum to `110 / (55 + X²) - 1 / (1 + X)`.  The exact
square-plus-nonnegative-linear certificate below bounds this scalar envelope.
A rational symmetric witness gives a rational bracket of width below
`10⁻⁵⁰` (in fact approximately `3.14 * 10⁻⁵⁶`, wider than the bracket in
`RoughCapFourK56TwoMerge.lean`).

The maximizing critical point satisfies
`X⁴ - 220X³ - 330X² - 220X + 3025 = 0`.  The rational center used below is a
55-decimal upward approximation of its relevant positive root; all subsequent
constants are exact rational numbers, and the certificate itself needs no
numerical approximation.
-/

namespace SafeAgents.Rough.Cap4.FiftySixM10TwoMerge

open scoped Real
open Finset Set
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.FiniteMenuCap
open SafeAgents.Rough.Cap3.SharpBudget
open SafeAgents.Rough.Cap3.Bridge

variable {A : Type} [DecidableEq A]

/-! ## Exponent-two upper bound for `K = 56` -/

/-- Positive scalar cap for the fifty-six-entry envelope. -/
noncomputable def FiftySixM10PosCap : ℝ := (957509180341133180524138321955646060679982313545098791 / 625000000000000000000000000000000000000000000000000000)

/-- Absolute-coefficient cap for fiftysixM10 entries at exponent two. -/
noncomputable def FiftySixM10Cap : ℝ := (645009180341133180524138321955646060679982313545098791 / 312500000000000000000000000000000000000000000000000000)

/-- Center of the square in the exact scalar certificate. -/
noncomputable def scalarCenterFiftySixM10 : ℝ := (18788611757146856043907459268349891350192271518434693753 / 10000000000000000000000000000000000000000000000000000000)

/-- Linear factor multiplying the square in the scalar certificate. -/
noncomputable def scalarSquareLinearFiftySixM10 : ℝ := (25902814145039130059149293097226781617789629591586349602527825383605675767550645287161473199854076466215552623 / 3125000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)

/-- Remaining nonnegative linear coefficient in the scalar certificate. -/
noncomputable def scalarLinearCoeffFiftySixM10 : ℝ := (78982699090343216007461743756452271526346376561835120693418254699236900502852079675475015858443923971982592357 / 62500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)

/-- Remaining positive constant in the scalar certificate. -/
noncomputable def scalarConstantFiftySixM10 : ℝ := (84526408337739517350822624777555142412972235249645902137360643862411315732408800733760389158968562823686346712880771703863573677985230275499466498838877383888851393 / 312500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)

/-- Exact square-plus-nonnegative-linear certificate for the `n = 55` scalar
envelope.  Every coefficient on the right is nonnegative on `X ≥ 0`. -/
lemma normalized_fiftysixM10_le_fiftySixPosCap {X : ℝ} (hX : 0 ≤ X) :
    110 / (55 + X ^ 2) - 1 / (1 + X) ≤ FiftySixM10PosCap := by
  have hXden : 0 < 1 + X := by linarith
  have hXsqden : 0 < 55 + X ^ 2 := by positivity
  have hden : 0 < (55 + X ^ 2) * (1 + X) := mul_pos hXsqden hXden
  have hg : 110 / (55 + X ^ 2) - 1 / (1 + X) =
      (-X ^ 2 + 110 * X + 55) / ((55 + X ^ 2) * (1 + X)) := by
    field_simp [hXden.ne', hXsqden.ne']
    ring
  rw [hg, div_le_iff₀ hden]
  have hfac : 0 ≤ FiftySixM10PosCap * X + scalarSquareLinearFiftySixM10 := by
    have hmul : 0 ≤ FiftySixM10PosCap * X :=
      mul_nonneg (by norm_num [FiftySixM10PosCap]) hX
    have hq : 0 ≤ scalarSquareLinearFiftySixM10 := by
      norm_num [scalarSquareLinearFiftySixM10]
    linarith
  have hprod : 0 ≤ (FiftySixM10PosCap * X + scalarSquareLinearFiftySixM10) *
      (X - scalarCenterFiftySixM10) ^ 2 := mul_nonneg hfac (sq_nonneg _)
  have hlin : 0 ≤ scalarLinearCoeffFiftySixM10 * X :=
    mul_nonneg (by norm_num [scalarLinearCoeffFiftySixM10]) hX
  have hconst : 0 ≤ scalarConstantFiftySixM10 := by
    norm_num [scalarConstantFiftySixM10]
  have hid : FiftySixM10PosCap * ((55 + X ^ 2) * (1 + X)) -
      (-X ^ 2 + 110 * X + 55) =
      (FiftySixM10PosCap * X + scalarSquareLinearFiftySixM10) *
          (X - scalarCenterFiftySixM10) ^ 2 +
        scalarLinearCoeffFiftySixM10 * X + scalarConstantFiftySixM10 := by
    simp only [FiftySixM10PosCap, scalarSquareLinearFiftySixM10, scalarCenterFiftySixM10,
      scalarLinearCoeffFiftySixM10, scalarConstantFiftySixM10]
    ring_nf
  have hP : 0 ≤ FiftySixM10PosCap * ((55 + X ^ 2) * (1 + X)) -
      (-X ^ 2 + 110 * X + 55) := by
    rw [hid]
    exact add_nonneg (add_nonneg hprod hlin) hconst
  linarith

/-- Cauchy reduction for the fifty-six-entry scalar envelope. -/
lemma normalized_fiftysixM10_le_fiftySixPosCap_of_sq_sum_le {X Y : ℝ}
    (hX : 0 ≤ X) (hXY : X ^ 2 ≤ 55 * Y) :
    2 / (1 + Y) - 1 / (1 + X) ≤ FiftySixM10PosCap := by
  have hY : 0 ≤ Y := by nlinarith [sq_nonneg X]
  have hYden : 0 < 1 + Y := by linarith
  have hXsqden : 0 < 55 + X ^ 2 := by positivity
  have hcompare : 2 / (1 + Y) ≤ 110 / (55 + X ^ 2) := by
    apply (div_le_div_iff₀ hYden hXsqden).2
    nlinarith
  exact (sub_le_sub_right hcompare (1 / (1 + X))).trans
    (normalized_fiftysixM10_le_fiftySixPosCap hX)

/-- FiftySixM10-entry exponent-two absolute-coefficient cap. -/
lemma sum_abs_menuCoeff_two_le_fiftySixCap {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 56) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) :
    (∑ a ∈ t, |SafeAgents.Rough.menuCoeff t 2 q a|) ≤ FiftySixM10Cap := by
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
    (A := A) (t := t) 56 (by norm_num) ht hcard hp hpsum
    (c := FiftySixM10PosCap)
    (fun hX hXY => normalized_fiftysixM10_le_fiftySixPosCap_of_sq_sum_le hX hXY)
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
        2 * FiftySixM10PosCap - 1 := hbound
    _ = FiftySixM10Cap := by norm_num [FiftySixM10PosCap, FiftySixM10Cap]

/-- The fifty-six-entry cap packaged as a finite menu-mean bound. -/
lemma menuMeanBound_fin_fiftysixM10_two_fiftySixCap :
    MenuMeanBound (Fin 56) 56 2 FiftySixM10Cap := by
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_two_le_fiftySixCap ht hcard hq

/-- The fifty-six-entry cap uniformly over all action types. -/
lemma universalMenuBound_fiftysixM10_two_fiftySixCap :
    UniversalMenuBound 56 2 FiftySixM10Cap := by
  classical
  intro Ar
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_two_le_fiftySixCap ht hcard hq

/-- Upper bound for the sharp fifty-six-entry exponent-two constant. -/
lemma sharpMenuConstant_fiftysixM10_two_le_fiftySixCap :
    sharpMenuConstant 56 2 ≤ FiftySixM10Cap :=
  sharpMenuConstant_le_of_bound (by norm_num) universalMenuBound_fiftysixM10_two_fiftySixCap


/-! ## A matching symmetric fifty-six-entry witness -/

/-- Expansion of a finite sum over `Fin 56`. -/
lemma sum_univ_fiftysixM10 {M : Type} [AddCommMonoid M] (f : Fin 56 → M) :
    ∑ i, f i = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 + f 11 + f 12 + f 13 + f 14 + f 15 + f 16 + f 17 + f 18 + f 19 + f 20 + f 21 + f 22 + f 23 + f 24 + f 25 + f 26 + f 27 + f 28 + f 29 + f 30 + f 31 + f 32 + f 33 + f 34 + f 35 + f 36 + f 37 + f 38 + f 39 + f 40 + f 41 + f 42 + f 43 + f 44 + f 45 + f 46 + f 47 + f 48 + f 49 + f 50 + f 51 + f 52 + f 53 + f 54 + f 55 := by
  rw [Fin.sum_univ_castSucc,
    SafeAgents.Rough.Cap4.FiftyFiveTwoMerge.sum_univ_fiftyfive
      (fun i : Fin 55 => f i.castSucc)]
  rfl

/-- The symmetric fifty-six-entry menu `(1, r, ..., r)`. -/
noncomputable def FiftySixM10QOfTwo (r : ℝ) : Fin 56 → ℝ :=
  fun i => if i = 0 then 1 else r

lemma FiftySixM10QOfTwo_pos {r : ℝ} (hr : 0 < r) : ∀ i, 0 < FiftySixM10QOfTwo r i := by
  intro i
  fin_cases i <;> norm_num [FiftySixM10QOfTwo, hr]

noncomputable def symDenFiftySixM10 (r : ℝ) : ℝ := (r ^ 2 + 55) * (r + 55)
noncomputable def symZeroFiftySixM10 (r : ℝ) : ℝ :=
  (r ^ 3 + 110 * r ^ 2 - 55 * r) / symDenFiftySixM10 r
noncomputable def symOtherFiftySixM10 (r : ℝ) : ℝ :=
  (-r ^ 2 + 2 * r + 55) / symDenFiftySixM10 r
noncomputable def symValueFiftySixM10 (r : ℝ) : ℝ :=
  (r ^ 3 + 165 * r ^ 2 - 165 * r - 3025) / symDenFiftySixM10 r

lemma symDenFiftySixM10_pos {r : ℝ} (hr : 0 < r) : 0 < symDenFiftySixM10 r := by
  unfold symDenFiftySixM10
  positivity

set_option maxHeartbeats 32000000 in
/-- Exact formula for the exponent-two coefficients of the symmetric menu. -/
lemma menuCoeff_FiftySixM10QOfTwo_apply {r : ℝ} (hr : 0 < r) (a : Fin 56) :
    menuCoeff (Finset.univ : Finset (Fin 56)) 2 (FiftySixM10QOfTwo r) a =
      if a = 0 then symZeroFiftySixM10 r else symOtherFiftySixM10 r := by
  fin_cases a <;>
    norm_num [FiftySixM10QOfTwo, symZeroFiftySixM10, symOtherFiftySixM10,
      symDenFiftySixM10, menuCoeff, menuDenWeight, menuNumWeight,
      sum_univ_fiftysixM10, Real.rpow_neg, Real.rpow_neg_one,
      Real.rpow_natCast] <;>
    field_simp [hr.ne'] <;> ring

/-- In the one-positive/55-negative sign regime, the absolute sum is
`symValueFiftySixM10`. -/
lemma coeffSum_FiftySixM10QOfTwo_of_nine_le {r : ℝ} (hr : 9 ≤ r) :
    (∑ a : Fin 56, |menuCoeff (Finset.univ : Finset (Fin 56)) 2
      (FiftySixM10QOfTwo r) a|) = symValueFiftySixM10 r := by
  have hr0 : 0 < r := by linarith
  have hD := symDenFiftySixM10_pos hr0
  have hzeroNum : 0 ≤ r ^ 3 + 110 * r ^ 2 - 55 * r := by
    have hfac : 0 ≤ r * (r ^ 2 + 110 * r - 55) := by
      apply mul_nonneg hr0.le
      nlinarith [sq_nonneg r, hr]
    nlinarith [hfac]
  have hotherNum : -r ^ 2 + 2 * r + 55 ≤ 0 := by
    have hnon : 0 ≤ (r - 8) * (r + 6) :=
      mul_nonneg (by linarith) (by linarith)
    nlinarith [hnon]
  have hzero : 0 ≤ symZeroFiftySixM10 r := div_nonneg hzeroNum hD.le
  have hother : symOtherFiftySixM10 r ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg hotherNum hD.le
  have h0abs : |menuCoeff (Finset.univ : Finset (Fin 56)) 2
      (FiftySixM10QOfTwo r) 0| = symZeroFiftySixM10 r := by
    rw [menuCoeff_FiftySixM10QOfTwo_apply hr0 0]
    simp [abs_of_nonneg hzero]
  have hotherAbs : ∀ a ∈ (Finset.univ.erase (0 : Fin 56)),
      |menuCoeff (Finset.univ : Finset (Fin 56)) 2 (FiftySixM10QOfTwo r) a| =
        -symOtherFiftySixM10 r := by
    intro a ha
    have ha0 : a ≠ 0 := (Finset.mem_erase.mp ha).1
    rw [menuCoeff_FiftySixM10QOfTwo_apply hr0 a]
    simp [ha0, abs_of_nonpos hother]
  have hsplit : (∑ a : Fin 56, |menuCoeff (Finset.univ : Finset (Fin 56)) 2
      (FiftySixM10QOfTwo r) a|) =
      |menuCoeff (Finset.univ : Finset (Fin 56)) 2 (FiftySixM10QOfTwo r) 0| +
        ∑ a ∈ (Finset.univ.erase (0 : Fin 56)),
          |menuCoeff (Finset.univ : Finset (Fin 56)) 2 (FiftySixM10QOfTwo r) a| := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin 56))]
  rw [hsplit, h0abs, Finset.sum_congr rfl hotherAbs, Finset.sum_const]
  simp only [nsmul_eq_mul]
  have hcard : ((Finset.univ.erase (0 : Fin 56)).card : ℝ) = 55 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _)]
    norm_num
  rw [hcard]
  unfold symValueFiftySixM10 symZeroFiftySixM10 symOtherFiftySixM10
  field_simp [hD.ne']
  ring

/-- Every point in the symmetric sign regime lower-bounds every sharp
constant with budget at least 56. -/
theorem FiftySixM10QOfTwo_le_sharpMenuConstant {K : ℕ} (hK : 56 ≤ K)
    {r : ℝ} (hr : 9 ≤ r) :
    symValueFiftySixM10 r ≤ sharpMenuConstant K 2 := by
  apply le_sharpMenuConstant_of_lowerBound (by norm_num : (1 : ℝ) ≤ 2)
  intro d hd
  have h42 : MenuMeanBound (Fin 56) 56 2 d :=
    SafeAgents.Rough.MenuNormalize.menuMeanBound_of_embedding (Fin.castLEEmb hK)
      (SafeAgents.Rough.MenuNormalize.menuMeanBound_mono_budget hK (hd (Fin K)))
  have hle := SafeAgents.Rough.Cap3.Bridge.coeffSum_le_of_menuMeanBound
    (t := (Finset.univ : Finset (Fin 56))) (by exact ⟨0, by simp⟩) (by simp)
    (q := FiftySixM10QOfTwo r) (fun a _ => FiftySixM10QOfTwo_pos (by linarith) a) h42
  rwa [coeffSum_FiftySixM10QOfTwo_of_nine_le hr] at hle

/-- The rational symmetric ratio `55 / scalarCenterFiftySixM10`. -/
noncomputable def witnessRFiftySixM10 : ℝ := (550000000000000000000000000000000000000000000000000000000 / 18788611757146856043907459268349891350192271518434693753)

/-- Exact absolute-coefficient-sum value at `witnessRFiftySixM10`. -/
noncomputable def witnessValueFiftySixM10 : ℝ := (347789131908605177175179653202545175736021517931279806159392423078794169130551457562116226446892399872699494063440129435225066073539819751455724759509998137433552331223 / 168500088113409714402078171470027095511642839546010474261436561039232707650685674363624800435513643871962561436379870564774933926460180248544275240490001862566447668777)

lemma witnessRFiftySixM10_eq_55_div_scalarCenterFiftySixM10 :
    witnessRFiftySixM10 = 55 / scalarCenterFiftySixM10 := by
  norm_num [witnessRFiftySixM10, scalarCenterFiftySixM10]

lemma witnessRFiftySixM10_nine_le : 9 ≤ witnessRFiftySixM10 := by
  norm_num [witnessRFiftySixM10]

lemma symValueFiftySixM10_witnessRFiftySixM10 :
    symValueFiftySixM10 witnessRFiftySixM10 = witnessValueFiftySixM10 := by
  norm_num [symValueFiftySixM10, symDenFiftySixM10, witnessRFiftySixM10,
    witnessValueFiftySixM10]

lemma coeffSum_witnessRFiftySixM10 :
    (∑ a : Fin 56, |menuCoeff (Finset.univ : Finset (Fin 56)) 2
      (FiftySixM10QOfTwo witnessRFiftySixM10) a|) = witnessValueFiftySixM10 := by
  rw [coeffSum_FiftySixM10QOfTwo_of_nine_le witnessRFiftySixM10_nine_le]
  exact symValueFiftySixM10_witnessRFiftySixM10

theorem witnessValueFiftySixM10_le_sharpMenuConstant {K : ℕ} (hK : 56 ≤ K) :
    witnessValueFiftySixM10 ≤ sharpMenuConstant K 2 := by
  have h := FiftySixM10QOfTwo_le_sharpMenuConstant hK
    (r := witnessRFiftySixM10) witnessRFiftySixM10_nine_le
  rwa [symValueFiftySixM10_witnessRFiftySixM10] at h

/-- Near-optimal exact rational bracket for the fifty-six-entry sharp constant. -/
theorem sharpMenuConstant_fiftysixM10_two_bracket :
    witnessValueFiftySixM10 ≤ sharpMenuConstant 56 2 ∧
      sharpMenuConstant 56 2 ≤ FiftySixM10Cap :=
  ⟨witnessValueFiftySixM10_le_sharpMenuConstant (by norm_num),
    sharpMenuConstant_fiftysixM10_two_le_fiftySixCap⟩

lemma fiftysixM10_two_bracket_width_lt_1e50 :
    0 < FiftySixM10Cap - witnessValueFiftySixM10 ∧
      FiftySixM10Cap - witnessValueFiftySixM10 < 1 / 10 ^ 50 := by
  constructor <;> norm_num [FiftySixM10Cap, witnessValueFiftySixM10]

end SafeAgents.Rough.Cap4.FiftySixM10TwoMerge
