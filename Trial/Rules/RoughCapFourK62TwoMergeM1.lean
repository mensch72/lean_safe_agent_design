import Trial.Rules.RoughCapFourK61TwoMergeM1

/-!
# Sixty-two-entry exponent-two cap by merging negative coefficients

For at most sixty-two entries there are at most sixty-one negative
coefficients.  Cauchy--Schwarz and the general normalized merge reduce the
absolute coefficient sum to `122 / (61 + X²) - 1 / (1 + X)`.  The exact
square-plus-nonnegative-linear certificate below bounds this scalar envelope.
A rational symmetric witness gives a bracket of width below `10⁻⁵⁰`.

The maximizing critical point satisfies
`X⁴ - 244X³ - 366X² - 244X + 3721 = 0`.  The rational center used below is a
64-decimal truncation of its relevant positive root; all subsequent constants
are exact rational numbers, and the certificate itself needs no numerical
approximation.
-/

namespace SafeAgents.Rough.Cap4.SixtyTwoTwoMergeM1

open scoped Real
open Finset Set
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.FiniteMenuCap
open SafeAgents.Rough.Cap3.SharpBudget
open SafeAgents.Rough.Cap3.Bridge

variable {A : Type} [DecidableEq A]

/-! ## Exponent-two upper bound for `K = 62` -/

/-- Positive scalar cap for the sixty-two-entry envelope. -/
noncomputable def SixtyTwoPosCap : ℝ := (15436709496760800904154622072594737178119797547644957467902736783 / 10000000000000000000000000000000000000000000000000000000000000000)

/-- Absolute-coefficient cap for sixty-two entries at exponent two. -/
noncomputable def SixtyTwoCap : ℝ := (10436709496760800904154622072594737178119797547644957467902736783 / 5000000000000000000000000000000000000000000000000000000000000000)

/-- Center of the square in the exact scalar certificate. -/
noncomputable def scalarCenterSixtyTwo : ℝ := (9815992403566897037418442031118057049207913928429185452245656499 / 5000000000000000000000000000000000000000000000000000000000000000)

/-- Linear factor multiplying the square in the scalar certificate. -/
noncomputable def scalarSquareLinearSixtyTwo : ℝ := (215118396898175001924966683789329063650502298353969831502033314447661122873700781903657962654805866768029471148817772106630302717 / 25000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)

/-- Remaining nonnegative linear coefficient in the scalar certificate. -/
noncomputable def scalarLinearCoeffSixtyTwo : ℝ := (73894969497047207207138779287098783828523146899950278360779515678745529747010299333091469401594769039533228787561383810305223349 / 250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)

/-- Remaining positive constant in the scalar certificate. -/
noncomputable def scalarConstantSixtyTwo : ℝ := (2277733485728648208243069516907038765481389519603964248580139285451148241722598242088784111216007730519156271130231578726592233612753608755044551748387057409613575655700807097521206654223868283 / 625000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)

/-- Exact square-plus-nonnegative-linear certificate for the `n = 61` scalar
envelope.  Every coefficient on the right is nonnegative on `X ≥ 0`. -/
lemma normalized_sixtytwo_le_sixtytwoPosCap {X : ℝ} (hX : 0 ≤ X) :
    122 / (61 + X ^ 2) - 1 / (1 + X) ≤ SixtyTwoPosCap := by
  have hXden : 0 < 1 + X := by linarith
  have hXsqden : 0 < 61 + X ^ 2 := by positivity
  have hden : 0 < (61 + X ^ 2) * (1 + X) := mul_pos hXsqden hXden
  have hg : 122 / (61 + X ^ 2) - 1 / (1 + X) =
      (-X ^ 2 + 122 * X + 61) / ((61 + X ^ 2) * (1 + X)) := by
    field_simp [hXden.ne', hXsqden.ne']
    ring
  rw [hg, div_le_iff₀ hden]
  have hfac : 0 ≤ SixtyTwoPosCap * X + scalarSquareLinearSixtyTwo := by
    have hmul : 0 ≤ SixtyTwoPosCap * X :=
      mul_nonneg (by norm_num [SixtyTwoPosCap]) hX
    have hq : 0 ≤ scalarSquareLinearSixtyTwo := by
      norm_num [scalarSquareLinearSixtyTwo]
    linarith
  have hprod : 0 ≤ (SixtyTwoPosCap * X + scalarSquareLinearSixtyTwo) *
      (X - scalarCenterSixtyTwo) ^ 2 := mul_nonneg hfac (sq_nonneg _)
  have hlin : 0 ≤ scalarLinearCoeffSixtyTwo * X :=
    mul_nonneg (by norm_num [scalarLinearCoeffSixtyTwo]) hX
  have hconst : 0 ≤ scalarConstantSixtyTwo := by
    norm_num [scalarConstantSixtyTwo]
  have hid : SixtyTwoPosCap * ((61 + X ^ 2) * (1 + X)) -
      (-X ^ 2 + 122 * X + 61) =
      (SixtyTwoPosCap * X + scalarSquareLinearSixtyTwo) *
          (X - scalarCenterSixtyTwo) ^ 2 +
        scalarLinearCoeffSixtyTwo * X + scalarConstantSixtyTwo := by
    simp only [SixtyTwoPosCap, scalarSquareLinearSixtyTwo, scalarCenterSixtyTwo,
      scalarLinearCoeffSixtyTwo, scalarConstantSixtyTwo]
    ring_nf
  have hP : 0 ≤ SixtyTwoPosCap * ((61 + X ^ 2) * (1 + X)) -
      (-X ^ 2 + 122 * X + 61) := by
    rw [hid]
    exact add_nonneg (add_nonneg hprod hlin) hconst
  linarith

/-- Cauchy reduction for the sixty-two-entry scalar envelope. -/
lemma normalized_sixtytwo_le_sixtytwoPosCap_of_sq_sum_le {X Y : ℝ}
    (hX : 0 ≤ X) (hXY : X ^ 2 ≤ 61 * Y) :
    2 / (1 + Y) - 1 / (1 + X) ≤ SixtyTwoPosCap := by
  have hY : 0 ≤ Y := by nlinarith [sq_nonneg X]
  have hYden : 0 < 1 + Y := by linarith
  have hXsqden : 0 < 61 + X ^ 2 := by positivity
  have hcompare : 2 / (1 + Y) ≤ 122 / (61 + X ^ 2) := by
    apply (div_le_div_iff₀ hYden hXsqden).2
    nlinarith
  exact (sub_le_sub_right hcompare (1 / (1 + X))).trans
    (normalized_sixtytwo_le_sixtytwoPosCap hX)

/-- Sixty-two-entry exponent-two absolute-coefficient cap. -/
lemma sum_abs_menuCoeff_two_le_sixtytwoCap {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 62) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) :
    (∑ a ∈ t, |SafeAgents.Rough.menuCoeff t 2 q a|) ≤ SixtyTwoCap := by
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
    (A := A) (t := t) 62 (by norm_num) ht hcard hp hpsum
    (c := SixtyTwoPosCap)
    (fun hX hXY => normalized_sixtytwo_le_sixtytwoPosCap_of_sq_sum_le hX hXY)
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
        2 * SixtyTwoPosCap - 1 := hbound
    _ = SixtyTwoCap := by norm_num [SixtyTwoPosCap, SixtyTwoCap]

/-- The sixty-two-entry cap packaged as a finite menu-mean bound. -/
lemma menuMeanBound_fin_sixtytwo_two_sixtytwoCap :
    MenuMeanBound (Fin 62) 62 2 SixtyTwoCap := by
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_two_le_sixtytwoCap ht hcard hq

/-- The sixty-two-entry cap uniformly over all action types. -/
lemma universalMenuBound_sixtytwo_two_sixtytwoCap :
    UniversalMenuBound 62 2 SixtyTwoCap := by
  classical
  intro Ar
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_two_le_sixtytwoCap ht hcard hq

/-- Upper bound for the sharp sixty-two-entry exponent-two constant. -/
lemma sharpMenuConstant_sixtytwo_two_le_sixtytwoCap :
    sharpMenuConstant 62 2 ≤ SixtyTwoCap :=
  sharpMenuConstant_le_of_bound (by norm_num) universalMenuBound_sixtytwo_two_sixtytwoCap


/-! ## A matching symmetric sixty-two-entry witness -/

/-- Expansion of a finite sum over `Fin 62`. -/
lemma sum_univ_sixtytwo {M : Type} [AddCommMonoid M] (f : Fin 62 → M) :
    ∑ i, f i = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 + f 11 + f 12 + f 13 + f 14 + f 15 + f 16 + f 17 + f 18 + f 19 + f 20 + f 21 + f 22 + f 23 + f 24 + f 25 + f 26 + f 27 + f 28 + f 29 + f 30 + f 31 + f 32 + f 33 + f 34 + f 35 + f 36 + f 37 + f 38 + f 39 + f 40 + f 41 + f 42 + f 43 + f 44 + f 45 + f 46 + f 47 + f 48 + f 49 + f 50 + f 51 + f 52 + f 53 + f 54 + f 55 + f 56 + f 57 + f 58 + f 59 + f 60 + f 61 := by
  rw [Fin.sum_univ_castSucc,
    SafeAgents.Rough.Cap4.SixtyOneTwoMergeM1.sum_univ_sixtyone
      (fun i : Fin 61 => f i.castSucc)]
  rfl

/-- The symmetric sixty-two-entry menu `(1, r, ..., r)`. -/
noncomputable def SixtyTwoQOfTwo (r : ℝ) : Fin 62 → ℝ :=
  fun i => if i = 0 then 1 else r

lemma SixtyTwoQOfTwo_pos {r : ℝ} (hr : 0 < r) : ∀ i, 0 < SixtyTwoQOfTwo r i := by
  intro i
  fin_cases i <;> norm_num [SixtyTwoQOfTwo, hr]

noncomputable def symDenSixtyTwo (r : ℝ) : ℝ := (r ^ 2 + 61) * (r + 61)
noncomputable def symZeroSixtyTwo (r : ℝ) : ℝ :=
  (r ^ 3 + 122 * r ^ 2 - 61 * r) / symDenSixtyTwo r
noncomputable def symOtherSixtyTwo (r : ℝ) : ℝ :=
  (-r ^ 2 + 2 * r + 61) / symDenSixtyTwo r
noncomputable def symValueSixtyTwo (r : ℝ) : ℝ :=
  (r ^ 3 + 183 * r ^ 2 - 183 * r - 3721) / symDenSixtyTwo r

lemma symDenSixtyTwo_pos {r : ℝ} (hr : 0 < r) : 0 < symDenSixtyTwo r := by
  unfold symDenSixtyTwo
  positivity

set_option maxHeartbeats 64000000 in
/-- Exact formula for the exponent-two coefficients of the symmetric menu. -/
lemma menuCoeff_SixtyTwoQOfTwo_apply {r : ℝ} (hr : 0 < r) (a : Fin 62) :
    menuCoeff (Finset.univ : Finset (Fin 62)) 2 (SixtyTwoQOfTwo r) a =
      if a = 0 then symZeroSixtyTwo r else symOtherSixtyTwo r := by
  fin_cases a <;>
    norm_num [SixtyTwoQOfTwo, symZeroSixtyTwo, symOtherSixtyTwo,
      symDenSixtyTwo, menuCoeff, menuDenWeight, menuNumWeight,
      sum_univ_sixtytwo, Real.rpow_neg, Real.rpow_neg_one,
      Real.rpow_natCast] <;>
    field_simp [hr.ne'] <;> ring

/-- In the one-positive/61-negative sign regime, the absolute sum is
`symValueSixtyTwo`. -/
lemma coeffSum_SixtyTwoQOfTwo_of_nine_le {r : ℝ} (hr : 9 ≤ r) :
    (∑ a : Fin 62, |menuCoeff (Finset.univ : Finset (Fin 62)) 2
      (SixtyTwoQOfTwo r) a|) = symValueSixtyTwo r := by
  have hr0 : 0 < r := by linarith
  have hD := symDenSixtyTwo_pos hr0
  have hzeroNum : 0 ≤ r ^ 3 + 122 * r ^ 2 - 61 * r := by
    have hfac : 0 ≤ r * (r ^ 2 + 122 * r - 61) := by
      apply mul_nonneg hr0.le
      nlinarith [sq_nonneg r, hr]
    nlinarith [hfac]
  have hotherNum : -r ^ 2 + 2 * r + 61 ≤ 0 := by
    have hnon : 0 ≤ (r - 9) * (r + 7) :=
      mul_nonneg (by linarith) (by linarith)
    nlinarith [hnon]
  have hzero : 0 ≤ symZeroSixtyTwo r := div_nonneg hzeroNum hD.le
  have hother : symOtherSixtyTwo r ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg hotherNum hD.le
  have h0abs : |menuCoeff (Finset.univ : Finset (Fin 62)) 2
      (SixtyTwoQOfTwo r) 0| = symZeroSixtyTwo r := by
    rw [menuCoeff_SixtyTwoQOfTwo_apply hr0 0]
    simp [abs_of_nonneg hzero]
  have hotherAbs : ∀ a ∈ (Finset.univ.erase (0 : Fin 62)),
      |menuCoeff (Finset.univ : Finset (Fin 62)) 2 (SixtyTwoQOfTwo r) a| =
        -symOtherSixtyTwo r := by
    intro a ha
    have ha0 : a ≠ 0 := (Finset.mem_erase.mp ha).1
    rw [menuCoeff_SixtyTwoQOfTwo_apply hr0 a]
    simp [ha0, abs_of_nonpos hother]
  have hsplit : (∑ a : Fin 62, |menuCoeff (Finset.univ : Finset (Fin 62)) 2
      (SixtyTwoQOfTwo r) a|) =
      |menuCoeff (Finset.univ : Finset (Fin 62)) 2 (SixtyTwoQOfTwo r) 0| +
        ∑ a ∈ (Finset.univ.erase (0 : Fin 62)),
          |menuCoeff (Finset.univ : Finset (Fin 62)) 2 (SixtyTwoQOfTwo r) a| := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin 62))]
  rw [hsplit, h0abs, Finset.sum_congr rfl hotherAbs, Finset.sum_const]
  simp only [nsmul_eq_mul]
  have hcard : ((Finset.univ.erase (0 : Fin 62)).card : ℝ) = 61 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _)]
    norm_num
  rw [hcard]
  unfold symValueSixtyTwo symZeroSixtyTwo symOtherSixtyTwo
  field_simp [hD.ne']
  ring

/-- Every point in the symmetric sign regime lower-bounds every sharp
constant with budget at least 62. -/
theorem SixtyTwoQOfTwo_le_sharpMenuConstant {K : ℕ} (hK : 62 ≤ K)
    {r : ℝ} (hr : 9 ≤ r) :
    symValueSixtyTwo r ≤ sharpMenuConstant K 2 := by
  apply le_sharpMenuConstant_of_lowerBound (by norm_num : (1 : ℝ) ≤ 2)
  intro d hd
  have h62 : MenuMeanBound (Fin 62) 62 2 d :=
    SafeAgents.Rough.MenuNormalize.menuMeanBound_of_embedding (Fin.castLEEmb hK)
      (SafeAgents.Rough.MenuNormalize.menuMeanBound_mono_budget hK (hd (Fin K)))
  have hle := SafeAgents.Rough.Cap3.Bridge.coeffSum_le_of_menuMeanBound
    (t := (Finset.univ : Finset (Fin 62))) (by exact ⟨0, by simp⟩) (by simp)
    (q := SixtyTwoQOfTwo r) (fun a _ => SixtyTwoQOfTwo_pos (by linarith) a) h62
  rwa [coeffSum_SixtyTwoQOfTwo_of_nine_le hr] at hle

/-- The rational symmetric ratio `61 / scalarCenterSixtyTwo`. -/
noncomputable def witnessRSixtyTwo : ℝ := (305000000000000000000000000000000000000000000000000000000000000000 / 9815992403566897037418442031118057049207913928429185452245656499)

/-- Exact absolute-coefficient-sum value at `witnessRSixtyTwo`. -/
noncomputable def witnessValueSixtyTwo : ℝ := (50142052388654473149302397876053805784784828387662207797214799640187996067666730782473180523665431109142978313105313350964045807506802129909130818822302471685025603732308932907288162829114780501 / 24021964204434768494605232117064989398916844265875127416730696724510962298971785609123755669861597643039912238502882126920944822483197870090869181177697528314974396267691067092711837170885219499)

lemma witnessRSixtyTwo_eq_61_div_scalarCenterSixtyTwo :
    witnessRSixtyTwo = 61 / scalarCenterSixtyTwo := by
  norm_num [witnessRSixtyTwo, scalarCenterSixtyTwo]

lemma witnessRSixtyTwo_nine_le : 9 ≤ witnessRSixtyTwo := by
  norm_num [witnessRSixtyTwo]

lemma symValueSixtyTwo_witnessRSixtyTwo :
    symValueSixtyTwo witnessRSixtyTwo = witnessValueSixtyTwo := by
  norm_num [symValueSixtyTwo, symDenSixtyTwo, witnessRSixtyTwo,
    witnessValueSixtyTwo]

lemma coeffSum_witnessRSixtyTwo :
    (∑ a : Fin 62, |menuCoeff (Finset.univ : Finset (Fin 62)) 2
      (SixtyTwoQOfTwo witnessRSixtyTwo) a|) = witnessValueSixtyTwo := by
  rw [coeffSum_SixtyTwoQOfTwo_of_nine_le witnessRSixtyTwo_nine_le]
  exact symValueSixtyTwo_witnessRSixtyTwo

theorem witnessValueSixtyTwo_le_sharpMenuConstant {K : ℕ} (hK : 62 ≤ K) :
    witnessValueSixtyTwo ≤ sharpMenuConstant K 2 := by
  have h := SixtyTwoQOfTwo_le_sharpMenuConstant hK
    (r := witnessRSixtyTwo) witnessRSixtyTwo_nine_le
  rwa [symValueSixtyTwo_witnessRSixtyTwo] at h

/-- Rational bracket for the sixty-two-entry sharp constant. -/
theorem sharpMenuConstant_sixtytwo_two_bracket :
    witnessValueSixtyTwo ≤ sharpMenuConstant 62 2 ∧
      sharpMenuConstant 62 2 ≤ SixtyTwoCap :=
  ⟨witnessValueSixtyTwo_le_sharpMenuConstant (by norm_num),
    sharpMenuConstant_sixtytwo_two_le_sixtytwoCap⟩

lemma sixtytwo_two_bracket_width_lt_1e50 :
    0 < SixtyTwoCap - witnessValueSixtyTwo ∧
      SixtyTwoCap - witnessValueSixtyTwo < 1 / 10 ^ 50 := by
  constructor <;> norm_num [SixtyTwoCap, witnessValueSixtyTwo]

end SafeAgents.Rough.Cap4.SixtyTwoTwoMergeM1
