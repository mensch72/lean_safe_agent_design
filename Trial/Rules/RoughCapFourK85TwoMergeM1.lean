import Trial.Rules.RoughCapFourTenTwoMerge

/-!
# Eighty-five-entry exponent-two cap by merging negative coefficients

For at most eighty-five entries there are at most eighty-four negative
coefficients.  Cauchy--Schwarz and the general normalized merge reduce the
absolute coefficient sum to `168 / (84 + X²) - 1 / (1 + X)`.  The exact
square-plus-nonnegative-linear certificate below bounds this scalar envelope.
A rational symmetric witness gives a bracket of width below `10⁻⁶²`.

All constants are exact rational numbers; the certificate itself needs no
numerical approximation.  The maximizing critical point is the positive root
near `2.243049157762749570854651198120792961781910749697273691153840086794541276255869260874204934049362381` of `X⁴ - 336X³ - 504X² - 336X + 7056 = 0`.
`scalarCenterEightyFive` is the least multiple of `10⁻⁶⁵` above that root,
and `EightyFivePosCap` is the least multiple of `10⁻⁶³` above the envelope value at
that center, chosen large enough that both residual coefficients in the
certificate are positive.  The matching symmetric witness is taken at
`r = 84 / scalarCenterEightyFive` and lies in the sign regime `r ≥ 11`.
-/

namespace SafeAgents.Rough.Cap4.EightyFiveTwoMergeM1

open scoped Real
open Finset Set
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.FiniteMenuCap
open SafeAgents.Rough.Cap3.SharpBudget
open SafeAgents.Rough.Cap3.Bridge

variable {A : Type} [DecidableEq A]

/-! ## Exponent-two upper bound for `K = 85` -/

/-- Positive scalar cap for the eighty-five-entry envelope. -/
noncomputable def EightyFivePosCap : ℝ := (63145027485443006162925584668102650910948858847086099827603599 / 40000000000000000000000000000000000000000000000000000000000000)

/-- Absolute-coefficient cap for eighty-five entries at exponent two. -/
noncomputable def EightyFiveCap : ℝ := (43145027485443006162925584668102650910948858847086099827603599 / 20000000000000000000000000000000000000000000000000000000000000)

/-- Center of the square in the exact scalar certificate. -/
noncomputable def scalarCenterEightyFive : ℝ := (5607622894406873927136627995301982404454776874243184227884600217 / 2500000000000000000000000000000000000000000000000000000000000000)

/-- Linear factor multiplying the square in the scalar certificate. -/
noncomputable def scalarSquareLinearEightyFive : ℝ := (483024786152125276107214093209135521719924985105502387843290902688206310103264805878108207922882852265424874210414779265380983 / 50000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)

/-- Remaining nonnegative linear coefficient in the scalar certificate. -/
noncomputable def scalarLinearCoeffEightyFive : ℝ := (8045879342761173799515232361843673449429272351422593737060117456501066211354934466173449031062816551909635184828554777448419933 / 250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)

/-- Remaining positive constant in the scalar certificate. -/
noncomputable def scalarConstantEightyFive : ℝ := (5350551697064106140801933008955625746717737901910891214578833815900437722799243861589409709900903762767157052185106883977225278741298201864536051374772397093464561553281620098248076653691513 / 312500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)

/-- Exact square-plus-nonnegative-linear certificate for the `n = 84` scalar
envelope.  Every coefficient on the right is nonnegative on `X ≥ 0`. -/
lemma normalized_eightyFive_le_eightyFivePosCap {X : ℝ} (hX : 0 ≤ X) :
    168 / (84 + X ^ 2) - 1 / (1 + X) ≤ EightyFivePosCap := by
  have hXden : 0 < 1 + X := by linarith
  have hXsqden : 0 < 84 + X ^ 2 := by positivity
  have hden : 0 < (84 + X ^ 2) * (1 + X) := mul_pos hXsqden hXden
  have hg : 168 / (84 + X ^ 2) - 1 / (1 + X) =
      (-X ^ 2 + 168 * X + 84) / ((84 + X ^ 2) * (1 + X)) := by
    field_simp [hXden.ne', hXsqden.ne']
    ring
  rw [hg, div_le_iff₀ hden]
  have hfac : 0 ≤ EightyFivePosCap * X + scalarSquareLinearEightyFive := by
    have hmul : 0 ≤ EightyFivePosCap * X :=
      mul_nonneg (by norm_num [EightyFivePosCap]) hX
    have hq : 0 ≤ scalarSquareLinearEightyFive := by
      norm_num [scalarSquareLinearEightyFive]
    linarith
  have hprod : 0 ≤ (EightyFivePosCap * X + scalarSquareLinearEightyFive) *
      (X - scalarCenterEightyFive) ^ 2 := mul_nonneg hfac (sq_nonneg _)
  have hlin : 0 ≤ scalarLinearCoeffEightyFive * X :=
    mul_nonneg (by norm_num [scalarLinearCoeffEightyFive]) hX
  have hconst : 0 ≤ scalarConstantEightyFive := by
    norm_num [scalarConstantEightyFive]
  have hid : EightyFivePosCap * ((84 + X ^ 2) * (1 + X)) -
      (-X ^ 2 + 168 * X + 84) =
      (EightyFivePosCap * X + scalarSquareLinearEightyFive) *
          (X - scalarCenterEightyFive) ^ 2 +
        scalarLinearCoeffEightyFive * X + scalarConstantEightyFive := by
    simp only [EightyFivePosCap, scalarSquareLinearEightyFive, scalarCenterEightyFive,
      scalarLinearCoeffEightyFive, scalarConstantEightyFive]
    ring_nf
  have hP : 0 ≤ EightyFivePosCap * ((84 + X ^ 2) * (1 + X)) -
      (-X ^ 2 + 168 * X + 84) := by
    rw [hid]
    exact add_nonneg (add_nonneg hprod hlin) hconst
  linarith

/-- Cauchy reduction for the eighty-five-entry scalar envelope. -/
lemma normalized_eightyFive_le_eightyFivePosCap_of_sq_sum_le {X Y : ℝ}
    (hX : 0 ≤ X) (hXY : X ^ 2 ≤ 84 * Y) :
    2 / (1 + Y) - 1 / (1 + X) ≤ EightyFivePosCap := by
  have hY : 0 ≤ Y := by nlinarith [sq_nonneg X]
  have hYden : 0 < 1 + Y := by linarith
  have hXsqden : 0 < 84 + X ^ 2 := by positivity
  have hcompare : 2 / (1 + Y) ≤ 168 / (84 + X ^ 2) := by
    apply (div_le_div_iff₀ hYden hXsqden).2
    nlinarith
  exact (sub_le_sub_right hcompare (1 / (1 + X))).trans
    (normalized_eightyFive_le_eightyFivePosCap hX)

/-- Eighty-four-entry exponent-two absolute-coefficient cap. -/
lemma sum_abs_menuCoeff_two_le_EightyFiveCap {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 85) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) :
    (∑ a ∈ t, |SafeAgents.Rough.menuCoeff t 2 q a|) ≤ EightyFiveCap := by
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
    (A := A) (t := t) 85 (by norm_num) ht hcard hp hpsum
    (c := EightyFivePosCap)
    (fun hX hXY => normalized_eightyFive_le_eightyFivePosCap_of_sq_sum_le hX hXY)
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
        2 * EightyFivePosCap - 1 := hbound
    _ = EightyFiveCap := by norm_num [EightyFivePosCap, EightyFiveCap]

/-- The eighty-five-entry cap packaged as a finite menu-mean bound. -/
lemma menuMeanBound_fin_eightyFive_two_EightyFiveCap :
    MenuMeanBound (Fin 85) 85 2 EightyFiveCap := by
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_two_le_EightyFiveCap ht hcard hq

/-- The eighty-five-entry cap uniformly over all action types. -/
lemma universalMenuBound_eightyFive_two_EightyFiveCap :
    UniversalMenuBound 85 2 EightyFiveCap := by
  classical
  intro Ar
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_two_le_EightyFiveCap ht hcard hq

/-- Upper bound for the sharp eighty-five-entry exponent-two constant. -/
lemma sharpMenuConstant_eightyFive_two_le_EightyFiveCap :
    sharpMenuConstant 85 2 ≤ EightyFiveCap :=
  sharpMenuConstant_le_of_bound (by norm_num) universalMenuBound_eightyFive_two_EightyFiveCap


/-! ## A matching symmetric eighty-five-entry witness -/

/-- The symmetric eighty-five-entry menu `(1, r, ..., r)`. -/
noncomputable def EightyFiveQOfTwo (r : ℝ) : Fin 85 → ℝ :=
  fun i => if i = 0 then 1 else r

lemma EightyFiveQOfTwo_pos {r : ℝ} (hr : 0 < r) : ∀ i, 0 < EightyFiveQOfTwo r i := by
  intro i
  by_cases h : i = 0
  · simp [EightyFiveQOfTwo, h]
  · simp [EightyFiveQOfTwo, h, hr]

lemma sum_univ_EightyFive_rpow_neg_two (r : ℝ) :
    (∑ b : Fin 85, (EightyFiveQOfTwo r b) ^ (-2 : ℝ)) =
      1 + 84 * r ^ (-2 : ℝ) := by
  rw [Fin.sum_univ_succ]
  simp [EightyFiveQOfTwo, Finset.sum_const, nsmul_eq_mul]

lemma sum_univ_EightyFive_rpow_neg_one (r : ℝ) :
    (∑ b : Fin 85, (EightyFiveQOfTwo r b) ^ (-1 : ℝ)) =
      1 + 84 * r ^ (-1 : ℝ) := by
  rw [Fin.sum_univ_succ]
  simp [EightyFiveQOfTwo, Finset.sum_const, nsmul_eq_mul]

noncomputable def symDenEightyFive (r : ℝ) : ℝ := (r ^ 2 + 84) * (r + 84)
noncomputable def symZeroEightyFive (r : ℝ) : ℝ :=
  (r ^ 3 + 168 * r ^ 2 - 84 * r) / symDenEightyFive r
noncomputable def symOtherEightyFive (r : ℝ) : ℝ :=
  (-r ^ 2 + 2 * r + 84) / symDenEightyFive r
noncomputable def symValueEightyFive (r : ℝ) : ℝ :=
  (r ^ 3 + 252 * r ^ 2 - 252 * r - 7056) / symDenEightyFive r

lemma symDenEightyFive_pos {r : ℝ} (hr : 0 < r) : 0 < symDenEightyFive r := by
  unfold symDenEightyFive
  positivity

lemma menuCoeff_EightyFiveQOfTwo_zero {r : ℝ} (hr : 0 < r) :
    menuCoeff (Finset.univ : Finset (Fin 85)) 2 (EightyFiveQOfTwo r) 0 =
      symZeroEightyFive r := by
  unfold menuCoeff menuDenWeight menuNumWeight symZeroEightyFive symDenEightyFive
  have h12 : (1 - 2 : ℝ) = -1 := by norm_num
  have h21 : (2 - 1 : ℝ) = 1 := by norm_num
  simp only [h21, h12]
  rw [sum_univ_EightyFive_rpow_neg_two, sum_univ_EightyFive_rpow_neg_one]
  simp [EightyFiveQOfTwo]
  rw [Real.rpow_neg_one]
  field_simp [hr.ne']
  ring

lemma menuCoeff_EightyFiveQOfTwo_succ {r : ℝ} (hr : 0 < r) (j : Fin 84) :
    menuCoeff (Finset.univ : Finset (Fin 85)) 2 (EightyFiveQOfTwo r) j.succ =
      symOtherEightyFive r := by
  unfold menuCoeff menuDenWeight menuNumWeight symOtherEightyFive symDenEightyFive
  have h12 : (1 - 2 : ℝ) = -1 := by norm_num
  have h21 : (2 - 1 : ℝ) = 1 := by norm_num
  simp only [h21, h12]
  rw [sum_univ_EightyFive_rpow_neg_two, sum_univ_EightyFive_rpow_neg_one]
  simp [EightyFiveQOfTwo, Fin.succ_ne_zero]
  rw [Real.rpow_neg_one]
  field_simp [hr.ne']
  ring

/-- In the one-positive/eighty-three-negative sign regime, the absolute sum is
`symValueEightyFive`. -/
lemma coeffSum_EightyFiveQOfTwo_of_eleven_le {r : ℝ} (hr : 11 ≤ r) :
    (∑ a : Fin 85, |menuCoeff (Finset.univ : Finset (Fin 85)) 2
      (EightyFiveQOfTwo r) a|) = symValueEightyFive r := by
  have hr0 : 0 < r := by linarith
  have hD := symDenEightyFive_pos hr0
  have hzeroNum : 0 ≤ r ^ 3 + 168 * r ^ 2 - 84 * r := by
    have hfac : 0 ≤ r * (r ^ 2 + 168 * r - 84) := by
      apply mul_nonneg hr0.le
      nlinarith [sq_nonneg r, hr]
    nlinarith [hfac]
  have hotherNum : -r ^ 2 + 2 * r + 84 ≤ 0 := by
    have hnon : 0 ≤ (r - 11) * (r + 9) :=
      mul_nonneg (by linarith) (by linarith)
    nlinarith [hnon]
  have hzero : 0 ≤ symZeroEightyFive r := div_nonneg hzeroNum hD.le
  have hother : symOtherEightyFive r ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg hotherNum hD.le
  rw [Fin.sum_univ_succ]
  have h0 : |menuCoeff (Finset.univ : Finset (Fin 85)) 2
      (EightyFiveQOfTwo r) 0| = symZeroEightyFive r := by
    rw [menuCoeff_EightyFiveQOfTwo_zero hr0]
    exact abs_of_nonneg hzero
  have hsucc : ∀ j : Fin 84,
      |menuCoeff (Finset.univ : Finset (Fin 85)) 2 (EightyFiveQOfTwo r) j.succ| =
        -symOtherEightyFive r := by
    intro j
    rw [menuCoeff_EightyFiveQOfTwo_succ hr0 j]
    exact abs_of_nonpos hother
  rw [h0, Finset.sum_congr rfl (fun j _ => hsucc j)]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  unfold symValueEightyFive symZeroEightyFive symOtherEightyFive
  field_simp [hD.ne']
  ring

/-- Every point in the symmetric sign regime lower-bounds every sharp
constant with budget at least 85. -/
theorem EightyFiveQOfTwo_le_sharpMenuConstant {K : ℕ} (hK : 85 ≤ K)
    {r : ℝ} (hr : 11 ≤ r) :
    symValueEightyFive r ≤ sharpMenuConstant K 2 := by
  apply le_sharpMenuConstant_of_lowerBound (by norm_num : (1 : ℝ) ≤ 2)
  intro d hd
  have h85 : MenuMeanBound (Fin 85) 85 2 d :=
    SafeAgents.Rough.MenuNormalize.menuMeanBound_of_embedding (Fin.castLEEmb hK)
      (SafeAgents.Rough.MenuNormalize.menuMeanBound_mono_budget hK (hd (Fin K)))
  have hle := SafeAgents.Rough.Cap3.Bridge.coeffSum_le_of_menuMeanBound
    (t := (Finset.univ : Finset (Fin 85))) (by exact ⟨0, by simp⟩) (by simp)
    (q := EightyFiveQOfTwo r) (fun a _ => EightyFiveQOfTwo_pos (by linarith) a) h85
  rwa [coeffSum_EightyFiveQOfTwo_of_eleven_le hr] at hle

/-- The rational symmetric ratio `84 / scalarCenterEightyFive`. -/
noncomputable def witnessREightyFive : ℝ := (210000000000000000000000000000000000000000000000000000000000000000 / 5607622894406873927136627995301982404454776874243184227884600217)

/-- Exact absolute-coefficient-sum value at `witnessREightyFive`. -/
noncomputable def witnessValueEightyFive : ℝ := (9732331161174880158864071133756470638138504609340589833444326024326432031304786768487179708943916511973467429540593590247773322154489680635125682446206486659138643584494864860070608266201581687 / 4511449744450174456454189494290607291133509195330063290878644043318860010530630115168320782815067357308803608030742049442644442400510319364874317553793513340861356415505135139929391733798418313)

lemma witnessREightyFive_eq_84_div_scalarCenterEightyFive :
    witnessREightyFive = 84 / scalarCenterEightyFive := by
  norm_num [witnessREightyFive, scalarCenterEightyFive]

lemma witnessREightyFive_eleven_le : 11 ≤ witnessREightyFive := by
  norm_num [witnessREightyFive]

lemma symValueEightyFive_witnessREightyFive :
    symValueEightyFive witnessREightyFive = witnessValueEightyFive := by
  norm_num [symValueEightyFive, symDenEightyFive, witnessREightyFive,
    witnessValueEightyFive]

lemma coeffSum_witnessREightyFive :
    (∑ a : Fin 85, |menuCoeff (Finset.univ : Finset (Fin 85)) 2
      (EightyFiveQOfTwo witnessREightyFive) a|) = witnessValueEightyFive := by
  rw [coeffSum_EightyFiveQOfTwo_of_eleven_le witnessREightyFive_eleven_le]
  exact symValueEightyFive_witnessREightyFive

theorem witnessValueEightyFive_le_sharpMenuConstant {K : ℕ} (hK : 85 ≤ K) :
    witnessValueEightyFive ≤ sharpMenuConstant K 2 := by
  have h := EightyFiveQOfTwo_le_sharpMenuConstant hK
    (r := witnessREightyFive) witnessREightyFive_eleven_le
  rwa [symValueEightyFive_witnessREightyFive] at h

/-- Rational bracket for the eighty-five-entry sharp constant. -/
theorem sharpMenuConstant_eightyFive_two_bracket :
    witnessValueEightyFive ≤ sharpMenuConstant 85 2 ∧
      sharpMenuConstant 85 2 ≤ EightyFiveCap :=
  ⟨witnessValueEightyFive_le_sharpMenuConstant (by norm_num),
    sharpMenuConstant_eightyFive_two_le_EightyFiveCap⟩

lemma eightyFive_two_bracket_width_lt_1e62 :
    0 < EightyFiveCap - witnessValueEightyFive ∧
      EightyFiveCap - witnessValueEightyFive < 1 / 10 ^ 62 := by
  constructor <;> norm_num [EightyFiveCap, witnessValueEightyFive]

end SafeAgents.Rough.Cap4.EightyFiveTwoMergeM1
