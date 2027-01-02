import Trial.Rules.RoughCapFourTenTwoMerge

/-!
# Seventy-eight-entry exponent-two cap by merging negative coefficients

For at most seventy-eight entries there are at most seventy-seven negative
coefficients.  Cauchy--Schwarz and the general normalized merge reduce the
absolute coefficient sum to `154 / (77 + X²) - 1 / (1 + X)`.  The exact
square-plus-nonnegative-linear certificate below bounds this scalar envelope.
A rational symmetric witness gives a bracket of width below `10⁻⁶⁰`.

All constants are exact rational numbers; the certificate itself needs no
numerical approximation.  The maximizing critical point is the positive root
near `2.16395` of `X⁴ - 308X³ - 462X² - 308X + 5929 = 0`;
`scalarCenterSeventyEight` is the least multiple of `8·10⁻⁶²` above that root,
and `SeventyEightPosCap` is rounded upward at `10⁻⁶²` (with three extra grid
units) so that both residual coefficients in the certificate are nonnegative.
-/

namespace SafeAgents.Rough.Cap4.SeventyEightTwoMergeM1

open scoped Real
open Finset Set
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.FiniteMenuCap
open SafeAgents.Rough.Cap3.SharpBudget
open SafeAgents.Rough.Cap3.Bridge

variable {A : Type} [DecidableEq A]

/-! ## Exponent-two upper bound for `K = 78` -/

/-- Positive scalar cap for the seventy-eight-entry envelope. -/
noncomputable def SeventyEightPosCap : ℝ := (15692839930160842833671575528873554905701864089207550817272057 / 10000000000000000000000000000000000000000000000000000000000000)

/-- Absolute-coefficient cap for seventy-eight entries at exponent two. -/
noncomputable def SeventyEightCap : ℝ := (10692839930160842833671575528873554905701864089207550817272057 / 5000000000000000000000000000000000000000000000000000000000000)

/-- Center of the square in the exact scalar certificate. -/
noncomputable def scalarCenterSeventyEight : ℝ := (27049456284974339457759487413082245539845936922701133078054399 / 12500000000000000000000000000000000000000000000000000000000000)

/-- Linear factor multiplying the square in the scalar certificate. -/
noncomputable def scalarSquareLinearSeventyEight : ℝ := (585063037241490752176700660468822650852646880668927171716112544254505368859355587006273481027644463725132728444710228628743 / 62500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)

/-- Remaining nonnegative linear coefficient in the scalar certificate. -/
noncomputable def scalarLinearCoeffSeventyEight : ℝ := (5388056190331010731839951772414884140119297696266340836673129197072465702960740390163025723111852260394580792271764386971371 / 1562500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)

/-- Remaining positive constant in the scalar certificate. -/
noncomputable def scalarConstantSeventyEight : ℝ := (4194366248091253779162482649250403762186588075417483281418904849322622327981750991794862752599318044816821772399591717322861067343056700589531968947114228331288978831041947334402129657 / 9765625000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)

/-- Exact square-plus-nonnegative-linear certificate for the `n = 77` scalar
envelope.  Every coefficient on the right is nonnegative on `X ≥ 0`. -/
lemma normalized_seventyEight_le_seventyEightPosCap {X : ℝ} (hX : 0 ≤ X) :
    154 / (77 + X ^ 2) - 1 / (1 + X) ≤ SeventyEightPosCap := by
  have hXden : 0 < 1 + X := by linarith
  have hXsqden : 0 < 77 + X ^ 2 := by positivity
  have hden : 0 < (77 + X ^ 2) * (1 + X) := mul_pos hXsqden hXden
  have hg : 154 / (77 + X ^ 2) - 1 / (1 + X) =
      (-X ^ 2 + 154 * X + 77) / ((77 + X ^ 2) * (1 + X)) := by
    field_simp [hXden.ne', hXsqden.ne']
    ring
  rw [hg, div_le_iff₀ hden]
  have hfac : 0 ≤ SeventyEightPosCap * X + scalarSquareLinearSeventyEight := by
    have hmul : 0 ≤ SeventyEightPosCap * X :=
      mul_nonneg (by norm_num [SeventyEightPosCap]) hX
    have hq : 0 ≤ scalarSquareLinearSeventyEight := by
      norm_num [scalarSquareLinearSeventyEight]
    linarith
  have hprod : 0 ≤ (SeventyEightPosCap * X + scalarSquareLinearSeventyEight) *
      (X - scalarCenterSeventyEight) ^ 2 := mul_nonneg hfac (sq_nonneg _)
  have hlin : 0 ≤ scalarLinearCoeffSeventyEight * X :=
    mul_nonneg (by norm_num [scalarLinearCoeffSeventyEight]) hX
  have hconst : 0 ≤ scalarConstantSeventyEight := by
    norm_num [scalarConstantSeventyEight]
  have hid : SeventyEightPosCap * ((77 + X ^ 2) * (1 + X)) -
      (-X ^ 2 + 154 * X + 77) =
      (SeventyEightPosCap * X + scalarSquareLinearSeventyEight) *
          (X - scalarCenterSeventyEight) ^ 2 +
        scalarLinearCoeffSeventyEight * X + scalarConstantSeventyEight := by
    simp only [SeventyEightPosCap, scalarSquareLinearSeventyEight, scalarCenterSeventyEight,
      scalarLinearCoeffSeventyEight, scalarConstantSeventyEight]
    ring_nf
  have hP : 0 ≤ SeventyEightPosCap * ((77 + X ^ 2) * (1 + X)) -
      (-X ^ 2 + 154 * X + 77) := by
    rw [hid]
    exact add_nonneg (add_nonneg hprod hlin) hconst
  linarith

/-- Cauchy reduction for the seventy-eight-entry scalar envelope. -/
lemma normalized_seventyEight_le_seventyEightPosCap_of_sq_sum_le {X Y : ℝ}
    (hX : 0 ≤ X) (hXY : X ^ 2 ≤ 77 * Y) :
    2 / (1 + Y) - 1 / (1 + X) ≤ SeventyEightPosCap := by
  have hY : 0 ≤ Y := by nlinarith [sq_nonneg X]
  have hYden : 0 < 1 + Y := by linarith
  have hXsqden : 0 < 77 + X ^ 2 := by positivity
  have hcompare : 2 / (1 + Y) ≤ 154 / (77 + X ^ 2) := by
    apply (div_le_div_iff₀ hYden hXsqden).2
    nlinarith
  exact (sub_le_sub_right hcompare (1 / (1 + X))).trans
    (normalized_seventyEight_le_seventyEightPosCap hX)

/-- Seventy-eight-entry exponent-two absolute-coefficient cap. -/
lemma sum_abs_menuCoeff_two_le_seventyEightCap {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 78) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) :
    (∑ a ∈ t, |SafeAgents.Rough.menuCoeff t 2 q a|) ≤ SeventyEightCap := by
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
    (A := A) (t := t) 78 (by norm_num) ht hcard hp hpsum
    (c := SeventyEightPosCap)
    (fun hX hXY => normalized_seventyEight_le_seventyEightPosCap_of_sq_sum_le hX hXY)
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
        2 * SeventyEightPosCap - 1 := hbound
    _ = SeventyEightCap := by norm_num [SeventyEightPosCap, SeventyEightCap]

/-- The seventy-eight-entry cap packaged as a finite menu-mean bound. -/
lemma menuMeanBound_fin_seventyEight_two_seventyEightCap :
    MenuMeanBound (Fin 78) 78 2 SeventyEightCap := by
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_two_le_seventyEightCap ht hcard hq

/-- The seventy-eight-entry cap uniformly over all action types. -/
lemma universalMenuBound_seventyEight_two_seventyEightCap :
    UniversalMenuBound 78 2 SeventyEightCap := by
  classical
  intro Ar
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_two_le_seventyEightCap ht hcard hq

/-- Upper bound for the sharp seventy-eight-entry exponent-two constant. -/
lemma sharpMenuConstant_seventyEight_two_le_seventyEightCap :
    sharpMenuConstant 78 2 ≤ SeventyEightCap :=
  sharpMenuConstant_le_of_bound (by norm_num) universalMenuBound_seventyEight_two_seventyEightCap


/-! ## A matching symmetric seventy-eight-entry witness -/

/-- The symmetric seventy-eight-entry menu `(1, r, ..., r)`. -/
noncomputable def SeventyEightQOfTwo (r : ℝ) : Fin 78 → ℝ :=
  fun i => if i = 0 then 1 else r

lemma SeventyEightQOfTwo_pos {r : ℝ} (hr : 0 < r) : ∀ i, 0 < SeventyEightQOfTwo r i := by
  intro i
  by_cases h : i = 0
  · simp [SeventyEightQOfTwo, h]
  · simp [SeventyEightQOfTwo, h, hr]

lemma sum_univ_seventyEight_rpow_neg_two (r : ℝ) :
    (∑ b : Fin 78, (SeventyEightQOfTwo r b) ^ (-2 : ℝ)) =
      1 + 77 * r ^ (-2 : ℝ) := by
  rw [Fin.sum_univ_succ]
  simp [SeventyEightQOfTwo, Finset.sum_const, nsmul_eq_mul]

lemma sum_univ_seventyEight_rpow_neg_one (r : ℝ) :
    (∑ b : Fin 78, (SeventyEightQOfTwo r b) ^ (-1 : ℝ)) =
      1 + 77 * r ^ (-1 : ℝ) := by
  rw [Fin.sum_univ_succ]
  simp [SeventyEightQOfTwo, Finset.sum_const, nsmul_eq_mul]

noncomputable def symDenSeventyEight (r : ℝ) : ℝ := (r ^ 2 + 77) * (r + 77)
noncomputable def symZeroSeventyEight (r : ℝ) : ℝ :=
  (r ^ 3 + 154 * r ^ 2 - 77 * r) / symDenSeventyEight r
noncomputable def symOtherSeventyEight (r : ℝ) : ℝ :=
  (-r ^ 2 + 2 * r + 77) / symDenSeventyEight r
noncomputable def symValueSeventyEight (r : ℝ) : ℝ :=
  (r ^ 3 + 231 * r ^ 2 - 231 * r - 5929) / symDenSeventyEight r

lemma symDenSeventyEight_pos {r : ℝ} (hr : 0 < r) : 0 < symDenSeventyEight r := by
  unfold symDenSeventyEight
  positivity

lemma menuCoeff_SeventyEightQOfTwo_zero {r : ℝ} (hr : 0 < r) :
    menuCoeff (Finset.univ : Finset (Fin 78)) 2 (SeventyEightQOfTwo r) 0 =
      symZeroSeventyEight r := by
  unfold menuCoeff menuDenWeight menuNumWeight symZeroSeventyEight symDenSeventyEight
  have h12 : (1 - 2 : ℝ) = -1 := by norm_num
  have h21 : (2 - 1 : ℝ) = 1 := by norm_num
  simp only [h21, h12]
  rw [sum_univ_seventyEight_rpow_neg_two, sum_univ_seventyEight_rpow_neg_one]
  simp [SeventyEightQOfTwo]
  rw [Real.rpow_neg_one]
  field_simp [hr.ne']
  ring

lemma menuCoeff_SeventyEightQOfTwo_succ {r : ℝ} (hr : 0 < r) (j : Fin 77) :
    menuCoeff (Finset.univ : Finset (Fin 78)) 2 (SeventyEightQOfTwo r) j.succ =
      symOtherSeventyEight r := by
  unfold menuCoeff menuDenWeight menuNumWeight symOtherSeventyEight symDenSeventyEight
  have h12 : (1 - 2 : ℝ) = -1 := by norm_num
  have h21 : (2 - 1 : ℝ) = 1 := by norm_num
  simp only [h21, h12]
  rw [sum_univ_seventyEight_rpow_neg_two, sum_univ_seventyEight_rpow_neg_one]
  simp [SeventyEightQOfTwo, Fin.succ_ne_zero]
  rw [Real.rpow_neg_one]
  field_simp [hr.ne']
  ring

/-- In the one-positive/seventy-seven-negative sign regime, the absolute sum is
`symValueSeventyEight`. -/
lemma coeffSum_SeventyEightQOfTwo_of_ten_le {r : ℝ} (hr : 10 ≤ r) :
    (∑ a : Fin 78, |menuCoeff (Finset.univ : Finset (Fin 78)) 2
      (SeventyEightQOfTwo r) a|) = symValueSeventyEight r := by
  have hr0 : 0 < r := by linarith
  have hD := symDenSeventyEight_pos hr0
  have hzeroNum : 0 ≤ r ^ 3 + 154 * r ^ 2 - 77 * r := by
    have hfac : 0 ≤ r * (r ^ 2 + 154 * r - 77) := by
      apply mul_nonneg hr0.le
      nlinarith [sq_nonneg r, hr]
    nlinarith [hfac]
  have hotherNum : -r ^ 2 + 2 * r + 77 ≤ 0 := by
    have hnon : 0 ≤ (r - 10) * (r + 8) :=
      mul_nonneg (by linarith) (by linarith)
    nlinarith [hnon]
  have hzero : 0 ≤ symZeroSeventyEight r := div_nonneg hzeroNum hD.le
  have hother : symOtherSeventyEight r ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg hotherNum hD.le
  rw [Fin.sum_univ_succ]
  have h0 : |menuCoeff (Finset.univ : Finset (Fin 78)) 2
      (SeventyEightQOfTwo r) 0| = symZeroSeventyEight r := by
    rw [menuCoeff_SeventyEightQOfTwo_zero hr0]
    exact abs_of_nonneg hzero
  have hsucc : ∀ j : Fin 77,
      |menuCoeff (Finset.univ : Finset (Fin 78)) 2 (SeventyEightQOfTwo r) j.succ| =
        -symOtherSeventyEight r := by
    intro j
    rw [menuCoeff_SeventyEightQOfTwo_succ hr0 j]
    exact abs_of_nonpos hother
  rw [h0, Finset.sum_congr rfl (fun j _ => hsucc j)]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  unfold symValueSeventyEight symZeroSeventyEight symOtherSeventyEight
  field_simp [hD.ne']
  ring

/-- Every point in the symmetric sign regime lower-bounds every sharp
constant with budget at least 78. -/
theorem SeventyEightQOfTwo_le_sharpMenuConstant {K : ℕ} (hK : 78 ≤ K)
    {r : ℝ} (hr : 10 ≤ r) :
    symValueSeventyEight r ≤ sharpMenuConstant K 2 := by
  apply le_sharpMenuConstant_of_lowerBound (by norm_num : (1 : ℝ) ≤ 2)
  intro d hd
  have h78 : MenuMeanBound (Fin 78) 78 2 d :=
    SafeAgents.Rough.MenuNormalize.menuMeanBound_of_embedding (Fin.castLEEmb hK)
      (SafeAgents.Rough.MenuNormalize.menuMeanBound_mono_budget hK (hd (Fin K)))
  have hle := SafeAgents.Rough.Cap3.Bridge.coeffSum_le_of_menuMeanBound
    (t := (Finset.univ : Finset (Fin 78))) (by exact ⟨0, by simp⟩) (by simp)
    (q := SeventyEightQOfTwo r) (fun a _ => SeventyEightQOfTwo_pos (by linarith) a) h78
  rwa [coeffSum_SeventyEightQOfTwo_of_ten_le hr] at hle

/-- The rational symmetric ratio `77 / scalarCenterSeventyEight`. -/
noncomputable def witnessRSeventyEight : ℝ := (962500000000000000000000000000000000000000000000000000000000000 / 27049456284974339457759487413082245539845936922701133078054399)

/-- Exact absolute-coefficient-sum value at `witnessRSeventyEight`. -/
noncomputable def witnessValueSeventyEight : ℝ := (1079477837950505696157456085229311577014331228570064456659056348431384743910671009273994172335123542156140593605324978539293832564348469191408800442598707969554941132862077894039659916801 / 504766668631065945402373437122476990770501188271598816263621030457747990235790642414291346089012278902099861595659441379426142435651530808591199557401292030445058867137922105960340083199)

lemma witnessRSeventyEight_eq_77_div_scalarCenterSeventyEight :
    witnessRSeventyEight = 77 / scalarCenterSeventyEight := by
  norm_num [witnessRSeventyEight, scalarCenterSeventyEight]

lemma witnessRSeventyEight_ten_le : 10 ≤ witnessRSeventyEight := by
  norm_num [witnessRSeventyEight]

lemma symValueSeventyEight_witnessRSeventyEight :
    symValueSeventyEight witnessRSeventyEight = witnessValueSeventyEight := by
  norm_num [symValueSeventyEight, symDenSeventyEight, witnessRSeventyEight,
    witnessValueSeventyEight]

lemma coeffSum_witnessRSeventyEight :
    (∑ a : Fin 78, |menuCoeff (Finset.univ : Finset (Fin 78)) 2
      (SeventyEightQOfTwo witnessRSeventyEight) a|) = witnessValueSeventyEight := by
  rw [coeffSum_SeventyEightQOfTwo_of_ten_le witnessRSeventyEight_ten_le]
  exact symValueSeventyEight_witnessRSeventyEight

theorem witnessValueSeventyEight_le_sharpMenuConstant {K : ℕ} (hK : 78 ≤ K) :
    witnessValueSeventyEight ≤ sharpMenuConstant K 2 := by
  have h := SeventyEightQOfTwo_le_sharpMenuConstant hK
    (r := witnessRSeventyEight) witnessRSeventyEight_ten_le
  rwa [symValueSeventyEight_witnessRSeventyEight] at h

/-- Rational bracket for the seventy-eight-entry sharp constant. -/
theorem sharpMenuConstant_seventyEight_two_bracket :
    witnessValueSeventyEight ≤ sharpMenuConstant 78 2 ∧
      sharpMenuConstant 78 2 ≤ SeventyEightCap :=
  ⟨witnessValueSeventyEight_le_sharpMenuConstant (by norm_num),
    sharpMenuConstant_seventyEight_two_le_seventyEightCap⟩

lemma seventyEight_two_bracket_width_lt_1e60 :
    0 < SeventyEightCap - witnessValueSeventyEight ∧
      SeventyEightCap - witnessValueSeventyEight < 1 / 10 ^ 60 := by
  constructor <;> norm_num [SeventyEightCap, witnessValueSeventyEight]

lemma seventyEight_two_bracket_width_lt_1e59 :
    0 < SeventyEightCap - witnessValueSeventyEight ∧
      SeventyEightCap - witnessValueSeventyEight < 1 / 10 ^ 59 := by
  rcases seventyEight_two_bracket_width_lt_1e60 with ⟨hpos, hlt⟩
  refine ⟨hpos, ?_⟩
  have hle : (1 : ℝ) / 10 ^ 60 ≤ 1 / 10 ^ 59 := by norm_num
  linarith

lemma seventyEight_two_bracket_width_lt_1e50 :
    0 < SeventyEightCap - witnessValueSeventyEight ∧
      SeventyEightCap - witnessValueSeventyEight < 1 / 10 ^ 50 := by
  rcases seventyEight_two_bracket_width_lt_1e59 with ⟨hpos, hlt⟩
  refine ⟨hpos, ?_⟩
  have hle : (1 : ℝ) / 10 ^ 59 ≤ 1 / 10 ^ 50 := by norm_num
  linarith

end SafeAgents.Rough.Cap4.SeventyEightTwoMergeM1
