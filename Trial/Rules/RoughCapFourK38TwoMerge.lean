import Trial.Rules.RoughCapFourK37TwoMerge

/-!
# Thirty-eight-entry exponent-two cap by merging negative coefficients

For at most thirty-eight entries there are at most thirty-seven negative
coefficients.  Cauchy--Schwarz and the general normalized merge reduce the
absolute coefficient sum to `74 / (37 + X²) - 1 / (1 + X)`.  The exact
square-plus-nonnegative-linear certificate below bounds this scalar envelope.
A rational symmetric witness gives a sharp-constant bracket of width below
`10⁻⁴⁹`.

The maximizing critical point satisfies
`X⁴ - 148X³ - 222X² - 148X + 1369 = 0`.  The rational center used below is a
49-digit truncation of its relevant positive root; all subsequent constants
are exact rational numbers, and the certificate itself needs no numerical
approximation.
-/

namespace SafeAgents.Rough.Cap4.ThirtyEightTwoMergeM7

open scoped Real
open Finset Set
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.FiniteMenuCap
open SafeAgents.Rough.Cap3.SharpBudget
open SafeAgents.Rough.Cap3.Bridge

variable {A : Type} [DecidableEq A]

/-! ## Exponent-two upper bound for `K = 38` -/

/-- Positive scalar cap for the thirty-eight-entry envelope. -/
noncomputable def ThirtyEightPosCap : ℝ := (7429959358053943889710904276568526440911129065277 / 5000000000000000000000000000000000000000000000000)

/-- Absolute-coefficient cap for thirty-eight entries at exponent two. -/
noncomputable def ThirtyEightCap : ℝ := (4929959358053943889710904276568526440911129065277 / 2500000000000000000000000000000000000000000000000)

/-- Center of the square in the exact scalar certificate. -/
noncomputable def scalarCenterThirtyEight : ℝ := (7908830965722224538470916051997476377344982015681 / 5000000000000000000000000000000000000000000000000)

/-- Linear factor multiplying the square in the scalar certificate. -/
noncomputable def scalarSquareLinearThirtyEight : ℝ := (89837191040169512267823578664318250003094265912894709432765527968602157009648364708553804886608637 / 12500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)

/-- Remaining nonnegative linear coefficient in the scalar certificate. -/
noncomputable def scalarLinearCoeffThirtyEight : ℝ := (23019735752165834717338158210044920696235198075874434422356722930383645722245291677152709332110391 / 125000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)

/-- Remaining positive constant in the scalar certificate. -/
noncomputable def scalarConstantThirtyEight : ℝ := (754256338427240238504532543826272147999051797263847864431096697420306936019317471441414945698023610592046961168355085736663527220341617018404986243 / 312500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)

/-- Exact square-plus-nonnegative-linear certificate for the `n = 37` scalar
envelope.  Every coefficient on the right is nonnegative on `X ≥ 0`. -/
lemma normalized_thirtyeight_le_thirtyEightPosCap {X : ℝ} (hX : 0 ≤ X) :
    74 / (37 + X ^ 2) - 1 / (1 + X) ≤ ThirtyEightPosCap := by
  have hXden : 0 < 1 + X := by linarith
  have hXsqden : 0 < 37 + X ^ 2 := by positivity
  have hden : 0 < (37 + X ^ 2) * (1 + X) := mul_pos hXsqden hXden
  have hg : 74 / (37 + X ^ 2) - 1 / (1 + X) =
      (-X ^ 2 + 74 * X + 37) / ((37 + X ^ 2) * (1 + X)) := by
    field_simp [hXden.ne', hXsqden.ne']
    ring
  rw [hg, div_le_iff₀ hden]
  have hfac : 0 ≤ ThirtyEightPosCap * X + scalarSquareLinearThirtyEight := by
    have hmul : 0 ≤ ThirtyEightPosCap * X :=
      mul_nonneg (by norm_num [ThirtyEightPosCap]) hX
    have hq : 0 ≤ scalarSquareLinearThirtyEight := by
      norm_num [scalarSquareLinearThirtyEight]
    linarith
  have hprod : 0 ≤ (ThirtyEightPosCap * X + scalarSquareLinearThirtyEight) *
      (X - scalarCenterThirtyEight) ^ 2 := mul_nonneg hfac (sq_nonneg _)
  have hlin : 0 ≤ scalarLinearCoeffThirtyEight * X :=
    mul_nonneg (by norm_num [scalarLinearCoeffThirtyEight]) hX
  have hconst : 0 ≤ scalarConstantThirtyEight := by
    norm_num [scalarConstantThirtyEight]
  have hid : ThirtyEightPosCap * ((37 + X ^ 2) * (1 + X)) -
      (-X ^ 2 + 74 * X + 37) =
      (ThirtyEightPosCap * X + scalarSquareLinearThirtyEight) *
          (X - scalarCenterThirtyEight) ^ 2 +
        scalarLinearCoeffThirtyEight * X + scalarConstantThirtyEight := by
    simp only [ThirtyEightPosCap, scalarSquareLinearThirtyEight, scalarCenterThirtyEight,
      scalarLinearCoeffThirtyEight, scalarConstantThirtyEight]
    ring
  have hP : 0 ≤ ThirtyEightPosCap * ((37 + X ^ 2) * (1 + X)) -
      (-X ^ 2 + 74 * X + 37) := by
    rw [hid]
    exact add_nonneg (add_nonneg hprod hlin) hconst
  linarith

/-- Cauchy reduction for the thirty-eight-entry scalar envelope. -/
lemma normalized_thirtyeight_le_thirtyEightPosCap_of_sq_sum_le {X Y : ℝ}
    (hX : 0 ≤ X) (hXY : X ^ 2 ≤ 37 * Y) :
    2 / (1 + Y) - 1 / (1 + X) ≤ ThirtyEightPosCap := by
  have hY : 0 ≤ Y := by nlinarith [sq_nonneg X]
  have hYden : 0 < 1 + Y := by linarith
  have hXsqden : 0 < 37 + X ^ 2 := by positivity
  have hcompare : 2 / (1 + Y) ≤ 74 / (37 + X ^ 2) := by
    apply (div_le_div_iff₀ hYden hXsqden).2
    nlinarith
  exact (sub_le_sub_right hcompare (1 / (1 + X))).trans
    (normalized_thirtyeight_le_thirtyEightPosCap hX)

/-- Thirty-eight-entry exponent-two absolute-coefficient cap. -/
lemma sum_abs_menuCoeff_two_le_thirtyEightCap {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 38) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) :
    (∑ a ∈ t, |SafeAgents.Rough.menuCoeff t 2 q a|) ≤ ThirtyEightCap := by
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
    (A := A) (t := t) 38 (by norm_num) ht hcard hp hpsum
    (c := ThirtyEightPosCap)
    (fun hX hXY => normalized_thirtyeight_le_thirtyEightPosCap_of_sq_sum_le hX hXY)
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
        2 * ThirtyEightPosCap - 1 := hbound
    _ = ThirtyEightCap := by norm_num [ThirtyEightPosCap, ThirtyEightCap]

/-- The thirty-eight-entry cap packaged as a finite menu-mean bound. -/
lemma menuMeanBound_fin_thirtyeight_two_thirtyEightCap :
    MenuMeanBound (Fin 38) 38 2 ThirtyEightCap := by
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_two_le_thirtyEightCap ht hcard hq

/-- The thirty-eight-entry cap uniformly over all action types. -/
lemma universalMenuBound_thirtyeight_two_thirtyEightCap :
    UniversalMenuBound 38 2 ThirtyEightCap := by
  classical
  intro Ar
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_two_le_thirtyEightCap ht hcard hq

/-- Upper bound for the sharp thirty-eight-entry exponent-two constant. -/
lemma sharpMenuConstant_thirtyeight_two_le_thirtyEightCap :
    sharpMenuConstant 38 2 ≤ ThirtyEightCap :=
  sharpMenuConstant_le_of_bound (by norm_num) universalMenuBound_thirtyeight_two_thirtyEightCap


/-! ## A matching symmetric thirty-eight-entry witness -/

/-- Expansion of a finite sum over `Fin 38`. -/
lemma sum_univ_thirtyeight {M : Type} [AddCommMonoid M] (f : Fin 38 → M) :
    ∑ i, f i = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 + f 11 + f 12 + f 13 + f 14 + f 15 + f 16 + f 17 + f 18 + f 19 + f 20 + f 21 + f 22 + f 23 + f 24 + f 25 + f 26 + f 27 + f 28 + f 29 + f 30 + f 31 + f 32 + f 33 + f 34 + f 35 + f 36 + f 37 := by
  rw [Fin.sum_univ_castSucc,
    SafeAgents.Rough.Cap4.ThirtySevenTwoMergeM2.sum_univ_thirtyseven (fun i : Fin 37 => f i.castSucc)]
  rfl

/-- The symmetric thirty-eight-entry menu `(1, r, ..., r)`. -/
noncomputable def ThirtyEightQOfTwo (r : ℝ) : Fin 38 → ℝ :=
  fun i => if i = 0 then 1 else r

lemma ThirtyEightQOfTwo_pos {r : ℝ} (hr : 0 < r) : ∀ i, 0 < ThirtyEightQOfTwo r i := by
  intro i
  fin_cases i <;> norm_num [ThirtyEightQOfTwo, hr]

noncomputable def symDenThirtyEight (r : ℝ) : ℝ := (r ^ 2 + 37) * (r + 37)
noncomputable def symZeroThirtyEight (r : ℝ) : ℝ :=
  (r ^ 3 + 74 * r ^ 2 - 37 * r) / symDenThirtyEight r
noncomputable def symOtherThirtyEight (r : ℝ) : ℝ :=
  (-r ^ 2 + 2 * r + 37) / symDenThirtyEight r
noncomputable def symValueThirtyEight (r : ℝ) : ℝ :=
  (r ^ 3 + 111 * r ^ 2 - 111 * r - 1369) / symDenThirtyEight r

lemma symDenThirtyEight_pos {r : ℝ} (hr : 0 < r) : 0 < symDenThirtyEight r := by
  unfold symDenThirtyEight
  positivity

set_option maxHeartbeats 8000000 in
/-- Exact formula for the exponent-two coefficients of the symmetric menu. -/
lemma menuCoeff_ThirtyEightQOfTwo_apply {r : ℝ} (hr : 0 < r) (a : Fin 38) :
    menuCoeff (Finset.univ : Finset (Fin 38)) 2 (ThirtyEightQOfTwo r) a =
      if a = 0 then symZeroThirtyEight r else symOtherThirtyEight r := by
  fin_cases a <;>
    norm_num [ThirtyEightQOfTwo, symZeroThirtyEight, symOtherThirtyEight,
      symDenThirtyEight, menuCoeff, menuDenWeight, menuNumWeight,
      sum_univ_thirtyeight, Real.rpow_neg, Real.rpow_neg_one,
      Real.rpow_natCast] <;>
    field_simp [hr.ne'] <;> ring

/-- In the one-positive/37-negative sign regime, the absolute sum is
`symValueThirtyEight`. -/
lemma coeffSum_ThirtyEightQOfTwo_of_eight_le {r : ℝ} (hr : 8 ≤ r) :
    (∑ a : Fin 38, |menuCoeff (Finset.univ : Finset (Fin 38)) 2
      (ThirtyEightQOfTwo r) a|) = symValueThirtyEight r := by
  have hr0 : 0 < r := by linarith
  have hD := symDenThirtyEight_pos hr0
  have hzeroNum : 0 ≤ r ^ 3 + 74 * r ^ 2 - 37 * r := by
    have hfac : 0 ≤ r * (r ^ 2 + 74 * r - 37) := by
      apply mul_nonneg hr0.le
      nlinarith [sq_nonneg r, hr]
    nlinarith [hfac]
  have hotherNum : -r ^ 2 + 2 * r + 37 ≤ 0 := by
    have hnon : 0 ≤ (r - 8) * (r + 6) :=
      mul_nonneg (by linarith) (by linarith)
    nlinarith [hnon]
  have hzero : 0 ≤ symZeroThirtyEight r := div_nonneg hzeroNum hD.le
  have hother : symOtherThirtyEight r ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg hotherNum hD.le
  have h0abs : |menuCoeff (Finset.univ : Finset (Fin 38)) 2
      (ThirtyEightQOfTwo r) 0| = symZeroThirtyEight r := by
    rw [menuCoeff_ThirtyEightQOfTwo_apply hr0 0]
    simp [abs_of_nonneg hzero]
  have hotherAbs : ∀ a ∈ (Finset.univ.erase (0 : Fin 38)),
      |menuCoeff (Finset.univ : Finset (Fin 38)) 2 (ThirtyEightQOfTwo r) a| =
        -symOtherThirtyEight r := by
    intro a ha
    have ha0 : a ≠ 0 := (Finset.mem_erase.mp ha).1
    rw [menuCoeff_ThirtyEightQOfTwo_apply hr0 a]
    simp [ha0, abs_of_nonpos hother]
  have hsplit : (∑ a : Fin 38, |menuCoeff (Finset.univ : Finset (Fin 38)) 2
      (ThirtyEightQOfTwo r) a|) =
      |menuCoeff (Finset.univ : Finset (Fin 38)) 2 (ThirtyEightQOfTwo r) 0| +
        ∑ a ∈ (Finset.univ.erase (0 : Fin 38)),
          |menuCoeff (Finset.univ : Finset (Fin 38)) 2 (ThirtyEightQOfTwo r) a| := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin 38))]
  rw [hsplit, h0abs, Finset.sum_congr rfl hotherAbs, Finset.sum_const]
  simp only [nsmul_eq_mul]
  have hcard : ((Finset.univ.erase (0 : Fin 38)).card : ℝ) = 37 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _)]
    norm_num
  rw [hcard]
  unfold symValueThirtyEight symZeroThirtyEight symOtherThirtyEight
  field_simp [hD.ne']
  ring

/-- Every point in the symmetric sign regime lower-bounds every sharp
constant with budget at least 38. -/
theorem ThirtyEightQOfTwo_le_sharpMenuConstant {K : ℕ} (hK : 38 ≤ K)
    {r : ℝ} (hr : 8 ≤ r) :
    symValueThirtyEight r ≤ sharpMenuConstant K 2 := by
  apply le_sharpMenuConstant_of_lowerBound (by norm_num : (1 : ℝ) ≤ 2)
  intro d hd
  have h38 : MenuMeanBound (Fin 38) 38 2 d :=
    SafeAgents.Rough.MenuNormalize.menuMeanBound_of_embedding (Fin.castLEEmb hK)
      (SafeAgents.Rough.MenuNormalize.menuMeanBound_mono_budget hK (hd (Fin K)))
  have hle := SafeAgents.Rough.Cap3.Bridge.coeffSum_le_of_menuMeanBound
    (t := (Finset.univ : Finset (Fin 38))) (by exact ⟨0, by simp⟩) (by simp)
    (q := ThirtyEightQOfTwo r) (fun a _ => ThirtyEightQOfTwo_pos (by linarith) a) h38
  rwa [coeffSum_ThirtyEightQOfTwo_of_eight_le hr] at hle

/-- The rational symmetric ratio `37 / scalarCenterThirtyEight`. -/
noncomputable def witnessRThirtyEight : ℝ := (185000000000000000000000000000000000000000000000000 / 7908830965722224538470916051997476377344982015681)

/-- Exact absolute-coefficient-sum value at `witnessRThirtyEight`. -/
noncomputable def witnessValueThirtyEight : ℝ := (25139067550545661256742247037683851944095034924294491094767394713716701379615374798327350585308354333168049763370704677500539595809779608772233933759 / 12748110950182902187474093979388051549577327322309321973179783619532315598956182254406476157392708056831950236629295322499460404190220391227766066241)

lemma witnessRThirtyEight_eq_37_div_scalarCenterThirtyEight :
    witnessRThirtyEight = 37 / scalarCenterThirtyEight := by
  norm_num [witnessRThirtyEight, scalarCenterThirtyEight]

lemma witnessRThirtyEight_eight_le : 8 ≤ witnessRThirtyEight := by
  norm_num [witnessRThirtyEight]

lemma symValueThirtyEight_witnessRThirtyEight :
    symValueThirtyEight witnessRThirtyEight = witnessValueThirtyEight := by
  norm_num [symValueThirtyEight, symDenThirtyEight, witnessRThirtyEight,
    witnessValueThirtyEight]

lemma coeffSum_witnessRThirtyEight :
    (∑ a : Fin 38, |menuCoeff (Finset.univ : Finset (Fin 38)) 2
      (ThirtyEightQOfTwo witnessRThirtyEight) a|) = witnessValueThirtyEight := by
  rw [coeffSum_ThirtyEightQOfTwo_of_eight_le witnessRThirtyEight_eight_le]
  exact symValueThirtyEight_witnessRThirtyEight

theorem witnessValueThirtyEight_le_sharpMenuConstant {K : ℕ} (hK : 38 ≤ K) :
    witnessValueThirtyEight ≤ sharpMenuConstant K 2 := by
  have h := ThirtyEightQOfTwo_le_sharpMenuConstant hK
    (r := witnessRThirtyEight) witnessRThirtyEight_eight_le
  rwa [symValueThirtyEight_witnessRThirtyEight] at h

/-- Near-optimal exact rational bracket for the thirty-eight-entry sharp constant. -/
theorem sharpMenuConstant_thirtyeight_two_bracket :
    witnessValueThirtyEight ≤ sharpMenuConstant 38 2 ∧
      sharpMenuConstant 38 2 ≤ ThirtyEightCap :=
  ⟨witnessValueThirtyEight_le_sharpMenuConstant (by norm_num),
    sharpMenuConstant_thirtyeight_two_le_thirtyEightCap⟩

lemma thirtyeight_two_bracket_width_lt_1e49 :
    0 < ThirtyEightCap - witnessValueThirtyEight ∧
      ThirtyEightCap - witnessValueThirtyEight < 1 / 10 ^ 49 := by
  constructor <;> norm_num [ThirtyEightCap, witnessValueThirtyEight]

lemma thirtyeight_two_bracket_width_lt_1e48 :
    0 < ThirtyEightCap - witnessValueThirtyEight ∧
      ThirtyEightCap - witnessValueThirtyEight < 1 / 10 ^ 48 := by
  have h := thirtyeight_two_bracket_width_lt_1e49
  exact ⟨h.1, lt_trans h.2 (by norm_num)⟩

lemma thirtyeight_two_bracket_width_lt_1e47 :
    0 < ThirtyEightCap - witnessValueThirtyEight ∧
      ThirtyEightCap - witnessValueThirtyEight < 1 / 10 ^ 47 := by
  have h := thirtyeight_two_bracket_width_lt_1e48
  exact ⟨h.1, lt_trans h.2 (by norm_num)⟩

lemma thirtyeight_two_bracket_width_lt_1e46 :
    0 < ThirtyEightCap - witnessValueThirtyEight ∧
      ThirtyEightCap - witnessValueThirtyEight < 1 / 10 ^ 46 := by
  have h := thirtyeight_two_bracket_width_lt_1e47
  exact ⟨h.1, lt_trans h.2 (by norm_num)⟩

lemma thirtyeight_two_bracket_width_lt_1e43 :
    0 < ThirtyEightCap - witnessValueThirtyEight ∧
      ThirtyEightCap - witnessValueThirtyEight < 1 / 10 ^ 43 := by
  have h := thirtyeight_two_bracket_width_lt_1e46
  exact ⟨h.1, lt_trans h.2 (by norm_num)⟩

lemma thirtyeight_two_bracket_width_lt_1e34 :
    0 < ThirtyEightCap - witnessValueThirtyEight ∧
      ThirtyEightCap - witnessValueThirtyEight < 1 / 10 ^ 34 := by
  have h := thirtyeight_two_bracket_width_lt_1e43
  exact ⟨h.1, lt_trans h.2 (by norm_num)⟩

lemma thirtyeight_two_bracket_width_lt_1e20 :
    0 < ThirtyEightCap - witnessValueThirtyEight ∧
      ThirtyEightCap - witnessValueThirtyEight < 1 / 10 ^ 20 := by
  have h := thirtyeight_two_bracket_width_lt_1e34
  exact ⟨h.1, lt_trans h.2 (by norm_num)⟩

end SafeAgents.Rough.Cap4.ThirtyEightTwoMergeM7
