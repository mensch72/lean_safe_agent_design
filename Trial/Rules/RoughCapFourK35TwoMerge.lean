import Trial.Rules.RoughCapFourK34TwoMerge

/-!
# Thirty-five-entry exponent-two cap by merging negative coefficients

For at most thirty-five entries there are at most thirty-four negative
coefficients.  Cauchy--Schwarz and the general normalized merge reduce the
absolute coefficient sum to `68 / (34 + X²) - 1 / (1 + X)`.  The exact
square-plus-nonnegative-linear certificate below bounds this scalar envelope.
A rational symmetric witness gives a sharp-constant bracket of width below
`10⁻⁴⁵`.

The maximizing critical point satisfies
`X⁴ - 136X³ - 204X² - 136X + 1156 = 0`.  The rational center used below is a
46-digit truncation of its relevant positive root; all subsequent constants
are exact rational numbers, and the certificate itself needs no numerical
approximation.
-/

namespace SafeAgents.Rough.Cap4.ThirtyFiveTwoMergeM2

open scoped Real
open Finset Set
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.FiniteMenuCap
open SafeAgents.Rough.Cap3.SharpBudget
open SafeAgents.Rough.Cap3.Bridge

variable {A : Type} [DecidableEq A]

/-! ## Exponent-two upper bound for `K = 35` -/

/-- Positive scalar cap for the thirty-five-entry envelope. -/
noncomputable def ThirtyFivePosCap : ℝ := (92244840145743456776847482656846923809167697 / 62500000000000000000000000000000000000000000)

/-- Absolute-coefficient cap for thirty-five entries at exponent two. -/
noncomputable def ThirtyFiveCap : ℝ := (60994840145743456776847482656846923809167697 / 31250000000000000000000000000000000000000000)

/-- Center of the square in the exact scalar certificate. -/
noncomputable def scalarCenterThirtyFive : ℝ := (3808430361874734138549687098261411051852494669 / 2500000000000000000000000000000000000000000000)

/-- Linear factor multiplying the square in the scalar certificate. -/
noncomputable def scalarSquareLinearThirtyFive : ℝ := (544739100119510077457637003679952803523672343351072367163553711449376716004384182019507293 / 78125000000000000000000000000000000000000000000000000000000000000000000000000000000000000)

/-- Remaining nonnegative linear coefficient in the scalar certificate. -/
noncomputable def scalarLinearCoeffThirtyFive : ℝ := (4331417018699130037805101884256396353693846669978252513449603042024894741294551692867363051 / 390625000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)

/-- Remaining positive constant in the scalar certificate. -/
noncomputable def scalarConstantThirtyFive : ℝ := (4533043842730344012265708990156233031618311853625220853577264481000015903362200623975871529385803281002876425579119315441723691311641627 / 488281250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)

/-- Exact square-plus-nonnegative-linear certificate for the `n = 34` scalar
envelope.  Every coefficient on the right is nonnegative on `X ≥ 0`. -/
lemma normalized_thirtyfive_le_thirtyFivePosCap {X : ℝ} (hX : 0 ≤ X) :
    68 / (34 + X ^ 2) - 1 / (1 + X) ≤ ThirtyFivePosCap := by
  have hXden : 0 < 1 + X := by linarith
  have hXsqden : 0 < 34 + X ^ 2 := by positivity
  have hden : 0 < (34 + X ^ 2) * (1 + X) := mul_pos hXsqden hXden
  have hg : 68 / (34 + X ^ 2) - 1 / (1 + X) =
      (-X ^ 2 + 68 * X + 34) / ((34 + X ^ 2) * (1 + X)) := by
    field_simp [hXden.ne', hXsqden.ne']
    ring
  rw [hg, div_le_iff₀ hden]
  have hfac : 0 ≤ ThirtyFivePosCap * X + scalarSquareLinearThirtyFive := by
    have hmul : 0 ≤ ThirtyFivePosCap * X :=
      mul_nonneg (by norm_num [ThirtyFivePosCap]) hX
    have hq : 0 ≤ scalarSquareLinearThirtyFive := by
      norm_num [scalarSquareLinearThirtyFive]
    linarith
  have hprod : 0 ≤ (ThirtyFivePosCap * X + scalarSquareLinearThirtyFive) *
      (X - scalarCenterThirtyFive) ^ 2 := mul_nonneg hfac (sq_nonneg _)
  have hlin : 0 ≤ scalarLinearCoeffThirtyFive * X :=
    mul_nonneg (by norm_num [scalarLinearCoeffThirtyFive]) hX
  have hconst : 0 ≤ scalarConstantThirtyFive := by
    norm_num [scalarConstantThirtyFive]
  have hid : ThirtyFivePosCap * ((34 + X ^ 2) * (1 + X)) -
      (-X ^ 2 + 68 * X + 34) =
      (ThirtyFivePosCap * X + scalarSquareLinearThirtyFive) *
          (X - scalarCenterThirtyFive) ^ 2 +
        scalarLinearCoeffThirtyFive * X + scalarConstantThirtyFive := by
    simp only [ThirtyFivePosCap, scalarSquareLinearThirtyFive, scalarCenterThirtyFive,
      scalarLinearCoeffThirtyFive, scalarConstantThirtyFive]
    ring
  have hP : 0 ≤ ThirtyFivePosCap * ((34 + X ^ 2) * (1 + X)) -
      (-X ^ 2 + 68 * X + 34) := by
    rw [hid]
    exact add_nonneg (add_nonneg hprod hlin) hconst
  linarith

/-- Cauchy reduction for the thirty-five-entry scalar envelope. -/
lemma normalized_thirtyfive_le_thirtyFivePosCap_of_sq_sum_le {X Y : ℝ}
    (hX : 0 ≤ X) (hXY : X ^ 2 ≤ 34 * Y) :
    2 / (1 + Y) - 1 / (1 + X) ≤ ThirtyFivePosCap := by
  have hY : 0 ≤ Y := by nlinarith [sq_nonneg X]
  have hYden : 0 < 1 + Y := by linarith
  have hXsqden : 0 < 34 + X ^ 2 := by positivity
  have hcompare : 2 / (1 + Y) ≤ 68 / (34 + X ^ 2) := by
    apply (div_le_div_iff₀ hYden hXsqden).2
    nlinarith
  exact (sub_le_sub_right hcompare (1 / (1 + X))).trans
    (normalized_thirtyfive_le_thirtyFivePosCap hX)

/-- Thirty-five-entry exponent-two absolute-coefficient cap. -/
lemma sum_abs_menuCoeff_two_le_thirtyFiveCap {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 35) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) :
    (∑ a ∈ t, |SafeAgents.Rough.menuCoeff t 2 q a|) ≤ ThirtyFiveCap := by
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
    (A := A) (t := t) 35 (by norm_num) ht hcard hp hpsum
    (c := ThirtyFivePosCap)
    (fun hX hXY => normalized_thirtyfive_le_thirtyFivePosCap_of_sq_sum_le hX hXY)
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
        2 * ThirtyFivePosCap - 1 := hbound
    _ = ThirtyFiveCap := by norm_num [ThirtyFivePosCap, ThirtyFiveCap]

/-- The thirty-five-entry cap packaged as a finite menu-mean bound. -/
lemma menuMeanBound_fin_thirtyfive_two_thirtyFiveCap :
    MenuMeanBound (Fin 35) 35 2 ThirtyFiveCap := by
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_two_le_thirtyFiveCap ht hcard hq

/-- The thirty-five-entry cap uniformly over all action types. -/
lemma universalMenuBound_thirtyfive_two_thirtyFiveCap :
    UniversalMenuBound 35 2 ThirtyFiveCap := by
  classical
  intro Ar
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_two_le_thirtyFiveCap ht hcard hq

/-- Upper bound for the sharp thirty-five-entry exponent-two constant. -/
lemma sharpMenuConstant_thirtyfive_two_le_thirtyFiveCap :
    sharpMenuConstant 35 2 ≤ ThirtyFiveCap :=
  sharpMenuConstant_le_of_bound (by norm_num) universalMenuBound_thirtyfive_two_thirtyFiveCap


/-! ## A matching symmetric thirty-five-entry witness -/

/-- Expansion of a finite sum over `Fin 35`. -/
lemma sum_univ_thirtyfive {M : Type} [AddCommMonoid M] (f : Fin 35 → M) :
    ∑ i, f i = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 + f 11 + f 12 + f 13 + f 14 + f 15 + f 16 + f 17 + f 18 + f 19 + f 20 + f 21 + f 22 + f 23 + f 24 + f 25 + f 26 + f 27 + f 28 + f 29 + f 30 + f 31 + f 32 + f 33 + f 34 := by
  rw [Fin.sum_univ_castSucc,
    SafeAgents.Rough.Cap4.ThirtyFourTwoMergeM5.sum_univ_thirtyfour (fun i : Fin 34 => f i.castSucc)]
  rfl

/-- The symmetric thirty-five-entry menu `(1, r, ..., r)`. -/
noncomputable def ThirtyFiveQOfTwo (r : ℝ) : Fin 35 → ℝ :=
  fun i => if i = 0 then 1 else r

lemma ThirtyFiveQOfTwo_pos {r : ℝ} (hr : 0 < r) : ∀ i, 0 < ThirtyFiveQOfTwo r i := by
  intro i
  fin_cases i <;> norm_num [ThirtyFiveQOfTwo, hr]

noncomputable def symDenThirtyFive (r : ℝ) : ℝ := (r ^ 2 + 34) * (r + 34)
noncomputable def symZeroThirtyFive (r : ℝ) : ℝ :=
  (r ^ 3 + 68 * r ^ 2 - 34 * r) / symDenThirtyFive r
noncomputable def symOtherThirtyFive (r : ℝ) : ℝ :=
  (-r ^ 2 + 2 * r + 34) / symDenThirtyFive r
noncomputable def symValueThirtyFive (r : ℝ) : ℝ :=
  (r ^ 3 + 102 * r ^ 2 - 102 * r - 1156) / symDenThirtyFive r

lemma symDenThirtyFive_pos {r : ℝ} (hr : 0 < r) : 0 < symDenThirtyFive r := by
  unfold symDenThirtyFive
  positivity

set_option maxHeartbeats 8000000 in
/-- Exact formula for the exponent-two coefficients of the symmetric menu. -/
lemma menuCoeff_ThirtyFiveQOfTwo_apply {r : ℝ} (hr : 0 < r) (a : Fin 35) :
    menuCoeff (Finset.univ : Finset (Fin 35)) 2 (ThirtyFiveQOfTwo r) a =
      if a = 0 then symZeroThirtyFive r else symOtherThirtyFive r := by
  fin_cases a <;>
    norm_num [ThirtyFiveQOfTwo, symZeroThirtyFive, symOtherThirtyFive,
      symDenThirtyFive, menuCoeff, menuDenWeight, menuNumWeight,
      sum_univ_thirtyfive, Real.rpow_neg, Real.rpow_neg_one,
      Real.rpow_natCast] <;>
    field_simp [hr.ne'] <;> ring

/-- In the one-positive/34-negative sign regime, the absolute sum is
`symValueThirtyFive`. -/
lemma coeffSum_ThirtyFiveQOfTwo_of_seven_le {r : ℝ} (hr : 7 ≤ r) :
    (∑ a : Fin 35, |menuCoeff (Finset.univ : Finset (Fin 35)) 2
      (ThirtyFiveQOfTwo r) a|) = symValueThirtyFive r := by
  have hr0 : 0 < r := by linarith
  have hD := symDenThirtyFive_pos hr0
  have hzeroNum : 0 ≤ r ^ 3 + 68 * r ^ 2 - 34 * r := by
    rw [show r ^ 3 + 68 * r ^ 2 - 34 * r =
      r * ((r - 7) * (r + 75) + 491) by ring]
    have hfac : 0 ≤ (r - 7) * (r + 75) :=
      mul_nonneg (by linarith) (by linarith)
    exact mul_nonneg hr0.le (by linarith)
  have hotherNum : -r ^ 2 + 2 * r + 34 ≤ 0 := by
    have hnon : 0 ≤ (r - 7) * (r + 5) :=
      mul_nonneg (by linarith) (by linarith)
    nlinarith [hnon]
  have hzero : 0 ≤ symZeroThirtyFive r := div_nonneg hzeroNum hD.le
  have hother : symOtherThirtyFive r ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg hotherNum hD.le
  have h0abs : |menuCoeff (Finset.univ : Finset (Fin 35)) 2
      (ThirtyFiveQOfTwo r) 0| = symZeroThirtyFive r := by
    rw [menuCoeff_ThirtyFiveQOfTwo_apply hr0 0]
    simp [abs_of_nonneg hzero]
  have hotherAbs : ∀ a ∈ (Finset.univ.erase (0 : Fin 35)),
      |menuCoeff (Finset.univ : Finset (Fin 35)) 2 (ThirtyFiveQOfTwo r) a| =
        -symOtherThirtyFive r := by
    intro a ha
    have ha0 : a ≠ 0 := (Finset.mem_erase.mp ha).1
    rw [menuCoeff_ThirtyFiveQOfTwo_apply hr0 a]
    simp [ha0, abs_of_nonpos hother]
  have hsplit : (∑ a : Fin 35, |menuCoeff (Finset.univ : Finset (Fin 35)) 2
      (ThirtyFiveQOfTwo r) a|) =
      |menuCoeff (Finset.univ : Finset (Fin 35)) 2 (ThirtyFiveQOfTwo r) 0| +
        ∑ a ∈ (Finset.univ.erase (0 : Fin 35)),
          |menuCoeff (Finset.univ : Finset (Fin 35)) 2 (ThirtyFiveQOfTwo r) a| := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin 35))]
  rw [hsplit, h0abs, Finset.sum_congr rfl hotherAbs, Finset.sum_const]
  simp only [nsmul_eq_mul]
  have hcard : ((Finset.univ.erase (0 : Fin 35)).card : ℝ) = 34 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _)]
    norm_num
  rw [hcard]
  unfold symValueThirtyFive symZeroThirtyFive symOtherThirtyFive
  field_simp [hD.ne']
  ring

/-- Every point in the symmetric sign regime lower-bounds every sharp
constant with budget at least 35. -/
theorem ThirtyFiveQOfTwo_le_sharpMenuConstant {K : ℕ} (hK : 35 ≤ K)
    {r : ℝ} (hr : 7 ≤ r) :
    symValueThirtyFive r ≤ sharpMenuConstant K 2 := by
  apply le_sharpMenuConstant_of_lowerBound (by norm_num : (1 : ℝ) ≤ 2)
  intro d hd
  have h35 : MenuMeanBound (Fin 35) 35 2 d :=
    SafeAgents.Rough.MenuNormalize.menuMeanBound_of_embedding (Fin.castLEEmb hK)
      (SafeAgents.Rough.MenuNormalize.menuMeanBound_mono_budget hK (hd (Fin K)))
  have hle := SafeAgents.Rough.Cap3.Bridge.coeffSum_le_of_menuMeanBound
    (t := (Finset.univ : Finset (Fin 35))) (by exact ⟨0, by simp⟩) (by simp)
    (q := ThirtyFiveQOfTwo r) (fun a _ => ThirtyFiveQOfTwo_pos (by linarith) a) h35
  rwa [coeffSum_ThirtyFiveQOfTwo_of_seven_le hr] at hle

/-- The rational symmetric ratio `34 / scalarCenterThirtyFive`. -/
noncomputable def witnessRThirtyFive : ℝ := (85000000000000000000000000000000000000000000000 / 3808430361874734138549687098261411051852494669)

/-- Exact absolute-coefficient-sum value at `witnessRThirtyFive`. -/
noncomputable def witnessValueThirtyFive : ℝ := (2795105277950790117908887694677286406932588807896778271759648862131036163382323241662705301056715099554284402261105810353200117541247179691 / 1432039820536487307738962451258504189574086854362085370030857102772179892715091151343927601138284900445715597738894189646799882458752820309)

lemma witnessRThirtyFive_eq_34_div_scalarCenterThirtyFive :
    witnessRThirtyFive = 34 / scalarCenterThirtyFive := by
  norm_num [witnessRThirtyFive, scalarCenterThirtyFive]

lemma witnessRThirtyFive_seven_le : 7 ≤ witnessRThirtyFive := by
  norm_num [witnessRThirtyFive]

lemma symValueThirtyFive_witnessRThirtyFive :
    symValueThirtyFive witnessRThirtyFive = witnessValueThirtyFive := by
  norm_num [symValueThirtyFive, symDenThirtyFive, witnessRThirtyFive,
    witnessValueThirtyFive]

lemma coeffSum_witnessRThirtyFive :
    (∑ a : Fin 35, |menuCoeff (Finset.univ : Finset (Fin 35)) 2
      (ThirtyFiveQOfTwo witnessRThirtyFive) a|) = witnessValueThirtyFive := by
  rw [coeffSum_ThirtyFiveQOfTwo_of_seven_le witnessRThirtyFive_seven_le]
  exact symValueThirtyFive_witnessRThirtyFive

theorem witnessValueThirtyFive_le_sharpMenuConstant {K : ℕ} (hK : 35 ≤ K) :
    witnessValueThirtyFive ≤ sharpMenuConstant K 2 := by
  have h := ThirtyFiveQOfTwo_le_sharpMenuConstant hK
    (r := witnessRThirtyFive) witnessRThirtyFive_seven_le
  rwa [symValueThirtyFive_witnessRThirtyFive] at h

/-- Near-optimal exact rational bracket for the thirty-five-entry sharp constant. -/
theorem sharpMenuConstant_thirtyfive_two_bracket :
    witnessValueThirtyFive ≤ sharpMenuConstant 35 2 ∧
      sharpMenuConstant 35 2 ≤ ThirtyFiveCap :=
  ⟨witnessValueThirtyFive_le_sharpMenuConstant (by norm_num),
    sharpMenuConstant_thirtyfive_two_le_thirtyFiveCap⟩

lemma thirtyfive_two_bracket_width_lt_1e45 :
    0 < ThirtyFiveCap - witnessValueThirtyFive ∧
      ThirtyFiveCap - witnessValueThirtyFive < 1 / 10 ^ 45 := by
  constructor <;> norm_num [ThirtyFiveCap, witnessValueThirtyFive]

lemma thirtyfive_two_bracket_width_lt_1e43 :
    0 < ThirtyFiveCap - witnessValueThirtyFive ∧
      ThirtyFiveCap - witnessValueThirtyFive < 1 / 10 ^ 43 := by
  have h := thirtyfive_two_bracket_width_lt_1e45
  exact ⟨h.1, lt_trans h.2 (by norm_num)⟩

lemma thirtyfive_two_bracket_width_lt_1e34 :
    0 < ThirtyFiveCap - witnessValueThirtyFive ∧
      ThirtyFiveCap - witnessValueThirtyFive < 1 / 10 ^ 34 := by
  have h := thirtyfive_two_bracket_width_lt_1e43
  exact ⟨h.1, lt_trans h.2 (by norm_num)⟩

lemma thirtyfive_two_bracket_width_lt_1e20 :
    0 < ThirtyFiveCap - witnessValueThirtyFive ∧
      ThirtyFiveCap - witnessValueThirtyFive < 1 / 10 ^ 20 := by
  have h := thirtyfive_two_bracket_width_lt_1e34
  exact ⟨h.1, lt_trans h.2 (by norm_num)⟩

end SafeAgents.Rough.Cap4.ThirtyFiveTwoMergeM2
