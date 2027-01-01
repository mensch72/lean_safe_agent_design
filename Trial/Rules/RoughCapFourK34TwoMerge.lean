import Trial.Rules.RoughCapFourK33TwoMerge

/-!
# Thirty-four-entry exponent-two cap by merging negative coefficients

For at most thirty-four entries there are at most thirty-three negative
coefficients.  Cauchy--Schwarz and the general normalized merge reduce the
absolute coefficient sum to `66 / (33 + X²) - 1 / (1 + X)`.  The exact
square-plus-nonnegative-linear certificate below bounds this scalar envelope.
A rational symmetric witness gives a sharp-constant bracket of width below
`10⁻⁴³`.

The maximizing critical point satisfies
`X⁴ - 132X³ - 198X² - 132X + 1089 = 0`.  The rational center used below is a
46-digit truncation of its relevant positive root; all subsequent constants
are exact rational numbers, and the certificate itself needs no numerical
approximation.
-/

namespace SafeAgents.Rough.Cap4.ThirtyFourTwoMergeM5

open scoped Real
open Finset Set
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.FiniteMenuCap
open SafeAgents.Rough.Cap3.SharpBudget
open SafeAgents.Rough.Cap3.Bridge

variable {A : Type} [DecidableEq A]

/-! ## Exponent-two upper bound for `K = 34` -/

/-- Positive scalar cap for the thirty-four-entry envelope. -/
noncomputable def ThirtyFourPosCap : ℝ := (14723414524765010616732735731299191606993656659 / 10000000000000000000000000000000000000000000000)

/-- Absolute-coefficient cap for thirty-four entries at exponent two. -/
noncomputable def ThirtyFourCap : ℝ := (9723414524765010616732735731299191606993656659 / 5000000000000000000000000000000000000000000000)

/-- Center of the square in the exact scalar certificate. -/
noncomputable def scalarCenterThirtyFour : ℝ := (1878940411567430282812500401509348372800839943 / 1250000000000000000000000000000000000000000000)

/-- Linear factor multiplying the square in the scalar certificate. -/
noncomputable def scalarSquareLinearThirtyFour : ℝ := (43116552624817981629834215955129476338151939029539130145427839897119811015079487548155130437 / 6250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)

/-- Remaining nonnegative linear coefficient in the scalar certificate. -/
noncomputable def scalarLinearCoeffThirtyFour : ℝ := (40397795272489710044775487099459969349813778339301442320995609825011764431202088934973935273 / 15625000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)

/-- Remaining positive constant in the scalar certificate. -/
noncomputable def scalarConstantThirtyFour : ℝ := (19268507549115019811439610351686660360479720487313446601782762571277031716111567079342146200208516633764975425565986469699539137828330187 / 9765625000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)

/-- Exact square-plus-nonnegative-linear certificate for the `n = 33` scalar
envelope.  Every coefficient on the right is nonnegative on `X ≥ 0`. -/
lemma normalized_thirtyfour_le_thirtyFourPosCap {X : ℝ} (hX : 0 ≤ X) :
    66 / (33 + X ^ 2) - 1 / (1 + X) ≤ ThirtyFourPosCap := by
  have hXden : 0 < 1 + X := by linarith
  have hXsqden : 0 < 33 + X ^ 2 := by positivity
  have hden : 0 < (33 + X ^ 2) * (1 + X) := mul_pos hXsqden hXden
  have hg : 66 / (33 + X ^ 2) - 1 / (1 + X) =
      (-X ^ 2 + 66 * X + 33) / ((33 + X ^ 2) * (1 + X)) := by
    field_simp [hXden.ne', hXsqden.ne']
    ring
  rw [hg, div_le_iff₀ hden]
  have hfac : 0 ≤ ThirtyFourPosCap * X + scalarSquareLinearThirtyFour := by
    have hmul : 0 ≤ ThirtyFourPosCap * X :=
      mul_nonneg (by norm_num [ThirtyFourPosCap]) hX
    have hq : 0 ≤ scalarSquareLinearThirtyFour := by
      norm_num [scalarSquareLinearThirtyFour]
    linarith
  have hprod : 0 ≤ (ThirtyFourPosCap * X + scalarSquareLinearThirtyFour) *
      (X - scalarCenterThirtyFour) ^ 2 := mul_nonneg hfac (sq_nonneg _)
  have hlin : 0 ≤ scalarLinearCoeffThirtyFour * X :=
    mul_nonneg (by norm_num [scalarLinearCoeffThirtyFour]) hX
  have hconst : 0 ≤ scalarConstantThirtyFour := by
    norm_num [scalarConstantThirtyFour]
  have hid : ThirtyFourPosCap * ((33 + X ^ 2) * (1 + X)) -
      (-X ^ 2 + 66 * X + 33) =
      (ThirtyFourPosCap * X + scalarSquareLinearThirtyFour) *
          (X - scalarCenterThirtyFour) ^ 2 +
        scalarLinearCoeffThirtyFour * X + scalarConstantThirtyFour := by
    simp only [ThirtyFourPosCap, scalarSquareLinearThirtyFour, scalarCenterThirtyFour,
      scalarLinearCoeffThirtyFour, scalarConstantThirtyFour]
    ring
  have hP : 0 ≤ ThirtyFourPosCap * ((33 + X ^ 2) * (1 + X)) -
      (-X ^ 2 + 66 * X + 33) := by
    rw [hid]
    exact add_nonneg (add_nonneg hprod hlin) hconst
  linarith

/-- Cauchy reduction for the thirty-four-entry scalar envelope. -/
lemma normalized_thirtyfour_le_thirtyFourPosCap_of_sq_sum_le {X Y : ℝ}
    (hX : 0 ≤ X) (hXY : X ^ 2 ≤ 33 * Y) :
    2 / (1 + Y) - 1 / (1 + X) ≤ ThirtyFourPosCap := by
  have hY : 0 ≤ Y := by nlinarith [sq_nonneg X]
  have hYden : 0 < 1 + Y := by linarith
  have hXsqden : 0 < 33 + X ^ 2 := by positivity
  have hcompare : 2 / (1 + Y) ≤ 66 / (33 + X ^ 2) := by
    apply (div_le_div_iff₀ hYden hXsqden).2
    nlinarith
  exact (sub_le_sub_right hcompare (1 / (1 + X))).trans
    (normalized_thirtyfour_le_thirtyFourPosCap hX)

/-- Thirty-four-entry exponent-two absolute-coefficient cap. -/
lemma sum_abs_menuCoeff_two_le_thirtyFourCap {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 34) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) :
    (∑ a ∈ t, |SafeAgents.Rough.menuCoeff t 2 q a|) ≤ ThirtyFourCap := by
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
    (A := A) (t := t) 34 (by norm_num) ht hcard hp hpsum
    (c := ThirtyFourPosCap)
    (fun hX hXY => normalized_thirtyfour_le_thirtyFourPosCap_of_sq_sum_le hX hXY)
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
        2 * ThirtyFourPosCap - 1 := hbound
    _ = ThirtyFourCap := by norm_num [ThirtyFourPosCap, ThirtyFourCap]

/-- The thirty-four-entry cap packaged as a finite menu-mean bound. -/
lemma menuMeanBound_fin_thirtyfour_two_thirtyFourCap :
    MenuMeanBound (Fin 34) 34 2 ThirtyFourCap := by
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_two_le_thirtyFourCap ht hcard hq

/-- The thirty-four-entry cap uniformly over all action types. -/
lemma universalMenuBound_thirtyfour_two_thirtyFourCap :
    UniversalMenuBound 34 2 ThirtyFourCap := by
  classical
  intro Ar
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_two_le_thirtyFourCap ht hcard hq

/-- Upper bound for the sharp thirty-four-entry exponent-two constant. -/
lemma sharpMenuConstant_thirtyfour_two_le_thirtyFourCap :
    sharpMenuConstant 34 2 ≤ ThirtyFourCap :=
  sharpMenuConstant_le_of_bound (by norm_num) universalMenuBound_thirtyfour_two_thirtyFourCap


/-! ## A matching symmetric thirty-four-entry witness -/

/-- Expansion of a finite sum over `Fin 34`. -/
lemma sum_univ_thirtyfour {M : Type} [AddCommMonoid M] (f : Fin 34 → M) :
    ∑ i, f i = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 + f 11 + f 12 + f 13 + f 14 + f 15 + f 16 + f 17 + f 18 + f 19 + f 20 + f 21 + f 22 + f 23 + f 24 + f 25 + f 26 + f 27 + f 28 + f 29 + f 30 + f 31 + f 32 + f 33 := by
  rw [Fin.sum_univ_castSucc,
    SafeAgents.Rough.Cap4.ThirtyThreeTwoMergeM1.sum_univ_thirtythree (fun i : Fin 33 => f i.castSucc)]
  rfl

/-- The symmetric thirty-four-entry menu `(1, r, ..., r)`. -/
noncomputable def ThirtyFourQOfTwo (r : ℝ) : Fin 34 → ℝ :=
  fun i => if i = 0 then 1 else r

lemma ThirtyFourQOfTwo_pos {r : ℝ} (hr : 0 < r) : ∀ i, 0 < ThirtyFourQOfTwo r i := by
  intro i
  fin_cases i <;> norm_num [ThirtyFourQOfTwo, hr]

noncomputable def symDenThirtyFour (r : ℝ) : ℝ := (r ^ 2 + 33) * (r + 33)
noncomputable def symZeroThirtyFour (r : ℝ) : ℝ :=
  (r ^ 3 + 66 * r ^ 2 - 33 * r) / symDenThirtyFour r
noncomputable def symOtherThirtyFour (r : ℝ) : ℝ :=
  (-r ^ 2 + 2 * r + 33) / symDenThirtyFour r
noncomputable def symValueThirtyFour (r : ℝ) : ℝ :=
  (r ^ 3 + 99 * r ^ 2 - 99 * r - 1089) / symDenThirtyFour r

lemma symDenThirtyFour_pos {r : ℝ} (hr : 0 < r) : 0 < symDenThirtyFour r := by
  unfold symDenThirtyFour
  positivity

set_option maxHeartbeats 8000000 in
/-- Exact formula for the exponent-two coefficients of the symmetric menu. -/
lemma menuCoeff_ThirtyFourQOfTwo_apply {r : ℝ} (hr : 0 < r) (a : Fin 34) :
    menuCoeff (Finset.univ : Finset (Fin 34)) 2 (ThirtyFourQOfTwo r) a =
      if a = 0 then symZeroThirtyFour r else symOtherThirtyFour r := by
  fin_cases a <;>
    norm_num [ThirtyFourQOfTwo, symZeroThirtyFour, symOtherThirtyFour,
      symDenThirtyFour, menuCoeff, menuDenWeight, menuNumWeight,
      sum_univ_thirtyfour, Real.rpow_neg, Real.rpow_neg_one,
      Real.rpow_natCast] <;>
    field_simp [hr.ne'] <;> ring

/-- In the one-positive/33-negative sign regime, the absolute sum is
`symValueThirtyFour`. -/
lemma coeffSum_ThirtyFourQOfTwo_of_seven_le {r : ℝ} (hr : 7 ≤ r) :
    (∑ a : Fin 34, |menuCoeff (Finset.univ : Finset (Fin 34)) 2
      (ThirtyFourQOfTwo r) a|) = symValueThirtyFour r := by
  have hr0 : 0 < r := by linarith
  have hD := symDenThirtyFour_pos hr0
  have hzeroNum : 0 ≤ r ^ 3 + 66 * r ^ 2 - 33 * r := by
    rw [show r ^ 3 + 66 * r ^ 2 - 33 * r =
      r * ((r - 7) * (r + 73) + 478) by ring]
    have hfac : 0 ≤ (r - 7) * (r + 73) :=
      mul_nonneg (by linarith) (by linarith)
    exact mul_nonneg hr0.le (by linarith)
  have hotherNum : -r ^ 2 + 2 * r + 33 ≤ 0 := by
    have hnon : 0 ≤ (r - 7) * (r + 5) :=
      mul_nonneg (by linarith) (by linarith)
    nlinarith [hnon]
  have hzero : 0 ≤ symZeroThirtyFour r := div_nonneg hzeroNum hD.le
  have hother : symOtherThirtyFour r ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg hotherNum hD.le
  have h0abs : |menuCoeff (Finset.univ : Finset (Fin 34)) 2
      (ThirtyFourQOfTwo r) 0| = symZeroThirtyFour r := by
    rw [menuCoeff_ThirtyFourQOfTwo_apply hr0 0]
    simp [abs_of_nonneg hzero]
  have hotherAbs : ∀ a ∈ (Finset.univ.erase (0 : Fin 34)),
      |menuCoeff (Finset.univ : Finset (Fin 34)) 2 (ThirtyFourQOfTwo r) a| =
        -symOtherThirtyFour r := by
    intro a ha
    have ha0 : a ≠ 0 := (Finset.mem_erase.mp ha).1
    rw [menuCoeff_ThirtyFourQOfTwo_apply hr0 a]
    simp [ha0, abs_of_nonpos hother]
  have hsplit : (∑ a : Fin 34, |menuCoeff (Finset.univ : Finset (Fin 34)) 2
      (ThirtyFourQOfTwo r) a|) =
      |menuCoeff (Finset.univ : Finset (Fin 34)) 2 (ThirtyFourQOfTwo r) 0| +
        ∑ a ∈ (Finset.univ.erase (0 : Fin 34)),
          |menuCoeff (Finset.univ : Finset (Fin 34)) 2 (ThirtyFourQOfTwo r) a| := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin 34))]
  rw [hsplit, h0abs, Finset.sum_congr rfl hotherAbs, Finset.sum_const]
  simp only [nsmul_eq_mul]
  have hcard : ((Finset.univ.erase (0 : Fin 34)).card : ℝ) = 33 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _)]
    norm_num
  rw [hcard]
  unfold symValueThirtyFour symZeroThirtyFour symOtherThirtyFour
  field_simp [hD.ne']
  ring

/-- Every point in the symmetric sign regime lower-bounds every sharp
constant with budget at least 34. -/
theorem ThirtyFourQOfTwo_le_sharpMenuConstant {K : ℕ} (hK : 34 ≤ K)
    {r : ℝ} (hr : 7 ≤ r) :
    symValueThirtyFour r ≤ sharpMenuConstant K 2 := by
  apply le_sharpMenuConstant_of_lowerBound (by norm_num : (1 : ℝ) ≤ 2)
  intro d hd
  have h34 : MenuMeanBound (Fin 34) 34 2 d :=
    SafeAgents.Rough.MenuNormalize.menuMeanBound_of_embedding (Fin.castLEEmb hK)
      (SafeAgents.Rough.MenuNormalize.menuMeanBound_mono_budget hK (hd (Fin K)))
  have hle := SafeAgents.Rough.Cap3.Bridge.coeffSum_le_of_menuMeanBound
    (t := (Finset.univ : Finset (Fin 34))) (by exact ⟨0, by simp⟩) (by simp)
    (q := ThirtyFourQOfTwo r) (fun a _ => ThirtyFourQOfTwo_pos (by linarith) a) h34
  rwa [coeffSum_ThirtyFourQOfTwo_of_seven_le hr] at hle

/-- The rational symmetric ratio `33 / scalarCenterThirtyFour`. -/
noncomputable def witnessRThirtyFour : ℝ := (13750000000000000000000000000000000000000000000 / 626313470522476760937500133836449457600279981)

/-- Exact absolute-coefficient-sum value at `witnessRThirtyFour`. -/
noncomputable def witnessValueThirtyFour : ℝ := (111743070866027119102486240821443305088279495767293529419300920728961587416237259256865450159795803943044459271337896699308936989270901731 / 57460818204049392591768904610197766964751195901145329798244993012268831156228915571214347132704196056955540728662103300691063010729098269)

lemma witnessRThirtyFour_eq_33_div_scalarCenterThirtyFour :
    witnessRThirtyFour = 33 / scalarCenterThirtyFour := by
  norm_num [witnessRThirtyFour, scalarCenterThirtyFour]

lemma witnessRThirtyFour_seven_le : 7 ≤ witnessRThirtyFour := by
  norm_num [witnessRThirtyFour]

lemma symValueThirtyFour_witnessRThirtyFour :
    symValueThirtyFour witnessRThirtyFour = witnessValueThirtyFour := by
  norm_num [symValueThirtyFour, symDenThirtyFour, witnessRThirtyFour,
    witnessValueThirtyFour]

lemma coeffSum_witnessRThirtyFour :
    (∑ a : Fin 34, |menuCoeff (Finset.univ : Finset (Fin 34)) 2
      (ThirtyFourQOfTwo witnessRThirtyFour) a|) = witnessValueThirtyFour := by
  rw [coeffSum_ThirtyFourQOfTwo_of_seven_le witnessRThirtyFour_seven_le]
  exact symValueThirtyFour_witnessRThirtyFour

theorem witnessValueThirtyFour_le_sharpMenuConstant {K : ℕ} (hK : 34 ≤ K) :
    witnessValueThirtyFour ≤ sharpMenuConstant K 2 := by
  have h := ThirtyFourQOfTwo_le_sharpMenuConstant hK
    (r := witnessRThirtyFour) witnessRThirtyFour_seven_le
  rwa [symValueThirtyFour_witnessRThirtyFour] at h

/-- Near-optimal exact rational bracket for the thirty-four-entry sharp constant. -/
theorem sharpMenuConstant_thirtyfour_two_bracket :
    witnessValueThirtyFour ≤ sharpMenuConstant 34 2 ∧
      sharpMenuConstant 34 2 ≤ ThirtyFourCap :=
  ⟨witnessValueThirtyFour_le_sharpMenuConstant (by norm_num),
    sharpMenuConstant_thirtyfour_two_le_thirtyFourCap⟩

lemma thirtyfour_two_bracket_width_lt_1e43 :
    0 < ThirtyFourCap - witnessValueThirtyFour ∧
      ThirtyFourCap - witnessValueThirtyFour < 1 / 10 ^ 43 := by
  constructor <;> norm_num [ThirtyFourCap, witnessValueThirtyFour]

lemma thirtyfour_two_bracket_width_lt_1e34 :
    0 < ThirtyFourCap - witnessValueThirtyFour ∧
      ThirtyFourCap - witnessValueThirtyFour < 1 / 10 ^ 34 := by
  have h := thirtyfour_two_bracket_width_lt_1e43
  exact ⟨h.1, lt_trans h.2 (by norm_num)⟩

lemma thirtyfour_two_bracket_width_lt_1e20 :
    0 < ThirtyFourCap - witnessValueThirtyFour ∧
      ThirtyFourCap - witnessValueThirtyFour < 1 / 10 ^ 20 := by
  have h := thirtyfour_two_bracket_width_lt_1e34
  exact ⟨h.1, lt_trans h.2 (by norm_num)⟩

end SafeAgents.Rough.Cap4.ThirtyFourTwoMergeM5
