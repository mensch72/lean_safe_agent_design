import Trial.Rules.RoughCapFourTwentyThreeTwoMerge

/-!
# Twenty-four-entry exponent-two cap by merging negative coefficients

For at most twenty-four entries there are at most twenty-three negative
coefficients.  Cauchy--Schwarz and the general normalized merge reduce the
absolute coefficient sum to `46 / (23 + X²) - 1 / (1 + X)`.  The exact
square-plus-nonnegative-linear certificate below bounds this scalar envelope.
A rational symmetric witness gives a sharp-constant bracket of width below
`10⁻³⁴`.

The maximizing critical point satisfies
`X⁴ - 92X³ - 138X² - 92X + 529 = 0`.  The rational center used below is a
40-digit truncation of its relevant positive root; all subsequent constants
are exact rational numbers, and the certificate itself needs no numerical
approximation.
-/

namespace SafeAgents.Rough.Cap4.TwentyFourTwoMergeM1

open scoped Real
open Finset Set
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.FiniteMenuCap
open SafeAgents.Rough.Cap3.SharpBudget
open SafeAgents.Rough.Cap3.Bridge

variable {A : Type} [DecidableEq A]

/-! ## Exponent-two upper bound for `K = 24` -/

/-- Positive scalar cap for the twenty-four-entry envelope. -/
noncomputable def TwentyFourPosCap : ℝ := (142841253773217109380259397330411565 / 100000000000000000000000000000000000)

/-- Absolute-coefficient cap for twenty-four entries at exponent two. -/
noncomputable def TwentyFourCap : ℝ := (18568250754643421876051879466082313 / 10000000000000000000000000000000000)

/-- Center of the square in the exact scalar certificate. -/
noncomputable def scalarCenterTwentyFour : ℝ := (12742313655214767515198153753827703701273 / 10000000000000000000000000000000000000000)

/-- Linear factor multiplying the square in the scalar certificate. -/
noncomputable def scalarSquareLinearTwentyFour : ℝ := (606866865469709570835533527094226354567909556565500199602115086534980884449 / 100000000000000000000000000000000000000000000000000000000000000000000000000)

/-- Remaining nonnegative linear coefficient in the scalar certificate. -/
noncomputable def scalarLinearCoeffTwentyFour : ℝ := (124352029030970296623459465235492157173536735621274193123948435149231221281610731 / 2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)

/-- Remaining positive constant in the scalar certificate. -/
noncomputable def scalarConstantTwentyFour : ℝ := (352350969823916427961266184725526566162995890437113597890162709144967857930254644672238511771685602270665756100034946479 / 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)

/-- Exact square-plus-nonnegative-linear certificate for the `n = 23` scalar
envelope.  Every coefficient on the right is nonnegative on `X ≥ 0`. -/
lemma normalized_twentyfour_le_twentyFourPosCap {X : ℝ} (hX : 0 ≤ X) :
    46 / (23 + X ^ 2) - 1 / (1 + X) ≤ TwentyFourPosCap := by
  have hXden : 0 < 1 + X := by linarith
  have hXsqden : 0 < 23 + X ^ 2 := by positivity
  have hden : 0 < (23 + X ^ 2) * (1 + X) := mul_pos hXsqden hXden
  have hg : 46 / (23 + X ^ 2) - 1 / (1 + X) =
      (-X ^ 2 + 46 * X + 23) / ((23 + X ^ 2) * (1 + X)) := by
    field_simp [hXden.ne', hXsqden.ne']
    ring
  rw [hg, div_le_iff₀ hden]
  have hfac : 0 ≤ TwentyFourPosCap * X + scalarSquareLinearTwentyFour := by
    have hmul : 0 ≤ TwentyFourPosCap * X :=
      mul_nonneg (by norm_num [TwentyFourPosCap]) hX
    have hq : 0 ≤ scalarSquareLinearTwentyFour := by
      norm_num [scalarSquareLinearTwentyFour]
    linarith
  have hprod : 0 ≤ (TwentyFourPosCap * X + scalarSquareLinearTwentyFour) *
      (X - scalarCenterTwentyFour) ^ 2 := mul_nonneg hfac (sq_nonneg _)
  have hlin : 0 ≤ scalarLinearCoeffTwentyFour * X :=
    mul_nonneg (by norm_num [scalarLinearCoeffTwentyFour]) hX
  have hconst : 0 ≤ scalarConstantTwentyFour := by
    norm_num [scalarConstantTwentyFour]
  have hid : TwentyFourPosCap * ((23 + X ^ 2) * (1 + X)) -
      (-X ^ 2 + 46 * X + 23) =
      (TwentyFourPosCap * X + scalarSquareLinearTwentyFour) *
          (X - scalarCenterTwentyFour) ^ 2 +
        scalarLinearCoeffTwentyFour * X + scalarConstantTwentyFour := by
    simp only [TwentyFourPosCap, scalarSquareLinearTwentyFour, scalarCenterTwentyFour,
      scalarLinearCoeffTwentyFour, scalarConstantTwentyFour]
    ring
  have hP : 0 ≤ TwentyFourPosCap * ((23 + X ^ 2) * (1 + X)) -
      (-X ^ 2 + 46 * X + 23) := by
    rw [hid]
    exact add_nonneg (add_nonneg hprod hlin) hconst
  linarith

/-- Cauchy reduction for the twenty-four-entry scalar envelope. -/
lemma normalized_twentyfour_le_twentyFourPosCap_of_sq_sum_le {X Y : ℝ}
    (hX : 0 ≤ X) (hXY : X ^ 2 ≤ 23 * Y) :
    2 / (1 + Y) - 1 / (1 + X) ≤ TwentyFourPosCap := by
  have hY : 0 ≤ Y := by nlinarith [sq_nonneg X]
  have hYden : 0 < 1 + Y := by linarith
  have hXsqden : 0 < 23 + X ^ 2 := by positivity
  have hcompare : 2 / (1 + Y) ≤ 46 / (23 + X ^ 2) := by
    apply (div_le_div_iff₀ hYden hXsqden).2
    nlinarith
  exact (sub_le_sub_right hcompare (1 / (1 + X))).trans
    (normalized_twentyfour_le_twentyFourPosCap hX)

/-- Twenty-four-entry exponent-two absolute-coefficient cap. -/
lemma sum_abs_menuCoeff_two_le_twentyFourCap {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 24) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) :
    (∑ a ∈ t, |SafeAgents.Rough.menuCoeff t 2 q a|) ≤ TwentyFourCap := by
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
    (A := A) (t := t) 24 (by norm_num) ht hcard hp hpsum
    (c := TwentyFourPosCap)
    (fun hX hXY => normalized_twentyfour_le_twentyFourPosCap_of_sq_sum_le hX hXY)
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
        2 * TwentyFourPosCap - 1 := hbound
    _ = TwentyFourCap := by norm_num [TwentyFourPosCap, TwentyFourCap]

/-- The twenty-four-entry cap packaged as a finite menu-mean bound. -/
lemma menuMeanBound_fin_twentyfour_two_twentyFourCap :
    MenuMeanBound (Fin 24) 24 2 TwentyFourCap := by
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_two_le_twentyFourCap ht hcard hq

/-- The twenty-four-entry cap uniformly over all action types. -/
lemma universalMenuBound_twentyfour_two_twentyFourCap :
    UniversalMenuBound 24 2 TwentyFourCap := by
  classical
  intro Ar
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_two_le_twentyFourCap ht hcard hq

/-- Upper bound for the sharp twenty-four-entry exponent-two constant. -/
lemma sharpMenuConstant_twentyfour_two_le_twentyFourCap :
    sharpMenuConstant 24 2 ≤ TwentyFourCap :=
  sharpMenuConstant_le_of_bound (by norm_num) universalMenuBound_twentyfour_two_twentyFourCap


/-! ## A matching symmetric twenty-four-entry witness -/

/-- Expansion of a finite sum over `Fin 24`. -/
lemma sum_univ_twentyfour {M : Type} [AddCommMonoid M] (f : Fin 24 → M) :
    ∑ i, f i = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 + f 11 + f 12 + f 13 + f 14 + f 15 + f 16 + f 17 + f 18 + f 19 + f 20 + f 21 + f 22 + f 23 := by
  rw [Fin.sum_univ_castSucc,
    SafeAgents.Rough.Cap4.TwentyThreeTwoMergeM6.sum_univ_twentythree]
  rfl

/-- The symmetric twenty-four-entry menu `(1, r, ..., r)`. -/
noncomputable def TwentyFourQOfTwo (r : ℝ) : Fin 24 → ℝ :=
  fun i => if i = 0 then 1 else r

lemma TwentyFourQOfTwo_pos {r : ℝ} (hr : 0 < r) : ∀ i, 0 < TwentyFourQOfTwo r i := by
  intro i
  fin_cases i <;> norm_num [TwentyFourQOfTwo, hr]

noncomputable def symDenTwentyFourTwo (r : ℝ) : ℝ := (r ^ 2 + 23) * (r + 23)
noncomputable def symZeroTwentyFourTwo (r : ℝ) : ℝ :=
  (r ^ 3 + 46 * r ^ 2 - 23 * r) / symDenTwentyFourTwo r
noncomputable def symOtherTwentyFourTwo (r : ℝ) : ℝ :=
  (-r ^ 2 + 2 * r + 23) / symDenTwentyFourTwo r
noncomputable def symValueTwentyFourTwo (r : ℝ) : ℝ :=
  (r ^ 3 + 69 * r ^ 2 - 69 * r - 529) / symDenTwentyFourTwo r

lemma symDenTwentyFourTwo_pos {r : ℝ} (hr : 0 < r) : 0 < symDenTwentyFourTwo r := by
  unfold symDenTwentyFourTwo
  positivity

set_option maxHeartbeats 2000000 in
/-- Exact formula for the exponent-two coefficients of the symmetric menu. -/
lemma menuCoeff_TwentyFourQOfTwo_apply {r : ℝ} (hr : 0 < r) (a : Fin 24) :
    menuCoeff (Finset.univ : Finset (Fin 24)) 2 (TwentyFourQOfTwo r) a =
      if a = 0 then symZeroTwentyFourTwo r else symOtherTwentyFourTwo r := by
  fin_cases a <;>
    norm_num [TwentyFourQOfTwo, symZeroTwentyFourTwo, symOtherTwentyFourTwo,
      symDenTwentyFourTwo, menuCoeff, menuDenWeight, menuNumWeight,
      sum_univ_twentyfour, Real.rpow_neg, Real.rpow_neg_one,
      Real.rpow_natCast] <;>
    field_simp [hr.ne'] <;> ring

/-- In the one-positive/23-negative sign regime, the absolute sum is
`symValueTwentyFourTwo`. -/
lemma coeffSum_TwentyFourQOfTwo_of_six_le {r : ℝ} (hr : 6 ≤ r) :
    (∑ a : Fin 24, |menuCoeff (Finset.univ : Finset (Fin 24)) 2
      (TwentyFourQOfTwo r) a|) = symValueTwentyFourTwo r := by
  have hr0 : 0 < r := by linarith
  have hD := symDenTwentyFourTwo_pos hr0
  have hzeroNum : 0 ≤ r ^ 3 + 46 * r ^ 2 - 23 * r := by
    rw [show r ^ 3 + 46 * r ^ 2 - 23 * r =
      r * (r ^ 2 + 46 * r - 23) by ring]
    exact mul_nonneg hr0.le (by nlinarith [sq_nonneg (r - 6), hr])
  have hotherNum : -r ^ 2 + 2 * r + 23 ≤ 0 := by
    have hnon : 0 ≤ (r - 6) * (r + 4) := mul_nonneg (by linarith) (by linarith)
    nlinarith
  have hzero : 0 ≤ symZeroTwentyFourTwo r := div_nonneg hzeroNum hD.le
  have hother : symOtherTwentyFourTwo r ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg hotherNum hD.le
  have h0abs : |menuCoeff (Finset.univ : Finset (Fin 24)) 2
      (TwentyFourQOfTwo r) 0| = symZeroTwentyFourTwo r := by
    rw [menuCoeff_TwentyFourQOfTwo_apply hr0 0]
    simp [abs_of_nonneg hzero]
  have hotherAbs : ∀ a ∈ (Finset.univ.erase (0 : Fin 24)),
      |menuCoeff (Finset.univ : Finset (Fin 24)) 2 (TwentyFourQOfTwo r) a| =
        -symOtherTwentyFourTwo r := by
    intro a ha
    have ha0 : a ≠ 0 := (Finset.mem_erase.mp ha).1
    rw [menuCoeff_TwentyFourQOfTwo_apply hr0 a]
    simp [ha0, abs_of_nonpos hother]
  have hsplit : (∑ a : Fin 24, |menuCoeff (Finset.univ : Finset (Fin 24)) 2
      (TwentyFourQOfTwo r) a|) =
      |menuCoeff (Finset.univ : Finset (Fin 24)) 2 (TwentyFourQOfTwo r) 0| +
        ∑ a ∈ (Finset.univ.erase (0 : Fin 24)),
          |menuCoeff (Finset.univ : Finset (Fin 24)) 2 (TwentyFourQOfTwo r) a| := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin 24))]
  rw [hsplit, h0abs, Finset.sum_congr rfl hotherAbs, Finset.sum_const]
  simp only [nsmul_eq_mul]
  have hcard : ((Finset.univ.erase (0 : Fin 24)).card : ℝ) = 23 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _)]
    norm_num
  rw [hcard]
  unfold symValueTwentyFourTwo symZeroTwentyFourTwo symOtherTwentyFourTwo
  field_simp [hD.ne']
  ring

/-- Every point in the symmetric sign regime lower-bounds every sharp
constant with budget at least 24. -/
theorem TwentyFourQOfTwo_le_sharpMenuConstant {K : ℕ} (hK : 24 ≤ K)
    {r : ℝ} (hr : 6 ≤ r) :
    symValueTwentyFourTwo r ≤ sharpMenuConstant K 2 := by
  apply le_sharpMenuConstant_of_lowerBound (by norm_num : (1 : ℝ) ≤ 2)
  intro d hd
  have h24 : MenuMeanBound (Fin 24) 24 2 d :=
    SafeAgents.Rough.MenuNormalize.menuMeanBound_of_embedding (Fin.castLEEmb hK)
      (SafeAgents.Rough.MenuNormalize.menuMeanBound_mono_budget hK (hd (Fin K)))
  have hle := SafeAgents.Rough.Cap3.Bridge.coeffSum_le_of_menuMeanBound
    (t := (Finset.univ : Finset (Fin 24))) (by exact ⟨0, by simp⟩) (by simp)
    (q := TwentyFourQOfTwo r) (fun a _ => TwentyFourQOfTwo_pos (by linarith) a) h24
  rwa [coeffSum_TwentyFourQOfTwo_of_six_le hr] at hle

/-- The rational symmetric ratio `23 / scalarCenterTwentyFour`. -/
noncomputable def witnessRTwentyFour : ℝ := (230000000000000000000000000000000000000000 / 12742313655214767515198153753827703701273)

/-- Exact absolute-coefficient-sum value at `witnessRTwentyFour`. -/
noncomputable def witnessValueTwentyFour : ℝ := (103982041902266242477545193281432482773635533149046783533249008731094428238401665898694131314993214239013076133340165166583 / 55999912579952164080114504567743173198402382094954348080902319967460791289161923521305868685006785760986923866659834833417)

lemma witnessRTwentyFour_eq_23_div_scalarCenterTwentyFour :
    witnessRTwentyFour = 23 / scalarCenterTwentyFour := by
  norm_num [witnessRTwentyFour, scalarCenterTwentyFour]

lemma witnessRTwentyFour_six_le : 6 ≤ witnessRTwentyFour := by
  norm_num [witnessRTwentyFour]

lemma symValueTwentyFourTwo_witnessRTwentyFour :
    symValueTwentyFourTwo witnessRTwentyFour = witnessValueTwentyFour := by
  norm_num [symValueTwentyFourTwo, symDenTwentyFourTwo, witnessRTwentyFour,
    witnessValueTwentyFour]

lemma coeffSum_witnessRTwentyFour :
    (∑ a : Fin 24, |menuCoeff (Finset.univ : Finset (Fin 24)) 2
      (TwentyFourQOfTwo witnessRTwentyFour) a|) = witnessValueTwentyFour := by
  rw [coeffSum_TwentyFourQOfTwo_of_six_le witnessRTwentyFour_six_le]
  exact symValueTwentyFourTwo_witnessRTwentyFour

theorem witnessValueTwentyFour_le_sharpMenuConstant {K : ℕ} (hK : 24 ≤ K) :
    witnessValueTwentyFour ≤ sharpMenuConstant K 2 := by
  have h := TwentyFourQOfTwo_le_sharpMenuConstant hK
    (r := witnessRTwentyFour) witnessRTwentyFour_six_le
  rwa [symValueTwentyFourTwo_witnessRTwentyFour] at h

/-- Near-optimal exact rational bracket for the twenty-four-entry sharp constant. -/
theorem sharpMenuConstant_twentyfour_two_bracket :
    witnessValueTwentyFour ≤ sharpMenuConstant 24 2 ∧
      sharpMenuConstant 24 2 ≤ TwentyFourCap :=
  ⟨witnessValueTwentyFour_le_sharpMenuConstant (by norm_num),
    sharpMenuConstant_twentyfour_two_le_twentyFourCap⟩

lemma twentyfour_two_bracket_width_lt_1e34 :
    0 < TwentyFourCap - witnessValueTwentyFour ∧
      TwentyFourCap - witnessValueTwentyFour < 1 / 10 ^ 34 := by
  constructor <;> norm_num [TwentyFourCap, witnessValueTwentyFour]

lemma twentyfour_two_bracket_width_lt_1e30 :
    0 < TwentyFourCap - witnessValueTwentyFour ∧
      TwentyFourCap - witnessValueTwentyFour < 1 / 10 ^ 30 := by
  have h := twentyfour_two_bracket_width_lt_1e34
  exact ⟨h.1, lt_trans h.2 (by norm_num)⟩

lemma twentyfour_two_bracket_width_lt_1e20 :
    0 < TwentyFourCap - witnessValueTwentyFour ∧
      TwentyFourCap - witnessValueTwentyFour < 1 / 10 ^ 20 := by
  have h := twentyfour_two_bracket_width_lt_1e30
  exact ⟨h.1, lt_trans h.2 (by norm_num)⟩

end SafeAgents.Rough.Cap4.TwentyFourTwoMergeM1
