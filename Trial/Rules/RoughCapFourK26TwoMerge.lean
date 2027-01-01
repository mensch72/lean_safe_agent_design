import Trial.Rules.RoughCapFourK25TwoMerge

/-!
# Twenty-six-entry exponent-two cap by merging negative coefficients

For at most twenty-six entries there are at most twenty-five negative
coefficients.  Cauchy--Schwarz and the general normalized merge reduce the
absolute coefficient sum to `50 / (25 + X²) - 1 / (1 + X)`.  The exact
square-plus-nonnegative-linear certificate below bounds this scalar envelope.
A rational symmetric witness gives a sharp-constant bracket of width below
`10⁻³⁸`.

The maximizing critical point satisfies
`X⁴ - 100X³ - 150X² - 100X + 625 = 0`.  The rational center used below is a
40-digit truncation of its relevant positive root; all subsequent constants
are exact rational numbers, and the certificate itself needs no numerical
approximation.
-/

namespace SafeAgents.Rough.Cap4.TwentySixTwoMergeM3

open scoped Real
open Finset Set
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.FiniteMenuCap
open SafeAgents.Rough.Cap3.SharpBudget
open SafeAgents.Rough.Cap3.Bridge

variable {A : Type} [DecidableEq A]

/-! ## Exponent-two upper bound for `K = 26` -/

/-- Positive scalar cap for the twenty-six-entry envelope. -/
noncomputable def TwentySixPosCap : ℝ := (14386584053959580833845328682240169155023 / 10000000000000000000000000000000000000000)

/-- Absolute-coefficient cap for twenty-six entries at exponent two. -/
noncomputable def TwentySixCap : ℝ := (9386584053959580833845328682240169155023 / 5000000000000000000000000000000000000000)

/-- Center of the square in the exact scalar certificate. -/
noncomputable def scalarCenterTwentySix : ℝ := (1655779601546632921470221831638081539571 / 1250000000000000000000000000000000000000)

/-- Linear factor multiplying the square in the scalar certificate. -/
noncomputable def scalarSquareLinearTwentySix : ℝ := (39062627446207075715737829239602167073345274675392965103657969686729542007915133 / 6250000000000000000000000000000000000000000000000000000000000000000000000000000)

/-- Remaining nonnegative linear coefficient in the scalar certificate. -/
noncomputable def scalarLinearCoeffTwentySix : ℝ := (32644419140042879105063219994223714722932100946011454477594192500189197647683829 / 15625000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)

/-- Remaining positive constant in the scalar certificate. -/
noncomputable def scalarConstantTwentySix : ℝ := (32516746553076529169878155549705996923864992857350962350844460710954075098768205719719438143420481024903930583146567547 / 9765625000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)

/-- Exact square-plus-nonnegative-linear certificate for the `n = 25` scalar
envelope.  Every coefficient on the right is nonnegative on `X ≥ 0`. -/
lemma normalized_twentysix_le_twentySixPosCap {X : ℝ} (hX : 0 ≤ X) :
    50 / (25 + X ^ 2) - 1 / (1 + X) ≤ TwentySixPosCap := by
  have hXden : 0 < 1 + X := by linarith
  have hXsqden : 0 < 25 + X ^ 2 := by positivity
  have hden : 0 < (25 + X ^ 2) * (1 + X) := mul_pos hXsqden hXden
  have hg : 50 / (25 + X ^ 2) - 1 / (1 + X) =
      (-X ^ 2 + 50 * X + 25) / ((25 + X ^ 2) * (1 + X)) := by
    field_simp [hXden.ne', hXsqden.ne']
    ring
  rw [hg, div_le_iff₀ hden]
  have hfac : 0 ≤ TwentySixPosCap * X + scalarSquareLinearTwentySix := by
    have hmul : 0 ≤ TwentySixPosCap * X :=
      mul_nonneg (by norm_num [TwentySixPosCap]) hX
    have hq : 0 ≤ scalarSquareLinearTwentySix := by
      norm_num [scalarSquareLinearTwentySix]
    linarith
  have hprod : 0 ≤ (TwentySixPosCap * X + scalarSquareLinearTwentySix) *
      (X - scalarCenterTwentySix) ^ 2 := mul_nonneg hfac (sq_nonneg _)
  have hlin : 0 ≤ scalarLinearCoeffTwentySix * X :=
    mul_nonneg (by norm_num [scalarLinearCoeffTwentySix]) hX
  have hconst : 0 ≤ scalarConstantTwentySix := by
    norm_num [scalarConstantTwentySix]
  have hid : TwentySixPosCap * ((25 + X ^ 2) * (1 + X)) -
      (-X ^ 2 + 50 * X + 25) =
      (TwentySixPosCap * X + scalarSquareLinearTwentySix) *
          (X - scalarCenterTwentySix) ^ 2 +
        scalarLinearCoeffTwentySix * X + scalarConstantTwentySix := by
    simp only [TwentySixPosCap, scalarSquareLinearTwentySix, scalarCenterTwentySix,
      scalarLinearCoeffTwentySix, scalarConstantTwentySix]
    ring
  have hP : 0 ≤ TwentySixPosCap * ((25 + X ^ 2) * (1 + X)) -
      (-X ^ 2 + 50 * X + 25) := by
    rw [hid]
    exact add_nonneg (add_nonneg hprod hlin) hconst
  linarith

/-- Cauchy reduction for the twenty-six-entry scalar envelope. -/
lemma normalized_twentysix_le_twentySixPosCap_of_sq_sum_le {X Y : ℝ}
    (hX : 0 ≤ X) (hXY : X ^ 2 ≤ 25 * Y) :
    2 / (1 + Y) - 1 / (1 + X) ≤ TwentySixPosCap := by
  have hY : 0 ≤ Y := by nlinarith [sq_nonneg X]
  have hYden : 0 < 1 + Y := by linarith
  have hXsqden : 0 < 25 + X ^ 2 := by positivity
  have hcompare : 2 / (1 + Y) ≤ 50 / (25 + X ^ 2) := by
    apply (div_le_div_iff₀ hYden hXsqden).2
    nlinarith
  exact (sub_le_sub_right hcompare (1 / (1 + X))).trans
    (normalized_twentysix_le_twentySixPosCap hX)

/-- Twenty-six-entry exponent-two absolute-coefficient cap. -/
lemma sum_abs_menuCoeff_two_le_twentySixCap {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 26) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) :
    (∑ a ∈ t, |SafeAgents.Rough.menuCoeff t 2 q a|) ≤ TwentySixCap := by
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
    (A := A) (t := t) 26 (by norm_num) ht hcard hp hpsum
    (c := TwentySixPosCap)
    (fun hX hXY => normalized_twentysix_le_twentySixPosCap_of_sq_sum_le hX hXY)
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
        2 * TwentySixPosCap - 1 := hbound
    _ = TwentySixCap := by norm_num [TwentySixPosCap, TwentySixCap]

/-- The twenty-six-entry cap packaged as a finite menu-mean bound. -/
lemma menuMeanBound_fin_twentysix_two_twentySixCap :
    MenuMeanBound (Fin 26) 26 2 TwentySixCap := by
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_two_le_twentySixCap ht hcard hq

/-- The twenty-six-entry cap uniformly over all action types. -/
lemma universalMenuBound_twentysix_two_twentySixCap :
    UniversalMenuBound 26 2 TwentySixCap := by
  classical
  intro Ar
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_two_le_twentySixCap ht hcard hq

/-- Upper bound for the sharp twenty-six-entry exponent-two constant. -/
lemma sharpMenuConstant_twentysix_two_le_twentySixCap :
    sharpMenuConstant 26 2 ≤ TwentySixCap :=
  sharpMenuConstant_le_of_bound (by norm_num) universalMenuBound_twentysix_two_twentySixCap


/-! ## A matching symmetric twenty-six-entry witness -/

/-- Expansion of a finite sum over `Fin 26`. -/
lemma sum_univ_twentysix {M : Type} [AddCommMonoid M] (f : Fin 26 → M) :
    ∑ i, f i = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 + f 11 + f 12 + f 13 + f 14 + f 15 + f 16 + f 17 + f 18 + f 19 + f 20 + f 21 + f 22 + f 23 + f 24 + f 25 := by
  rw [Fin.sum_univ_castSucc,
    SafeAgents.Rough.Cap4.TwentyFiveTwoMergeM6.sum_univ_twentyfive]
  rfl

/-- The symmetric twenty-six-entry menu `(1, r, ..., r)`. -/
noncomputable def TwentySixQOfTwo (r : ℝ) : Fin 26 → ℝ :=
  fun i => if i = 0 then 1 else r

lemma TwentySixQOfTwo_pos {r : ℝ} (hr : 0 < r) : ∀ i, 0 < TwentySixQOfTwo r i := by
  intro i
  fin_cases i <;> norm_num [TwentySixQOfTwo, hr]

noncomputable def symDenTwentySixTwo (r : ℝ) : ℝ := (r ^ 2 + 25) * (r + 25)
noncomputable def symZeroTwentySixTwo (r : ℝ) : ℝ :=
  (r ^ 3 + 50 * r ^ 2 - 25 * r) / symDenTwentySixTwo r
noncomputable def symOtherTwentySixTwo (r : ℝ) : ℝ :=
  (-r ^ 2 + 2 * r + 25) / symDenTwentySixTwo r
noncomputable def symValueTwentySixTwo (r : ℝ) : ℝ :=
  (r ^ 3 + 75 * r ^ 2 - 75 * r - 625) / symDenTwentySixTwo r

lemma symDenTwentySixTwo_pos {r : ℝ} (hr : 0 < r) : 0 < symDenTwentySixTwo r := by
  unfold symDenTwentySixTwo
  positivity

set_option maxHeartbeats 2000000 in
/-- Exact formula for the exponent-two coefficients of the symmetric menu. -/
lemma menuCoeff_TwentySixQOfTwo_apply {r : ℝ} (hr : 0 < r) (a : Fin 26) :
    menuCoeff (Finset.univ : Finset (Fin 26)) 2 (TwentySixQOfTwo r) a =
      if a = 0 then symZeroTwentySixTwo r else symOtherTwentySixTwo r := by
  fin_cases a <;>
    norm_num [TwentySixQOfTwo, symZeroTwentySixTwo, symOtherTwentySixTwo,
      symDenTwentySixTwo, menuCoeff, menuDenWeight, menuNumWeight,
      sum_univ_twentysix, Real.rpow_neg, Real.rpow_neg_one,
      Real.rpow_natCast] <;>
    field_simp [hr.ne'] <;> ring

/-- In the one-positive/25-negative sign regime, the absolute sum is
`symValueTwentySixTwo`. -/
lemma coeffSum_TwentySixQOfTwo_of_seven_le {r : ℝ} (hr : 7 ≤ r) :
    (∑ a : Fin 26, |menuCoeff (Finset.univ : Finset (Fin 26)) 2
      (TwentySixQOfTwo r) a|) = symValueTwentySixTwo r := by
  have hr0 : 0 < r := by linarith
  have hD := symDenTwentySixTwo_pos hr0
  have hzeroNum : 0 ≤ r ^ 3 + 50 * r ^ 2 - 25 * r := by
    rw [show r ^ 3 + 50 * r ^ 2 - 25 * r =
      r * (r ^ 2 + 50 * r - 25) by ring]
    exact mul_nonneg hr0.le (by nlinarith [sq_nonneg (r - 7), hr])
  have hotherNum : -r ^ 2 + 2 * r + 25 ≤ 0 := by
    have hnon : 0 ≤ (r - 7) * (r + 5) := mul_nonneg (by linarith) (by linarith)
    nlinarith
  have hzero : 0 ≤ symZeroTwentySixTwo r := div_nonneg hzeroNum hD.le
  have hother : symOtherTwentySixTwo r ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg hotherNum hD.le
  have h0abs : |menuCoeff (Finset.univ : Finset (Fin 26)) 2
      (TwentySixQOfTwo r) 0| = symZeroTwentySixTwo r := by
    rw [menuCoeff_TwentySixQOfTwo_apply hr0 0]
    simp [abs_of_nonneg hzero]
  have hotherAbs : ∀ a ∈ (Finset.univ.erase (0 : Fin 26)),
      |menuCoeff (Finset.univ : Finset (Fin 26)) 2 (TwentySixQOfTwo r) a| =
        -symOtherTwentySixTwo r := by
    intro a ha
    have ha0 : a ≠ 0 := (Finset.mem_erase.mp ha).1
    rw [menuCoeff_TwentySixQOfTwo_apply hr0 a]
    simp [ha0, abs_of_nonpos hother]
  have hsplit : (∑ a : Fin 26, |menuCoeff (Finset.univ : Finset (Fin 26)) 2
      (TwentySixQOfTwo r) a|) =
      |menuCoeff (Finset.univ : Finset (Fin 26)) 2 (TwentySixQOfTwo r) 0| +
        ∑ a ∈ (Finset.univ.erase (0 : Fin 26)),
          |menuCoeff (Finset.univ : Finset (Fin 26)) 2 (TwentySixQOfTwo r) a| := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin 26))]
  rw [hsplit, h0abs, Finset.sum_congr rfl hotherAbs, Finset.sum_const]
  simp only [nsmul_eq_mul]
  have hcard : ((Finset.univ.erase (0 : Fin 26)).card : ℝ) = 25 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _)]
    norm_num
  rw [hcard]
  unfold symValueTwentySixTwo symZeroTwentySixTwo symOtherTwentySixTwo
  field_simp [hD.ne']
  ring

/-- Every point in the symmetric sign regime lower-bounds every sharp
constant with budget at least 26. -/
theorem TwentySixQOfTwo_le_sharpMenuConstant {K : ℕ} (hK : 26 ≤ K)
    {r : ℝ} (hr : 7 ≤ r) :
    symValueTwentySixTwo r ≤ sharpMenuConstant K 2 := by
  apply le_sharpMenuConstant_of_lowerBound (by norm_num : (1 : ℝ) ≤ 2)
  intro d hd
  have h26 : MenuMeanBound (Fin 26) 26 2 d :=
    SafeAgents.Rough.MenuNormalize.menuMeanBound_of_embedding (Fin.castLEEmb hK)
      (SafeAgents.Rough.MenuNormalize.menuMeanBound_mono_budget hK (hd (Fin K)))
  have hle := SafeAgents.Rough.Cap3.Bridge.coeffSum_le_of_menuMeanBound
    (t := (Finset.univ : Finset (Fin 26))) (by exact ⟨0, by simp⟩) (by simp)
    (q := TwentySixQOfTwo r) (fun a _ => TwentySixQOfTwo_pos (by linarith) a) h26
  rwa [coeffSum_TwentySixQOfTwo_of_seven_le hr] at hle

/-- The rational symmetric ratio `25 / scalarCenterTwentySix`. -/
noncomputable def witnessRTwentySix : ℝ := (31250000000000000000000000000000000000000 / 1655779601546632921470221831638081539571)

/-- Exact absolute-coefficient-sum value at `witnessRTwentySix`. -/
noncomputable def witnessValueTwentySix : ℝ := (228044278785405589788548373555203704043265047866344935502348621472040025130554024628780975543232267201697672555169533589 / 121473518734010987984899627572302903104937776616368019660356635527601730772285872871219024456767732798302327444830466411)

lemma witnessRTwentySix_eq_25_div_scalarCenterTwentySix :
    witnessRTwentySix = 25 / scalarCenterTwentySix := by
  norm_num [witnessRTwentySix, scalarCenterTwentySix]

lemma witnessRTwentySix_seven_le : 7 ≤ witnessRTwentySix := by
  norm_num [witnessRTwentySix]

lemma symValueTwentySixTwo_witnessRTwentySix :
    symValueTwentySixTwo witnessRTwentySix = witnessValueTwentySix := by
  norm_num [symValueTwentySixTwo, symDenTwentySixTwo, witnessRTwentySix,
    witnessValueTwentySix]

lemma coeffSum_witnessRTwentySix :
    (∑ a : Fin 26, |menuCoeff (Finset.univ : Finset (Fin 26)) 2
      (TwentySixQOfTwo witnessRTwentySix) a|) = witnessValueTwentySix := by
  rw [coeffSum_TwentySixQOfTwo_of_seven_le witnessRTwentySix_seven_le]
  exact symValueTwentySixTwo_witnessRTwentySix

theorem witnessValueTwentySix_le_sharpMenuConstant {K : ℕ} (hK : 26 ≤ K) :
    witnessValueTwentySix ≤ sharpMenuConstant K 2 := by
  have h := TwentySixQOfTwo_le_sharpMenuConstant hK
    (r := witnessRTwentySix) witnessRTwentySix_seven_le
  rwa [symValueTwentySixTwo_witnessRTwentySix] at h

/-- Near-optimal exact rational bracket for the twenty-six-entry sharp constant. -/
theorem sharpMenuConstant_twentysix_two_bracket :
    witnessValueTwentySix ≤ sharpMenuConstant 26 2 ∧
      sharpMenuConstant 26 2 ≤ TwentySixCap :=
  ⟨witnessValueTwentySix_le_sharpMenuConstant (by norm_num),
    sharpMenuConstant_twentysix_two_le_twentySixCap⟩

lemma twentysix_two_bracket_width_lt_1e38 :
    0 < TwentySixCap - witnessValueTwentySix ∧
      TwentySixCap - witnessValueTwentySix < 1 / 10 ^ 38 := by
  constructor <;> norm_num [TwentySixCap, witnessValueTwentySix]

lemma twentysix_two_bracket_width_lt_1e34 :
    0 < TwentySixCap - witnessValueTwentySix ∧
      TwentySixCap - witnessValueTwentySix < 1 / 10 ^ 34 := by
  have h := twentysix_two_bracket_width_lt_1e38
  exact ⟨h.1, lt_trans h.2 (by norm_num)⟩

lemma twentysix_two_bracket_width_lt_1e20 :
    0 < TwentySixCap - witnessValueTwentySix ∧
      TwentySixCap - witnessValueTwentySix < 1 / 10 ^ 20 := by
  have h := twentysix_two_bracket_width_lt_1e34
  exact ⟨h.1, lt_trans h.2 (by norm_num)⟩

end SafeAgents.Rough.Cap4.TwentySixTwoMergeM3
