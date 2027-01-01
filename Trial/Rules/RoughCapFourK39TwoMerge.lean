import Trial.Rules.RoughCapFourK38TwoMerge

/-!
# Thirty-nine-entry exponent-two cap by merging negative coefficients

For at most thirty-nine entries there are at most thirty-eight negative
coefficients.  Cauchy--Schwarz and the general normalized merge reduce the
absolute coefficient sum to `76 / (38 + X²) - 1 / (1 + X)`.  The exact
square-plus-nonnegative-linear certificate below bounds this scalar envelope.
A rational symmetric witness gives a sharp-constant bracket of width below
`10⁻⁴⁹`.

The maximizing critical point satisfies
`X⁴ - 152X³ - 228X² - 152X + 1444 = 0`.  The rational center used below is a
50-digit truncation of its relevant positive root; all subsequent constants
are exact rational numbers, and the certificate itself needs no numerical
approximation.
-/

namespace SafeAgents.Rough.Cap4.ThirtyNineTwoMergeM10

open scoped Real
open Finset Set
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.FiniteMenuCap
open SafeAgents.Rough.Cap3.SharpBudget
open SafeAgents.Rough.Cap3.Bridge

variable {A : Type} [DecidableEq A]

/-! ## Exponent-two upper bound for `K = 39` -/

/-- Positive scalar cap for the thirty-nine-entry envelope. -/
noncomputable def ThirtyNinePosCap : ℝ := (74457594981787726702662504792492975155253477943623 / 50000000000000000000000000000000000000000000000000)

/-- Absolute-coefficient cap for thirty-nine entries at exponent two. -/
noncomputable def ThirtyNineCap : ℝ := (49457594981787726702662504792492975155253477943623 / 25000000000000000000000000000000000000000000000000)

/-- Center of the square in the exact scalar certificate. -/
noncomputable def scalarCenterThirtyNine : ℝ := (160053200141108064919888486802528726824454504365451 / 100000000000000000000000000000000000000000000000000)

/-- Linear factor multiplying the square in the scalar certificate. -/
noncomputable def scalarSquareLinearThirtyNine : ℝ := (18140056100735020861088573404404563498579876093556668101401838542268114479973045430045179195966968973 / 2500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)

/-- Remaining nonnegative linear coefficient in the scalar certificate. -/
noncomputable def scalarLinearCoeffThirtyNine : ℝ := (43144102738984389007831799275121674331307339722570168649962792850772143045489122176156090287510455469 / 500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)

/-- Remaining positive constant in the scalar certificate. -/
noncomputable def scalarConstantThirtyNine : ℝ := (4397479958458014669220806511458737189141549831846574625245184666729023185573996881278204319546592597794734388723897189539738431272209398610178054132827 / 25000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)

/-- Exact square-plus-nonnegative-linear certificate for the `n = 38` scalar
envelope.  Every coefficient on the right is nonnegative on `X ≥ 0`. -/
lemma normalized_thirtynine_le_thirtyNinePosCap {X : ℝ} (hX : 0 ≤ X) :
    76 / (38 + X ^ 2) - 1 / (1 + X) ≤ ThirtyNinePosCap := by
  have hXden : 0 < 1 + X := by linarith
  have hXsqden : 0 < 38 + X ^ 2 := by positivity
  have hden : 0 < (38 + X ^ 2) * (1 + X) := mul_pos hXsqden hXden
  have hg : 76 / (38 + X ^ 2) - 1 / (1 + X) =
      (-X ^ 2 + 76 * X + 38) / ((38 + X ^ 2) * (1 + X)) := by
    field_simp [hXden.ne', hXsqden.ne']
    ring
  rw [hg, div_le_iff₀ hden]
  have hfac : 0 ≤ ThirtyNinePosCap * X + scalarSquareLinearThirtyNine := by
    have hmul : 0 ≤ ThirtyNinePosCap * X :=
      mul_nonneg (by norm_num [ThirtyNinePosCap]) hX
    have hq : 0 ≤ scalarSquareLinearThirtyNine := by
      norm_num [scalarSquareLinearThirtyNine]
    linarith
  have hprod : 0 ≤ (ThirtyNinePosCap * X + scalarSquareLinearThirtyNine) *
      (X - scalarCenterThirtyNine) ^ 2 := mul_nonneg hfac (sq_nonneg _)
  have hlin : 0 ≤ scalarLinearCoeffThirtyNine * X :=
    mul_nonneg (by norm_num [scalarLinearCoeffThirtyNine]) hX
  have hconst : 0 ≤ scalarConstantThirtyNine := by
    norm_num [scalarConstantThirtyNine]
  have hid : ThirtyNinePosCap * ((38 + X ^ 2) * (1 + X)) -
      (-X ^ 2 + 76 * X + 38) =
      (ThirtyNinePosCap * X + scalarSquareLinearThirtyNine) *
          (X - scalarCenterThirtyNine) ^ 2 +
        scalarLinearCoeffThirtyNine * X + scalarConstantThirtyNine := by
    simp only [ThirtyNinePosCap, scalarSquareLinearThirtyNine, scalarCenterThirtyNine,
      scalarLinearCoeffThirtyNine, scalarConstantThirtyNine]
    ring
  have hP : 0 ≤ ThirtyNinePosCap * ((38 + X ^ 2) * (1 + X)) -
      (-X ^ 2 + 76 * X + 38) := by
    rw [hid]
    exact add_nonneg (add_nonneg hprod hlin) hconst
  linarith

/-- Cauchy reduction for the thirty-nine-entry scalar envelope. -/
lemma normalized_thirtynine_le_thirtyNinePosCap_of_sq_sum_le {X Y : ℝ}
    (hX : 0 ≤ X) (hXY : X ^ 2 ≤ 38 * Y) :
    2 / (1 + Y) - 1 / (1 + X) ≤ ThirtyNinePosCap := by
  have hY : 0 ≤ Y := by nlinarith [sq_nonneg X]
  have hYden : 0 < 1 + Y := by linarith
  have hXsqden : 0 < 38 + X ^ 2 := by positivity
  have hcompare : 2 / (1 + Y) ≤ 76 / (38 + X ^ 2) := by
    apply (div_le_div_iff₀ hYden hXsqden).2
    nlinarith
  exact (sub_le_sub_right hcompare (1 / (1 + X))).trans
    (normalized_thirtynine_le_thirtyNinePosCap hX)

/-- Thirty-nine-entry exponent-two absolute-coefficient cap. -/
lemma sum_abs_menuCoeff_two_le_thirtyNineCap {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 39) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) :
    (∑ a ∈ t, |SafeAgents.Rough.menuCoeff t 2 q a|) ≤ ThirtyNineCap := by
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
    (A := A) (t := t) 39 (by norm_num) ht hcard hp hpsum
    (c := ThirtyNinePosCap)
    (fun hX hXY => normalized_thirtynine_le_thirtyNinePosCap_of_sq_sum_le hX hXY)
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
        2 * ThirtyNinePosCap - 1 := hbound
    _ = ThirtyNineCap := by norm_num [ThirtyNinePosCap, ThirtyNineCap]

/-- The thirty-nine-entry cap packaged as a finite menu-mean bound. -/
lemma menuMeanBound_fin_thirtynine_two_thirtyNineCap :
    MenuMeanBound (Fin 39) 39 2 ThirtyNineCap := by
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_two_le_thirtyNineCap ht hcard hq

/-- The thirty-nine-entry cap uniformly over all action types. -/
lemma universalMenuBound_thirtynine_two_thirtyNineCap :
    UniversalMenuBound 39 2 ThirtyNineCap := by
  classical
  intro Ar
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_two_le_thirtyNineCap ht hcard hq

/-- Upper bound for the sharp thirty-nine-entry exponent-two constant. -/
lemma sharpMenuConstant_thirtynine_two_le_thirtyNineCap :
    sharpMenuConstant 39 2 ≤ ThirtyNineCap :=
  sharpMenuConstant_le_of_bound (by norm_num) universalMenuBound_thirtynine_two_thirtyNineCap


/-! ## A matching symmetric thirty-nine-entry witness -/

/-- Expansion of a finite sum over `Fin 39`. -/
lemma sum_univ_thirtynine {M : Type} [AddCommMonoid M] (f : Fin 39 → M) :
    ∑ i, f i = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 + f 11 + f 12 + f 13 + f 14 + f 15 + f 16 + f 17 + f 18 + f 19 + f 20 + f 21 + f 22 + f 23 + f 24 + f 25 + f 26 + f 27 + f 28 + f 29 + f 30 + f 31 + f 32 + f 33 + f 34 + f 35 + f 36 + f 37 + f 38 := by
  rw [Fin.sum_univ_castSucc,
    SafeAgents.Rough.Cap4.ThirtyEightTwoMergeM7.sum_univ_thirtyeight
      (fun i : Fin 38 => f i.castSucc)]
  rfl


/-- The symmetric thirty-nine-entry menu `(1, r, ..., r)`. -/
noncomputable def ThirtyNineQOfTwo (r : ℝ) : Fin 39 → ℝ :=
  fun i => if i = 0 then 1 else r

lemma ThirtyNineQOfTwo_pos {r : ℝ} (hr : 0 < r) : ∀ i, 0 < ThirtyNineQOfTwo r i := by
  intro i
  fin_cases i <;> norm_num [ThirtyNineQOfTwo, hr]

noncomputable def symDenThirtyNine (r : ℝ) : ℝ := (r ^ 2 + 38) * (r + 38)
noncomputable def symZeroThirtyNine (r : ℝ) : ℝ :=
  (r ^ 3 + 76 * r ^ 2 - 38 * r) / symDenThirtyNine r
noncomputable def symOtherThirtyNine (r : ℝ) : ℝ :=
  (-r ^ 2 + 2 * r + 38) / symDenThirtyNine r
noncomputable def symValueThirtyNine (r : ℝ) : ℝ :=
  (r ^ 3 + 114 * r ^ 2 - 114 * r - 1444) / symDenThirtyNine r

lemma symDenThirtyNine_pos {r : ℝ} (hr : 0 < r) : 0 < symDenThirtyNine r := by
  unfold symDenThirtyNine
  positivity

set_option maxHeartbeats 8000000 in
/-- Exact formula for the exponent-two coefficients of the symmetric menu. -/
lemma menuCoeff_ThirtyNineQOfTwo_apply {r : ℝ} (hr : 0 < r) (a : Fin 39) :
    menuCoeff (Finset.univ : Finset (Fin 39)) 2 (ThirtyNineQOfTwo r) a =
      if a = 0 then symZeroThirtyNine r else symOtherThirtyNine r := by
  fin_cases a <;>
    norm_num [ThirtyNineQOfTwo, symZeroThirtyNine, symOtherThirtyNine,
      symDenThirtyNine, menuCoeff, menuDenWeight, menuNumWeight,
      sum_univ_thirtynine, Real.rpow_neg, Real.rpow_neg_one,
      Real.rpow_natCast] <;>
    field_simp [hr.ne'] <;> ring

/-- In the one-positive/38-negative sign regime, the absolute sum is
`symValueThirtyNine`. -/
lemma coeffSum_ThirtyNineQOfTwo_of_eight_le {r : ℝ} (hr : 8 ≤ r) :
    (∑ a : Fin 39, |menuCoeff (Finset.univ : Finset (Fin 39)) 2
      (ThirtyNineQOfTwo r) a|) = symValueThirtyNine r := by
  have hr0 : 0 < r := by linarith
  have hD := symDenThirtyNine_pos hr0
  have hzeroNum : 0 ≤ r ^ 3 + 76 * r ^ 2 - 38 * r := by
    have hfac : 0 ≤ r * (r ^ 2 + 76 * r - 38) := by
      apply mul_nonneg hr0.le
      nlinarith [sq_nonneg r, hr]
    nlinarith [hfac]
  have hotherNum : -r ^ 2 + 2 * r + 38 ≤ 0 := by
    have hnon : 0 ≤ (r - 8) * (r + 6) :=
      mul_nonneg (by linarith) (by linarith)
    nlinarith [hnon]
  have hzero : 0 ≤ symZeroThirtyNine r := div_nonneg hzeroNum hD.le
  have hother : symOtherThirtyNine r ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg hotherNum hD.le
  have h0abs : |menuCoeff (Finset.univ : Finset (Fin 39)) 2
      (ThirtyNineQOfTwo r) 0| = symZeroThirtyNine r := by
    rw [menuCoeff_ThirtyNineQOfTwo_apply hr0 0]
    simp [abs_of_nonneg hzero]
  have hotherAbs : ∀ a ∈ (Finset.univ.erase (0 : Fin 39)),
      |menuCoeff (Finset.univ : Finset (Fin 39)) 2 (ThirtyNineQOfTwo r) a| =
        -symOtherThirtyNine r := by
    intro a ha
    have ha0 : a ≠ 0 := (Finset.mem_erase.mp ha).1
    rw [menuCoeff_ThirtyNineQOfTwo_apply hr0 a]
    simp [ha0, abs_of_nonpos hother]
  have hsplit : (∑ a : Fin 39, |menuCoeff (Finset.univ : Finset (Fin 39)) 2
      (ThirtyNineQOfTwo r) a|) =
      |menuCoeff (Finset.univ : Finset (Fin 39)) 2 (ThirtyNineQOfTwo r) 0| +
        ∑ a ∈ (Finset.univ.erase (0 : Fin 39)),
          |menuCoeff (Finset.univ : Finset (Fin 39)) 2 (ThirtyNineQOfTwo r) a| := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin 39))]
  rw [hsplit, h0abs, Finset.sum_congr rfl hotherAbs, Finset.sum_const]
  simp only [nsmul_eq_mul]
  have hcard : ((Finset.univ.erase (0 : Fin 39)).card : ℝ) = 38 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _)]
    norm_num
  rw [hcard]
  unfold symValueThirtyNine symZeroThirtyNine symOtherThirtyNine
  field_simp [hD.ne']
  ring

/-- Every point in the symmetric sign regime lower-bounds every sharp
constant with budget at least 39. -/
theorem ThirtyNineQOfTwo_le_sharpMenuConstant {K : ℕ} (hK : 39 ≤ K)
    {r : ℝ} (hr : 8 ≤ r) :
    symValueThirtyNine r ≤ sharpMenuConstant K 2 := by
  apply le_sharpMenuConstant_of_lowerBound (by norm_num : (1 : ℝ) ≤ 2)
  intro d hd
  have h39 : MenuMeanBound (Fin 39) 39 2 d :=
    SafeAgents.Rough.MenuNormalize.menuMeanBound_of_embedding (Fin.castLEEmb hK)
      (SafeAgents.Rough.MenuNormalize.menuMeanBound_mono_budget hK (hd (Fin K)))
  have hle := SafeAgents.Rough.Cap3.Bridge.coeffSum_le_of_menuMeanBound
    (t := (Finset.univ : Finset (Fin 39))) (by exact ⟨0, by simp⟩) (by simp)
    (q := ThirtyNineQOfTwo r) (fun a _ => ThirtyNineQOfTwo_pos (by linarith) a) h39
  rwa [coeffSum_ThirtyNineQOfTwo_of_eight_le hr] at hle

/-- The rational symmetric ratio `38 / scalarCenterThirtyNine`. -/
noncomputable def witnessRThirtyNine : ℝ := (3800000000000000000000000000000000000000000000000000 / 160053200141108064919888486802528726824454504365451)

/-- Exact absolute-coefficient-sum value at `witnessRThirtyNine`. -/
noncomputable def witnessValueThirtyNine : ℝ := (69558484322910079856116369042966962649468589243705000318128386564658949647445664684707923038537796666235668981615226499798822179685170277892311482390383 / 35160668623557366723801579077164895913338816341375362512222338824311840689832276071336512827051374440364331018384773500201177820314829722107688517609617)

lemma witnessRThirtyNine_eq_38_div_scalarCenterThirtyNine :
    witnessRThirtyNine = 38 / scalarCenterThirtyNine := by
  norm_num [witnessRThirtyNine, scalarCenterThirtyNine]

lemma witnessRThirtyNine_eight_le : 8 ≤ witnessRThirtyNine := by
  norm_num [witnessRThirtyNine]

lemma symValueThirtyNine_witnessRThirtyNine :
    symValueThirtyNine witnessRThirtyNine = witnessValueThirtyNine := by
  norm_num [symValueThirtyNine, symDenThirtyNine, witnessRThirtyNine,
    witnessValueThirtyNine]

lemma coeffSum_witnessRThirtyNine :
    (∑ a : Fin 39, |menuCoeff (Finset.univ : Finset (Fin 39)) 2
      (ThirtyNineQOfTwo witnessRThirtyNine) a|) = witnessValueThirtyNine := by
  rw [coeffSum_ThirtyNineQOfTwo_of_eight_le witnessRThirtyNine_eight_le]
  exact symValueThirtyNine_witnessRThirtyNine

theorem witnessValueThirtyNine_le_sharpMenuConstant {K : ℕ} (hK : 39 ≤ K) :
    witnessValueThirtyNine ≤ sharpMenuConstant K 2 := by
  have h := ThirtyNineQOfTwo_le_sharpMenuConstant hK
    (r := witnessRThirtyNine) witnessRThirtyNine_eight_le
  rwa [symValueThirtyNine_witnessRThirtyNine] at h

/-- Near-optimal exact rational bracket for the thirty-nine-entry sharp constant. -/
theorem sharpMenuConstant_thirtynine_two_bracket :
    witnessValueThirtyNine ≤ sharpMenuConstant 39 2 ∧
      sharpMenuConstant 39 2 ≤ ThirtyNineCap :=
  ⟨witnessValueThirtyNine_le_sharpMenuConstant (by norm_num),
    sharpMenuConstant_thirtynine_two_le_thirtyNineCap⟩

lemma thirtynine_two_bracket_width_lt_1e50 :
    0 < ThirtyNineCap - witnessValueThirtyNine ∧
      ThirtyNineCap - witnessValueThirtyNine < 1 / 10 ^ 50 := by
  constructor <;> norm_num [ThirtyNineCap, witnessValueThirtyNine]

lemma thirtynine_two_bracket_width_lt_1e49 :
    0 < ThirtyNineCap - witnessValueThirtyNine ∧
      ThirtyNineCap - witnessValueThirtyNine < 1 / 10 ^ 49 := by
  constructor <;> norm_num [ThirtyNineCap, witnessValueThirtyNine]

lemma thirtynine_two_bracket_width_lt_1e48 :
    0 < ThirtyNineCap - witnessValueThirtyNine ∧
      ThirtyNineCap - witnessValueThirtyNine < 1 / 10 ^ 48 := by
  have h := thirtynine_two_bracket_width_lt_1e49
  exact ⟨h.1, lt_trans h.2 (by norm_num)⟩

lemma thirtynine_two_bracket_width_lt_1e47 :
    0 < ThirtyNineCap - witnessValueThirtyNine ∧
      ThirtyNineCap - witnessValueThirtyNine < 1 / 10 ^ 47 := by
  have h := thirtynine_two_bracket_width_lt_1e48
  exact ⟨h.1, lt_trans h.2 (by norm_num)⟩

lemma thirtynine_two_bracket_width_lt_1e46 :
    0 < ThirtyNineCap - witnessValueThirtyNine ∧
      ThirtyNineCap - witnessValueThirtyNine < 1 / 10 ^ 46 := by
  have h := thirtynine_two_bracket_width_lt_1e47
  exact ⟨h.1, lt_trans h.2 (by norm_num)⟩

lemma thirtynine_two_bracket_width_lt_1e43 :
    0 < ThirtyNineCap - witnessValueThirtyNine ∧
      ThirtyNineCap - witnessValueThirtyNine < 1 / 10 ^ 43 := by
  have h := thirtynine_two_bracket_width_lt_1e46
  exact ⟨h.1, lt_trans h.2 (by norm_num)⟩

lemma thirtynine_two_bracket_width_lt_1e34 :
    0 < ThirtyNineCap - witnessValueThirtyNine ∧
      ThirtyNineCap - witnessValueThirtyNine < 1 / 10 ^ 34 := by
  have h := thirtynine_two_bracket_width_lt_1e43
  exact ⟨h.1, lt_trans h.2 (by norm_num)⟩

lemma thirtynine_two_bracket_width_lt_1e20 :
    0 < ThirtyNineCap - witnessValueThirtyNine ∧
      ThirtyNineCap - witnessValueThirtyNine < 1 / 10 ^ 20 := by
  have h := thirtynine_two_bracket_width_lt_1e34
  exact ⟨h.1, lt_trans h.2 (by norm_num)⟩

end SafeAgents.Rough.Cap4.ThirtyNineTwoMergeM10
