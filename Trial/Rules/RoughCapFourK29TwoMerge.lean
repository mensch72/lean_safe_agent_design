import Trial.Rules.RoughCapFourK28TwoMerge

/-!
# Twenty-nine-entry exponent-two cap by merging negative coefficients

For at most twenty-nine entries there are at most twenty-eight negative
coefficients.  Cauchy--Schwarz and the general normalized merge reduce the
absolute coefficient sum to `56 / (28 + X²) - 1 / (1 + X)`.  The exact
square-plus-nonnegative-linear certificate below bounds this scalar envelope.
A rational symmetric witness gives a sharp-constant bracket of width below
`10⁻⁴³`.

The maximizing critical point satisfies
`X⁴ - 112X³ - 168X² - 112X + 784 = 0`.  The rational center used below is a
30-digit truncation of its relevant positive root; all subsequent constants
are exact rational numbers, and the certificate itself needs no numerical
approximation.
-/

namespace SafeAgents.Rough.Cap4.TwentyNineTwoMergeM3

open scoped Real
open Finset Set
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.FiniteMenuCap
open SafeAgents.Rough.Cap3.SharpBudget
open SafeAgents.Rough.Cap3.Bridge

variable {A : Type} [DecidableEq A]

/-! ## Exponent-two upper bound for `K = 29` -/

/-- Positive scalar cap for the twenty-nine-entry envelope. -/
noncomputable def TwentyNinePosCap : ℝ := (1452494655563193355763035311725972032923486961 / 1000000000000000000000000000000000000000000000)

/-- Absolute-coefficient cap for twenty-nine entries at exponent two. -/
noncomputable def TwentyNineCap : ℝ := (952494655563193355763035311725972032923486961 / 500000000000000000000000000000000000000000000)

/-- Center of the square in the exact scalar certificate. -/
noncomputable def scalarCenterTwentyNine : ℝ := (348865984491454669102399932401489825856568349 / 250000000000000000000000000000000000000000000)

/-- Linear factor multiplying the square in the scalar certificate. -/
noncomputable def scalarSquareLinearTwentyNine : ℝ := (813287809927028974033726352600492484950017299556994336236731486656447875023116694506797389 / 125000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)

/-- Remaining nonnegative linear coefficient in the scalar certificate. -/
noncomputable def scalarLinearCoeffTwentyNine : ℝ := (1555164201480980500594861794986744011908477187091724124458706438949798490604275201319722283 / 62500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)

/-- Remaining positive constant in the scalar certificate. -/
noncomputable def scalarConstantTwentyNine : ℝ := (227659055290231576442450540032736573172013667211683960440696685471800379274844674034960124535671052615670673050874718004550795970726411 / 7812500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)

/-- Exact square-plus-nonnegative-linear certificate for the `n = 28` scalar
envelope.  Every coefficient on the right is nonnegative on `X ≥ 0`. -/
lemma normalized_twentynine_le_twentyNinePosCap {X : ℝ} (hX : 0 ≤ X) :
    56 / (28 + X ^ 2) - 1 / (1 + X) ≤ TwentyNinePosCap := by
  have hXden : 0 < 1 + X := by linarith
  have hXsqden : 0 < 28 + X ^ 2 := by positivity
  have hden : 0 < (28 + X ^ 2) * (1 + X) := mul_pos hXsqden hXden
  have hg : 56 / (28 + X ^ 2) - 1 / (1 + X) =
      (-X ^ 2 + 56 * X + 28) / ((28 + X ^ 2) * (1 + X)) := by
    field_simp [hXden.ne', hXsqden.ne']
    ring
  rw [hg, div_le_iff₀ hden]
  have hfac : 0 ≤ TwentyNinePosCap * X + scalarSquareLinearTwentyNine := by
    have hmul : 0 ≤ TwentyNinePosCap * X :=
      mul_nonneg (by norm_num [TwentyNinePosCap]) hX
    have hq : 0 ≤ scalarSquareLinearTwentyNine := by
      norm_num [scalarSquareLinearTwentyNine]
    linarith
  have hprod : 0 ≤ (TwentyNinePosCap * X + scalarSquareLinearTwentyNine) *
      (X - scalarCenterTwentyNine) ^ 2 := mul_nonneg hfac (sq_nonneg _)
  have hlin : 0 ≤ scalarLinearCoeffTwentyNine * X :=
    mul_nonneg (by norm_num [scalarLinearCoeffTwentyNine]) hX
  have hconst : 0 ≤ scalarConstantTwentyNine := by
    norm_num [scalarConstantTwentyNine]
  have hid : TwentyNinePosCap * ((28 + X ^ 2) * (1 + X)) -
      (-X ^ 2 + 56 * X + 28) =
      (TwentyNinePosCap * X + scalarSquareLinearTwentyNine) *
          (X - scalarCenterTwentyNine) ^ 2 +
        scalarLinearCoeffTwentyNine * X + scalarConstantTwentyNine := by
    simp only [TwentyNinePosCap, scalarSquareLinearTwentyNine, scalarCenterTwentyNine,
      scalarLinearCoeffTwentyNine, scalarConstantTwentyNine]
    ring
  have hP : 0 ≤ TwentyNinePosCap * ((28 + X ^ 2) * (1 + X)) -
      (-X ^ 2 + 56 * X + 28) := by
    rw [hid]
    exact add_nonneg (add_nonneg hprod hlin) hconst
  linarith

/-- Cauchy reduction for the twenty-nine-entry scalar envelope. -/
lemma normalized_twentynine_le_twentyNinePosCap_of_sq_sum_le {X Y : ℝ}
    (hX : 0 ≤ X) (hXY : X ^ 2 ≤ 28 * Y) :
    2 / (1 + Y) - 1 / (1 + X) ≤ TwentyNinePosCap := by
  have hY : 0 ≤ Y := by nlinarith [sq_nonneg X]
  have hYden : 0 < 1 + Y := by linarith
  have hXsqden : 0 < 28 + X ^ 2 := by positivity
  have hcompare : 2 / (1 + Y) ≤ 56 / (28 + X ^ 2) := by
    apply (div_le_div_iff₀ hYden hXsqden).2
    nlinarith
  exact (sub_le_sub_right hcompare (1 / (1 + X))).trans
    (normalized_twentynine_le_twentyNinePosCap hX)

/-- Twenty-nine-entry exponent-two absolute-coefficient cap. -/
lemma sum_abs_menuCoeff_two_le_twentyNineCap {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 29) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) :
    (∑ a ∈ t, |SafeAgents.Rough.menuCoeff t 2 q a|) ≤ TwentyNineCap := by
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
    (A := A) (t := t) 29 (by norm_num) ht hcard hp hpsum
    (c := TwentyNinePosCap)
    (fun hX hXY => normalized_twentynine_le_twentyNinePosCap_of_sq_sum_le hX hXY)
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
        2 * TwentyNinePosCap - 1 := hbound
    _ = TwentyNineCap := by norm_num [TwentyNinePosCap, TwentyNineCap]

/-- The twenty-nine-entry cap packaged as a finite menu-mean bound. -/
lemma menuMeanBound_fin_twentynine_two_twentyNineCap :
    MenuMeanBound (Fin 29) 29 2 TwentyNineCap := by
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_two_le_twentyNineCap ht hcard hq

/-- The twenty-nine-entry cap uniformly over all action types. -/
lemma universalMenuBound_twentynine_two_twentyNineCap :
    UniversalMenuBound 29 2 TwentyNineCap := by
  classical
  intro Ar
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_two_le_twentyNineCap ht hcard hq

/-- Upper bound for the sharp twenty-nine-entry exponent-two constant. -/
lemma sharpMenuConstant_twentynine_two_le_twentyNineCap :
    sharpMenuConstant 29 2 ≤ TwentyNineCap :=
  sharpMenuConstant_le_of_bound (by norm_num) universalMenuBound_twentynine_two_twentyNineCap


/-! ## A matching symmetric twenty-nine-entry witness -/

/-- Expansion of a finite sum over `Fin 29`. -/
lemma sum_univ_twentynine {M : Type} [AddCommMonoid M] (f : Fin 29 → M) :
    ∑ i, f i = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 + f 11 + f 12 + f 13 + f 14 + f 15 + f 16 + f 17 + f 18 + f 19 + f 20 + f 21 + f 22 + f 23 + f 24 + f 25 + f 26 + f 27 + f 28 := by
  rw [Fin.sum_univ_castSucc,
    SafeAgents.Rough.Cap4.TwentyEightTwoMergeM6.sum_univ_twentyeight]
  rfl

/-- The symmetric twenty-nine-entry menu `(1, r, ..., r)`. -/
noncomputable def TwentyNineQOfTwo (r : ℝ) : Fin 29 → ℝ :=
  fun i => if i = 0 then 1 else r

lemma TwentyNineQOfTwo_pos {r : ℝ} (hr : 0 < r) : ∀ i, 0 < TwentyNineQOfTwo r i := by
  intro i
  fin_cases i <;> norm_num [TwentyNineQOfTwo, hr]

noncomputable def symDenTwentyNineTwo (r : ℝ) : ℝ := (r ^ 2 + 28) * (r + 28)
noncomputable def symZeroTwentyNineTwo (r : ℝ) : ℝ :=
  (r ^ 3 + 56 * r ^ 2 - 28 * r) / symDenTwentyNineTwo r
noncomputable def symOtherTwentyNineTwo (r : ℝ) : ℝ :=
  (-r ^ 2 + 2 * r + 28) / symDenTwentyNineTwo r
noncomputable def symValueTwentyNineTwo (r : ℝ) : ℝ :=
  (r ^ 3 + 84 * r ^ 2 - 84 * r - 784) / symDenTwentyNineTwo r

lemma symDenTwentyNineTwo_pos {r : ℝ} (hr : 0 < r) : 0 < symDenTwentyNineTwo r := by
  unfold symDenTwentyNineTwo
  positivity

set_option maxHeartbeats 4000000 in
/-- Exact formula for the exponent-two coefficients of the symmetric menu. -/
lemma menuCoeff_TwentyNineQOfTwo_apply {r : ℝ} (hr : 0 < r) (a : Fin 29) :
    menuCoeff (Finset.univ : Finset (Fin 29)) 2 (TwentyNineQOfTwo r) a =
      if a = 0 then symZeroTwentyNineTwo r else symOtherTwentyNineTwo r := by
  fin_cases a <;>
    norm_num [TwentyNineQOfTwo, symZeroTwentyNineTwo, symOtherTwentyNineTwo,
      symDenTwentyNineTwo, menuCoeff, menuDenWeight, menuNumWeight,
      sum_univ_twentynine, Real.rpow_neg, Real.rpow_neg_one,
      Real.rpow_natCast] <;>
    field_simp [hr.ne'] <;> ring

/-- In the one-positive/28-negative sign regime, the absolute sum is
`symValueTwentyNineTwo`. -/
lemma coeffSum_TwentyNineQOfTwo_of_seven_le {r : ℝ} (hr : 7 ≤ r) :
    (∑ a : Fin 29, |menuCoeff (Finset.univ : Finset (Fin 29)) 2
      (TwentyNineQOfTwo r) a|) = symValueTwentyNineTwo r := by
  have hr0 : 0 < r := by linarith
  have hD := symDenTwentyNineTwo_pos hr0
  have hzeroNum : 0 ≤ r ^ 3 + 56 * r ^ 2 - 28 * r := by
    rw [show r ^ 3 + 56 * r ^ 2 - 28 * r =
      r * ((r - 7) * (r + 63) + 413) by ring]
    have hfac : 0 ≤ (r - 7) * (r + 63) :=
      mul_nonneg (by linarith) (by linarith)
    exact mul_nonneg hr0.le (by linarith)
  have hotherNum : -r ^ 2 + 2 * r + 28 ≤ 0 := by
    have hnon : 0 ≤ (r - 7) * (r + 5) :=
      mul_nonneg (by linarith) (by linarith)
    nlinarith [hnon]
  have hzero : 0 ≤ symZeroTwentyNineTwo r := div_nonneg hzeroNum hD.le
  have hother : symOtherTwentyNineTwo r ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg hotherNum hD.le
  have h0abs : |menuCoeff (Finset.univ : Finset (Fin 29)) 2
      (TwentyNineQOfTwo r) 0| = symZeroTwentyNineTwo r := by
    rw [menuCoeff_TwentyNineQOfTwo_apply hr0 0]
    simp [abs_of_nonneg hzero]
  have hotherAbs : ∀ a ∈ (Finset.univ.erase (0 : Fin 29)),
      |menuCoeff (Finset.univ : Finset (Fin 29)) 2 (TwentyNineQOfTwo r) a| =
        -symOtherTwentyNineTwo r := by
    intro a ha
    have ha0 : a ≠ 0 := (Finset.mem_erase.mp ha).1
    rw [menuCoeff_TwentyNineQOfTwo_apply hr0 a]
    simp [ha0, abs_of_nonpos hother]
  have hsplit : (∑ a : Fin 29, |menuCoeff (Finset.univ : Finset (Fin 29)) 2
      (TwentyNineQOfTwo r) a|) =
      |menuCoeff (Finset.univ : Finset (Fin 29)) 2 (TwentyNineQOfTwo r) 0| +
        ∑ a ∈ (Finset.univ.erase (0 : Fin 29)),
          |menuCoeff (Finset.univ : Finset (Fin 29)) 2 (TwentyNineQOfTwo r) a| := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin 29))]
  rw [hsplit, h0abs, Finset.sum_congr rfl hotherAbs, Finset.sum_const]
  simp only [nsmul_eq_mul]
  have hcard : ((Finset.univ.erase (0 : Fin 29)).card : ℝ) = 28 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _)]
    norm_num
  rw [hcard]
  unfold symValueTwentyNineTwo symZeroTwentyNineTwo symOtherTwentyNineTwo
  field_simp [hD.ne']
  ring

/-- Every point in the symmetric sign regime lower-bounds every sharp
constant with budget at least 29. -/
theorem TwentyNineQOfTwo_le_sharpMenuConstant {K : ℕ} (hK : 29 ≤ K)
    {r : ℝ} (hr : 7 ≤ r) :
    symValueTwentyNineTwo r ≤ sharpMenuConstant K 2 := by
  apply le_sharpMenuConstant_of_lowerBound (by norm_num : (1 : ℝ) ≤ 2)
  intro d hd
  have h29 : MenuMeanBound (Fin 29) 29 2 d :=
    SafeAgents.Rough.MenuNormalize.menuMeanBound_of_embedding (Fin.castLEEmb hK)
      (SafeAgents.Rough.MenuNormalize.menuMeanBound_mono_budget hK (hd (Fin K)))
  have hle := SafeAgents.Rough.Cap3.Bridge.coeffSum_le_of_menuMeanBound
    (t := (Finset.univ : Finset (Fin 29))) (by exact ⟨0, by simp⟩) (by simp)
    (q := TwentyNineQOfTwo r) (fun a _ => TwentyNineQOfTwo_pos (by linarith) a) h29
  rwa [coeffSum_TwentyNineQOfTwo_of_seven_le hr] at hle

/-- The rational symmetric ratio `28 / scalarCenterTwentyNine`. -/
noncomputable def witnessRTwentyNine : ℝ := (7000000000000000000000000000000000000000000000 / 348865984491454669102399932401489825856568349)

/-- Exact absolute-coefficient-sum value at `witnessRTwentyNine`. -/
noncomputable def witnessValueTwentyNine : ℝ := (2135306214095735136966884743423476501218550926866447029854434955462612427232007109466580584204303953947972977802172161258030761112587451 / 1120901939776851601901347788316898343224747725645290271764892082713266515360589297279126515295696046052027022197827838741969238887412549)

lemma witnessRTwentyNine_eq_28_div_scalarCenterTwentyNine :
    witnessRTwentyNine = 28 / scalarCenterTwentyNine := by
  norm_num [witnessRTwentyNine, scalarCenterTwentyNine]

lemma witnessRTwentyNine_seven_le : 7 ≤ witnessRTwentyNine := by
  norm_num [witnessRTwentyNine]

lemma symValueTwentyNineTwo_witnessRTwentyNine :
    symValueTwentyNineTwo witnessRTwentyNine = witnessValueTwentyNine := by
  norm_num [symValueTwentyNineTwo, symDenTwentyNineTwo, witnessRTwentyNine,
    witnessValueTwentyNine]

lemma coeffSum_witnessRTwentyNine :
    (∑ a : Fin 29, |menuCoeff (Finset.univ : Finset (Fin 29)) 2
      (TwentyNineQOfTwo witnessRTwentyNine) a|) = witnessValueTwentyNine := by
  rw [coeffSum_TwentyNineQOfTwo_of_seven_le witnessRTwentyNine_seven_le]
  exact symValueTwentyNineTwo_witnessRTwentyNine

theorem witnessValueTwentyNine_le_sharpMenuConstant {K : ℕ} (hK : 29 ≤ K) :
    witnessValueTwentyNine ≤ sharpMenuConstant K 2 := by
  have h := TwentyNineQOfTwo_le_sharpMenuConstant hK
    (r := witnessRTwentyNine) witnessRTwentyNine_seven_le
  rwa [symValueTwentyNineTwo_witnessRTwentyNine] at h

/-- Near-optimal exact rational bracket for the twenty-nine-entry sharp constant. -/
theorem sharpMenuConstant_twentynine_two_bracket :
    witnessValueTwentyNine ≤ sharpMenuConstant 29 2 ∧
      sharpMenuConstant 29 2 ≤ TwentyNineCap :=
  ⟨witnessValueTwentyNine_le_sharpMenuConstant (by norm_num),
    sharpMenuConstant_twentynine_two_le_twentyNineCap⟩

lemma twentynine_two_bracket_width_lt_1e43 :
    0 < TwentyNineCap - witnessValueTwentyNine ∧
      TwentyNineCap - witnessValueTwentyNine < 1 / 10 ^ 43 := by
  constructor <;> norm_num [TwentyNineCap, witnessValueTwentyNine]

lemma twentynine_two_bracket_width_lt_1e34 :
    0 < TwentyNineCap - witnessValueTwentyNine ∧
      TwentyNineCap - witnessValueTwentyNine < 1 / 10 ^ 34 := by
  have h := twentynine_two_bracket_width_lt_1e43
  exact ⟨h.1, lt_trans h.2 (by norm_num)⟩

lemma twentynine_two_bracket_width_lt_1e20 :
    0 < TwentyNineCap - witnessValueTwentyNine ∧
      TwentyNineCap - witnessValueTwentyNine < 1 / 10 ^ 20 := by
  have h := twentynine_two_bracket_width_lt_1e34
  exact ⟨h.1, lt_trans h.2 (by norm_num)⟩

end SafeAgents.Rough.Cap4.TwentyNineTwoMergeM3
