import Trial.Rules.RoughCapFourK30TwoMerge

/-!
# Thirty-one-entry exponent-two cap by merging negative coefficients

For at most thirty-one entries there are at most thirty negative
coefficients.  Cauchy--Schwarz and the general normalized merge reduce the
absolute coefficient sum to `60 / (30 + X²) - 1 / (1 + X)`.  The exact
square-plus-nonnegative-linear certificate below bounds this scalar envelope.
A rational symmetric witness gives a sharp-constant bracket of width below
`10⁻⁴³`.

The maximizing critical point satisfies
`X⁴ - 120X³ - 180X² - 120X + 900 = 0`.  The rational center used below is a
45-digit truncation of its relevant positive root; all subsequent constants
are exact rational numbers, and the certificate itself needs no numerical
approximation.
-/

namespace SafeAgents.Rough.Cap4.ThirtyOneTwoMergeM1

open scoped Real
open Finset Set
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.FiniteMenuCap
open SafeAgents.Rough.Cap3.SharpBudget
open SafeAgents.Rough.Cap3.Bridge

variable {A : Type} [DecidableEq A]

/-! ## Exponent-two upper bound for `K = 31` -/

/-- Positive scalar cap for the thirty-one-entry envelope. -/
noncomputable def ThirtyOnePosCap : ℝ := (730430665338273948614910581835931365395005031 / 500000000000000000000000000000000000000000000)

/-- Absolute-coefficient cap for thirty-one entries at exponent two. -/
noncomputable def ThirtyOneCap : ℝ := (480430665338273948614910581835931365395005031 / 250000000000000000000000000000000000000000000)

/-- Center of the square in the exact scalar certificate. -/
noncomputable def scalarCenterThirtyOne : ℝ := (1439951735650771291675368861683899110283587453 / 1000000000000000000000000000000000000000000000)

/-- Linear factor multiplying the square in the scalar certificate. -/
noncomputable def scalarSquareLinearThirtyOne : ℝ := (1667000236995532216082284246342790697360608236709358761247495380416068269941604225663476043 / 250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)

/-- Remaining nonnegative linear coefficient in the scalar certificate. -/
noncomputable def scalarLinearCoeffThirtyOne : ℝ := (4099140457507558776361003480837729944760565812873904581570716180936130348211892408482665437 / 500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)

/-- Remaining positive constant in the scalar certificate. -/
noncomputable def scalarConstantThirtyOne : ℝ := (5477870530340640704933995542074709836162194829213815150787931178470560930336750898085447995389688483915759555955592575925434748023346013 / 250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)

/-- Exact square-plus-nonnegative-linear certificate for the `n = 30` scalar
envelope.  Every coefficient on the right is nonnegative on `X ≥ 0`. -/
lemma normalized_thirtyone_le_thirtyOnePosCap {X : ℝ} (hX : 0 ≤ X) :
    60 / (30 + X ^ 2) - 1 / (1 + X) ≤ ThirtyOnePosCap := by
  have hXden : 0 < 1 + X := by linarith
  have hXsqden : 0 < 30 + X ^ 2 := by positivity
  have hden : 0 < (30 + X ^ 2) * (1 + X) := mul_pos hXsqden hXden
  have hg : 60 / (30 + X ^ 2) - 1 / (1 + X) =
      (-X ^ 2 + 60 * X + 30) / ((30 + X ^ 2) * (1 + X)) := by
    field_simp [hXden.ne', hXsqden.ne']
    ring
  rw [hg, div_le_iff₀ hden]
  have hfac : 0 ≤ ThirtyOnePosCap * X + scalarSquareLinearThirtyOne := by
    have hmul : 0 ≤ ThirtyOnePosCap * X :=
      mul_nonneg (by norm_num [ThirtyOnePosCap]) hX
    have hq : 0 ≤ scalarSquareLinearThirtyOne := by
      norm_num [scalarSquareLinearThirtyOne]
    linarith
  have hprod : 0 ≤ (ThirtyOnePosCap * X + scalarSquareLinearThirtyOne) *
      (X - scalarCenterThirtyOne) ^ 2 := mul_nonneg hfac (sq_nonneg _)
  have hlin : 0 ≤ scalarLinearCoeffThirtyOne * X :=
    mul_nonneg (by norm_num [scalarLinearCoeffThirtyOne]) hX
  have hconst : 0 ≤ scalarConstantThirtyOne := by
    norm_num [scalarConstantThirtyOne]
  have hid : ThirtyOnePosCap * ((30 + X ^ 2) * (1 + X)) -
      (-X ^ 2 + 60 * X + 30) =
      (ThirtyOnePosCap * X + scalarSquareLinearThirtyOne) *
          (X - scalarCenterThirtyOne) ^ 2 +
        scalarLinearCoeffThirtyOne * X + scalarConstantThirtyOne := by
    simp only [ThirtyOnePosCap, scalarSquareLinearThirtyOne, scalarCenterThirtyOne,
      scalarLinearCoeffThirtyOne, scalarConstantThirtyOne]
    ring
  have hP : 0 ≤ ThirtyOnePosCap * ((30 + X ^ 2) * (1 + X)) -
      (-X ^ 2 + 60 * X + 30) := by
    rw [hid]
    exact add_nonneg (add_nonneg hprod hlin) hconst
  linarith

/-- Cauchy reduction for the thirty-one-entry scalar envelope. -/
lemma normalized_thirtyone_le_thirtyOnePosCap_of_sq_sum_le {X Y : ℝ}
    (hX : 0 ≤ X) (hXY : X ^ 2 ≤ 30 * Y) :
    2 / (1 + Y) - 1 / (1 + X) ≤ ThirtyOnePosCap := by
  have hY : 0 ≤ Y := by nlinarith [sq_nonneg X]
  have hYden : 0 < 1 + Y := by linarith
  have hXsqden : 0 < 30 + X ^ 2 := by positivity
  have hcompare : 2 / (1 + Y) ≤ 60 / (30 + X ^ 2) := by
    apply (div_le_div_iff₀ hYden hXsqden).2
    nlinarith
  exact (sub_le_sub_right hcompare (1 / (1 + X))).trans
    (normalized_thirtyone_le_thirtyOnePosCap hX)

/-- Thirty-one-entry exponent-two absolute-coefficient cap. -/
lemma sum_abs_menuCoeff_two_le_thirtyOneCap {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 31) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) :
    (∑ a ∈ t, |SafeAgents.Rough.menuCoeff t 2 q a|) ≤ ThirtyOneCap := by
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
    (A := A) (t := t) 31 (by norm_num) ht hcard hp hpsum
    (c := ThirtyOnePosCap)
    (fun hX hXY => normalized_thirtyone_le_thirtyOnePosCap_of_sq_sum_le hX hXY)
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
        2 * ThirtyOnePosCap - 1 := hbound
    _ = ThirtyOneCap := by norm_num [ThirtyOnePosCap, ThirtyOneCap]

/-- The thirty-one-entry cap packaged as a finite menu-mean bound. -/
lemma menuMeanBound_fin_thirtyone_two_thirtyOneCap :
    MenuMeanBound (Fin 31) 31 2 ThirtyOneCap := by
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_two_le_thirtyOneCap ht hcard hq

/-- The thirty-one-entry cap uniformly over all action types. -/
lemma universalMenuBound_thirtyone_two_thirtyOneCap :
    UniversalMenuBound 31 2 ThirtyOneCap := by
  classical
  intro Ar
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_two_le_thirtyOneCap ht hcard hq

/-- Upper bound for the sharp thirty-one-entry exponent-two constant. -/
lemma sharpMenuConstant_thirtyone_two_le_thirtyOneCap :
    sharpMenuConstant 31 2 ≤ ThirtyOneCap :=
  sharpMenuConstant_le_of_bound (by norm_num) universalMenuBound_thirtyone_two_thirtyOneCap


/-! ## A matching symmetric thirty-one-entry witness -/

/-- Expansion of a finite sum over `Fin 31`. -/
lemma sum_univ_thirtyone {M : Type} [AddCommMonoid M] (f : Fin 31 → M) :
    ∑ i, f i = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 + f 11 + f 12 + f 13 + f 14 + f 15 + f 16 + f 17 + f 18 + f 19 + f 20 + f 21 + f 22 + f 23 + f 24 + f 25 + f 26 + f 27 + f 28 + f 29 + f 30 := by
  rw [Fin.sum_univ_castSucc,
    SafeAgents.Rough.Cap4.ThirtyTwoMergeM10.sum_univ_thirty (fun i : Fin 30 => f i.castSucc)]
  rfl

/-- The symmetric thirty-one-entry menu `(1, r, ..., r)`. -/
noncomputable def ThirtyOneQOfTwo (r : ℝ) : Fin 31 → ℝ :=
  fun i => if i = 0 then 1 else r

lemma ThirtyOneQOfTwo_pos {r : ℝ} (hr : 0 < r) : ∀ i, 0 < ThirtyOneQOfTwo r i := by
  intro i
  fin_cases i <;> norm_num [ThirtyOneQOfTwo, hr]

noncomputable def symDenThirtyOne (r : ℝ) : ℝ := (r ^ 2 + 30) * (r + 30)
noncomputable def symZeroThirtyOne (r : ℝ) : ℝ :=
  (r ^ 3 + 60 * r ^ 2 - 30 * r) / symDenThirtyOne r
noncomputable def symOtherThirtyOne (r : ℝ) : ℝ :=
  (-r ^ 2 + 2 * r + 30) / symDenThirtyOne r
noncomputable def symValueThirtyOne (r : ℝ) : ℝ :=
  (r ^ 3 + 90 * r ^ 2 - 90 * r - 900) / symDenThirtyOne r

lemma symDenThirtyOne_pos {r : ℝ} (hr : 0 < r) : 0 < symDenThirtyOne r := by
  unfold symDenThirtyOne
  positivity

set_option maxHeartbeats 8000000 in
/-- Exact formula for the exponent-two coefficients of the symmetric menu. -/
lemma menuCoeff_ThirtyOneQOfTwo_apply {r : ℝ} (hr : 0 < r) (a : Fin 31) :
    menuCoeff (Finset.univ : Finset (Fin 31)) 2 (ThirtyOneQOfTwo r) a =
      if a = 0 then symZeroThirtyOne r else symOtherThirtyOne r := by
  fin_cases a <;>
    norm_num [ThirtyOneQOfTwo, symZeroThirtyOne, symOtherThirtyOne,
      symDenThirtyOne, menuCoeff, menuDenWeight, menuNumWeight,
      sum_univ_thirtyone, Real.rpow_neg, Real.rpow_neg_one,
      Real.rpow_natCast] <;>
    field_simp [hr.ne'] <;> ring

/-- In the one-positive/30-negative sign regime, the absolute sum is
`symValueThirtyOne`. -/
lemma coeffSum_ThirtyOneQOfTwo_of_seven_le {r : ℝ} (hr : 7 ≤ r) :
    (∑ a : Fin 31, |menuCoeff (Finset.univ : Finset (Fin 31)) 2
      (ThirtyOneQOfTwo r) a|) = symValueThirtyOne r := by
  have hr0 : 0 < r := by linarith
  have hD := symDenThirtyOne_pos hr0
  have hzeroNum : 0 ≤ r ^ 3 + 60 * r ^ 2 - 30 * r := by
    rw [show r ^ 3 + 60 * r ^ 2 - 30 * r =
      r * ((r - 7) * (r + 67) + 439) by ring]
    have hfac : 0 ≤ (r - 7) * (r + 67) :=
      mul_nonneg (by linarith) (by linarith)
    exact mul_nonneg hr0.le (by linarith)
  have hotherNum : -r ^ 2 + 2 * r + 30 ≤ 0 := by
    have hnon : 0 ≤ (r - 7) * (r + 5) :=
      mul_nonneg (by linarith) (by linarith)
    nlinarith [hnon]
  have hzero : 0 ≤ symZeroThirtyOne r := div_nonneg hzeroNum hD.le
  have hother : symOtherThirtyOne r ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg hotherNum hD.le
  have h0abs : |menuCoeff (Finset.univ : Finset (Fin 31)) 2
      (ThirtyOneQOfTwo r) 0| = symZeroThirtyOne r := by
    rw [menuCoeff_ThirtyOneQOfTwo_apply hr0 0]
    simp [abs_of_nonneg hzero]
  have hotherAbs : ∀ a ∈ (Finset.univ.erase (0 : Fin 31)),
      |menuCoeff (Finset.univ : Finset (Fin 31)) 2 (ThirtyOneQOfTwo r) a| =
        -symOtherThirtyOne r := by
    intro a ha
    have ha0 : a ≠ 0 := (Finset.mem_erase.mp ha).1
    rw [menuCoeff_ThirtyOneQOfTwo_apply hr0 a]
    simp [ha0, abs_of_nonpos hother]
  have hsplit : (∑ a : Fin 31, |menuCoeff (Finset.univ : Finset (Fin 31)) 2
      (ThirtyOneQOfTwo r) a|) =
      |menuCoeff (Finset.univ : Finset (Fin 31)) 2 (ThirtyOneQOfTwo r) 0| +
        ∑ a ∈ (Finset.univ.erase (0 : Fin 31)),
          |menuCoeff (Finset.univ : Finset (Fin 31)) 2 (ThirtyOneQOfTwo r) a| := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin 31))]
  rw [hsplit, h0abs, Finset.sum_congr rfl hotherAbs, Finset.sum_const]
  simp only [nsmul_eq_mul]
  have hcard : ((Finset.univ.erase (0 : Fin 31)).card : ℝ) = 30 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _)]
    norm_num
  rw [hcard]
  unfold symValueThirtyOne symZeroThirtyOne symOtherThirtyOne
  field_simp [hD.ne']
  ring

/-- Every point in the symmetric sign regime lower-bounds every sharp
constant with budget at least 31. -/
theorem ThirtyOneQOfTwo_le_sharpMenuConstant {K : ℕ} (hK : 31 ≤ K)
    {r : ℝ} (hr : 7 ≤ r) :
    symValueThirtyOne r ≤ sharpMenuConstant K 2 := by
  apply le_sharpMenuConstant_of_lowerBound (by norm_num : (1 : ℝ) ≤ 2)
  intro d hd
  have h31 : MenuMeanBound (Fin 31) 31 2 d :=
    SafeAgents.Rough.MenuNormalize.menuMeanBound_of_embedding (Fin.castLEEmb hK)
      (SafeAgents.Rough.MenuNormalize.menuMeanBound_mono_budget hK (hd (Fin K)))
  have hle := SafeAgents.Rough.Cap3.Bridge.coeffSum_le_of_menuMeanBound
    (t := (Finset.univ : Finset (Fin 31))) (by exact ⟨0, by simp⟩) (by simp)
    (q := ThirtyOneQOfTwo r) (fun a _ => ThirtyOneQOfTwo_pos (by linarith) a) h31
  rwa [coeffSum_ThirtyOneQOfTwo_of_seven_le hr] at hle

/-- The rational symmetric ratio `30 / scalarCenterThirtyOne`. -/
noncomputable def witnessRThirtyOne : ℝ := (10000000000000000000000000000000000000000000000 / 479983911883590430558456287227966370094529151)

/-- Exact absolute-coefficient-sum value at `witnessRThirtyOne`. -/
noncomputable def witnessValueThirtyOne : ℝ := (50129863146119663884450452372073602286172621788571422128654137982033866649366119382493866222895521483408866683352993548311298098607330441 / 26085898945908741964900448647040869388950741528027664055632247798433010297628443615173448971104478516591133316647006451688701901392669559)

lemma witnessRThirtyOne_eq_30_div_scalarCenterThirtyOne :
    witnessRThirtyOne = 30 / scalarCenterThirtyOne := by
  norm_num [witnessRThirtyOne, scalarCenterThirtyOne]

lemma witnessRThirtyOne_seven_le : 7 ≤ witnessRThirtyOne := by
  norm_num [witnessRThirtyOne]

lemma symValueThirtyOne_witnessRThirtyOne :
    symValueThirtyOne witnessRThirtyOne = witnessValueThirtyOne := by
  norm_num [symValueThirtyOne, symDenThirtyOne, witnessRThirtyOne,
    witnessValueThirtyOne]

lemma coeffSum_witnessRThirtyOne :
    (∑ a : Fin 31, |menuCoeff (Finset.univ : Finset (Fin 31)) 2
      (ThirtyOneQOfTwo witnessRThirtyOne) a|) = witnessValueThirtyOne := by
  rw [coeffSum_ThirtyOneQOfTwo_of_seven_le witnessRThirtyOne_seven_le]
  exact symValueThirtyOne_witnessRThirtyOne

theorem witnessValueThirtyOne_le_sharpMenuConstant {K : ℕ} (hK : 31 ≤ K) :
    witnessValueThirtyOne ≤ sharpMenuConstant K 2 := by
  have h := ThirtyOneQOfTwo_le_sharpMenuConstant hK
    (r := witnessRThirtyOne) witnessRThirtyOne_seven_le
  rwa [symValueThirtyOne_witnessRThirtyOne] at h

/-- Near-optimal exact rational bracket for the thirty-one-entry sharp constant. -/
theorem sharpMenuConstant_thirtyone_two_bracket :
    witnessValueThirtyOne ≤ sharpMenuConstant 31 2 ∧
      sharpMenuConstant 31 2 ≤ ThirtyOneCap :=
  ⟨witnessValueThirtyOne_le_sharpMenuConstant (by norm_num),
    sharpMenuConstant_thirtyone_two_le_thirtyOneCap⟩

lemma thirtyone_two_bracket_width_lt_1e43 :
    0 < ThirtyOneCap - witnessValueThirtyOne ∧
      ThirtyOneCap - witnessValueThirtyOne < 1 / 10 ^ 43 := by
  constructor <;> norm_num [ThirtyOneCap, witnessValueThirtyOne]

lemma thirtyone_two_bracket_width_lt_1e34 :
    0 < ThirtyOneCap - witnessValueThirtyOne ∧
      ThirtyOneCap - witnessValueThirtyOne < 1 / 10 ^ 34 := by
  have h := thirtyone_two_bracket_width_lt_1e43
  exact ⟨h.1, lt_trans h.2 (by norm_num)⟩

lemma thirtyone_two_bracket_width_lt_1e20 :
    0 < ThirtyOneCap - witnessValueThirtyOne ∧
      ThirtyOneCap - witnessValueThirtyOne < 1 / 10 ^ 20 := by
  have h := thirtyone_two_bracket_width_lt_1e34
  exact ⟨h.1, lt_trans h.2 (by norm_num)⟩

end SafeAgents.Rough.Cap4.ThirtyOneTwoMergeM1
