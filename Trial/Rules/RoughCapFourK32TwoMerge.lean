import Trial.Rules.RoughCapFourK31TwoMerge

/-!
# Thirty-two-entry exponent-two cap by merging negative coefficients

For at most thirty-two entries there are at most thirty-one negative
coefficients.  Cauchy--Schwarz and the general normalized merge reduce the
absolute coefficient sum to `62 / (31 + X²) - 1 / (1 + X)`.  The exact
square-plus-nonnegative-linear certificate below bounds this scalar envelope.
A rational symmetric witness gives a sharp-constant bracket of width below
`10⁻⁴³`.

The maximizing critical point satisfies
`X⁴ - 124X³ - 186X² - 124X + 961 = 0`.  The rational center used below is a
45-digit truncation of its relevant positive root; all subsequent constants
are exact rational numbers, and the certificate itself needs no numerical
approximation.
-/

namespace SafeAgents.Rough.Cap4.ThirtyTwoTwoMergeM1

open scoped Real
open Finset Set
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.FiniteMenuCap
open SafeAgents.Rough.Cap3.SharpBudget
open SafeAgents.Rough.Cap3.Bridge

variable {A : Type} [DecidableEq A]

/-! ## Exponent-two upper bound for `K = 32` -/

/-- Positive scalar cap for the thirty-two-entry envelope. -/
noncomputable def ThirtyTwoPosCap : ℝ := (732410714585577644021784176886332055219682351 / 500000000000000000000000000000000000000000000)

/-- Absolute-coefficient cap for thirty-one entries at exponent two. -/
noncomputable def ThirtyTwoCap : ℝ := (482410714585577644021784176886332055219682351 / 250000000000000000000000000000000000000000000)

/-- Center of the square in the exact scalar certificate. -/
noncomputable def scalarCenterThirtyTwo : ℝ := (182683033925121307656642582884286804722284657 / 125000000000000000000000000000000000000000000)

/-- Linear factor multiplying the square in the scalar certificate. -/
noncomputable def scalarSquareLinearThirtyTwo : ℝ := (210824681081358022837400979305412998414074788726407174846499282303806382553449530540988607 / 31250000000000000000000000000000000000000000000000000000000000000000000000000000000000000)

/-- Remaining nonnegative linear coefficient in the scalar certificate. -/
noncomputable def scalarLinearCoeffThirtyTwo : ℝ := (122844945728865936500626717048532303887337794324101437260842516262450675854153025343708397 / 7812500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)

/-- Remaining positive constant in the scalar certificate. -/
noncomputable def scalarConstantThirtyTwo : ℝ := (17770176920246484317740568745597711899896212281235975706777680211691148699659780175060773794428324935776981480661648724338028454945057 / 488281250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)

/-- Exact square-plus-nonnegative-linear certificate for the `n = 31` scalar
envelope.  Every coefficient on the right is nonnegative on `X ≥ 0`. -/
lemma normalized_thirtytwo_le_thirtyTwoPosCap {X : ℝ} (hX : 0 ≤ X) :
    62 / (31 + X ^ 2) - 1 / (1 + X) ≤ ThirtyTwoPosCap := by
  have hXden : 0 < 1 + X := by linarith
  have hXsqden : 0 < 31 + X ^ 2 := by positivity
  have hden : 0 < (31 + X ^ 2) * (1 + X) := mul_pos hXsqden hXden
  have hg : 62 / (31 + X ^ 2) - 1 / (1 + X) =
      (-X ^ 2 + 62 * X + 31) / ((31 + X ^ 2) * (1 + X)) := by
    field_simp [hXden.ne', hXsqden.ne']
    ring
  rw [hg, div_le_iff₀ hden]
  have hfac : 0 ≤ ThirtyTwoPosCap * X + scalarSquareLinearThirtyTwo := by
    have hmul : 0 ≤ ThirtyTwoPosCap * X :=
      mul_nonneg (by norm_num [ThirtyTwoPosCap]) hX
    have hq : 0 ≤ scalarSquareLinearThirtyTwo := by
      norm_num [scalarSquareLinearThirtyTwo]
    linarith
  have hprod : 0 ≤ (ThirtyTwoPosCap * X + scalarSquareLinearThirtyTwo) *
      (X - scalarCenterThirtyTwo) ^ 2 := mul_nonneg hfac (sq_nonneg _)
  have hlin : 0 ≤ scalarLinearCoeffThirtyTwo * X :=
    mul_nonneg (by norm_num [scalarLinearCoeffThirtyTwo]) hX
  have hconst : 0 ≤ scalarConstantThirtyTwo := by
    norm_num [scalarConstantThirtyTwo]
  have hid : ThirtyTwoPosCap * ((31 + X ^ 2) * (1 + X)) -
      (-X ^ 2 + 62 * X + 31) =
      (ThirtyTwoPosCap * X + scalarSquareLinearThirtyTwo) *
          (X - scalarCenterThirtyTwo) ^ 2 +
        scalarLinearCoeffThirtyTwo * X + scalarConstantThirtyTwo := by
    simp only [ThirtyTwoPosCap, scalarSquareLinearThirtyTwo, scalarCenterThirtyTwo,
      scalarLinearCoeffThirtyTwo, scalarConstantThirtyTwo]
    ring
  have hP : 0 ≤ ThirtyTwoPosCap * ((31 + X ^ 2) * (1 + X)) -
      (-X ^ 2 + 62 * X + 31) := by
    rw [hid]
    exact add_nonneg (add_nonneg hprod hlin) hconst
  linarith

/-- Cauchy reduction for the thirty-two-entry scalar envelope. -/
lemma normalized_thirtytwo_le_thirtyTwoPosCap_of_sq_sum_le {X Y : ℝ}
    (hX : 0 ≤ X) (hXY : X ^ 2 ≤ 31 * Y) :
    2 / (1 + Y) - 1 / (1 + X) ≤ ThirtyTwoPosCap := by
  have hY : 0 ≤ Y := by nlinarith [sq_nonneg X]
  have hYden : 0 < 1 + Y := by linarith
  have hXsqden : 0 < 31 + X ^ 2 := by positivity
  have hcompare : 2 / (1 + Y) ≤ 62 / (31 + X ^ 2) := by
    apply (div_le_div_iff₀ hYden hXsqden).2
    nlinarith
  exact (sub_le_sub_right hcompare (1 / (1 + X))).trans
    (normalized_thirtytwo_le_thirtyTwoPosCap hX)

/-- Thirty-one-entry exponent-two absolute-coefficient cap. -/
lemma sum_abs_menuCoeff_two_le_thirtyTwoCap {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 32) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) :
    (∑ a ∈ t, |SafeAgents.Rough.menuCoeff t 2 q a|) ≤ ThirtyTwoCap := by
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
    (A := A) (t := t) 32 (by norm_num) ht hcard hp hpsum
    (c := ThirtyTwoPosCap)
    (fun hX hXY => normalized_thirtytwo_le_thirtyTwoPosCap_of_sq_sum_le hX hXY)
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
        2 * ThirtyTwoPosCap - 1 := hbound
    _ = ThirtyTwoCap := by norm_num [ThirtyTwoPosCap, ThirtyTwoCap]

/-- The thirty-two-entry cap packaged as a finite menu-mean bound. -/
lemma menuMeanBound_fin_thirtytwo_two_thirtyTwoCap :
    MenuMeanBound (Fin 32) 32 2 ThirtyTwoCap := by
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_two_le_thirtyTwoCap ht hcard hq

/-- The thirty-two-entry cap uniformly over all action types. -/
lemma universalMenuBound_thirtytwo_two_thirtyTwoCap :
    UniversalMenuBound 32 2 ThirtyTwoCap := by
  classical
  intro Ar
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_two_le_thirtyTwoCap ht hcard hq

/-- Upper bound for the sharp thirty-two-entry exponent-two constant. -/
lemma sharpMenuConstant_thirtytwo_two_le_thirtyTwoCap :
    sharpMenuConstant 32 2 ≤ ThirtyTwoCap :=
  sharpMenuConstant_le_of_bound (by norm_num) universalMenuBound_thirtytwo_two_thirtyTwoCap


/-! ## A matching symmetric thirty-two-entry witness -/

/-- Expansion of a finite sum over `Fin 32`. -/
lemma sum_univ_thirtytwo {M : Type} [AddCommMonoid M] (f : Fin 32 → M) :
    ∑ i, f i = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 + f 11 + f 12 + f 13 + f 14 + f 15 + f 16 + f 17 + f 18 + f 19 + f 20 + f 21 + f 22 + f 23 + f 24 + f 25 + f 26 + f 27 + f 28 + f 29 + f 30 + f 31 := by
  rw [Fin.sum_univ_castSucc,
    SafeAgents.Rough.Cap4.ThirtyOneTwoMergeM1.sum_univ_thirtyone (fun i : Fin 31 => f i.castSucc)]
  rfl

/-- The symmetric thirty-two-entry menu `(1, r, ..., r)`. -/
noncomputable def ThirtyTwoQOfTwo (r : ℝ) : Fin 32 → ℝ :=
  fun i => if i = 0 then 1 else r

lemma ThirtyTwoQOfTwo_pos {r : ℝ} (hr : 0 < r) : ∀ i, 0 < ThirtyTwoQOfTwo r i := by
  intro i
  fin_cases i <;> norm_num [ThirtyTwoQOfTwo, hr]

noncomputable def symDenThirtyTwo (r : ℝ) : ℝ := (r ^ 2 + 31) * (r + 31)
noncomputable def symZeroThirtyTwo (r : ℝ) : ℝ :=
  (r ^ 3 + 62 * r ^ 2 - 31 * r) / symDenThirtyTwo r
noncomputable def symOtherThirtyTwo (r : ℝ) : ℝ :=
  (-r ^ 2 + 2 * r + 31) / symDenThirtyTwo r
noncomputable def symValueThirtyTwo (r : ℝ) : ℝ :=
  (r ^ 3 + 93 * r ^ 2 - 93 * r - 961) / symDenThirtyTwo r

lemma symDenThirtyTwo_pos {r : ℝ} (hr : 0 < r) : 0 < symDenThirtyTwo r := by
  unfold symDenThirtyTwo
  positivity

set_option maxHeartbeats 8000000 in
/-- Exact formula for the exponent-two coefficients of the symmetric menu. -/
lemma menuCoeff_ThirtyTwoQOfTwo_apply {r : ℝ} (hr : 0 < r) (a : Fin 32) :
    menuCoeff (Finset.univ : Finset (Fin 32)) 2 (ThirtyTwoQOfTwo r) a =
      if a = 0 then symZeroThirtyTwo r else symOtherThirtyTwo r := by
  fin_cases a <;>
    norm_num [ThirtyTwoQOfTwo, symZeroThirtyTwo, symOtherThirtyTwo,
      symDenThirtyTwo, menuCoeff, menuDenWeight, menuNumWeight,
      sum_univ_thirtytwo, Real.rpow_neg, Real.rpow_neg_one,
      Real.rpow_natCast] <;>
    field_simp [hr.ne'] <;> ring

/-- In the one-positive/31-negative sign regime, the absolute sum is
`symValueThirtyTwo`. -/
lemma coeffSum_ThirtyTwoQOfTwo_of_seven_le {r : ℝ} (hr : 7 ≤ r) :
    (∑ a : Fin 32, |menuCoeff (Finset.univ : Finset (Fin 32)) 2
      (ThirtyTwoQOfTwo r) a|) = symValueThirtyTwo r := by
  have hr0 : 0 < r := by linarith
  have hD := symDenThirtyTwo_pos hr0
  have hzeroNum : 0 ≤ r ^ 3 + 62 * r ^ 2 - 31 * r := by
    rw [show r ^ 3 + 62 * r ^ 2 - 31 * r =
      r * ((r - 7) * (r + 69) + 452) by ring]
    have hfac : 0 ≤ (r - 7) * (r + 69) :=
      mul_nonneg (by linarith) (by linarith)
    exact mul_nonneg hr0.le (by linarith)
  have hotherNum : -r ^ 2 + 2 * r + 31 ≤ 0 := by
    have hnon : 0 ≤ (r - 7) * (r + 5) :=
      mul_nonneg (by linarith) (by linarith)
    nlinarith [hnon]
  have hzero : 0 ≤ symZeroThirtyTwo r := div_nonneg hzeroNum hD.le
  have hother : symOtherThirtyTwo r ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg hotherNum hD.le
  have h0abs : |menuCoeff (Finset.univ : Finset (Fin 32)) 2
      (ThirtyTwoQOfTwo r) 0| = symZeroThirtyTwo r := by
    rw [menuCoeff_ThirtyTwoQOfTwo_apply hr0 0]
    simp [abs_of_nonneg hzero]
  have hotherAbs : ∀ a ∈ (Finset.univ.erase (0 : Fin 32)),
      |menuCoeff (Finset.univ : Finset (Fin 32)) 2 (ThirtyTwoQOfTwo r) a| =
        -symOtherThirtyTwo r := by
    intro a ha
    have ha0 : a ≠ 0 := (Finset.mem_erase.mp ha).1
    rw [menuCoeff_ThirtyTwoQOfTwo_apply hr0 a]
    simp [ha0, abs_of_nonpos hother]
  have hsplit : (∑ a : Fin 32, |menuCoeff (Finset.univ : Finset (Fin 32)) 2
      (ThirtyTwoQOfTwo r) a|) =
      |menuCoeff (Finset.univ : Finset (Fin 32)) 2 (ThirtyTwoQOfTwo r) 0| +
        ∑ a ∈ (Finset.univ.erase (0 : Fin 32)),
          |menuCoeff (Finset.univ : Finset (Fin 32)) 2 (ThirtyTwoQOfTwo r) a| := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin 32))]
  rw [hsplit, h0abs, Finset.sum_congr rfl hotherAbs, Finset.sum_const]
  simp only [nsmul_eq_mul]
  have hcard : ((Finset.univ.erase (0 : Fin 32)).card : ℝ) = 31 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _)]
    norm_num
  rw [hcard]
  unfold symValueThirtyTwo symZeroThirtyTwo symOtherThirtyTwo
  field_simp [hD.ne']
  ring

/-- Every point in the symmetric sign regime lower-bounds every sharp
constant with budget at least 32. -/
theorem ThirtyTwoQOfTwo_le_sharpMenuConstant {K : ℕ} (hK : 32 ≤ K)
    {r : ℝ} (hr : 7 ≤ r) :
    symValueThirtyTwo r ≤ sharpMenuConstant K 2 := by
  apply le_sharpMenuConstant_of_lowerBound (by norm_num : (1 : ℝ) ≤ 2)
  intro d hd
  have h32 : MenuMeanBound (Fin 32) 32 2 d :=
    SafeAgents.Rough.MenuNormalize.menuMeanBound_of_embedding (Fin.castLEEmb hK)
      (SafeAgents.Rough.MenuNormalize.menuMeanBound_mono_budget hK (hd (Fin K)))
  have hle := SafeAgents.Rough.Cap3.Bridge.coeffSum_le_of_menuMeanBound
    (t := (Finset.univ : Finset (Fin 32))) (by exact ⟨0, by simp⟩) (by simp)
    (q := ThirtyTwoQOfTwo r) (fun a _ => ThirtyTwoQOfTwo_pos (by linarith) a) h32
  rwa [coeffSum_ThirtyTwoQOfTwo_of_seven_le hr] at hle

/-- The rational symmetric ratio `31 / scalarCenterThirtyTwo`. -/
noncomputable def witnessRThirtyTwo : ℝ := (125000000000000000000000000000000000000000000 / 5893001094358751859891696222073767894267247)

/-- Exact absolute-coefficient-sum value at `witnessRThirtyTwo`. -/
noncomputable def witnessValueThirtyTwo : ℝ := (9916017809572433564704609860070807250761075843353698596643156605821964406037580182094498679611873338422288634639706239598348362627697 / 5138783981037268949261901464093512064480059360982879339127181045558061833033165126473181570388126661577711365360293760401651637372303)

lemma witnessRThirtyTwo_eq_31_div_scalarCenterThirtyTwo :
    witnessRThirtyTwo = 31 / scalarCenterThirtyTwo := by
  norm_num [witnessRThirtyTwo, scalarCenterThirtyTwo]

lemma witnessRThirtyTwo_seven_le : 7 ≤ witnessRThirtyTwo := by
  norm_num [witnessRThirtyTwo]

lemma symValueThirtyTwo_witnessRThirtyTwo :
    symValueThirtyTwo witnessRThirtyTwo = witnessValueThirtyTwo := by
  norm_num [symValueThirtyTwo, symDenThirtyTwo, witnessRThirtyTwo,
    witnessValueThirtyTwo]

lemma coeffSum_witnessRThirtyTwo :
    (∑ a : Fin 32, |menuCoeff (Finset.univ : Finset (Fin 32)) 2
      (ThirtyTwoQOfTwo witnessRThirtyTwo) a|) = witnessValueThirtyTwo := by
  rw [coeffSum_ThirtyTwoQOfTwo_of_seven_le witnessRThirtyTwo_seven_le]
  exact symValueThirtyTwo_witnessRThirtyTwo

theorem witnessValueThirtyTwo_le_sharpMenuConstant {K : ℕ} (hK : 32 ≤ K) :
    witnessValueThirtyTwo ≤ sharpMenuConstant K 2 := by
  have h := ThirtyTwoQOfTwo_le_sharpMenuConstant hK
    (r := witnessRThirtyTwo) witnessRThirtyTwo_seven_le
  rwa [symValueThirtyTwo_witnessRThirtyTwo] at h

/-- Near-optimal exact rational bracket for the thirty-two-entry sharp constant. -/
theorem sharpMenuConstant_thirtytwo_two_bracket :
    witnessValueThirtyTwo ≤ sharpMenuConstant 32 2 ∧
      sharpMenuConstant 32 2 ≤ ThirtyTwoCap :=
  ⟨witnessValueThirtyTwo_le_sharpMenuConstant (by norm_num),
    sharpMenuConstant_thirtytwo_two_le_thirtyTwoCap⟩

lemma thirtytwo_two_bracket_width_lt_1e43 :
    0 < ThirtyTwoCap - witnessValueThirtyTwo ∧
      ThirtyTwoCap - witnessValueThirtyTwo < 1 / 10 ^ 43 := by
  constructor <;> norm_num [ThirtyTwoCap, witnessValueThirtyTwo]

lemma thirtytwo_two_bracket_width_lt_1e34 :
    0 < ThirtyTwoCap - witnessValueThirtyTwo ∧
      ThirtyTwoCap - witnessValueThirtyTwo < 1 / 10 ^ 34 := by
  have h := thirtytwo_two_bracket_width_lt_1e43
  exact ⟨h.1, lt_trans h.2 (by norm_num)⟩

lemma thirtytwo_two_bracket_width_lt_1e20 :
    0 < ThirtyTwoCap - witnessValueThirtyTwo ∧
      ThirtyTwoCap - witnessValueThirtyTwo < 1 / 10 ^ 20 := by
  have h := thirtytwo_two_bracket_width_lt_1e34
  exact ⟨h.1, lt_trans h.2 (by norm_num)⟩

end SafeAgents.Rough.Cap4.ThirtyTwoTwoMergeM1
