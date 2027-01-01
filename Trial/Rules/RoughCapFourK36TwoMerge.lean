import Trial.Rules.RoughCapFourK35TwoMerge

/-!
# Thirty-six-entry exponent-two cap by merging negative coefficients

For at most thirty-six entries there are at most thirty-five negative
coefficients.  Cauchy--Schwarz and the general normalized merge reduce the
absolute coefficient sum to `70 / (35 + X²) - 1 / (1 + X)`.  The exact
square-plus-nonnegative-linear certificate below bounds this scalar envelope.
A rational symmetric witness gives a sharp-constant bracket of width below
`10⁻⁴⁶`.

The maximizing critical point satisfies
`X⁴ - 140X³ - 210X² - 140X + 1225 = 0`.  The rational center used below is a
47-digit truncation of its relevant positive root; all subsequent constants
are exact rational numbers, and the certificate itself needs no numerical
approximation.
-/

namespace SafeAgents.Rough.Cap4.ThirtySixTwoMergeM7

open scoped Real
open Finset Set
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.FiniteMenuCap
open SafeAgents.Rough.Cap3.SharpBudget
open SafeAgents.Rough.Cap3.Bridge

variable {A : Type} [DecidableEq A]

/-! ## Exponent-two upper bound for `K = 36` -/

/-- Positive scalar cap for the thirty-six-entry envelope. -/
noncomputable def ThirtySixPosCap : ℝ := (3698450782183053940413912786318511267376289893 / 2500000000000000000000000000000000000000000000)

/-- Absolute-coefficient cap for thirty-six entries at exponent two. -/
noncomputable def ThirtySixCap : ℝ := (2448450782183053940413912786318511267376289893 / 1250000000000000000000000000000000000000000000)

/-- Center of the square in the exact scalar certificate. -/
noncomputable def scalarCenterThirtySix : ℝ := (38580062763278493781537626588121966107948215899 / 25000000000000000000000000000000000000000000000)

/-- Linear factor multiplying the square in the scalar certificate. -/
noncomputable def scalarSquareLinearThirtySix : ℝ := (220167098080806832975518078924912674651915238468521526160832588306376599328089494643175608807 / 31250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)

/-- Remaining nonnegative linear coefficient in the scalar certificate. -/
noncomputable def scalarLinearCoeffThirtySix : ℝ := (1620897020195288074609701603661916384948491686541694972561000325865208459265237445406405467479 / 1562500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)

/-- Remaining positive constant in the scalar certificate. -/
noncomputable def scalarConstantThirtySix : ℝ := (17957331630137161472540814113536642654633698235352129829997448506351050908377940892838152214845528980544132674468094652290524361680961583793 / 19531250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)

/-- Exact square-plus-nonnegative-linear certificate for the `n = 35` scalar
envelope.  Every coefficient on the right is nonnegative on `X ≥ 0`. -/
lemma normalized_thirtysix_le_thirtySixPosCap {X : ℝ} (hX : 0 ≤ X) :
    70 / (35 + X ^ 2) - 1 / (1 + X) ≤ ThirtySixPosCap := by
  have hXden : 0 < 1 + X := by linarith
  have hXsqden : 0 < 35 + X ^ 2 := by positivity
  have hden : 0 < (35 + X ^ 2) * (1 + X) := mul_pos hXsqden hXden
  have hg : 70 / (35 + X ^ 2) - 1 / (1 + X) =
      (-X ^ 2 + 70 * X + 35) / ((35 + X ^ 2) * (1 + X)) := by
    field_simp [hXden.ne', hXsqden.ne']
    ring
  rw [hg, div_le_iff₀ hden]
  have hfac : 0 ≤ ThirtySixPosCap * X + scalarSquareLinearThirtySix := by
    have hmul : 0 ≤ ThirtySixPosCap * X :=
      mul_nonneg (by norm_num [ThirtySixPosCap]) hX
    have hq : 0 ≤ scalarSquareLinearThirtySix := by
      norm_num [scalarSquareLinearThirtySix]
    linarith
  have hprod : 0 ≤ (ThirtySixPosCap * X + scalarSquareLinearThirtySix) *
      (X - scalarCenterThirtySix) ^ 2 := mul_nonneg hfac (sq_nonneg _)
  have hlin : 0 ≤ scalarLinearCoeffThirtySix * X :=
    mul_nonneg (by norm_num [scalarLinearCoeffThirtySix]) hX
  have hconst : 0 ≤ scalarConstantThirtySix := by
    norm_num [scalarConstantThirtySix]
  have hid : ThirtySixPosCap * ((35 + X ^ 2) * (1 + X)) -
      (-X ^ 2 + 70 * X + 35) =
      (ThirtySixPosCap * X + scalarSquareLinearThirtySix) *
          (X - scalarCenterThirtySix) ^ 2 +
        scalarLinearCoeffThirtySix * X + scalarConstantThirtySix := by
    simp only [ThirtySixPosCap, scalarSquareLinearThirtySix, scalarCenterThirtySix,
      scalarLinearCoeffThirtySix, scalarConstantThirtySix]
    ring
  have hP : 0 ≤ ThirtySixPosCap * ((35 + X ^ 2) * (1 + X)) -
      (-X ^ 2 + 70 * X + 35) := by
    rw [hid]
    exact add_nonneg (add_nonneg hprod hlin) hconst
  linarith

/-- Cauchy reduction for the thirty-six-entry scalar envelope. -/
lemma normalized_thirtysix_le_thirtySixPosCap_of_sq_sum_le {X Y : ℝ}
    (hX : 0 ≤ X) (hXY : X ^ 2 ≤ 35 * Y) :
    2 / (1 + Y) - 1 / (1 + X) ≤ ThirtySixPosCap := by
  have hY : 0 ≤ Y := by nlinarith [sq_nonneg X]
  have hYden : 0 < 1 + Y := by linarith
  have hXsqden : 0 < 35 + X ^ 2 := by positivity
  have hcompare : 2 / (1 + Y) ≤ 70 / (35 + X ^ 2) := by
    apply (div_le_div_iff₀ hYden hXsqden).2
    nlinarith
  exact (sub_le_sub_right hcompare (1 / (1 + X))).trans
    (normalized_thirtysix_le_thirtySixPosCap hX)

/-- Thirty-six-entry exponent-two absolute-coefficient cap. -/
lemma sum_abs_menuCoeff_two_le_thirtySixCap {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 36) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) :
    (∑ a ∈ t, |SafeAgents.Rough.menuCoeff t 2 q a|) ≤ ThirtySixCap := by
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
    (A := A) (t := t) 36 (by norm_num) ht hcard hp hpsum
    (c := ThirtySixPosCap)
    (fun hX hXY => normalized_thirtysix_le_thirtySixPosCap_of_sq_sum_le hX hXY)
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
        2 * ThirtySixPosCap - 1 := hbound
    _ = ThirtySixCap := by norm_num [ThirtySixPosCap, ThirtySixCap]

/-- The thirty-six-entry cap packaged as a finite menu-mean bound. -/
lemma menuMeanBound_fin_thirtysix_two_thirtySixCap :
    MenuMeanBound (Fin 36) 36 2 ThirtySixCap := by
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_two_le_thirtySixCap ht hcard hq

/-- The thirty-six-entry cap uniformly over all action types. -/
lemma universalMenuBound_thirtysix_two_thirtySixCap :
    UniversalMenuBound 36 2 ThirtySixCap := by
  classical
  intro Ar
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_two_le_thirtySixCap ht hcard hq

/-- Upper bound for the sharp thirty-six-entry exponent-two constant. -/
lemma sharpMenuConstant_thirtysix_two_le_thirtySixCap :
    sharpMenuConstant 36 2 ≤ ThirtySixCap :=
  sharpMenuConstant_le_of_bound (by norm_num) universalMenuBound_thirtysix_two_thirtySixCap


/-! ## A matching symmetric thirty-six-entry witness -/

/-- Expansion of a finite sum over `Fin 36`. -/
lemma sum_univ_thirtysix {M : Type} [AddCommMonoid M] (f : Fin 36 → M) :
    ∑ i, f i = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 + f 11 + f 12 + f 13 + f 14 + f 15 + f 16 + f 17 + f 18 + f 19 + f 20 + f 21 + f 22 + f 23 + f 24 + f 25 + f 26 + f 27 + f 28 + f 29 + f 30 + f 31 + f 32 + f 33 + f 34 + f 35 := by
  rw [Fin.sum_univ_castSucc,
    SafeAgents.Rough.Cap4.ThirtyFiveTwoMergeM2.sum_univ_thirtyfive (fun i : Fin 35 => f i.castSucc)]
  rfl

/-- The symmetric thirty-six-entry menu `(1, r, ..., r)`. -/
noncomputable def ThirtySixQOfTwo (r : ℝ) : Fin 36 → ℝ :=
  fun i => if i = 0 then 1 else r

lemma ThirtySixQOfTwo_pos {r : ℝ} (hr : 0 < r) : ∀ i, 0 < ThirtySixQOfTwo r i := by
  intro i
  fin_cases i <;> norm_num [ThirtySixQOfTwo, hr]

noncomputable def symDenThirtySix (r : ℝ) : ℝ := (r ^ 2 + 35) * (r + 35)
noncomputable def symZeroThirtySix (r : ℝ) : ℝ :=
  (r ^ 3 + 70 * r ^ 2 - 35 * r) / symDenThirtySix r
noncomputable def symOtherThirtySix (r : ℝ) : ℝ :=
  (-r ^ 2 + 2 * r + 35) / symDenThirtySix r
noncomputable def symValueThirtySix (r : ℝ) : ℝ :=
  (r ^ 3 + 105 * r ^ 2 - 105 * r - 1225) / symDenThirtySix r

lemma symDenThirtySix_pos {r : ℝ} (hr : 0 < r) : 0 < symDenThirtySix r := by
  unfold symDenThirtySix
  positivity

set_option maxHeartbeats 8000000 in
/-- Exact formula for the exponent-two coefficients of the symmetric menu. -/
lemma menuCoeff_ThirtySixQOfTwo_apply {r : ℝ} (hr : 0 < r) (a : Fin 36) :
    menuCoeff (Finset.univ : Finset (Fin 36)) 2 (ThirtySixQOfTwo r) a =
      if a = 0 then symZeroThirtySix r else symOtherThirtySix r := by
  fin_cases a <;>
    norm_num [ThirtySixQOfTwo, symZeroThirtySix, symOtherThirtySix,
      symDenThirtySix, menuCoeff, menuDenWeight, menuNumWeight,
      sum_univ_thirtysix, Real.rpow_neg, Real.rpow_neg_one,
      Real.rpow_natCast] <;>
    field_simp [hr.ne'] <;> ring

/-- In the one-positive/35-negative sign regime, the absolute sum is
`symValueThirtySix`. -/
lemma coeffSum_ThirtySixQOfTwo_of_seven_le {r : ℝ} (hr : 7 ≤ r) :
    (∑ a : Fin 36, |menuCoeff (Finset.univ : Finset (Fin 36)) 2
      (ThirtySixQOfTwo r) a|) = symValueThirtySix r := by
  have hr0 : 0 < r := by linarith
  have hD := symDenThirtySix_pos hr0
  have hzeroNum : 0 ≤ r ^ 3 + 70 * r ^ 2 - 35 * r := by
    rw [show r ^ 3 + 70 * r ^ 2 - 35 * r =
      r * ((r - 7) * (r + 77) + 504) by ring]
    have hfac : 0 ≤ (r - 7) * (r + 77) :=
      mul_nonneg (by linarith) (by linarith)
    exact mul_nonneg hr0.le (by linarith)
  have hotherNum : -r ^ 2 + 2 * r + 35 ≤ 0 := by
    have hnon : 0 ≤ (r - 7) * (r + 5) :=
      mul_nonneg (by linarith) (by linarith)
    nlinarith [hnon]
  have hzero : 0 ≤ symZeroThirtySix r := div_nonneg hzeroNum hD.le
  have hother : symOtherThirtySix r ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg hotherNum hD.le
  have h0abs : |menuCoeff (Finset.univ : Finset (Fin 36)) 2
      (ThirtySixQOfTwo r) 0| = symZeroThirtySix r := by
    rw [menuCoeff_ThirtySixQOfTwo_apply hr0 0]
    simp [abs_of_nonneg hzero]
  have hotherAbs : ∀ a ∈ (Finset.univ.erase (0 : Fin 36)),
      |menuCoeff (Finset.univ : Finset (Fin 36)) 2 (ThirtySixQOfTwo r) a| =
        -symOtherThirtySix r := by
    intro a ha
    have ha0 : a ≠ 0 := (Finset.mem_erase.mp ha).1
    rw [menuCoeff_ThirtySixQOfTwo_apply hr0 a]
    simp [ha0, abs_of_nonpos hother]
  have hsplit : (∑ a : Fin 36, |menuCoeff (Finset.univ : Finset (Fin 36)) 2
      (ThirtySixQOfTwo r) a|) =
      |menuCoeff (Finset.univ : Finset (Fin 36)) 2 (ThirtySixQOfTwo r) 0| +
        ∑ a ∈ (Finset.univ.erase (0 : Fin 36)),
          |menuCoeff (Finset.univ : Finset (Fin 36)) 2 (ThirtySixQOfTwo r) a| := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin 36))]
  rw [hsplit, h0abs, Finset.sum_congr rfl hotherAbs, Finset.sum_const]
  simp only [nsmul_eq_mul]
  have hcard : ((Finset.univ.erase (0 : Fin 36)).card : ℝ) = 35 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _)]
    norm_num
  rw [hcard]
  unfold symValueThirtySix symZeroThirtySix symOtherThirtySix
  field_simp [hD.ne']
  ring

/-- Every point in the symmetric sign regime lower-bounds every sharp
constant with budget at least 36. -/
theorem ThirtySixQOfTwo_le_sharpMenuConstant {K : ℕ} (hK : 36 ≤ K)
    {r : ℝ} (hr : 7 ≤ r) :
    symValueThirtySix r ≤ sharpMenuConstant K 2 := by
  apply le_sharpMenuConstant_of_lowerBound (by norm_num : (1 : ℝ) ≤ 2)
  intro d hd
  have h36 : MenuMeanBound (Fin 36) 36 2 d :=
    SafeAgents.Rough.MenuNormalize.menuMeanBound_of_embedding (Fin.castLEEmb hK)
      (SafeAgents.Rough.MenuNormalize.menuMeanBound_mono_budget hK (hd (Fin K)))
  have hle := SafeAgents.Rough.Cap3.Bridge.coeffSum_le_of_menuMeanBound
    (t := (Finset.univ : Finset (Fin 36))) (by exact ⟨0, by simp⟩) (by simp)
    (q := ThirtySixQOfTwo r) (fun a _ => ThirtySixQOfTwo_pos (by linarith) a) h36
  rwa [coeffSum_ThirtySixQOfTwo_of_seven_le hr] at hle

/-- The rational symmetric ratio `35 / scalarCenterThirtySix`. -/
noncomputable def witnessRThirtySix : ℝ := (875000000000000000000000000000000000000000000000 / 38580062763278493781537626588121966107948215899)

/-- Exact absolute-coefficient-sum value at `witnessRThirtySix`. -/
noncomputable def witnessValueThirtySix : ℝ := (2909636640662628058353454793800572962776099263197357945608457149389205879238921640563180079505857844393614819428848849611771192744309514782301 / 1485447788983314757065550970279201015030815853990944188908603640512873046707203750247964101584092155606385180571151150388228807255690485217699)

lemma witnessRThirtySix_eq_35_div_scalarCenterThirtySix :
    witnessRThirtySix = 35 / scalarCenterThirtySix := by
  norm_num [witnessRThirtySix, scalarCenterThirtySix]

lemma witnessRThirtySix_seven_le : 7 ≤ witnessRThirtySix := by
  norm_num [witnessRThirtySix]

lemma symValueThirtySix_witnessRThirtySix :
    symValueThirtySix witnessRThirtySix = witnessValueThirtySix := by
  norm_num [symValueThirtySix, symDenThirtySix, witnessRThirtySix,
    witnessValueThirtySix]

lemma coeffSum_witnessRThirtySix :
    (∑ a : Fin 36, |menuCoeff (Finset.univ : Finset (Fin 36)) 2
      (ThirtySixQOfTwo witnessRThirtySix) a|) = witnessValueThirtySix := by
  rw [coeffSum_ThirtySixQOfTwo_of_seven_le witnessRThirtySix_seven_le]
  exact symValueThirtySix_witnessRThirtySix

theorem witnessValueThirtySix_le_sharpMenuConstant {K : ℕ} (hK : 36 ≤ K) :
    witnessValueThirtySix ≤ sharpMenuConstant K 2 := by
  have h := ThirtySixQOfTwo_le_sharpMenuConstant hK
    (r := witnessRThirtySix) witnessRThirtySix_seven_le
  rwa [symValueThirtySix_witnessRThirtySix] at h

/-- Near-optimal exact rational bracket for the thirty-six-entry sharp constant. -/
theorem sharpMenuConstant_thirtysix_two_bracket :
    witnessValueThirtySix ≤ sharpMenuConstant 36 2 ∧
      sharpMenuConstant 36 2 ≤ ThirtySixCap :=
  ⟨witnessValueThirtySix_le_sharpMenuConstant (by norm_num),
    sharpMenuConstant_thirtysix_two_le_thirtySixCap⟩

lemma thirtysix_two_bracket_width_lt_1e46 :
    0 < ThirtySixCap - witnessValueThirtySix ∧
      ThirtySixCap - witnessValueThirtySix < 1 / 10 ^ 46 := by
  constructor <;> norm_num [ThirtySixCap, witnessValueThirtySix]

lemma thirtysix_two_bracket_width_lt_1e45 :
    0 < ThirtySixCap - witnessValueThirtySix ∧
      ThirtySixCap - witnessValueThirtySix < 1 / 10 ^ 45 := by
  have h := thirtysix_two_bracket_width_lt_1e46
  exact ⟨h.1, lt_trans h.2 (by norm_num)⟩

lemma thirtysix_two_bracket_width_lt_1e43 :
    0 < ThirtySixCap - witnessValueThirtySix ∧
      ThirtySixCap - witnessValueThirtySix < 1 / 10 ^ 43 := by
  have h := thirtysix_two_bracket_width_lt_1e45
  exact ⟨h.1, lt_trans h.2 (by norm_num)⟩

lemma thirtysix_two_bracket_width_lt_1e34 :
    0 < ThirtySixCap - witnessValueThirtySix ∧
      ThirtySixCap - witnessValueThirtySix < 1 / 10 ^ 34 := by
  have h := thirtysix_two_bracket_width_lt_1e43
  exact ⟨h.1, lt_trans h.2 (by norm_num)⟩

lemma thirtysix_two_bracket_width_lt_1e20 :
    0 < ThirtySixCap - witnessValueThirtySix ∧
      ThirtySixCap - witnessValueThirtySix < 1 / 10 ^ 20 := by
  have h := thirtysix_two_bracket_width_lt_1e34
  exact ⟨h.1, lt_trans h.2 (by norm_num)⟩

end SafeAgents.Rough.Cap4.ThirtySixTwoMergeM7
