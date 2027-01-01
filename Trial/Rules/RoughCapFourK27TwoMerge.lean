import Trial.Rules.RoughCapFourK25TwoMerge

/-!
# Twenty-seven-entry exponent-two cap by merging negative coefficients

For at most twenty-seven entries there are at most twenty-six negative
coefficients.  Cauchy--Schwarz and the general normalized merge reduce the
absolute coefficient sum to `52 / (26 + X²) - 1 / (1 + X)`.  The exact
square-plus-nonnegative-linear certificate below bounds this scalar envelope.
A rational symmetric witness gives a sharp-constant bracket of width below
`10⁻³⁴`.

The maximizing critical point satisfies
`X⁴ - 104X³ - 156X² - 104X + 676 = 0`.  The rational center used below is a
40-digit truncation of its relevant positive root; all subsequent constants
are exact rational numbers, and the certificate itself needs no numerical
approximation.
-/

namespace SafeAgents.Rough.Cap4.TwentySevenTwoMergeM2

open scoped Real
open Finset Set
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.FiniteMenuCap
open SafeAgents.Rough.Cap3.SharpBudget
open SafeAgents.Rough.Cap3.Bridge

variable {A : Type} [DecidableEq A]

/-! ## Exponent-two upper bound for `K = 27` -/

/-- Positive scalar cap for the twenty-seven-entry envelope. -/
noncomputable def TwentySevenPosCap : ℝ := (14434591832047647830897913053798897 / 10000000000000000000000000000000000)

/-- Absolute-coefficient cap for twenty-seven entries at exponent two. -/
noncomputable def TwentySevenCap : ℝ := (9434591832047647830897913053798897 / 5000000000000000000000000000000000)

/-- Center of the square in the exact scalar certificate. -/
noncomputable def scalarCenterTwentySeven : ℝ := (13488299871544928749453304857669307877521 / 10000000000000000000000000000000000000000)

/-- Linear factor multiplying the square in the scalar certificate. -/
noncomputable def scalarSquareLinearTwentySeven : ℝ := (316871062314250005133749929163544039811321002375279357021009268237040894337 / 50000000000000000000000000000000000000000000000000000000000000000000000000)

/-- Remaining nonnegative linear coefficient in the scalar certificate. -/
noncomputable def scalarLinearCoeffTwentySeven : ℝ := (235350357780259800507552460940398046155010300516522839085557767291934131295495731 / 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)

/-- Remaining positive constant in the scalar certificate. -/
noncomputable def scalarConstantTwentySeven : ℝ := (664009785807512164489173424851029556240600300404656808954147698120272557997938307942469297526801831504869781072291212383 / 5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)

/-- Exact square-plus-nonnegative-linear certificate for the `n = 26` scalar
envelope.  Every coefficient on the right is nonnegative on `X ≥ 0`. -/
lemma normalized_twentyseven_le_twentySevenPosCap {X : ℝ} (hX : 0 ≤ X) :
    52 / (26 + X ^ 2) - 1 / (1 + X) ≤ TwentySevenPosCap := by
  have hXden : 0 < 1 + X := by linarith
  have hXsqden : 0 < 26 + X ^ 2 := by positivity
  have hden : 0 < (26 + X ^ 2) * (1 + X) := mul_pos hXsqden hXden
  have hg : 52 / (26 + X ^ 2) - 1 / (1 + X) =
      (-X ^ 2 + 52 * X + 26) / ((26 + X ^ 2) * (1 + X)) := by
    field_simp [hXden.ne', hXsqden.ne']
    ring
  rw [hg, div_le_iff₀ hden]
  have hfac : 0 ≤ TwentySevenPosCap * X + scalarSquareLinearTwentySeven := by
    have hmul : 0 ≤ TwentySevenPosCap * X :=
      mul_nonneg (by norm_num [TwentySevenPosCap]) hX
    have hq : 0 ≤ scalarSquareLinearTwentySeven := by
      norm_num [scalarSquareLinearTwentySeven]
    linarith
  have hprod : 0 ≤ (TwentySevenPosCap * X + scalarSquareLinearTwentySeven) *
      (X - scalarCenterTwentySeven) ^ 2 := mul_nonneg hfac (sq_nonneg _)
  have hlin : 0 ≤ scalarLinearCoeffTwentySeven * X :=
    mul_nonneg (by norm_num [scalarLinearCoeffTwentySeven]) hX
  have hconst : 0 ≤ scalarConstantTwentySeven := by
    norm_num [scalarConstantTwentySeven]
  have hid : TwentySevenPosCap * ((26 + X ^ 2) * (1 + X)) -
      (-X ^ 2 + 52 * X + 26) =
      (TwentySevenPosCap * X + scalarSquareLinearTwentySeven) *
          (X - scalarCenterTwentySeven) ^ 2 +
        scalarLinearCoeffTwentySeven * X + scalarConstantTwentySeven := by
    simp only [TwentySevenPosCap, scalarSquareLinearTwentySeven, scalarCenterTwentySeven,
      scalarLinearCoeffTwentySeven, scalarConstantTwentySeven]
    ring
  have hP : 0 ≤ TwentySevenPosCap * ((26 + X ^ 2) * (1 + X)) -
      (-X ^ 2 + 52 * X + 26) := by
    rw [hid]
    exact add_nonneg (add_nonneg hprod hlin) hconst
  linarith

/-- Cauchy reduction for the twenty-seven-entry scalar envelope. -/
lemma normalized_twentyseven_le_twentySevenPosCap_of_sq_sum_le {X Y : ℝ}
    (hX : 0 ≤ X) (hXY : X ^ 2 ≤ 26 * Y) :
    2 / (1 + Y) - 1 / (1 + X) ≤ TwentySevenPosCap := by
  have hY : 0 ≤ Y := by nlinarith [sq_nonneg X]
  have hYden : 0 < 1 + Y := by linarith
  have hXsqden : 0 < 26 + X ^ 2 := by positivity
  have hcompare : 2 / (1 + Y) ≤ 52 / (26 + X ^ 2) := by
    apply (div_le_div_iff₀ hYden hXsqden).2
    nlinarith
  exact (sub_le_sub_right hcompare (1 / (1 + X))).trans
    (normalized_twentyseven_le_twentySevenPosCap hX)

/-- Twenty-seven-entry exponent-two absolute-coefficient cap. -/
lemma sum_abs_menuCoeff_two_le_twentySevenCap {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 27) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) :
    (∑ a ∈ t, |SafeAgents.Rough.menuCoeff t 2 q a|) ≤ TwentySevenCap := by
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
    (A := A) (t := t) 27 (by norm_num) ht hcard hp hpsum
    (c := TwentySevenPosCap)
    (fun hX hXY => normalized_twentyseven_le_twentySevenPosCap_of_sq_sum_le hX hXY)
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
        2 * TwentySevenPosCap - 1 := hbound
    _ = TwentySevenCap := by norm_num [TwentySevenPosCap, TwentySevenCap]

/-- The twenty-seven-entry cap packaged as a finite menu-mean bound. -/
lemma menuMeanBound_fin_twentyseven_two_twentySevenCap :
    MenuMeanBound (Fin 27) 27 2 TwentySevenCap := by
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_two_le_twentySevenCap ht hcard hq

/-- The twenty-seven-entry cap uniformly over all action types. -/
lemma universalMenuBound_twentyseven_two_twentySevenCap :
    UniversalMenuBound 27 2 TwentySevenCap := by
  classical
  intro Ar
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_two_le_twentySevenCap ht hcard hq

/-- Upper bound for the sharp twenty-seven-entry exponent-two constant. -/
lemma sharpMenuConstant_twentyseven_two_le_twentySevenCap :
    sharpMenuConstant 27 2 ≤ TwentySevenCap :=
  sharpMenuConstant_le_of_bound (by norm_num) universalMenuBound_twentyseven_two_twentySevenCap


/-! ## A matching symmetric twenty-seven-entry witness -/

/-- Expansion of a finite sum over `Fin 26`. -/
lemma sum_univ_twentysix {M : Type} [AddCommMonoid M] (f : Fin 26 → M) :
    ∑ i, f i = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 + f 11 + f 12 + f 13 + f 14 + f 15 + f 16 + f 17 + f 18 + f 19 + f 20 + f 21 + f 22 + f 23 + f 24 + f 25 := by
  rw [Fin.sum_univ_castSucc,
    SafeAgents.Rough.Cap4.TwentyFiveTwoMergeM6.sum_univ_twentyfive]
  rfl

/-- Expansion of a finite sum over `Fin 27`. -/
lemma sum_univ_twentyseven {M : Type} [AddCommMonoid M] (f : Fin 27 → M) :
    ∑ i, f i = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 + f 11 + f 12 + f 13 + f 14 + f 15 + f 16 + f 17 + f 18 + f 19 + f 20 + f 21 + f 22 + f 23 + f 24 + f 25 + f 26 := by
  rw [Fin.sum_univ_castSucc, sum_univ_twentysix]
  rfl

/-- The symmetric twenty-seven-entry menu `(1, r, ..., r)`. -/
noncomputable def TwentySevenQOfTwo (r : ℝ) : Fin 27 → ℝ :=
  fun i => if i = 0 then 1 else r

lemma TwentySevenQOfTwo_pos {r : ℝ} (hr : 0 < r) : ∀ i, 0 < TwentySevenQOfTwo r i := by
  intro i
  fin_cases i <;> norm_num [TwentySevenQOfTwo, hr]

noncomputable def symDenTwentySevenTwo (r : ℝ) : ℝ := (r ^ 2 + 26) * (r + 26)
noncomputable def symZeroTwentySevenTwo (r : ℝ) : ℝ :=
  (r ^ 3 + 52 * r ^ 2 - 26 * r) / symDenTwentySevenTwo r
noncomputable def symOtherTwentySevenTwo (r : ℝ) : ℝ :=
  (-r ^ 2 + 2 * r + 26) / symDenTwentySevenTwo r
noncomputable def symValueTwentySevenTwo (r : ℝ) : ℝ :=
  (r ^ 3 + 78 * r ^ 2 - 78 * r - 676) / symDenTwentySevenTwo r

lemma symDenTwentySevenTwo_pos {r : ℝ} (hr : 0 < r) : 0 < symDenTwentySevenTwo r := by
  unfold symDenTwentySevenTwo
  positivity

set_option maxHeartbeats 2000000 in
/-- Exact formula for the exponent-two coefficients of the symmetric menu. -/
lemma menuCoeff_TwentySevenQOfTwo_apply {r : ℝ} (hr : 0 < r) (a : Fin 27) :
    menuCoeff (Finset.univ : Finset (Fin 27)) 2 (TwentySevenQOfTwo r) a =
      if a = 0 then symZeroTwentySevenTwo r else symOtherTwentySevenTwo r := by
  fin_cases a <;>
    norm_num [TwentySevenQOfTwo, symZeroTwentySevenTwo, symOtherTwentySevenTwo,
      symDenTwentySevenTwo, menuCoeff, menuDenWeight, menuNumWeight,
      sum_univ_twentyseven, Real.rpow_neg, Real.rpow_neg_one,
      Real.rpow_natCast] <;>
    field_simp [hr.ne'] <;> ring

/-- In the one-positive/26-negative sign regime, the absolute sum is
`symValueTwentySevenTwo`. -/
lemma coeffSum_TwentySevenQOfTwo_of_seven_le {r : ℝ} (hr : 7 ≤ r) :
    (∑ a : Fin 27, |menuCoeff (Finset.univ : Finset (Fin 27)) 2
      (TwentySevenQOfTwo r) a|) = symValueTwentySevenTwo r := by
  have hr0 : 0 < r := by linarith
  have hD := symDenTwentySevenTwo_pos hr0
  have hzeroNum : 0 ≤ r ^ 3 + 52 * r ^ 2 - 26 * r := by
    rw [show r ^ 3 + 52 * r ^ 2 - 26 * r =
      r * (r ^ 2 + 52 * r - 26) by ring]
    exact mul_nonneg hr0.le (by nlinarith [sq_nonneg (r - 7), hr])
  have hotherNum : -r ^ 2 + 2 * r + 26 ≤ 0 := by
    have hnon : 0 ≤ (r - 7) * (r + 5) := mul_nonneg (by linarith) (by linarith)
    nlinarith
  have hzero : 0 ≤ symZeroTwentySevenTwo r := div_nonneg hzeroNum hD.le
  have hother : symOtherTwentySevenTwo r ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg hotherNum hD.le
  have h0abs : |menuCoeff (Finset.univ : Finset (Fin 27)) 2
      (TwentySevenQOfTwo r) 0| = symZeroTwentySevenTwo r := by
    rw [menuCoeff_TwentySevenQOfTwo_apply hr0 0]
    simp [abs_of_nonneg hzero]
  have hotherAbs : ∀ a ∈ (Finset.univ.erase (0 : Fin 27)),
      |menuCoeff (Finset.univ : Finset (Fin 27)) 2 (TwentySevenQOfTwo r) a| =
        -symOtherTwentySevenTwo r := by
    intro a ha
    have ha0 : a ≠ 0 := (Finset.mem_erase.mp ha).1
    rw [menuCoeff_TwentySevenQOfTwo_apply hr0 a]
    simp [ha0, abs_of_nonpos hother]
  have hsplit : (∑ a : Fin 27, |menuCoeff (Finset.univ : Finset (Fin 27)) 2
      (TwentySevenQOfTwo r) a|) =
      |menuCoeff (Finset.univ : Finset (Fin 27)) 2 (TwentySevenQOfTwo r) 0| +
        ∑ a ∈ (Finset.univ.erase (0 : Fin 27)),
          |menuCoeff (Finset.univ : Finset (Fin 27)) 2 (TwentySevenQOfTwo r) a| := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin 27))]
  rw [hsplit, h0abs, Finset.sum_congr rfl hotherAbs, Finset.sum_const]
  simp only [nsmul_eq_mul]
  have hcard : ((Finset.univ.erase (0 : Fin 27)).card : ℝ) = 26 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _)]
    norm_num
  rw [hcard]
  unfold symValueTwentySevenTwo symZeroTwentySevenTwo symOtherTwentySevenTwo
  field_simp [hD.ne']
  ring

/-- Every point in the symmetric sign regime lower-bounds every sharp
constant with budget at least 27. -/
theorem TwentySevenQOfTwo_le_sharpMenuConstant {K : ℕ} (hK : 27 ≤ K)
    {r : ℝ} (hr : 7 ≤ r) :
    symValueTwentySevenTwo r ≤ sharpMenuConstant K 2 := by
  apply le_sharpMenuConstant_of_lowerBound (by norm_num : (1 : ℝ) ≤ 2)
  intro d hd
  have h27 : MenuMeanBound (Fin 27) 27 2 d :=
    SafeAgents.Rough.MenuNormalize.menuMeanBound_of_embedding (Fin.castLEEmb hK)
      (SafeAgents.Rough.MenuNormalize.menuMeanBound_mono_budget hK (hd (Fin K)))
  have hle := SafeAgents.Rough.Cap3.Bridge.coeffSum_le_of_menuMeanBound
    (t := (Finset.univ : Finset (Fin 27))) (by exact ⟨0, by simp⟩) (by simp)
    (q := TwentySevenQOfTwo r) (fun a _ => TwentySevenQOfTwo_pos (by linarith) a) h27
  rwa [coeffSum_TwentySevenQOfTwo_of_seven_le hr] at hle

/-- The rational symmetric ratio `26 / scalarCenterTwentySeven`. -/
noncomputable def witnessRTwentySeven : ℝ := (260000000000000000000000000000000000000000 / 13488299871544928749453304857669307877521)

/-- Exact absolute-coefficient-sum value at `witnessRTwentySeven`. -/
noncomputable def witnessValueTwentySeven : ℝ := (13699636499775179380421837912898995774336056996797567573156693082434994151689709386091636690465178405139848105867323256471 / 7260322833066251749161520247504582350112059048783865051342588620067437701783389633908363309534821594860151894132676743529)

lemma witnessRTwentySeven_eq_26_div_scalarCenterTwentySeven :
    witnessRTwentySeven = 26 / scalarCenterTwentySeven := by
  norm_num [witnessRTwentySeven, scalarCenterTwentySeven]

lemma witnessRTwentySeven_seven_le : 7 ≤ witnessRTwentySeven := by
  norm_num [witnessRTwentySeven]

lemma symValueTwentySevenTwo_witnessRTwentySeven :
    symValueTwentySevenTwo witnessRTwentySeven = witnessValueTwentySeven := by
  norm_num [symValueTwentySevenTwo, symDenTwentySevenTwo, witnessRTwentySeven,
    witnessValueTwentySeven]

lemma coeffSum_witnessRTwentySeven :
    (∑ a : Fin 27, |menuCoeff (Finset.univ : Finset (Fin 27)) 2
      (TwentySevenQOfTwo witnessRTwentySeven) a|) = witnessValueTwentySeven := by
  rw [coeffSum_TwentySevenQOfTwo_of_seven_le witnessRTwentySeven_seven_le]
  exact symValueTwentySevenTwo_witnessRTwentySeven

theorem witnessValueTwentySeven_le_sharpMenuConstant {K : ℕ} (hK : 27 ≤ K) :
    witnessValueTwentySeven ≤ sharpMenuConstant K 2 := by
  have h := TwentySevenQOfTwo_le_sharpMenuConstant hK
    (r := witnessRTwentySeven) witnessRTwentySeven_seven_le
  rwa [symValueTwentySevenTwo_witnessRTwentySeven] at h

/-- Near-optimal exact rational bracket for the twenty-seven-entry sharp constant. -/
theorem sharpMenuConstant_twentyseven_two_bracket :
    witnessValueTwentySeven ≤ sharpMenuConstant 27 2 ∧
      sharpMenuConstant 27 2 ≤ TwentySevenCap :=
  ⟨witnessValueTwentySeven_le_sharpMenuConstant (by norm_num),
    sharpMenuConstant_twentyseven_two_le_twentySevenCap⟩

lemma twentyseven_two_bracket_width_lt_1e34 :
    0 < TwentySevenCap - witnessValueTwentySeven ∧
      TwentySevenCap - witnessValueTwentySeven < 1 / 10 ^ 34 := by
  constructor <;> norm_num [TwentySevenCap, witnessValueTwentySeven]

lemma twentyseven_two_bracket_width_lt_1e30 :
    0 < TwentySevenCap - witnessValueTwentySeven ∧
      TwentySevenCap - witnessValueTwentySeven < 1 / 10 ^ 30 := by
  have h := twentyseven_two_bracket_width_lt_1e34
  exact ⟨h.1, lt_trans h.2 (by norm_num)⟩

lemma twentyseven_two_bracket_width_lt_1e20 :
    0 < TwentySevenCap - witnessValueTwentySeven ∧
      TwentySevenCap - witnessValueTwentySeven < 1 / 10 ^ 20 := by
  have h := twentyseven_two_bracket_width_lt_1e30
  exact ⟨h.1, lt_trans h.2 (by norm_num)⟩

end SafeAgents.Rough.Cap4.TwentySevenTwoMergeM2
