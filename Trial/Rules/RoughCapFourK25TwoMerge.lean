import Trial.Rules.RoughCapFourK24TwoMerge

/-!
# Twenty-five-entry exponent-two cap by merging negative coefficients

For at most twenty-five entries there are at most twenty-four negative
coefficients.  Cauchy--Schwarz and the general normalized merge reduce the
absolute coefficient sum to `48 / (24 + X²) - 1 / (1 + X)`.  The exact
square-plus-nonnegative-linear certificate below bounds this scalar envelope.
A rational symmetric witness gives a sharp-constant bracket of width below
`10⁻³⁴`.

The maximizing critical point satisfies
`X⁴ - 96X³ - 144X² - 96X + 576 = 0`.  The rational center used below is a
40-digit truncation of its relevant positive root; all subsequent constants
are exact rational numbers, and the certificate itself needs no numerical
approximation.
-/

namespace SafeAgents.Rough.Cap4.TwentyFiveTwoMergeM6

open scoped Real
open Finset Set
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.FiniteMenuCap
open SafeAgents.Rough.Cap3.SharpBudget
open SafeAgents.Rough.Cap3.Bridge

variable {A : Type} [DecidableEq A]

/-! ## Exponent-two upper bound for `K = 25` -/

/-- Positive scalar cap for the twenty-five-entry envelope. -/
noncomputable def TwentyFivePosCap : ℝ := (28672973891380597026244127074612443 / 20000000000000000000000000000000000)

/-- Absolute-coefficient cap for twenty-five entries at exponent two. -/
noncomputable def TwentyFiveCap : ℝ := (18672973891380597026244127074612443 / 10000000000000000000000000000000000)

/-- Center of the square in the exact scalar certificate. -/
noncomputable def scalarCenterTwentyFive : ℝ := (12997723093297786511825633681906011659147 / 10000000000000000000000000000000000000000)

/-- Linear factor multiplying the square in the scalar certificate. -/
noncomputable def scalarSquareLinearTwentyFive : ℝ := (616048244358425069630142746873056618584799614993591261835227005944440966121 / 100000000000000000000000000000000000000000000000000000000000000000000000000)

/-- Remaining nonnegative linear coefficient in the scalar certificate. -/
noncomputable def scalarLinearCoeffTwentyFive : ℝ := (440298545683387775409383069935481606010202942178086364369891345138453048480276361 / 2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)

/-- Remaining positive constant in the scalar certificate. -/
noncomputable def scalarConstantTwentyFive : ℝ := (1245720157735043466009974650433230865370183000272006926485263032013823849761337002526371729752862014095903315421768825311 / 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)

/-- Exact square-plus-nonnegative-linear certificate for the `n = 24` scalar
envelope.  Every coefficient on the right is nonnegative on `X ≥ 0`. -/
lemma normalized_twentyfive_le_twentyFivePosCap {X : ℝ} (hX : 0 ≤ X) :
    48 / (24 + X ^ 2) - 1 / (1 + X) ≤ TwentyFivePosCap := by
  have hXden : 0 < 1 + X := by linarith
  have hXsqden : 0 < 24 + X ^ 2 := by positivity
  have hden : 0 < (24 + X ^ 2) * (1 + X) := mul_pos hXsqden hXden
  have hg : 48 / (24 + X ^ 2) - 1 / (1 + X) =
      (-X ^ 2 + 48 * X + 24) / ((24 + X ^ 2) * (1 + X)) := by
    field_simp [hXden.ne', hXsqden.ne']
    ring
  rw [hg, div_le_iff₀ hden]
  have hfac : 0 ≤ TwentyFivePosCap * X + scalarSquareLinearTwentyFive := by
    have hmul : 0 ≤ TwentyFivePosCap * X :=
      mul_nonneg (by norm_num [TwentyFivePosCap]) hX
    have hq : 0 ≤ scalarSquareLinearTwentyFive := by
      norm_num [scalarSquareLinearTwentyFive]
    linarith
  have hprod : 0 ≤ (TwentyFivePosCap * X + scalarSquareLinearTwentyFive) *
      (X - scalarCenterTwentyFive) ^ 2 := mul_nonneg hfac (sq_nonneg _)
  have hlin : 0 ≤ scalarLinearCoeffTwentyFive * X :=
    mul_nonneg (by norm_num [scalarLinearCoeffTwentyFive]) hX
  have hconst : 0 ≤ scalarConstantTwentyFive := by
    norm_num [scalarConstantTwentyFive]
  have hid : TwentyFivePosCap * ((24 + X ^ 2) * (1 + X)) -
      (-X ^ 2 + 48 * X + 24) =
      (TwentyFivePosCap * X + scalarSquareLinearTwentyFive) *
          (X - scalarCenterTwentyFive) ^ 2 +
        scalarLinearCoeffTwentyFive * X + scalarConstantTwentyFive := by
    simp only [TwentyFivePosCap, scalarSquareLinearTwentyFive, scalarCenterTwentyFive,
      scalarLinearCoeffTwentyFive, scalarConstantTwentyFive]
    ring
  have hP : 0 ≤ TwentyFivePosCap * ((24 + X ^ 2) * (1 + X)) -
      (-X ^ 2 + 48 * X + 24) := by
    rw [hid]
    exact add_nonneg (add_nonneg hprod hlin) hconst
  linarith

/-- Cauchy reduction for the twenty-five-entry scalar envelope. -/
lemma normalized_twentyfive_le_twentyFivePosCap_of_sq_sum_le {X Y : ℝ}
    (hX : 0 ≤ X) (hXY : X ^ 2 ≤ 24 * Y) :
    2 / (1 + Y) - 1 / (1 + X) ≤ TwentyFivePosCap := by
  have hY : 0 ≤ Y := by nlinarith [sq_nonneg X]
  have hYden : 0 < 1 + Y := by linarith
  have hXsqden : 0 < 24 + X ^ 2 := by positivity
  have hcompare : 2 / (1 + Y) ≤ 48 / (24 + X ^ 2) := by
    apply (div_le_div_iff₀ hYden hXsqden).2
    nlinarith
  exact (sub_le_sub_right hcompare (1 / (1 + X))).trans
    (normalized_twentyfive_le_twentyFivePosCap hX)

/-- Twenty-five-entry exponent-two absolute-coefficient cap. -/
lemma sum_abs_menuCoeff_two_le_twentyFiveCap {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 25) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) :
    (∑ a ∈ t, |SafeAgents.Rough.menuCoeff t 2 q a|) ≤ TwentyFiveCap := by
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
    (A := A) (t := t) 25 (by norm_num) ht hcard hp hpsum
    (c := TwentyFivePosCap)
    (fun hX hXY => normalized_twentyfive_le_twentyFivePosCap_of_sq_sum_le hX hXY)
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
        2 * TwentyFivePosCap - 1 := hbound
    _ = TwentyFiveCap := by norm_num [TwentyFivePosCap, TwentyFiveCap]

/-- The twenty-five-entry cap packaged as a finite menu-mean bound. -/
lemma menuMeanBound_fin_twentyfive_two_twentyFiveCap :
    MenuMeanBound (Fin 25) 25 2 TwentyFiveCap := by
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_two_le_twentyFiveCap ht hcard hq

/-- The twenty-five-entry cap uniformly over all action types. -/
lemma universalMenuBound_twentyfive_two_twentyFiveCap :
    UniversalMenuBound 25 2 TwentyFiveCap := by
  classical
  intro Ar
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_two_le_twentyFiveCap ht hcard hq

/-- Upper bound for the sharp twenty-five-entry exponent-two constant. -/
lemma sharpMenuConstant_twentyfive_two_le_twentyFiveCap :
    sharpMenuConstant 25 2 ≤ TwentyFiveCap :=
  sharpMenuConstant_le_of_bound (by norm_num) universalMenuBound_twentyfive_two_twentyFiveCap


/-! ## A matching symmetric twenty-five-entry witness -/

/-- Expansion of a finite sum over `Fin 25`. -/
lemma sum_univ_twentyfive {M : Type} [AddCommMonoid M] (f : Fin 25 → M) :
    ∑ i, f i = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 + f 11 + f 12 + f 13 + f 14 + f 15 + f 16 + f 17 + f 18 + f 19 + f 20 + f 21 + f 22 + f 23 + f 24 := by
  rw [Fin.sum_univ_castSucc,
    SafeAgents.Rough.Cap4.TwentyFourTwoMergeM1.sum_univ_twentyfour]
  rfl

/-- The symmetric twenty-five-entry menu `(1, r, ..., r)`. -/
noncomputable def TwentyFiveQOfTwo (r : ℝ) : Fin 25 → ℝ :=
  fun i => if i = 0 then 1 else r

lemma TwentyFiveQOfTwo_pos {r : ℝ} (hr : 0 < r) : ∀ i, 0 < TwentyFiveQOfTwo r i := by
  intro i
  fin_cases i <;> norm_num [TwentyFiveQOfTwo, hr]

noncomputable def symDenTwentyFiveTwo (r : ℝ) : ℝ := (r ^ 2 + 24) * (r + 24)
noncomputable def symZeroTwentyFiveTwo (r : ℝ) : ℝ :=
  (r ^ 3 + 48 * r ^ 2 - 24 * r) / symDenTwentyFiveTwo r
noncomputable def symOtherTwentyFiveTwo (r : ℝ) : ℝ :=
  (-r ^ 2 + 2 * r + 24) / symDenTwentyFiveTwo r
noncomputable def symValueTwentyFiveTwo (r : ℝ) : ℝ :=
  (r ^ 3 + 72 * r ^ 2 - 72 * r - 576) / symDenTwentyFiveTwo r

lemma symDenTwentyFiveTwo_pos {r : ℝ} (hr : 0 < r) : 0 < symDenTwentyFiveTwo r := by
  unfold symDenTwentyFiveTwo
  positivity

set_option maxHeartbeats 2000000 in
/-- Exact formula for the exponent-two coefficients of the symmetric menu. -/
lemma menuCoeff_TwentyFiveQOfTwo_apply {r : ℝ} (hr : 0 < r) (a : Fin 25) :
    menuCoeff (Finset.univ : Finset (Fin 25)) 2 (TwentyFiveQOfTwo r) a =
      if a = 0 then symZeroTwentyFiveTwo r else symOtherTwentyFiveTwo r := by
  fin_cases a <;>
    norm_num [TwentyFiveQOfTwo, symZeroTwentyFiveTwo, symOtherTwentyFiveTwo,
      symDenTwentyFiveTwo, menuCoeff, menuDenWeight, menuNumWeight,
      sum_univ_twentyfive, Real.rpow_neg, Real.rpow_neg_one,
      Real.rpow_natCast] <;>
    field_simp [hr.ne'] <;> ring

/-- In the one-positive/24-negative sign regime, the absolute sum is
`symValueTwentyFiveTwo`. -/
lemma coeffSum_TwentyFiveQOfTwo_of_six_le {r : ℝ} (hr : 6 ≤ r) :
    (∑ a : Fin 25, |menuCoeff (Finset.univ : Finset (Fin 25)) 2
      (TwentyFiveQOfTwo r) a|) = symValueTwentyFiveTwo r := by
  have hr0 : 0 < r := by linarith
  have hD := symDenTwentyFiveTwo_pos hr0
  have hzeroNum : 0 ≤ r ^ 3 + 48 * r ^ 2 - 24 * r := by
    rw [show r ^ 3 + 48 * r ^ 2 - 24 * r =
      r * (r ^ 2 + 48 * r - 24) by ring]
    exact mul_nonneg hr0.le (by nlinarith [sq_nonneg (r - 6), hr])
  have hotherNum : -r ^ 2 + 2 * r + 24 ≤ 0 := by
    have hnon : 0 ≤ (r - 6) * (r + 4) := mul_nonneg (by linarith) (by linarith)
    nlinarith
  have hzero : 0 ≤ symZeroTwentyFiveTwo r := div_nonneg hzeroNum hD.le
  have hother : symOtherTwentyFiveTwo r ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg hotherNum hD.le
  have h0abs : |menuCoeff (Finset.univ : Finset (Fin 25)) 2
      (TwentyFiveQOfTwo r) 0| = symZeroTwentyFiveTwo r := by
    rw [menuCoeff_TwentyFiveQOfTwo_apply hr0 0]
    simp [abs_of_nonneg hzero]
  have hotherAbs : ∀ a ∈ (Finset.univ.erase (0 : Fin 25)),
      |menuCoeff (Finset.univ : Finset (Fin 25)) 2 (TwentyFiveQOfTwo r) a| =
        -symOtherTwentyFiveTwo r := by
    intro a ha
    have ha0 : a ≠ 0 := (Finset.mem_erase.mp ha).1
    rw [menuCoeff_TwentyFiveQOfTwo_apply hr0 a]
    simp [ha0, abs_of_nonpos hother]
  have hsplit : (∑ a : Fin 25, |menuCoeff (Finset.univ : Finset (Fin 25)) 2
      (TwentyFiveQOfTwo r) a|) =
      |menuCoeff (Finset.univ : Finset (Fin 25)) 2 (TwentyFiveQOfTwo r) 0| +
        ∑ a ∈ (Finset.univ.erase (0 : Fin 25)),
          |menuCoeff (Finset.univ : Finset (Fin 25)) 2 (TwentyFiveQOfTwo r) a| := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin 25))]
  rw [hsplit, h0abs, Finset.sum_congr rfl hotherAbs, Finset.sum_const]
  simp only [nsmul_eq_mul]
  have hcard : ((Finset.univ.erase (0 : Fin 25)).card : ℝ) = 24 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _)]
    norm_num
  rw [hcard]
  unfold symValueTwentyFiveTwo symZeroTwentyFiveTwo symOtherTwentyFiveTwo
  field_simp [hD.ne']
  ring

/-- Every point in the symmetric sign regime lower-bounds every sharp
constant with budget at least 25. -/
theorem TwentyFiveQOfTwo_le_sharpMenuConstant {K : ℕ} (hK : 25 ≤ K)
    {r : ℝ} (hr : 6 ≤ r) :
    symValueTwentyFiveTwo r ≤ sharpMenuConstant K 2 := by
  apply le_sharpMenuConstant_of_lowerBound (by norm_num : (1 : ℝ) ≤ 2)
  intro d hd
  have h25 : MenuMeanBound (Fin 25) 25 2 d :=
    SafeAgents.Rough.MenuNormalize.menuMeanBound_of_embedding (Fin.castLEEmb hK)
      (SafeAgents.Rough.MenuNormalize.menuMeanBound_mono_budget hK (hd (Fin K)))
  have hle := SafeAgents.Rough.Cap3.Bridge.coeffSum_le_of_menuMeanBound
    (t := (Finset.univ : Finset (Fin 25))) (by exact ⟨0, by simp⟩) (by simp)
    (q := TwentyFiveQOfTwo r) (fun a _ => TwentyFiveQOfTwo_pos (by linarith) a) h25
  rwa [coeffSum_TwentyFiveQOfTwo_of_six_le hr] at hle

/-- The rational symmetric ratio `24 / scalarCenterTwentyFive`. -/
noncomputable def witnessRTwentyFive : ℝ := (80000000000000000000000000000000000000000 / 4332574364432595503941877893968670553049)

/-- Exact absolute-coefficient-sum value at `witnessRTwentyFive`. -/
noncomputable def witnessValueTwentyFive : ℝ := (36773178764321543603633922489766216476728668683833913169796775025150617260291784226743873950330210360168653013555752610159 / 19693263096831062701593648026999940524115572421340452897027253194937887408316431713256126049669789639831346986444247389841)

lemma witnessRTwentyFive_eq_24_div_scalarCenterTwentyFive :
    witnessRTwentyFive = 24 / scalarCenterTwentyFive := by
  norm_num [witnessRTwentyFive, scalarCenterTwentyFive]

lemma witnessRTwentyFive_six_le : 6 ≤ witnessRTwentyFive := by
  norm_num [witnessRTwentyFive]

lemma symValueTwentyFiveTwo_witnessRTwentyFive :
    symValueTwentyFiveTwo witnessRTwentyFive = witnessValueTwentyFive := by
  norm_num [symValueTwentyFiveTwo, symDenTwentyFiveTwo, witnessRTwentyFive,
    witnessValueTwentyFive]

lemma coeffSum_witnessRTwentyFive :
    (∑ a : Fin 25, |menuCoeff (Finset.univ : Finset (Fin 25)) 2
      (TwentyFiveQOfTwo witnessRTwentyFive) a|) = witnessValueTwentyFive := by
  rw [coeffSum_TwentyFiveQOfTwo_of_six_le witnessRTwentyFive_six_le]
  exact symValueTwentyFiveTwo_witnessRTwentyFive

theorem witnessValueTwentyFive_le_sharpMenuConstant {K : ℕ} (hK : 25 ≤ K) :
    witnessValueTwentyFive ≤ sharpMenuConstant K 2 := by
  have h := TwentyFiveQOfTwo_le_sharpMenuConstant hK
    (r := witnessRTwentyFive) witnessRTwentyFive_six_le
  rwa [symValueTwentyFiveTwo_witnessRTwentyFive] at h

/-- Near-optimal exact rational bracket for the twenty-five-entry sharp constant. -/
theorem sharpMenuConstant_twentyfive_two_bracket :
    witnessValueTwentyFive ≤ sharpMenuConstant 25 2 ∧
      sharpMenuConstant 25 2 ≤ TwentyFiveCap :=
  ⟨witnessValueTwentyFive_le_sharpMenuConstant (by norm_num),
    sharpMenuConstant_twentyfive_two_le_twentyFiveCap⟩

lemma twentyfive_two_bracket_width_lt_1e34 :
    0 < TwentyFiveCap - witnessValueTwentyFive ∧
      TwentyFiveCap - witnessValueTwentyFive < 1 / 10 ^ 34 := by
  constructor <;> norm_num [TwentyFiveCap, witnessValueTwentyFive]

lemma twentyfive_two_bracket_width_lt_1e30 :
    0 < TwentyFiveCap - witnessValueTwentyFive ∧
      TwentyFiveCap - witnessValueTwentyFive < 1 / 10 ^ 30 := by
  have h := twentyfive_two_bracket_width_lt_1e34
  exact ⟨h.1, lt_trans h.2 (by norm_num)⟩

lemma twentyfive_two_bracket_width_lt_1e20 :
    0 < TwentyFiveCap - witnessValueTwentyFive ∧
      TwentyFiveCap - witnessValueTwentyFive < 1 / 10 ^ 20 := by
  have h := twentyfive_two_bracket_width_lt_1e30
  exact ⟨h.1, lt_trans h.2 (by norm_num)⟩

end SafeAgents.Rough.Cap4.TwentyFiveTwoMergeM6
