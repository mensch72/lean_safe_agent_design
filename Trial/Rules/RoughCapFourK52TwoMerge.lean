import Trial.Rules.RoughCapFourK51TwoMerge

/-!
# Fifty-two-entry exponent-two cap by merging negative coefficients

For at most fifty-two entries there are at most fifty-one negative coefficients.
Cauchy--Schwarz and the general normalized merge reduce the absolute
coefficient sum to `102 / (51 + X²) - 1 / (1 + X)`.  The exact
square-plus-nonnegative-linear certificate below bounds this scalar envelope.
A rational symmetric witness gives a sharp-constant bracket of width below
`10⁻⁵⁰`.

The maximizing critical point satisfies
`X⁴ - 204X³ - 306X² - 204X + 2601 = 0`.  The rational center used below is a
70-decimal truncation of its relevant positive root; all subsequent constants
are exact rational numbers, and the certificate itself needs no numerical
approximation.
-/

namespace SafeAgents.Rough.Cap4.FiftyTwoTwoMerge

open scoped Real
open Finset Set
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.FiniteMenuCap
open SafeAgents.Rough.Cap3.SharpBudget
open SafeAgents.Rough.Cap3.Bridge

variable {A : Type} [DecidableEq A]

/-! ## Exponent-two upper bound for `K = 52` -/

/-- Positive scalar cap for the forty-three-entry envelope. -/
noncomputable def FiftyTwoPosCap : ℝ := (15234142900641827240602694802200415283657541945970200710889906735626949 / 10000000000000000000000000000000000000000000000000000000000000000000000)

/-- Absolute-coefficient cap for fiftytwo entries at exponent two. -/
noncomputable def FiftyTwoCap : ℝ := (10234142900641827240602694802200415283657541945970200710889906735626949 / 5000000000000000000000000000000000000000000000000000000000000000000000)

/-- Center of the square in the exact scalar certificate. -/
noncomputable def scalarCenterFiftyTwo : ℝ := (18191775683970458223886446903619122815677257877735687750941009072268777 / 10000000000000000000000000000000000000000000000000000000000000000000000)

/-- Linear factor multiplying the square in the scalar certificate. -/
noncomputable def scalarSquareLinearFiftyTwo : ℝ := (403306824889236313353085759604895560631553651446965796385374814587967334481965280666679298406060613330357254589990792017104471079362932471373 / 50000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)

/-- Remaining nonnegative linear coefficient in the scalar certificate. -/
noncomputable def scalarLinearCoeffFiftyTwo : ℝ := (2800727671565907058271767953229797786381916109771155981060530316851844765838612108010678429846826912662533587410125432344920399912590142662463 / 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)

/-- Remaining positive constant in the scalar certificate. -/
noncomputable def scalarConstantFiftyTwo : ℝ := (25129433147335375661107037504552111002041741719184466821888630406796826323747834772651025023752340571247006564737225146929949984902044637214719409431545787399175376850247002519110309845478861493763947453758394083 / 5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)

/-- Exact square-plus-nonnegative-linear certificate for the `n = 51` scalar
envelope.  Every coefficient on the right is nonnegative on `X ≥ 0`. -/
lemma normalized_fiftytwo_le_fortyThreePosCap {X : ℝ} (hX : 0 ≤ X) :
    102 / (51 + X ^ 2) - 1 / (1 + X) ≤ FiftyTwoPosCap := by
  have hXden : 0 < 1 + X := by linarith
  have hXsqden : 0 < 51 + X ^ 2 := by positivity
  have hden : 0 < (51 + X ^ 2) * (1 + X) := mul_pos hXsqden hXden
  have hg : 102 / (51 + X ^ 2) - 1 / (1 + X) =
      (-X ^ 2 + 102 * X + 51) / ((51 + X ^ 2) * (1 + X)) := by
    field_simp [hXden.ne', hXsqden.ne']
    ring
  rw [hg, div_le_iff₀ hden]
  have hfac : 0 ≤ FiftyTwoPosCap * X + scalarSquareLinearFiftyTwo := by
    have hmul : 0 ≤ FiftyTwoPosCap * X :=
      mul_nonneg (by norm_num [FiftyTwoPosCap]) hX
    have hq : 0 ≤ scalarSquareLinearFiftyTwo := by
      norm_num [scalarSquareLinearFiftyTwo]
    linarith
  have hprod : 0 ≤ (FiftyTwoPosCap * X + scalarSquareLinearFiftyTwo) *
      (X - scalarCenterFiftyTwo) ^ 2 := mul_nonneg hfac (sq_nonneg _)
  have hlin : 0 ≤ scalarLinearCoeffFiftyTwo * X :=
    mul_nonneg (by norm_num [scalarLinearCoeffFiftyTwo]) hX
  have hconst : 0 ≤ scalarConstantFiftyTwo := by
    norm_num [scalarConstantFiftyTwo]
  have hid : FiftyTwoPosCap * ((51 + X ^ 2) * (1 + X)) -
      (-X ^ 2 + 102 * X + 51) =
      (FiftyTwoPosCap * X + scalarSquareLinearFiftyTwo) *
          (X - scalarCenterFiftyTwo) ^ 2 +
        scalarLinearCoeffFiftyTwo * X + scalarConstantFiftyTwo := by
    simp only [FiftyTwoPosCap, scalarSquareLinearFiftyTwo, scalarCenterFiftyTwo,
      scalarLinearCoeffFiftyTwo, scalarConstantFiftyTwo]
    ring_nf
  have hP : 0 ≤ FiftyTwoPosCap * ((51 + X ^ 2) * (1 + X)) -
      (-X ^ 2 + 102 * X + 51) := by
    rw [hid]
    exact add_nonneg (add_nonneg hprod hlin) hconst
  linarith

/-- Cauchy reduction for the forty-three-entry scalar envelope. -/
lemma normalized_fiftytwo_le_fortyThreePosCap_of_sq_sum_le {X Y : ℝ}
    (hX : 0 ≤ X) (hXY : X ^ 2 ≤ 51 * Y) :
    2 / (1 + Y) - 1 / (1 + X) ≤ FiftyTwoPosCap := by
  have hY : 0 ≤ Y := by nlinarith [sq_nonneg X]
  have hYden : 0 < 1 + Y := by linarith
  have hXsqden : 0 < 51 + X ^ 2 := by positivity
  have hcompare : 2 / (1 + Y) ≤ 102 / (51 + X ^ 2) := by
    apply (div_le_div_iff₀ hYden hXsqden).2
    nlinarith
  exact (sub_le_sub_right hcompare (1 / (1 + X))).trans
    (normalized_fiftytwo_le_fortyThreePosCap hX)

/-- FiftyTwo-entry exponent-two absolute-coefficient cap. -/
lemma sum_abs_menuCoeff_two_le_fortyThreeCap {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 52) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) :
    (∑ a ∈ t, |SafeAgents.Rough.menuCoeff t 2 q a|) ≤ FiftyTwoCap := by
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
    (A := A) (t := t) 52 (by norm_num) ht hcard hp hpsum
    (c := FiftyTwoPosCap)
    (fun hX hXY => normalized_fiftytwo_le_fortyThreePosCap_of_sq_sum_le hX hXY)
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
        2 * FiftyTwoPosCap - 1 := hbound
    _ = FiftyTwoCap := by norm_num [FiftyTwoPosCap, FiftyTwoCap]

/-- The forty-three-entry cap packaged as a finite menu-mean bound. -/
lemma menuMeanBound_fin_fiftytwo_two_fortyThreeCap :
    MenuMeanBound (Fin 52) 52 2 FiftyTwoCap := by
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_two_le_fortyThreeCap ht hcard hq

/-- The forty-three-entry cap uniformly over all action types. -/
lemma universalMenuBound_fiftytwo_two_fortyThreeCap :
    UniversalMenuBound 52 2 FiftyTwoCap := by
  classical
  intro Ar
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_two_le_fortyThreeCap ht hcard hq

/-- Upper bound for the sharp forty-three-entry exponent-two constant. -/
lemma sharpMenuConstant_fiftytwo_two_le_fortyThreeCap :
    sharpMenuConstant 52 2 ≤ FiftyTwoCap :=
  sharpMenuConstant_le_of_bound (by norm_num) universalMenuBound_fiftytwo_two_fortyThreeCap


/-! ## A matching symmetric forty-three-entry witness -/

/-- Expansion of a finite sum over `Fin 52`. -/
lemma sum_univ_fiftytwo {M : Type} [AddCommMonoid M] (f : Fin 52 → M) :
    ∑ i, f i = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 + f 11 + f 12 + f 13 + f 14 + f 15 + f 16 + f 17 + f 18 + f 19 + f 20 + f 21 + f 22 + f 23 + f 24 + f 25 + f 26 + f 27 + f 28 + f 29 + f 30 + f 31 + f 32 + f 33 + f 34 + f 35 + f 36 + f 37 + f 38 + f 39 + f 40 + f 41 + f 42 + f 43 + f 44 + f 45 + f 46 + f 47 + f 48 + f 49 + f 50 + f 51 := by
  rw [Fin.sum_univ_castSucc,
    SafeAgents.Rough.Cap4.FiftyOneTwoMerge.sum_univ_fiftyone
      (fun i : Fin 51 => f i.castSucc)]
  rfl

/-- The symmetric forty-three-entry menu `(1, r, ..., r)`. -/
noncomputable def FiftyTwoQOfTwo (r : ℝ) : Fin 52 → ℝ :=
  fun i => if i = 0 then 1 else r

lemma FiftyTwoQOfTwo_pos {r : ℝ} (hr : 0 < r) : ∀ i, 0 < FiftyTwoQOfTwo r i := by
  intro i
  fin_cases i <;> norm_num [FiftyTwoQOfTwo, hr]

noncomputable def symDenFiftyTwo (r : ℝ) : ℝ := (r ^ 2 + 51) * (r + 51)
noncomputable def symZeroFiftyTwo (r : ℝ) : ℝ :=
  (r ^ 3 + 102 * r ^ 2 - 51 * r) / symDenFiftyTwo r
noncomputable def symOtherFiftyTwo (r : ℝ) : ℝ :=
  (-r ^ 2 + 2 * r + 51) / symDenFiftyTwo r
noncomputable def symValueFiftyTwo (r : ℝ) : ℝ :=
  (r ^ 3 + 153 * r ^ 2 - 153 * r - 2601) / symDenFiftyTwo r

lemma symDenFiftyTwo_pos {r : ℝ} (hr : 0 < r) : 0 < symDenFiftyTwo r := by
  unfold symDenFiftyTwo
  positivity

set_option maxHeartbeats 8000000 in
/-- Exact formula for the exponent-two coefficients of the symmetric menu. -/
lemma menuCoeff_FiftyTwoQOfTwo_apply {r : ℝ} (hr : 0 < r) (a : Fin 52) :
    menuCoeff (Finset.univ : Finset (Fin 52)) 2 (FiftyTwoQOfTwo r) a =
      if a = 0 then symZeroFiftyTwo r else symOtherFiftyTwo r := by
  fin_cases a <;>
    norm_num [FiftyTwoQOfTwo, symZeroFiftyTwo, symOtherFiftyTwo,
      symDenFiftyTwo, menuCoeff, menuDenWeight, menuNumWeight,
      sum_univ_fiftytwo, Real.rpow_neg, Real.rpow_neg_one,
      Real.rpow_natCast] <;>
    field_simp [hr.ne'] <;> ring

/-- In the one-positive/51-negative sign regime, the absolute sum is
`symValueFiftyTwo`. -/
lemma coeffSum_FiftyTwoQOfTwo_of_nine_le {r : ℝ} (hr : 9 ≤ r) :
    (∑ a : Fin 52, |menuCoeff (Finset.univ : Finset (Fin 52)) 2
      (FiftyTwoQOfTwo r) a|) = symValueFiftyTwo r := by
  have hr0 : 0 < r := by linarith
  have hD := symDenFiftyTwo_pos hr0
  have hzeroNum : 0 ≤ r ^ 3 + 102 * r ^ 2 - 51 * r := by
    have hfac : 0 ≤ r * (r ^ 2 + 102 * r - 51) := by
      apply mul_nonneg hr0.le
      nlinarith [sq_nonneg r, hr]
    nlinarith [hfac]
  have hotherNum : -r ^ 2 + 2 * r + 51 ≤ 0 := by
    have hnon : 0 ≤ (r - 8) * (r + 6) :=
      mul_nonneg (by linarith) (by linarith)
    nlinarith [hnon]
  have hzero : 0 ≤ symZeroFiftyTwo r := div_nonneg hzeroNum hD.le
  have hother : symOtherFiftyTwo r ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg hotherNum hD.le
  have h0abs : |menuCoeff (Finset.univ : Finset (Fin 52)) 2
      (FiftyTwoQOfTwo r) 0| = symZeroFiftyTwo r := by
    rw [menuCoeff_FiftyTwoQOfTwo_apply hr0 0]
    simp [abs_of_nonneg hzero]
  have hotherAbs : ∀ a ∈ (Finset.univ.erase (0 : Fin 52)),
      |menuCoeff (Finset.univ : Finset (Fin 52)) 2 (FiftyTwoQOfTwo r) a| =
        -symOtherFiftyTwo r := by
    intro a ha
    have ha0 : a ≠ 0 := (Finset.mem_erase.mp ha).1
    rw [menuCoeff_FiftyTwoQOfTwo_apply hr0 a]
    simp [ha0, abs_of_nonpos hother]
  have hsplit : (∑ a : Fin 52, |menuCoeff (Finset.univ : Finset (Fin 52)) 2
      (FiftyTwoQOfTwo r) a|) =
      |menuCoeff (Finset.univ : Finset (Fin 52)) 2 (FiftyTwoQOfTwo r) 0| +
        ∑ a ∈ (Finset.univ.erase (0 : Fin 52)),
          |menuCoeff (Finset.univ : Finset (Fin 52)) 2 (FiftyTwoQOfTwo r) a| := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin 52))]
  rw [hsplit, h0abs, Finset.sum_congr rfl hotherAbs, Finset.sum_const]
  simp only [nsmul_eq_mul]
  have hcard : ((Finset.univ.erase (0 : Fin 52)).card : ℝ) = 51 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _)]
    norm_num
  rw [hcard]
  unfold symValueFiftyTwo symZeroFiftyTwo symOtherFiftyTwo
  field_simp [hD.ne']
  ring

/-- Every point in the symmetric sign regime lower-bounds every sharp
constant with budget at least 52. -/
theorem FiftyTwoQOfTwo_le_sharpMenuConstant {K : ℕ} (hK : 52 ≤ K)
    {r : ℝ} (hr : 9 ≤ r) :
    symValueFiftyTwo r ≤ sharpMenuConstant K 2 := by
  apply le_sharpMenuConstant_of_lowerBound (by norm_num : (1 : ℝ) ≤ 2)
  intro d hd
  have h42 : MenuMeanBound (Fin 52) 52 2 d :=
    SafeAgents.Rough.MenuNormalize.menuMeanBound_of_embedding (Fin.castLEEmb hK)
      (SafeAgents.Rough.MenuNormalize.menuMeanBound_mono_budget hK (hd (Fin K)))
  have hle := SafeAgents.Rough.Cap3.Bridge.coeffSum_le_of_menuMeanBound
    (t := (Finset.univ : Finset (Fin 52))) (by exact ⟨0, by simp⟩) (by simp)
    (q := FiftyTwoQOfTwo r) (fun a _ => FiftyTwoQOfTwo_pos (by linarith) a) h42
  rwa [coeffSum_FiftyTwoQOfTwo_of_nine_le hr] at hle

/-- The rational symmetric ratio `51 / scalarCenterFiftyTwo`. -/
noncomputable def witnessRFiftyTwo : ℝ := (510000000000000000000000000000000000000000000000000000000000000000000000 / 18191775683970458223886446903619122815677257877735687750941009072268777)

/-- Exact absolute-coefficient-sum value at `witnessRFiftyTwo`. -/
noncomputable def witnessValueFiftyTwo : ℝ := (313385547863442380878217000783992910599722747293725930342301778764050189179957299796958483398588220435015108330054246372830081389215622159656234134062254204262943773811935822694993955586757861549838595219924786567 / 153107862038836990226521086885169857972741673760510053978590200805011268568573852055985037726207017747272409006667506347832805723289135258829185865937745795737056226188064177305006044413242138450161404780075213433)

lemma witnessRFiftyTwo_eq_41_div_scalarCenterFiftyTwo :
    witnessRFiftyTwo = 51 / scalarCenterFiftyTwo := by
  norm_num [witnessRFiftyTwo, scalarCenterFiftyTwo]

lemma witnessRFiftyTwo_nine_le : 9 ≤ witnessRFiftyTwo := by
  norm_num [witnessRFiftyTwo]

lemma symValueFiftyTwo_witnessRFiftyTwo :
    symValueFiftyTwo witnessRFiftyTwo = witnessValueFiftyTwo := by
  norm_num [symValueFiftyTwo, symDenFiftyTwo, witnessRFiftyTwo,
    witnessValueFiftyTwo]

lemma coeffSum_witnessRFiftyTwo :
    (∑ a : Fin 52, |menuCoeff (Finset.univ : Finset (Fin 52)) 2
      (FiftyTwoQOfTwo witnessRFiftyTwo) a|) = witnessValueFiftyTwo := by
  rw [coeffSum_FiftyTwoQOfTwo_of_nine_le witnessRFiftyTwo_nine_le]
  exact symValueFiftyTwo_witnessRFiftyTwo

theorem witnessValueFiftyTwo_le_sharpMenuConstant {K : ℕ} (hK : 52 ≤ K) :
    witnessValueFiftyTwo ≤ sharpMenuConstant K 2 := by
  have h := FiftyTwoQOfTwo_le_sharpMenuConstant hK
    (r := witnessRFiftyTwo) witnessRFiftyTwo_nine_le
  rwa [symValueFiftyTwo_witnessRFiftyTwo] at h

/-- Near-optimal exact rational bracket for the forty-three-entry sharp constant. -/
theorem sharpMenuConstant_fiftytwo_two_bracket :
    witnessValueFiftyTwo ≤ sharpMenuConstant 52 2 ∧
      sharpMenuConstant 52 2 ≤ FiftyTwoCap :=
  ⟨witnessValueFiftyTwo_le_sharpMenuConstant (by norm_num),
    sharpMenuConstant_fiftytwo_two_le_fortyThreeCap⟩

lemma fiftytwo_two_bracket_width_lt_1e50 :
    0 < FiftyTwoCap - witnessValueFiftyTwo ∧
      FiftyTwoCap - witnessValueFiftyTwo < 1 / 10 ^ 52 := by
  constructor <;> norm_num [FiftyTwoCap, witnessValueFiftyTwo]

end SafeAgents.Rough.Cap4.FiftyTwoTwoMerge
