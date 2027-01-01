import Trial.Rules.RoughCapFourTwoActionFixed
import Trial.Rules.RoughCoordinateBridge
import Trial.Rules.RoughRationalTwoAction

/-!
# Tight two-action exponent-three bracket

For `s = 3`, `pairU 2 w = (1 + 3 w^2 - 2 w^3) / ((1 + w^2)(1 + w^3))`.
The upper bound `K = 137039189931 / 125000000000` is certified by a cubic
square decomposition, and a rational endpoint gives a matching lower witness.
-/

namespace SafeAgents.Rough.Cap4.TwoActionExpThree

open scoped Real
open Set
open SafeAgents.Rough
open SafeAgents.Rough.CoordinateBridge
open SafeAgents.Rough.Cap4.TwoActionFixedM9
open SafeAgents.Rough.Cap3.SharpBudget

/-- Upper bound for `pairU 2 w`. -/
noncomputable def upperK : ℝ := 137039189931 / 125000000000

/-- Resulting upper bound for `pairValue 2 w`. -/
noncomputable def upperCap : ℝ := 74539189931 / 62500000000

/-- The rational lower-witness point. -/
noncomputable def witnessW : ℝ := 59080899 / 156295366

/-- The exact lower-witness value. -/
noncomputable def witnessValue : ℝ :=
  133994144181079118556026080636014085671337 /
    112352093161756908335683368150901528983415

lemma upperCap_eq : upperCap = 2 * upperK - 1 := by
  norm_num [upperCap, upperK]

lemma one_lt_upperCap : (1 : ℝ) < upperCap := by
  norm_num [upperCap]

/-- The rational formula for `pairU 2 w`. -/
lemma pairU_two_eq {w : ℝ} (hw : 0 < w) :
    pairU 2 w = (1 + 3 * w ^ 2 - 2 * w ^ 3) / ((1 + w ^ 2) * (1 + w ^ 3)) := by
  rw [SafeAgents.Rough.RationalCap.pairU_eq_quotient hw]
  norm_num [Real.rpow_natCast]
  ring_nf

/-- Exact polynomial certificate for `pairU 2 w ≤ upperK`. -/
lemma upper_poly_nonneg {w : ℝ} (hw : 0 ≤ w) :
    0 ≤ 137039189931 * w ^ 5 + 387039189931 * w ^ 3 -
      237960810069 * w ^ 2 + 12039189931 := by
  have hcert : 137039189931 * w ^ 5 + 387039189931 * w ^ 3 -
      237960810069 * w ^ 2 + 12039189931 =
      (137039189931 * w ^ 3 + (1295047759022217224839647 / 12500000000000) * w ^ 2 +
        (278614874883447641356269669712932275017 /
          625000000000000000000000000) * w +
        329120787938829209364459304536997767960834333320343 /
          3906250000000000000000000000000000000000) *
        (w - 9450200046237 / 25000000000000) ^ 2 +
        (8998111141265389014463566848142413949002488332699291 /
          78125000000000000000000000000000000000000000000000000) * w +
        212001482570300244088163870371453451863013390998297107152782882033 /
          2441406250000000000000000000000000000000000000000000000000000000000 := by
    ring
  rw [hcert]
  have hQ : 0 ≤ 137039189931 * w ^ 3 +
      (1295047759022217224839647 / 12500000000000) * w ^ 2 +
      (278614874883447641356269669712932275017 /
        625000000000000000000000000) * w +
      329120787938829209364459304536997767960834333320343 /
        3906250000000000000000000000000000000000 := by positivity
  have hprod : 0 ≤ (137039189931 * w ^ 3 +
      (1295047759022217224839647 / 12500000000000) * w ^ 2 +
      (278614874883447641356269669712932275017 /
        625000000000000000000000000) * w +
      329120787938829209364459304536997767960834333320343 /
        3906250000000000000000000000000000000000) *
      (w - 9450200046237 / 25000000000000) ^ 2 := mul_nonneg hQ (sq_nonneg _)
  have hlin : 0 ≤
      (8998111141265389014463566848142413949002488332699291 /
        78125000000000000000000000000000000000000000000000000 : ℝ) * w :=
    mul_nonneg (by norm_num) hw
  have hc : 0 ≤
      (212001482570300244088163870371453451863013390998297107152782882033 /
        2441406250000000000000000000000000000000000000000000000000000000000 : ℝ) := by
    norm_num
  linarith

/-- `pairU 2 w ≤ upperK` for `0 < w ≤ 1`. -/
lemma pairU_two_le_upperK {w : ℝ} (hw0 : 0 < w) (hw1 : w ≤ 1) :
    pairU 2 w ≤ upperK := by
  have hD : 0 < (1 + w ^ 2) * (1 + w ^ 3) := by positivity
  have hP := upper_poly_nonneg hw0.le
  have hp : (137039189931 : ℝ) * ((1 + w ^ 2) * (1 + w ^ 3)) -
      125000000000 * (1 + 3 * w ^ 2 - 2 * w ^ 3) =
      137039189931 * w ^ 5 + 387039189931 * w ^ 3 -
        237960810069 * w ^ 2 + 12039189931 := by ring
  rw [pairU_two_eq hw0]
  rw [div_le_iff₀ hD]
  rw [upperK]
  have hmain : 125000000000 * (1 + 3 * w ^ 2 - 2 * w ^ 3) ≤
      137039189931 * ((1 + w ^ 2) * (1 + w ^ 3)) := by
    rw [← sub_nonneg, hp]
    exact hP
  have hqpos : (0 : ℝ) < 125000000000 := by norm_num
  have hfrac : (137039189931 : ℝ) / 125000000000 ≤
      (137039189931 : ℝ) / 125000000000 := le_rfl
  nlinarith [hmain]

/-- The pointwise bound for `pairValue 2 w`. -/
lemma pairValue_two_le_upperCap {w : ℝ} (hw0 : 0 < w) (hw1 : w ≤ 1) :
    pairValue 2 w ≤ upperCap := by
  have hD : 0 < (1 + w ^ 2) * (1 + w ^ 3) := by positivity
  have hnum : 0 ≤ 1 + 3 * w ^ 2 - 2 * w ^ 3 := by
    have h : 1 + 3 * w ^ 2 - 2 * w ^ 3 = 1 + w ^ 2 * (3 - 2 * w) := by ring
    rw [h]
    exact add_nonneg zero_le_one (mul_nonneg (sq_nonneg w) (by linarith))
  have hu0 : 0 ≤ pairU 2 w := by
    rw [pairU_two_eq hw0]
    exact div_nonneg hnum hD.le
  have huK : pairU 2 w ≤ upperK := pairU_two_le_upperK hw0 hw1
  unfold pairValue
  by_cases h1 : pairU 2 w ≤ 1
  · rw [abs_of_nonneg hu0, abs_of_nonneg (by linarith : 0 ≤ 1 - pairU 2 w)]
    have hcap1 : (1 : ℝ) ≤ upperCap := le_of_lt one_lt_upperCap
    linarith
  · have hge : 1 ≤ pairU 2 w := le_of_not_ge h1
    rw [abs_of_nonneg hu0, abs_of_nonpos (by linarith : 1 - pairU 2 w ≤ 0)]
    rw [upperCap_eq]
    linarith

/-- Upper bound for the fixed-exponent two-action sharp constant. -/
theorem sharpMenuConstant_two_three_le_upperCap :
    sharpMenuConstant 2 3 ≤ upperCap := by
  rw [sharpMenuConstant_two_eq_sSup_fixedPairValueSet (by norm_num : (1 : ℝ) < 3)]
  apply csSup_le (fixedPairValueSet_nonempty 3)
  rintro v ⟨w, hw0, hw1, rfl⟩
  have h := pairValue_two_le_upperCap hw0 hw1
  norm_num at h ⊢
  exact h

lemma pairU_witness_eq :
    pairU 2 witnessW =
      123173118671418013445854724393457807327376 /
        112352093161756908335683368150901528983415 := by
  rw [pairU_two_eq (by norm_num [witnessW])]
  norm_num [witnessW]

lemma one_lt_pairU_witness : 1 < pairU 2 witnessW := by
  rw [pairU_witness_eq]
  norm_num

lemma witnessValue_eq : witnessValue = pairValue 2 witnessW := by
  unfold pairValue
  rw [abs_of_pos (by linarith [one_lt_pairU_witness] : 0 < pairU 2 witnessW)]
  rw [abs_of_neg (by linarith [one_lt_pairU_witness] : 1 - pairU 2 witnessW < 0)]
  rw [pairU_witness_eq]
  norm_num [witnessValue]

lemma witnessValue_le_sharpMenuConstant :
    witnessValue ≤ sharpMenuConstant 2 3 := by
  rw [sharpMenuConstant_two_eq_sSup_fixedPairValueSet (by norm_num : (1 : ℝ) < 3)]
  apply le_csSup (fixedPairValueSet_bddAbove (s := 3) (by norm_num : (1 : ℝ) < 3))
  refine ⟨witnessW, by norm_num [witnessW], by norm_num [witnessW], ?_⟩
  norm_num
  rw [← witnessValue_eq]

/-- Exact bracket for the two-action exponent-three sharp constant. -/
theorem sharpMenuConstant_two_three_bracket :
    witnessValue ≤ sharpMenuConstant 2 3 ∧ sharpMenuConstant 2 3 ≤ upperCap :=
  ⟨witnessValue_le_sharpMenuConstant, sharpMenuConstant_two_three_le_upperCap⟩

/-- Exact bracket width. -/
lemma bracket_width_eq :
    upperCap - witnessValue =
      2431917266645928705392996662901906798873 /
        1404401164521961354196042101886269112292687500000000 := by
  norm_num [upperCap, witnessValue]

end SafeAgents.Rough.Cap4.TwoActionExpThree
