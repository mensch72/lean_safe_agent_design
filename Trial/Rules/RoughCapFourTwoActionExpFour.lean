import Trial.Rules.RoughCapFourTwoActionFixed
import Trial.Rules.RoughCoordinateBridge
import Trial.Rules.RoughRationalTwoAction

/-!
# Tight two-action exponent-four bracket
-/

namespace SafeAgents.Rough.Cap4.TwoActionExpFour

open scoped Real
open Set
open SafeAgents.Rough
open SafeAgents.Rough.CoordinateBridge
open SafeAgents.Rough.Cap4.TwoActionFixedM9
open SafeAgents.Rough.Cap3.SharpBudget

noncomputable def upperK : ℝ := 10980436851 / 10000000000
noncomputable def upperCap : ℝ := 5980436851 / 5000000000
noncomputable def witnessW : ℝ := 464363986 / 926040449
noncomputable def witnessValue : ℝ :=
  278773643778225734240677225540928221827074661878802285325590019 /
    233071304622156770651779308672766666203833674868828079007268595

lemma upperCap_eq : upperCap = 2 * upperK - 1 := by
  norm_num [upperCap, upperK]

lemma one_lt_upperCap : (1 : ℝ) < upperCap := by
  norm_num [upperCap]

lemma pairU_three_eq {w : ℝ} (hw : 0 < w) :
    pairU 3 w = (1 + 4 * w ^ 3 - 3 * w ^ 4) / ((1 + w ^ 3) * (1 + w ^ 4)) := by
  rw [SafeAgents.Rough.RationalCap.pairU_eq_quotient hw]
  norm_num [Real.rpow_natCast]
  ring_nf

lemma upper_poly_nonneg {w : ℝ} (hw : 0 ≤ w) :
    0 ≤ 10980436851 * w ^ 7 + 40980436851 * w ^ 4 -
      29019563149 * w ^ 3 + 980436851 := by
  have hcert : 10980436851 * w ^ 7 + 40980436851 * w ^ 4 -
      29019563149 * w ^ 3 + 980436851 =
      (10980436851 * w ^ 5 +
        (2753075975033136274119 / 250000000000) * w ^ 4 +
        (2070799393636434652637254457822433 /
          250000000000000000000000) * w ^ 3 +
        (1453706084674807317069703517593021178859991359 /
          31250000000000000000000000000000000) * w ^ 2 +
        (194389997462554832495275830863804202645256029625936166371 /
          12500000000000000000000000000000000000000000000) * w +
        60923171725192272812088692956288924604288860456299852518197131216997 /
          15625000000000000000000000000000000000000000000000000000000) *
          (w - 250725541469 / 500000000000) ^ 2 +
        (12783519811733605321336007650924889165211780181316244100149370109346717 /
          15625000000000000000000000000000000000000000000000000000000000000000000) * w +
        2046802415160198529856663920420336108814060891786963586084859649523468846707496883 /
          3906250000000000000000000000000000000000000000000000000000000000000000000000000000 := by
    ring
  rw [hcert]
  have hQ : 0 ≤ 10980436851 * w ^ 5 +
      (2753075975033136274119 / 250000000000) * w ^ 4 +
      (2070799393636434652637254457822433 /
        250000000000000000000000) * w ^ 3 +
      (1453706084674807317069703517593021178859991359 /
        31250000000000000000000000000000000) * w ^ 2 +
      (194389997462554832495275830863804202645256029625936166371 /
        12500000000000000000000000000000000000000000000) * w +
      60923171725192272812088692956288924604288860456299852518197131216997 /
        15625000000000000000000000000000000000000000000000000000000 := by positivity
  have hprod : 0 ≤ (10980436851 * w ^ 5 +
      (2753075975033136274119 / 250000000000) * w ^ 4 +
      (2070799393636434652637254457822433 /
        250000000000000000000000) * w ^ 3 +
      (1453706084674807317069703517593021178859991359 /
        31250000000000000000000000000000000) * w ^ 2 +
      (194389997462554832495275830863804202645256029625936166371 /
        12500000000000000000000000000000000000000000000) * w +
      60923171725192272812088692956288924604288860456299852518197131216997 /
        15625000000000000000000000000000000000000000000000000000000) *
        (w - 250725541469 / 500000000000) ^ 2 := mul_nonneg hQ (sq_nonneg _)
  have hlin : 0 ≤
      (12783519811733605321336007650924889165211780181316244100149370109346717 /
        15625000000000000000000000000000000000000000000000000000000000000000000 : ℝ) * w :=
    mul_nonneg (by norm_num) hw
  have hc : 0 ≤
      (2046802415160198529856663920420336108814060891786963586084859649523468846707496883 /
        3906250000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) := by
    norm_num
  linarith

lemma pairU_three_le_upperK {w : ℝ} (hw0 : 0 < w) :
    pairU 3 w ≤ upperK := by
  have hD : 0 < (1 + w ^ 3) * (1 + w ^ 4) := by positivity
  have hP := upper_poly_nonneg hw0.le
  have hp : (10980436851 : ℝ) * ((1 + w ^ 3) * (1 + w ^ 4)) -
      10000000000 * (1 + 4 * w ^ 3 - 3 * w ^ 4) =
      10980436851 * w ^ 7 + 40980436851 * w ^ 4 -
        29019563149 * w ^ 3 + 980436851 := by ring
  rw [pairU_three_eq hw0, div_le_iff₀ hD, upperK]
  have hmain : 10000000000 * (1 + 4 * w ^ 3 - 3 * w ^ 4) ≤
      10980436851 * ((1 + w ^ 3) * (1 + w ^ 4)) := by
    rw [← sub_nonneg, hp]
    exact hP
  nlinarith [hmain]

lemma pairValue_three_le_upperCap {w : ℝ} (hw0 : 0 < w) (hw1 : w ≤ 1) :
    pairValue 3 w ≤ upperCap := by
  have hD : 0 < (1 + w ^ 3) * (1 + w ^ 4) := by positivity
  have hnum : 0 ≤ 1 + 4 * w ^ 3 - 3 * w ^ 4 := by
    have h : 1 + 4 * w ^ 3 - 3 * w ^ 4 = 1 + w ^ 3 * (4 - 3 * w) := by ring
    rw [h]
    exact add_nonneg zero_le_one (mul_nonneg (pow_nonneg hw0.le 3) (by linarith))
  have hu0 : 0 ≤ pairU 3 w := by
    rw [pairU_three_eq hw0]
    exact div_nonneg hnum hD.le
  have huK : pairU 3 w ≤ upperK := pairU_three_le_upperK hw0
  unfold pairValue
  by_cases h1 : pairU 3 w ≤ 1
  · rw [abs_of_nonneg hu0, abs_of_nonneg (by linarith : 0 ≤ 1 - pairU 3 w)]
    have hcap1 : (1 : ℝ) ≤ upperCap := le_of_lt one_lt_upperCap
    linarith
  · have hge : 1 ≤ pairU 3 w := le_of_not_ge h1
    rw [abs_of_nonneg hu0, abs_of_nonpos (by linarith : 1 - pairU 3 w ≤ 0)]
    rw [upperCap_eq]
    linarith

theorem sharpMenuConstant_two_four_le_upperCap :
    sharpMenuConstant 2 4 ≤ upperCap := by
  rw [sharpMenuConstant_two_eq_sSup_fixedPairValueSet (by norm_num : (1 : ℝ) < 4)]
  apply csSup_le (fixedPairValueSet_nonempty 4)
  rintro v ⟨w, hw0, hw1, rfl⟩
  have h := pairValue_three_le_upperCap hw0 hw1
  norm_num at h ⊢
  exact h

lemma pairU_witness_eq :
    pairU 3 witnessW =
      255922474200191252446228267106847444015454168373815182166429307 /
        233071304622156770651779308672766666203833674868828079007268595 := by
  rw [pairU_three_eq (by norm_num [witnessW])]
  norm_num [witnessW]

lemma one_lt_pairU_witness : 1 < pairU 3 witnessW := by
  rw [pairU_witness_eq]
  norm_num

lemma witnessValue_eq : witnessValue = pairValue 3 witnessW := by
  unfold pairValue
  rw [abs_of_pos (by linarith [one_lt_pairU_witness] : 0 < pairU 3 witnessW)]
  rw [abs_of_neg (by linarith [one_lt_pairU_witness] : 1 - pairU 3 witnessW < 0)]
  rw [pairU_witness_eq]
  norm_num [witnessValue]

lemma witnessValue_le_sharpMenuConstant :
    witnessValue ≤ sharpMenuConstant 2 4 := by
  rw [sharpMenuConstant_two_eq_sSup_fixedPairValueSet (by norm_num : (1 : ℝ) < 4)]
  apply le_csSup (fixedPairValueSet_bddAbove (s := 4) (by norm_num : (1 : ℝ) < 4))
  refine ⟨witnessW, by norm_num [witnessW], by norm_num [witnessW], ?_⟩
  norm_num
  rw [← witnessValue_eq]

theorem sharpMenuConstant_two_four_bracket :
    witnessValue ≤ sharpMenuConstant 2 4 ∧ sharpMenuConstant 2 4 ≤ upperCap :=
  ⟨witnessValue_le_sharpMenuConstant, sharpMenuConstant_two_four_le_upperCap⟩

lemma bracket_width_eq :
    upperCap - witnessValue =
      36372862220334027720255312310889975453256121650131701478598869 /
        233071304622156770651779308672766666203833674868828079007268595000000000 := by
  norm_num [upperCap, witnessValue]

end SafeAgents.Rough.Cap4.TwoActionExpFour
