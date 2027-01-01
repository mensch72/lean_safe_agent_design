import Trial.Rules.EndlessWeightedBranchingStability
import Trial.Rules.EndlessWeightedCyclicOperator
import Mathlib

/-!
# Affine operator form of weighted branching rooms

For an affine room system, subtracting the unit vector turns the weighted
branching fixed-point equations into a discounted harmonic equation.  The
successor matrix has entries `a i * P i j`, and the source has entries
`a i * r i * (v - 1)`.  This gives an explicit fundamental-matrix solution and
uniqueness without restricting to homogeneous successor rows.
-/

namespace SafeAgents.OpenHier.WeightedBranchingAffineOperator

open Set Function
open SafeAgents.OpenHier.SelfReferentialMoveLaws
open SafeAgents.OpenHier.BranchingDynamics
open SafeAgents.OpenHier.WeightedBranchingKernel
open SafeAgents.OpenHier.WeightedBranchingStability
open SafeAgents.OpenHier.WeightedCyclicOperator
open scoped Matrix Matrix.Norms.Operator BigOperators

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The deviation of a room vector from the unit vector. -/
def unitDeviation (w : ι → ℝ) : ι → ℝ := fun i => w i - 1

/-- The source in the affine deviation equation. -/
def affineSource (a r : ι → ℝ) (v : ℝ) : ι → ℝ :=
  fun i => a i * r i * (v - 1)

/-- Local affine slopes applied to the weighted successor rows. -/
def affineSuccessor (a : ι → ℝ) (P : ι → ι → ℝ) : Matrix ι ι ℝ :=
  Matrix.diagonal a * (show Matrix ι ι ℝ from P)

@[simp] theorem affineSuccessor_apply (a : ι → ℝ) (P : ι → ι → ℝ) (i j : ι) :
    affineSuccessor a P i j = a i * P i j := by
  simpa only [affineSuccessor] using
    (Matrix.diagonal_mul a (show Matrix ι ι ℝ from P) i j)

theorem affineSuccessor_mulVec (a : ι → ℝ) (P : ι → ι → ℝ) (w : ι → ℝ) :
    affineSuccessor a P *ᵥ w = fun i => a i * ∑ j, P i j * w j := by
  funext i
  simp [Matrix.mulVec_apply_eq_sum, Finset.mul_sum, mul_assoc]

/-- The explicit fundamental-matrix value of an affine weighted branching system. -/
def affineValue (a : ι → ℝ) (P : ι → ι → ℝ) (r : ι → ℝ) (v : ℝ) : ι → ℝ :=
  fun i => 1 + (fundamentalMatrix (affineSuccessor a P) *ᵥ affineSource a r v) i

@[simp] theorem unitDeviation_affineValue (a : ι → ℝ) (P : ι → ι → ℝ)
    (r : ι → ℝ) (v : ℝ) :
    unitDeviation (affineValue a P r v) =
      fundamentalMatrix (affineSuccessor a P) *ᵥ affineSource a r v := by
  funext i
  simp [unitDeviation, affineValue]

omit [Fintype ι] [DecidableEq ι] in
theorem eq_of_unitDeviation_eq {w w' : ι → ℝ}
    (h : unitDeviation w = unitDeviation w') : w = w' := by
  funext i
  have hi := congrFun h i
  simp only [unitDeviation] at hi
  linarith

/-- Under stochastic rows and affine room maps, weighted branching fixed points
are exactly discounted harmonic deviations from one. -/
theorem branchFixed_iff_discountedHarmonic
    {φ : ℝ → ℝ} {e₀ e₁ e₂ a r : ι → ℝ} {P : ι → ι → ℝ} {v : ℝ} {w : ι → ℝ}
    (hAff : RoomMapAffine φ e₀ e₁ e₂ a) (hsw : StochasticWeights P r) :
    BranchFixed φ e₀ e₁ e₂ P r v w ↔
      DiscountedHarmonic (affineSuccessor a P) (affineSource a r v) (unitDeviation w) := by
  rw [discountedHarmonic_iff_eq_add, affineSuccessor_mulVec]
  have hpoint (i : ι) :
      selfRoomMap φ (e₀ i) (e₁ i) (e₂ i) (outside P r v w i) (w i) = w i ↔
        unitDeviation w i =
          (affineSource a r v + fun k => a k * ∑ j, P k j * unitDeviation w j) i := by
    rw [hAff i, outside_eq_one_add_of_stochasticWeights hsw]
    simp only [unitDeviation, affineSource, Pi.add_apply]
    constructor <;> intro h <;> linear_combination -h
  constructor
  · intro h
    funext i
    exact (hpoint i).1 (h i)
  · intro h i
    exact (hpoint i).2 (congrFun h i)

/-- A strict operator-norm bound gives the exact fundamental-matrix
characterization of all affine weighted branching fixed points. -/
theorem branchFixed_affine_iff_eq_affineValue
    {φ : ℝ → ℝ} {e₀ e₁ e₂ a r : ι → ℝ} {P : ι → ι → ℝ} {v : ℝ} {w : ι → ℝ}
    (hAff : RoomMapAffine φ e₀ e₁ e₂ a) (hsw : StochasticWeights P r)
    (hA : ‖affineSuccessor a P‖ < 1) :
    BranchFixed φ e₀ e₁ e₂ P r v w ↔ w = affineValue a P r v := by
  rw [branchFixed_iff_discountedHarmonic hAff hsw,
    discountedHarmonic_iff_eq_fundamentalMatrix hA]
  constructor
  · intro h
    apply eq_of_unitDeviation_eq
    rw [unitDeviation_affineValue]
    exact h
  · rintro rfl
    exact unitDeviation_affineValue a P r v

/-- The fundamental-matrix value is the unique affine weighted branching fixed
point when the discounted successor matrix has norm less than one.  No box or
level-reading Lipschitz hypothesis is needed. -/
theorem existsUnique_branchFixed_affine_of_norm_lt_one
    {φ : ℝ → ℝ} {e₀ e₁ e₂ a r : ι → ℝ} {P : ι → ι → ℝ} {v : ℝ}
    (hAff : RoomMapAffine φ e₀ e₁ e₂ a) (hsw : StochasticWeights P r)
    (hA : ‖affineSuccessor a P‖ < 1) :
    ∃! w : ι → ℝ, BranchFixed φ e₀ e₁ e₂ P r v w := by
  refine ⟨affineValue a P r v,
    (branchFixed_affine_iff_eq_affineValue hAff hsw hA).2 rfl, ?_⟩
  intro w hw
  exact (branchFixed_affine_iff_eq_affineValue hAff hsw hA).1 hw

/-- A uniform bound on discounted successor row sums bounds the operator norm. -/
theorem norm_affineSuccessor_le {a : ι → ℝ} {P : ι → ι → ℝ} {K : ℝ}
    (hK : 0 ≤ K) (ha : ∀ i, 0 ≤ a i) (hP : ∀ i j, 0 ≤ P i j)
    (hrow : ∀ i, a i * (∑ j, P i j) ≤ K) :
    ‖affineSuccessor a P‖ ≤ K := by
  rw [Matrix.linfty_opNorm_def]
  let K' : NNReal := ⟨K, hK⟩
  change _ ≤ (K' : ℝ)
  rw [NNReal.coe_le_coe]
  refine Finset.sup_le fun i _ => ?_
  rw [← NNReal.coe_le_coe]
  simp only [NNReal.coe_sum, coe_nnNorm, Real.norm_eq_abs, K']
  change (∑ j, |affineSuccessor a P i j|) ≤ K
  calc
    (∑ j, |affineSuccessor a P i j|) = ∑ j, a i * P i j := by
      apply Finset.sum_congr rfl
      intro j _
      rw [affineSuccessor_apply, abs_of_nonneg (mul_nonneg (ha i) (hP i j))]
    _ = a i * ∑ j, P i j := by rw [Finset.mul_sum]
    _ ≤ K := hrow i

/-- A row-sum bound strictly below one gives existence and uniqueness of the
affine weighted branching fixed point, with its explicit fundamental-matrix
formula. -/
theorem existsUnique_branchFixed_affine_of_rowBound
    {φ : ℝ → ℝ} {e₀ e₁ e₂ a r : ι → ℝ} {P : ι → ι → ℝ} {v K : ℝ}
    (hAff : RoomMapAffine φ e₀ e₁ e₂ a) (hsw : StochasticWeights P r)
    (hK0 : 0 ≤ K) (hK1 : K < 1) (ha : ∀ i, 0 ≤ a i)
    (hP : ∀ i j, 0 ≤ P i j) (hrow : ∀ i, a i * (∑ j, P i j) ≤ K) :
    ∃! w : ι → ℝ, BranchFixed φ e₀ e₁ e₂ P r v w := by
  apply existsUnique_branchFixed_affine_of_norm_lt_one hAff hsw
  exact (norm_affineSuccessor_le hK0 ha hP hrow).trans_lt hK1

/-! ### A nonconstant two-room example -/

/-- An arbitrary reading law; equal staying discounts make it irrelevant here. -/
def twoRoomΦ : ℝ → ℝ := fun _ => 1 / 2

/-- Leaving discounts for the two rooms. -/
def twoRoomE₀ : Fin 2 → ℝ := ![1, 1 / 2]

/-- Equal staying discounts in both rooms. -/
def twoRoomStay : Fin 2 → ℝ := ![0, 0]

/-- A two-cycle with terminal weight one half in each row. -/
def twoRoomP : Fin 2 → Fin 2 → ℝ := !![0, 1 / 2; 1 / 2, 0]

/-- Terminal weights for the two rooms. -/
def twoRoomR : Fin 2 → ℝ := ![1 / 2, 1 / 2]

/-- The affine slopes `e₀ i / (2 - e₁ i)`. -/
def twoRoomA : Fin 2 → ℝ := ![1 / 2, 1 / 4]

/-- The explicit nonconstant solution. -/
def twoRoomW : Fin 2 → ℝ := ![49 / 31, 41 / 31]

theorem twoRoom_roomMapAffine :
    RoomMapAffine twoRoomΦ twoRoomE₀ twoRoomStay twoRoomStay twoRoomA := by
  intro i outside own
  fin_cases i <;>
    norm_num [twoRoomΦ, twoRoomE₀, twoRoomStay, twoRoomA, selfRoomMap,
      roomValueMap, levelDiscount, mixedDiscount] <;> ring

theorem twoRoom_stochasticWeights : StochasticWeights twoRoomP twoRoomR := by
  refine ⟨?_, ?_, ?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num [twoRoomP]
  · intro i
    fin_cases i <;> norm_num [twoRoomR]
  · intro i
    fin_cases i <;> norm_num [twoRoomP, twoRoomR, Fin.sum_univ_two]

theorem twoRoomA_nonneg (i : Fin 2) : 0 ≤ twoRoomA i := by
  fin_cases i <;> norm_num [twoRoomA]

theorem twoRoomP_nonneg (i j : Fin 2) : 0 ≤ twoRoomP i j := by
  fin_cases i <;> fin_cases j <;> norm_num [twoRoomP]

theorem twoRoom_rowBound (i : Fin 2) :
    twoRoomA i * (∑ j, twoRoomP i j) ≤ 1 / 4 := by
  fin_cases i <;> norm_num [twoRoomA, twoRoomP, Fin.sum_univ_two]

theorem twoRoom_norm_lt_one : ‖affineSuccessor twoRoomA twoRoomP‖ < 1 := by
  exact (norm_affineSuccessor_le (K := 1 / 4) (by norm_num)
    twoRoomA_nonneg twoRoomP_nonneg twoRoom_rowBound).trans_lt (by norm_num)

/-- Direct verification of the rational fixed-point equations. -/
theorem twoRoom_branchFixed :
    BranchFixed twoRoomΦ twoRoomE₀ twoRoomStay twoRoomStay
      twoRoomP twoRoomR 3 twoRoomW := by
  intro i
  fin_cases i <;>
    norm_num [twoRoomΦ, twoRoomE₀, twoRoomStay, twoRoomP, twoRoomR, twoRoomW,
      outside, selfRoomMap, roomValueMap, levelDiscount, mixedDiscount,
      Fin.sum_univ_two]

/-- The fundamental-matrix formula evaluates to the explicit nonconstant vector. -/
theorem twoRoom_affineValue_eq :
    affineValue twoRoomA twoRoomP twoRoomR 3 = twoRoomW := by
  exact ((branchFixed_affine_iff_eq_affineValue twoRoom_roomMapAffine
    twoRoom_stochasticWeights twoRoom_norm_lt_one).1 twoRoom_branchFixed).symm

theorem twoRoomW_nonconstant : ¬ ∃ c : ℝ, twoRoomW = fun _ => c := by
  rintro ⟨c, hc⟩
  have h₀ := congrFun hc 0
  have h₁ := congrFun hc 1
  norm_num [twoRoomW] at h₀ h₁
  linarith

/-- Thus heterogeneous affine slopes and successor rows can produce a
nonconstant solution even in a strictly contracting two-room system. -/
theorem twoRoom_affineValue_nonconstant :
    ¬ ∃ c : ℝ, affineValue twoRoomA twoRoomP twoRoomR 3 = fun _ => c := by
  rw [twoRoom_affineValue_eq]
  exact twoRoomW_nonconstant

end

end SafeAgents.OpenHier.WeightedBranchingAffineOperator
