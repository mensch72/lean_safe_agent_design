import Trial.Rules.EndlessWeightedCyclicAdjointDuality
import Mathlib

/-!
# Occupancy, hitting probabilities, and conservation on finite room graphs

The Green matrix of a strict finite contraction counts visits, including the
initial visit.  This module adds target-hit and kill probabilities, expected
lifetimes, and their conservation laws to the operator API.  It also identifies
an affine weighted cyclic fixed point with an occupancy-weighted source.
-/

namespace SafeAgents.OpenHier.OccupancyConservation.M7

open scoped Matrix Matrix.Norms.Operator BigOperators
open SafeAgents
open SafeAgents.OpenHier.SelfReferentialMoveLaws
open SafeAgents.OpenHier.BranchingDynamics
open SafeAgents.OpenHier.GeneralChainLadder
open SafeAgents.OpenHier.WeightedCyclicCoupling
open SafeAgents.OpenHier.WeightedCyclicTheory
open SafeAgents.OpenHier.WeightedCyclicOperator
open SafeAgents.OpenHier.WeightedCyclicResolventStability
open SafeAgents.OpenHier.WeightedCyclicStructured

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The expected number of visits to `j`, starting at `i`, for a transient
Markov chain with successor matrix `A`.  The initial visit is included. -/
def expectedVisits (A : Matrix ι ι ℝ) (i j : ι) : ℝ :=
  fundamentalMatrix A i j

/-- The expected total number of visits before exit, starting from each room. -/
def expectedLifetime (A : Matrix ι ι ℝ) : ι → ℝ :=
  fundamentalMatrix A *ᵥ (fun _ : ι => (1 : ℝ))

/-- The probability of eventually taking a target exit, with one-step target
exit probabilities `target`. -/
def hittingProbability (A : Matrix ι ι ℝ) (target : ι → ℝ) : ι → ℝ :=
  fundamentalMatrix A *ᵥ target

/-- The probability of eventually taking a killing exit, with one-step killing
probabilities `kill`. -/
def killingProbability (A : Matrix ι ι ℝ) (kill : ι → ℝ) : ι → ℝ :=
  fundamentalMatrix A *ᵥ kill

/-- At every room, continuation, target exit, and killing exit have total mass
one. -/
def ExitConservation (A : Matrix ι ι ℝ) (target kill : ι → ℝ) : Prop :=
  A *ᵥ (fun _ : ι => (1 : ℝ)) + target + kill = fun _ : ι => (1 : ℝ)

/-- A finite transient row model: all continuation and exit weights are
nonnegative and each row conserves mass. -/
def TransientRowModel (A : Matrix ι ι ℝ) (target kill : ι → ℝ) : Prop :=
  (∀ i j, 0 ≤ A i j) ∧ (∀ i, 0 ≤ target i) ∧ (∀ i, 0 ≤ kill i) ∧
    ExitConservation A target kill

/-- Continuation rows in a transient row model are substochastic. -/
theorem row_sum_le_one_of_transientRowModel {A : Matrix ι ι ℝ} {target kill : ι → ℝ}
    (h : TransientRowModel A target kill) (i : ι) : ∑ j, A i j ≤ 1 := by
  have hi := congrFun h.2.2.2 i
  unfold ExitConservation at hi
  simp only [Pi.add_apply, Matrix.mulVec_apply_eq_sum, dotProduct, mul_one] at hi
  have ht := h.2.1 i
  have hk := h.2.2.1 i
  linarith

/-- The expected lifetime is the sum of the expected visit counts over rooms. -/
theorem expectedLifetime_eq_sum_expectedVisits (A : Matrix ι ι ℝ) (i : ι) :
    expectedLifetime A i = ∑ j, expectedVisits A i j := by
  simp [expectedLifetime, expectedVisits, Matrix.mulVec_apply_eq_sum, dotProduct]

/-- The one-step recursion for target-hit probabilities. -/
theorem hittingProbability_eq_add {A : Matrix ι ι ℝ} (hA : ‖A‖ < 1)
    (target : ι → ℝ) :
    hittingProbability A target = target + A *ᵥ hittingProbability A target := by
  simpa only [hittingProbability] using
    (discountedHarmonic_iff_eq_add.1 (discountedHarmonic_fundamentalMatrix hA target))

/-- The one-step recursion for expected lifetimes: one current visit plus the
expected lifetime after one continuation step. -/
theorem expectedLifetime_eq_add {A : Matrix ι ι ℝ} (hA : ‖A‖ < 1) :
    expectedLifetime A = (fun _ : ι => (1 : ℝ)) + A *ᵥ expectedLifetime A := by
  simpa only [expectedLifetime] using
    (discountedHarmonic_iff_eq_add.1
      (discountedHarmonic_fundamentalMatrix hA (fun _ : ι => (1 : ℝ))))

/-- A strict contraction has no other solution of the target-hit recursion. -/
theorem eq_hittingProbability_of_eq_add {A : Matrix ι ι ℝ} (hA : ‖A‖ < 1)
    {target u : ι → ℝ} (hu : u = target + A *ᵥ u) :
    u = hittingProbability A target := by
  change u = fundamentalMatrix A *ᵥ target
  apply eq_fundamentalMatrix_mulVec_of_discountedHarmonic hA
  exact discountedHarmonic_iff_eq_add.2 hu

/-- Target-hit and killing probabilities sum to one from every initial room. -/
theorem hittingProbability_add_killingProbability {A : Matrix ι ι ℝ}
    (hA : ‖A‖ < 1) {target kill : ι → ℝ}
    (hExit : ExitConservation A target kill) :
    hittingProbability A target + killingProbability A kill =
      fun _ : ι => (1 : ℝ) := by
  have hExit' : target + kill = (1 - A) *ᵥ (fun _ : ι => (1 : ℝ)) := by
    unfold ExitConservation at hExit
    rw [Matrix.sub_mulVec, Matrix.one_mulVec]
    funext i
    have hi := congrFun hExit i
    simp only [Pi.add_apply, Pi.sub_apply] at hi ⊢
    linarith
  unfold hittingProbability killingProbability
  rw [← Matrix.mulVec_add, hExit', Matrix.mulVec_mulVec,
    fundamentalMatrix_mul_one_sub hA, Matrix.one_mulVec]

/-- For an initial mass distribution, total occupancy paired with all exit
weights equals the initial mass. -/
theorem discountedOccupation_dotProduct_exits {A : Matrix ι ι ℝ}
    (hA : ‖A‖ < 1) (π : ι → ℝ) {target kill : ι → ℝ}
    (hExit : ExitConservation A target kill) :
    discountedOccupation A π ⬝ᵥ (target + kill) =
      π ⬝ᵥ (fun _ : ι => (1 : ℝ)) := by
  apply discountedOccupation_dotProduct_leakage hA π (target + kill)
  unfold ExitConservation at hExit
  simpa only [add_assoc] using hExit

/-- An occupancy-weighted source equals one plus the occupancy of its excess
over the total exit vector.  This is the conservation form used for affine
weighted cyclic values below. -/
theorem fundamentalMatrix_mulVec_eq_one_add_sub_exits {A : Matrix ι ι ℝ}
    (hA : ‖A‖ < 1) {target kill : ι → ℝ}
    (hExit : ExitConservation A target kill) (b : ι → ℝ) :
    fundamentalMatrix A *ᵥ b = (fun _ : ι => (1 : ℝ)) +
      fundamentalMatrix A *ᵥ (b - (target + kill)) := by
  have h := hittingProbability_add_killingProbability hA hExit
  unfold hittingProbability killingProbability at h
  rw [Matrix.mulVec_sub, Matrix.mulVec_add, ← h]
  abel

/-! ### Bridge to affine weighted cyclic fixed points -/

variable {n : ℕ}

/-- An affine weighted cyclic fixed point is the Green/occupancy weighting of
its local source `1 - a`. -/
theorem weightedCyclicFixedPoints_affine_iff_eq_hittingProbability
    {φ : ℝ → ℝ} {d₁ d₂ d₀ a : Fin n → ℝ} {P : Fin n → Fin n → ℝ}
    {w : Fin n → ℝ}
    (hAff : RoomMapAffine φ (fun i => expFactor 1 (d₀ i))
      (fun i => expFactor 1 (d₁ i)) (fun i => expFactor 1 (d₂ i)) a)
    (hA : ‖discountedSuccessor a P‖ < 1) :
    WeightedCyclicFixedPoints φ d₁ d₂ d₀ P w ↔
      w = hittingProbability (discountedSuccessor a P) (fun i => 1 - a i) := by
  simpa only [hittingProbability] using
    (weightedCyclicFixedPoints_affine_iff_eq_fundamentalMatrix hAff hA)

/-! ### An explicit two-room transient cycle -/

/-- Durations giving equal discounts `2/3` and `2/5` in the two rooms. -/
noncomputable def occDuration : Fin 2 → ℝ :=
  ![Real.log (3 / 2), Real.log (5 / 2)]

/-- The discounts induced by `occDuration`. -/
noncomputable def occDiscount : Fin 2 → ℝ :=
  fun i => expFactor 1 (occDuration i)

/-- The equal-discount affine slopes `1/2` and `1/4`. -/
noncomputable def occSlope : Fin 2 → ℝ :=
  fun i => ladderSlope (occDiscount i)

/-- An arbitrary reading law; equal discounts make it irrelevant. -/
def occΦ : ℝ → ℝ := fun _ => 1 / 2

/-- Substochastic successor weights on the two-cycle. -/
def occP : Fin 2 → Fin 2 → ℝ := !![0, 1 / 2; 1 / 2, 0]

/-- The discounted successor matrix `[[0, 1/4], [1/8, 0]]`. -/
def occA : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1 / 4; 1 / 8, 0]

/-- The explicit Green matrix `(I - occA)⁻¹`. -/
def occGreen : Matrix (Fin 2) (Fin 2) ℝ :=
  !![32 / 31, 8 / 31; 4 / 31, 32 / 31]

/-- One-step target-exit probabilities. -/
def occTargetExit : Fin 2 → ℝ := ![1 / 4, 1 / 2]

/-- One-step killing probabilities. -/
def occKillExit : Fin 2 → ℝ := ![1 / 2, 3 / 8]

/-- The explicit target-hit probabilities. -/
def occHit : Fin 2 → ℝ := ![12 / 31, 17 / 31]

/-- The explicit killing probabilities. -/
def occKilled : Fin 2 → ℝ := ![19 / 31, 14 / 31]

/-- The explicit expected lifetimes, including the initial visit. -/
def occLife : Fin 2 → ℝ := ![40 / 31, 36 / 31]

/-- The explicit nonconstant affine weighted cyclic fixed point. -/
def occW : Fin 2 → ℝ := ![22 / 31, 26 / 31]

theorem occDiscount_eq : occDiscount = ![2 / 3, 2 / 5] := by
  funext i
  fin_cases i <;>
    norm_num [occDiscount, occDuration, SafeAgents.expFactor,
      Real.exp_neg, Real.exp_log]

theorem occSlope_eq : occSlope = ![1 / 2, 1 / 4] := by
  unfold occSlope
  rw [occDiscount_eq]
  funext i
  fin_cases i <;> norm_num [ladderSlope]

theorem occSlope_nonneg (i : Fin 2) : 0 ≤ occSlope i := by
  rw [occSlope_eq]
  fin_cases i <;> norm_num

theorem occP_nonneg (i j : Fin 2) : 0 ≤ occP i j := by
  fin_cases i <;> fin_cases j <;> norm_num [occP]

theorem occ_rowBound (i : Fin 2) :
    occSlope i * (∑ j, occP i j) ≤ 1 / 4 := by
  rw [occSlope_eq]
  fin_cases i <;> norm_num [occP, Fin.sum_univ_two]

theorem occSuccessor_eq : discountedSuccessor occSlope occP = occA := by
  rw [occSlope_eq]
  ext i j
  simp only [discountedSuccessor_apply]
  fin_cases i <;> fin_cases j <;> norm_num [occP, occA]

theorem occ_norm_lt_one : ‖occA‖ < 1 := by
  rw [← occSuccessor_eq]
  exact (norm_discountedSuccessor_le (K := 1 / 4) (by norm_num)
    occSlope_nonneg occP_nonneg occ_rowBound).trans_lt (by norm_num)

theorem occ_discountedSuccessor_norm_lt_one :
    ‖discountedSuccessor occSlope occP‖ < 1 := by
  rw [occSuccessor_eq]
  exact occ_norm_lt_one

/-- Direct rational evaluation of the Neumann Green matrix. -/
theorem occ_fundamentalMatrix : fundamentalMatrix occA = occGreen := by
  rw [fundamentalMatrix_eq_inv occ_norm_lt_one]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.det_fin_two,
      Matrix.adjugate_fin_two, occA, occGreen, Matrix.sub_apply, Matrix.one_apply]

/-- The expected visit counts are exactly the entries of `occGreen`. -/
theorem occ_expectedVisits_eq_green (i j : Fin 2) :
    expectedVisits occA i j = occGreen i j := by
  simp only [expectedVisits, occ_fundamentalMatrix]

/-- Exact target-hit probabilities from the Green matrix. -/
theorem occ_hittingProbability :
    hittingProbability occA occTargetExit = occHit := by
  unfold hittingProbability
  rw [occ_fundamentalMatrix]
  funext i
  fin_cases i <;>
    norm_num [occGreen, occTargetExit, occHit, Matrix.mulVec_apply_eq_sum,
      Fin.sum_univ_two]

/-- Exact killing probabilities from the Green matrix. -/
theorem occ_killingProbability :
    killingProbability occA occKillExit = occKilled := by
  unfold killingProbability
  rw [occ_fundamentalMatrix]
  funext i
  fin_cases i <;>
    norm_num [occGreen, occKillExit, occKilled, Matrix.mulVec_apply_eq_sum,
      Fin.sum_univ_two]

/-- Exact expected lifetimes from the Green matrix. -/
theorem occ_expectedLifetime : expectedLifetime occA = occLife := by
  unfold expectedLifetime
  rw [occ_fundamentalMatrix]
  funext i
  fin_cases i <;>
    norm_num [occGreen, occLife, Matrix.mulVec_apply_eq_sum, Fin.sum_univ_two]

/-- Continuation, target exit, and killing exit conserve mass in each row. -/
theorem occ_exitConservation : ExitConservation occA occTargetExit occKillExit := by
  unfold ExitConservation
  funext i
  fin_cases i <;>
    norm_num [occA, occTargetExit, occKillExit, Matrix.mulVec_apply_eq_sum,
      Fin.sum_univ_two, Pi.add_apply, Matrix.vecHead, Matrix.vecTail]

/-- All continuation and exit weights are nonnegative. -/
theorem occ_transientRowModel : TransientRowModel occA occTargetExit occKillExit := by
  refine ⟨?_, ?_, ?_, occ_exitConservation⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num [occA]
  · intro i
    fin_cases i <;> norm_num [occTargetExit]
  · intro i
    fin_cases i <;> norm_num [occKillExit]

/-- The general conservation theorem specializes to the explicit vectors. -/
theorem occ_hit_add_kill : occHit + occKilled = fun _ : Fin 2 => (1 : ℝ) := by
  rw [← occ_hittingProbability, ← occ_killingProbability]
  exact hittingProbability_add_killingProbability occ_norm_lt_one occ_exitConservation

/-- Both coordinates of the hit/kill conservation law, checked numerically. -/
theorem occ_conservation_numeric :
    occHit 0 + occKilled 0 = 1 ∧ occHit 1 + occKilled 1 = 1 := by
  constructor <;> norm_num [occHit, occKilled]

/-- The local affine source is `(1/2, 3/4)`. -/
theorem occValue_fundamental :
    fundamentalMatrix occA *ᵥ (fun i => 1 - occSlope i) = occW := by
  rw [occ_fundamentalMatrix, occSlope_eq]
  funext i
  fin_cases i <;>
    norm_num [occGreen, occW, Matrix.mulVec_apply_eq_sum, Fin.sum_univ_two]

/-- Conservation form of the explicit fixed value: its source differs from the
total exit vector by `(-1/4, -1/8)`. -/
theorem occW_eq_one_add_residual :
    occW = (fun _ : Fin 2 => (1 : ℝ)) + fundamentalMatrix occA *ᵥ
      ((fun i => 1 - occSlope i) - (occTargetExit + occKillExit)) := by
  rw [← occValue_fundamental]
  exact fundamentalMatrix_mulVec_eq_one_add_sub_exits
    occ_norm_lt_one occ_exitConservation _

/-- Equal discounts give the affine room law for every reading law. -/
theorem occ_roomMapAffine (φ : ℝ → ℝ) :
    RoomMapAffine φ (fun i => expFactor 1 (occDuration i))
      (fun i => expFactor 1 (occDuration i))
      (fun i => expFactor 1 (occDuration i)) occSlope := by
  intro i outside own
  exact selfRoomMap_all_equalDiscounts φ

/-- The explicit vector is a fixed point of the actual duration-based weighted
cyclic room system, via its occupancy representation. -/
theorem occ_weightedCyclicFixedPoints :
    WeightedCyclicFixedPoints occΦ occDuration occDuration occDuration occP occW := by
  apply (weightedCyclicFixedPoints_affine_iff_eq_hittingProbability
    (occ_roomMapAffine occΦ) occ_discountedSuccessor_norm_lt_one).2
  unfold hittingProbability
  rw [occSuccessor_eq]
  exact occValue_fundamental.symm

/-- The fixed point is nonconstant. -/
theorem occW_nonconstant : ¬ ∃ c : ℝ, occW = fun _ => c := by
  rintro ⟨c, hc⟩
  have h₀ := congrFun hc 0
  have h₁ := congrFun hc 1
  norm_num [occW] at h₀ h₁
  linarith

/-- All four expected visit counts, checked explicitly. -/
theorem occ_expectedVisits_numeric :
    expectedVisits occA 0 0 = 32 / 31 ∧ expectedVisits occA 0 1 = 8 / 31 ∧
      expectedVisits occA 1 0 = 4 / 31 ∧ expectedVisits occA 1 1 = 32 / 31 := by
  norm_num [occ_expectedVisits_eq_green, occGreen]

end

end SafeAgents.OpenHier.OccupancyConservation.M7
