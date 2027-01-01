import Trial.Rules.EndlessWeightedCyclicCoupling
import Trial.Rules.EndlessWeightedBranchingSymmetry
import Trial.Rules.EndlessWeightedDeterministicBridge
import Trial.Rules.EndlessCyclicAffine
import Trial.Rules.EndlessFixedPointInversion

/-!
# Rotation symmetry and closed forms for weighted cyclic rooms

This module specializes the general weighted-branching relabelling API to the
rotation of `Fin n`.  It also isolates the successor-only case of the weighted
cyclic coupling: stochastic successor rows and zero terminal weight.  In that
case the constant unit vector is always a fixed point, including the degenerate
affine slope one.  Finally, Dirac weights on `finRotate` recover the uniform
affine cyclic recurrence.
-/

namespace SafeAgents.OpenHier.WeightedCyclicRotation

open Set Function
open SafeAgents OpenHier
open SafeAgents.OpenHier.SelfReferentialMoveLaws
open SafeAgents.OpenHier.FixedPointInversion
open SafeAgents.OpenHier.WeightedBranchingKernel
open SafeAgents.OpenHier.WeightedBranchingBanach
open SafeAgents.OpenHier.WeightedBranchingSymmetry
open SafeAgents.OpenHier.WeightedCyclicCoupling
open SafeAgents.OpenHier.WeightedDeterministicBridge
open SafeAgents.OpenHier.CyclicAffine
open SafeAgents.OpenHier.GeneralChainLadder
open SafeAgents.OpenHier.BranchingDynamics

/-! ### Rotation automorphisms -/

/-- All room-indexed data of a weighted system are invariant under one cyclic
rotation.  The reading law and edge value are scalar parameters and hence need
no separate hypothesis. -/
structure CyclicInvariant {n : ℕ} (S : WeightedSystem (Fin n)) : Prop where
  e₀_rotate : ∀ i, S.e₀ (finRotate n i) = S.e₀ i
  e₁_rotate : ∀ i, S.e₁ (finRotate n i) = S.e₁ i
  e₂_rotate : ∀ i, S.e₂ (finRotate n i) = S.e₂ i
  P_rotate : ∀ i j, S.P (finRotate n i) (finRotate n j) = S.P i j
  r_rotate : ∀ i, S.r (finRotate n i) = S.r i

/-- One cyclic rotation as an automorphism of a rotation-invariant weighted
system. -/
def cyclicRotationIso {n : ℕ} (S : WeightedSystem (Fin n))
    (hS : CyclicInvariant S) : WeightedSystemIso S S where
  toEquiv := finRotate n
  phi_eq := rfl
  e₀_map := hS.e₀_rotate
  e₁_map := hS.e₁_rotate
  e₂_map := hS.e₂_rotate
  P_map := hS.P_rotate
  r_map := hS.r_rotate
  v_eq := rfl

/-- Rotation pulls back every fixed point of a rotation-invariant system. -/
theorem fixed_comp_finRotate {n : ℕ} {S : WeightedSystem (Fin n)}
    (hS : CyclicInvariant S) {w : Fin n → ℝ} (hw : S.Fixed w) :
    S.Fixed (w ∘ finRotate n) :=
  (cyclicRotationIso S hS).fixed_comp hw

/-- A unique fixed point in the branching box is invariant under rotation. -/
theorem fixed_apply_finRotate_of_unique {n : ℕ} {S : WeightedSystem (Fin n)}
    (hS : CyclicInvariant S) {w : Fin n → ℝ}
    (hw : w ∈ branchBox (ι := Fin n) S.v) (hfix : S.Fixed w)
    (hu : S.UniqueFixedInBox) (i : Fin n) :
    w (finRotate n i) = w i :=
  (cyclicRotationIso S hS).fixed_apply_of_unique hw hfix hu i

/-- One-step rotation invariance extends to every iterate. -/
theorem apply_finRotate_iterate_of_invariant {n : ℕ} {w : Fin n → ℝ}
    (h : ∀ i, w (finRotate n i) = w i) (k : ℕ) (i : Fin n) :
    w ((finRotate n)^[k] i) = w i := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih =>
      rw [Function.iterate_succ_apply]
      exact (ih (finRotate n i)).trans (h i)

/-- The rotation orbit of `Fin n` is transitive: one-step invariant functions
are constant.  The statement also covers the empty type vacuously. -/
theorem eq_of_finRotate_invariant {n : ℕ} {w : Fin n → ℝ}
    (h : ∀ i, w (finRotate n i) = w i) (i j : Fin n) : w i = w j := by
  have hne : NeZero n := i.neZero
  let k : Fin n := j - i
  have hk : (finRotate n)^[k.val] i = j := by
    rw [← finCycle_eq_finRotate_iterate]
    simp only [finCycle_apply]
    dsimp [k]
    abel
  have hi := apply_finRotate_iterate_of_invariant h k.val i
  rw [hk] at hi
  exact hi.symm

/-- Uniqueness in the box plus cyclic invariance forces a constant solution. -/
theorem eq_const_of_unique_of_cyclicInvariant {n : ℕ} {S : WeightedSystem (Fin n)}
    (hS : CyclicInvariant S) {w : Fin n → ℝ}
    (hw : w ∈ branchBox (ι := Fin n) S.v) (hfix : S.Fixed w)
    (hu : S.UniqueFixedInBox) (i₀ : Fin n) : w = fun _ => w i₀ := by
  funext i
  exact eq_of_finRotate_invariant
    (fixed_apply_finRotate_of_unique hS hw hfix hu) i i₀

/-- A contraction on the box supplies the uniqueness needed for constancy. -/
theorem eq_const_of_contraction_of_cyclicInvariant {n : ℕ}
    {S : WeightedSystem (Fin n)} {K : ℝ} (hcont : S.Contraction K)
    (hS : CyclicInvariant S) {w : Fin n → ℝ}
    (hw : w ∈ branchBox (ι := Fin n) S.v) (hfix : S.Fixed w) (i₀ : Fin n) :
    w = fun _ => w i₀ := by
  apply eq_const_of_unique_of_cyclicInvariant hS hw hfix ?_ i₀
  intro w' w'' hw' hw'' hfix' hfix''
  exact branchFixed_unique_in_box hcont hw' hw'' hfix' hfix''

/-! ### The duration-based weighted cyclic system -/

/-- The scalar weighted system associated with `weightedCyclicModel`.  The
terminal row is zero; `v` is retained only to use the general branching box API
and does not enter the successor-only equations. -/
noncomputable def weightedCyclicSystem (n : ℕ) (φ : ℝ → ℝ)
    (d₁ d₂ d₀ : Fin n → ℝ) (P : Fin n → Fin n → ℝ) (v : ℝ) :
    WeightedSystem (Fin n) where
  φ := φ
  e₀ := fun i => SafeAgents.expFactor 1 (d₀ i)
  e₁ := fun i => SafeAgents.expFactor 1 (d₁ i)
  e₂ := fun i => SafeAgents.expFactor 1 (d₂ i)
  P := P
  r := fun _ => 0
  v := v

/-- The bundled fixed-point predicate is exactly the room-local duration
 equation with the weighted successor expectation from the coupling module. -/
theorem weightedCyclicSystem_fixed_iff {n : ℕ} {φ : ℝ → ℝ}
    {d₁ d₂ d₀ : Fin n → ℝ} {P : Fin n → Fin n → ℝ} {v : ℝ} {w : Fin n → ℝ} :
    (weightedCyclicSystem n φ d₁ d₂ d₀ P v).Fixed w ↔
      ∀ i, selfRoomMap φ (SafeAgents.expFactor 1 (d₀ i))
        (SafeAgents.expFactor 1 (d₁ i)) (SafeAgents.expFactor 1 (d₂ i))
        (weightedOutside P w i) (w i) = w i := by
  constructor
  · intro h i
    have hi := h i
    simpa [WeightedSystem.Fixed, BranchFixed, weightedCyclicSystem, outside,
      weightedOutside] using hi
  · intro h i
    have hi := h i
    simpa [WeightedSystem.Fixed, BranchFixed, weightedCyclicSystem, outside,
      weightedOutside] using hi

/-- Rotation-invariant durations and circulant successor weights make the
_duration-based cyclic system rotation invariant. -/
theorem cyclicInvariant_weightedCyclicSystem {n : ℕ} {φ : ℝ → ℝ}
    {d₁ d₂ d₀ : Fin n → ℝ} {P : Fin n → Fin n → ℝ} {v : ℝ}
    (hd₁ : ∀ i, d₁ (finRotate n i) = d₁ i)
    (hd₂ : ∀ i, d₂ (finRotate n i) = d₂ i)
    (hd₀ : ∀ i, d₀ (finRotate n i) = d₀ i)
    (hP : ∀ i j, P (finRotate n i) (finRotate n j) = P i j) :
    CyclicInvariant (weightedCyclicSystem n φ d₁ d₂ d₀ P v) := by
  refine
    { e₀_rotate := ?_
      e₁_rotate := ?_
      e₂_rotate := ?_
      P_rotate := hP
      r_rotate := fun _ => rfl }
  · intro i
    change SafeAgents.expFactor 1 (d₀ (finRotate n i)) = SafeAgents.expFactor 1 (d₀ i)
    rw [hd₀ i]
  · intro i
    change SafeAgents.expFactor 1 (d₁ (finRotate n i)) = SafeAgents.expFactor 1 (d₁ i)
    rw [hd₁ i]
  · intro i
    change SafeAgents.expFactor 1 (d₂ (finRotate n i)) = SafeAgents.expFactor 1 (d₂ i)
    rw [hd₂ i]

/-- Constancy of a unique contraction fixed point, expressed directly for the
weighted cyclic duration data. -/
theorem weightedCyclicSystem_eq_const_of_contraction {n : ℕ} {φ : ℝ → ℝ}
    {d₁ d₂ d₀ : Fin n → ℝ} {P : Fin n → Fin n → ℝ} {v K : ℝ}
    (hcont : (weightedCyclicSystem n φ d₁ d₂ d₀ P v).Contraction K)
    (hd₁ : ∀ i, d₁ (finRotate n i) = d₁ i)
    (hd₂ : ∀ i, d₂ (finRotate n i) = d₂ i)
    (hd₀ : ∀ i, d₀ (finRotate n i) = d₀ i)
    (hP : ∀ i j, P (finRotate n i) (finRotate n j) = P i j)
    {w : Fin n → ℝ} (hw : w ∈ branchBox (ι := Fin n) v)
    (hfix : (weightedCyclicSystem n φ d₁ d₂ d₀ P v).Fixed w) (i₀ : Fin n) :
    w = fun _ => w i₀ :=
  eq_const_of_contraction_of_cyclicInvariant hcont
    (cyclicInvariant_weightedCyclicSystem hd₁ hd₂ hd₀ hP) hw hfix i₀

/-! ### A concrete genuinely weighted circulant example -/

/-- Uniform successor weights on a nonempty finite cycle.  For `n ≥ 2` every
row splits its mass among at least two distinct successors. -/
noncomputable def uniformSuccessorWeights (n : ℕ) [NeZero n] :
    Fin n → Fin n → ℝ :=
  fun _ _ => (n : ℝ)⁻¹

/-- Uniform successor weights are row stochastic. -/
theorem weightedStochastic_uniformSuccessorWeights (n : ℕ) [NeZero n] :
    WeightedStochastic (uniformSuccessorWeights n) := by
  have hn : (n : ℝ) ≠ 0 := by
    exact_mod_cast (NeZero.ne n)
  constructor
  · intro i j
    exact inv_nonneg.mpr (Nat.cast_nonneg n)
  · intro i
    simp [uniformSuccessorWeights, nsmul_eq_mul, hn]

/-- Uniform successor weights are unchanged by every simultaneous rotation. -/
theorem uniformSuccessorWeights_rotate (n : ℕ) [NeZero n] (i j : Fin n) :
    uniformSuccessorWeights n (finRotate n i) (finRotate n j) =
      uniformSuccessorWeights n i j :=
  rfl

/-- Constant durations with uniform multi-successor weights give a concrete
rotation-invariant weighted cyclic system. -/
theorem cyclicInvariant_uniformCyclicSystem (n : ℕ) [NeZero n]
    (φ : ℝ → ℝ) (d₁ d₂ d₀ v : ℝ) :
    CyclicInvariant (weightedCyclicSystem n φ (fun _ => d₁) (fun _ => d₂)
      (fun _ => d₀) (uniformSuccessorWeights n) v) :=
  cyclicInvariant_weightedCyclicSystem (fun _ => rfl) (fun _ => rfl)
    (fun _ => rfl) (uniformSuccessorWeights_rotate n)

/-! ### Successor-only stochastic rows -/

/-- A row-stochastic successor matrix with zero terminal row is stochastic in
the general weighted-branching sense. -/
theorem stochasticWeights_zero_terminal {n : ℕ} {P : Fin n → Fin n → ℝ}
    (hP : WeightedStochastic P) :
    StochasticWeights P (fun _ : Fin n => (0 : ℝ)) := by
  refine ⟨hP.1, fun _ => le_rfl, ?_⟩
  intro i
  simpa using hP.2 i

/-- Successor-only stochastic rows are homogeneous with common successor mass
one. -/
theorem homogeneousWeights_zero_terminal {n : ℕ} {P : Fin n → Fin n → ℝ}
    (hP : WeightedStochastic P) :
    HomogeneousWeights P (fun _ : Fin n => (0 : ℝ)) 1 :=
  homogeneousWeights_of_stochasticWeights (stochasticWeights_zero_terminal hP)
    (fun i => hP.2 i)

/-- The general outside value with zero terminal row is the coupling module's
weighted successor expectation. -/
theorem outside_zero_terminal {n : ℕ} (P : Fin n → Fin n → ℝ) (v : ℝ)
    (w : Fin n → ℝ) (i : Fin n) :
    outside P (fun _ : Fin n => (0 : ℝ)) v w i = weightedOutside P w i := by
  simp [outside, weightedOutside]

/-- **Unit closed form at every affine slope.**  For stochastic successor rows
and zero terminal weight, the constant unit vector is fixed for arbitrary
reading law and discounts.  In particular this includes slope one, where the
generic homogeneous formula has a zero denominator. -/
theorem branchFixed_one_of_weightedStochastic {n : ℕ} {φ : ℝ → ℝ}
    {e₀ e₁ e₂ : Fin n → ℝ} {P : Fin n → Fin n → ℝ} {v : ℝ}
    (hP : WeightedStochastic P) :
    BranchFixed φ e₀ e₁ e₂ P (fun _ : Fin n => (0 : ℝ)) v (fun _ => 1) := by
  intro i
  have hout : outside P (fun _ : Fin n => (0 : ℝ)) v (fun _ => 1) i = 1 := by
    simp [outside, hP.2 i]
  change selfRoomMap φ (e₀ i) (e₁ i) (e₂ i)
    (outside P (fun _ : Fin n => (0 : ℝ)) v (fun _ => 1) i) 1 = 1
  rw [hout]
  exact selfRoomMap_v_eq_one φ (e₀ i) (e₁ i) (e₂ i) 1

/-- The constant unit vector solves the duration-based weighted cyclic system. -/
theorem weightedCyclicSystem_fixed_one {n : ℕ} {φ : ℝ → ℝ}
    {d₁ d₂ d₀ : Fin n → ℝ} {P : Fin n → Fin n → ℝ} {v : ℝ}
    (hP : WeightedStochastic P) :
    (weightedCyclicSystem n φ d₁ d₂ d₀ P v).Fixed (fun _ => 1) :=
  branchFixed_one_of_weightedStochastic hP

/-- At successor mass one the generic homogeneous value collapses to one,
without any denominator hypothesis. -/
theorem homogeneousValue_successorOnly (a v : ℝ) :
    homogeneousValue a 1 v = 1 := by
  simp [homogeneousValue, homogeneousSlope]

/-- The explicit positive solution needs no continuity or fixed-point theorem. -/
theorem weightedCyclicSystem_exists_positive {n : ℕ} {φ : ℝ → ℝ}
    {d₁ d₂ d₀ : Fin n → ℝ} {P : Fin n → Fin n → ℝ} {v : ℝ}
    (hP : WeightedStochastic P) :
    ∃ w ∈ branchBox (ι := Fin n) v,
      (∀ i, 0 < w i) ∧ (weightedCyclicSystem n φ d₁ d₂ d₀ P v).Fixed w :=
  ⟨fun _ => 1, one_mem_branchBox v, fun _ => zero_lt_one,
    weightedCyclicSystem_fixed_one hP⟩

/-- Under a box contraction, the explicit unit solution is the only fixed point. -/
theorem eq_one_of_contraction_of_weightedStochastic {n : ℕ} {φ : ℝ → ℝ}
    {e₀ e₁ e₂ : Fin n → ℝ} {P : Fin n → Fin n → ℝ} {v K : ℝ}
    (hcont : WeightedBranchContraction φ e₀ e₁ e₂ P
      (fun _ : Fin n => (0 : ℝ)) v K)
    (hP : WeightedStochastic P) {w : Fin n → ℝ}
    (hw : w ∈ branchBox (ι := Fin n) v)
    (hfix : BranchFixed φ e₀ e₁ e₂ P (fun _ : Fin n => (0 : ℝ)) v w) :
    w = fun _ => 1 :=
  branchFixed_unique_in_box hcont hw (one_mem_branchBox v) hfix
    (branchFixed_one_of_weightedStochastic hP)

/-- Contraction uniqueness for the duration-based weighted cyclic system. -/
theorem weightedCyclicSystem_eq_one_of_contraction {n : ℕ} {φ : ℝ → ℝ}
    {d₁ d₂ d₀ : Fin n → ℝ} {P : Fin n → Fin n → ℝ} {v K : ℝ}
    (hcont : (weightedCyclicSystem n φ d₁ d₂ d₀ P v).Contraction K)
    (hP : WeightedStochastic P) {w : Fin n → ℝ}
    (hw : w ∈ branchBox (ι := Fin n) v)
    (hfix : (weightedCyclicSystem n φ d₁ d₂ d₀ P v).Fixed w) :
    w = fun _ => 1 :=
  eq_one_of_contraction_of_weightedStochastic hcont hP hw hfix

/-! ### Affine successor-only systems -/

/-- The displacement of a successor-only outside value from one is controlled
by the sup-norm displacement of the room vector. -/
theorem abs_outside_sub_one_le_of_weightedStochastic {n : ℕ}
    {P : Fin n → Fin n → ℝ} (hP : WeightedStochastic P)
    {v : ℝ} {w : Fin n → ℝ} (i : Fin n) :
    |outside P (fun _ : Fin n => (0 : ℝ)) v w i - 1| ≤
      dist w (fun _ : Fin n => (1 : ℝ)) := by
  have hrepr : outside P (fun _ : Fin n => (0 : ℝ)) v w i - 1 =
      ∑ j, P i j * (w j - 1) := by
    simp only [outside, zero_mul, add_zero]
    calc
      (∑ j, P i j * w j) - 1 = (∑ j, P i j * w j) - ∑ j, P i j := by
        rw [hP.2 i]
      _ = ∑ j, (P i j * w j - P i j) := by
        rw [Finset.sum_sub_distrib]
      _ = ∑ j, P i j * (w j - 1) := by
        apply Finset.sum_congr rfl
        intro j _
        ring
  rw [hrepr]
  calc
    |∑ j, P i j * (w j - 1)| ≤ ∑ j, |P i j * (w j - 1)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, P i j * dist w (fun _ : Fin n => (1 : ℝ)) := by
      apply Finset.sum_le_sum
      intro j _
      rw [abs_mul, abs_of_nonneg (hP.1 i j)]
      apply mul_le_mul_of_nonneg_left _ (hP.1 i j)
      rw [← Real.dist_eq]
      exact dist_le_pi_dist w (fun _ : Fin n => (1 : ℝ)) j
    _ = (∑ j, P i j) * dist w (fun _ : Fin n => (1 : ℝ)) :=
      (Finset.sum_mul _ _ _).symm
    _ = dist w (fun _ : Fin n => (1 : ℝ)) := by rw [hP.2 i, one_mul]

/-- A constant vector solves a uniform affine successor-only system precisely
when its value satisfies the scalar fixed-point equation. -/
theorem branchFixed_const_of_affine_of_weightedStochastic {n : ℕ} {φ : ℝ → ℝ}
    {e₀ e₁ e₂ : Fin n → ℝ} {P : Fin n → Fin n → ℝ} {a v c : ℝ}
    (hAff : RoomMapAffine φ e₀ e₁ e₂ (fun _ => a))
    (hP : WeightedStochastic P) (hc : 1 + a * (c - 1) = c) :
    BranchFixed φ e₀ e₁ e₂ P (fun _ : Fin n => (0 : ℝ)) v (fun _ => c) := by
  intro i
  have hout : outside P (fun _ : Fin n => (0 : ℝ)) v (fun _ => c) i = c := by
    simp only [outside, zero_mul, add_zero]
    rw [← Finset.sum_mul, hP.2 i, one_mul]
  change selfRoomMap φ (e₀ i) (e₁ i) (e₂ i)
    (outside P (fun _ : Fin n => (0 : ℝ)) v (fun _ => c) i) c = c
  rw [hAff i, hout]
  exact hc

/-- At affine slope one, every constant vector is a successor-only solution. -/
theorem branchFixed_const_of_affine_slope_one {n : ℕ} {φ : ℝ → ℝ}
    {e₀ e₁ e₂ : Fin n → ℝ} {P : Fin n → Fin n → ℝ} {v c : ℝ}
    (hAff : RoomMapAffine φ e₀ e₁ e₂ (fun _ => 1))
    (hP : WeightedStochastic P) :
    BranchFixed φ e₀ e₁ e₂ P (fun _ : Fin n => (0 : ℝ)) v (fun _ => c) :=
  branchFixed_const_of_affine_of_weightedStochastic hAff hP (by ring)

/-- **Sharp affine threshold for genuinely weighted successor rows.**  If the
common affine slope is in `[0,1)`, every successor-only fixed point is the
constant unit vector, with no box or positivity restriction. -/
theorem branchFixed_eq_one_of_affine_of_weightedStochastic {n : ℕ} {φ : ℝ → ℝ}
    {e₀ e₁ e₂ : Fin n → ℝ} {P : Fin n → Fin n → ℝ} {a v : ℝ}
    (hAff : RoomMapAffine φ e₀ e₁ e₂ (fun _ => a))
    (hP : WeightedStochastic P) (ha0 : 0 ≤ a) (ha1 : a < 1)
    {w : Fin n → ℝ}
    (hfix : BranchFixed φ e₀ e₁ e₂ P (fun _ : Fin n => (0 : ℝ)) v w) :
    w = fun _ => 1 := by
  have hdist : dist w (fun _ : Fin n => (1 : ℝ)) ≤
      a * dist w (fun _ : Fin n => (1 : ℝ)) := by
    rw [dist_pi_le_iff (mul_nonneg ha0 dist_nonneg)]
    intro i
    have hi := hfix i
    rw [hAff i] at hi
    have hdiff : w i - 1 = a * (outside P (fun _ : Fin n => (0 : ℝ)) v w i - 1) := by
      linarith
    rw [Real.dist_eq]
    change |w i - 1| ≤ a * dist w (fun _ : Fin n => (1 : ℝ))
    rw [hdiff, abs_mul, abs_of_nonneg ha0]
    exact mul_le_mul_of_nonneg_left
      (abs_outside_sub_one_le_of_weightedStochastic hP i) ha0
  have hdzero : dist w (fun _ : Fin n => (1 : ℝ)) = 0 := by
    by_contra hne
    have hdpos : 0 < dist w (fun _ : Fin n => (1 : ℝ)) :=
      lt_of_le_of_ne dist_nonneg (Ne.symm hne)
    have hlt : a * dist w (fun _ : Fin n => (1 : ℝ)) <
        dist w (fun _ : Fin n => (1 : ℝ)) := by
      calc
        a * dist w (fun _ : Fin n => (1 : ℝ)) <
            1 * dist w (fun _ : Fin n => (1 : ℝ)) :=
          mul_lt_mul_of_pos_right ha1 hdpos
        _ = dist w (fun _ : Fin n => (1 : ℝ)) := one_mul _
    exact lt_irrefl _ (hdist.trans_lt hlt)
  exact dist_eq_zero.mp hdzero

/-! ### Deterministic cycle comparison -/

/-- Dirac weights on the total successor `finRotate` give exactly the uniform
cyclic scalar equations, independently of the retained edge value. -/
theorem branchFixed_dirac_finRotate_iff_uniform {n : ℕ} {q δ v : ℝ}
    {w : Fin n → ℝ} :
    BranchFixed (constantProbability q) (fun _ => δ) (fun _ => δ) (fun _ => δ)
      (diracP (fun i => some (finRotate n i)))
      (diracR (fun i => some (finRotate n i))) v w ↔
        UniformCyclicFixedPoints n q δ w := by
  unfold BranchFixed UniformCyclicFixedPoints
  constructor
  · intro h i
    have hi := h i
    rw [outside_dirac] at hi
    simpa using hi
  · intro h i
    have hi := h i
    rw [outside_dirac]
    simpa using hi

/-- The deterministic weighted cycle is exactly the affine recurrence studied
in `EndlessCyclicAffine`. -/
theorem branchFixed_dirac_finRotate_iff_affine {n : ℕ} {q δ v : ℝ}
    (hδ : δ ≤ 1) {w : Fin n → ℝ} :
    BranchFixed (constantProbability q) (fun _ => δ) (fun _ => δ) (fun _ => δ)
      (diracP (fun i => some (finRotate n i)))
      (diracR (fun i => some (finRotate n i))) v w ↔
        CyclicAffineFixed (finRotate n) (ladderSlope δ) w :=
  (branchFixed_dirac_finRotate_iff_uniform (n := n) (q := q) (δ := δ)
    (v := v) (w := w)).trans (uniformCyclicFixedPoints_iff_affine hδ)

end SafeAgents.OpenHier.WeightedCyclicRotation
