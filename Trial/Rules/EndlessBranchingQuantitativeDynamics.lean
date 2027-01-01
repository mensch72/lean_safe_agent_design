import Trial.Rules.EndlessBranchingDynamics
import Trial.Rules.EndlessBranchingRankedRooms
import Trial.Rules.EndlessCyclicAffine
import Mathlib

/-!
# Quantitative dynamics and homogeneous depth bounds for branching rooms

The affine branching update has a one-step error identity along each edge.
Iterating it gives a geometric error bound valid at every time, not only after
the rank-dependent exact-convergence time.  We also define the canonical distance
to the terminal edge and specialize the path product to a constant slope.
-/

namespace SafeAgents.OpenHier.BranchingQuantitativeDynamics

open Function Set Filter Topology
open SafeAgents.OpenHier.BranchingDynamics
open SafeAgents.OpenHier.GeneralChainLadder
open SafeAgents.OpenHier.SelfReferentialMoveLaws

universe u

section IterationBounds

variable {ι : Type u} (G : BranchRoomGraph ι) {φ : ℝ → ℝ}
  {e₀ e₁ e₂ a : ι → ℝ} {v : ℝ}

/-- One affine branching update subtracts the fixed value by applying the local
slope to the error in the outside value. -/
theorem branchRoomMap_sub_branchValue_of_affine
    (hAff : RoomMapAffine φ e₀ e₁ e₂ a) (w : ι → ℝ) (i : ι) :
    branchRoomMap G φ e₀ e₁ e₂ v w i - branchValue G a v i =
      a i * (G.outside v w i - G.outside v (branchValue G a v) i) := by
  have hfixed := congrFun (branchValue_isFixed_of_affine (v := v) G hAff) i
  unfold branchRoomMap at hfixed
  rw [hAff i] at hfixed
  rw [show branchRoomMap G φ e₀ e₁ e₂ v w i =
    1 + a i * (G.outside v w i - 1) from hAff i _ _, ← hfixed]
  ring

/-- At a terminal room, one affine update has exactly the fixed value. -/
theorem abs_branchRoomMap_sub_branchValue_of_next_none
    (hAff : RoomMapAffine φ e₀ e₁ e₂ a) (w : ι → ℝ) {i : ι}
    (hnext : G.next i = none) :
    |branchRoomMap G φ e₀ e₁ e₂ v w i - branchValue G a v i| = 0 := by
  rw [branchRoomMap_sub_branchValue_of_affine G hAff w i,
    G.outside_of_next_eq_none hnext, G.outside_of_next_eq_none hnext]
  simp

/-- At a nonterminal room, the one-step error is the local absolute slope times
the error at its successor. -/
theorem abs_branchRoomMap_sub_branchValue_of_next_some
    (hAff : RoomMapAffine φ e₀ e₁ e₂ a) (w : ι → ℝ) {i j : ι}
    (hnext : G.next i = some j) :
    |branchRoomMap G φ e₀ e₁ e₂ v w i - branchValue G a v i| =
      |a i| * |w j - branchValue G a v j| := by
  rw [branchRoomMap_sub_branchValue_of_affine G hAff w i,
    G.outside_of_next_eq_some hnext, G.outside_of_next_eq_some hnext, abs_mul]

/-- **Explicit Picard error bound.**  If all local absolute slopes are at most
`A`, and `C` bounds every initial error, then after `k` updates every room error
is at most `A ^ k * C`.  Terminal rooms only improve the bound: their error is
zero after one step. -/
theorem abs_iterate_branchRoomMap_sub_branchValue_le
    (hAff : RoomMapAffine φ e₀ e₁ e₂ a) {A C : ℝ}
    (hA0 : 0 ≤ A) (haA : ∀ i, |a i| ≤ A) (w : ι → ℝ)
    (hC : ∀ i, |w i - branchValue G a v i| ≤ C) (k : ℕ) (i : ι) :
    |(branchRoomMap G φ e₀ e₁ e₂ v)^[k] w i - branchValue G a v i| ≤
      A ^ k * C := by
  induction k generalizing i with
  | zero => simpa using hC i
  | succ k ih =>
      rw [Function.iterate_succ_apply']
      cases hnext : G.next i with
      | none =>
          rw [abs_branchRoomMap_sub_branchValue_of_next_none G hAff _ hnext]
          have hC0 : 0 ≤ C :=
            (abs_nonneg (w i - branchValue G a v i)).trans (hC i)
          exact mul_nonneg (pow_nonneg hA0 _) hC0
      | some j =>
          rw [abs_branchRoomMap_sub_branchValue_of_next_some G hAff _ hnext]
          have hpowC : 0 ≤ A ^ k * C :=
            (abs_nonneg ((branchRoomMap G φ e₀ e₁ e₂ v)^[k] w j -
              branchValue G a v j)).trans (ih j)
          calc
            |a i| * |(branchRoomMap G φ e₀ e₁ e₂ v)^[k] w j -
                branchValue G a v j|
                ≤ |a i| * (A ^ k * C) :=
              mul_le_mul_of_nonneg_left (ih j) (abs_nonneg _)
            _ ≤ A * (A ^ k * C) :=
              mul_le_mul_of_nonneg_right (haA i) hpowC
            _ = A ^ k.succ * C := by rw [pow_succ]; ring

/-- The geometric error bound gives pointwise convergence when `A < 1`. -/
theorem tendsto_iterate_branchRoomMap_apply_of_affine
    (hAff : RoomMapAffine φ e₀ e₁ e₂ a) {A C : ℝ}
    (hA0 : 0 ≤ A) (hA1 : A < 1) (haA : ∀ i, |a i| ≤ A) (w : ι → ℝ)
    (hC : ∀ i, |w i - branchValue G a v i| ≤ C) (i : ι) :
    Tendsto (fun k : ℕ => (branchRoomMap G φ e₀ e₁ e₂ v)^[k] w i)
      atTop (𝓝 (branchValue G a v i)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  have hpow : Tendsto (fun k : ℕ => A ^ k * C) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hA0 hA1).mul_const C
  refine squeeze_zero (fun k => dist_nonneg) (fun k => ?_) hpow
  simpa only [Real.dist_eq] using
    (abs_iterate_branchRoomMap_sub_branchValue_le G hAff hA0 haA w hC k i)

/-- Under the same uniform geometric hypotheses, branching Picard iterates
converge in the product topology, hence coordinatewise, to the affine solution. -/
theorem tendsto_iterate_branchRoomMap_of_affine
    (hAff : RoomMapAffine φ e₀ e₁ e₂ a) {A C : ℝ}
    (hA0 : 0 ≤ A) (hA1 : A < 1) (haA : ∀ i, |a i| ≤ A) (w : ι → ℝ)
    (hC : ∀ i, |w i - branchValue G a v i| ≤ C) :
    Tendsto (fun k : ℕ => (branchRoomMap G φ e₀ e₁ e₂ v)^[k] w)
      atTop (𝓝 (branchValue G a v)) := by
  rw [tendsto_pi_nhds]
  intro i
  exact tendsto_iterate_branchRoomMap_apply_of_affine G hAff hA0 hA1 haA w hC i

end IterationBounds

section CanonicalDepth

variable {ι : Type u} (G : BranchRoomGraph ι)

/-- View an affine branching graph as a ranked room graph, reusing the existing
`RoomDepth` and homogeneous ladder API. -/
def toRoomGraph (G : BranchRoomGraph ι) :
    SafeAgents.OpenHier.BranchingRankedRooms.RoomGraph ι where
  next := G.next
  rank := G.rank
  rank_next_lt := by
    intro i j h
    exact G.rank_lt h

/-- Canonical leaving distance to the terminal edge: terminal rooms have depth
one, and every other room is one step deeper than its successor. -/
noncomputable def branchDepth (G : BranchRoomGraph ι) (i : ι) : ℕ :=
  match h : G.next i with
  | none => 1
  | some j => branchDepth G j + 1
termination_by G.rank i
decreasing_by exact G.rank_lt h

@[simp] theorem branchDepth_of_next_none {i : ι} (h : G.next i = none) :
    branchDepth G i = 1 := by
  rw [branchDepth.eq_1, h]

@[simp] theorem branchDepth_of_next_some {i j : ι} (h : G.next i = some j) :
    branchDepth G i = branchDepth G j + 1 := by
  rw [branchDepth.eq_1, h]

/-- Canonical depth is positive at every room. -/
theorem branchDepth_pos (i : ι) : 0 < branchDepth G i := by
  cases hnext : G.next i with
  | none => rw [branchDepth_of_next_none G hnext]; exact Nat.zero_lt_one
  | some j => rw [branchDepth_of_next_some G hnext]; omega

/-- The canonical depth is a witness for the existing `RoomDepth` predicate. -/
theorem branchDepth_isRoomDepth :
    SafeAgents.OpenHier.BranchingRankedRooms.RoomDepth (toRoomGraph G) (branchDepth G) := by
  refine ⟨?_, ?_⟩
  · intro i hi
    exact branchDepth_of_next_none G hi
  · intro i j hij
    exact branchDepth_of_next_some G hij

/-- For a constant local slope, the path product is exactly that slope raised
to the canonical edge distance. -/
theorem pathSlope_const_eq_pow_branchDepth (a : ℝ) (i : ι) :
    pathSlope G (fun _ => a) i = a ^ branchDepth G i := by
  have key : ∀ n (j : ι), G.rank j = n →
      pathSlope G (fun _ => a) j = a ^ branchDepth G j := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
        intro j hj
        cases hnext : G.next j with
        | none =>
            rw [pathSlope_of_next_none G _ hnext,
              branchDepth_of_next_none G hnext, pow_one]
        | some k =>
            have hlt : G.rank k < n := by
              rw [← hj]
              exact G.rank_lt hnext
            rw [pathSlope_of_next_some G _ hnext, ih (G.rank k) hlt k rfl,
              branchDepth_of_next_some G hnext, pow_succ]
            ring
  exact key (G.rank i) i rfl

/-- The homogeneous affine value is the existing distance ladder. -/
theorem branchValue_const_eq_pow_branchDepth (a v : ℝ) (i : ι) :
    branchValue G (fun _ => a) v i =
      1 + a ^ branchDepth G i * (v - 1) := by
  unfold branchValue
  rw [pathSlope_const_eq_pow_branchDepth]

/-- At the uniform discount slope, `branchValue` definitionally specializes to
`branchingLadderValue` at canonical depth. -/
theorem branchValue_ladderSlope_eq_branchingLadderValue (δ v : ℝ) (i : ι) :
    branchValue G (fun _ => ladderSlope δ) v i =
      SafeAgents.OpenHier.BranchingRankedRooms.branchingLadderValue
        δ v (branchDepth G) i := by
  exact branchValue_const_eq_pow_branchDepth G (ladderSlope δ) v i

/-- Exact depth-decay formula for the distance of a homogeneous value from one. -/
theorem abs_branchValue_const_sub_one (a v : ℝ) (i : ι) :
    |branchValue G (fun _ => a) v i - 1| =
      |a| ^ branchDepth G i * |v - 1| := by
  calc
    |branchValue G (fun _ => a) v i - 1| =
        |a ^ branchDepth G i * (v - 1)| := by
      congr 1
      rw [branchValue_const_eq_pow_branchDepth]
      ring
    _ = |a| ^ branchDepth G i * |v - 1| := by rw [abs_mul, abs_pow]

/-- If a room is at least `n` steps from the edge and `0 ≤ a ≤ 1`, its distance
from one is bounded by the depth-`n` geometric quantity. -/
theorem abs_branchValue_const_sub_one_le_of_depth_ge
    {a v : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) {n : ℕ} (i : ι)
    (hn : n ≤ branchDepth G i) :
    |branchValue G (fun _ => a) v i - 1| ≤ a ^ n * |v - 1| := by
  rw [abs_branchValue_const_sub_one, abs_of_nonneg ha0]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one ha0 ha1 hn) (abs_nonneg _)

/-- Every room is at least one step from the edge, giving the depth-one case of
the homogeneous decay estimate. -/
theorem abs_branchValue_const_sub_one_le
    {a v : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (i : ι) :
    |branchValue G (fun _ => a) v i - 1| ≤ a * |v - 1| := by
  simpa using abs_branchValue_const_sub_one_le_of_depth_ge G ha0 ha1 i
    (branchDepth_pos G i)

end CanonicalDepth

section UniformDiscount

variable {ι : Type u} (G : BranchRoomGraph ι)

/-- Equal uniform discounts give the affine room system with slope
`ladderSlope δ`, reusing the scalar uniform-map identity. -/
theorem roomMapAffine_uniform_ladderSlope (q δ : ℝ) (hδ : δ ≤ 1) :
    RoomMapAffine (constantProbability q) (fun _ : ι => δ) (fun _ : ι => δ)
      (fun _ : ι => δ) (fun _ => ladderSlope δ) := by
  intro i outside w
  exact SafeAgents.OpenHier.CyclicAffine.selfRoomMap_uniform_eq_affine hδ

/-- For uniform discounts in `[0,1)`, Picard iteration has the explicit
geometric error bound relative to the existing homogeneous branching ladder. -/
theorem abs_iterate_uniform_branchRoomMap_sub_branchingLadderValue_le
    (q δ v C : ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (w : ι → ℝ)
    (hC : ∀ i, |w i - SafeAgents.OpenHier.BranchingRankedRooms.branchingLadderValue
      δ v (branchDepth G) i| ≤ C) (k : ℕ) (i : ι) :
    |(branchRoomMap G (constantProbability q) (fun _ : ι => δ) (fun _ : ι => δ)
      (fun _ : ι => δ) v)^[k] w i -
        SafeAgents.OpenHier.BranchingRankedRooms.branchingLadderValue
          δ v (branchDepth G) i|
      ≤ (ladderSlope δ) ^ k * C := by
  have ha0 := (SafeAgents.OpenHier.CyclicAffine.ladderSlope_mem_of_nonneg_lt_one
    hδ0 hδ1).1
  have hAff := roomMapAffine_uniform_ladderSlope (ι := ι) q δ hδ1.le
  rw [← branchValue_ladderSlope_eq_branchingLadderValue G δ v i]
  exact abs_iterate_branchRoomMap_sub_branchValue_le G hAff ha0
    (fun j => by simp [abs_of_nonneg ha0]) w (fun j => by
      rw [branchValue_ladderSlope_eq_branchingLadderValue G δ v j]
      exact hC j) k i

/-- Uniform-discount branching iterates converge coordinatewise to the
homogeneous ladder, with the initial error bound `C` making the rate explicit
in the preceding theorem. -/
theorem tendsto_uniform_branchRoomMap_of_nonneg_lt_one
    (q δ v C : ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (w : ι → ℝ)
    (hC : ∀ i, |w i - SafeAgents.OpenHier.BranchingRankedRooms.branchingLadderValue
      δ v (branchDepth G) i| ≤ C) :
    Tendsto (fun k : ℕ => (branchRoomMap G (constantProbability q)
      (fun _ : ι => δ) (fun _ : ι => δ) (fun _ : ι => δ) v)^[k] w)
      atTop (𝓝 (SafeAgents.OpenHier.BranchingRankedRooms.branchingLadderValue
        δ v (branchDepth G))) := by
  obtain ⟨ha0, ha1⟩ := SafeAgents.OpenHier.CyclicAffine.ladderSlope_mem_of_nonneg_lt_one
    hδ0 hδ1
  have hAff := roomMapAffine_uniform_ladderSlope (ι := ι) q δ hδ1.le
  have hvalue : branchValue G (fun _ => ladderSlope δ) v =
      SafeAgents.OpenHier.BranchingRankedRooms.branchingLadderValue
        δ v (branchDepth G) := by
    funext i
    exact branchValue_ladderSlope_eq_branchingLadderValue G δ v i
  rw [← hvalue]
  exact tendsto_iterate_branchRoomMap_of_affine G hAff ha0 ha1
    (fun j => by simp [abs_of_nonneg ha0]) w (fun j => by
      rw [hvalue]
      exact hC j)

/-- Specialized homogeneous depth decay for a uniform discount in `[0,1)`. -/
theorem abs_branchingLadderValue_sub_one_le_of_depth_ge
    (δ v : ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) {n : ℕ} (i : ι)
    (hn : n ≤ branchDepth G i) :
    |SafeAgents.OpenHier.BranchingRankedRooms.branchingLadderValue
      δ v (branchDepth G) i - 1| ≤ (ladderSlope δ) ^ n * |v - 1| := by
  obtain ⟨ha0, ha1⟩ := SafeAgents.OpenHier.CyclicAffine.ladderSlope_mem_of_nonneg_lt_one
    hδ0 hδ1
  rw [← branchValue_ladderSlope_eq_branchingLadderValue G δ v i]
  exact abs_branchValue_const_sub_one_le_of_depth_ge G ha0 ha1.le i hn

end UniformDiscount

end SafeAgents.OpenHier.BranchingQuantitativeDynamics
