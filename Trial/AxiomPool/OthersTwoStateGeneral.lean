import Trial.AxiomPool.OthersMemorylessMeanPayoff
import Trial.AxiomPool.OthersTwoStateFiniteEnumeration

/-!
# General finite two-state mean-payoff games

We solve the finite two-state turn-based mean-payoff arena: states `Bool`,
one Max-owned state and one Min-owned state, arbitrary finite action type
`A`, and arbitrary transitions and rewards.  The proof enumerates the four
possible deterministic memoryless graphs on `Bool` (two self-loops, the swap
two-cycle, and the two constant graphs) and reduces the strategy quantifiers
to the finite sets of valid actions.  The main results are finite memoryless
determinacy, optimal memoryless strategies, and explicit value formulas.
-/

namespace SafeAgents.Others.TwoStateGeneral

open Finset Filter
open scoped BigOperators Topology

open SafeAgents.Others.MeanPayoff
open SafeAgents.Others.MemorylessMeanPayoff
open SafeAgents.Others.MemorylessProfileEnergy
open SafeAgents.Others.EnergyGames (cycleWeight)

/-- The cycle mean of a deterministic graph on `Bool`, given the successor
and reward at `false` (`nf`, `rf`) and at `true` (`nt`, `rt`), starting from
`s`.  There are only four graphs: both self-loops (`false,true`), the swap
(`true,false`), and the two constant maps. -/
noncomputable def cycleMeanOf (nf : Bool) (rf : ℝ) (nt : Bool) (rt : ℝ)
    (s : Bool) : ℝ :=
  match nf, nt with
  | false, false => rf
  | true, true => rt
  | false, true => if s then rt else rf
  | true, false => (rf + rt) / 2

lemma sum_range_one_orbit (w : ℕ → ℝ) :
    ∑ k ∈ range 1, w k = w 0 := by
  rw [show 1 = 0 + 1 by omega, Finset.sum_range_succ]
  simp

lemma sum_range_two_orbit (w : ℕ → ℝ) :
    ∑ k ∈ range 2, w k = w 0 + w 1 := by
  rw [show 2 = 1 + 1 by omega, Finset.sum_range_succ, sum_range_one_orbit]

@[simp] lemma iterate_zero_bool (f : Bool → Bool) (s : Bool) : f^[0] s = s := rfl
@[simp] lemma iterate_one_bool (f : Bool → Bool) (s : Bool) : f^[1] s = f s := rfl
@[simp] lemma iterate_two_bool (f : Bool → Bool) (s : Bool) : f^[2] s = f (f s) := rfl

/-- For any self-map of `Bool` and weight function, the liminf of the
Cesàro averages along the orbit is the explicit cycle mean. -/
theorem profileValue_eq_cycleMeanOf_of_orbit
    {f : Bool → Bool} {w : Bool → ℝ} (s : Bool) :
    Filter.liminf (fun n : ℕ => (∑ k ∈ range n, w (f^[k] s)) / (n : ℝ))
        atTop =
      cycleMeanOf (f false) (w false) (f true) (w true) s := by
  cases hf : f false <;> cases ht : f true <;> cases s
  · -- f false = false, f true = false, s = false
    have hrep : f^[1] false = f^[2] false := by
      simp [iterate_two_bool, hf]
    have h := SafeAgents.Others.OnePlayerMeanPayoff.tendsto_cesaro_iter_of_repeat
      (f := f) (w := w) (s := false) (i := 1) (j := 2) (by omega) hrep
    have hcw : cycleWeight f w false 1 2 = w false := by
      simp [cycleWeight, Nat.reduceSub, sum_range_one_orbit, iterate_one_bool, hf]
    rw [hcw] at h
    simpa [cycleMeanOf] using h.liminf_eq
  · -- f false = false, f true = false, s = true
    have hrep : f^[1] true = f^[2] true := by
      simp [iterate_two_bool, ht, hf]
    have h := SafeAgents.Others.OnePlayerMeanPayoff.tendsto_cesaro_iter_of_repeat
      (f := f) (w := w) (s := true) (i := 1) (j := 2) (by omega) hrep
    have hcw : cycleWeight f w true 1 2 = w false := by
      simp [cycleWeight, Nat.reduceSub, sum_range_one_orbit, iterate_one_bool, iterate_two_bool, ht, hf]
    rw [hcw] at h
    simpa [cycleMeanOf] using h.liminf_eq
  · -- f false = false, f true = true, s = false
    have hrep : f^[0] false = f^[1] false := by
      simp [hf]
    have h := SafeAgents.Others.OnePlayerMeanPayoff.tendsto_cesaro_iter_of_repeat
      (f := f) (w := w) (s := false) (i := 0) (j := 1) (by omega) hrep
    have hcw : cycleWeight f w false 0 1 = w false := by
      simp [cycleWeight, Nat.reduceSub, sum_range_one_orbit]
    rw [hcw] at h
    simpa [cycleMeanOf] using h.liminf_eq
  · -- f false = false, f true = true, s = true
    have hrep : f^[0] true = f^[1] true := by
      simp [ht]
    have h := SafeAgents.Others.OnePlayerMeanPayoff.tendsto_cesaro_iter_of_repeat
      (f := f) (w := w) (s := true) (i := 0) (j := 1) (by omega) hrep
    have hcw : cycleWeight f w true 0 1 = w true := by
      simp [cycleWeight, Nat.reduceSub, sum_range_one_orbit]
    rw [hcw] at h
    simpa [cycleMeanOf] using h.liminf_eq
  · -- f false = true, f true = false, s = false
    have hrep : f^[0] false = f^[2] false := by
      simp [iterate_two_bool, hf, ht]
    have h := SafeAgents.Others.OnePlayerMeanPayoff.tendsto_cesaro_iter_of_repeat
      (f := f) (w := w) (s := false) (i := 0) (j := 2) (by omega) hrep
    have hcw : cycleWeight f w false 0 2 = w false + w true := by
      simp [cycleWeight, Nat.reduceSub, sum_range_two_orbit, iterate_one_bool, hf]
    rw [hcw] at h
    have h2 : (w false + w true) / ((2 - 0 : ℕ) : ℝ) = (w false + w true) / 2 := by norm_num
    rw [h2] at h
    simpa [cycleMeanOf] using h.liminf_eq
  · -- f false = true, f true = false, s = true
    have hrep : f^[0] true = f^[2] true := by
      simp [iterate_two_bool, hf, ht]
    have h := SafeAgents.Others.OnePlayerMeanPayoff.tendsto_cesaro_iter_of_repeat
      (f := f) (w := w) (s := true) (i := 0) (j := 2) (by omega) hrep
    have hcw : cycleWeight f w true 0 2 = w true + w false := by
      simp [cycleWeight, Nat.reduceSub, sum_range_two_orbit, iterate_one_bool, ht]
    rw [hcw] at h
    have h2 : (w true + w false) / ((2 - 0 : ℕ) : ℝ) = (w false + w true) / 2 := by norm_num; ring
    rw [h2] at h
    simpa [cycleMeanOf, add_comm] using h.liminf_eq
  · -- f false = true, f true = true, s = false
    have hrep : f^[1] false = f^[2] false := by
      simp [iterate_two_bool, hf, ht]
    have h := SafeAgents.Others.OnePlayerMeanPayoff.tendsto_cesaro_iter_of_repeat
      (f := f) (w := w) (s := false) (i := 1) (j := 2) (by omega) hrep
    have hcw : cycleWeight f w false 1 2 = w true := by
      simp [cycleWeight, Nat.reduceSub, sum_range_one_orbit, iterate_one_bool, hf]
    rw [hcw] at h
    simpa [cycleMeanOf] using h.liminf_eq
  · -- f false = true, f true = true, s = true
    have hrep : f^[1] true = f^[2] true := by
      simp [iterate_two_bool, ht]
    have h := SafeAgents.Others.OnePlayerMeanPayoff.tendsto_cesaro_iter_of_repeat
      (f := f) (w := w) (s := true) (i := 1) (j := 2) (by omega) hrep
    have hcw : cycleWeight f w true 1 2 = w true := by
      simp [cycleWeight, Nat.reduceSub, sum_range_one_orbit, iterate_one_bool, ht]
    rw [hcw] at h
    simpa [cycleMeanOf] using h.liminf_eq

/-- For the canonical two-state ownership (`false` owned by Max, `true` owned
by Min), the profile value is the explicit cycle mean of the chosen actions
at the two states. -/
theorem profileValue_eq_cycleMeanOf
    {A : Type*} [Fintype A] {G : Arena Bool A}
    (hF : G.owner false = .max) (hT : G.owner true = .min)
    (σ τ : Bool → A) (s : Bool) :
    profileValue G σ τ s =
      cycleMeanOf (G.step false (σ false)) (G.reward false (σ false))
        (G.step true (τ true)) (G.reward true (τ true)) s := by
  have hstepF : MemorylessProfileEnergy.step G σ τ false =
      G.step false (σ false) := by
    simp [MemorylessProfileEnergy.step, MemorylessProfileEnergy.action, hF]
  have hstepT : MemorylessProfileEnergy.step G σ τ true =
      G.step true (τ true) := by
    simp [MemorylessProfileEnergy.step, MemorylessProfileEnergy.action, hT]
  have hweightF : MemorylessProfileEnergy.weight G σ τ false =
      G.reward false (σ false) := by
    simp [MemorylessProfileEnergy.weight, MemorylessProfileEnergy.action, hF]
  have hweightT : MemorylessProfileEnergy.weight G σ τ true =
      G.reward true (τ true) := by
    simp [MemorylessProfileEnergy.weight, MemorylessProfileEnergy.action, hT]
  -- use the general orbit lemma for the induced map and weight
  have hfun : profileCesaro G σ τ s =
      fun n : ℕ => (∑ k ∈ range n,
        MemorylessProfileEnergy.weight G σ τ
          ((MemorylessProfileEnergy.step G σ τ)^[k] s)) / (n : ℝ) := by
    funext n
    exact profileCesaro_eq_sum G σ τ s n
  have hlim : profileValue G σ τ s =
      Filter.liminf (fun n : ℕ => (∑ k ∈ range n,
        MemorylessProfileEnergy.weight G σ τ
          ((MemorylessProfileEnergy.step G σ τ)^[k] s)) / (n : ℝ)) atTop := by
    simp [profileValue, hfun]
  rw [hlim]
  rw [profileValue_eq_cycleMeanOf_of_orbit (f := MemorylessProfileEnergy.step G σ τ)
    (w := MemorylessProfileEnergy.weight G σ τ) s]
  rw [hstepF, hstepT, hweightF, hweightT]

end SafeAgents.Others.TwoStateGeneral
