import Trial.AxiomPool.OthersMeanPayoff
import Trial.AxiomPool.OthersEnergyGames

/-!
# One-player undiscounted mean payoff on finite arenas

This file develops, from first principles, the theory of one-player mean payoff
on a finite deterministic turn-based arena `Arena S A` from
`Trial/AxiomPool/OthersMeanPayoff.lean`.  We ignore ownership and view a choice
of one valid action at every state (a memoryless policy) as a self-map.

The main chain of results is:

* `tendsto_cesaro_iter_of_repeat`: if `f^[i] s = f^[j] s` with `i < j`, then
  the Cesàro averages of `w` along the orbit converge to the mean weight on the
  repeated cycle.
* Consequently every memoryless policy has a well-defined long-run average,
  equal to `liminf` and `limsup` of its Cesàro averages, and this average is
  independent of the chosen repeated-state pair.
* `maxReachableCycleMean` is the maximum, over memoryless policies, of that
  long-run average.  It is attained by one policy and bounds every policy.
-/

namespace SafeAgents.Others.OnePlayerMeanPayoff

open Finset Filter
open scoped BigOperators Topology
open SafeAgents.Others.MeanPayoff
open SafeAgents.Others.EnergyGames

section Basic

variable {S A : Type*} [Fintype S] [Fintype A]

/-- A memoryless policy is a choice of one valid action at every state. -/
def IsPolicy (G : Arena S A) (σ : S → A) : Prop :=
  ∀ s, G.valid s (σ s)

/-- The state transition induced by a memoryless policy. -/
def policyNext (G : Arena S A) (σ : S → A) : S → S :=
  fun s => G.step s (σ s)

/-- The reward function induced by a memoryless policy. -/
def policyReward (G : Arena S A) (σ : S → A) : S → ℝ :=
  fun s => G.reward s (σ s)

/-- The state reached after `n` steps under a memoryless policy. -/
def play (G : Arena S A) (σ : S → A) (s0 : S) (n : ℕ) : S :=
  (policyNext G σ)^[n] s0

/-- Reward earned on the `n`-th move. -/
def rewardAt (G : Arena S A) (σ : S → A) (s0 : S) (n : ℕ) : ℝ :=
  G.reward (play G σ s0 n) (σ (play G σ s0 n))

/-- Total reward over the first `n` moves. -/
noncomputable def cumulative (G : Arena S A) (σ : S → A) (s0 : S) (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range n, rewardAt G σ s0 k

/-- The `n`-th Cesàro average of the reward sequence. -/
noncomputable def cesaro (G : Arena S A) (σ : S → A) (s0 : S) (n : ℕ) : ℝ :=
  cumulative G σ s0 n / (n : ℝ)

/-- The lower limit of the Cesàro averages of a memoryless policy. -/
noncomputable def liminfCesaro (G : Arena S A) (σ : S → A) (s0 : S) : ℝ :=
  Filter.liminf (fun n => cesaro G σ s0 n) Filter.atTop

/-- The upper limit of the Cesàro averages of a memoryless policy. -/
noncomputable def limsupCesaro (G : Arena S A) (σ : S → A) (s0 : S) : ℝ :=
  Filter.limsup (fun n => cesaro G σ s0 n) Filter.atTop

theorem cumulative_eq_iterCum (G : Arena S A) (σ : S → A) (s0 : S) (n : ℕ) :
    cumulative G σ s0 n =
      iterCum (policyNext G σ) (policyReward G σ) s0 n := by
  rfl

theorem rewardAt_eq_policyReward (G : Arena S A) (σ : S → A) (s0 : S) (n : ℕ) :
    rewardAt G σ s0 n =
      policyReward G σ ((policyNext G σ)^[n] s0) := by
  rfl

end Basic

/-! ## Cesàro convergence for an eventually periodic orbit -/

section Periodic

variable {S : Type*}

/-- A bound on the absolute value of the remainder sum modulo `p`. -/
lemma abs_sum_range_mod_le {g : ℕ → ℝ} {p : ℕ} (hp : 0 < p) (m : ℕ) :
    |∑ k ∈ Finset.range (m % p), g k| ≤
      ∑ k ∈ Finset.range p, |g k| := by
  calc
    |∑ k ∈ Finset.range (m % p), g k|
        ≤ ∑ k ∈ Finset.range (m % p), |g k| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ Finset.range p, |g k| := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro k hk
        simp only [Finset.mem_range] at hk ⊢
        exact lt_trans hk (Nat.mod_lt m hp)
      · intro k _ _
        positivity

/-- **Cycle decomposition of a periodic orbit.**  If `f^[i] s = f^[j] s`
with `i < j`, then the Cesàro averages of `w` along the orbit of `f` from `s`
tend to the average weight over the cycle of length `j - i`. -/
theorem tendsto_cesaro_iter_of_repeat {f : S → S} {w : S → ℝ} {s : S} {i j : ℕ}
    (hij : i < j) (heq : f^[i] s = f^[j] s) :
    Tendsto
      (fun n : ℕ => (∑ k ∈ Finset.range n, w (f^[k] s)) / (n : ℝ))
      Filter.atTop
      (𝓝 (cycleWeight f w s i j / ((j - i : ℕ) : ℝ))) := by
  let p := j - i
  have hp : 0 < p := Nat.sub_pos_of_lt hij
  have hpR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  have hpne : (p : ℝ) ≠ 0 := ne_of_gt hpR
  let W := cycleWeight f w s i j
  let pre := iterCum f w s i
  let g : ℕ → ℝ := fun k => w (f^[i + k] s)
  let B := ∑ k ∈ Finset.range p, |g k|
  have hB : 0 ≤ B := by dsimp [B]; positivity
  let R : ℕ → ℝ := fun m => ∑ k ∈ Finset.range (m % p), g k
  have hR : ∀ m, |R m| ≤ B := by
    intro m
    dsimp [R, B, g]
    exact abs_sum_range_mod_le hp m
  -- The error term `pre - (m % p) * (W / p) + R m`.
  let err : ℕ → ℝ := fun m =>
    pre - ((m % p : ℕ) : ℝ) * (W / p) + R m
  let C := |pre| + (p : ℝ) * |W / p| + B
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hErr : ∀ m, |err m| ≤ C := by
    intro m
    have hmod : (((m % p : ℕ) : ℝ)) < (p : ℝ) := by
      exact_mod_cast Nat.mod_lt m hp
    have hmod0 : 0 ≤ ((m % p : ℕ) : ℝ) := Nat.cast_nonneg _
    have hmul : |((m % p : ℕ) : ℝ) * (W / p)| ≤ (p : ℝ) * |W / p| := by
      rw [abs_mul, abs_of_nonneg hmod0]
      exact mul_le_mul_of_nonneg_right hmod.le (abs_nonneg _)
    have htri : |err m| ≤
        |pre| + |((m % p : ℕ) : ℝ) * (W / p)| + |R m| := by
      dsimp [err]
      have h1 : |pre - ((m % p : ℕ) : ℝ) * (W / p) + R m| ≤
          |pre - ((m % p : ℕ) : ℝ) * (W / p)| + |R m| := abs_add_le _ _
      have h2 : |pre - ((m % p : ℕ) : ℝ) * (W / p)| ≤
          |pre| + |((m % p : ℕ) : ℝ) * (W / p)| := by
        simpa only [sub_eq_add_neg, abs_neg] using abs_add_le pre (-(((m % p : ℕ) : ℝ) * (W / p)))
      linarith
    have hRle := hR m
    dsimp [C]
    linarith
  have hiter : ∀ m,
      ∑ k ∈ Finset.range (i + m), w (f^[k] s) =
        pre + ((m / p : ℕ) : ℝ) * W + R m := by
    intro m
    have h := iterCum_decomp_of_repeat (f := f) (w := w) (s := s)
      (i := i) (j := j) hij heq m
    simpa [pre, W, R, g, iterCum, p] using h
  have hmoddiv : ∀ m,
      ((m / p : ℕ) : ℝ) =
        ((m : ℝ) - ((m % p : ℕ) : ℝ)) / (p : ℝ) := by
    intro m
    have hdm : (m / p) * p + m % p = m := by
      rw [Nat.mul_comm]
      exact Nat.div_add_mod m p
    have hcast : ((m / p : ℕ) : ℝ) * (p : ℝ) + ((m % p : ℕ) : ℝ) = (m : ℝ) := by
      exact_mod_cast hdm
    rw [eq_div_iff hpne]
    linarith
  let a : ℕ → ℝ := fun n =>
    (∑ k ∈ Finset.range n, w (f^[k] s)) / (n : ℝ)
  have hmain : ∀ m : ℕ, 0 < m →
      a (i + m) =
        ((m : ℝ) / ((m : ℝ) + (i : ℝ))) * (W / (p : ℝ)) +
          err m / ((m : ℝ) + (i : ℝ)) := by
    intro m hm
    have hD : 0 < (m : ℝ) + (i : ℝ) := by positivity
    have hDne : ((m : ℝ) + (i : ℝ)) ≠ 0 := ne_of_gt hD
    have hcastden : (((i + m : ℕ) : ℝ)) = (m : ℝ) + (i : ℝ) := by
      push_cast
      ring
    dsimp [a]
    rw [hiter m, hcastden, hmoddiv m]
    dsimp [err]
    field_simp [hDne]
    ring
  have hdiv : Tendsto (fun m : ℕ => (m : ℝ) / ((m : ℝ) + (i : ℝ)))
      Filter.atTop (𝓝 1) := by
    have h := tendsto_natCast_div_add_atTop (𝕜 := ℝ) (i : ℝ)
    simpa [Nat.cast_add, add_comm, add_left_comm, add_assoc] using h
  have hfirst : Tendsto
      (fun m : ℕ => ((m : ℝ) / ((m : ℝ) + (i : ℝ))) * (W / (p : ℝ)))
      Filter.atTop (𝓝 (1 * (W / (p : ℝ)))) :=
    hdiv.mul_const (W / (p : ℝ))
  have hden_atTop : Tendsto (fun m : ℕ => (m : ℝ) + (i : ℝ))
      Filter.atTop Filter.atTop := by
    exact (tendsto_atTop_add_const_right atTop (i : ℝ) tendsto_id).comp
      tendsto_natCast_atTop_atTop
  have herrT : Tendsto (fun m : ℕ => err m / ((m : ℝ) + (i : ℝ)))
      Filter.atTop (𝓝 0) := by
    refine tendsto_bdd_div_atTop_nhds_zero (f := err)
      (g := fun m : ℕ => (m : ℝ) + (i : ℝ)) (b := -C) (B := C) ?_ ?_ hden_atTop
    · exact Filter.Eventually.of_forall fun m => (abs_le.mp (hErr m)).1
    · exact Filter.Eventually.of_forall fun m => (abs_le.mp (hErr m)).2
  have hshift : Tendsto (fun m : ℕ => a (i + m))
      Filter.atTop (𝓝 (W / (p : ℝ))) := by
    have hsum := hfirst.add herrT
    have hlim : (1 * (W / (p : ℝ)) + (0 : ℝ)) = W / (p : ℝ) := by ring
    have hsum' : Tendsto
        (fun m : ℕ => ((m : ℝ) / ((m : ℝ) + (i : ℝ))) * (W / (p : ℝ)) +
          err m / ((m : ℝ) + (i : ℝ)))
        Filter.atTop (𝓝 (W / (p : ℝ))) := by
      simpa [hlim] using hsum
    refine hsum'.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with m hm
    exact (hmain m (by omega)).symm
  have hshift_comm : Tendsto (fun m : ℕ => a (m + i))
      Filter.atTop (𝓝 (W / (p : ℝ))) := by
    simpa [Nat.add_comm] using hshift
  have hgoal := (tendsto_add_atTop_iff_nat (f := a)
    (l := 𝓝 (W / (p : ℝ))) i).1 hshift_comm
  simpa [a, p, W] using hgoal
end Periodic


/-! ## Cesàro limits of memoryless policies -/

section Policies

variable {S A : Type*} [Fintype S] [Fintype A]

/-- The finite set of memoryless policies of an arena. -/
noncomputable def policies (G : Arena S A) : Finset (S → A) := by
  classical
  exact Finset.univ.filter (fun σ => IsPolicy G σ)

theorem mem_policies {G : Arena S A} {σ : S → A} :
    σ ∈ policies G ↔ IsPolicy G σ := by
  classical
  simp [policies]

theorem policies_nonempty (G : Arena S A) : (policies G).Nonempty := by
  classical
  let σ0 : S → A := fun s => Classical.choose (G.exists_valid s)
  have hσ0 : IsPolicy G σ0 := fun s => Classical.choose_spec (G.exists_valid s)
  exact ⟨σ0, mem_policies.mpr hσ0⟩

/-- If the policy orbit repeats, its Cesàro averages converge to the mean
reward on the repeated cycle. -/
theorem tendsto_cesaro_policy_of_repeat (G : Arena S A) (σ : S → A) (s0 : S)
    {i j : ℕ} (hij : i < j)
    (heq : (policyNext G σ)^[i] s0 = (policyNext G σ)^[j] s0) :
    Tendsto (fun n => cesaro G σ s0 n) Filter.atTop
      (𝓝 (cycleWeight (policyNext G σ) (policyReward G σ) s0 i j /
        ((j - i : ℕ) : ℝ))) := by
  have h := tendsto_cesaro_iter_of_repeat (f := policyNext G σ)
    (w := policyReward G σ) (s := s0) hij heq
  have hcum : (fun n => cesaro G σ s0 n) =
      fun n : ℕ =>
        (∑ k ∈ Finset.range n, policyReward G σ ((policyNext G σ)^[k] s0)) /
          (n : ℝ) := by
    funext n
    simp [cesaro, cumulative, rewardAt, policyReward, play]
  simpa [hcum] using h

theorem liminf_cesaro_policy_of_repeat (G : Arena S A) (σ : S → A) (s0 : S)
    {i j : ℕ} (hij : i < j)
    (heq : (policyNext G σ)^[i] s0 = (policyNext G σ)^[j] s0) :
    liminfCesaro G σ s0 =
      cycleWeight (policyNext G σ) (policyReward G σ) s0 i j /
        ((j - i : ℕ) : ℝ) := by
  have h := tendsto_cesaro_policy_of_repeat G σ s0 hij heq
  simpa [liminfCesaro] using h.liminf_eq

theorem limsup_cesaro_policy_of_repeat (G : Arena S A) (σ : S → A) (s0 : S)
    {i j : ℕ} (hij : i < j)
    (heq : (policyNext G σ)^[i] s0 = (policyNext G σ)^[j] s0) :
    limsupCesaro G σ s0 =
      cycleWeight (policyNext G σ) (policyReward G σ) s0 i j /
        ((j - i : ℕ) : ℝ) := by
  have h := tendsto_cesaro_policy_of_repeat G σ s0 hij heq
  simpa [limsupCesaro] using h.limsup_eq

/-- The long-run Cesàro average of a memoryless policy exists and its liminf
and limsup coincide. -/
theorem liminf_eq_limsup_cesaro (G : Arena S A) (σ : S → A) (hσ : IsPolicy G σ)
    (s0 : S) : liminfCesaro G σ s0 = limsupCesaro G σ s0 := by
  obtain ⟨i, j, hij, heq⟩ := exists_iterate_repeat (policyNext G σ) s0
  rw [liminf_cesaro_policy_of_repeat G σ s0 hij heq,
    limsup_cesaro_policy_of_repeat G σ s0 hij heq]

/-- The cycle mean is independent of the chosen repeated-state pair. -/
theorem cycleMean_eq_of_two_repeats (G : Arena S A) (σ : S → A) (s0 : S)
    {i j i' j' : ℕ} (hij : i < j) (hij' : i' < j')
    (heq : (policyNext G σ)^[i] s0 = (policyNext G σ)^[j] s0)
    (heq' : (policyNext G σ)^[i'] s0 = (policyNext G σ)^[j'] s0) :
    cycleWeight (policyNext G σ) (policyReward G σ) s0 i j /
        ((j - i : ℕ) : ℝ) =
      cycleWeight (policyNext G σ) (policyReward G σ) s0 i' j' /
        ((j' - i' : ℕ) : ℝ) := by
  have h1 := tendsto_cesaro_policy_of_repeat G σ s0 hij heq
  have h2 := tendsto_cesaro_policy_of_repeat G σ s0 hij' heq'
  exact tendsto_nhds_unique h1 h2

/-- The maximum long-run Cesàro average reachable from `s0` by a memoryless
policy.  It is defined as the maximum over the finite set of policies of their
limsup Cesàro averages; the theorems below show this is attained as an actual
limit and equals the maximum mean of a reachable policy cycle. -/
noncomputable def maxReachableCycleMean (G : Arena S A) (s0 : S) : ℝ :=
  (policies G).sup' (policies_nonempty G) (fun σ => limsupCesaro G σ s0)

theorem limsup_cesaro_le_maxReachableCycleMean (G : Arena S A) (σ : S → A)
    (hσ : IsPolicy G σ) (s0 : S) :
    limsupCesaro G σ s0 ≤ maxReachableCycleMean G s0 := by
  classical
  exact Finset.le_sup' (s := policies G)
    (f := fun σ => limsupCesaro G σ s0) (mem_policies.mpr hσ)

theorem exists_policy_limsup_eq_maxReachableCycleMean (G : Arena S A) (s0 : S) :
    ∃ σ : S → A, IsPolicy G σ ∧
      limsupCesaro G σ s0 = maxReachableCycleMean G s0 := by
  classical
  obtain ⟨σ, hσmem, hσeq⟩ :=
    Finset.exists_mem_eq_sup' (s := policies G) (H := policies_nonempty G)
      (f := fun σ => limsupCesaro G σ s0)
  exact ⟨σ, mem_policies.mp hσmem, hσeq.symm⟩

/-- A cycle mean realized by any policy and repeat is bounded by the maximum
reachable cycle mean. -/
theorem cycleMean_le_maxReachableCycleMean (G : Arena S A) (σ : S → A)
    (hσ : IsPolicy G σ) (s0 : S) {i j : ℕ} (hij : i < j)
    (heq : (policyNext G σ)^[i] s0 = (policyNext G σ)^[j] s0) :
    cycleWeight (policyNext G σ) (policyReward G σ) s0 i j /
        ((j - i : ℕ) : ℝ) ≤ maxReachableCycleMean G s0 := by
  have h := tendsto_cesaro_policy_of_repeat G σ s0 hij heq
  have hlimsup : limsupCesaro G σ s0 =
      cycleWeight (policyNext G σ) (policyReward G σ) s0 i j /
        ((j - i : ℕ) : ℝ) := by
    simpa [limsupCesaro] using h.limsup_eq
  rw [← hlimsup]
  exact limsup_cesaro_le_maxReachableCycleMean G σ hσ s0

/-- **Attainment of the maximum reachable cycle mean.**  Some memoryless
policy has Cesàro averages converging to `maxReachableCycleMean G s0`. -/
theorem exists_policy_tendsto_cesaro_eq_maxReachableCycleMean
    (G : Arena S A) (s0 : S) :
    ∃ σ : S → A, IsPolicy G σ ∧
      Tendsto (fun n => cesaro G σ s0 n) Filter.atTop
        (𝓝 (maxReachableCycleMean G s0)) := by
  obtain ⟨σ, hσ, hsup⟩ := exists_policy_limsup_eq_maxReachableCycleMean G s0
  obtain ⟨i, j, hij, heq⟩ := exists_iterate_repeat (policyNext G σ) s0
  have ht := tendsto_cesaro_policy_of_repeat G σ s0 hij heq
  have hlimsup : limsupCesaro G σ s0 =
      cycleWeight (policyNext G σ) (policyReward G σ) s0 i j /
        ((j - i : ℕ) : ℝ) := by
    simpa [limsupCesaro] using ht.limsup_eq
  have hcm : cycleWeight (policyNext G σ) (policyReward G σ) s0 i j /
      ((j - i : ℕ) : ℝ) = maxReachableCycleMean G s0 := by
    rw [← hlimsup, hsup]
  exact ⟨σ, hσ, by simpa [hcm] using ht⟩

/-- `maxReachableCycleMean` is exactly the maximum mean of a repeated-state
cycle of a memoryless policy from `s0`. -/
theorem maxReachableCycleMean_eq_cycleWeight_over (G : Arena S A) (s0 : S) :
    ∃ σ : S → A, IsPolicy G σ ∧ ∃ i j : ℕ, i < j ∧
      (policyNext G σ)^[i] s0 = (policyNext G σ)^[j] s0 ∧
      maxReachableCycleMean G s0 =
        cycleWeight (policyNext G σ) (policyReward G σ) s0 i j /
          ((j - i : ℕ) : ℝ) := by
  obtain ⟨σ, hσ, hsup⟩ := exists_policy_limsup_eq_maxReachableCycleMean G s0
  obtain ⟨i, j, hij, heq⟩ := exists_iterate_repeat (policyNext G σ) s0
  have hlimsup : limsupCesaro G σ s0 =
      cycleWeight (policyNext G σ) (policyReward G σ) s0 i j /
        ((j - i : ℕ) : ℝ) := by
    have ht := tendsto_cesaro_policy_of_repeat G σ s0 hij heq
    simpa [limsupCesaro] using ht.limsup_eq
  refine ⟨σ, hσ, i, j, hij, heq, ?_⟩
  rw [← hlimsup, hsup]

/-- Every memoryless policy has liminf and limsup at most the maximum reachable
cycle mean, and its Cesàro averages converge to that common limit. -/
theorem liminf_cesaro_le_maxReachableCycleMean (G : Arena S A) (σ : S → A)
    (hσ : IsPolicy G σ) (s0 : S) :
    liminfCesaro G σ s0 ≤ maxReachableCycleMean G s0 := by
  rw [liminf_eq_limsup_cesaro G σ hσ s0]
  exact limsup_cesaro_le_maxReachableCycleMean G σ hσ s0

/-- Threshold form: from `s0` a memoryless policy achieves liminf at least `μ`
iff some reachable policy cycle has mean at least `μ`. -/
theorem exists_policy_liminf_ge_iff (G : Arena S A) (s0 : S) (μ : ℝ) :
    (∃ σ : S → A, IsPolicy G σ ∧ μ ≤ liminfCesaro G σ s0) ↔
      ∃ σ : S → A, IsPolicy G σ ∧ ∃ i j : ℕ, i < j ∧
        (policyNext G σ)^[i] s0 = (policyNext G σ)^[j] s0 ∧
        μ ≤ cycleWeight (policyNext G σ) (policyReward G σ) s0 i j /
          ((j - i : ℕ) : ℝ) := by
  constructor
  · rintro ⟨σ, hσ, hμ⟩
    obtain ⟨i, j, hij, heq⟩ := exists_iterate_repeat (policyNext G σ) s0
    refine ⟨σ, hσ, i, j, hij, heq, ?_⟩
    rwa [liminf_cesaro_policy_of_repeat G σ s0 hij heq] at hμ
  · rintro ⟨σ, hσ, i, j, hij, heq, hμ⟩
    refine ⟨σ, hσ, ?_⟩
    rw [liminf_cesaro_policy_of_repeat G σ s0 hij heq]
    exact hμ

end Policies

end SafeAgents.Others.OnePlayerMeanPayoff
