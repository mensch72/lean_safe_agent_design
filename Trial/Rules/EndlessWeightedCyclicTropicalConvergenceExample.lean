import Trial.Rules.EndlessWeightedCyclicEntropicTropical
import Mathlib

/-!
# Zero-temperature convergence for weighted cyclic Bellman fixed points

The one-step entropic/tropical comparison is amplified by the discount factor.
Combining it with contraction gives an explicit fixed-point error bound, and
hence convergence as the inverse temperature tends to infinity.
-/

namespace SafeAgents.OpenHier.TropicalConvergence.M8

open Filter Topology Function
open SafeAgents.OpenHier.WeightedCyclicCoupling
open SafeAgents.OpenHier.EntropicTropicalM8
open scoped BigOperators Matrix Matrix.Norms.Operator

noncomputable section

variable {n : ℕ}

/-- The two discounted Bellman operators are close uniformly in the value. -/
theorem dist_softBellman_tropicalBellman_le [NeZero n] {β ρ p : ℝ}
    (hβ : 0 < β) (hρ : 0 ≤ ρ) {a b : Fin n → ℝ}
    (ha0 : ∀ i, 0 ≤ a i) (haρ : ∀ i, a i ≤ ρ)
    {P : Fin n → Fin n → ℝ} (hP : WeightedStochastic P)
    (hp : 0 < p) (hpP : ∀ i j, p ≤ P i j) (w : Fin n → ℝ) :
    dist (softBellman β a b P w) (tropicalBellman a b w) ≤
      ρ * (|Real.log p| / β) := by
  have hPpos : ∀ i j, 0 < P i j := fun i j => hp.trans_le (hpP i j)
  have hc : 0 ≤ |Real.log p| / β := div_nonneg (abs_nonneg _) hβ.le
  apply (dist_pi_le_iff (mul_nonneg hρ hc)).2
  intro i
  change dist (b i + a i * softSuccessor β P w i)
    (b i + a i * tropicalSuccessor w) ≤ ρ * (|Real.log p| / β)
  rw [Real.dist_eq]
  rw [show b i + a i * softSuccessor β P w i -
      (b i + a i * tropicalSuccessor w) =
      a i * (softSuccessor β P w i - tropicalSuccessor w) by ring,
    abs_mul, abs_of_nonneg (ha0 i)]
  calc
    a i * |softSuccessor β P w i - tropicalSuccessor w| ≤
        a i * (|Real.log p| / β) := by
      apply mul_le_mul_of_nonneg_left _ (ha0 i)
      simpa only [Real.dist_eq] using
        (dist_softSuccessor_tropical_le hβ hp hP hpP w i)
    _ ≤ ρ * (|Real.log p| / β) :=
      mul_le_mul_of_nonneg_right (haρ i) hc

/-- An explicit zero-temperature error bound between fixed points. -/
theorem dist_soft_fixed_tropical_fixed_le [NeZero n] {β ρ p : ℝ}
    (hβ : 0 < β) (hρ : 0 ≤ ρ) (hρ1 : ρ < 1) {a b : Fin n → ℝ}
    (ha0 : ∀ i, 0 ≤ a i) (haρ : ∀ i, a i ≤ ρ)
    {P : Fin n → Fin n → ℝ} (hP : WeightedStochastic P)
    (hp : 0 < p) (hpP : ∀ i j, p ≤ P i j)
    {w v : Fin n → ℝ} (hw : IsFixedPt (softBellman β a b P) w)
    (hv : IsFixedPt (tropicalBellman a b) v) :
    dist w v ≤ (ρ * |Real.log p| / (1 - ρ)) / β := by
  have hPpos : ∀ i j, 0 < P i j := fun i j => hp.trans_le (hpP i j)
  have hcontract : dist (softBellman β a b P w) (softBellman β a b P v) ≤
      ρ * dist w v := by
    apply bellman_dist_le hρ ha0 haρ
    intro i x y
    exact softSuccessor_dist_le hβ hP.1 hPpos x y i
  have hmain : dist w v ≤ ρ * dist w v + ρ * (|Real.log p| / β) := by
    calc
      dist w v = dist (softBellman β a b P w) (tropicalBellman a b v) := by
        rw [hw, hv]
      _ ≤ dist (softBellman β a b P w) (softBellman β a b P v) +
          dist (softBellman β a b P v) (tropicalBellman a b v) :=
        dist_triangle _ _ _
      _ ≤ ρ * dist w v + ρ * (|Real.log p| / β) :=
        add_le_add hcontract
          (dist_softBellman_tropicalBellman_le hβ hρ ha0 haρ hP hp hpP v)
  have hcore : (1 - ρ) * dist w v ≤ ρ * (|Real.log p| / β) := by
    nlinarith
  have hden : 0 < 1 - ρ := sub_pos.mpr hρ1
  apply (le_div_iff₀ hβ).2
  apply (le_div_iff₀ hden).2
  have hmul := mul_le_mul_of_nonneg_right hcore hβ.le
  calc
    dist w v * β * (1 - ρ) = ((1 - ρ) * dist w v) * β := by ring
    _ ≤ (ρ * (|Real.log p| / β)) * β := hmul
    _ = ρ * |Real.log p| := by field_simp [hβ.ne']

/-- Every selection of soft fixed points converges to the tropical fixed point. -/
theorem tendsto_soft_fixedPoints [NeZero n] {ρ p : ℝ}
    (hρ : 0 ≤ ρ) (hρ1 : ρ < 1) {a b : Fin n → ℝ}
    (ha0 : ∀ i, 0 ≤ a i) (haρ : ∀ i, a i ≤ ρ)
    {P : Fin n → Fin n → ℝ} (hP : WeightedStochastic P)
    (hp : 0 < p) (hpP : ∀ i j, p ≤ P i j)
    (w : ℝ → Fin n → ℝ)
    (hw : ∀ β, 0 < β → IsFixedPt (softBellman β a b P) (w β))
    {v : Fin n → ℝ} (hv : IsFixedPt (tropicalBellman a b) v) :
    Tendsto w atTop (𝓝 v) := by
  let C := ρ * |Real.log p| / (1 - ρ)
  have hCdiv : Tendsto (fun β : ℝ => C / β) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero] using
      (tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul C
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun β => dist_nonneg) ?_ hCdiv
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with β hβ
  simpa only [C] using
    (dist_soft_fixed_tropical_fixed_le hβ hρ hρ1 ha0 haρ hP hp hpP
      (hw β hβ) hv)

/-- Equal successor weights on an `n`-room cycle. -/
noncomputable def uniformWeights (n : ℕ) : Fin n → Fin n → ℝ :=
  fun _ _ => (n : ℝ)⁻¹

theorem uniformWeights_pos [NeZero n] (i j : Fin n) : 0 < uniformWeights n i j := by
  have hn : 0 < (n : ℝ) := by
    exact_mod_cast (Nat.pos_of_ne_zero (NeZero.ne n))
  exact inv_pos.mpr hn

theorem uniformWeightedStochastic [NeZero n] : WeightedStochastic (uniformWeights n) := by
  have hn : 0 < (n : ℝ) := by
    exact_mod_cast (Nat.pos_of_ne_zero (NeZero.ne n))
  constructor
  · intro i j
    exact (uniformWeights_pos i j).le
  · intro i
    simp [uniformWeights, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hn.ne']

/-- For uniform rows the general bound is the advertised `O(log n / β)` rate. -/
theorem dist_soft_fixed_tropical_fixed_uniform_le [NeZero n] {β ρ : ℝ}
    (hβ : 0 < β) (hρ : 0 ≤ ρ) (hρ1 : ρ < 1) {a b : Fin n → ℝ}
    (ha0 : ∀ i, 0 ≤ a i) (haρ : ∀ i, a i ≤ ρ)
    {w v : Fin n → ℝ} (hw : IsFixedPt (softBellman β a b (uniformWeights n)) w)
    (hv : IsFixedPt (tropicalBellman a b) v) :
    dist w v ≤ (ρ * Real.log n / (1 - ρ)) / β := by
  have hn : 1 ≤ (n : ℝ) := by
    exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (NeZero.ne n))
  have hlog : |Real.log (n : ℝ)⁻¹| = Real.log n := by
    rw [Real.log_inv, abs_neg, abs_of_nonneg (Real.log_nonneg hn)]
  simpa only [hlog] using
    (dist_soft_fixed_tropical_fixed_le (P := uniformWeights n) (p := (n : ℝ)⁻¹)
      hβ hρ hρ1 ha0 haρ uniformWeightedStochastic (uniformWeights_pos (i := 0) (j := 0))
      (fun i j => le_rfl) hw hv)

/-- The maximum of an ordered pair is its second entry. -/
theorem tropicalSuccessor_pair {x y : ℝ} (hxy : x ≤ y) :
    tropicalSuccessor ![x, y] = y := by
  apply le_antisymm
  · apply tropicalSuccessor_le
    intro j
    fin_cases j
    · simpa using hxy
    · simp
  · simpa using (le_tropicalSuccessor ![x, y] (1 : Fin 2))

/-! ### A fully explicit two-room example at `β = 1` -/

noncomputable def twoRoomP : Fin 2 → Fin 2 → ℝ := uniformWeights 2

noncomputable def twoRoomA : Fin 2 → ℝ := fun _ => 1 / 2

noncomputable def twoRoomW : Fin 2 → ℝ := ![0, Real.log 2]

noncomputable def twoRoomB : Fin 2 → ℝ :=
  ![-Real.log (3 / 2) / 2, Real.log 2 - Real.log (3 / 2) / 2]

noncomputable def twoRoomV : Fin 2 → ℝ :=
  ![Real.log 2 - Real.log (3 / 2), 2 * Real.log 2 - Real.log (3 / 2)]

theorem twoRoom_softSuccessor (i : Fin 2) :
    softSuccessor 1 twoRoomP twoRoomW i = Real.log (3 / 2) := by
  have h2 : Real.exp (Real.log 2) = 2 := Real.exp_log (by norm_num)
  fin_cases i <;>
    norm_num [softSuccessor, twoRoomP, uniformWeights, twoRoomW,
      Fin.sum_univ_two, h2]

theorem twoRoom_soft_isFixedPt :
    IsFixedPt (softBellman 1 twoRoomA twoRoomB twoRoomP) twoRoomW := by
  funext i
  change twoRoomB i + twoRoomA i * softSuccessor 1 twoRoomP twoRoomW i = twoRoomW i
  rw [twoRoom_softSuccessor]
  fin_cases i <;> norm_num [twoRoomA, twoRoomB, twoRoomW] <;> ring

theorem twoRoom_tropicalSuccessor :
    tropicalSuccessor twoRoomV = 2 * Real.log 2 - Real.log (3 / 2) := by
  have hlog : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  unfold twoRoomV
  apply tropicalSuccessor_pair
  linarith

theorem twoRoom_tropical_isFixedPt :
    IsFixedPt (tropicalBellman twoRoomA twoRoomB) twoRoomV := by
  funext i
  change twoRoomB i + twoRoomA i * tropicalSuccessor twoRoomV = twoRoomV i
  rw [twoRoom_tropicalSuccessor]
  fin_cases i <;> norm_num [twoRoomA, twoRoomB, twoRoomV] <;> ring

/-- The exact sup-distance in the finite example is `log 2 - log (3/2)`. -/
theorem twoRoom_dist :
    dist twoRoomW twoRoomV = Real.log 2 - Real.log (3 / 2) := by
  have hstrict : Real.log (3 / 2) < Real.log 2 :=
    Real.log_lt_log (by norm_num) (by norm_num)
  have hnonneg : 0 ≤ Real.log 2 - Real.log (3 / 2) := by linarith
  apply le_antisymm
  · apply (dist_pi_le_iff hnonneg).2
    intro i
    fin_cases i
    · change dist 0 (Real.log 2 - Real.log (3 / 2)) ≤
        Real.log 2 - Real.log (3 / 2)
      rw [Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg hnonneg]
    · change dist (Real.log 2) (2 * Real.log 2 - Real.log (3 / 2)) ≤
        Real.log 2 - Real.log (3 / 2)
      rw [Real.dist_eq, abs_of_nonpos (show Real.log 2 -
        (2 * Real.log 2 - Real.log (3 / 2)) ≤ 0 by linarith)]
      linarith
  · have h := dist_le_pi_dist twoRoomW twoRoomV 0
    change dist 0 (Real.log 2 - Real.log (3 / 2)) ≤ dist twoRoomW twoRoomV at h
    rwa [Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg hnonneg] at h

theorem twoRoom_error_pos : 0 < dist twoRoomW twoRoomV := by
  rw [twoRoom_dist]
  have hstrict : Real.log (3 / 2) < Real.log 2 :=
    Real.log_lt_log (by norm_num) (by norm_num)
  linarith

/-- At `β = 1` and `ρ = 1/2`, the general bound is exactly `dist ≤ log 2`. -/
theorem twoRoom_error_bound : dist twoRoomW twoRoomV ≤ Real.log 2 := by
  have h := dist_soft_fixed_tropical_fixed_uniform_le
    (β := 1) (ρ := 1 / 2) (a := twoRoomA) (b := twoRoomB)
    (by norm_num) (by norm_num) (by norm_num)
    (fun i => by norm_num [twoRoomA]) (fun i => by norm_num [twoRoomA])
    twoRoom_soft_isFixedPt twoRoom_tropical_isFixedPt
  norm_num at h
  exact h

end

end SafeAgents.OpenHier.TropicalConvergence.M8
