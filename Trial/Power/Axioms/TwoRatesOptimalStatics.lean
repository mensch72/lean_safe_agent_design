import Trial.Power.Axioms.TwoRatesDateStatics

/-!
# Comparative statics of the optimal two-rates round value

The feasible set does not depend on the discount.  Increasing the discount therefore
increases every plan's loss, strictly when there are at least two rounds.  For the
horizon, setting the terminal count of a longer plan to zero at an earlier date gives
a feasible shorter plan with strictly smaller loss.  Both arguments compare a
least-loss plan with an arbitrary feasible plan, so no choice of canonical optimiser
is needed.
-/

namespace SafeAgents.TwoRates

open Finset

/-- Truncate a profile at date `K` by setting its count at that date to zero.
Only coordinates through `K` enter the resulting `K`-round plan. -/
noncomputable def roundTruncate (K : ℕ) (V : ℕ → ℝ) : ℕ → ℝ :=
  Function.update V K 0

@[simp] theorem roundTruncate_apply_same (K : ℕ) (V : ℕ → ℝ) :
    roundTruncate K V K = 0 := by
  simp [roundTruncate]

@[simp] theorem roundTruncate_apply_of_ne {K t : ℕ} (h : t ≠ K) (V : ℕ → ℝ) :
    roundTruncate K V t = V t := by
  simp [roundTruncate, h]

theorem roundTruncate_apply_of_lt {K t : ℕ} (h : t < K) (V : ℕ → ℝ) :
    roundTruncate K V t = V t :=
  roundTruncate_apply_of_ne (Nat.ne_of_lt h) V

/-- Truncating a feasible longer plan does not increase total use.  The hypothesis
`a ≤ 1` is exactly what makes the removed internal counts contribute nonnegative
amounts to the original total-use formula. -/
theorem roundTotalUse_roundTruncate_le {K L : ℕ} {a R : ℝ} {V : ℕ → ℝ}
    (ha : a ≤ 1) (hK : 0 < K) (hKL : K < L) (hV : RoundPlan L a R V) :
    roundTotalUse a K (roundTruncate K V) ≤ roundTotalUse a L V := by
  rw [roundTotalUse_eq (V := roundTruncate K V) (roundTruncate_apply_same K V),
    roundTotalUse_eq (V := V) hV.1]
  rw [roundTruncate_apply_of_ne (by omega : 0 ≠ K)]
  have hsumEq : (∑ t ∈ range (K - 1), roundTruncate K V (t + 1)) =
      ∑ t ∈ range (K - 1), V (t + 1) := by
    apply Finset.sum_congr rfl
    intro t ht
    apply roundTruncate_apply_of_ne
    have ht' := Finset.mem_range.mp ht
    omega
  rw [hsumEq]
  have hsumLe : (∑ t ∈ range (K - 1), V (t + 1)) ≤
      ∑ t ∈ range (L - 1), V (t + 1) := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_subset_range.mpr (by omega))
    intro t ht _
    have ht' := Finset.mem_range.mp ht
    exact (hV.2.1 (t + 1) (by omega)).le
  exact add_le_add (le_refl _)
    (mul_le_mul_of_nonneg_left hsumLe (sub_nonneg.mpr ha))

/-- A longer feasible plan truncates to a feasible plan at every earlier positive
horizon. -/
theorem roundPlan_roundTruncate {K L : ℕ} {a R : ℝ} {V : ℕ → ℝ}
    (ha : a ≤ 1) (hK : 0 < K) (hKL : K < L) (hV : RoundPlan L a R V) :
    RoundPlan K a R (roundTruncate K V) := by
  refine ⟨roundTruncate_apply_same K V, ?_, ?_, ?_⟩
  · intro t ht
    rw [roundTruncate_apply_of_lt ht]
    exact hV.2.1 t (by omega)
  · intro t ht
    by_cases htk : t + 1 = K
    · rw [roundTruncate_apply_of_lt ht, htk, roundTruncate_apply_same, mul_zero]
      exact (hV.2.1 t (by omega)).le
    · rw [roundTruncate_apply_of_lt ht, roundTruncate_apply_of_ne htk]
      exact hV.2.2.1 t (by omega)
  · exact (roundTotalUse_roundTruncate_le ha hK hKL hV).trans hV.2.2.2

/-- Truncation leaves every loss term in the shorter prefix unchanged. -/
theorem roundLoss_roundTruncate (g θ : ℝ) (K : ℕ) (V : ℕ → ℝ) :
    roundLoss g θ K (roundTruncate K V) = roundLoss g θ K V := by
  unfold roundLoss
  apply Finset.sum_congr rfl
  intro t ht
  rw [roundTruncate_apply_of_lt (Finset.mem_range.mp ht)]

/-- The optimal loss strictly increases with the horizon.  Here `V` is least-loss
at the shorter horizon `K`, while `W` is an arbitrary feasible plan at the longer
horizon `L`; in particular `W` need not be optimal. -/
theorem roundLeastLoss_loss_lt_of_horizon_lt {K L : ℕ} {a R g θ : ℝ} {V W : ℕ → ℝ}
    (ha : a ≤ 1) (hK : 0 < K) (hKL : K < L) (hg : 0 < g)
    (hVleast : ∀ U : ℕ → ℝ, RoundPlan K a R U →
      roundLoss g θ K V ≤ roundLoss g θ K U)
    (hW : RoundPlan L a R W) :
    roundLoss g θ K V < roundLoss g θ L W := by
  calc
    roundLoss g θ K V ≤ roundLoss g θ K (roundTruncate K W) :=
      hVleast _ (roundPlan_roundTruncate ha hK hKL hW)
    _ = roundLoss g θ K W := roundLoss_roundTruncate g θ K W
    _ < roundLoss g θ L W :=
      roundLoss_strictMono_prefix hg hW.2.1 hKL (by omega)

/-- The optimal long-term power strictly decreases with the horizon. -/
theorem roundLeastLoss_roundL_lt_of_horizon_lt {K L : ℕ} {a R g θ : ℝ} {V W : ℕ → ℝ}
    (ha : a ≤ 1) (hK : 0 < K) (hKL : K < L) (hg : 0 < g)
    (hV : RoundPlan K a R V)
    (hVleast : ∀ U : ℕ → ℝ, RoundPlan K a R U →
      roundLoss g θ K V ≤ roundLoss g θ K U)
    (hW : RoundPlan L a R W) :
    roundL g θ L W < roundL g θ K V := by
  have hlt := roundLeastLoss_loss_lt_of_horizon_lt ha hK hKL hg hVleast hW
  have hpos : 0 < roundLoss g θ K V := roundLoss_pos hg hK hV.2.1
  simp only [roundL, neg_lt_neg_iff]
  exact Real.logb_lt_logb (by norm_num) hpos hlt

/-- Every plan's loss is weakly monotone in the discount. -/
theorem roundLoss_le_of_discount_le {K : ℕ} {g h θ : ℝ} {V : ℕ → ℝ}
    (hg : 0 ≤ g) (hgh : g ≤ h) (hV : ∀ t < K, 0 < V t) :
    roundLoss g θ K V ≤ roundLoss h θ K V := by
  unfold roundLoss
  refine Finset.sum_le_sum fun t ht => ?_
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hg hgh t)
    (Real.rpow_pos_of_pos (hV t (Finset.mem_range.mp ht)) _).le

/-- Every plan's loss strictly increases with the discount when the horizon has
at least two rounds: date one then has a strictly larger discount weight. -/
theorem roundLoss_lt_of_discount_lt {K : ℕ} {g h θ : ℝ} {V : ℕ → ℝ}
    (hg : 0 < g) (hgh : g < h) (hK : 1 < K) (hV : ∀ t < K, 0 < V t) :
    roundLoss g θ K V < roundLoss h θ K V := by
  unfold roundLoss
  refine Finset.sum_lt_sum (fun t ht => ?_) ⟨1, Finset.mem_range.mpr (by omega), ?_⟩
  · exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hg.le hgh.le t)
      (Real.rpow_pos_of_pos (hV t (Finset.mem_range.mp ht)) _).le
  · have hpow : g ^ 1 < h ^ 1 := pow_lt_pow_left₀ hgh hg.le (by norm_num)
    exact mul_lt_mul_of_pos_right hpow
      (Real.rpow_pos_of_pos (hV 1 (by omega)) _)

/-- The optimal loss is weakly monotone in the discount, including the one-round
and zero-horizon cases. -/
theorem roundLeastLoss_loss_le_of_discount_le {K : ℕ} {a R g h θ : ℝ} {V W : ℕ → ℝ}
    (hg : 0 ≤ g) (hgh : g ≤ h)
    (hVleast : ∀ U : ℕ → ℝ, RoundPlan K a R U →
      roundLoss g θ K V ≤ roundLoss g θ K U)
    (hW : RoundPlan K a R W) :
    roundLoss g θ K V ≤ roundLoss h θ K W :=
  (hVleast W hW).trans (roundLoss_le_of_discount_le hg hgh hW.2.1)

/-- The optimal loss strictly increases with the discount at every horizon of at
least two rounds.  Again the plan at the larger discount need only be feasible. -/
theorem roundLeastLoss_loss_lt_of_discount_lt {K : ℕ} {a R g h θ : ℝ} {V W : ℕ → ℝ}
    (hg : 0 < g) (hgh : g < h) (hK : 1 < K)
    (hVleast : ∀ U : ℕ → ℝ, RoundPlan K a R U →
      roundLoss g θ K V ≤ roundLoss g θ K U)
    (hW : RoundPlan K a R W) :
    roundLoss g θ K V < roundLoss h θ K W :=
  (hVleast W hW).trans_lt (roundLoss_lt_of_discount_lt hg hgh hK hW.2.1)

/-- The optimal long-term power strictly decreases with the discount at every
horizon of at least two rounds. -/
theorem roundLeastLoss_roundL_lt_of_discount_lt {K : ℕ} {a R g h θ : ℝ} {V W : ℕ → ℝ}
    (hg : 0 < g) (hgh : g < h) (hK : 1 < K) (hV : RoundPlan K a R V)
    (hVleast : ∀ U : ℕ → ℝ, RoundPlan K a R U →
      roundLoss g θ K V ≤ roundLoss g θ K U)
    (hW : RoundPlan K a R W) :
    roundL h θ K W < roundL g θ K V := by
  have hlt := roundLeastLoss_loss_lt_of_discount_lt hg hgh hK hVleast hW
  have hpos : 0 < roundLoss g θ K V := roundLoss_pos hg (by omega) hV.2.1
  simp only [roundL, neg_lt_neg_iff]
  exact Real.logb_lt_logb (by norm_num) hpos hlt

/-- In one round the loss is independent of the discount. -/
theorem roundLoss_one (g θ : ℝ) (V : ℕ → ℝ) :
    roundLoss g θ 1 V = V 0 ^ (-θ) := by
  simp [roundLoss]

/-- Consequently the one-round optimal loss is independent of the discount. -/
theorem roundLeastLoss_loss_eq_one {a R g h θ : ℝ} {V W : ℕ → ℝ}
    (hV : RoundPlan 1 a R V) (hW : RoundPlan 1 a R W)
    (hVleast : ∀ U : ℕ → ℝ, RoundPlan 1 a R U →
      roundLoss g θ 1 V ≤ roundLoss g θ 1 U)
    (hWleast : ∀ U : ℕ → ℝ, RoundPlan 1 a R U →
      roundLoss h θ 1 W ≤ roundLoss h θ 1 U) :
    roundLoss g θ 1 V = roundLoss h θ 1 W := by
  apply le_antisymm
  · simpa only [roundLoss_one] using hVleast W hW
  · simpa only [roundLoss_one] using hWleast V hV

/-- The one-round optimal long-term power is likewise independent of the discount. -/
theorem roundLeastLoss_roundL_eq_one {a R g h θ : ℝ} {V W : ℕ → ℝ}
    (hV : RoundPlan 1 a R V) (hW : RoundPlan 1 a R W)
    (hVleast : ∀ U : ℕ → ℝ, RoundPlan 1 a R U →
      roundLoss g θ 1 V ≤ roundLoss g θ 1 U)
    (hWleast : ∀ U : ℕ → ℝ, RoundPlan 1 a R U →
      roundLoss h θ 1 W ≤ roundLoss h θ 1 U) :
    roundL g θ 1 V = roundL h θ 1 W := by
  unfold roundL
  rw [roundLeastLoss_loss_eq_one hV hW hVleast hWleast]

end SafeAgents.TwoRates
