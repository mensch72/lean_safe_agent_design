import Trial.Power.Axioms.TwoRatesFixedStateStructure

/-!
# Fixed-state plans with a growing count-discount factor

For `a ≥ 1`, the componentwise largest profile allowed by the one-step
constraints is `x / a^t`.  Its total use is `x / a^(K-1)`, which gives the
sharp fixed-state feasibility boundary.  Whenever this profile is feasible it
is also least-loss, since every other feasible profile is componentwise no
larger and every loss summand is decreasing in its count.
-/

namespace SafeAgents.TwoRates

open Finset

/-- The profile saturating every one-step constraint before the terminal date. -/
noncomputable def roundDecayPlan (K : ℕ) (a x : ℝ) : ℕ → ℝ :=
  fun t => if t < K then x / a ^ t else 0

@[simp] theorem roundDecayPlan_of_lt {K t : ℕ} {a x : ℝ} (ht : t < K) :
    roundDecayPlan K a x t = x / a ^ t := by
  simp [roundDecayPlan, ht]

@[simp] theorem roundDecayPlan_of_not_lt {K t : ℕ} {a x : ℝ} (ht : ¬t < K) :
    roundDecayPlan K a x t = 0 := by
  simp [roundDecayPlan, ht]

@[simp] theorem roundDecayPlan_zero {K : ℕ} {a x : ℝ} (hK : 0 < K) :
    roundDecayPlan K a x 0 = x := by
  simp [hK]

@[simp] theorem roundDecayPlan_terminal {K : ℕ} (a x : ℝ) :
    roundDecayPlan K a x K = 0 := by
  simp

/-- Before the last date, the decay profile has zero use: each step constraint
is an equality.  Only the last positive count contributes to total use. -/
theorem roundTotalUse_roundDecayPlan {K : ℕ} {a x : ℝ}
    (ha : a ≠ 0) (hK : 0 < K) :
    roundTotalUse a K (roundDecayPlan K a x) = x / a ^ (K - 1) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hK)
  unfold roundTotalUse
  rw [Finset.sum_range_succ]
  have hzero : (∑ t ∈ range n,
      (roundDecayPlan (n + 1) a x t - a * roundDecayPlan (n + 1) a x (t + 1))) = 0 := by
    apply Finset.sum_eq_zero
    intro t ht
    have htn : t < n := Finset.mem_range.mp ht
    have htK : t < n + 1 := by omega
    have hnext : t + 1 < n + 1 := by omega
    rw [roundDecayPlan_of_lt htK, roundDecayPlan_of_lt hnext, pow_succ]
    field_simp [ha] ; ring
  rw [hzero, zero_add]
  simp

/-- The maximal decay profile is feasible precisely when its explicit total
use fits the stock bound.  This direction needs only `0 < a`, not `a ≥ 1`. -/
theorem roundPlanFrom_roundDecayPlan {K : ℕ} {a R x : ℝ}
    (ha : 0 < a) (hx : 0 < x) (hK : 0 < K)
    (hR : x / a ^ (K - 1) ≤ R) :
    RoundPlanFrom K a R x (roundDecayPlan K a x) := by
  refine ⟨?_, roundDecayPlan_zero hK⟩
  refine ⟨roundDecayPlan_terminal a x, ?_, ?_, ?_⟩
  · intro t ht
    rw [roundDecayPlan_of_lt ht]
    exact div_pos hx (pow_pos ha t)
  · intro t ht
    by_cases hnext : t + 1 < K
    · rw [roundDecayPlan_of_lt ht, roundDecayPlan_of_lt hnext, pow_succ]
      field_simp [ha.ne'] ; exact le_rfl
    · rw [roundDecayPlan_of_lt ht, roundDecayPlan_of_not_lt hnext, mul_zero]
      exact (div_pos hx (pow_pos ha t)).le
  · change roundTotalUse a K (roundDecayPlan K a x) ≤ R
    rw [roundTotalUse_roundDecayPlan ha.ne' hK]
    exact hR

/-- Every fixed-state plan is componentwise bounded by the maximal decay
profile.  Since `1 - a ≤ 0`, this also bounds its total use below by the total
use of that profile. -/
theorem roundPlanFrom_totalUse_ge_div_pow_of_one_le {K : ℕ} {a R x : ℝ}
    {V : ℕ → ℝ} (ha : 1 ≤ a) (hK : 0 < K) (hV : RoundPlanFrom K a R x V) :
    x / a ^ (K - 1) ≤ roundTotalUse a K V := by
  have ha0 : 0 < a := zero_lt_one.trans_le ha
  have hsum : (∑ t ∈ range (K - 1), V (t + 1)) ≤
      ∑ t ∈ range (K - 1), roundDecayPlan K a x (t + 1) := by
    apply Finset.sum_le_sum
    intro t ht
    have ht' : t < K - 1 := Finset.mem_range.mp ht
    have hnext : t + 1 < K := by omega
    rw [roundDecayPlan_of_lt hnext]
    exact roundPlanFrom_le_div_pow ha0 hV (t + 1) hnext.le
  rw [← roundTotalUse_roundDecayPlan (a := a) (x := x) ha0.ne' hK,
    roundTotalUse_eq (roundDecayPlan_terminal (K := K) a x),
    roundTotalUse_eq hV.1.1, hV.2, roundDecayPlan_zero hK]
  simpa [add_comm] using
    (add_le_add_left (mul_le_mul_of_nonpos_left hsum (sub_nonpos.mpr ha)) x)

/-- **Sharp fixed-state feasibility for `a ≥ 1`.**  On a positive horizon, a
plan with initial count `x` exists exactly when `x` is positive and the stock
is at least `x / a^(K-1)`. -/
theorem exists_roundPlanFrom_iff_of_one_le {K : ℕ} {a R x : ℝ}
    (ha : 1 ≤ a) (hK : 0 < K) :
    (∃ V : ℕ → ℝ, RoundPlanFrom K a R x V) ↔
      0 < x ∧ x / a ^ (K - 1) ≤ R := by
  have ha0 : 0 < a := zero_lt_one.trans_le ha
  constructor
  · rintro ⟨V, hV⟩
    have hx : 0 < x := by
      rw [← hV.2]
      exact hV.1.2.1 0 hK
    refine ⟨hx, ?_⟩
    exact (roundPlanFrom_totalUse_ge_div_pow_of_one_le ha hK hV).trans hV.1.2.2.2
  · rintro ⟨hx, hR⟩
    exact ⟨roundDecayPlan K a x, roundPlanFrom_roundDecayPlan ha0 hx hK hR⟩

/-- **The maximal decay profile is globally least-loss whenever feasible.**
The comparison is termwise and therefore needs no convexity or Bellman
argument. -/
theorem roundLeastLossFrom_roundDecayPlan {K : ℕ} {a R x g θ : ℝ}
    (ha : 0 < a) (hg : 0 < g) (hθ : 0 < θ) (hx : 0 < x) (hK : 0 < K)
    (hR : x / a ^ (K - 1) ≤ R) :
    RoundLeastLossFrom K a R x g θ (roundDecayPlan K a x) := by
  refine ⟨roundPlanFrom_roundDecayPlan ha hx hK hR, ?_⟩
  intro W hW
  unfold roundLoss
  apply Finset.sum_le_sum
  intro t ht
  have htK : t < K := Finset.mem_range.mp ht
  have hWpos : 0 < W t := hW.1.2.1 t htK
  have hWle : W t ≤ x / a ^ t := roundPlanFrom_le_div_pow ha hW t htK.le
  have hpow : (x / a ^ t) ^ (-θ) ≤ W t ^ (-θ) :=
    Real.rpow_le_rpow_of_nonpos hWpos hWle (by linarith)
  rw [roundDecayPlan_of_lt htK]
  exact mul_le_mul_of_nonneg_left hpow (pow_nonneg hg.le t)

/-- Consequently, in the growing regime every feasible fixed-state problem has
the explicit decay profile as a least-loss plan. -/
theorem roundLeastLossFrom_roundDecayPlan_of_one_le {K : ℕ} {a R x g θ : ℝ}
    (ha : 1 ≤ a) (hg : 0 < g) (hθ : 0 < θ) (hK : 0 < K)
    {U : ℕ → ℝ} (hU : RoundPlanFrom K a R x U) :
    RoundLeastLossFrom K a R x g θ (roundDecayPlan K a x) := by
  have ha0 : 0 < a := zero_lt_one.trans_le ha
  have hx : 0 < x := by
    rw [← hU.2]
    exact hU.1.2.1 0 hK
  have hR : x / a ^ (K - 1) ≤ R :=
    ((exists_roundPlanFrom_iff_of_one_le (R := R) (x := x) ha hK).1 ⟨U, hU⟩).2
  exact roundLeastLossFrom_roundDecayPlan ha0 hg hθ hx hK hR

/-- The strictly growing case of the sharp feasibility boundary. -/
theorem exists_roundPlanFrom_iff_of_one_lt {K : ℕ} {a R x : ℝ}
    (ha : 1 < a) (hK : 0 < K) :
    (∃ V : ℕ → ℝ, RoundPlanFrom K a R x V) ↔
      0 < x ∧ x / a ^ (K - 1) ≤ R :=
  exists_roundPlanFrom_iff_of_one_le ha.le hK

/-- Every least-loss plan agrees with the maximal decay profile through the
terminal date. -/
theorem roundLeastLossFrom_eq_roundDecayPlan {K : ℕ} {a R x g θ : ℝ}
    {V : ℕ → ℝ} (ha : 0 < a) (hg : 0 < g) (hθ : 0 < θ)
    (hx : 0 < x) (hK : 0 < K) (hR : x / a ^ (K - 1) ≤ R)
    (hV : RoundLeastLossFrom K a R x g θ V) :
    ∀ t ≤ K, V t = roundDecayPlan K a x t := by
  exact roundLeastLossFrom_unique hV
    (roundLeastLossFrom_roundDecayPlan ha hg hθ hx hK hR) hθ hg

/-- Every least-loss plan has the loss of the maximal decay profile. -/
theorem roundLeastLossFrom_loss_eq_roundDecayPlan {K : ℕ} {a R x g θ : ℝ}
    {V : ℕ → ℝ} (ha : 0 < a) (hg : 0 < g) (hθ : 0 < θ)
    (hx : 0 < x) (hK : 0 < K) (hR : x / a ^ (K - 1) ≤ R)
    (hV : RoundLeastLossFrom K a R x g θ V) :
    roundLoss g θ K V = roundLoss g θ K (roundDecayPlan K a x) := by
  have hP : RoundLeastLossFrom K a R x g θ (roundDecayPlan K a x) :=
    roundLeastLossFrom_roundDecayPlan ha hg hθ hx hK hR
  exact le_antisymm (hV.2 _ hP.1) (hP.2 _ hV.1)

/-- The two-round loss of the decay profile before simplifying the negative
power of a quotient. -/
theorem roundLoss_roundDecayPlan_two (a x g θ : ℝ) :
    roundLoss g θ 2 (roundDecayPlan 2 a x) =
      x ^ (-θ) + g * (x / a) ^ (-θ) := by
  norm_num [roundLoss, Finset.sum_range_succ, roundDecayPlan]

/-- Closed form of the two-round decay loss. -/
theorem roundLoss_roundDecayPlan_two_eq {a x g θ : ℝ}
    (ha : 0 < a) (hx : 0 < x) :
    roundLoss g θ 2 (roundDecayPlan 2 a x) =
      (1 + g * a ^ θ) * x ^ (-θ) := by
  rw [roundLoss_roundDecayPlan_two]
  have hpow : (x / a) ^ (-θ) = a ^ θ * x ^ (-θ) := by
    rw [Real.div_rpow hx.le ha.le, Real.rpow_neg ha.le, div_inv_eq_mul]
    ring
  rw [hpow]
  ring

/-- **Exact two-round value in the strictly growing regime.**  Feasibility and
the stock boundary follow from the assumed optimal plan, so no separate stock
hypothesis is needed. -/
theorem roundLeastLossFrom_two_loss_eq_of_one_lt {a R x g θ : ℝ} {V : ℕ → ℝ}
    (ha : 1 < a) (hg : 0 < g) (hθ : 0 < θ)
    (hV : RoundLeastLossFrom 2 a R x g θ V) :
    roundLoss g θ 2 V = (1 + g * a ^ θ) * x ^ (-θ) := by
  have ha0 : 0 < a := zero_lt_one.trans ha
  have hx : 0 < x := by
    rw [← hV.1.2]
    exact hV.1.1.2.1 0 (by norm_num)
  have hR : x / a ^ (2 - 1) ≤ R :=
    ((exists_roundPlanFrom_iff_of_one_lt (K := 2) (R := R) (x := x)
      ha (by norm_num)).1 ⟨V, hV.1⟩).2
  have hvalue := roundLeastLossFrom_loss_eq_roundDecayPlan
    (K := 2) (a := a) (R := R) (x := x) (g := g) (θ := θ)
    ha0 hg hθ hx (by norm_num) hR hV
  rw [hvalue]
  exact roundLoss_roundDecayPlan_two_eq ha0 hx

end SafeAgents.TwoRates
