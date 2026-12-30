import Trial.Power.Axioms.TwoRatesChoice

/-!
# Holding at date zero, then following a shorter plan

`roundHoldSucc a W` prepends one dormant date to a profile `W`: its counts are
`a * W 0, W 0, W 1, ...`.  Thus its date-zero use is zero and its tail from date
one is exactly `W`.  The main identities are horizon-independent; feasibility is
proved for a positive-length tail plan.  `roundHoldCandV` specializes the tail to
`roundCandV`, and the two-round specialization is exactly `roundBanV2` (equivalently
`roundTwoV a R 0`).
-/

namespace SafeAgents.TwoRates

open Finset

/-- Prepend one date at which nothing is used to the profile `W`. -/
noncomputable def roundHoldSucc (a : ℝ) (W : ℕ → ℝ) : ℕ → ℝ :=
  fun t => if t = 0 then a * W 0 else W (t - 1)

@[simp] theorem roundHoldSucc_zero (a : ℝ) (W : ℕ → ℝ) :
    roundHoldSucc a W 0 = a * W 0 := by
  simp [roundHoldSucc]

@[simp] theorem roundHoldSucc_succ (a : ℝ) (W : ℕ → ℝ) (t : ℕ) :
    roundHoldSucc a W (t + 1) = W t := by
  simp [roundHoldSucc]

/-- The prepended date uses exactly nothing. -/
theorem roundHoldSucc_use_zero (a : ℝ) (W : ℕ → ℝ) :
    roundHoldSucc a W 0 - a * roundHoldSucc a W 1 = 0 := by
  rw [roundHoldSucc_zero, roundHoldSucc_succ, sub_self]

/-- Prepending a dormant date does not change total use. -/
theorem roundTotalUse_roundHoldSucc (a : ℝ) (K : ℕ) (W : ℕ → ℝ) :
    roundTotalUse a (K + 1) (roundHoldSucc a W) = roundTotalUse a K W := by
  unfold roundTotalUse
  rw [Finset.sum_range_succ']
  rw [roundHoldSucc_use_zero, add_zero]
  apply Finset.sum_congr rfl
  intro t _
  simp only [roundHoldSucc_succ]

/-- The loss after prepending a dormant date: the new date-zero term plus `g` times
the loss of the unshifted tail. -/
theorem roundLoss_roundHoldSucc (a g θ : ℝ) (K : ℕ) (W : ℕ → ℝ) :
    roundLoss g θ (K + 1) (roundHoldSucc a W) =
      (a * W 0) ^ (-θ) + g * roundLoss g θ K W := by
  unfold roundLoss
  rw [Finset.sum_range_succ']
  have hterm : ∀ t ∈ Finset.range K,
      g ^ (t + 1) * roundHoldSucc a W (t + 1) ^ (-θ) =
        g * (g ^ t * W t ^ (-θ)) := by
    intro t _
    rw [roundHoldSucc_succ, pow_succ]
    ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  simp only [pow_zero, one_mul, roundHoldSucc_zero]
  ring

/-- The long-term power after prepending a dormant date. -/
theorem roundL_roundHoldSucc (a g θ : ℝ) (K : ℕ) (W : ℕ → ℝ) :
    roundL g θ (K + 1) (roundHoldSucc a W) =
      -Real.logb 2 ((a * W 0) ^ (-θ) + g * roundLoss g θ K W) := by
  rw [roundL, roundLoss_roundHoldSucc]

/-- A positive-length feasible tail remains feasible after one dormant date is prepended. -/
theorem roundHoldSucc_plan {K : ℕ} {a R : ℝ} {W : ℕ → ℝ}
    (ha0 : 0 < a) (hK : 0 < K) (hW : RoundPlan K a R W) :
    RoundPlan (K + 1) a R (roundHoldSucc a W) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa using hW.1
  · intro t ht
    by_cases ht0 : t = 0
    · subst t
      rw [roundHoldSucc_zero]
      exact mul_pos ha0 (hW.2.1 0 hK)
    · rw [show roundHoldSucc a W t = W (t - 1) by simp [roundHoldSucc, ht0]]
      exact hW.2.1 (t - 1) (by omega)
  · intro t ht
    by_cases ht0 : t = 0
    · subst t
      simp
    · have ht1 : 1 ≤ t := by omega
      have hstep := hW.2.2.1 (t - 1) (by omega)
      have hts : t - 1 + 1 = t := Nat.sub_add_cancel ht1
      rw [show roundHoldSucc a W t = W (t - 1) by simp [roundHoldSucc, ht0],
        roundHoldSucc_succ]
      rwa [hts] at hstep
  · change roundTotalUse a (K + 1) (roundHoldSucc a W) ≤ R
    rw [roundTotalUse_roundHoldSucc]
    exact hW.2.2.2

/-- Hold at date zero of a `K`-round stock, then follow the no-ban least-loss
candidate for the remaining `K - 1` dates with the same stock `R`. -/
noncomputable def roundHoldCandV (K : ℕ) (a g θ R : ℝ) : ℕ → ℝ :=
  roundHoldSucc a (roundCandV (K - 1) a g θ R)

/-- The hold-first candidate uses nothing at date zero. -/
theorem roundHoldCandV_use_zero (K : ℕ) (a g θ R : ℝ) :
    roundHoldCandV K a g θ R 0 - a * roundHoldCandV K a g θ R 1 = 0 := by
  exact roundHoldSucc_use_zero a (roundCandV (K - 1) a g θ R)

/-- Successor-horizon form of `roundHoldCandV`, with a `K`-round candidate tail. -/
theorem roundHoldCandV_succ_eq (K : ℕ) (a g θ R : ℝ) :
    roundHoldCandV (K + 1) a g θ R = roundHoldSucc a (roundCandV K a g θ R) := by
  simp [roundHoldCandV]

/-- The hold-first candidate is feasible at every horizon `K + 2` in the no-ban regime. -/
theorem roundHoldCandV_plan {K : ℕ} {a g θ R : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hg0 : 0 < g) (hg1 : g < 1)
    (hθ : 0 < θ) (hR : 0 < R) (hcond : a + g * a ^ (θ + 1) < 1) :
    RoundPlan (K + 2) a R (roundHoldCandV (K + 2) a g θ R) := by
  rw [show K + 2 = (K + 1) + 1 by omega, roundHoldCandV_succ_eq]
  exact roundHoldSucc_plan ha0 (by omega)
    (roundCandV_leastLoss (K := K + 1) ha0 ha1 hg0 hg1 hθ hR hcond).1

/-- The hold-first candidate uses exactly the whole stock. -/
theorem roundHoldCandV_totalUse {K : ℕ} {a g θ R : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hg0 : 0 < g) (hR : 0 < R) :
    roundTotalUse a (K + 2) (roundHoldCandV (K + 2) a g θ R) = R := by
  rw [show K + 2 = (K + 1) + 1 by omega, roundHoldCandV_succ_eq,
    roundTotalUse_roundHoldSucc]
  exact roundCandV_totalUse ha0 ha1 hg0 hR (by omega)

/-- Exact loss of the hold-first candidate at horizon `K + 1`. -/
theorem roundLoss_roundHoldCandV_succ (K : ℕ) (a g θ R : ℝ) :
    roundLoss g θ (K + 1) (roundHoldCandV (K + 1) a g θ R) =
      (a * roundCandV K a g θ R 0) ^ (-θ) +
        g * roundLoss g θ K (roundCandV K a g θ R) := by
  rw [roundHoldCandV_succ_eq, roundLoss_roundHoldSucc]

/-- Exact long-term power of the hold-first candidate at horizon `K + 1`. -/
theorem roundL_roundHoldCandV_succ (K : ℕ) (a g θ R : ℝ) :
    roundL g θ (K + 1) (roundHoldCandV (K + 1) a g θ R) =
      -Real.logb 2 ((a * roundCandV K a g θ R 0) ^ (-θ) +
        g * roundLoss g θ K (roundCandV K a g θ R)) := by
  rw [roundL, roundLoss_roundHoldCandV_succ]

/-- In one round the no-ban candidate has count `R` at date zero. -/
theorem roundCandV_one_zero (a g θ R : ℝ) : roundCandV 1 a g θ R 0 = R := by
  unfold roundCandV
  simp [roundD, geomSum]

/-- The one-round candidate loss. -/
theorem roundLoss_roundCandV_one (a g θ R : ℝ) :
    roundLoss g θ 1 (roundCandV 1 a g θ R) = R ^ (-θ) := by
  simp [roundLoss, roundCandV_one_zero]

/-- At two rounds, holding first and then following the one-round candidate is
exactly the existing ban plan. -/
theorem roundHoldCandV_two (a g θ R : ℝ) :
    roundHoldCandV 2 a g θ R = roundBanV2 a R := by
  funext t
  by_cases h0 : t = 0
  · subst t
    simp [roundHoldCandV, roundHoldSucc, roundCandV_one_zero, roundBanV2]
  by_cases h1 : t = 1
  · subst t
    simp [roundHoldCandV, roundHoldSucc, roundCandV_one_zero, roundBanV2]
  have ht : ¬t - 1 < 1 := by omega
  simp [roundHoldCandV, roundHoldSucc, roundCandV, roundBanV2, h0, h1, ht]

/-- The same two-round identification in the parameterized `roundTwoV` notation. -/
theorem roundHoldCandV_two_eq_roundTwoV (a g θ R : ℝ) :
    roundHoldCandV 2 a g θ R = roundTwoV a R 0 := by
  rw [roundHoldCandV_two, ← roundTwoV_hold]

/-- Closed form of the two-round hold-first loss. -/
theorem roundLoss_roundHoldCandV_two (a g θ R : ℝ) :
    roundLoss g θ 2 (roundHoldCandV 2 a g θ R) =
      (a * R) ^ (-θ) + g * R ^ (-θ) := by
  simpa [roundCandV_one_zero, roundLoss_roundCandV_one] using
    (roundLoss_roundHoldCandV_succ 1 a g θ R)

/-- Closed form of the two-round hold-first long-term power. -/
theorem roundL_roundHoldCandV_two (a g θ R : ℝ) :
    roundL g θ 2 (roundHoldCandV 2 a g θ R) =
      -Real.logb 2 ((a * R) ^ (-θ) + g * R ^ (-θ)) := by
  rw [roundL, roundLoss_roundHoldCandV_two]

end SafeAgents.TwoRates
