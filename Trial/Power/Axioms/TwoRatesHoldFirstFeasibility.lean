import Trial.Power.Axioms.TwoRatesHoldFirst
import Trial.Power.Axioms.TwoRatesCandFeasibility
import Trial.Power.Axioms.TwoRatesRoundClosedForms

/-!
# Exact feasibility and closed forms for hold-first round plans

Prepending a dormant date preserves every tail constraint and adds only an
automatically satisfied date-zero step.  Thus feasibility of the extended plan
is equivalent to feasibility of its positive-length tail.  Specializing to the
explicit no-ban candidate gives a sharp threshold statement, including equality,
and closed forms at every positive tail horizon.
-/

namespace SafeAgents.TwoRates

/-- A hold followed by a positive-length plan is feasible exactly when the tail
is feasible.  The new date-zero use is zero, and all other constraints are
precisely those of the tail. -/
theorem roundHoldSucc_plan_iff {K : ℕ} {a R : ℝ} {W : ℕ → ℝ}
    (ha0 : 0 < a) (hK : 0 < K) :
    RoundPlan (K + 1) a R (roundHoldSucc a W) ↔ RoundPlan K a R W := by
  constructor
  · intro h
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa using h.1
    · intro t ht
      have hpos := h.2.1 (t + 1) (by omega)
      simpa using hpos
    · intro t ht
      have hstep := h.2.2.1 (t + 1) (by omega)
      simpa using hstep
    · have huse := h.2.2.2
      change roundTotalUse a (K + 1) (roundHoldSucc a W) ≤ R at huse
      rwa [roundTotalUse_roundHoldSucc] at huse
  · exact roundHoldSucc_plan ha0 hK

/-- Feasibility of the hold-first candidate is exactly feasibility of its
no-ban candidate tail. -/
theorem roundHoldCandV_plan_iff_tail {K : ℕ} {a g θ R : ℝ}
    (ha0 : 0 < a) (hK : 0 < K) :
    RoundPlan (K + 1) a R (roundHoldCandV (K + 1) a g θ R) ↔
      RoundPlan K a R (roundCandV K a g θ R) := by
  rw [roundHoldCandV_succ_eq]
  exact roundHoldSucc_plan_iff ha0 hK

/-- The two-round hold-first candidate is feasible without any ban-threshold
hypothesis: it is the explicit initial-ban plan. -/
theorem roundHoldCandV_plan_two {a g θ R : ℝ} (ha0 : 0 < a) (hR : 0 < R) :
    RoundPlan 2 a R (roundHoldCandV 2 a g θ R) := by
  rw [roundHoldCandV_two]
  exact roundBanV2_plan ha0 hR

/-- For a tail of at least two rounds, the hold-first candidate is feasible
exactly at the non-strict no-ban threshold.  In particular, equality is
feasible and a strict ban makes it infeasible. -/
theorem roundHoldCandV_plan_iff_threshold_le {K : ℕ} {a g θ R : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hg0 : 0 < g) (hg1 : g < 1) (hθ : 0 < θ)
    (hR : 0 < R) (hK : 2 ≤ K) :
    RoundPlan (K + 1) a R (roundHoldCandV (K + 1) a g θ R) ↔
      a + g * a ^ (θ + 1) ≤ 1 := by
  rw [roundHoldCandV_plan_iff_tail ha0 (by omega : 0 < K)]
  exact roundCandV_plan_iff_threshold_le ha0 ha1 hg0 hg1 hθ hR hK

/-- The hold-first candidate remains feasible at the no-ban boundary. -/
theorem roundHoldCandV_plan_of_threshold_le {K : ℕ} {a g θ R : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hg0 : 0 < g) (hg1 : g < 1) (hθ : 0 < θ)
    (hR : 0 < R) (hK : 2 ≤ K) (hcond : a + g * a ^ (θ + 1) ≤ 1) :
    RoundPlan (K + 1) a R (roundHoldCandV (K + 1) a g θ R) :=
  (roundHoldCandV_plan_iff_threshold_le ha0 ha1 hg0 hg1 hθ hR hK).2 hcond

/-- Above the no-ban threshold, the hold-first candidate with a tail of at
least two rounds is infeasible. -/
theorem not_roundHoldCandV_plan_of_strict_ban {K : ℕ} {a g θ R : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hg0 : 0 < g) (hg1 : g < 1) (hθ : 0 < θ)
    (hR : 0 < R) (hK : 2 ≤ K) (hban : 1 < a + g * a ^ (θ + 1)) :
    ¬ RoundPlan (K + 1) a R (roundHoldCandV (K + 1) a g θ R) := by
  intro hplan
  have hle := (roundHoldCandV_plan_iff_threshold_le ha0 ha1 hg0 hg1 hθ hR hK).1 hplan
  linarith

/-- The hold-first candidate uses the whole stock at every horizon with a
positive-length tail. -/
theorem roundHoldCandV_totalUse_succ {K : ℕ} {a g θ R : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hg0 : 0 < g) (hR : 0 < R) (hK : 0 < K) :
    roundTotalUse a (K + 1) (roundHoldCandV (K + 1) a g θ R) = R := by
  rw [roundHoldCandV_succ_eq, roundTotalUse_roundHoldSucc]
  exact roundCandV_totalUse ha0 ha1 hg0 hR hK

/-- Fully explicit loss of the hold-first candidate at every positive tail
horizon. -/
theorem roundLoss_roundHoldCandV_succ_closed {K : ℕ} {a g θ R : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hg0 : 0 < g) (hθ : 0 < θ)
    (hR : 0 < R) (hK : 0 < K) :
    roundLoss g θ (K + 1) (roundHoldCandV (K + 1) a g θ R) =
      (a * (R / roundD K a g θ)) ^ (-θ) +
        g * ((R / roundD K a g θ) ^ (-θ) * roundD K a g θ) := by
  rw [roundLoss_roundHoldCandV_succ, roundCandV_zero_date a g θ R hK,
    roundLoss_roundCandV ha0 ha1 hg0 hθ hR hK]

/-- Fully explicit long-term power of the hold-first candidate at every
positive tail horizon. -/
theorem roundL_roundHoldCandV_succ_closed {K : ℕ} {a g θ R : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hg0 : 0 < g) (hθ : 0 < θ)
    (hR : 0 < R) (hK : 0 < K) :
    roundL g θ (K + 1) (roundHoldCandV (K + 1) a g θ R) =
      -Real.logb 2 ((a * (R / roundD K a g θ)) ^ (-θ) +
        g * ((R / roundD K a g θ) ^ (-θ) * roundD K a g θ)) := by
  rw [roundL_roundHoldCandV_succ, roundCandV_zero_date a g θ R hK,
    roundLoss_roundCandV ha0 ha1 hg0 hθ hR hK]

end SafeAgents.TwoRates
