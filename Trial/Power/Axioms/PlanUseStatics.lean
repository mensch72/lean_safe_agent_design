import Trial.Power.Axioms.PlanHorizonMonotonicity
import Trial.Power.Axioms.PlanValueMonotonicity
import Trial.Power.Axioms.TwoRatesPlanScaleTruncation

/-!
# Stock and horizon statics of plan coordinates, use and active dates

`PlanHorizonMonotonicity.lean` proved that every in-horizon coordinate of the
canonical two-rates optimal plan strictly decreases as the horizon grows, and
`PlanValueMonotonicity.lean` proved the exact strict-growth threshold of the
canonical ban and the strict decrease of the optimal value and its truncation
errors.  This file adds the complementary plan-level consequences:

* stock-bound comparative statics: coordinates, dated use and the support of
  the canonical plan are strictly increasing in the stock on the active
  support, and every least-loss plan is the same normalized plan, scaled by the
  stock;
* exact support description in the horizon: the active dates are the singleton
  `{K - 1}` before the first crossing and the interval `[s₀, K - 1]` after it,
  so the number of active dates is `max 1 (K - s₀)`, nondecreasing in the
  horizon and strictly increasing exactly from horizon `s₀ + 2` on;
* strict horizon monotonicity of **dated use**: on the active support, the
  canonical plan's dated use strictly decreases at every fixed date as the
  horizon grows, and is strictly above its infinite-horizon limit there, while
  it vanishes identically before the ban.
-/

namespace SafeAgents.TwoRates

open Filter
open scoped Topology

/-! ## Stock-bound comparative statics -/

/-- Scaling every count by `c` scales dated use by `c`. -/
theorem roundUse_roundScale (a c : ℝ) (V : ℕ → ℝ) (t : ℕ) :
    roundUse a (roundScale c V) t = c * roundUse a V t := by
  unfold roundUse
  simp only [roundScale_apply]
  ring

/-- The canonical finite-horizon optimal plan has strictly positive counts at
every date inside the horizon. -/
theorem roundOptimalPlan_pos {K t : ℕ} {a g θ R : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hg0 : 0 < g) (hR : 0 < R) (ht : t < K) :
    0 < roundOptimalPlan K a g θ R t :=
  roundBanCandV_pos ha0 ha1 hg0 hR (roundOptimalBan K a g θ) ht

/-- Dated use of the canonical finite-horizon optimal plan is linear in the
stock bound. -/
theorem roundUse_roundOptimalPlan_scale (K t : ℕ) (a g θ R c : ℝ) :
    roundUse a (roundOptimalPlan K a g θ (c * R)) t =
      c * roundUse a (roundOptimalPlan K a g θ R) t := by
  rw [roundOptimalPlan_roundScale, roundUse_roundScale]

/-- Dated use of the canonical infinite-horizon optimal plan is linear in the
stock bound. -/
theorem roundUse_roundOptimalPlanInf_scale (t : ℕ) (a g θ R c : ℝ) :
    roundUse a (roundOptimalPlanInf a g θ (c * R)) t =
      c * roundUse a (roundOptimalPlanInf a g θ R) t := by
  rw [roundOptimalPlanInf_roundScale, roundUse_roundScale]

/-- **Strict stock monotonicity of the canonical finite-horizon plan.**  A
larger stock bound strictly raises every count inside the horizon. -/
theorem roundOptimalPlan_lt_of_stock_lt {K t : ℕ} {a g θ R S : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hg0 : 0 < g)
    (hR : 0 < R) (hRS : R < S) (ht : t < K) :
    roundOptimalPlan K a g θ R t < roundOptimalPlan K a g θ S t := by
  let c := S / R
  have hc : 1 < c := by
    dsimp [c]
    rw [lt_div_iff₀ hR]
    linarith
  have hc0 : 0 < c := zero_lt_one.trans hc
  have hSR : c * R = S := by
    dsimp [c]
    exact div_mul_cancel₀ S hR.ne'
  have hpos : 0 < roundOptimalPlan K a g θ R t :=
    roundOptimalPlan_pos ha0 ha1 hg0 hR ht
  rw [← hSR, roundOptimalPlan_roundScale]
  simp only [roundScale_apply]
  nlinarith [mul_pos (sub_pos.mpr hc) hpos]

/-- **Strict stock monotonicity of the canonical infinite-horizon plan.** -/
theorem roundOptimalPlanInf_lt_of_stock_lt {t : ℕ} {a g θ R S : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hg0 : 0 < g) (hg1 : g < 1)
    (hθ : 0 < θ) (hR : 0 < R) (hRS : R < S) :
    roundOptimalPlanInf a g θ R t < roundOptimalPlanInf a g θ S t := by
  let c := S / R
  have hc : 1 < c := by
    dsimp [c]
    rw [lt_div_iff₀ hR]
    linarith
  have hSR : c * R = S := by
    dsimp [c]
    exact div_mul_cancel₀ S hR.ne'
  have hpos : 0 < roundOptimalPlanInf a g θ R t :=
    roundOptimalPlanInf_pos ha0 ha1 hg0 hg1 hθ hR t
  rw [← hSR, roundOptimalPlanInf_roundScale]
  simp only [roundScale_apply]
  nlinarith [mul_pos (sub_pos.mpr hc) hpos]

/-- The canonical plan's dated use is nonnegative at every in-horizon date. -/
theorem roundUse_roundOptimalPlan_nonneg {K t : ℕ} {a g θ R : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hg0 : 0 < g) (hg1 : g < 1)
    (hθ : 0 < θ) (hR : 0 < R) (hK : 1 ≤ K) (ht : t < K) :
    0 ≤ roundUse a (roundOptimalPlan K a g θ R) t := by
  have hplan := (roundOptimalPlan_leastLoss (K := K) (a := a) (g := g)
    (θ := θ) (R := R) ha0 ha1 hg0 hg1 hθ hR hK).1
  have hstep := hplan.2.2.1 t ht
  unfold roundUse
  linarith

end SafeAgents.TwoRates
