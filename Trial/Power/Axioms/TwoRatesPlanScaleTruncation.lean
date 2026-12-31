import Trial.Power.Axioms.TwoRatesPlanDynamics
import Trial.Power.Axioms.TwoRatesInfMarginal

/-!
# Stock-scale invariance of optimal-plan truncation

The finite and infinite canonical optimal coordinates are linear in the stock.
Their absolute truncation error therefore scales linearly, while their relative
coordinate error is scale invariant.  This upgrades the merged coordinatewise
geometric estimate to a bound uniform over all positive stock levels.
-/

namespace SafeAgents.TwoRates

open scoped Topology

/-- The coordinate truncation constant is linear in the stock bound. -/
theorem roundBanPlanTruncationConst_scale (a g θ R c : ℝ) (s t : ℕ) :
    roundBanPlanTruncationConst a g θ (c * R) s t =
      c * roundBanPlanTruncationConst a g θ R s t := by
  unfold roundBanPlanTruncationConst
  ring

/-- The sharp coordinate asymptotic constant is linear in the stock bound. -/
theorem roundBanPlanTruncationAsymptoticConst_scale
    (a g θ R c : ℝ) (s t : ℕ) :
    roundBanPlanTruncationAsymptoticConst a g θ (c * R) s t =
      c * roundBanPlanTruncationAsymptoticConst a g θ R s t := by
  unfold roundBanPlanTruncationAsymptoticConst
  ring

/-- The signed coordinate truncation error scales linearly with the stock. -/
theorem roundOptimalPlan_sub_roundOptimalPlanInf_scale
    (K t : ℕ) (a g θ R c : ℝ) :
    roundOptimalPlan K a g θ (c * R) t - roundOptimalPlanInf a g θ (c * R) t =
      c * (roundOptimalPlan K a g θ R t - roundOptimalPlanInf a g θ R t) := by
  rw [roundOptimalPlan_roundScale, roundOptimalPlanInf_roundScale]
  simp only [roundScale_apply]
  ring

/-- The absolute coordinate truncation error scales by `｜c｜`. -/
theorem dist_roundOptimalPlan_scale (K t : ℕ) (a g θ R c : ℝ) :
    dist (roundOptimalPlan K a g θ (c * R) t)
        (roundOptimalPlanInf a g θ (c * R) t) =
      |c| * dist (roundOptimalPlan K a g θ R t)
        (roundOptimalPlanInf a g θ R t) := by
  rw [roundOptimalPlan_roundScale, roundOptimalPlanInf_roundScale]
  simp only [roundScale_apply, Real.dist_eq, ← mul_sub, abs_mul]

/-- Relative coordinate truncation error is invariant under a positive stock
rescaling, whenever the reference infinite coordinate is nonzero. -/
theorem dist_roundOptimalPlan_div_inf_scale
    (K t : ℕ) (a g θ R c : ℝ) (hc : 0 < c)
    (hInf : roundOptimalPlanInf a g θ R t ≠ 0) :
    dist (roundOptimalPlan K a g θ (c * R) t)
        (roundOptimalPlanInf a g θ (c * R) t) /
        roundOptimalPlanInf a g θ (c * R) t =
      dist (roundOptimalPlan K a g θ R t)
        (roundOptimalPlanInf a g θ R t) /
        roundOptimalPlanInf a g θ R t := by
  rw [dist_roundOptimalPlan_scale, roundOptimalPlanInf_roundScale]
  simp only [roundScale_apply, abs_of_pos hc]
  field_simp [hc.ne', hInf]

/-- Relative coordinate truncation error is the same at any two positive stock
levels, provided the reference infinite coordinate is nonzero. -/
theorem dist_roundOptimalPlan_div_inf_eq_of_pos
    (K t : ℕ) (a g θ R S : ℝ) (hR : 0 < R) (hS : 0 < S)
    (hInf : roundOptimalPlanInf a g θ R t ≠ 0) :
    dist (roundOptimalPlan K a g θ S t) (roundOptimalPlanInf a g θ S t) /
        roundOptimalPlanInf a g θ S t =
      dist (roundOptimalPlan K a g θ R t) (roundOptimalPlanInf a g θ R t) /
        roundOptimalPlanInf a g θ R t := by
  let c := S / R
  have hc : 0 < c := div_pos hS hR
  have hSR : c * R = S := by
    dsimp [c]
    exact div_mul_cancel₀ S hR.ne'
  rw [← hSR]
  exact dist_roundOptimalPlan_div_inf_scale K t a g θ R c hc hInf

/-- **A coordinatewise geometric truncation bound uniform over all positive
stock levels.**  The constant and the normalising infinite coordinate are both
evaluated at the reference stock `R`; the actual stock `S` is arbitrary. -/
theorem dist_roundOptimalPlan_div_inf_le_uniform_geometric_of_pos
    {K t : ℕ} {a g θ R S : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hg0 : 0 < g) (hg1 : g < 1)
    (hθ : 0 < θ) (hR : 0 < R) (hS : 0 < S)
    (hK : roundFirstBanCrossing a g θ < K) (htK : t < K) :
    dist (roundOptimalPlan K a g θ S t) (roundOptimalPlanInf a g θ S t) /
        roundOptimalPlanInf a g θ S t ≤
      (roundBanPlanTruncationConst a g θ R (roundFirstBanCrossing a g θ) t /
        roundOptimalPlanInf a g θ R t) *
        roundK g θ ^ (K - roundFirstBanCrossing a g θ - 1) := by
  rw [dist_roundOptimalPlan_div_inf_eq_of_pos K t a g θ R S hR hS
    (roundOptimalPlanInf_pos ha0 ha1 hg0 hg1 hθ hR t).ne']
  have hbound := dist_roundOptimalPlan_le (K := K) (t := t) (a := a)
    (g := g) (θ := θ) (R := R) ha0 ha1 hg0 hg1 hθ hR hK htK
  have hInf := roundOptimalPlanInf_pos ha0 ha1 hg0 hg1 hθ hR t
  apply (div_le_iff₀ hInf).2
  calc
    dist (roundOptimalPlan K a g θ R t) (roundOptimalPlanInf a g θ R t) ≤
        roundBanPlanTruncationConst a g θ R (roundFirstBanCrossing a g θ) t *
          roundK g θ ^ (K - roundFirstBanCrossing a g θ - 1) := hbound
    _ = (roundBanPlanTruncationConst a g θ R (roundFirstBanCrossing a g θ) t /
          roundOptimalPlanInf a g θ R t *
          roundK g θ ^ (K - roundFirstBanCrossing a g θ - 1)) *
          roundOptimalPlanInf a g θ R t := by
      field_simp [hInf.ne']

end SafeAgents.TwoRates
