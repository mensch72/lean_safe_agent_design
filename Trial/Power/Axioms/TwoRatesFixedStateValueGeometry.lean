import Trial.Power.Axioms.TwoRatesFixedStateValueConvexity
import Trial.Power.Axioms.TwoRatesFixedStateGrowing
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Endpoint geometry of the fixed-state least-loss value

The maximal decay profile is componentwise optimal whenever its explicit total
use fits the stock bound.  This needs only `0 < a`; in particular, the argument
is not restricted to the growing regime `1 ≤ a`.  For fixed positive horizon
and stock, the stock constraint therefore becomes inactive as `x → 0⁺`.  For
fixed positive `x`, it likewise becomes inactive as `R → ∞`.  These observations
give exact eventual value formulas and both endpoint limits.  The date-zero
loss term supplies the divergence at zero, while the two-round decay loss gives
an explicit large-stock plateau.
-/

namespace SafeAgents.TwoRates

open Filter Set Topology

/-- When the maximal decay profile fits the stock bound, it determines the
fixed-state value exactly. -/
theorem roundFixedStateValue_eq_roundLoss_roundDecayPlan
    {K : ℕ} {a R x g θ : ℝ} (ha : 0 < a) (hg : 0 < g) (hθ : 0 < θ)
    (hx : 0 < x) (hK : 0 < K) (hR : x / a ^ (K - 1) ≤ R) :
    roundFixedStateValue K a R x g θ =
      roundLoss g θ K (roundDecayPlan K a x) :=
  roundFixedStateValue_eq
    (roundLeastLossFrom_roundDecayPlan ha hg hθ hx hK hR)

/-- The date-zero term is a lower bound for every fixed-state least loss. -/
theorem roundFixedStateValue_initial_rpow_neg_le
    {K : ℕ} {a R x g θ : ℝ} {V : ℕ → ℝ} (hg : 0 < g) (hK : 0 < K)
    (hV : RoundLeastLossFrom K a R x g θ V) :
    x ^ (-θ) ≤ roundFixedStateValue K a R x g θ := by
  rw [roundFixedStateValue_eq hV]
  have h : g ^ 0 * V 0 ^ (-θ) ≤ roundLoss g θ K V :=
    roundLoss_term_le_roundLoss (K := K) (t := 0) (θ := θ) (V := V)
      hg hV.1.1.2.1 hK
  simpa [hV.1.2] using h

/-- For every positive horizon and stock bound, the maximal decay profile is
feasible and least-loss at all sufficiently small positive initial counts. -/
theorem eventually_roundLeastLossFrom_roundDecayPlan_of_nhdsGT_zero
    {K : ℕ} {a R g θ : ℝ} (ha : 0 < a) (hg : 0 < g) (hθ : 0 < θ)
    (hK : 0 < K) (hR : 0 < R) :
    ∀ᶠ x in 𝓝[>] (0 : ℝ),
      RoundLeastLossFrom K a R x g θ (roundDecayPlan K a x) := by
  have hc : 0 < a ^ (K - 1) := pow_pos ha _
  have hRc : 0 < R * a ^ (K - 1) := mul_pos hR hc
  have hreg : ∀ᶠ x in 𝓝[>] (0 : ℝ), x ≤ R * a ^ (K - 1) := by
    have h : ∀ᶠ x in 𝓝 (0 : ℝ), x < R * a ^ (K - 1) := Iio_mem_nhds hRc
    filter_upwards [h.filter_mono (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))] with x hx
    exact hx.le
  filter_upwards [hreg, self_mem_nhdsWithin] with x hxreg hx
  exact roundLeastLossFrom_roundDecayPlan ha hg hθ hx hK ((div_le_iff₀ hc).2 hxreg)

/-- Near zero, the fixed-state value is eventually exactly the loss of the
maximal decay profile. -/
theorem eventually_roundFixedStateValue_eq_roundLoss_roundDecayPlan_of_nhdsGT_zero
    {K : ℕ} {a R g θ : ℝ} (ha : 0 < a) (hg : 0 < g) (hθ : 0 < θ)
    (hK : 0 < K) (hR : 0 < R) :
    ∀ᶠ x in 𝓝[>] (0 : ℝ), roundFixedStateValue K a R x g θ =
      roundLoss g θ K (roundDecayPlan K a x) := by
  filter_upwards [eventually_roundLeastLossFrom_roundDecayPlan_of_nhdsGT_zero
    ha hg hθ hK hR] with x hV
  exact roundFixedStateValue_eq hV

/-- At every positive horizon, the fixed-state value diverges to `+∞` as the
initial count approaches zero from above. -/
theorem tendsto_roundFixedStateValue_nhdsGT_zero
    {K : ℕ} {a R g θ : ℝ} (ha : 0 < a) (hg : 0 < g) (hθ : 0 < θ)
    (hK : 0 < K) (hR : 0 < R) :
    Tendsto (fun x => roundFixedStateValue K a R x g θ) (𝓝[>] 0) atTop := by
  have hpow : Tendsto (fun x : ℝ => x ^ (-θ)) (𝓝[>] 0) atTop :=
    tendsto_rpow_neg_nhdsGT_zero (neg_lt_zero.mpr hθ)
  refine tendsto_atTop_mono' _ ?_ hpow
  filter_upwards [eventually_roundLeastLossFrom_roundDecayPlan_of_nhdsGT_zero
    ha hg hθ hK hR] with x hV
  exact roundFixedStateValue_initial_rpow_neg_le hg hK hV

/-- For fixed positive initial count, the maximal decay profile is feasible and
least-loss at every sufficiently large stock bound. -/
theorem eventually_roundLeastLossFrom_roundDecayPlan_of_stock_atTop
    {K : ℕ} {a x g θ : ℝ} (ha : 0 < a) (hg : 0 < g) (hθ : 0 < θ)
    (hx : 0 < x) (hK : 0 < K) :
    ∀ᶠ R in atTop, RoundLeastLossFrom K a R x g θ (roundDecayPlan K a x) := by
  filter_upwards [eventually_ge_atTop (x / a ^ (K - 1))] with R hR
  exact roundLeastLossFrom_roundDecayPlan ha hg hθ hx hK hR

/-- At large stock, the fixed-state value is eventually exactly the loss of the
maximal decay profile. -/
theorem eventually_roundFixedStateValue_eq_roundLoss_roundDecayPlan_of_stock_atTop
    {K : ℕ} {a x g θ : ℝ} (ha : 0 < a) (hg : 0 < g) (hθ : 0 < θ)
    (hx : 0 < x) (hK : 0 < K) :
    ∀ᶠ R in atTop, roundFixedStateValue K a R x g θ =
      roundLoss g θ K (roundDecayPlan K a x) := by
  filter_upwards [eventually_roundLeastLossFrom_roundDecayPlan_of_stock_atTop
    ha hg hθ hx hK] with R hV
  exact roundFixedStateValue_eq hV

/-- As the stock bound tends to infinity, the fixed-state value converges to
the loss of the maximal decay profile. -/
theorem tendsto_roundFixedStateValue_stock_atTop
    {K : ℕ} {a x g θ : ℝ} (ha : 0 < a) (hg : 0 < g) (hθ : 0 < θ)
    (hx : 0 < x) (hK : 0 < K) :
    Tendsto (fun R => roundFixedStateValue K a R x g θ) atTop
      (𝓝 (roundLoss g θ K (roundDecayPlan K a x))) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_roundFixedStateValue_eq_roundLoss_roundDecayPlan_of_stock_atTop
    ha hg hθ hx hK] with R hR
  exact hR.symm

/-- In two rounds, the step-limited value formula holds for every `a > 0`,
without the restriction `a < 1` used in the regime-split formula. -/
theorem roundFixedStateValue_two_eq_stepPlateau_of_le
    {a R x g θ : ℝ} (ha : 0 < a) (hg : 0 < g) (hθ : 0 < θ)
    (hx : 0 < x) (h : x ≤ a * R) :
    roundFixedStateValue 2 a R x g θ = (1 + g * a ^ θ) * x ^ (-θ) := by
  have hR' : x / a ≤ R := (div_le_iff₀ ha).2 (by simpa [mul_comm] using h)
  have hR : x / a ^ (2 - 1) ≤ R := by simpa using hR'
  rw [roundFixedStateValue_eq_roundLoss_roundDecayPlan ha hg hθ hx
    (by norm_num) hR]
  exact roundLoss_roundDecayPlan_two_eq ha hx

/-- The explicit two-round large-stock limit is the step-limited plateau
`(1 + g * a^θ) * x^(-θ)`. -/
theorem tendsto_roundFixedStateValue_two_stock_atTop
    {a x g θ : ℝ} (ha : 0 < a) (hg : 0 < g) (hθ : 0 < θ) (hx : 0 < x) :
    Tendsto (fun R => roundFixedStateValue 2 a R x g θ) atTop
      (𝓝 ((1 + g * a ^ θ) * x ^ (-θ))) := by
  have h := tendsto_roundFixedStateValue_stock_atTop (K := 2) ha hg hθ hx (by norm_num)
  rwa [roundLoss_roundDecayPlan_two_eq ha hx] at h

end SafeAgents.TwoRates
