import Trial.Power.Axioms.PlanHorizonMonotonicity
import Trial.Power.Axioms.TwoRatesOptimalHorizonTruncation

/-!
# Strict horizon dynamics of the canonical ban and optimal value

The canonical ban is weakly monotone in the horizon, but its strict behaviour
has an exact threshold: it grows precisely until the horizon reaches the first
negative crossing.  The optimal loss and power also have strictly decreasing
truncation errors, not merely convergent ones.
-/

namespace SafeAgents.TwoRates

open scoped Topology

/-- **Exact strict-growth threshold for the canonical ban.**  On positive
horizons `K < L`, the ban strictly lengthens exactly when `K` has not yet passed
the first negative crossing. -/
theorem roundOptimalBan_lt_of_horizon_lt_iff {K L : ℕ} (a g θ : ℝ)
    (hK : 0 < K) (hKL : K < L) :
    roundOptimalBan K a g θ < roundOptimalBan L a g θ ↔
      K ≤ roundFirstBanCrossing a g θ := by
  by_cases hKs : roundFirstBanCrossing a g θ < K
  · have hLs : roundFirstBanCrossing a g θ < L := hKs.trans hKL
    rw [roundOptimalBan_eq_firstBanCrossing_of_lt hKs,
      roundOptimalBan_eq_firstBanCrossing_of_lt hLs]
    omega
  · have hKcap : K - 1 ≤ roundFirstBanCrossing a g θ := by omega
    rw [roundOptimalBan_eq_cap_of_le hKcap]
    by_cases hLcap : L - 1 ≤ roundFirstBanCrossing a g θ
    · rw [roundOptimalBan_eq_cap_of_le hLcap]
      omega
    · have hLs : roundFirstBanCrossing a g θ < L := by omega
      rw [roundOptimalBan_eq_firstBanCrossing_of_lt hLs]
      omega

/-- Once the shorter positive horizon has passed the first negative crossing,
lengthening the horizon leaves the canonical ban unchanged. -/
theorem roundOptimalBan_eq_of_horizon_le_of_crossing_lt {K L : ℕ} {a g θ : ℝ}
    (_hK : 0 < K) (hKL : K ≤ L) (hKs : roundFirstBanCrossing a g θ < K) :
    roundOptimalBan K a g θ = roundOptimalBan L a g θ := by
  have hLs : roundFirstBanCrossing a g θ < L := hKs.trans_le hKL
  rw [roundOptimalBan_eq_firstBanCrossing_of_lt hKs,
    roundOptimalBan_eq_firstBanCrossing_of_lt hLs]

/-- The finite-horizon optimal loss is positive. -/
theorem roundOptimalLoss_pos {K : ℕ} {a g θ R : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hg0 : 0 < g) (hg1 : g < 1)
    (hθ : 0 < θ) (hR : 0 < R) (hK : 0 < K) :
    0 < roundOptimalLoss K a g θ R := by
  have hV := (roundOptimalPlan_leastLoss (K := K) (a := a) (g := g)
    (θ := θ) (R := R) ha0 ha1 hg0 hg1 hθ hR (by omega)).1
  exact roundLoss_pos hg0 hK hV.2.1

/-- **Strict horizon monotonicity of canonical optimal long-term power.**
Lengthening the horizon strictly lowers the optimal power. -/
theorem roundOptimalL_lt_of_horizon_lt {K L : ℕ} {a g θ R : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hg0 : 0 < g) (hg1 : g < 1)
    (hθ : 0 < θ) (hR : 0 < R) (hK : 0 < K) (hKL : K < L) :
    roundOptimalL L a g θ R < roundOptimalL K a g θ R := by
  have hV := roundOptimalPlan_leastLoss (K := K) (a := a) (g := g)
    (θ := θ) (R := R) ha0 ha1 hg0 hg1 hθ hR (by omega)
  have hW := roundOptimalPlan_leastLoss (K := L) (a := a) (g := g)
    (θ := θ) (R := R) ha0 ha1 hg0 hg1 hθ hR (by omega)
  exact roundLeastLoss_roundL_lt_of_horizon_lt ha1.le hK hKL hg0
    hV.1 hV.2 hW.1

/-- Lengthening the horizon weakly lowers canonical optimal long-term power. -/
theorem roundOptimalL_anti_of_horizon_le {K L : ℕ} {a g θ R : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hg0 : 0 < g) (hg1 : g < 1)
    (hθ : 0 < θ) (hR : 0 < R) (hK : 0 < K) (hKL : K ≤ L) :
    roundOptimalL L a g θ R ≤ roundOptimalL K a g θ R := by
  rcases eq_or_lt_of_le hKL with rfl | hlt
  · exact le_rfl
  · exact (roundOptimalL_lt_of_horizon_lt ha0 ha1 hg0 hg1 hθ hR hK hlt).le

/-- Every positive finite-horizon optimal power lies strictly above its
infinite-horizon limit. -/
theorem roundOptimalLInf_lt_roundOptimalL {K : ℕ} {a g θ R : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hg0 : 0 < g) (hg1 : g < 1)
    (hθ : 0 < θ) (hR : 0 < R) (hK : 0 < K) :
    roundOptimalLInf a g θ R < roundOptimalL K a g θ R := by
  have hpos := roundOptimalLoss_pos ha0 ha1 hg0 hg1 hθ hR hK
  have hloss := roundOptimalLoss_lt_roundOptimalLossInf
    ha0 ha1 hg0 hg1 hθ hR hK
  simp only [roundOptimalL, roundL, roundOptimalLInf, neg_lt_neg_iff]
  exact Real.logb_lt_logb (by norm_num) hpos hloss

/-- The infinite-horizon optimal power is a strict lower bound approached from
above by every finite-horizon optimum. -/
theorem roundOptimalLInf_le_roundOptimalL {K : ℕ} {a g θ R : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hg0 : 0 < g) (hg1 : g < 1)
    (hθ : 0 < θ) (hR : 0 < R) (hK : 0 < K) :
    roundOptimalLInf a g θ R ≤ roundOptimalL K a g θ R :=
  (roundOptimalLInf_lt_roundOptimalL ha0 ha1 hg0 hg1 hθ hR hK).le

/-- **The optimal-loss truncation error strictly decreases in the horizon.** -/
theorem roundOptimalLossInf_sub_roundOptimalLoss_lt_of_horizon_lt
    {K L : ℕ} {a g θ R : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hg0 : 0 < g) (hg1 : g < 1)
    (hθ : 0 < θ) (hR : 0 < R) (hK : 0 < K) (hKL : K < L) :
    roundOptimalLossInf a g θ R - roundOptimalLoss L a g θ R <
      roundOptimalLossInf a g θ R - roundOptimalLoss K a g θ R := by
  have h := roundOptimalLoss_lt_of_horizon_lt ha0 ha1 hg0 hg1 hθ hR hK hKL
  linarith

/-- The absolute distance from the finite optimal loss to its limit strictly
decreases in the horizon. -/
theorem dist_roundOptimalLoss_lt_of_horizon_lt {K L : ℕ} {a g θ R : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hg0 : 0 < g) (hg1 : g < 1)
    (hθ : 0 < θ) (hR : 0 < R) (hK : 0 < K) (hKL : K < L) :
    dist (roundOptimalLoss L a g θ R) (roundOptimalLossInf a g θ R) <
      dist (roundOptimalLoss K a g θ R) (roundOptimalLossInf a g θ R) := by
  have hL := (roundOptimalLoss_lt_roundOptimalLossInf
    ha0 ha1 hg0 hg1 hθ hR (hK.trans hKL)).le
  have hK' := (roundOptimalLoss_lt_roundOptimalLossInf
    ha0 ha1 hg0 hg1 hθ hR hK).le
  rw [Real.dist_eq, Real.dist_eq,
    abs_of_nonpos (sub_nonpos.mpr hL), abs_of_nonpos (sub_nonpos.mpr hK')]
  have h := roundOptimalLossInf_sub_roundOptimalLoss_lt_of_horizon_lt
    ha0 ha1 hg0 hg1 hθ hR hK hKL
  linarith

/-- **The relative optimal-loss truncation error strictly decreases in the
horizon.**  The normalising infinite-horizon loss is fixed and positive. -/
theorem roundOptimalLoss_relativeTruncation_lt_of_horizon_lt
    {K L : ℕ} {a g θ R : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hg0 : 0 < g) (hg1 : g < 1)
    (hθ : 0 < θ) (hR : 0 < R) (hK : 0 < K) (hKL : K < L) :
    (roundOptimalLossInf a g θ R - roundOptimalLoss L a g θ R) /
        roundOptimalLossInf a g θ R <
      (roundOptimalLossInf a g θ R - roundOptimalLoss K a g θ R) /
        roundOptimalLossInf a g θ R := by
  rw [div_eq_mul_inv, div_eq_mul_inv]
  exact mul_lt_mul_of_pos_right
    (roundOptimalLossInf_sub_roundOptimalLoss_lt_of_horizon_lt
      ha0 ha1 hg0 hg1 hθ hR hK hKL)
    (inv_pos.mpr (roundOptimalLossInf_pos ha0 ha1 hg0 hg1 hθ hR))

/-- **The optimal-power truncation error strictly decreases in the horizon.** -/
theorem dist_roundOptimalL_lt_of_horizon_lt {K L : ℕ} {a g θ R : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hg0 : 0 < g) (hg1 : g < 1)
    (hθ : 0 < θ) (hR : 0 < R) (hK : 0 < K) (hKL : K < L) :
    dist (roundOptimalL L a g θ R) (roundOptimalLInf a g θ R) <
      dist (roundOptimalL K a g θ R) (roundOptimalLInf a g θ R) := by
  have hInfL := roundOptimalLInf_lt_roundOptimalL
    ha0 ha1 hg0 hg1 hθ hR (hK.trans hKL)
  have hInfK := roundOptimalLInf_lt_roundOptimalL
    ha0 ha1 hg0 hg1 hθ hR hK
  have hLK := roundOptimalL_lt_of_horizon_lt ha0 ha1 hg0 hg1 hθ hR hK hKL
  rw [Real.dist_eq, Real.dist_eq,
    abs_of_pos (sub_pos.mpr hInfL), abs_of_pos (sub_pos.mpr hInfK)]
  linarith

end SafeAgents.TwoRates
