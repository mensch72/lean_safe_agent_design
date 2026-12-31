import Trial.Power.Axioms.TwoRatesOptimalBan
import Trial.Power.Axioms.TwoRatesHorizonTail

/-!
# The unbounded-horizon limit of the optimal two-rates round plan

The first negative crossing of `roundBanD` is independent of the horizon.
Consequently the canonical optimal ban stabilises as soon as the horizon passes
that crossing. On the shifted horizons `N + s₀ + 1`, the finite optimal loss
therefore is the fixed-ban candidate loss, whose limit is already explicit.
Uniqueness of least-loss plans upgrades the candidate's pointwise limit to every
sequence of least-loss plans.
-/

namespace SafeAgents.TwoRates

open Filter
open scoped Topology

/-- Once the horizon is larger than the first negative crossing, truncation at
the last date no longer changes the canonical optimal ban. -/
theorem roundOptimalBan_eq_firstBanCrossing_of_lt {a g θ : ℝ} {K : ℕ}
    (hK : roundFirstBanCrossing a g θ < K) :
    roundOptimalBan K a g θ = roundFirstBanCrossing a g θ := by
  unfold roundOptimalBan
  rw [min_eq_left]
  omega

/-- On every horizon `N + s₀ + 1`, the canonical optimal ban is exactly the
first negative crossing `s₀`. -/
theorem roundOptimalBan_add_firstBanCrossing {a g θ : ℝ} (N : ℕ) :
    roundOptimalBan (N + roundFirstBanCrossing a g θ + 1) a g θ =
      roundFirstBanCrossing a g θ := by
  apply roundOptimalBan_eq_firstBanCrossing_of_lt
  omega

/-- Along the shifted horizons, the candidate at the first negative crossing is
itself a least-loss plan. In particular its loss is the finite-horizon optimal
value. -/
theorem roundBanCandV_add_firstBanCrossing_leastLoss {a g θ R : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hg0 : 0 < g) (hg1 : g < 1)
    (hθ : 0 < θ) (hR : 0 < R) (N : ℕ) :
    RoundPlan (N + roundFirstBanCrossing a g θ + 1) a R
        (roundBanCandV (N + roundFirstBanCrossing a g θ + 1) a g θ R
          (roundFirstBanCrossing a g θ)) ∧
      ∀ W : ℕ → ℝ,
        RoundPlan (N + roundFirstBanCrossing a g θ + 1) a R W →
          roundLoss g θ (N + roundFirstBanCrossing a g θ + 1)
              (roundBanCandV (N + roundFirstBanCrossing a g θ + 1) a g θ R
                (roundFirstBanCrossing a g θ)) ≤
            roundLoss g θ (N + roundFirstBanCrossing a g θ + 1) W := by
  have h := roundBanCandV_optimalBan_leastLoss
    (K := N + roundFirstBanCrossing a g θ + 1) ha0 ha1 hg0 hg1 hθ hR (by omega)
  rwa [roundOptimalBan_add_firstBanCrossing] at h

/-- The finite optimal loss on horizon `N + s₀ + 1` is exactly the fixed-ban
candidate loss at `s₀`. -/
theorem roundLoss_optimalBan_add_firstBanCrossing {a g θ R : ℝ} (N : ℕ) :
    roundLoss g θ (N + roundFirstBanCrossing a g θ + 1)
        (roundBanCandV (N + roundFirstBanCrossing a g θ + 1) a g θ R
          (roundOptimalBan (N + roundFirstBanCrossing a g θ + 1) a g θ)) =
      roundLoss g θ (N + roundFirstBanCrossing a g θ + 1)
        (roundBanCandV (N + roundFirstBanCrossing a g θ + 1) a g θ R
          (roundFirstBanCrossing a g θ)) := by
  rw [roundOptimalBan_add_firstBanCrossing]

/-- Every fixed date of the fixed-ban candidate converges on the horizons
`N + s + 1`. Unlike `tendsto_roundBanCandV_date`, no extra `t` is added to the
horizon; the tail formula is used only eventually, once the date lies inside
the horizon. -/
theorem tendsto_roundBanCandV_add_ban_date {a g θ R : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hg0 : 0 < g) (hg1 : g < 1)
    (hθ : 0 < θ) (s t : ℕ) :
    Tendsto (fun N : ℕ =>
      roundBanCandV (N + s + 1) a g θ R s t) atTop
      (nhds (roundBanCandVInf a g θ R s t)) := by
  have hD := tendsto_roundPeakD_add_ban (a := a) (g := g) (θ := θ)
    hg0 hg1 hθ s
  have hDinf := roundPeakDInf_pos (a := a) (g := g) (θ := θ)
    ha0 ha1 hg0 hg1 hθ s
  have hC : Tendsto (fun N : ℕ => R / roundPeakD (N + s + 1) a g θ s) atTop
      (nhds (R / roundPeakDInf a g θ s)) :=
    tendsto_const_nhds.div hD hDinf.ne'
  unfold roundBanCandVInf
  by_cases hts : t ≤ s
  · rw [ite_eq_left hts]
    have hpre := hC.const_mul (a ^ (s - t))
    apply hpre.congr
    intro N
    exact (roundBanCandV_of_ban a g θ R s (by omega) hts).symm
  · rw [ite_eq_right hts]
    have hst : s < t := by omega
    have htail := (hC.const_mul (roundBanRho a g θ s)).mul_const
      (roundK g θ ^ (t - s - 1))
    apply htail.congr'
    filter_upwards [eventually_ge_atTop t] with N hN
    exact (roundBanCandV_of_tail a g θ R s (by omega) hst).symm

/-- The finite-horizon optimal loss converges to the explicit infinite-horizon
loss at the first negative crossing. -/
theorem tendsto_roundLoss_optimalBan_add_firstBanCrossing {a g θ R : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hg0 : 0 < g) (hg1 : g < 1)
    (hθ : 0 < θ) (hR : 0 < R) :
    Tendsto (fun N : ℕ =>
      roundLoss g θ (N + roundFirstBanCrossing a g θ + 1)
        (roundBanCandV (N + roundFirstBanCrossing a g θ + 1) a g θ R
          (roundOptimalBan (N + roundFirstBanCrossing a g θ + 1) a g θ))) atTop
      (nhds (roundBanCandVLossInf a g θ R (roundFirstBanCrossing a g θ))) := by
  simpa only [roundOptimalBan_add_firstBanCrossing] using
    (tendsto_roundLoss_roundBanCandV_add_ban (a := a) (g := g) (θ := θ) (R := R)
      ha0 ha1 hg0 hg1 hθ hR (roundFirstBanCrossing a g θ))

/-- The finite-horizon optimal long-term power converges to minus the logarithm
of the explicit infinite-horizon optimal loss. -/
theorem tendsto_roundL_optimalBan_add_firstBanCrossing {a g θ R : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hg0 : 0 < g) (hg1 : g < 1)
    (hθ : 0 < θ) (hR : 0 < R) :
    Tendsto (fun N : ℕ =>
      roundL g θ (N + roundFirstBanCrossing a g θ + 1)
        (roundBanCandV (N + roundFirstBanCrossing a g θ + 1) a g θ R
          (roundOptimalBan (N + roundFirstBanCrossing a g θ + 1) a g θ))) atTop
      (nhds (-Real.logb 2
        (roundBanCandVLossInf a g θ R (roundFirstBanCrossing a g θ)))) := by
  simpa only [roundOptimalBan_add_firstBanCrossing] using
    (tendsto_roundL_roundBanCandV_add_ban (a := a) (g := g) (θ := θ) (R := R)
      ha0 ha1 hg0 hg1 hθ hR (roundFirstBanCrossing a g θ))

/-- The canonical optimal plans converge pointwise to the explicit infinite
plan at the first negative crossing. -/
theorem tendsto_roundBanCandV_optimalBan_add_firstBanCrossing_date {a g θ R : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hg0 : 0 < g) (hg1 : g < 1)
    (hθ : 0 < θ) (t : ℕ) :
    Tendsto (fun N : ℕ =>
      roundBanCandV (N + roundFirstBanCrossing a g θ + 1) a g θ R
        (roundOptimalBan (N + roundFirstBanCrossing a g θ + 1) a g θ) t) atTop
      (nhds (roundBanCandVInf a g θ R (roundFirstBanCrossing a g θ) t)) := by
  simpa only [roundOptimalBan_add_firstBanCrossing] using
    (tendsto_roundBanCandV_add_ban_date (a := a) (g := g) (θ := θ) (R := R)
      ha0 ha1 hg0 hg1 hθ (roundFirstBanCrossing a g θ) t)

/-- Every sequence of least-loss plans on the shifted horizons converges
pointwise to the same explicit infinite-horizon plan. Values outside each
finite horizon are irrelevant: uniqueness applies eventually at every fixed
date. -/
theorem tendsto_leastLoss_roundPlan_add_firstBanCrossing_date {a g θ R : ℝ}
    {W : ℕ → ℕ → ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hg0 : 0 < g) (hg1 : g < 1)
    (hθ : 0 < θ) (hR : 0 < R)
    (hW : ∀ N : ℕ, RoundPlan (N + roundFirstBanCrossing a g θ + 1) a R (W N))
    (hWleast : ∀ (N : ℕ) (U : ℕ → ℝ),
      RoundPlan (N + roundFirstBanCrossing a g θ + 1) a R U →
        roundLoss g θ (N + roundFirstBanCrossing a g θ + 1) (W N) ≤
          roundLoss g θ (N + roundFirstBanCrossing a g θ + 1) U)
    (t : ℕ) :
    Tendsto (fun N : ℕ => W N t) atTop
      (nhds (roundBanCandVInf a g θ R (roundFirstBanCrossing a g θ) t)) := by
  have hcoords (N : ℕ) :
      ∀ t ≤ N + roundFirstBanCrossing a g θ + 1,
        roundBanCandV (N + roundFirstBanCrossing a g θ + 1) a g θ R
            (roundOptimalBan (N + roundFirstBanCrossing a g θ + 1) a g θ) t =
          W N t :=
    roundPlan_eq_roundBanCandV_optimalBan_of_leastLoss
      ha0 ha1 hg0 hg1 hθ hR (by omega) (hW N) (hWleast N)
  have hlim := tendsto_roundBanCandV_optimalBan_add_firstBanCrossing_date
    (a := a) (g := g) (θ := θ) (R := R) ha0 ha1 hg0 hg1 hθ t
  apply hlim.congr'
  filter_upwards [eventually_ge_atTop t] with N hN
  exact hcoords N t (by omega)

end SafeAgents.TwoRates
