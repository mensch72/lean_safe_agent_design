import Trial.Power.Axioms.TwoRatesPlanDynamics
import Trial.Power.Axioms.TwoRatesPlanStatics

/-!
# Strict horizon monotonicity of the canonical two-rates plan

The merged plan results establish convergence of every fixed plan date and
explicit geometric truncation bounds.  Here we prove that each fixed date of
the canonical optimal plan is strictly decreasing as the horizon grows:

* `roundOptimalPlan_lt_of_horizon_lt`: for `t < K < L`,
  `roundOptimalPlan L t < roundOptimalPlan K t`.
* `leastLoss_roundPlan_lt_of_horizon_lt`: the same strict decrease holds for
  every pair of least-loss plans on the two horizons.
* `roundOptimalPlanInf_lt_roundOptimalPlan_of_lt`: every finite-horizon value
  at a date inside the horizon lies strictly above the infinite-horizon limit.
* `dist_roundOptimalPlan_lt_of_horizon_lt`: consequently the absolute
  truncation error at a fixed date is strictly decreasing in the horizon.
-/

namespace SafeAgents.TwoRates

open Filter
open scoped Topology

/-- A positive-ratio geometric sum is strictly increasing in its length. -/
theorem geomSum_lt_of_pos_of_lt {r : ℝ} (hr : 0 < r) {K L : ℕ} (hKL : K < L) :
    geomSum r K < geomSum r L := by
  have h1 : geomSum r K < geomSum r (K + 1) := by
    rw [geomSum_succ]
    exact lt_add_of_pos_right _ (pow_pos hr K)
  exact lt_of_lt_of_le h1 (geomSum_mono hr.le (by omega))

/-- The fixed-ban stock normalisation strictly increases with the horizon once
the fixed ban length lies in the horizon. -/
theorem roundPeakD_lt_of_horizon_lt {a g θ : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hg0 : 0 < g) {s K L : ℕ} (hsK : s < K) (hKL : K < L) :
    roundPeakD K a g θ s < roundPeakD L a g θ s := by
  have hA : 0 < (1 - a) * roundBanRho a g θ s :=
    mul_pos (sub_pos.mpr ha1) (roundBanRho_pos ha0 ha1 hg0 s)
  have hg : geomSum (roundK g θ) (K - s - 1) <
      geomSum (roundK g θ) (L - s - 1) :=
    geomSum_lt_of_pos_of_lt (roundK_pos hg0) (by omega)
  have hmul := mul_lt_mul_of_pos_left hg hA
  unfold roundPeakD
  linarith

/-- A fixed-ban stock normalisation with a nonempty geometric tail is strictly
larger than one. -/
theorem one_lt_roundPeakD_of_stable {a g θ : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hg0 : 0 < g) {s K : ℕ} (hs : s + 1 < K) :
    1 < roundPeakD K a g θ s := by
  have hA : 0 < (1 - a) * roundBanRho a g θ s :=
    mul_pos (sub_pos.mpr ha1) (roundBanRho_pos ha0 ha1 hg0 s)
  have hpos : 0 < geomSum (roundK g θ) (K - s - 1) :=
    geomSum_pos_of_pos (roundK_pos hg0) (by omega)
  unfold roundPeakD
  exact lt_add_of_pos_right 1 (mul_pos hA hpos)

/-- The finite fixed-ban normalisation is strictly below its infinite-horizon
limit. -/
theorem roundPeakD_lt_roundPeakDInf_of_stable {a g θ : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hg0 : 0 < g) (hg1 : g < 1)
    (hθ : 0 < θ) {s K : ℕ} (hsK : s < K) :
    roundPeakD K a g θ s < roundPeakDInf a g θ s := by
  have h := roundPeakDInf_sub_roundPeakD_add_ban
    (a := a) (g := g) (θ := θ) hg0 hg1 hθ (K - s - 1) s
  have hK : K - s - 1 + s + 1 = K := by omega
  rw [hK] at h
  have hA : 0 < (1 - a) * roundBanRho a g θ s :=
    mul_pos (sub_pos.mpr ha1) (roundBanRho_pos ha0 ha1 hg0 s)
  have hpos : 0 < (1 - a) * roundBanRho a g θ s *
      (roundK g θ ^ (K - s - 1) / (1 - roundK g θ)) :=
    mul_pos hA (div_pos (pow_pos (roundK_pos hg0) _)
      (sub_pos.mpr (roundK_lt_one hg0 hg1 hθ)))
  linarith

/-- While the palette is capped at the last date, every in-horizon coordinate
of the canonical optimal plan is the pure geometric ban prefix. -/
theorem roundOptimalPlan_eq_cap {K t : ℕ} {a g θ R : ℝ}
    (hK : K - 1 ≤ roundFirstBanCrossing a g θ) (ht : t < K) :
    roundOptimalPlan K a g θ R t = a ^ (K - 1 - t) * R := by
  have hsK : K - 1 < K := by omega
  unfold roundOptimalPlan
  rw [roundOptimalBan_eq_cap_of_le hK]
  rw [roundBanCandV_of_ban (K := K) a g θ R (K - 1) ht (by omega)]
  have hD : roundPeakD K a g θ (K - 1) = 1 := by
    unfold roundPeakD
    have h0 : K - (K - 1) - 1 = 0 := by omega
    rw [h0, geomSum_zero, mul_zero, add_zero]
  rw [hD, div_one]

/-- Once the horizon exceeds the first negative crossing, every in-horizon
coordinate of the canonical optimal plan is a common weight times the inverse
finite stock normalisation. -/
theorem roundOptimalPlan_eq_stable {K t : ℕ} {a g θ R : ℝ}
    (hK : roundFirstBanCrossing a g θ < K) (ht : t < K) :
    roundOptimalPlan K a g θ R t =
      roundBanPlanWeight a g θ (roundFirstBanCrossing a g θ) t *
        (R / roundPeakD K a g θ (roundFirstBanCrossing a g θ)) := by
  unfold roundOptimalPlan
  rw [roundOptimalBan_eq_firstBanCrossing_of_lt hK]
  by_cases hts : t ≤ roundFirstBanCrossing a g θ
  · rw [roundBanCandV_of_ban (K := K) a g θ R
      (roundFirstBanCrossing a g θ) ht hts]
    unfold roundBanPlanWeight
    rw [if_pos hts]
  · have hst : roundFirstBanCrossing a g θ < t := by omega
    rw [roundBanCandV_of_tail (K := K) a g θ R
      (roundFirstBanCrossing a g θ) ht hst]
    unfold roundBanPlanWeight
    rw [if_neg hts]
    ring

/-- **Strict horizon monotonicity of the canonical optimal plan.**  Every date
inside the horizon has a strictly smaller canonical optimal count on every
strictly longer horizon. -/
theorem roundOptimalPlan_lt_of_horizon_lt {K L t : ℕ} {a g θ R : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hg0 : 0 < g) (hg1 : g < 1)
    (hθ : 0 < θ) (hR : 0 < R) (ht : t < K) (hKL : K < L) :
    roundOptimalPlan L a g θ R t < roundOptimalPlan K a g θ R t := by
  let s0 := roundFirstBanCrossing a g θ
  by_cases hKs : s0 < K
  · have hLs : s0 < L := lt_trans hKs hKL
    rw [roundOptimalPlan_eq_stable (a := a) (g := g) (θ := θ) (R := R)
        (K := L) (t := t) hLs (by omega),
      roundOptimalPlan_eq_stable (a := a) (g := g) (θ := θ) (R := R)
        (K := K) (t := t) hKs ht]
    have hD := roundPeakD_lt_of_horizon_lt (a := a) (g := g) (θ := θ)
      ha0 ha1 hg0 (s := roundFirstBanCrossing a g θ) hKs hKL
    have hDLpos : 0 < roundPeakD L a g θ (roundFirstBanCrossing a g θ) :=
      roundPeakD_pos (K := L) (a := a) (g := g) (θ := θ) ha0 ha1 hg0 _
    have hDKpos : 0 < roundPeakD K a g θ (roundFirstBanCrossing a g θ) :=
      roundPeakD_pos (K := K) (a := a) (g := g) (θ := θ) ha0 ha1 hg0 _
    have hdiv : R / roundPeakD L a g θ (roundFirstBanCrossing a g θ) <
        R / roundPeakD K a g θ (roundFirstBanCrossing a g θ) := by
      rw [div_lt_div_iff₀ hDLpos hDKpos]
      exact mul_lt_mul_of_pos_left hD hR
    have hw : 0 < roundBanPlanWeight a g θ
        (roundFirstBanCrossing a g θ) t :=
      roundBanPlanWeight_pos (a := a) (g := g) (θ := θ) ha0 ha1 hg0 _ t
    exact mul_lt_mul_of_pos_left hdiv hw
  · have hKle : K - 1 ≤ roundFirstBanCrossing a g θ := by omega
    rw [roundOptimalPlan_eq_cap (a := a) (g := g) (θ := θ) (R := R)
      (K := K) (t := t) hKle ht]
    by_cases hLcap : L - 1 ≤ roundFirstBanCrossing a g θ
    · rw [roundOptimalPlan_eq_cap (a := a) (g := g) (θ := θ) (R := R)
        (K := L) (t := t) hLcap (by omega)]
      exact mul_lt_mul_of_pos_right
        (pow_lt_pow_right_of_lt_one₀ ha0 ha1 (by omega)) hR
    · have hLstable : roundFirstBanCrossing a g θ < L := by omega
      rw [roundOptimalPlan_eq_stable (a := a) (g := g) (θ := θ) (R := R)
        (K := L) (t := t) hLstable (by omega)]
      have hts0 : t < roundFirstBanCrossing a g θ := by omega
      have hw : roundBanPlanWeight a g θ (roundFirstBanCrossing a g θ) t =
          a ^ (roundFirstBanCrossing a g θ - t) := by
        unfold roundBanPlanWeight
        rw [if_pos hts0.le]
      rw [hw]
      have hD1 : 1 < roundPeakD L a g θ (roundFirstBanCrossing a g θ) :=
        one_lt_roundPeakD_of_stable (a := a) (g := g) (θ := θ) ha0 ha1 hg0
          (s := roundFirstBanCrossing a g θ) (K := L) (by omega)
      have hDLpos : 0 < roundPeakD L a g θ (roundFirstBanCrossing a g θ) :=
        roundPeakD_pos (K := L) (a := a) (g := g) (θ := θ) ha0 ha1 hg0 _
      have hpowpos : 0 < a ^ (roundFirstBanCrossing a g θ - t) :=
        pow_pos ha0 _
      have hstep1 : a ^ (roundFirstBanCrossing a g θ - t) *
          (R / roundPeakD L a g θ (roundFirstBanCrossing a g θ)) <
          a ^ (roundFirstBanCrossing a g θ - t) * R := by
        apply mul_lt_mul_of_pos_left _ hpowpos
        rw [div_lt_iff₀ hDLpos]
        calc R = R * 1 := by ring
          _ < R * roundPeakD L a g θ (roundFirstBanCrossing a g θ) :=
            mul_lt_mul_of_pos_left hD1 hR
      have hstep2 : a ^ (roundFirstBanCrossing a g θ - t) * R <
          a ^ (K - 1 - t) * R :=
        mul_lt_mul_of_pos_right
          (pow_lt_pow_right_of_lt_one₀ ha0 ha1 (by omega)) hR
      exact lt_trans hstep1 hstep2

/-- Weak horizon monotonicity of every in-horizon plan date. -/
theorem roundOptimalPlan_le_of_horizon_le {K L t : ℕ} {a g θ R : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hg0 : 0 < g) (hg1 : g < 1)
    (hθ : 0 < θ) (hR : 0 < R) (ht : t < K) (hKL : K ≤ L) :
    roundOptimalPlan L a g θ R t ≤ roundOptimalPlan K a g θ R t := by
  rcases eq_or_lt_of_le hKL with rfl | hlt
  · exact le_rfl
  · exact (roundOptimalPlan_lt_of_horizon_lt
      (a := a) (g := g) (θ := θ) (R := R) ha0 ha1 hg0 hg1 hθ hR ht hlt).le

/-- Extending the horizon by one date strictly lowers every existing plan
coordinate. -/
theorem roundOptimalPlan_succ_lt {K t : ℕ} {a g θ R : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hg0 : 0 < g) (hg1 : g < 1)
    (hθ : 0 < θ) (hR : 0 < R) (ht : t < K) :
    roundOptimalPlan (K + 1) a g θ R t < roundOptimalPlan K a g θ R t :=
  roundOptimalPlan_lt_of_horizon_lt (a := a) (g := g) (θ := θ) (R := R)
    ha0 ha1 hg0 hg1 hθ hR ht (Nat.lt_succ_self K)

/-- The same strict horizon monotonicity holds for arbitrary least-loss plans
on the two horizons. -/
theorem leastLoss_roundPlan_lt_of_horizon_lt {K L t : ℕ} {a g θ R : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hg0 : 0 < g) (hg1 : g < 1)
    (hθ : 0 < θ) (hR : 0 < R) (hK : 1 ≤ K) (hKL : K < L)
    {V W : ℕ → ℝ} (hV : RoundPlan K a R V)
    (hVleast : ∀ U : ℕ → ℝ, RoundPlan K a R U →
      roundLoss g θ K V ≤ roundLoss g θ K U)
    (hW : RoundPlan L a R W)
    (hWleast : ∀ U : ℕ → ℝ, RoundPlan L a R U →
      roundLoss g θ L W ≤ roundLoss g θ L U)
    (ht : t < K) :
    W t < V t := by
  have hVeq := roundPlan_eq_roundBanCandV_optimalBan_of_leastLoss
    (K := K) (a := a) (g := g) (θ := θ) (R := R)
    ha0 ha1 hg0 hg1 hθ hR hK hV hVleast t (by omega)
  have hWeq := roundPlan_eq_roundBanCandV_optimalBan_of_leastLoss
    (K := L) (a := a) (g := g) (θ := θ) (R := R)
    ha0 ha1 hg0 hg1 hθ hR (by omega) hW hWleast t (by omega)
  have hV' : V t = roundOptimalPlan K a g θ R t := by
    rw [← hVeq]
    rfl
  have hW' : W t = roundOptimalPlan L a g θ R t := by
    rw [← hWeq]
    rfl
  rw [hW', hV']
  exact roundOptimalPlan_lt_of_horizon_lt (a := a) (g := g) (θ := θ) (R := R)
    ha0 ha1 hg0 hg1 hθ hR ht hKL

/-- Every in-horizon coordinate of a finite canonical optimal plan lies
strictly above its infinite-horizon limit. -/
theorem roundOptimalPlanInf_lt_roundOptimalPlan_of_lt {K t : ℕ} {a g θ R : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hg0 : 0 < g) (hg1 : g < 1)
    (hθ : 0 < θ) (hR : 0 < R) (ht : t < K) :
    roundOptimalPlanInf a g θ R t < roundOptimalPlan K a g θ R t := by
  have hstrict : roundOptimalPlan (K + 1) a g θ R t <
      roundOptimalPlan K a g θ R t :=
    roundOptimalPlan_succ_lt (a := a) (g := g) (θ := θ) (R := R)
      ha0 ha1 hg0 hg1 hθ hR ht
  have hlim : roundOptimalPlanInf a g θ R t ≤
      roundOptimalPlan (K + 1) a g θ R t := by
    apply le_of_tendsto
      (tendsto_roundOptimalPlan_date (a := a) (g := g) (θ := θ) (R := R)
        ha0 ha1 hg0 hg1 hθ t)
    filter_upwards [eventually_ge_atTop (K + 1)] with L hL
    rcases eq_or_lt_of_le hL with rfl | hlt
    · exact le_rfl
    · exact (roundOptimalPlan_lt_of_horizon_lt (a := a) (g := g) (θ := θ)
        (R := R) ha0 ha1 hg0 hg1 hθ hR (by omega) hlt).le
  exact lt_of_le_of_lt hlim hstrict

/-- **Strict monotonicity of the plan truncation error in the horizon.**  At a
fixed date, the distance between the finite canonical optimal plan and its
infinite-horizon limit is strictly decreasing as the horizon grows. -/
theorem dist_roundOptimalPlan_lt_of_horizon_lt {K L t : ℕ} {a g θ R : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hg0 : 0 < g) (hg1 : g < 1)
    (hθ : 0 < θ) (hR : 0 < R) (ht : t < K) (hKL : K < L) :
    dist (roundOptimalPlan L a g θ R t) (roundOptimalPlanInf a g θ R t) <
      dist (roundOptimalPlan K a g θ R t) (roundOptimalPlanInf a g θ R t) := by
  have hInfL : roundOptimalPlanInf a g θ R t <
      roundOptimalPlan L a g θ R t :=
    roundOptimalPlanInf_lt_roundOptimalPlan_of_lt (a := a) (g := g) (θ := θ)
      (R := R) ha0 ha1 hg0 hg1 hθ hR (by omega)
  have hInfK : roundOptimalPlanInf a g θ R t <
      roundOptimalPlan K a g θ R t :=
    roundOptimalPlanInf_lt_roundOptimalPlan_of_lt (a := a) (g := g) (θ := θ)
      (R := R) ha0 ha1 hg0 hg1 hθ hR ht
  have hLK : roundOptimalPlan L a g θ R t < roundOptimalPlan K a g θ R t :=
    roundOptimalPlan_lt_of_horizon_lt (a := a) (g := g) (θ := θ) (R := R)
      ha0 ha1 hg0 hg1 hθ hR ht hKL
  rw [Real.dist_eq, Real.dist_eq,
    abs_of_pos (sub_pos.mpr hInfL), abs_of_pos (sub_pos.mpr hInfK)]
  linarith

end SafeAgents.TwoRates
