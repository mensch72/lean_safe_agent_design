import Trial.Power.Axioms.TwoRatesHorizonTruncation

/-!
# Geometric truncation for the canonical two-rates optimum

The fixed-ban estimate applies verbatim to the canonical optimal value once
the horizon passes the first negative crossing.  We also extract an
epsilon-optimal finite-horizon plan, with its finite-horizon optimality and
its distance from the infinite-horizon value both explicit.
-/

namespace SafeAgents.TwoRates

open Filter
open scoped Topology

/-- On positive horizons, the canonical optimal loss is monotone and converges
to the explicit infinite-horizon optimal loss. -/
theorem monotone_roundOptimalLoss_succ_and_tendsto {a g θ R : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hg0 : 0 < g) (hg1 : g < 1)
    (hθ : 0 < θ) (hR : 0 < R) :
    Monotone (fun K : ℕ => roundOptimalLoss (K + 1) a g θ R) ∧
      Tendsto (fun K : ℕ => roundOptimalLoss (K + 1) a g θ R) atTop
        (nhds (roundOptimalLossInf a g θ R)) := by
  constructor
  · intro K L hKL
    exact roundOptimalLoss_mono_of_horizon_le ha0 ha1 hg0 hg1 hθ hR
      (Nat.zero_lt_succ K) (Nat.add_le_add_right hKL 1)
  · exact (tendsto_add_atTop_iff_nat
      (f := fun K : ℕ => roundOptimalLoss K a g θ R) 1).mpr
        (tendsto_roundOptimalLoss ha0 ha1 hg0 hg1 hθ hR)

/-- The canonical optimal value on the shifted horizon `N + s₀ + 1` has the
same explicit geometric truncation bound as the fixed-ban candidate at `s₀`. -/
theorem roundOptimalLossInf_sub_roundOptimalLoss_add_firstBanCrossing_le
    {N : ℕ} {a g θ R : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hg0 : 0 < g) (hg1 : g < 1)
    (hθ : 0 < θ) (hR : 0 < R) :
    roundOptimalLossInf a g θ R -
        roundOptimalLoss (N + roundFirstBanCrossing a g θ + 1) a g θ R ≤
      roundBanTruncationConst a g θ R (roundFirstBanCrossing a g θ) *
        roundK g θ ^ N := by
  simpa only [roundOptimalLossInf, roundOptimalLoss, roundOptimalPlan,
    roundOptimalBan_add_firstBanCrossing] using
    (roundBanCandVLossInf_sub_roundLoss_add_ban_le
      (N := N) (s := roundFirstBanCrossing a g θ) (a := a) (g := g)
      (θ := θ) (R := R) ha0 ha1 hg0 hg1 hθ hR)

/-- Explicit geometric error bound for the canonical optimal value on every
horizon beyond the first negative crossing. -/
theorem roundOptimalLossInf_sub_roundOptimalLoss_le_geometric
    {K : ℕ} {a g θ R : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hg0 : 0 < g) (hg1 : g < 1)
    (hθ : 0 < θ) (hR : 0 < R)
    (hK : roundFirstBanCrossing a g θ < K) :
    roundOptimalLossInf a g θ R - roundOptimalLoss K a g θ R ≤
      roundBanTruncationConst a g θ R (roundFirstBanCrossing a g θ) *
        roundK g θ ^ (K - roundFirstBanCrossing a g θ - 1) := by
  have h := roundOptimalLossInf_sub_roundOptimalLoss_add_firstBanCrossing_le
    (N := K - roundFirstBanCrossing a g θ - 1) (a := a) (g := g)
    (θ := θ) (R := R) ha0 ha1 hg0 hg1 hθ hR
  have hhorizon : K - roundFirstBanCrossing a g θ - 1 +
      roundFirstBanCrossing a g θ + 1 = K := by omega
  rwa [hhorizon] at h

/-- The geometric estimate also bounds the absolute distance between the
finite and infinite canonical optimal values. -/
theorem dist_roundOptimalLoss_le_geometric {K : ℕ} {a g θ R : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hg0 : 0 < g) (hg1 : g < 1)
    (hθ : 0 < θ) (hR : 0 < R)
    (hK : roundFirstBanCrossing a g θ < K) :
    dist (roundOptimalLoss K a g θ R) (roundOptimalLossInf a g θ R) ≤
      roundBanTruncationConst a g θ R (roundFirstBanCrossing a g θ) *
        roundK g θ ^ (K - roundFirstBanCrossing a g θ - 1) := by
  have hfin : roundOptimalLoss K a g θ R ≤ roundOptimalLossInf a g θ R :=
    roundOptimalLoss_le_roundOptimalLossInf ha0 ha1 hg0 hg1 hθ hR (by omega)
  rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hfin)]
  simpa only [neg_sub] using
    (roundOptimalLossInf_sub_roundOptimalLoss_le_geometric
      ha0 ha1 hg0 hg1 hθ hR hK)

/-- For every positive tolerance there is a finite-horizon plan which is
exactly optimal on its horizon and whose value is within that tolerance of
the infinite-horizon optimum.  The proof chooses a geometric tail smaller
than the tolerance. -/
theorem exists_epsilon_optimal_roundPlan {a g θ R ε : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hg0 : 0 < g) (hg1 : g < 1)
    (hθ : 0 < θ) (hR : 0 < R) (hε : 0 < ε) :
    ∃ K : ℕ, ∃ W : ℕ → ℝ, 1 ≤ K ∧ RoundPlan K a R W ∧
      (∀ U : ℕ → ℝ, RoundPlan K a R U →
        roundLoss g θ K W ≤ roundLoss g θ K U) ∧
      dist (roundLoss g θ K W) (roundOptimalLossInf a g θ R) < ε := by
  have hC : 0 < roundBanTruncationConst a g θ R
      (roundFirstBanCrossing a g θ) :=
    roundBanTruncationConst_pos ha0 ha1 hg0 hg1 hθ hR _
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (div_pos hε hC)
    (roundK_lt_one hg0 hg1 hθ)
  have hCN : roundBanTruncationConst a g θ R
      (roundFirstBanCrossing a g θ) * roundK g θ ^ N < ε := by
    calc
      roundBanTruncationConst a g θ R (roundFirstBanCrossing a g θ) *
          roundK g θ ^ N <
        roundBanTruncationConst a g θ R (roundFirstBanCrossing a g θ) *
          (ε / roundBanTruncationConst a g θ R
            (roundFirstBanCrossing a g θ)) :=
        mul_lt_mul_of_pos_left hN hC
      _ = ε := by field_simp
  let K := N + roundFirstBanCrossing a g θ + 1
  let W := roundOptimalPlan K a g θ R
  have hK : 1 ≤ K := by
    dsimp [K]
    omega
  have hopt := roundOptimalPlan_leastLoss (K := K) (a := a) (g := g)
    (θ := θ) (R := R) ha0 ha1 hg0 hg1 hθ hR hK
  refine ⟨K, W, hK, hopt.1, ?_, ?_⟩
  · intro U hU
    exact hopt.2 U hU
  · change dist (roundOptimalLoss K a g θ R)
      (roundOptimalLossInf a g θ R) < ε
    have hsK : roundFirstBanCrossing a g θ < K := by
      dsimp [K]
      omega
    have hdist := dist_roundOptimalLoss_le_geometric (K := K) (a := a)
      (g := g) (θ := θ) (R := R) ha0 ha1 hg0 hg1 hθ hR hsK
    have hexp : K - roundFirstBanCrossing a g θ - 1 = N := by
      dsimp [K]
      omega
    rw [hexp] at hdist
    exact hdist.trans_lt hCN

end SafeAgents.TwoRates
