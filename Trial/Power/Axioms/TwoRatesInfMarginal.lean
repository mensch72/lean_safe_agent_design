import Trial.Power.Axioms.TwoRatesOptimalHorizonStatics
import Trial.Power.Axioms.TwoRatesGeneralOptimality
import Trial.Power.Axioms.TwoRatesPlanStatics

/-!
# Marginal certificates at the unbounded horizon

The finite canonical plans converge pointwise to `roundOptimalPlanInf`.  Since a
cumulative marginal value is a finite sum, it also converges at every fixed date.
This file transfers the finite complementary-slackness inequalities to that limit
and isolates the resulting infinite-horizon price certificate.  The budget
identity remains a finite-horizon statement; the declarations here concern the
marginal price and dominance conditions, not a new infinite-sum budget assumption.
-/

namespace SafeAgents.TwoRates

open Finset Filter
open scoped Topology

/-- Cumulative marginal values are continuous under pointwise convergence of
profiles with a positive limit. -/
theorem tendsto_roundMarginal_of_pointwise {V : ℕ → ℕ → ℝ} {W : ℕ → ℝ}
    {a g θ : ℝ} (hV : ∀ t, Tendsto (fun K => V K t) atTop (nhds (W t)))
    (hW : ∀ t, 0 < W t) (s : ℕ) :
    Tendsto (fun K => roundMarginal a g θ (V K) s) atTop
      (nhds (roundMarginal a g θ W s)) := by
  unfold roundMarginal
  apply tendsto_finsetSum (Finset.range (s + 1))
  intro j _hj
  exact ((hV j).rpow_const (Or.inl (ne_of_gt (hW j)))).const_mul
    (g ^ j * a ^ (s - j))

/-- Dated use is continuous under pointwise convergence of profiles. -/
theorem tendsto_roundUse_of_pointwise {V : ℕ → ℕ → ℝ} {W : ℕ → ℝ} {a : ℝ}
    (hV : ∀ t, Tendsto (fun K => V K t) atTop (nhds (W t))) (t : ℕ) :
    Tendsto (fun K => roundUse a (V K) t) atTop
      (nhds (roundUse a W t)) := by
  unfold roundUse
  exact (hV t).sub ((hV (t + 1)).const_mul a)

/-- Every coordinate of the explicit infinite initial-ban profile is positive. -/
theorem roundBanCandVInf_pos {a g θ R : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hg0 : 0 < g) (hg1 : g < 1)
    (hθ : 0 < θ) (hR : 0 < R) (s t : ℕ) :
    0 < roundBanCandVInf a g θ R s t := by
  have hD := roundPeakDInf_pos (a := a) (g := g) (θ := θ)
    ha0 ha1 hg0 hg1 hθ s
  have hC : 0 < R / roundPeakDInf a g θ s := div_pos hR hD
  by_cases hts : t ≤ s
  · simp only [roundBanCandVInf, ite_eq_left hts]
    exact mul_pos (pow_pos ha0 _) hC
  · simp only [roundBanCandVInf, ite_eq_right hts]
    exact mul_pos
      (mul_pos (roundBanRho_pos (θ := θ) ha0 ha1 hg0 s) hC)
      (pow_pos (roundK_pos hg0) _)

/-- Every coordinate of the canonical infinite optimal profile is positive. -/
theorem roundOptimalPlanInf_pos {a g θ R : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hg0 : 0 < g) (hg1 : g < 1)
    (hθ : 0 < θ) (hR : 0 < R) (t : ℕ) :
    0 < roundOptimalPlanInf a g θ R t := by
  exact roundBanCandVInf_pos ha0 ha1 hg0 hg1 hθ hR
    (roundFirstBanCrossing a g θ) t

/-- The cumulative marginals of the canonical finite optimal plans converge
at each fixed date. -/
theorem tendsto_roundMarginal_optimalPlan {a g θ R : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hg0 : 0 < g) (hg1 : g < 1)
    (hθ : 0 < θ) (hR : 0 < R) (s : ℕ) :
    Tendsto
      (fun K : ℕ => roundMarginal a g θ (roundOptimalPlan K a g θ R) s)
      atTop (nhds (roundMarginal a g θ (roundOptimalPlanInf a g θ R) s)) := by
  exact tendsto_roundMarginal_of_pointwise
    (fun t => tendsto_roundOptimalPlan_date ha0 ha1 hg0 hg1 hθ t)
    (roundOptimalPlanInf_pos ha0 ha1 hg0 hg1 hθ hR) s

/-- Dated use of the canonical finite optimal plans converges at each fixed date. -/
theorem tendsto_roundUse_optimalPlan {a g θ R : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hg0 : 0 < g) (hg1 : g < 1)
    (hθ : 0 < θ) (t : ℕ) :
    Tendsto (fun K : ℕ => roundUse a (roundOptimalPlan K a g θ R) t) atTop
      (nhds (roundUse a (roundOptimalPlanInf a g θ R) t)) := by
  exact tendsto_roundUse_of_pointwise
    (fun u => tendsto_roundOptimalPlan_date ha0 ha1 hg0 hg1 hθ u) t

/-- The ban-prefix formula for the infinite profile. -/
theorem roundBanCandVInf_of_ban {a g θ R : ℝ} (s t : ℕ) (hts : t ≤ s) :
    roundBanCandVInf a g θ R s t =
      a ^ (s - t) * (R / roundPeakDInf a g θ s) := by
  simp only [roundBanCandVInf, ite_eq_left hts]

/-- The geometric-tail formula for the infinite profile. -/
theorem roundBanCandVInf_of_tail {a g θ R : ℝ} (s t : ℕ) (hst : s < t) :
    roundBanCandVInf a g θ R s t =
      roundBanRho a g θ s * (R / roundPeakDInf a g θ s) *
        roundK g θ ^ (t - s - 1) := by
  simp only [roundBanCandVInf, ite_eq_right (not_le.mpr hst)]

/-- The count at the first possible active date of the infinite profile. -/
theorem roundBanCandVInf_at_s {a g θ R : ℝ} (s : ℕ) :
    roundBanCandVInf a g θ R s s = R / roundPeakDInf a g θ s := by
  rw [roundBanCandVInf_of_ban s s le_rfl]
  simp

/-- Use vanishes strictly before the initial ban of the infinite profile. -/
theorem roundUse_roundBanCandVInf_of_ban {a g θ R : ℝ} {s t : ℕ}
    (hts : t < s) :
    roundUse a (roundBanCandVInf a g θ R s) t = 0 := by
  unfold roundUse
  rw [roundBanCandVInf_of_ban s t (le_of_lt hts),
    roundBanCandVInf_of_ban s (t + 1) (by omega)]
  rw [show s - t = (s - (t + 1)) + 1 by omega, pow_succ']
  ring

/-- The exact use at the first possible active date of the infinite profile. -/
theorem roundUse_roundBanCandVInf_at_s {a g θ R : ℝ} (s : ℕ) :
    roundUse a (roundBanCandVInf a g θ R s) s =
      (1 - a * roundBanRho a g θ s) * (R / roundPeakDInf a g θ s) := by
  unfold roundUse
  rw [roundBanCandVInf_at_s,
    roundBanCandVInf_of_tail s (s + 1) (by omega)]
  rw [show s + 1 - s - 1 = 0 by omega, pow_zero, mul_one]
  ring

/-- A negative crossing makes the first active use of the infinite profile
strictly positive. -/
theorem roundUse_roundBanCandVInf_at_s_pos {a g θ R : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hg0 : 0 < g) (hg1 : g < 1)
    (hθ : 0 < θ) (hR : 0 < R) {s : ℕ} (hD : roundBanD a g θ s < 0) :
    0 < roundUse a (roundBanCandVInf a g θ R s) s := by
  rw [roundUse_roundBanCandVInf_at_s]
  have hρ := roundBanRho_lt_inv_of_roundBanD_neg ha0 ha1 hg0 hθ hD
  have hDpos := roundPeakDInf_pos (a := a) (g := g) (θ := θ)
    ha0 ha1 hg0 hg1 hθ s
  exact mul_pos (sub_pos.mpr hρ) (div_pos hR hDpos)

/-- The exact use on the geometric tail of the infinite profile. -/
theorem roundUse_roundBanCandVInf_of_tail {a g θ R : ℝ} {s t : ℕ}
    (hst : s < t) :
    roundUse a (roundBanCandVInf a g θ R s) t =
      (1 - a * roundK g θ) *
        (roundBanRho a g θ s * (R / roundPeakDInf a g θ s) *
          roundK g θ ^ (t - s - 1)) := by
  unfold roundUse
  rw [roundBanCandVInf_of_tail s t hst,
    roundBanCandVInf_of_tail s (t + 1) (by omega)]
  rw [show t + 1 - s - 1 = (t - s - 1) + 1 by omega, pow_succ]
  ring

/-- Use is strictly positive everywhere strictly after the initial ban. -/
theorem roundUse_roundBanCandVInf_of_tail_pos {a g θ R : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hg0 : 0 < g) (hg1 : g < 1)
    (hθ : 0 < θ) (hR : 0 < R) {s t : ℕ} (hst : s < t) :
    0 < roundUse a (roundBanCandVInf a g θ R s) t := by
  rw [roundUse_roundBanCandVInf_of_tail hst]
  have hk0 := roundK_pos (g := g) (θ := θ) hg0
  have hk1 := roundK_lt_one hg0 hg1 hθ
  have hak : a * roundK g θ < 1 := by
    have h := mul_lt_mul_of_pos_right ha1 hk0
    simp only [one_mul] at h
    exact h.trans hk1
  have hρ := roundBanRho_pos (θ := θ) ha0 ha1 hg0 s
  have hD := roundPeakDInf_pos (a := a) (g := g) (θ := θ)
    ha0 ha1 hg0 hg1 hθ s
  exact mul_pos (sub_pos.mpr hak)
    (mul_pos (mul_pos hρ (div_pos hR hD)) (pow_pos hk0 _))

/-- The first negative crossing is an active date of the canonical infinite
optimal profile. -/
theorem roundUse_optimalPlanInf_firstBanCrossing_pos {a g θ R : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hg0 : 0 < g) (hg1 : g < 1)
    (hθ : 0 < θ) (hR : 0 < R) :
    0 < roundUse a (roundOptimalPlanInf a g θ R)
      (roundFirstBanCrossing a g θ) := by
  have hD := (roundFirstBanCrossing_spec
    (exists_roundBanD_neg ha0 ha1 hg0 hg1 hθ)).1
  exact roundUse_roundBanCandVInf_at_s_pos ha0 ha1 hg0 hg1 hθ hR hD

/-- Marginal dominance at every active date of an infinite profile. -/
def RoundMarginalDominanceInf (a g θ : ℝ) (V : ℕ → ℝ) : Prop :=
  ∀ s, 0 < roundUse a V s →
    ∀ t, roundMarginal a g θ V t ≤ roundMarginal a g θ V s

/-- The price and complementary-slackness part of an infinite-horizon
marginal certificate.  No infinite budget sum is assumed here. -/
def RoundMarginalPriceCertificateInf (a g θ : ℝ) (V : ℕ → ℝ) (lam : ℝ) : Prop :=
  0 ≤ lam ∧ (∀ t, roundMarginal a g θ V t ≤ lam) ∧
    (∀ t, 0 < roundUse a V t → roundMarginal a g θ V t = lam)

/-- The canonical infinite optimal profile inherits marginal dominance from
the finite canonical certificates. -/
theorem roundOptimalPlanInf_marginalDominance {a g θ R : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hg0 : 0 < g) (hg1 : g < 1)
    (hθ : 0 < θ) (hR : 0 < R) :
    RoundMarginalDominanceInf a g θ (roundOptimalPlanInf a g θ R) := by
  intro s hs t
  apply le_of_tendsto_of_tendsto
    (tendsto_roundMarginal_optimalPlan ha0 ha1 hg0 hg1 hθ hR t)
    (tendsto_roundMarginal_optimalPlan ha0 ha1 hg0 hg1 hθ hR s)
  have hUse := (tendsto_roundUse_optimalPlan ha0 ha1 hg0 hg1 hθ s).eventually
    (eventually_gt_nhds hs)
  filter_upwards [hUse, eventually_ge_atTop (max (s + 1) (t + 1))] with K hKpos hK
  have hsK : s < K := by omega
  have htK : t < K := by omega
  have hK1 : 1 ≤ K := by omega
  have hcert := roundBanCandV_optimalBan_marginalCertificate
    (K := K) (a := a) (g := g) (θ := θ) (R := R)
    ha0 ha1 hg0 hg1 hθ hR hK1
  have hcert' : RoundMarginalCertificate K a R g θ
      (roundOptimalPlan K a g θ R)
      (roundMarginal a g θ (roundOptimalPlan K a g θ R)
        (roundOptimalBan K a g θ)) := by
    simpa only [roundOptimalPlan] using hcert
  have heq := hcert'.2.2.2 s hsK hKpos
  have hle := hcert'.2.2.1 t htK
  rw [← heq] at hle
  exact hle

/-- The canonical infinite optimal profile has a marginal price certificate,
with price equal to its cumulative marginal at the first negative crossing. -/
theorem roundOptimalPlanInf_marginalPriceCertificate {a g θ R : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hg0 : 0 < g) (hg1 : g < 1)
    (hθ : 0 < θ) (hR : 0 < R) :
    RoundMarginalPriceCertificateInf a g θ (roundOptimalPlanInf a g θ R)
      (roundMarginal a g θ (roundOptimalPlanInf a g θ R)
        (roundFirstBanCrossing a g θ)) := by
  have hs := roundUse_optimalPlanInf_firstBanCrossing_pos
    ha0 ha1 hg0 hg1 hθ hR
  have hdom := roundOptimalPlanInf_marginalDominance
    ha0 ha1 hg0 hg1 hθ hR
  have hpos : 0 < roundMarginal a g θ (roundOptimalPlanInf a g θ R)
      (roundFirstBanCrossing a g θ) := by
    apply roundMarginal_pos (K := roundFirstBanCrossing a g θ + 1) ha0 hg0
    · intro u _hu
      exact roundOptimalPlanInf_pos ha0 ha1 hg0 hg1 hθ hR u
    · omega
  refine ⟨hpos.le, ?_, ?_⟩
  · intro t
    exact hdom (roundFirstBanCrossing a g θ) hs t
  · intro t ht
    exact le_antisymm (hdom (roundFirstBanCrossing a g θ) hs t)
      (hdom t ht (roundFirstBanCrossing a g θ))

/-- Two infinite marginal price certificates for the same profile have the
same price whenever the profile has an active date. -/
theorem roundMarginalPriceCertificateInf_unique {a g θ : ℝ} {V : ℕ → ℝ}
    {lam mu : ℝ} {s : ℕ} (hs : 0 < roundUse a V s)
    (hlam : RoundMarginalPriceCertificateInf a g θ V lam)
    (hmu : RoundMarginalPriceCertificateInf a g θ V mu) : lam = mu := by
  exact (hlam.2.2 s hs).symm.trans (hmu.2.2 s hs)

/-- Two finite marginal certificates for the same feasible plan have the same
price when the stock is nonzero, since both prices multiply the stock to the
same loss. -/
theorem roundMarginalCertificate_price_unique {K : ℕ} {a R g θ : ℝ}
    {V : ℕ → ℝ} {lam mu : ℝ} (hV : RoundPlan K a R V) (hR : R ≠ 0)
    (hlam : RoundMarginalCertificate K a R g θ V lam)
    (hmu : RoundMarginalCertificate K a R g θ V mu) : lam = mu := by
  have h₁ := roundMarginalCertificate_loss_eq hV hlam
  have h₂ := roundMarginalCertificate_loss_eq hV hmu
  exact mul_right_cancel₀ hR (h₁.symm.trans h₂)

end SafeAgents.TwoRates
