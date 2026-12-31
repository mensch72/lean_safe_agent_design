import Trial.Power.Axioms.PlanLossAccounting

/-!
# Optimal-price coupling to coordinates on the canonical active tail

The marginal-loss accounting in `PlanLossAccounting` attributes loss to dated
stock use.  This file proves a complementary identity for the **ordinary**
discounted loss: beyond the canonical ban, each coordinate's discounted
marginal weight is `(1 - a)` times the optimal price.  Multiplying by the
coordinate and summing therefore expresses the ordinary discounted suffix loss
as the optimal price times an explicit sum of plan coordinates.
-/

namespace SafeAgents.TwoRates.PlanPriceCoordinateAccounting

open Finset

/-- The canonical optimal loss is the cumulative marginal at the optimal ban
date times the stock.  This is the price coupling used below, written without
a division. -/
theorem roundOptimalLoss_eq_optimalBan_marginal_mul_stock
    {K : ℕ} {a g θ R : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hg0 : 0 < g) (hg1 : g < 1)
    (hθ : 0 < θ) (hR : 0 < R) (hK : 1 ≤ K) :
    roundOptimalLoss K a g θ R =
      roundMarginal a g θ (roundOptimalPlan K a g θ R)
        (roundOptimalBan K a g θ) * R := by
  have hplan := (roundOptimalPlan_leastLoss
    (K := K) (a := a) (g := g) (θ := θ) (R := R)
    ha0 ha1 hg0 hg1 hθ hR hK).1
  have hcert : RoundMarginalCertificate K a R g θ
      (roundOptimalPlan K a g θ R)
      (roundMarginal a g θ (roundOptimalPlan K a g θ R)
        (roundOptimalBan K a g θ)) := by
    simpa only [roundOptimalPlan] using
      (roundBanCandV_optimalBan_marginalCertificate
        (K := K) (a := a) (g := g) (θ := θ) (R := R)
        ha0 ha1 hg0 hg1 hθ hR hK)
  exact roundMarginalCertificate_loss_eq hplan hcert

/-- On every date after the canonical ban, the discounted marginal coordinate
weight is exactly `(1 - a)` times the optimal price `loss / R`. -/
theorem roundOptimalPlan_tail_weight_eq_price_mul_one_sub_a
    {K : ℕ} {a g θ R : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hg0 : 0 < g) (hg1 : g < 1)
    (hθ : 0 < θ) (hR : 0 < R) (hK : 1 ≤ K)
    (hs1 : roundOptimalBan K a g θ + 1 < K)
    {t : ℕ} (hst : roundOptimalBan K a g θ + 1 ≤ t) (htK : t < K) :
    g ^ t * (roundOptimalPlan K a g θ R t) ^ (-(θ + 1)) =
      (1 - a) * (roundOptimalLoss K a g θ R / R) := by
  let s := roundOptimalBan K a g θ
  have hsK : s < K := (roundOptimalBan_spec ha0 ha1 hg0 hg1 hθ hK).1
  have hprice : roundMarginal a g θ (roundOptimalPlan K a g θ R) s =
      roundOptimalLoss K a g θ R / R := by
    simp only [s]
    rw [roundOptimalLoss_eq_optimalBan_marginal_mul_stock
      ha0 ha1 hg0 hg1 hθ hR hK]
    field_simp [hR.ne']
  calc
    g ^ t * (roundOptimalPlan K a g θ R t) ^ (-(θ + 1)) =
        g ^ (s + 1) * (roundOptimalPlan K a g θ R (s + 1)) ^ (-(θ + 1)) := by
      simpa only [s, roundOptimalPlan] using
        (roundBanCandV_tail_weight (K := K) (s := s) (u := t)
          (a := a) (g := g) (θ := θ) (R := R)
          ha0 ha1 hg0 hθ hR hs1 hst htK)
    _ = (1 - a) * roundMarginal a g θ (roundOptimalPlan K a g θ R) s := by
      simpa only [s, roundOptimalPlan] using
        (roundBanCandV_weight_at_succ (K := K) (s := s)
          (a := a) (g := g) (θ := θ) (R := R)
          ha0 ha1 hg0 hθ hR hsK hs1)
    _ = (1 - a) * (roundOptimalLoss K a g θ R / R) := by rw [hprice]

/-- Multiplying the active-tail weight law by its positive plan coordinate
gives the corresponding ordinary discounted loss term. -/
theorem roundOptimalPlan_tail_loss_term_eq_price_mul_coordinate
    {K : ℕ} {a g θ R : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hg0 : 0 < g) (hg1 : g < 1)
    (hθ : 0 < θ) (hR : 0 < R) (hK : 1 ≤ K)
    (hs1 : roundOptimalBan K a g θ + 1 < K)
    {t : ℕ} (hst : roundOptimalBan K a g θ + 1 ≤ t) (htK : t < K) :
    g ^ t * (roundOptimalPlan K a g θ R t) ^ (-θ) =
      ((1 - a) * (roundOptimalLoss K a g θ R / R)) *
        roundOptimalPlan K a g θ R t := by
  have hpos : 0 < roundOptimalPlan K a g θ R t :=
    (roundOptimalPlan_leastLoss (K := K) (a := a) (g := g) (θ := θ) (R := R)
      ha0 ha1 hg0 hg1 hθ hR hK).1.2.1 t htK
  have hpow : (roundOptimalPlan K a g θ R t) ^ (-(θ + 1)) *
      roundOptimalPlan K a g θ R t =
      (roundOptimalPlan K a g θ R t) ^ (-θ) := by
    have hadd := Real.rpow_add hpos (-(θ + 1)) 1
    have hexp : -(θ + 1) + 1 = -θ := by ring
    rw [hexp, Real.rpow_one] at hadd
    exact hadd.symm
  calc
    g ^ t * (roundOptimalPlan K a g θ R t) ^ (-θ) =
        (g ^ t * (roundOptimalPlan K a g θ R t) ^ (-(θ + 1))) *
          roundOptimalPlan K a g θ R t := by rw [← hpow]; ring
    _ = ((1 - a) * (roundOptimalLoss K a g θ R / R)) *
          roundOptimalPlan K a g θ R t := by
      rw [roundOptimalPlan_tail_weight_eq_price_mul_one_sub_a
        ha0 ha1 hg0 hg1 hθ hR hK hs1 hst htK]

/-- **Ordinary suffix-loss accounting by plan coordinates.**  After the
canonical ban date, the discounted loss is the prefix loss plus `(1 - a)` times
the optimal price times the sum of the remaining coordinates.  This is not the
marginal-use decomposition: no dated stock-use factors occur here. -/
theorem roundOptimalLoss_eq_prefix_add_price_mul_tail_coordinates
    {K : ℕ} {a g θ R : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hg0 : 0 < g) (hg1 : g < 1)
    (hθ : 0 < θ) (hR : 0 < R) (hK : 1 ≤ K)
    (hs1 : roundOptimalBan K a g θ + 1 < K) :
    roundOptimalLoss K a g θ R =
      roundLoss g θ (roundOptimalBan K a g θ + 1) (roundOptimalPlan K a g θ R) +
        (1 - a) * (roundOptimalLoss K a g θ R / R) *
          ∑ t ∈ Finset.Ico (roundOptimalBan K a g θ + 1) K,
            roundOptimalPlan K a g θ R t := by
  let s := roundOptimalBan K a g θ
  let V := roundOptimalPlan K a g θ R
  have hsK : s + 1 ≤ K := by omega
  have hsplit : roundOptimalLoss K a g θ R =
      roundLoss g θ (s + 1) V +
        ∑ t ∈ Finset.Ico (s + 1) K, g ^ t * V t ^ (-θ) := by
    unfold roundOptimalLoss roundLoss
    exact (Finset.sum_range_add_sum_Ico
      (fun t => g ^ t * V t ^ (-θ)) hsK).symm
  calc
    roundOptimalLoss K a g θ R =
        roundLoss g θ (s + 1) V +
          ∑ t ∈ Finset.Ico (s + 1) K, g ^ t * V t ^ (-θ) := hsplit
    _ = roundLoss g θ (s + 1) V +
          ∑ t ∈ Finset.Ico (s + 1) K,
            ((1 - a) * (roundOptimalLoss K a g θ R / R)) * V t := by
      congr 1
      apply Finset.sum_congr rfl
      intro t ht
      have ht' := Finset.mem_Ico.mp ht
      exact roundOptimalPlan_tail_loss_term_eq_price_mul_coordinate
        ha0 ha1 hg0 hg1 hθ hR hK hs1 ht'.1 ht'.2
    _ = roundLoss g θ (s + 1) V +
        (1 - a) * (roundOptimalLoss K a g θ R / R) *
          ∑ t ∈ Finset.Ico (s + 1) K, V t := by rw [Finset.mul_sum]

/-- The same identity in suffix form: restarting the discount clock at the
first post-ban date multiplies the remaining loss by `g ^ (s + 1)`, and that
scaled ordinary suffix loss is exactly the price-coordinate sum. -/
theorem roundOptimalPlan_scaled_suffix_loss_eq_price_mul_tail_coordinates
    {K : ℕ} {a g θ R : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hg0 : 0 < g) (hg1 : g < 1)
    (hθ : 0 < θ) (hR : 0 < R) (hK : 1 ≤ K)
    (hs1 : roundOptimalBan K a g θ + 1 < K) :
    g ^ (roundOptimalBan K a g θ + 1) *
        roundLoss g θ (K - (roundOptimalBan K a g θ + 1))
          (roundSuffix (roundOptimalBan K a g θ + 1) (roundOptimalPlan K a g θ R)) =
      (1 - a) * (roundOptimalLoss K a g θ R / R) *
        ∑ t ∈ Finset.Ico (roundOptimalBan K a g θ + 1) K,
          roundOptimalPlan K a g θ R t := by
  have hsplit := roundLoss_add_roundSuffix g θ
    (K := K) (t := roundOptimalBan K a g θ + 1) (by omega)
    (roundOptimalPlan K a g θ R)
  have hmain := roundOptimalLoss_eq_prefix_add_price_mul_tail_coordinates
    ha0 ha1 hg0 hg1 hθ hR hK hs1
  change roundLoss g θ K (roundOptimalPlan K a g θ R) = _ at hsplit
  change roundLoss g θ K (roundOptimalPlan K a g θ R) = _ at hmain
  linarith

end SafeAgents.TwoRates.PlanPriceCoordinateAccounting
