import Trial.Power.Axioms.PlanResidualAccounting
import Trial.Power.Axioms.TwoRatesGeneralOptimality

/-!
# Loss accounting by dated stock use

The ordinary prefix/suffix decomposition splits the discounted loss sum by
dates.  This file proves a complementary decomposition: summation by parts
writes the whole loss as the sum over dates of cumulative marginal value times
dated stock use.  At a least-loss plan, complementary slackness makes every
such contribution equal to the common price `loss / R` times dated use.  We
then obtain exact prefix and residual-stock accounting for the canonical plan.
These marginal contributions are not the ordinary discounted suffix loss.
-/

namespace SafeAgents.TwoRates.PlanLossAccounting

open Finset
open SafeAgents.TwoRates.PlanResidualAccounting

/-- The part of the loss attributed to stock used at date `s` by summation by
parts. -/
noncomputable def roundMarginalLossContribution (a g θ : ℝ) (V : ℕ → ℝ) (s : ℕ) : ℝ :=
  roundMarginal a g θ V s * roundUse a V s

/-- **Loss decomposition by dated use.**  For every feasible plan, the loss is
exactly the sum of its cumulative-marginal/date-use contributions. -/
theorem roundLoss_eq_sum_roundMarginalLossContribution
    {K : ℕ} {a R g θ : ℝ} {V : ℕ → ℝ} (hV : RoundPlan K a R V) :
    roundLoss g θ K V =
      ∑ s ∈ Finset.range K, roundMarginalLossContribution a g θ V s := by
  let Z : ℕ → ℝ := fun _ => 0
  have hw := roundWeightedUse_eq_weightedCounts (K := K) (a := a) (g := g)
    (θ := θ) (V := V) (W := Z) hV.1 rfl
  have hw' : (∑ s ∈ Finset.range K,
      roundMarginal a g θ V s * roundUse a V s) =
      ∑ t ∈ Finset.range K, g ^ t * V t ^ (-(θ + 1)) * V t := by
    simpa [roundUse, Z] using hw
  calc
    roundLoss g θ K V =
        ∑ t ∈ Finset.range K, g ^ t * V t ^ (-(θ + 1)) * V t := by
      unfold roundLoss
      apply Finset.sum_congr rfl
      intro t ht
      have hpos : 0 < V t := hV.2.1 t (Finset.mem_range.mp ht)
      have hpow : V t ^ (-(θ + 1)) * V t = V t ^ (-θ) := by
        have hadd := Real.rpow_add hpos (-(θ + 1)) 1
        have hexp : -(θ + 1) + 1 = -θ := by ring
        rw [hexp, Real.rpow_one] at hadd
        exact hadd.symm
      rw [← hpow]
      ring
    _ = ∑ s ∈ Finset.range K, roundMarginalLossContribution a g θ V s := by
      exact hw'.symm

/-- Loss conservation between the marginal-use contributions before and after
an arbitrary cut. -/
theorem roundLoss_eq_prefix_add_residual_roundMarginalLossContribution
    {K n : ℕ} {a R g θ : ℝ} {V : ℕ → ℝ}
    (hV : RoundPlan K a R V) (hnK : n ≤ K) :
    roundLoss g θ K V =
      (∑ s ∈ Finset.range n, roundMarginalLossContribution a g θ V s) +
        ∑ s ∈ Finset.Ico n K, roundMarginalLossContribution a g θ V s := by
  rw [roundLoss_eq_sum_roundMarginalLossContribution hV]
  exact (Finset.sum_range_add_sum_Ico
    (roundMarginalLossContribution a g θ V) hnK).symm

/-- Complementary slackness in pointwise form, including zero-use dates. -/
theorem roundMarginalLossContribution_eq_loss_div_mul_use_of_leastLoss
    {K : ℕ} {a R g θ : ℝ} {V : ℕ → ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hg0 : 0 < g) (hg1 : g < 1)
    (hθ : 0 < θ) (hR : 0 < R) (hK : 1 ≤ K)
    (hV : RoundPlan K a R V)
    (hleast : ∀ W : ℕ → ℝ, RoundPlan K a R W →
      roundLoss g θ K V ≤ roundLoss g θ K W)
    {s : ℕ} (hsK : s < K) :
    roundMarginalLossContribution a g θ V s =
      (roundLoss g θ K V / R) * roundUse a V s := by
  by_cases huse : 0 < roundUse a V s
  · unfold roundMarginalLossContribution
    rw [roundMarginal_eq_loss_div_of_leastLoss
      ha0 ha1 hg0 hg1 hθ hR hK hV hleast hsK huse]
  · have hnonneg : 0 ≤ roundUse a V s :=
      sub_nonneg.mpr (hV.2.2.1 s hsK)
    have hzero : roundUse a V s = 0 :=
      le_antisymm (le_of_not_gt huse) hnonneg
    unfold roundMarginalLossContribution
    rw [hzero, mul_zero, mul_zero]

/-- Prefix marginal-use contributions are the optimal price times prefix stock
use. -/
theorem roundPrefix_roundMarginalLossContribution_eq_loss_div_mul_prefixUse
    {K n : ℕ} {a R g θ : ℝ} {V : ℕ → ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hg0 : 0 < g) (hg1 : g < 1)
    (hθ : 0 < θ) (hR : 0 < R) (hK : 1 ≤ K)
    (hV : RoundPlan K a R V)
    (hleast : ∀ W : ℕ → ℝ, RoundPlan K a R W →
      roundLoss g θ K V ≤ roundLoss g θ K W)
    (hnK : n ≤ K) :
    (∑ s ∈ Finset.range n, roundMarginalLossContribution a g θ V s) =
      (roundLoss g θ K V / R) * roundPrefixUse a V n := by
  unfold roundPrefixUse
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s hs
  exact roundMarginalLossContribution_eq_loss_div_mul_use_of_leastLoss
    ha0 ha1 hg0 hg1 hθ hR hK hV hleast
    (lt_of_lt_of_le (Finset.mem_range.mp hs) hnK)

/-- Residual marginal-use contributions are the optimal price times residual
stock.  This is an accounting identity for the contributions defined above,
not an identification with the ordinarily discounted suffix loss. -/
theorem roundResidual_roundMarginalLossContribution_eq_loss_div_mul_residualStock
    {K n : ℕ} {a R g θ : ℝ} {V : ℕ → ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hg0 : 0 < g) (hg1 : g < 1)
    (hθ : 0 < θ) (hR : 0 < R) (hK : 1 ≤ K)
    (hV : RoundPlan K a R V)
    (hleast : ∀ W : ℕ → ℝ, RoundPlan K a R W →
      roundLoss g θ K V ≤ roundLoss g θ K W)
    (hnK : n ≤ K) :
    (∑ s ∈ Finset.Ico n K, roundMarginalLossContribution a g θ V s) =
      (roundLoss g θ K V / R) * roundResidualStock R a V n := by
  calc
    (∑ s ∈ Finset.Ico n K, roundMarginalLossContribution a g θ V s) =
        ∑ s ∈ Finset.Ico n K,
          (roundLoss g θ K V / R) * roundUse a V s := by
      apply Finset.sum_congr rfl
      intro s hs
      apply roundMarginalLossContribution_eq_loss_div_mul_use_of_leastLoss
        ha0 ha1 hg0 hg1 hθ hR hK hV hleast
      exact (Finset.mem_Ico.mp hs).2
    _ = (roundLoss g θ K V / R) * ∑ s ∈ Finset.Ico n K, roundUse a V s := by
      rw [Finset.mul_sum]
    _ = (roundLoss g θ K V / R) * roundResidualStock R a V n := by
      unfold roundResidualStock
      congr 1
      have hsplit := roundPrefixUse_add_sum_Ico a V hnK
      have htotal : roundTotalUse a K V = R :=
        roundTotalUse_eq_of_leastLoss hV hleast hθ hg0 hR (by omega)
      have hprefixK : roundPrefixUse a V K = R := by
        rw [roundPrefixUse_eq_roundTotalUse, htotal]
      rw [hprefixK] at hsplit
      linarith

/-- Canonical-plan prefix accounting, with the price written using
`roundOptimalLoss`. -/
theorem roundOptimalPlan_prefix_roundMarginalLossContribution_accounting
    {K n : ℕ} {a g θ R : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hg0 : 0 < g) (hg1 : g < 1)
    (hθ : 0 < θ) (hR : 0 < R) (hK : 1 ≤ K) (hnK : n ≤ K) :
    (∑ s ∈ Finset.range n, roundMarginalLossContribution a g θ
      (roundOptimalPlan K a g θ R) s) =
      (roundOptimalLoss K a g θ R / R) *
        roundPrefixUse a (roundOptimalPlan K a g θ R) n := by
  have hopt := roundOptimalPlan_leastLoss
    (K := K) (a := a) (g := g) (θ := θ) (R := R)
    ha0 ha1 hg0 hg1 hθ hR hK
  have hleast : ∀ W : ℕ → ℝ, RoundPlan K a R W →
      roundLoss g θ K (roundOptimalPlan K a g θ R) ≤ roundLoss g θ K W := by
    intro W hW
    simpa only [roundOptimalLoss] using hopt.2 W hW
  simpa only [roundOptimalLoss] using
    (roundPrefix_roundMarginalLossContribution_eq_loss_div_mul_prefixUse
      (K := K) (n := n) (a := a) (R := R) (g := g) (θ := θ)
      (V := roundOptimalPlan K a g θ R)
      ha0 ha1 hg0 hg1 hθ hR hK hopt.1 hleast hnK)

/-- Canonical-plan residual-stock accounting for marginal loss contributions. -/
theorem roundOptimalPlan_residual_roundMarginalLossContribution_accounting
    {K n : ℕ} {a g θ R : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hg0 : 0 < g) (hg1 : g < 1)
    (hθ : 0 < θ) (hR : 0 < R) (hK : 1 ≤ K) (hnK : n ≤ K) :
    (∑ s ∈ Finset.Ico n K, roundMarginalLossContribution a g θ
      (roundOptimalPlan K a g θ R) s) =
      (roundOptimalLoss K a g θ R / R) *
        roundResidualStock R a (roundOptimalPlan K a g θ R) n := by
  have hopt := roundOptimalPlan_leastLoss
    (K := K) (a := a) (g := g) (θ := θ) (R := R)
    ha0 ha1 hg0 hg1 hθ hR hK
  have hleast : ∀ W : ℕ → ℝ, RoundPlan K a R W →
      roundLoss g θ K (roundOptimalPlan K a g θ R) ≤ roundLoss g θ K W := by
    intro W hW
    simpa only [roundOptimalLoss] using hopt.2 W hW
  simpa only [roundOptimalLoss] using
    (roundResidual_roundMarginalLossContribution_eq_loss_div_mul_residualStock
      (K := K) (n := n) (a := a) (R := R) (g := g) (θ := θ)
      (V := roundOptimalPlan K a g θ R)
      ha0 ha1 hg0 hg1 hθ hR hK hopt.1 hleast hnK)

/-- **Canonical loss conservation at an arbitrary stock-accounting cut.**  The
optimal loss is the sum of the price times stock already used and the price
times stock still residual. -/
theorem roundOptimalLoss_eq_price_prefixUse_add_price_residualStock
    {K n : ℕ} {a g θ R : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hg0 : 0 < g) (hg1 : g < 1)
    (hθ : 0 < θ) (hR : 0 < R) (hK : 1 ≤ K) (hnK : n ≤ K) :
    roundOptimalLoss K a g θ R =
      (roundOptimalLoss K a g θ R / R) *
          roundPrefixUse a (roundOptimalPlan K a g θ R) n +
        (roundOptimalLoss K a g θ R / R) *
          roundResidualStock R a (roundOptimalPlan K a g θ R) n := by
  have hopt := roundOptimalPlan_leastLoss
    (K := K) (a := a) (g := g) (θ := θ) (R := R)
    ha0 ha1 hg0 hg1 hθ hR hK
  calc
    roundOptimalLoss K a g θ R =
        (∑ s ∈ Finset.range n, roundMarginalLossContribution a g θ
          (roundOptimalPlan K a g θ R) s) +
        ∑ s ∈ Finset.Ico n K, roundMarginalLossContribution a g θ
          (roundOptimalPlan K a g θ R) s := by
      simpa only [roundOptimalLoss] using
        (roundLoss_eq_prefix_add_residual_roundMarginalLossContribution
          (K := K) (n := n) (a := a) (R := R) (g := g) (θ := θ)
          (V := roundOptimalPlan K a g θ R) hopt.1 hnK)
    _ = (roundOptimalLoss K a g θ R / R) *
          roundPrefixUse a (roundOptimalPlan K a g θ R) n +
        (roundOptimalLoss K a g θ R / R) *
          roundResidualStock R a (roundOptimalPlan K a g θ R) n := by
      rw [roundOptimalPlan_prefix_roundMarginalLossContribution_accounting
        ha0 ha1 hg0 hg1 hθ hR hK hnK,
        roundOptimalPlan_residual_roundMarginalLossContribution_accounting
        ha0 ha1 hg0 hg1 hθ hR hK hnK]

end SafeAgents.TwoRates.PlanLossAccounting
