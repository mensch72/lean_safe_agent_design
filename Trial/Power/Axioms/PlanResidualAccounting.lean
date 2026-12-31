import Trial.Power.Axioms.PlanPrefixAccounting
import Trial.Power.Axioms.PlanCumulativeStockStatics

/-!
# Residual-stock accounting for the canonical round plan

Besides the count-form suffix identities in `PlanPrefixAccounting`, the unused
stock obeys exact one-step and two-date recursions.  For the canonical plan we
identify its sign and strict decrease from the active support, and sum the
geometric tail explicitly after the ban.
-/

namespace SafeAgents.TwoRates.PlanResidualAccounting

open Finset

/-- Stock not used during the first `n` dates of a profile. -/
noncomputable def roundResidualStock (R a : ℝ) (V : ℕ → ℝ) (n : ℕ) : ℝ :=
  R - roundPrefixUse a V n

@[simp] theorem roundResidualStock_zero (R a : ℝ) (V : ℕ → ℝ) :
    roundResidualStock R a V 0 = R := by
  simp [roundResidualStock, roundPrefixUse]

/-- One-step residual-stock recursion. -/
theorem roundResidualStock_succ (R a : ℝ) (V : ℕ → ℝ) (n : ℕ) :
    roundResidualStock R a V (n + 1) =
      roundResidualStock R a V n - roundUse a V n := by
  simp only [roundResidualStock, roundPrefixUse, Finset.sum_range_succ]
  ring

/-- Residual stock splits into use on an intermediate interval and the later
residual. -/
theorem roundResidualStock_eq_sum_Ico_add (R a : ℝ) (V : ℕ → ℝ) {n m : ℕ}
    (hnm : n ≤ m) :
    roundResidualStock R a V n =
      (∑ t ∈ Finset.Ico n m, roundUse a V t) + roundResidualStock R a V m := by
  have h := roundPrefixUse_add_sum_Ico a V hnm
  unfold roundResidualStock
  linarith

/-- On a plan using total stock `R`, the residual is exactly the total use of
its suffix. -/
theorem roundResidualStock_eq_roundTotalUse_roundSuffix {K n : ℕ} (hnK : n ≤ K)
    (a R : ℝ) (V : ℕ → ℝ) (htotal : roundTotalUse a K V = R) :
    roundResidualStock R a V n =
      roundTotalUse a (K - n) (roundSuffix n V) := by
  have hsplit := roundTotalUse_add_roundSuffix a hnK V
  rw [htotal] at hsplit
  unfold roundResidualStock
  rw [roundPrefixUse_eq_roundTotalUse]
  linarith

/-- The same residual as a sum of adjacent count differences, reindexed from
the splitting date. -/
theorem roundResidualStock_eq_sum_range {K n : ℕ} (hnK : n ≤ K)
    (a R : ℝ) (V : ℕ → ℝ) (htotal : roundTotalUse a K V = R) :
    roundResidualStock R a V n =
      ∑ t ∈ Finset.range (K - n), (V (n + t) - a * V (n + t + 1)) := by
  rw [roundResidualStock_eq_roundTotalUse_roundSuffix hnK a R V htotal]
  simp only [roundTotalUse, roundSuffix_apply, Nat.add_assoc]

/-- The canonical plan's residual is its suffix use. -/
theorem roundResidualStock_roundOptimalPlan_eq_suffix {K n : ℕ} {a g θ R : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hg0 : 0 < g) (hg1 : g < 1)
    (hθ : 0 < θ) (hR : 0 < R) (hK : 1 ≤ K) (hnK : n ≤ K) :
    roundResidualStock R a (roundOptimalPlan K a g θ R) n =
      roundTotalUse a (K - n)
        (roundSuffix n (roundOptimalPlan K a g θ R)) := by
  apply roundResidualStock_eq_roundTotalUse_roundSuffix hnK
  have hopt := roundOptimalPlan_leastLoss
    (K := K) (a := a) (g := g) (θ := θ) (R := R)
    ha0 ha1 hg0 hg1 hθ hR hK
  apply roundTotalUse_eq_of_leastLoss hopt.1 _ hθ hg0 hR (by omega)
  intro W hW
  simpa only [roundOptimalLoss] using hopt.2 W hW

/-- No stock has been used before or at the canonical ban date. -/
theorem roundResidualStock_roundOptimalPlan_eq_stock_of_le_optimalBan
    {K n : ℕ} {a g θ R : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hg0 : 0 < g) (hg1 : g < 1)
    (hθ : 0 < θ) (hR : 0 < R) (hK : 1 ≤ K) (hnK : n ≤ K)
    (hban : n ≤ roundOptimalBan K a g θ) :
    roundResidualStock R a (roundOptimalPlan K a g θ R) n = R := by
  unfold roundResidualStock
  rw [roundPrefixUse_roundOptimalPlan_eq_zero_of_le_optimalBan
    ha0 ha1 hg0 hg1 hθ hR hK hnK hban, sub_zero]

/-- The canonical plan exhausts the stock at its terminal date. -/
theorem roundResidualStock_roundOptimalPlan_self {K : ℕ} {a g θ R : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hg0 : 0 < g) (hg1 : g < 1)
    (hθ : 0 < θ) (hR : 0 < R) (hK : 1 ≤ K) :
    roundResidualStock R a (roundOptimalPlan K a g θ R) K = 0 := by
  unfold roundResidualStock
  rw [roundPrefixUse_roundOptimalPlan_self ha0 ha1 hg0 hg1 hθ hR hK, sub_self]

/-- The residual strictly decreases at a date exactly when that date belongs
to the canonical active support. -/
theorem roundResidualStock_roundOptimalPlan_succ_lt_iff {K n : ℕ} {a g θ R : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hg0 : 0 < g) (hg1 : g < 1)
    (hθ : 0 < θ) (hR : 0 < R) (hK : 1 ≤ K) (hnK : n < K) :
    roundResidualStock R a (roundOptimalPlan K a g θ R) (n + 1) <
        roundResidualStock R a (roundOptimalPlan K a g θ R) n ↔
      roundOptimalBan K a g θ ≤ n := by
  rw [roundResidualStock_succ]
  have hpos := roundUse_roundOptimalPlan_pos_iff
    (K := K) (t := n) (a := a) (g := g) (θ := θ) (R := R)
    ha0 ha1 hg0 hg1 hθ hR hK hnK
  constructor
  · intro h
    apply hpos.mp
    linarith
  · intro h
    have := hpos.mpr h
    linarith

/-- Before the terminal date exactly a positive amount of stock remains. -/
theorem roundResidualStock_roundOptimalPlan_pos_iff {K n : ℕ} {a g θ R : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hg0 : 0 < g) (hg1 : g < 1)
    (hθ : 0 < θ) (hR : 0 < R) (hK : 1 ≤ K) (hnK : n ≤ K) :
    0 < roundResidualStock R a (roundOptimalPlan K a g θ R) n ↔ n < K := by
  rw [roundResidualStock_roundOptimalPlan_eq_suffix
    ha0 ha1 hg0 hg1 hθ hR hK hnK]
  have hopt := roundOptimalPlan_leastLoss
    (K := K) (a := a) (g := g) (θ := θ) (R := R)
    ha0 ha1 hg0 hg1 hθ hR hK
  constructor
  · intro hpos
    by_contra h
    have hn : n = K := by omega
    subst n
    simp [roundTotalUse] at hpos
  · intro hn
    exact roundTotalUse_roundSuffix_pos hopt.1 hn

/-- **Explicit post-ban residual.**  Once the splitting date is beyond the
canonical ban, all remaining dated use lies on the geometric tail.  Summing it
gives a closed form with no finite sum over plan coordinates; the terminal case
is included and gives zero. -/
theorem roundResidualStock_roundOptimalPlan_eq_geometric_tail
    {K n : ℕ} {a g θ R : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hg0 : 0 < g) (hg1 : g < 1)
    (hθ : 0 < θ) (hR : 0 < R) (hK : 1 ≤ K) (hnK : n ≤ K)
    (hban : roundOptimalBan K a g θ < n) :
    roundResidualStock R a (roundOptimalPlan K a g θ R) n =
      roundOptimalPlan K a g θ R n *
        ((1 - a * roundK g θ) * geomSum (roundK g θ) (K - n - 1) +
          roundK g θ ^ (K - n - 1)) := by
  let V := roundOptimalPlan K a g θ R
  have hopt := roundOptimalPlan_leastLoss
    (K := K) (a := a) (g := g) (θ := θ) (R := R)
    ha0 ha1 hg0 hg1 hθ hR hK
  have hleast : ∀ W : ℕ → ℝ, RoundPlan K a R W →
      roundLoss g θ K V ≤ roundLoss g θ K W := by
    intro W hW
    simpa only [V, roundOptimalLoss] using hopt.2 W hW
  have htotal : roundTotalUse a K V = R :=
    roundTotalUse_eq_of_leastLoss hopt.1 hleast hθ hg0 hR (by omega)
  by_cases hn : n = K
  · subst n
    rw [roundResidualStock_roundOptimalPlan_self ha0 ha1 hg0 hg1 hθ hR hK]
    have hVK : roundOptimalPlan K a g θ R K = 0 := hopt.1.1
    rw [hVK]
    simp
  · have hnlt : n < K := by omega
    have hnpos : 0 < n := by omega
    have hs : n - 1 + 1 < K := by omega
    have huse : ∀ t, n - 1 ≤ t → t < K → 0 < V t - a * V (t + 1) := by
      intro t hnt htK
      apply roundUse_roundOptimalPlan_pos_of_le
        ha0 ha1 hg0 hg1 hθ hR hK htK
      dsimp only [V] at *
      omega
    have hgeom := roundStock_tail_geom hopt.1 hleast hθ ha0 ha1 hg0 hs huse
    have hns : n - 1 + 1 = n := by omega
    rw [hns] at hgeom
    change roundResidualStock R a V n = V n *
      ((1 - a * roundK g θ) * geomSum (roundK g θ) (K - n - 1) +
        roundK g θ ^ (K - n - 1))
    rw [roundResidualStock_eq_sum_range hnK a R V htotal]
    simpa only [roundK, Nat.add_assoc] using hgeom

end SafeAgents.TwoRates.PlanResidualAccounting
