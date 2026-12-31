import Trial.Power.Axioms.PlanUseHorizonMonotonicity

/-!
# Exact common-date comparisons of canonical plans across horizons

The merged horizon results prove strict decrease of dated use on the shorter
plan's active support.  This file completes the comparison at every common
date: before the shorter ban both dated uses vanish, while on the active
support the longer-horizon use is strictly smaller.  It also records the
exact normalisation identity for stable-horizon coordinates and the
independence of the active support from the stock bound.
-/

namespace SafeAgents.TwoRates

/-- On two stable horizons, multiplying a canonical plan coordinate by its
stock normalisation gives the same value.  Thus all cross-horizon coordinate
change is carried by `roundPeakD`, independently of the date. -/
theorem roundOptimalPlan_mul_roundPeakD_eq_of_stable
    {K L t : ℕ} {a g θ R : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hg0 : 0 < g)
    (hsK : roundFirstBanCrossing a g θ < K) (ht : t < K) (hKL : K < L) :
    roundOptimalPlan K a g θ R t *
        roundPeakD K a g θ (roundFirstBanCrossing a g θ) =
      roundOptimalPlan L a g θ R t *
        roundPeakD L a g θ (roundFirstBanCrossing a g θ) := by
  have hsL : roundFirstBanCrossing a g θ < L := hsK.trans hKL
  have hDK : 0 < roundPeakD K a g θ (roundFirstBanCrossing a g θ) :=
    roundPeakD_pos ha0 ha1 hg0 _
  have hDL : 0 < roundPeakD L a g θ (roundFirstBanCrossing a g θ) :=
    roundPeakD_pos ha0 ha1 hg0 _
  rw [roundOptimalPlan_eq_stable (a := a) (g := g) (θ := θ) (R := R)
      (K := K) (t := t) hsK ht,
    roundOptimalPlan_eq_stable (a := a) (g := g) (θ := θ) (R := R)
      (K := L) (t := t) hsL (by omega)]
  field_simp [hDK.ne', hDL.ne']

/-- The ratio of stable-horizon canonical coordinates is the inverse ratio of
their stock normalisations, independently of the coordinate date. -/
theorem roundOptimalPlan_div_roundOptimalPlan_eq_of_stable
    {K L t : ℕ} {a g θ R : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hg0 : 0 < g) (hR : 0 < R)
    (hsK : roundFirstBanCrossing a g θ < K) (ht : t < K) (hKL : K < L) :
    roundOptimalPlan L a g θ R t / roundOptimalPlan K a g θ R t =
      roundPeakD K a g θ (roundFirstBanCrossing a g θ) /
        roundPeakD L a g θ (roundFirstBanCrossing a g θ) := by
  have hVK : 0 < roundOptimalPlan K a g θ R t :=
    roundOptimalPlan_pos ha0 ha1 hg0 hR ht
  have hDL : 0 < roundPeakD L a g θ (roundFirstBanCrossing a g θ) :=
    roundPeakD_pos ha0 ha1 hg0 _
  rw [div_eq_div_iff hVK.ne' hDL.ne']
  have h := roundOptimalPlan_mul_roundPeakD_eq_of_stable
    (a := a) (g := g) (θ := θ) (R := R) (K := K) (L := L) (t := t)
    ha0 ha1 hg0 hsK ht hKL
  calc
    roundOptimalPlan L a g θ R t *
        roundPeakD L a g θ (roundFirstBanCrossing a g θ) =
      roundOptimalPlan K a g θ R t *
        roundPeakD K a g θ (roundFirstBanCrossing a g θ) := h.symm
    _ = roundPeakD K a g θ (roundFirstBanCrossing a g θ) *
        roundOptimalPlan K a g θ R t := by ring

/-- At a common date before the shorter plan's ban, lengthening the horizon
does not change dated use: both plans are still in their ban prefixes. -/
theorem roundUse_roundOptimalPlan_eq_of_horizon_lt_of_lt_optimalBan
    {K L t : ℕ} {a g θ R : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hg0 : 0 < g) (hg1 : g < 1)
    (hθ : 0 < θ) (hR : 0 < R) (hK : 1 ≤ K) (ht : t < K) (hKL : K < L)
    (htban : t < roundOptimalBan K a g θ) :
    roundUse a (roundOptimalPlan L a g θ R) t =
      roundUse a (roundOptimalPlan K a g θ R) t := by
  have hL : 1 ≤ L := hK.trans hKL.le
  have htL : t < L := ht.trans hKL
  have hban : roundOptimalBan K a g θ ≤ roundOptimalBan L a g θ :=
    roundOptimalBan_mono_of_horizon_le a g θ hKL.le
  have htbanL : t < roundOptimalBan L a g θ := htban.trans_le hban
  rw [roundUse_roundOptimalPlan_eq_zero_of_lt
      ha0 ha1 hg0 hg1 hθ hR hL htL htbanL,
    roundUse_roundOptimalPlan_eq_zero_of_lt
      ha0 ha1 hg0 hg1 hθ hR hK ht htban]

/-- Dated use is weakly decreasing with the horizon at every common date,
including dates before the shorter plan's ban. -/
theorem roundUse_roundOptimalPlan_le_of_horizon_lt
    {K L t : ℕ} {a g θ R : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hg0 : 0 < g) (hg1 : g < 1)
    (hθ : 0 < θ) (hR : 0 < R) (hK : 1 ≤ K) (ht : t < K) (hKL : K < L) :
    roundUse a (roundOptimalPlan L a g θ R) t ≤
      roundUse a (roundOptimalPlan K a g θ R) t := by
  by_cases hact : roundOptimalBan K a g θ ≤ t
  · exact (roundUse_roundOptimalPlan_lt_of_horizon_lt
      ha0 ha1 hg0 hg1 hθ hR hK ht hKL hact).le
  · have htban : t < roundOptimalBan K a g θ := by omega
    exact (roundUse_roundOptimalPlan_eq_of_horizon_lt_of_lt_optimalBan
      ha0 ha1 hg0 hg1 hθ hR hK ht hKL htban).le

/-- Exact strict-comparison law at a common date: dated use strictly decreases
exactly on the shorter plan's active support. -/
theorem roundUse_roundOptimalPlan_lt_of_horizon_lt_iff
    {K L t : ℕ} {a g θ R : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hg0 : 0 < g) (hg1 : g < 1)
    (hθ : 0 < θ) (hR : 0 < R) (hK : 1 ≤ K) (ht : t < K) (hKL : K < L) :
    roundUse a (roundOptimalPlan L a g θ R) t <
        roundUse a (roundOptimalPlan K a g θ R) t ↔
      roundOptimalBan K a g θ ≤ t := by
  constructor
  · intro hlt
    by_contra hact
    have htban : t < roundOptimalBan K a g θ := by omega
    have heq := roundUse_roundOptimalPlan_eq_of_horizon_lt_of_lt_optimalBan
      ha0 ha1 hg0 hg1 hθ hR hK ht hKL htban
    exact (ne_of_lt hlt) heq
  · intro hact
    exact roundUse_roundOptimalPlan_lt_of_horizon_lt
      ha0 ha1 hg0 hg1 hθ hR hK ht hKL hact

/-- Exact equality law at a common date: the two dated uses agree exactly
before the shorter plan's ban. -/
theorem roundUse_roundOptimalPlan_eq_of_horizon_lt_iff
    {K L t : ℕ} {a g θ R : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hg0 : 0 < g) (hg1 : g < 1)
    (hθ : 0 < θ) (hR : 0 < R) (hK : 1 ≤ K) (ht : t < K) (hKL : K < L) :
    roundUse a (roundOptimalPlan L a g θ R) t =
        roundUse a (roundOptimalPlan K a g θ R) t ↔
      t < roundOptimalBan K a g θ := by
  constructor
  · intro heq
    by_contra htban
    have hact : roundOptimalBan K a g θ ≤ t := by omega
    have hlt := roundUse_roundOptimalPlan_lt_of_horizon_lt
      ha0 ha1 hg0 hg1 hθ hR hK ht hKL hact
    exact (ne_of_lt hlt) heq
  · intro htban
    exact roundUse_roundOptimalPlan_eq_of_horizon_lt_of_lt_optimalBan
      ha0 ha1 hg0 hg1 hθ hR hK ht hKL htban

/-- The active support of the canonical plan is independent of the positive
stock bound. -/
theorem roundUse_roundOptimalPlan_support_eq_of_stock
    {K : ℕ} {a g θ R S : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hg0 : 0 < g) (hg1 : g < 1)
    (hθ : 0 < θ) (hR : 0 < R) (hS : 0 < S) (hK : 1 ≤ K) :
    (Finset.range K).filter
        (fun t => 0 < roundUse a (roundOptimalPlan K a g θ R) t) =
      (Finset.range K).filter
        (fun t => 0 < roundUse a (roundOptimalPlan K a g θ S) t) := by
  rw [roundUse_roundOptimalPlan_support_eq_Icc ha0 ha1 hg0 hg1 hθ hR hK,
    roundUse_roundOptimalPlan_support_eq_Icc ha0 ha1 hg0 hg1 hθ hS hK]

/-- Consequently, the number of active dates is independent of the positive
stock bound. -/
theorem roundUse_roundOptimalPlan_support_card_eq_of_stock
    {K : ℕ} {a g θ R S : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hg0 : 0 < g) (hg1 : g < 1)
    (hθ : 0 < θ) (hR : 0 < R) (hS : 0 < S) (hK : 1 ≤ K) :
    ((Finset.range K).filter
        (fun t => 0 < roundUse a (roundOptimalPlan K a g θ R) t)).card =
      ((Finset.range K).filter
        (fun t => 0 < roundUse a (roundOptimalPlan K a g θ S) t)).card := by
  rw [roundUse_roundOptimalPlan_support_eq_of_stock
    ha0 ha1 hg0 hg1 hθ hR hS hK]

end SafeAgents.TwoRates
