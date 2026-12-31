import Trial.Power.Axioms.PlanHorizonComparison

/-!
# Cumulative stock use across horizons

The common-date comparison of canonical plans integrates to an exact comparison
of every prefix of dated use.  A prefix strictly decreases precisely when it
contains an active date of the shorter plan.  In particular, the longer plan
uses strictly less than the whole stock during the shorter horizon, and the
remainder is exactly its use on the additional dates.
-/

namespace SafeAgents.TwoRates

open Finset

/-- Stock used during the first `n` dates of a profile. -/
noncomputable def roundPrefixUse (a : ℝ) (V : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ t ∈ Finset.range n, roundUse a V t

/-- Prefix use over a whole finite horizon is the original total-use sum. -/
theorem roundPrefixUse_eq_roundTotalUse (a : ℝ) (K : ℕ) (V : ℕ → ℝ) :
    roundPrefixUse a V K = roundTotalUse a K V :=
  rfl

/-- A canonical least-loss plan uses the whole stock over its own horizon. -/
theorem roundPrefixUse_roundOptimalPlan_self {K : ℕ} {a g θ R : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hg0 : 0 < g) (hg1 : g < 1)
    (hθ : 0 < θ) (hR : 0 < R) (hK : 1 ≤ K) :
    roundPrefixUse a (roundOptimalPlan K a g θ R) K = R := by
  rw [roundPrefixUse_eq_roundTotalUse]
  have hopt := roundOptimalPlan_leastLoss
    (K := K) (a := a) (g := g) (θ := θ) (R := R)
    ha0 ha1 hg0 hg1 hθ hR hK
  exact roundTotalUse_eq_of_leastLoss hopt.1 hopt.2 hθ hg0 hR (by omega)

/-- Lengthening the horizon weakly decreases use over every common prefix. -/
theorem roundPrefixUse_le_of_horizon_lt
    {K L n : ℕ} {a g θ R : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hg0 : 0 < g) (hg1 : g < 1)
    (hθ : 0 < θ) (hR : 0 < R) (hK : 1 ≤ K) (hn : n ≤ K) (hKL : K < L) :
    roundPrefixUse a (roundOptimalPlan L a g θ R) n ≤
      roundPrefixUse a (roundOptimalPlan K a g θ R) n := by
  unfold roundPrefixUse
  apply Finset.sum_le_sum
  intro t ht
  have htK : t < K := (Finset.mem_range.mp ht).trans_le hn
  exact roundUse_roundOptimalPlan_le_of_horizon_lt
    ha0 ha1 hg0 hg1 hθ hR hK htK hKL

/-- **Exact strict comparative statics of prefix use.**  The longer-horizon
prefix is strictly smaller exactly when the prefix contains a date at or after
the shorter plan's ban. -/
theorem roundPrefixUse_lt_of_horizon_lt_iff
    {K L n : ℕ} {a g θ R : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hg0 : 0 < g) (hg1 : g < 1)
    (hθ : 0 < θ) (hR : 0 < R) (hK : 1 ≤ K) (hn : n ≤ K) (hKL : K < L) :
    roundPrefixUse a (roundOptimalPlan L a g θ R) n <
        roundPrefixUse a (roundOptimalPlan K a g θ R) n ↔
      roundOptimalBan K a g θ < n := by
  constructor
  · intro hlt
    by_contra hban
    have hnban : n ≤ roundOptimalBan K a g θ := by omega
    have heq : roundPrefixUse a (roundOptimalPlan L a g θ R) n =
        roundPrefixUse a (roundOptimalPlan K a g θ R) n := by
      unfold roundPrefixUse
      apply Finset.sum_congr rfl
      intro t ht
      have htK : t < K := (Finset.mem_range.mp ht).trans_le hn
      have htban : t < roundOptimalBan K a g θ := by
        have := Finset.mem_range.mp ht
        omega
      exact roundUse_roundOptimalPlan_eq_of_horizon_lt_of_lt_optimalBan
        ha0 ha1 hg0 hg1 hθ hR hK htK hKL htban
    exact (ne_of_lt hlt) heq
  · intro hban
    unfold roundPrefixUse
    apply Finset.sum_lt_sum
    · intro t ht
      have htK : t < K := (Finset.mem_range.mp ht).trans_le hn
      exact roundUse_roundOptimalPlan_le_of_horizon_lt
        ha0 ha1 hg0 hg1 hθ hR hK htK hKL
    · refine ⟨roundOptimalBan K a g θ, Finset.mem_range.mpr hban, ?_⟩
      have htK : roundOptimalBan K a g θ < K := hban.trans_le hn
      exact roundUse_roundOptimalPlan_lt_of_horizon_lt
        ha0 ha1 hg0 hg1 hθ hR hK htK hKL le_rfl

/-- Prefix use agrees across horizons exactly before the shorter ban. -/
theorem roundPrefixUse_eq_of_horizon_lt_iff
    {K L n : ℕ} {a g θ R : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hg0 : 0 < g) (hg1 : g < 1)
    (hθ : 0 < θ) (hR : 0 < R) (hK : 1 ≤ K) (hn : n ≤ K) (hKL : K < L) :
    roundPrefixUse a (roundOptimalPlan L a g θ R) n =
        roundPrefixUse a (roundOptimalPlan K a g θ R) n ↔
      n ≤ roundOptimalBan K a g θ := by
  constructor
  · intro heq
    by_contra hban
    have hlt := (roundPrefixUse_lt_of_horizon_lt_iff
      ha0 ha1 hg0 hg1 hθ hR hK hn hKL).mpr (by omega)
    exact (ne_of_lt hlt) heq
  · intro hnban
    unfold roundPrefixUse
    apply Finset.sum_congr rfl
    intro t ht
    have htK : t < K := (Finset.mem_range.mp ht).trans_le hn
    have htban : t < roundOptimalBan K a g θ := by
      have := Finset.mem_range.mp ht
      omega
    exact roundUse_roundOptimalPlan_eq_of_horizon_lt_of_lt_optimalBan
      ha0 ha1 hg0 hg1 hθ hR hK htK hKL htban

/-- Split prefix use at an arbitrary date. -/
theorem roundPrefixUse_add_sum_Ico (a : ℝ) (V : ℕ → ℝ) {K L : ℕ} (hKL : K ≤ L) :
    roundPrefixUse a V K + (∑ t ∈ Finset.Ico K L, roundUse a V t) =
      roundPrefixUse a V L := by
  exact Finset.sum_range_add_sum_Ico (roundUse a V) hKL

/-- During the shorter horizon, the longer canonical plan uses strictly less
than the whole stock. -/
theorem roundPrefixUse_lt_stock_of_horizon_lt
    {K L : ℕ} {a g θ R : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hg0 : 0 < g) (hg1 : g < 1)
    (hθ : 0 < θ) (hR : 0 < R) (hK : 1 ≤ K) (hKL : K < L) :
    roundPrefixUse a (roundOptimalPlan L a g θ R) K < R := by
  have hban : roundOptimalBan K a g θ < K :=
    roundOptimalBan_lt_of_pos (by omega) a g θ
  have hlt := (roundPrefixUse_lt_of_horizon_lt_iff
    (n := K) ha0 ha1 hg0 hg1 hθ hR hK le_rfl hKL).mpr hban
  rwa [roundPrefixUse_roundOptimalPlan_self ha0 ha1 hg0 hg1 hθ hR hK] at hlt

/-- The stock not used by the longer plan during the shorter horizon is
exactly its dated use on the additional dates. -/
theorem roundStock_sub_roundPrefixUse_eq_sum_Ico
    {K L : ℕ} {a g θ R : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hg0 : 0 < g) (hg1 : g < 1)
    (hθ : 0 < θ) (hR : 0 < R) (hK : 1 ≤ K) (hKL : K ≤ L) :
    R - roundPrefixUse a (roundOptimalPlan L a g θ R) K =
      ∑ t ∈ Finset.Ico K L, roundUse a (roundOptimalPlan L a g θ R) t := by
  have hL : 1 ≤ L := hK.trans hKL
  have htotal := roundPrefixUse_roundOptimalPlan_self
    (K := L) ha0 ha1 hg0 hg1 hθ hR hL
  have hsplit := roundPrefixUse_add_sum_Ico a (roundOptimalPlan L a g θ R) hKL
  rw [htotal] at hsplit
  linarith

/-- The additional dates of a strictly longer canonical plan carry strictly
positive total dated use. -/
theorem roundSum_Ico_roundUse_roundOptimalPlan_pos_of_horizon_lt
    {K L : ℕ} {a g θ R : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hg0 : 0 < g) (hg1 : g < 1)
    (hθ : 0 < θ) (hR : 0 < R) (hK : 1 ≤ K) (hKL : K < L) :
    0 < ∑ t ∈ Finset.Ico K L, roundUse a (roundOptimalPlan L a g θ R) t := by
  rw [← roundStock_sub_roundPrefixUse_eq_sum_Ico
    ha0 ha1 hg0 hg1 hθ hR hK hKL.le]
  exact sub_pos.mpr (roundPrefixUse_lt_stock_of_horizon_lt
    ha0 ha1 hg0 hg1 hθ hR hK hKL)

/-- Finite-minus-infinite stock use over the first `n` dates. -/
noncomputable def roundPrefixUseTruncationError
    (K n : ℕ) (a g θ R : ℝ) : ℝ :=
  roundPrefixUse a (roundOptimalPlan K a g θ R) n -
    roundPrefixUse a (roundOptimalPlanInf a g θ R) n

/-- The infinite-horizon plan uses no more stock than a finite canonical plan
on every common prefix, so the prefix truncation error is nonnegative. -/
theorem roundPrefixUseTruncationError_nonneg
    {K n : ℕ} {a g θ R : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hg0 : 0 < g) (hg1 : g < 1)
    (hθ : 0 < θ) (hR : 0 < R) (hK : 1 ≤ K) (hn : n ≤ K) :
    0 ≤ roundPrefixUseTruncationError K n a g θ R := by
  unfold roundPrefixUseTruncationError
  apply sub_nonneg.mpr
  unfold roundPrefixUse
  apply Finset.sum_le_sum
  intro t ht
  have htK : t < K := (Finset.mem_range.mp ht).trans_le hn
  exact roundUse_roundOptimalPlanInf_le_of_lt
    ha0 ha1 hg0 hg1 hθ hR hK htK

/-- Prefix truncation error weakly decreases when the horizon grows. -/
theorem roundPrefixUseTruncationError_le_of_horizon_lt
    {K L n : ℕ} {a g θ R : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hg0 : 0 < g) (hg1 : g < 1)
    (hθ : 0 < θ) (hR : 0 < R) (hK : 1 ≤ K) (hn : n ≤ K) (hKL : K < L) :
    roundPrefixUseTruncationError L n a g θ R ≤
      roundPrefixUseTruncationError K n a g θ R := by
  unfold roundPrefixUseTruncationError
  have h := roundPrefixUse_le_of_horizon_lt
    (n := n) ha0 ha1 hg0 hg1 hθ hR hK hn hKL
  linarith

/-- **Exact strict decrease of prefix truncation error.**  It strictly decreases
exactly when the common prefix contains an active date of the shorter plan. -/
theorem roundPrefixUseTruncationError_lt_of_horizon_lt_iff
    {K L n : ℕ} {a g θ R : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hg0 : 0 < g) (hg1 : g < 1)
    (hθ : 0 < θ) (hR : 0 < R) (hK : 1 ≤ K) (hn : n ≤ K) (hKL : K < L) :
    roundPrefixUseTruncationError L n a g θ R <
        roundPrefixUseTruncationError K n a g θ R ↔
      roundOptimalBan K a g θ < n := by
  constructor
  · intro hlt
    unfold roundPrefixUseTruncationError at hlt
    apply (roundPrefixUse_lt_of_horizon_lt_iff
      (n := n) ha0 ha1 hg0 hg1 hθ hR hK hn hKL).mp
    linarith
  · intro hban
    have hfin := (roundPrefixUse_lt_of_horizon_lt_iff
      (n := n) ha0 ha1 hg0 hg1 hθ hR hK hn hKL).mpr hban
    unfold roundPrefixUseTruncationError
    linarith

end SafeAgents.TwoRates
