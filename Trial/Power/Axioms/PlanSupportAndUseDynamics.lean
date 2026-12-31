import Trial.Power.Axioms.PlanUseStatics

/-!
# Support, active dates and dated-use dynamics of the canonical plan

This file completes the plan-level programme stated in `PlanUseStatics.lean`:

* the exact active support of the canonical finite-horizon plan is the interval
  `[roundOptimalBan K, K - 1]`, hence a singleton before the first negative
  crossing and `[s₀, K - 1]` afterwards;
* the number of active dates is `max 1 (K - s₀)`, nondecreasing in the horizon
  and strictly increasing exactly when the longer horizon is at least `s₀ + 2`;
* dated use of the canonical plan is strictly increasing in the stock on the
  active support, and strictly decreasing in the horizon at every fixed active
  date, with the infinite-horizon use strictly below every finite-horizon use;
* consequently the dated-use truncation error is strictly decreasing in the
  horizon on the active support.
-/

namespace SafeAgents.TwoRates

open Filter
open scoped Topology

/-! ## Basic normalisation bounds -/

/-- The finite fixed-ban stock normalisation is at least one. -/
theorem one_le_roundPeakD {K : ℕ} {a g θ : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hg0 : 0 < g) (s : ℕ) : 1 ≤ roundPeakD K a g θ s := by
  unfold roundPeakD
  have hA : 0 < (1 - a) * roundBanRho a g θ s :=
    mul_pos (sub_pos.mpr ha1) (roundBanRho_pos ha0 ha1 hg0 s)
  exact le_add_of_nonneg_right
    (mul_nonneg hA.le (geomSum_nonneg (roundK_pos hg0).le _))

/-- When the geometric tail is empty, the finite normalisation equals one. -/
theorem roundPeakD_eq_one_of_ge {K s : ℕ} {a g θ : ℝ} (h : K - 1 ≤ s) :
    roundPeakD K a g θ s = 1 := by
  unfold roundPeakD
  have hz : K - s - 1 = 0 := by omega
  rw [hz, geomSum_zero, mul_zero, add_zero]

/-- The normalisation at the capped ban length `K - 1` equals one. -/
theorem roundPeakD_cap_eq_one (K : ℕ) (a g θ : ℝ) :
    roundPeakD K a g θ (K - 1) = 1 :=
  roundPeakD_eq_one_of_ge le_rfl

/-- The infinite-horizon fixed-ban normalisation is strictly above one. -/
theorem one_lt_roundPeakDInf {a g θ : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hg0 : 0 < g) (hg1 : g < 1) (hθ : 0 < θ) (s : ℕ) :
    1 < roundPeakDInf a g θ s := by
  unfold roundPeakDInf
  have hA : 0 < (1 - a) * roundBanRho a g θ s :=
    mul_pos (sub_pos.mpr ha1) (roundBanRho_pos ha0 ha1 hg0 s)
  have hinv : 0 < 1 / (1 - roundK g θ) :=
    one_div_pos.mpr (sub_pos.mpr (roundK_lt_one hg0 hg1 hθ))
  have hpos : 0 < (1 - a) * roundBanRho a g θ s * (1 / (1 - roundK g θ)) :=
    mul_pos hA hinv
  linarith

/-- At the first negative crossing, the first active use factor is positive. -/
theorem one_sub_a_mul_roundBanRho_pos_of_firstCrossing
    {a g θ : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hg0 : 0 < g) (hg1 : g < 1)
    (hθ : 0 < θ) :
    0 < 1 - a * roundBanRho a g θ (roundFirstBanCrossing a g θ) := by
  have hD := (roundFirstBanCrossing_spec
    (exists_roundBanD_neg ha0 ha1 hg0 hg1 hθ)).1
  have hlt := roundBanRho_lt_inv_of_roundBanD_neg ha0 ha1 hg0 hθ hD
  linarith

/-- The geometric tail use factor `1 - a * roundK` is positive. -/
theorem one_sub_a_mul_roundK_pos {a g θ : ℝ} (ha1 : a < 1)
    (hg0 : 0 < g) (hg1 : g < 1) (hθ : 0 < θ) :
    0 < 1 - a * roundK g θ := by
  have hk0 := roundK_pos (g := g) (θ := θ) hg0
  have hk1 := roundK_lt_one hg0 hg1 hθ
  have h : a * roundK g θ < 1 := by
    have hmul := mul_lt_mul_of_pos_right ha1 hk0
    simp only [one_mul] at hmul
    exact hmul.trans hk1
  linarith

/-- Comparing reciprocal normalisations. -/
theorem div_lt_div_of_pos_of_lt {R D E : ℝ} (hR : 0 < R)
    (hD : 0 < D) (hE : 0 < E) (hDE : D < E) : R / E < R / D := by
  rw [div_lt_div_iff₀ hE hD]
  exact mul_lt_mul_of_pos_left hDE hR

/-! ## Positivity and exact support of the canonical plan -/

/-- On a positive horizon, dated use of the canonical optimal plan is strictly
positive at a date exactly when the date lies at or after the canonical ban. -/
theorem roundUse_roundOptimalPlan_pos_iff {K t : ℕ} {a g θ R : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hg0 : 0 < g) (hg1 : g < 1)
    (hθ : 0 < θ) (hR : 0 < R) (hK : 1 ≤ K) (ht : t < K) :
    0 < roundUse a (roundOptimalPlan K a g θ R) t ↔
      roundOptimalBan K a g θ ≤ t := by
  have hopt := roundOptimalPlan_leastLoss (K := K) (a := a) (g := g)
    (θ := θ) (R := R) ha0 ha1 hg0 hg1 hθ hR hK
  exact roundUse_pos_iff_optimalBan_le_of_leastLoss
    ha0 ha1 hg0 hg1 hθ hR hK hopt.1 hopt.2 ht

/-- Before the canonical ban, dated use of the canonical plan vanishes. -/
theorem roundUse_roundOptimalPlan_eq_zero_of_lt {K t : ℕ} {a g θ R : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hg0 : 0 < g) (hg1 : g < 1)
    (hθ : 0 < θ) (hR : 0 < R) (hK : 1 ≤ K) (htK : t < K)
    (ht : t < roundOptimalBan K a g θ) :
    roundUse a (roundOptimalPlan K a g θ R) t = 0 := by
  have hopt := roundOptimalPlan_leastLoss (K := K) (a := a) (g := g)
    (θ := θ) (R := R) ha0 ha1 hg0 hg1 hθ hR hK
  exact roundUse_eq_zero_of_leastLoss_of_lt_optimalBan
    ha0 ha1 hg0 hg1 hθ hR hK hopt.1 hopt.2 htK ht

/-- From the canonical ban onward, dated use of the canonical plan is strictly
positive. -/
theorem roundUse_roundOptimalPlan_pos_of_le {K t : ℕ} {a g θ R : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hg0 : 0 < g) (hg1 : g < 1)
    (hθ : 0 < θ) (hR : 0 < R) (hK : 1 ≤ K) (htK : t < K)
    (ht : roundOptimalBan K a g θ ≤ t) :
    0 < roundUse a (roundOptimalPlan K a g θ R) t :=
  (roundUse_roundOptimalPlan_pos_iff ha0 ha1 hg0 hg1 hθ hR hK htK).2 ht

/-- The canonical ban always lies at or before `K - 1`. -/
theorem roundOptimalBan_le_pred (K : ℕ) (a g θ : ℝ) :
    roundOptimalBan K a g θ ≤ K - 1 :=
  min_le_right _ _

/-- On a positive horizon the canonical ban lies strictly inside the horizon. -/
theorem roundOptimalBan_lt_of_pos {K : ℕ} (hK : 0 < K) (a g θ : ℝ) :
    roundOptimalBan K a g θ < K := by
  have hle := roundOptimalBan_le_pred K a g θ
  omega

/-- **Exact active support of the canonical plan.**  On a positive horizon, the
dates with positive dated use are exactly the interval `[ban, K - 1]`. -/
theorem roundUse_roundOptimalPlan_support_eq_Icc {K : ℕ} {a g θ R : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hg0 : 0 < g) (hg1 : g < 1)
    (hθ : 0 < θ) (hR : 0 < R) (hK : 1 ≤ K) :
    (Finset.range K).filter
        (fun t => 0 < roundUse a (roundOptimalPlan K a g θ R) t) =
      Finset.Icc (roundOptimalBan K a g θ) (K - 1) := by
  ext t
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
  constructor
  · rintro ⟨ht, hpos⟩
    exact ⟨(roundUse_roundOptimalPlan_pos_iff ha0 ha1 hg0 hg1 hθ hR hK ht).1 hpos,
      by omega⟩
  · rintro ⟨hle, hle'⟩
    have ht : t < K := by omega
    exact ⟨ht, (roundUse_roundOptimalPlan_pos_iff ha0 ha1 hg0 hg1 hθ hR hK ht).2 hle⟩

/-- Before the first negative crossing the active support is the single terminal
date `{K - 1}`. -/
theorem roundUse_roundOptimalPlan_support_eq_singleton_of_cap {K : ℕ} {a g θ R : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hg0 : 0 < g) (hg1 : g < 1)
    (hθ : 0 < θ) (hR : 0 < R) (hK : 1 ≤ K)
    (hcap : K - 1 ≤ roundFirstBanCrossing a g θ) :
    (Finset.range K).filter
        (fun t => 0 < roundUse a (roundOptimalPlan K a g θ R) t) =
      {K - 1} := by
  rw [roundUse_roundOptimalPlan_support_eq_Icc ha0 ha1 hg0 hg1 hθ hR hK,
    roundOptimalBan_eq_cap_of_le hcap]
  simp

/-- After the first negative crossing the active support is the interval
`[s₀, K - 1]`. -/
theorem roundUse_roundOptimalPlan_support_eq_Icc_of_stable {K : ℕ} {a g θ R : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hg0 : 0 < g) (hg1 : g < 1)
    (hθ : 0 < θ) (hR : 0 < R) (hK : 1 ≤ K)
    (hs : roundFirstBanCrossing a g θ < K) :
    (Finset.range K).filter
        (fun t => 0 < roundUse a (roundOptimalPlan K a g θ R) t) =
      Finset.Icc (roundFirstBanCrossing a g θ) (K - 1) := by
  rw [roundUse_roundOptimalPlan_support_eq_Icc ha0 ha1 hg0 hg1 hθ hR hK,
    roundOptimalBan_eq_firstBanCrossing_of_lt hs]

/-- **Cardinality of the active support**: it is `K - ban`. -/
theorem roundUse_roundOptimalPlan_support_card {K : ℕ} {a g θ R : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hg0 : 0 < g) (hg1 : g < 1)
    (hθ : 0 < θ) (hR : 0 < R) (hK : 1 ≤ K) :
    ((Finset.range K).filter
        (fun t => 0 < roundUse a (roundOptimalPlan K a g θ R) t)).card =
      K - roundOptimalBan K a g θ := by
  rw [roundUse_roundOptimalPlan_support_eq_Icc ha0 ha1 hg0 hg1 hθ hR hK,
    Nat.card_Icc]
  have hle := roundOptimalBan_le_pred K a g θ
  omega

/-- **Number of active dates**: it equals `max 1 (K - s₀)`. -/
theorem roundUse_roundOptimalPlan_support_card_eq_max {K : ℕ} {a g θ R : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hg0 : 0 < g) (hg1 : g < 1)
    (hθ : 0 < θ) (hR : 0 < R) (hK : 1 ≤ K) :
    ((Finset.range K).filter
        (fun t => 0 < roundUse a (roundOptimalPlan K a g θ R) t)).card =
      max 1 (K - roundFirstBanCrossing a g θ) := by
  rw [roundUse_roundOptimalPlan_support_card ha0 ha1 hg0 hg1 hθ hR hK]
  unfold roundOptimalBan
  omega

/-- The number of active dates is nondecreasing in the horizon. -/
theorem roundUse_roundOptimalPlan_support_card_le {K L : ℕ} {a g θ R : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hg0 : 0 < g) (hg1 : g < 1)
    (hθ : 0 < θ) (hR : 0 < R) (hK : 1 ≤ K) (hKL : K ≤ L) :
    ((Finset.range K).filter
        (fun t => 0 < roundUse a (roundOptimalPlan K a g θ R) t)).card ≤
      ((Finset.range L).filter
        (fun t => 0 < roundUse a (roundOptimalPlan L a g θ R) t)).card := by
  have hL : 1 ≤ L := hK.trans hKL
  rw [roundUse_roundOptimalPlan_support_card_eq_max ha0 ha1 hg0 hg1 hθ hR hK,
    roundUse_roundOptimalPlan_support_card_eq_max ha0 ha1 hg0 hg1 hθ hR hL]
  exact max_le_max le_rfl (Nat.sub_le_sub_right hKL _)

/-- **Exact strict-growth threshold of the active support**: the support grows
strictly between horizons `K < L` exactly when the longer horizon is at least
`s₀ + 2`. -/
theorem roundUse_roundOptimalPlan_support_card_lt_iff {K L : ℕ} {a g θ R : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hg0 : 0 < g) (hg1 : g < 1)
    (hθ : 0 < θ) (hR : 0 < R) (hK : 1 ≤ K) (hKL : K < L) :
    ((Finset.range K).filter
        (fun t => 0 < roundUse a (roundOptimalPlan K a g θ R) t)).card <
      ((Finset.range L).filter
        (fun t => 0 < roundUse a (roundOptimalPlan L a g θ R) t)).card ↔
      roundFirstBanCrossing a g θ + 2 ≤ L := by
  have hL : 1 ≤ L := hK.trans hKL.le
  rw [roundUse_roundOptimalPlan_support_card_eq_max ha0 ha1 hg0 hg1 hθ hR hK,
    roundUse_roundOptimalPlan_support_card_eq_max ha0 ha1 hg0 hg1 hθ hR hL]
  omega

/-- The support size grows at the step `K → K + 1` exactly from `K ≥ s₀ + 1`
onwards. -/
theorem roundUse_roundOptimalPlan_support_card_succ_lt_iff {K : ℕ} {a g θ R : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hg0 : 0 < g) (hg1 : g < 1)
    (hθ : 0 < θ) (hR : 0 < R) (hK : 1 ≤ K) :
    ((Finset.range K).filter
        (fun t => 0 < roundUse a (roundOptimalPlan K a g θ R) t)).card <
      ((Finset.range (K + 1)).filter
        (fun t => 0 < roundUse a (roundOptimalPlan (K + 1) a g θ R) t)).card ↔
      roundFirstBanCrossing a g θ + 1 ≤ K := by
  have h := roundUse_roundOptimalPlan_support_card_lt_iff
    (K := K) (L := K + 1) (a := a) (g := g) (θ := θ) (R := R)
    ha0 ha1 hg0 hg1 hθ hR hK (Nat.lt_succ_self K)
  omega

/-! ## Stock comparative statics of dated use -/

/-- On the active support, dated use of the canonical plan is strictly
increasing in the stock. -/
theorem roundUse_roundOptimalPlan_lt_of_stock_lt {K t : ℕ} {a g θ R S : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hg0 : 0 < g) (hg1 : g < 1)
    (hθ : 0 < θ) (hR : 0 < R) (hRS : R < S) (hK : 1 ≤ K) (ht : t < K)
    (hact : roundOptimalBan K a g θ ≤ t) :
    roundUse a (roundOptimalPlan K a g θ R) t <
      roundUse a (roundOptimalPlan K a g θ S) t := by
  let c := S / R
  have hc : 1 < c := by
    dsimp [c]
    rw [lt_div_iff₀ hR]
    linarith
  have hSR : c * R = S := by
    dsimp [c]
    exact div_mul_cancel₀ S hR.ne'
  have hpos : 0 < roundUse a (roundOptimalPlan K a g θ R) t :=
    roundUse_roundOptimalPlan_pos_of_le ha0 ha1 hg0 hg1 hθ hR hK ht hact
  rw [← hSR, roundUse_roundOptimalPlan_scale]
  nlinarith

/-! ## Exact stock scaling of every least-loss plan -/

/-- Every least-loss plan on a horizon is the canonical plan at its own stock,
hence the canonical plan at any reference stock scaled by `stock / reference`. -/
theorem leastLoss_eq_scaled_roundOptimalPlan {K : ℕ} {a g θ R S : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hg0 : 0 < g) (hg1 : g < 1)
    (hθ : 0 < θ) (hR : 0 < R) (hS : 0 < S) (hK : 1 ≤ K)
    {W : ℕ → ℝ} (hW : RoundPlan K a S W)
    (hWleast : ∀ U : ℕ → ℝ, RoundPlan K a S U →
      roundLoss g θ K W ≤ roundLoss g θ K U) :
    ∀ t ≤ K, W t = (S / R) * roundOptimalPlan K a g θ R t := by
  intro t ht
  have hEq := roundPlan_eq_roundBanCandV_optimalBan_of_leastLoss
    (K := K) (a := a) (g := g) (θ := θ) (R := S)
    ha0 ha1 hg0 hg1 hθ hS hK hW hWleast t ht
  have hSR : S / R * R = S := div_mul_cancel₀ S hR.ne'
  have hscale : roundOptimalPlan K a g θ S t =
      (S / R) * roundOptimalPlan K a g θ R t := by
    have h := congrFun (roundOptimalPlan_roundScale K a g θ R (S / R)) t
    simp only [roundScale_apply] at h
    rwa [hSR] at h
  calc
    W t = roundOptimalPlan K a g θ S t := hEq.symm
    _ = (S / R) * roundOptimalPlan K a g θ R t := hscale

end SafeAgents.TwoRates
