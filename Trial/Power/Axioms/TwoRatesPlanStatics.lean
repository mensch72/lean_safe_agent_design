import Trial.Power.Axioms.TwoRatesGeneralOptimality

/-!
# Plan-level comparative statics for the two-rates round problem

The canonical optimal ban is the first negative crossing capped at the last
date. It is therefore monotone in the horizon. The crossing recurrence also
shows that it is monotone in the discount. We additionally identify the dated
use profile of every least-loss plan: use is zero on the initial ban prefix and
positive at every later date in the horizon.
-/

namespace SafeAgents.TwoRates

/-- Before either crossing sequence becomes negative, increasing the discount
increases every crossing term. -/
theorem roundBanD_le_of_discount_le_of_nonneg {a g h θ : ℝ} (ha : 0 ≤ a)
    (hg : 0 ≤ g) (hgh : g ≤ h) {s : ℕ}
    (hgpre : ∀ j < s, 0 ≤ roundBanD a g θ j)
    (hhpre : ∀ j < s, 0 ≤ roundBanD a h θ j) :
    roundBanD a g θ s ≤ roundBanD a h θ s := by
  induction s with
  | zero =>
      rw [roundBanD_zero, roundBanD_zero]
      have hpow : 0 ≤ a ^ (θ + 1) := Real.rpow_nonneg ha _
      have hmul := mul_le_mul_of_nonneg_right hgh hpow
      linarith
  | succ s ih =>
      have hih := ih (fun j hj => hgpre j (by omega)) (fun j hj => hhpre j (by omega))
      have hb : roundBanB a g θ ≤ roundBanB a h θ := by
        unfold roundBanB
        exact mul_le_mul_of_nonneg_right hgh (Real.rpow_nonneg ha θ)
      have hb0 : 0 ≤ roundBanB a g θ :=
        mul_nonneg hg (Real.rpow_nonneg ha θ)
      have hbh0 : 0 ≤ roundBanB a h θ := hb0.trans hb
      have hmul := mul_le_mul hb hih (hgpre s (by omega)) hbh0
      rw [roundBanD_succ, roundBanD_succ]
      linarith

/-- The first negative crossing occurs no earlier at a larger discount. -/
theorem roundFirstBanCrossing_mono_of_discount_le {a g h θ : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hg0 : 0 < g) (hgh : g ≤ h) (hh1 : h < 1)
    (hθ : 0 < θ) :
    roundFirstBanCrossing a g θ ≤ roundFirstBanCrossing a h θ := by
  have hh0 : 0 < h := hg0.trans_le hgh
  have hg1 : g < 1 := hgh.trans_lt hh1
  obtain ⟨_hgneg, hgmin⟩ := roundFirstBanCrossing_spec
    (a := a) (g := g) (θ := θ) (exists_roundBanD_neg ha0 ha1 hg0 hg1 hθ)
  obtain ⟨hhneg, hhmin⟩ := roundFirstBanCrossing_spec
    (a := a) (g := h) (θ := θ) (exists_roundBanD_neg ha0 ha1 hh0 hh1 hθ)
  by_contra hnot
  have hlt : roundFirstBanCrossing a h θ < roundFirstBanCrossing a g θ := by omega
  have hle := roundBanD_le_of_discount_le_of_nonneg ha0.le hg0.le hgh
    (s := roundFirstBanCrossing a h θ)
    (fun j hj => hgmin j (hj.trans hlt)) (fun j hj => hhmin j hj)
  have hg0s : 0 ≤ roundBanD a g θ (roundFirstBanCrossing a h θ) := hgmin _ hlt
  exact (not_lt_of_ge hg0s) (hle.trans_lt hhneg)

/-- A negative crossing term with a nonnegative prefix identifies the first
negative crossing exactly. -/
theorem roundFirstBanCrossing_eq_of_spec {a g θ : ℝ} {s : ℕ}
    (hs : roundBanD a g θ s < 0) (hpre : ∀ j < s, 0 ≤ roundBanD a g θ j) :
    roundFirstBanCrossing a g θ = s := by
  obtain ⟨hfneg, hfpre⟩ := roundFirstBanCrossing_spec
    (a := a) (g := g) (θ := θ) ⟨s, hs⟩
  apply le_antisymm
  · by_contra hnot
    have hlt : s < roundFirstBanCrossing a g θ := by omega
    exact (not_le_of_gt hs) (hfpre s hlt)
  · by_contra hnot
    have hlt : roundFirstBanCrossing a g θ < s := by omega
    exact (not_le_of_gt hfneg) (hpre _ hlt)

/-- The canonical optimal ban length is weakly monotone in the discount. -/
theorem roundOptimalBan_mono_of_discount_le {K : ℕ} {a g h θ : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hg0 : 0 < g) (hgh : g ≤ h) (hh1 : h < 1)
    (hθ : 0 < θ) :
    roundOptimalBan K a g θ ≤ roundOptimalBan K a h θ := by
  unfold roundOptimalBan
  exact min_le_min (roundFirstBanCrossing_mono_of_discount_le ha0 ha1 hg0 hgh hh1 hθ) le_rfl

/-- Lengthening the horizon weakly lengthens the canonical optimal ban. -/
theorem roundOptimalBan_mono_of_horizon_le {K L : ℕ} (a g θ : ℝ) (hKL : K ≤ L) :
    roundOptimalBan K a g θ ≤ roundOptimalBan L a g θ := by
  unfold roundOptimalBan
  exact min_le_min le_rfl (Nat.sub_le_sub_right hKL 1)

/-- When the first crossing lies beyond the horizon, the canonical ban is capped
at the last date. -/
theorem roundOptimalBan_eq_cap_of_le {K : ℕ} {a g θ : ℝ}
    (h : K - 1 ≤ roundFirstBanCrossing a g θ) :
    roundOptimalBan K a g θ = K - 1 := by
  unfold roundOptimalBan
  exact min_eq_right h

/-- While both horizons are capped, lengthening the horizon strictly lengthens
the canonical ban. -/
theorem roundOptimalBan_lt_of_horizon_lt_of_cap_le {K L : ℕ} {a g θ : ℝ}
    (hK : 0 < K) (hKL : K < L) (hcap : L - 1 ≤ roundFirstBanCrossing a g θ) :
    roundOptimalBan K a g θ < roundOptimalBan L a g θ := by
  rw [roundOptimalBan_eq_cap_of_le (by omega : K - 1 ≤ roundFirstBanCrossing a g θ),
    roundOptimalBan_eq_cap_of_le hcap]
  omega

/-- Exact crossing calculations for a strict discount comparative-statics example. -/
theorem roundFirstBanCrossing_discount_example :
    roundFirstBanCrossing (4 / 5) (4 / 5) 1 = 1 ∧
      roundFirstBanCrossing (4 / 5) (9 / 10) 1 = 2 := by
  have h00 : roundBanD (4 / 5) (4 / 5) 1 0 = 39 / 125 := by
    norm_num [roundBanD, roundBanB, geomSum, Real.rpow_natCast]
  have h01 : roundBanD (4 / 5) (4 / 5) 1 1 = -1 / 3125 := by
    norm_num [roundBanD, roundBanB, geomSum, Real.rpow_natCast, Finset.sum_range_succ]
  have h10 : roundBanD (4 / 5) (9 / 10) 1 0 = 47 / 125 := by
    norm_num [roundBanD, roundBanB, geomSum, Real.rpow_natCast]
  have h11 : roundBanD (4 / 5) (9 / 10) 1 1 = 221 / 3125 := by
    norm_num [roundBanD, roundBanB, geomSum, Real.rpow_natCast, Finset.sum_range_succ]
  have h12 : roundBanD (4 / 5) (9 / 10) 1 2 = -11647 / 78125 := by
    norm_num [roundBanD, roundBanB, geomSum, Real.rpow_natCast, Finset.sum_range_succ]
  constructor
  · apply roundFirstBanCrossing_eq_of_spec (s := 1) (by rw [h01]; norm_num)
    intro j hj
    have hj0 : j = 0 := by omega
    subst j
    rw [h00]
    norm_num
  · apply roundFirstBanCrossing_eq_of_spec (s := 2) (by rw [h12]; norm_num)
    intro j hj
    have hj' : j = 0 ∨ j = 1 := by omega
    rcases hj' with rfl | rfl
    · rw [h10]
      norm_num
    · rw [h11]
      norm_num

/-- Raising the discount from `4/5` to `9/10` strictly lengthens the optimal
ban in this five-round example, from one date to two. -/
theorem roundOptimalBan_discount_lt_example :
    roundOptimalBan 5 (4 / 5) (4 / 5) 1 < roundOptimalBan 5 (4 / 5) (9 / 10) 1 := by
  obtain ⟨h0, h1⟩ := roundFirstBanCrossing_discount_example
  have hban0 : roundOptimalBan 5 (4 / 5) (4 / 5) 1 = 1 := by
    unfold roundOptimalBan
    rw [h0]
    norm_num
  have hban1 : roundOptimalBan 5 (4 / 5) (9 / 10) 1 = 2 := by
    unfold roundOptimalBan
    rw [h1]
    norm_num
  rw [hban0, hban1]
  norm_num

/-- The canonical optimum has zero dated use throughout its initial ban prefix. -/
theorem roundUse_optimalBan_eq_zero_of_lt {K : ℕ} {a g θ R : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hg0 : 0 < g) (hg1 : g < 1)
    (hθ : 0 < θ) (hK : 1 ≤ K) {t : ℕ}
    (ht : t < roundOptimalBan K a g θ) :
    roundUse a (roundBanCandV K a g θ R (roundOptimalBan K a g θ)) t = 0 := by
  exact roundUse_roundBanCandV_of_ban
    (roundOptimalBan_spec ha0 ha1 hg0 hg1 hθ hK).1 ht

/-- Every least-loss plan has the same dated use as the canonical optimum at
every date in the horizon. -/
theorem roundUse_eq_optimalBan_of_leastLoss {K : ℕ} {a g θ R : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hg0 : 0 < g) (hg1 : g < 1)
    (hθ : 0 < θ) (hR : 0 < R) (hK : 1 ≤ K)
    {W : ℕ → ℝ} (hW : RoundPlan K a R W)
    (hWleast : ∀ U : ℕ → ℝ, RoundPlan K a R U →
      roundLoss g θ K W ≤ roundLoss g θ K U)
    {t : ℕ} (ht : t < K) :
    roundUse a W t =
      roundUse a (roundBanCandV K a g θ R (roundOptimalBan K a g θ)) t := by
  have hcoords := roundPlan_eq_roundBanCandV_optimalBan_of_leastLoss
    ha0 ha1 hg0 hg1 hθ hR hK hW hWleast
  unfold roundUse
  rw [hcoords t (by omega), hcoords (t + 1) (by omega)]

/-- Every least-loss plan has zero dated use throughout the canonical ban prefix. -/
theorem roundUse_eq_zero_of_leastLoss_of_lt_optimalBan {K : ℕ} {a g θ R : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hg0 : 0 < g) (hg1 : g < 1)
    (hθ : 0 < θ) (hR : 0 < R) (hK : 1 ≤ K)
    {W : ℕ → ℝ} (hW : RoundPlan K a R W)
    (hWleast : ∀ U : ℕ → ℝ, RoundPlan K a R U →
      roundLoss g θ K W ≤ roundLoss g θ K U)
    {t : ℕ} (htK : t < K) (ht : t < roundOptimalBan K a g θ) :
    roundUse a W t = 0 := by
  rw [roundUse_eq_optimalBan_of_leastLoss ha0 ha1 hg0 hg1 hθ hR hK hW hWleast htK]
  exact roundUse_optimalBan_eq_zero_of_lt ha0 ha1 hg0 hg1 hθ hK ht

/-- At a nonterminal canonical ban date, the first negative crossing makes the
first active dated use strictly positive. -/
theorem roundUse_optimalBan_at_pos {K : ℕ} {a g θ R : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hg0 : 0 < g) (hg1 : g < 1)
    (hθ : 0 < θ) (hR : 0 < R) (hK : 1 ≤ K)
    (hs1 : roundOptimalBan K a g θ + 1 < K) :
    0 < roundUse a (roundBanCandV K a g θ R (roundOptimalBan K a g θ))
      (roundOptimalBan K a g θ) := by
  let s0 := roundFirstBanCrossing a g θ
  have hs : roundOptimalBan K a g θ = s0 := by
    by_cases hcap : s0 ≤ K - 1
    · unfold roundOptimalBan
      exact min_eq_left hcap
    · have hcap' : K - 1 ≤ s0 := by omega
      rw [roundOptimalBan_eq_cap_of_le hcap'] at hs1
      omega
  apply roundUse_roundBanCandV_at_s_pos ha0 ha1 hg0 hθ hR
    (roundOptimalBan_spec ha0 ha1 hg0 hg1 hθ hK).1 hs1
  rw [hs]
  exact (roundFirstBanCrossing_spec
    (exists_roundBanD_neg ha0 ha1 hg0 hg1 hθ)).1

/-- The exact dated use on the geometric tail of an initial-ban candidate. -/
theorem roundUse_roundBanCandV_of_tail {K s t : ℕ} {a g θ R : ℝ}
    (hst : s < t) (ht1 : t + 1 < K) :
    roundUse a (roundBanCandV K a g θ R s) t =
      (1 - a * roundK g θ) *
        (roundBanRho a g θ s * (R / roundPeakD K a g θ s) *
          roundK g θ ^ (t - s - 1)) := by
  have htK : t < K := by omega
  unfold roundUse
  rw [roundBanCandV_of_tail (K := K) a g θ R s htK hst,
    roundBanCandV_of_tail (K := K) a g θ R s ht1 (by omega)]
  rw [show t + 1 - s - 1 = (t - s - 1) + 1 by omega, pow_succ]
  ring

/-- Dated use is strictly positive everywhere on the nonterminal geometric tail. -/
theorem roundUse_roundBanCandV_of_tail_pos {K s t : ℕ} {a g θ R : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hg0 : 0 < g) (hg1 : g < 1)
    (hθ : 0 < θ) (hR : 0 < R) (hst : s < t) (ht1 : t + 1 < K) :
    0 < roundUse a (roundBanCandV K a g θ R s) t := by
  rw [roundUse_roundBanCandV_of_tail hst ht1]
  have hk0 : 0 < roundK g θ := roundK_pos hg0
  have hk1 : roundK g θ < 1 := roundK_lt_one hg0 hg1 hθ
  have hak : a * roundK g θ < 1 := by
    have h := mul_lt_mul_of_pos_right ha1 hk0
    simp only [one_mul] at h
    exact h.trans hk1
  have hρ : 0 < roundBanRho a g θ s := roundBanRho_pos ha0 ha1 hg0 s
  have hD : 0 < roundPeakD K a g θ s := roundPeakD_pos ha0 ha1 hg0 s
  have hC : 0 < R / roundPeakD K a g θ s := div_pos hR hD
  exact mul_pos (sub_pos.mpr hak) (mul_pos (mul_pos hρ hC) (pow_pos hk0 _))

/-- At the terminal date the candidate has positive use, since its terminal count
is zero and its preceding count is positive. -/
theorem roundUse_roundBanCandV_pos_of_terminal {K s t : ℕ} {a g θ R : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hg0 : 0 < g) (hR : 0 < R)
    (htK : t < K) (hnext : t + 1 = K) :
    0 < roundUse a (roundBanCandV K a g θ R s) t := by
  unfold roundUse
  rw [hnext, roundBanCandV_eq_zero a g θ R s (le_refl K), mul_zero, sub_zero]
  exact roundBanCandV_pos ha0 ha1 hg0 hR s htK

/-- The canonical optimum uses a strictly positive amount at every date from its
ban length through the end of the horizon. -/
theorem roundUse_optimalBan_pos_of_le {K : ℕ} {a g θ R : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hg0 : 0 < g) (hg1 : g < 1)
    (hθ : 0 < θ) (hR : 0 < R) (hK : 1 ≤ K) {t : ℕ} (htK : t < K)
    (hst : roundOptimalBan K a g θ ≤ t) :
    0 < roundUse a (roundBanCandV K a g θ R (roundOptimalBan K a g θ)) t := by
  by_cases hts : t = roundOptimalBan K a g θ
  · subst t
    by_cases hs1 : roundOptimalBan K a g θ + 1 < K
    · exact roundUse_optimalBan_at_pos ha0 ha1 hg0 hg1 hθ hR hK hs1
    · exact roundUse_roundBanCandV_pos_of_terminal ha0 ha1 hg0 hR htK (by omega)
  · have hst' : roundOptimalBan K a g θ < t := by omega
    by_cases ht1 : t + 1 < K
    · exact roundUse_roundBanCandV_of_tail_pos ha0 ha1 hg0 hg1 hθ hR hst' ht1
    · exact roundUse_roundBanCandV_pos_of_terminal ha0 ha1 hg0 hR htK (by omega)

/-- **Exact use profile of every least-loss plan**: at a date in the horizon,
dated use is strictly positive exactly from the canonical optimal ban length
onward; before that date it is zero. -/
theorem roundUse_pos_iff_optimalBan_le_of_leastLoss {K : ℕ} {a g θ R : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hg0 : 0 < g) (hg1 : g < 1)
    (hθ : 0 < θ) (hR : 0 < R) (hK : 1 ≤ K)
    {W : ℕ → ℝ} (hW : RoundPlan K a R W)
    (hWleast : ∀ U : ℕ → ℝ, RoundPlan K a R U →
      roundLoss g θ K W ≤ roundLoss g θ K U)
    {t : ℕ} (htK : t < K) :
    0 < roundUse a W t ↔ roundOptimalBan K a g θ ≤ t := by
  constructor
  · intro hpos
    by_contra hnot
    have ht : t < roundOptimalBan K a g θ := by omega
    have hz := roundUse_eq_zero_of_leastLoss_of_lt_optimalBan
      ha0 ha1 hg0 hg1 hθ hR hK hW hWleast htK ht
    rw [hz] at hpos
    exact (lt_irrefl _ hpos).elim
  · intro hst
    rw [roundUse_eq_optimalBan_of_leastLoss ha0 ha1 hg0 hg1 hθ hR hK hW hWleast htK]
    exact roundUse_optimalBan_pos_of_le ha0 ha1 hg0 hg1 hθ hR hK htK hst

end SafeAgents.TwoRates
