import Trial.Power.Axioms.PlanSupportAndUseDynamics

/-!
# Horizon monotonicity of dated use

The count coordinates of the canonical plan decrease strictly with the horizon,
but dated use is a difference of adjacent coordinates.  This file proves the
corresponding result for dated use itself.  On the stable active tail the exact
use formulas have a common positive numerator and only the stock normalisation
changes.  At the terminal date of the shorter horizon, the longer-horizon use is
bounded by its strictly smaller count.
-/

namespace SafeAgents.TwoRates

/-- At the terminal date, dated use is the terminal count. -/
theorem roundUse_roundOptimalPlan_of_succ_eq {K t : ℕ} {a g θ R : ℝ}
    (ht : t + 1 = K) :
    roundUse a (roundOptimalPlan K a g θ R) t =
      roundOptimalPlan K a g θ R t := by
  have hnext : roundOptimalPlan K a g θ R (t + 1) = 0 := by
    rw [ht]
    simpa only [roundOptimalPlan] using
      (roundBanCandV_eq_zero (K := K) a g θ R (roundOptimalBan K a g θ)
        (t := K) (le_refl K))
  unfold roundUse
  rw [hnext, mul_zero, sub_zero]

/-- Before the first crossing, the single active terminal date uses all the stock. -/
theorem roundUse_roundOptimalPlan_cap_terminal {K : ℕ} {a g θ R : ℝ}
    (hK : 1 ≤ K) (hcap : K - 1 ≤ roundFirstBanCrossing a g θ) :
    roundUse a (roundOptimalPlan K a g θ R) (K - 1) = R := by
  rw [roundUse_roundOptimalPlan_of_succ_eq (by omega),
    roundOptimalPlan_eq_cap hcap (by omega)]
  simp

/-- Exact dated use at the first active date after the first crossing. -/
theorem roundUse_roundOptimalPlan_at_firstCrossing {K : ℕ} {a g θ R : ℝ}
    (hsK : roundFirstBanCrossing a g θ < K)
    (hs1 : roundFirstBanCrossing a g θ + 1 < K) :
    roundUse a (roundOptimalPlan K a g θ R) (roundFirstBanCrossing a g θ) =
      (1 - a * roundBanRho a g θ (roundFirstBanCrossing a g θ)) *
        (R / roundPeakD K a g θ (roundFirstBanCrossing a g θ)) := by
  unfold roundOptimalPlan
  rw [roundOptimalBan_eq_firstBanCrossing_of_lt hsK]
  exact roundUse_roundBanCandV_at_s hsK hs1

/-- Exact dated use strictly after the first active date. -/
theorem roundUse_roundOptimalPlan_of_tail {K t : ℕ} {a g θ R : ℝ}
    (hst : roundFirstBanCrossing a g θ < t) (ht1 : t + 1 < K) :
    roundUse a (roundOptimalPlan K a g θ R) t =
      (1 - a * roundK g θ) *
        (roundBanRho a g θ (roundFirstBanCrossing a g θ) *
          (R / roundPeakD K a g θ (roundFirstBanCrossing a g θ)) *
          roundK g θ ^ (t - roundFirstBanCrossing a g θ - 1)) := by
  unfold roundOptimalPlan
  rw [roundOptimalBan_eq_firstBanCrossing_of_lt (by omega)]
  exact roundUse_roundBanCandV_of_tail hst ht1

/-- Exact infinite-horizon dated use at the first active date. -/
theorem roundUse_roundOptimalPlanInf_at_firstCrossing {a g θ R : ℝ} :
    roundUse a (roundOptimalPlanInf a g θ R) (roundFirstBanCrossing a g θ) =
      (1 - a * roundBanRho a g θ (roundFirstBanCrossing a g θ)) *
        (R / roundPeakDInf a g θ (roundFirstBanCrossing a g θ)) := by
  unfold roundOptimalPlanInf
  exact roundUse_roundBanCandVInf_at_s _

/-- Exact infinite-horizon dated use strictly after the first active date. -/
theorem roundUse_roundOptimalPlanInf_of_tail {t : ℕ} {a g θ R : ℝ}
    (hst : roundFirstBanCrossing a g θ < t) :
    roundUse a (roundOptimalPlanInf a g θ R) t =
      (1 - a * roundK g θ) *
        (roundBanRho a g θ (roundFirstBanCrossing a g θ) *
          (R / roundPeakDInf a g θ (roundFirstBanCrossing a g θ)) *
          roundK g θ ^ (t - roundFirstBanCrossing a g θ - 1)) := by
  unfold roundOptimalPlanInf
  exact roundUse_roundBanCandVInf_of_tail hst

/-- If the shorter horizon ends at `t + 1`, its dated use strictly decreases
on every longer horizon. -/
theorem roundUse_roundOptimalPlan_lt_of_horizon_lt_of_terminal
    {K L t : ℕ} {a g θ R : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hg0 : 0 < g) (hg1 : g < 1)
    (hθ : 0 < θ) (hR : 0 < R) (ht : t < K) (hKL : K < L)
    (hterm : t + 1 = K) :
    roundUse a (roundOptimalPlan L a g θ R) t <
      roundUse a (roundOptimalPlan K a g θ R) t := by
  have hnext : 0 < roundOptimalPlan L a g θ R (t + 1) :=
    roundOptimalPlan_pos ha0 ha1 hg0 hR (by omega)
  have huse : roundUse a (roundOptimalPlan L a g θ R) t ≤
      roundOptimalPlan L a g θ R t := by
    unfold roundUse
    have hmul : 0 ≤ a * roundOptimalPlan L a g θ R (t + 1) :=
      mul_nonneg ha0.le hnext.le
    linarith
  have hcount := roundOptimalPlan_lt_of_horizon_lt
    (a := a) (g := g) (θ := θ) (R := R)
    ha0 ha1 hg0 hg1 hθ hR ht hKL
  rw [roundUse_roundOptimalPlan_of_succ_eq hterm]
  exact huse.trans_lt hcount

/-- At the terminal date of a finite horizon, dated use is strictly above its
infinite-horizon limit. -/
theorem roundUse_roundOptimalPlanInf_lt_of_terminal
    {K t : ℕ} {a g θ R : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hg0 : 0 < g) (hg1 : g < 1)
    (hθ : 0 < θ) (hR : 0 < R) (ht : t < K) (hterm : t + 1 = K) :
    roundUse a (roundOptimalPlanInf a g θ R) t <
      roundUse a (roundOptimalPlan K a g θ R) t := by
  have hnext : 0 < roundOptimalPlanInf a g θ R (t + 1) :=
    roundOptimalPlanInf_pos ha0 ha1 hg0 hg1 hθ hR (t + 1)
  have huse : roundUse a (roundOptimalPlanInf a g θ R) t <
      roundOptimalPlanInf a g θ R t := by
    unfold roundUse
    have hmul : 0 < a * roundOptimalPlanInf a g θ R (t + 1) :=
      mul_pos ha0 hnext
    linarith
  have hcount := roundOptimalPlanInf_lt_roundOptimalPlan_of_lt
    (a := a) (g := g) (θ := θ) (R := R)
    ha0 ha1 hg0 hg1 hθ hR ht
  rw [roundUse_roundOptimalPlan_of_succ_eq hterm]
  exact huse.trans hcount

/-- On the nonterminal stable active tail, dated use strictly decreases with
the horizon. -/
theorem roundUse_roundOptimalPlan_lt_of_horizon_lt_of_stable
    {K L t : ℕ} {a g θ R : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hg0 : 0 < g) (hg1 : g < 1)
    (hθ : 0 < θ) (hR : 0 < R)
    (hsK : roundFirstBanCrossing a g θ < K) (ht1 : t + 1 < K)
    (hKL : K < L) (hst : roundFirstBanCrossing a g θ ≤ t) :
    roundUse a (roundOptimalPlan L a g θ R) t <
      roundUse a (roundOptimalPlan K a g θ R) t := by
  have hsL : roundFirstBanCrossing a g θ < L := hsK.trans hKL
  have hD := roundPeakD_lt_of_horizon_lt
    (a := a) (g := g) (θ := θ) ha0 ha1 hg0 hsK hKL
  have hDK : 0 < roundPeakD K a g θ (roundFirstBanCrossing a g θ) :=
    roundPeakD_pos ha0 ha1 hg0 _
  have hDL : 0 < roundPeakD L a g θ (roundFirstBanCrossing a g θ) :=
    roundPeakD_pos ha0 ha1 hg0 _
  have hdiv : R / roundPeakD L a g θ (roundFirstBanCrossing a g θ) <
      R / roundPeakD K a g θ (roundFirstBanCrossing a g θ) :=
    div_lt_div_of_pos_of_lt hR hDK hDL hD
  rcases eq_or_lt_of_le hst with hts | hst
  · subst t
    rw [roundUse_roundOptimalPlan_at_firstCrossing hsL (by omega),
      roundUse_roundOptimalPlan_at_firstCrossing hsK ht1]
    exact mul_lt_mul_of_pos_left hdiv
      (one_sub_a_mul_roundBanRho_pos_of_firstCrossing ha0 ha1 hg0 hg1 hθ)
  · rw [roundUse_roundOptimalPlan_of_tail hst (by omega),
      roundUse_roundOptimalPlan_of_tail hst ht1]
    have hC : 0 < (1 - a * roundK g θ) *
        (roundBanRho a g θ (roundFirstBanCrossing a g θ) *
          roundK g θ ^ (t - roundFirstBanCrossing a g θ - 1)) := by
      exact mul_pos (one_sub_a_mul_roundK_pos ha1 hg0 hg1 hθ)
        (mul_pos (roundBanRho_pos ha0 ha1 hg0 _)
          (pow_pos (roundK_pos hg0) _))
    convert mul_lt_mul_of_pos_left hdiv hC using 1 <;> ring

/-- On the nonterminal stable active tail, finite-horizon dated use is strictly
above its infinite-horizon limit. -/
theorem roundUse_roundOptimalPlanInf_lt_of_stable
    {K t : ℕ} {a g θ R : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hg0 : 0 < g) (hg1 : g < 1)
    (hθ : 0 < θ) (hR : 0 < R)
    (hsK : roundFirstBanCrossing a g θ < K) (ht1 : t + 1 < K)
    (hst : roundFirstBanCrossing a g θ ≤ t) :
    roundUse a (roundOptimalPlanInf a g θ R) t <
      roundUse a (roundOptimalPlan K a g θ R) t := by
  have hD := roundPeakD_lt_roundPeakDInf_of_stable
    (a := a) (g := g) (θ := θ) ha0 ha1 hg0 hg1 hθ hsK
  have hDK : 0 < roundPeakD K a g θ (roundFirstBanCrossing a g θ) :=
    roundPeakD_pos ha0 ha1 hg0 _
  have hDI : 0 < roundPeakDInf a g θ (roundFirstBanCrossing a g θ) :=
    roundPeakDInf_pos ha0 ha1 hg0 hg1 hθ _
  have hdiv : R / roundPeakDInf a g θ (roundFirstBanCrossing a g θ) <
      R / roundPeakD K a g θ (roundFirstBanCrossing a g θ) :=
    div_lt_div_of_pos_of_lt hR hDK hDI hD
  rcases eq_or_lt_of_le hst with hts | hst
  · subst t
    rw [roundUse_roundOptimalPlanInf_at_firstCrossing,
      roundUse_roundOptimalPlan_at_firstCrossing hsK ht1]
    exact mul_lt_mul_of_pos_left hdiv
      (one_sub_a_mul_roundBanRho_pos_of_firstCrossing ha0 ha1 hg0 hg1 hθ)
  · rw [roundUse_roundOptimalPlanInf_of_tail hst,
      roundUse_roundOptimalPlan_of_tail hst ht1]
    have hC : 0 < (1 - a * roundK g θ) *
        (roundBanRho a g θ (roundFirstBanCrossing a g θ) *
          roundK g θ ^ (t - roundFirstBanCrossing a g θ - 1)) := by
      exact mul_pos (one_sub_a_mul_roundK_pos ha1 hg0 hg1 hθ)
        (mul_pos (roundBanRho_pos ha0 ha1 hg0 _)
          (pow_pos (roundK_pos hg0) _))
    convert mul_lt_mul_of_pos_left hdiv hC using 1 <;> ring

/-- **Strict horizon monotonicity of dated use.**  If `t` is active in the
shorter horizon, its dated use is strictly smaller on every longer horizon.
The date need not remain active: it may enter the longer ban prefix. -/
theorem roundUse_roundOptimalPlan_lt_of_horizon_lt
    {K L t : ℕ} {a g θ R : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hg0 : 0 < g) (hg1 : g < 1)
    (hθ : 0 < θ) (hR : 0 < R) (hK : 1 ≤ K) (ht : t < K) (hKL : K < L)
    (hact : roundOptimalBan K a g θ ≤ t) :
    roundUse a (roundOptimalPlan L a g θ R) t <
      roundUse a (roundOptimalPlan K a g θ R) t := by
  by_cases hsK : roundFirstBanCrossing a g θ < K
  · by_cases hterm : t + 1 = K
    · exact roundUse_roundOptimalPlan_lt_of_horizon_lt_of_terminal
        ha0 ha1 hg0 hg1 hθ hR ht hKL hterm
    · have ht1 : t + 1 < K := by omega
      have hban : roundOptimalBan K a g θ = roundFirstBanCrossing a g θ :=
        roundOptimalBan_eq_firstBanCrossing_of_lt hsK
      have hst : roundFirstBanCrossing a g θ ≤ t := by
        simpa only [hban] using hact
      exact roundUse_roundOptimalPlan_lt_of_horizon_lt_of_stable
        ha0 ha1 hg0 hg1 hθ hR hsK ht1 hKL hst
  · have hcap : K - 1 ≤ roundFirstBanCrossing a g θ := by omega
    have hban : roundOptimalBan K a g θ = K - 1 :=
      roundOptimalBan_eq_cap_of_le hcap
    have hterm : t + 1 = K := by
      rw [hban] at hact
      omega
    exact roundUse_roundOptimalPlan_lt_of_horizon_lt_of_terminal
      ha0 ha1 hg0 hg1 hθ hR ht hKL hterm

/-- Extending the horizon by one date strictly lowers dated use at every date
that is active in the shorter plan. -/
theorem roundUse_roundOptimalPlan_succ_lt
    {K t : ℕ} {a g θ R : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hg0 : 0 < g) (hg1 : g < 1)
    (hθ : 0 < θ) (hR : 0 < R) (hK : 1 ≤ K) (ht : t < K)
    (hact : roundOptimalBan K a g θ ≤ t) :
    roundUse a (roundOptimalPlan (K + 1) a g θ R) t <
      roundUse a (roundOptimalPlan K a g θ R) t :=
  roundUse_roundOptimalPlan_lt_of_horizon_lt
    ha0 ha1 hg0 hg1 hθ hR hK ht (Nat.lt_succ_self K) hact

/-- At every date active in a finite canonical plan, dated use is strictly
above its infinite-horizon limit. -/
theorem roundUse_roundOptimalPlanInf_lt_of_active
    {K t : ℕ} {a g θ R : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hg0 : 0 < g) (hg1 : g < 1)
    (hθ : 0 < θ) (hR : 0 < R) (hK : 1 ≤ K) (ht : t < K)
    (hact : roundOptimalBan K a g θ ≤ t) :
    roundUse a (roundOptimalPlanInf a g θ R) t <
      roundUse a (roundOptimalPlan K a g θ R) t := by
  by_cases hsK : roundFirstBanCrossing a g θ < K
  · by_cases hterm : t + 1 = K
    · exact roundUse_roundOptimalPlanInf_lt_of_terminal
        ha0 ha1 hg0 hg1 hθ hR ht hterm
    · have ht1 : t + 1 < K := by omega
      have hban : roundOptimalBan K a g θ = roundFirstBanCrossing a g θ :=
        roundOptimalBan_eq_firstBanCrossing_of_lt hsK
      have hst : roundFirstBanCrossing a g θ ≤ t := by
        simpa only [hban] using hact
      exact roundUse_roundOptimalPlanInf_lt_of_stable
        ha0 ha1 hg0 hg1 hθ hR hsK ht1 hst
  · have hcap : K - 1 ≤ roundFirstBanCrossing a g θ := by omega
    have hban : roundOptimalBan K a g θ = K - 1 :=
      roundOptimalBan_eq_cap_of_le hcap
    have hterm : t + 1 = K := by
      rw [hban] at hact
      omega
    exact roundUse_roundOptimalPlanInf_lt_of_terminal
      ha0 ha1 hg0 hg1 hθ hR ht hterm

/-- The infinite-horizon dated use is below every finite-horizon value at every
in-horizon date, including dates before the finite ban. -/
theorem roundUse_roundOptimalPlanInf_le_of_lt
    {K t : ℕ} {a g θ R : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hg0 : 0 < g) (hg1 : g < 1)
    (hθ : 0 < θ) (hR : 0 < R) (hK : 1 ≤ K) (ht : t < K) :
    roundUse a (roundOptimalPlanInf a g θ R) t ≤
      roundUse a (roundOptimalPlan K a g θ R) t := by
  by_cases hact : roundOptimalBan K a g θ ≤ t
  · exact (roundUse_roundOptimalPlanInf_lt_of_active
      ha0 ha1 hg0 hg1 hθ hR hK ht hact).le
  · have htban : t < roundOptimalBan K a g θ := by omega
    have hfin : roundUse a (roundOptimalPlan K a g θ R) t = 0 :=
      roundUse_roundOptimalPlan_eq_zero_of_lt
        ha0 ha1 hg0 hg1 hθ hR hK ht htban
    have hts0 : t < roundFirstBanCrossing a g θ := by
      by_cases hsK : roundFirstBanCrossing a g θ < K
      · have hban : roundOptimalBan K a g θ = roundFirstBanCrossing a g θ :=
          roundOptimalBan_eq_firstBanCrossing_of_lt hsK
        rwa [hban] at htban
      · have hcap : K - 1 ≤ roundFirstBanCrossing a g θ := by omega
        have hban : roundOptimalBan K a g θ = K - 1 :=
          roundOptimalBan_eq_cap_of_le hcap
        rw [hban] at htban
        omega
    have hinf : roundUse a (roundOptimalPlanInf a g θ R) t = 0 := by
      unfold roundOptimalPlanInf
      exact roundUse_roundBanCandVInf_of_ban hts0
    rw [hfin, hinf]

/-- **Strict decrease of the dated-use truncation error.**  Activity is needed
only in the shorter horizon; the longer date may have entered its ban prefix. -/
theorem dist_roundUse_roundOptimalPlan_lt_of_horizon_lt
    {K L t : ℕ} {a g θ R : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hg0 : 0 < g) (hg1 : g < 1)
    (hθ : 0 < θ) (hR : 0 < R) (hK : 1 ≤ K) (ht : t < K) (hKL : K < L)
    (hact : roundOptimalBan K a g θ ≤ t) :
    dist (roundUse a (roundOptimalPlan L a g θ R) t)
        (roundUse a (roundOptimalPlanInf a g θ R) t) <
      dist (roundUse a (roundOptimalPlan K a g θ R) t)
        (roundUse a (roundOptimalPlanInf a g θ R) t) := by
  have hLK := roundUse_roundOptimalPlan_lt_of_horizon_lt
    ha0 ha1 hg0 hg1 hθ hR hK ht hKL hact
  have hIK := roundUse_roundOptimalPlanInf_lt_of_active
    ha0 ha1 hg0 hg1 hθ hR hK ht hact
  have hIL := roundUse_roundOptimalPlanInf_le_of_lt
    (K := L) (t := t) ha0 ha1 hg0 hg1 hθ hR (hK.trans hKL.le) (by omega)
  rw [Real.dist_eq, Real.dist_eq,
    abs_of_nonneg (sub_nonneg.mpr hIL),
    abs_of_nonneg (sub_nonneg.mpr hIK.le)]
  linarith

end SafeAgents.TwoRates
