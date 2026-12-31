import Trial.Power.Axioms.TwoRatesPlanDynamics
import Trial.Power.Axioms.PlanUseHorizonMonotonicity

/-!
# Sharp geometric truncation asymptotics for dated use

Dated use is the difference of adjacent plan coordinates.  Consequently its
truncation error has the same geometric rate as the coordinate error, with
asymptotic constant given by the corresponding difference of coordinate
constants.  This file makes that plan-level consequence explicit.
-/

namespace SafeAgents.TwoRates

open Filter
open scoped Topology

/-- The sharp constant in the geometric truncation asymptotics of dated use.
It is the difference of the adjacent coordinate asymptotic constants. -/
noncomputable def roundUseTruncationAsymptoticConst
    (a g θ R : ℝ) (t : ℕ) : ℝ :=
  roundBanPlanTruncationAsymptoticConst a g θ R
      (roundFirstBanCrossing a g θ) t -
    a * roundBanPlanTruncationAsymptoticConst a g θ R
      (roundFirstBanCrossing a g θ) (t + 1)

/-- **Sharp first-order dated-use truncation asymptotics.**  On horizons
`N + s₀ + 1`, the dated-use error divided by `roundK ^ N` converges to the
explicit adjacent-coordinate constant. -/
theorem tendsto_roundUse_roundOptimalPlan_sub_roundOptimalPlanInf_div_pow_add_firstBanCrossing
    {a g θ R : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hg0 : 0 < g) (hg1 : g < 1) (hθ : 0 < θ) (t : ℕ) :
    Tendsto
      (fun N : ℕ =>
        (roundUse a
            (roundOptimalPlan (N + roundFirstBanCrossing a g θ + 1) a g θ R) t -
          roundUse a (roundOptimalPlanInf a g θ R) t) / roundK g θ ^ N)
      atTop (nhds (roundUseTruncationAsymptoticConst a g θ R t)) := by
  have ht := tendsto_roundOptimalPlan_sub_roundOptimalPlanInf_div_pow_add_firstBanCrossing
    (a := a) (g := g) (θ := θ) (R := R) ha0 ha1 hg0 hg1 hθ t
  have ht1 := tendsto_roundOptimalPlan_sub_roundOptimalPlanInf_div_pow_add_firstBanCrossing
    (a := a) (g := g) (θ := θ) (R := R) ha0 ha1 hg0 hg1 hθ (t + 1)
  have h := ht.sub (ht1.const_mul a)
  apply h.congr'
  filter_upwards [] with N
  unfold roundUse
  ring

/-- On the nonterminal stable tail, one more date multiplies finite-horizon
 dated use by exactly `roundK`. -/
theorem roundUse_roundOptimalPlan_succ_eq_tail
    {K t : ℕ} {a g θ R : ℝ}
    (hst : roundFirstBanCrossing a g θ < t) (ht2 : t + 2 < K) :
    roundUse a (roundOptimalPlan K a g θ R) (t + 1) =
      roundK g θ * roundUse a (roundOptimalPlan K a g θ R) t := by
  rw [roundUse_roundOptimalPlan_of_tail (by omega) (by omega),
    roundUse_roundOptimalPlan_of_tail hst (by omega)]
  rw [show t + 1 - roundFirstBanCrossing a g θ - 1 =
    (t - roundFirstBanCrossing a g θ - 1) + 1 by omega, pow_succ]
  ring

/-- On the stable tail, one more date multiplies infinite-horizon dated use by
exactly `roundK`. -/
theorem roundUse_roundOptimalPlanInf_succ_eq_tail
    {t : ℕ} {a g θ R : ℝ}
    (hst : roundFirstBanCrossing a g θ < t) :
    roundUse a (roundOptimalPlanInf a g θ R) (t + 1) =
      roundK g θ * roundUse a (roundOptimalPlanInf a g θ R) t := by
  rw [roundUse_roundOptimalPlanInf_of_tail (by omega),
    roundUse_roundOptimalPlanInf_of_tail hst]
  rw [show t + 1 - roundFirstBanCrossing a g θ - 1 =
    (t - roundFirstBanCrossing a g θ - 1) + 1 by omega, pow_succ]
  ring

/-- On the stable active tail, dated use times the stock normalisation is
independent of the horizon.  This is the exact cross-horizon form of the
common-numerator formulas. -/
theorem roundUse_roundOptimalPlan_mul_roundPeakD_eq_of_stable
    {K L t : ℕ} {a g θ R : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hg0 : 0 < g)
    (hsK : roundFirstBanCrossing a g θ < K) (ht1 : t + 1 < K)
    (hKL : K < L) (hst : roundFirstBanCrossing a g θ ≤ t) :
    roundUse a (roundOptimalPlan K a g θ R) t *
        roundPeakD K a g θ (roundFirstBanCrossing a g θ) =
      roundUse a (roundOptimalPlan L a g θ R) t *
        roundPeakD L a g θ (roundFirstBanCrossing a g θ) := by
  have hsL : roundFirstBanCrossing a g θ < L := hsK.trans hKL
  have hDK : roundPeakD K a g θ (roundFirstBanCrossing a g θ) ≠ 0 :=
    (roundPeakD_pos ha0 ha1 hg0 _).ne'
  have hDL : roundPeakD L a g θ (roundFirstBanCrossing a g θ) ≠ 0 :=
    (roundPeakD_pos ha0 ha1 hg0 _).ne'
  rcases eq_or_lt_of_le hst with hts | hst
  · subst t
    rw [roundUse_roundOptimalPlan_at_firstCrossing hsK ht1,
      roundUse_roundOptimalPlan_at_firstCrossing hsL (by omega)]
    field_simp [hDK, hDL]
  · rw [roundUse_roundOptimalPlan_of_tail hst ht1,
      roundUse_roundOptimalPlan_of_tail hst (by omega)]
    field_simp [hDK, hDL]

/-- The adjacent coordinate weights have a positive dated-use difference on
the active tail.  At the first active date the hypothesis is exactly the
first-crossing positivity condition; afterwards it follows from `a * roundK < 1`. -/
theorem roundBanPlanWeight_sub_a_succ_pos
    {a g θ : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hg0 : 0 < g) (hg1 : g < 1) (hθ : 0 < θ)
    {s t : ℕ} (hst : s ≤ t)
    (hfirst : 0 < 1 - a * roundBanRho a g θ s) :
    0 < roundBanPlanWeight a g θ s t -
      a * roundBanPlanWeight a g θ s (t + 1) := by
  rcases eq_or_lt_of_le hst with hts | hst
  · subst t
    have hw0 : roundBanPlanWeight a g θ s s = 1 := by
      unfold roundBanPlanWeight
      rw [ite_eq_left le_rfl]
      simp
    have hw1 : roundBanPlanWeight a g θ s (s + 1) = roundBanRho a g θ s := by
      unfold roundBanPlanWeight
      rw [ite_eq_right (by omega)]
      rw [show s + 1 - s - 1 = 0 by omega, pow_zero, mul_one]
    rwa [hw0, hw1]
  · have hw0 : roundBanPlanWeight a g θ s t =
        roundBanRho a g θ s * roundK g θ ^ (t - s - 1) := by
      unfold roundBanPlanWeight
      rw [ite_eq_right (by omega)]
    have hw1 : roundBanPlanWeight a g θ s (t + 1) =
        roundBanRho a g θ s * roundK g θ ^ (t + 1 - s - 1) := by
      unfold roundBanPlanWeight
      rw [ite_eq_right (by omega)]
    rw [hw0, hw1,
      show t + 1 - s - 1 = (t - s - 1) + 1 by omega, pow_succ]
    have hpos : 0 < roundBanRho a g θ s * roundK g θ ^ (t - s - 1) *
        (1 - a * roundK g θ) :=
      mul_pos
        (mul_pos (roundBanRho_pos ha0 ha1 hg0 s)
          (pow_pos (roundK_pos hg0) _))
        (one_sub_a_mul_roundK_pos ha1 hg0 hg1 hθ)
    convert hpos using 1
    ring

/-- On the active support the sharp dated-use asymptotic constant is strictly
positive (before the ban it is zero, consistently with zero dated use). -/
theorem roundUseTruncationAsymptoticConst_pos_of_active
    {a g θ R : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hg0 : 0 < g) (hg1 : g < 1) (hθ : 0 < θ) (hR : 0 < R)
    {t : ℕ} (hst : roundFirstBanCrossing a g θ ≤ t) :
    0 < roundUseTruncationAsymptoticConst a g θ R t := by
  have hfirst : 0 < 1 - a * roundBanRho a g θ (roundFirstBanCrossing a g θ) :=
    one_sub_a_mul_roundBanRho_pos_of_firstCrossing ha0 ha1 hg0 hg1 hθ
  have hfactor : 0 < roundBanPlanWeight a g θ (roundFirstBanCrossing a g θ) t -
      a * roundBanPlanWeight a g θ (roundFirstBanCrossing a g θ) (t + 1) :=
    roundBanPlanWeight_sub_a_succ_pos ha0 ha1 hg0 hg1 hθ hst hfirst
  have hQ : 0 < R * roundBanTailNormCoeff a g θ (roundFirstBanCrossing a g θ) /
      (roundPeakDInf a g θ (roundFirstBanCrossing a g θ) *
        roundPeakDInf a g θ (roundFirstBanCrossing a g θ)) :=
    div_pos
      (mul_pos hR (roundBanTailNormCoeff_pos ha1 ha0 hg0 hg1 hθ _))
      (mul_pos (roundPeakDInf_pos ha0 ha1 hg0 hg1 hθ _)
        (roundPeakDInf_pos ha0 ha1 hg0 hg1 hθ _))
  have hC (u : ℕ) :
      roundBanPlanTruncationAsymptoticConst a g θ R (roundFirstBanCrossing a g θ) u =
        roundBanPlanWeight a g θ (roundFirstBanCrossing a g θ) u *
          (R * roundBanTailNormCoeff a g θ (roundFirstBanCrossing a g θ) /
            (roundPeakDInf a g θ (roundFirstBanCrossing a g θ) *
              roundPeakDInf a g θ (roundFirstBanCrossing a g θ))) := by
    unfold roundBanPlanTruncationAsymptoticConst
    ring
  unfold roundUseTruncationAsymptoticConst
  rw [hC t, hC (t + 1)]
  have hpos := mul_pos hfactor hQ
  convert hpos using 1
  ring

/-- Before the ban, adjacent coordinate weights cancel exactly in dated use. -/
theorem roundBanPlanWeight_sub_a_succ_eq_zero_of_lt
    {a g θ : ℝ} {s t : ℕ} (ht : t < s) :
    roundBanPlanWeight a g θ s t -
      a * roundBanPlanWeight a g θ s (t + 1) = 0 := by
  have hw0 : roundBanPlanWeight a g θ s t = a ^ (s - t) := by
    unfold roundBanPlanWeight
    rw [ite_eq_left (by omega)]
  have hw1 : roundBanPlanWeight a g θ s (t + 1) = a ^ (s - (t + 1)) := by
    unfold roundBanPlanWeight
    rw [ite_eq_left (by omega)]
  rw [hw0, hw1, show s - t = (s - (t + 1)) + 1 by omega, pow_succ]
  ring

/-- Before the first active date the dated-use asymptotic constant vanishes. -/
theorem roundUseTruncationAsymptoticConst_eq_zero_of_lt
    {a g θ R : ℝ} {t : ℕ} (ht : t < roundFirstBanCrossing a g θ) :
    roundUseTruncationAsymptoticConst a g θ R t = 0 := by
  have hweights := roundBanPlanWeight_sub_a_succ_eq_zero_of_lt
    (a := a) (g := g) (θ := θ) ht
  have hC (u : ℕ) :
      roundBanPlanTruncationAsymptoticConst a g θ R (roundFirstBanCrossing a g θ) u =
        roundBanPlanWeight a g θ (roundFirstBanCrossing a g θ) u *
          (R * roundBanTailNormCoeff a g θ (roundFirstBanCrossing a g θ) /
            (roundPeakDInf a g θ (roundFirstBanCrossing a g θ) *
              roundPeakDInf a g θ (roundFirstBanCrossing a g θ))) := by
    unfold roundBanPlanTruncationAsymptoticConst
    ring
  unfold roundUseTruncationAsymptoticConst
  rw [hC t, hC (t + 1)]
  calc
    roundBanPlanWeight a g θ (roundFirstBanCrossing a g θ) t *
          (R * roundBanTailNormCoeff a g θ (roundFirstBanCrossing a g θ) /
            (roundPeakDInf a g θ (roundFirstBanCrossing a g θ) *
              roundPeakDInf a g θ (roundFirstBanCrossing a g θ))) -
        a * (roundBanPlanWeight a g θ (roundFirstBanCrossing a g θ) (t + 1) *
          (R * roundBanTailNormCoeff a g θ (roundFirstBanCrossing a g θ) /
            (roundPeakDInf a g θ (roundFirstBanCrossing a g θ) *
              roundPeakDInf a g θ (roundFirstBanCrossing a g θ)))) =
        (roundBanPlanWeight a g θ (roundFirstBanCrossing a g θ) t -
          a * roundBanPlanWeight a g θ (roundFirstBanCrossing a g θ) (t + 1)) *
          (R * roundBanTailNormCoeff a g θ (roundFirstBanCrossing a g θ) /
            (roundPeakDInf a g θ (roundFirstBanCrossing a g θ) *
              roundPeakDInf a g θ (roundFirstBanCrossing a g θ))) := by ring
    _ = 0 := by rw [hweights, zero_mul]

end SafeAgents.TwoRates
