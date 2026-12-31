import Trial.Power.Axioms.TwoRatesPlanDynamics

/-!
# Sharp plan-coordinate truncation asymptotics

The merged asymptotic theorem identifies the limit of the normalised
coordinate error of a fixed-ban plan as `roundBanPlanTruncationAsymptoticConst`.
Here we record that this limit is a strict lower bound for every finite-horizon
normalised error, and that it is the largest constant with that property.
Thus the asymptotic constant is sharp as a lower bound.  The same statements
are transferred to the canonical optimal plan, and the geometric upper-bound
constant `roundBanPlanTruncationConst` is strictly larger.
-/

namespace SafeAgents.TwoRates

open Filter Set
open scoped Topology

/-- Every normalised coordinate error of a fixed-ban plan is strictly larger
than its asymptotic constant. -/
theorem roundBanPlanTruncationAsymptoticConst_lt_error_div
    {a g θ R : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hg0 : 0 < g) (hg1 : g < 1) (hθ : 0 < θ) (hR : 0 < R)
    (s t N : ℕ) (ht : t < N + s + 1) :
    roundBanPlanTruncationAsymptoticConst a g θ R s t <
      (roundBanCandV (N + s + 1) a g θ R s t -
        roundBanCandVInf a g θ R s t) / roundK g θ ^ N := by
  have hD : 0 < roundPeakD (N + s + 1) a g θ s :=
    roundPeakD_pos (K := N + s + 1) ha0 ha1 hg0 s
  have hE : 0 < roundPeakDInf a g θ s :=
    roundPeakDInf_pos ha0 ha1 hg0 hg1 hθ s
  have hgap := roundPeakDInf_sub_roundPeakD_add_ban
    (a := a) (g := g) (θ := θ) hg0 hg1 hθ N s
  have hApos : 0 < (1 - a) * roundBanRho a g θ s :=
    mul_pos (sub_pos.mpr ha1) (roundBanRho_pos ha0 ha1 hg0 s)
  have hdenpos : 0 < 1 - roundK g θ :=
    sub_pos.mpr (roundK_lt_one hg0 hg1 hθ)
  have htailpos : 0 < roundK g θ ^ N / (1 - roundK g θ) :=
    div_pos (pow_pos (roundK_pos hg0) N) hdenpos
  have hDlt : roundPeakD (N + s + 1) a g θ s < roundPeakDInf a g θ s := by
    have hpos : 0 < (1 - a) * roundBanRho a g θ s *
        (roundK g θ ^ N / (1 - roundK g θ)) :=
      mul_pos hApos htailpos
    linarith
  have hW : 0 < roundBanPlanWeight a g θ s t :=
    roundBanPlanWeight_pos ha0 ha1 hg0 s t
  have hT : 0 < roundBanTailNormCoeff a g θ s :=
    roundBanTailNormCoeff_pos ha1 ha0 hg0 hg1 hθ s
  have hnum : 0 < roundBanPlanWeight a g θ s t * R *
      roundBanTailNormCoeff a g θ s :=
    mul_pos (mul_pos hW hR) hT
  rw [roundBanCandV_sub_roundBanCandVInf_div_pow_add_ban
      (N := N) (s := s) (t := t) (a := a) (g := g) (θ := θ) (R := R)
      ha0 ha1 hg0 hg1 hθ ht,
    roundBanPlanTruncationAsymptoticConst]
  have hltden : roundPeakD (N + s + 1) a g θ s * roundPeakDInf a g θ s <
      roundPeakDInf a g θ s * roundPeakDInf a g θ s := by
    have := mul_lt_mul_of_pos_right hDlt hE
    linarith
  calc
    roundBanPlanWeight a g θ s t * R * roundBanTailNormCoeff a g θ s /
        (roundPeakDInf a g θ s * roundPeakDInf a g θ s)
      < roundBanPlanWeight a g θ s t * R * roundBanTailNormCoeff a g θ s /
        (roundPeakD (N + s + 1) a g θ s * roundPeakDInf a g θ s) :=
      div_lt_div_of_pos_left hnum (mul_pos hD hE) hltden
    _ = roundBanPlanWeight a g θ s t * R * roundBanTailNormCoeff a g θ s /
        (roundPeakD (N + s + 1) a g θ s * roundPeakDInf a g θ s) := rfl

/-- A constant bounds every normalised fixed-ban coordinate error from below
exactly when it is at most the asymptotic constant. -/
theorem roundBanPlanTruncationAsymptoticConst_le_iff_forall_le
    {a g θ R : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hg0 : 0 < g) (hg1 : g < 1) (hθ : 0 < θ) (hR : 0 < R)
    (s t : ℕ) (c : ℝ) :
    (∀ N : ℕ, t < N + s + 1 →
      c ≤ (roundBanCandV (N + s + 1) a g θ R s t -
        roundBanCandVInf a g θ R s t) / roundK g θ ^ N) ↔
      c ≤ roundBanPlanTruncationAsymptoticConst a g θ R s t := by
  constructor
  · intro hc
    have ht := tendsto_roundBanCandV_sub_roundBanCandVInf_div_pow_add_ban
      (a := a) (g := g) (θ := θ) (R := R) ha0 ha1 hg0 hg1 hθ s t
    exact ge_of_tendsto ht (by
      filter_upwards [eventually_ge_atTop t] with N hN
      exact hc N (by omega))
  · intro hc N hN
    exact hc.trans
      (roundBanPlanTruncationAsymptoticConst_lt_error_div
        (N := N) ha0 ha1 hg0 hg1 hθ hR s t hN).le

/-- The sharp asymptotic constant is strictly smaller than the merged
geometric upper-bound constant. -/
theorem roundBanPlanTruncationAsymptoticConst_lt_truncationConst
    {a g θ R : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hg0 : 0 < g) (hg1 : g < 1) (hθ : 0 < θ) (hR : 0 < R)
    (s t : ℕ) :
    roundBanPlanTruncationAsymptoticConst a g θ R s t <
      roundBanPlanTruncationConst a g θ R s t := by
  have hE : 0 < roundPeakDInf a g θ s :=
    roundPeakDInf_pos ha0 ha1 hg0 hg1 hθ s
  have hE1 : 1 < roundPeakDInf a g θ s := by
    unfold roundPeakDInf
    have hApos : 0 < (1 - a) * roundBanRho a g θ s :=
      mul_pos (sub_pos.mpr ha1) (roundBanRho_pos ha0 ha1 hg0 s)
    have hinvpos : 0 < 1 / (1 - roundK g θ) :=
      one_div_pos.mpr (sub_pos.mpr (roundK_lt_one hg0 hg1 hθ))
    linarith [mul_pos hApos hinvpos]
  have hW : 0 < roundBanPlanWeight a g θ s t :=
    roundBanPlanWeight_pos ha0 ha1 hg0 s t
  have hT : 0 < roundBanTailNormCoeff a g θ s :=
    roundBanTailNormCoeff_pos ha1 ha0 hg0 hg1 hθ s
  have hnum : 0 < roundBanPlanWeight a g θ s t * R *
      roundBanTailNormCoeff a g θ s :=
    mul_pos (mul_pos hW hR) hT
  have hD2 : 1 < roundPeakDInf a g θ s * roundPeakDInf a g θ s := by
    nlinarith
  unfold roundBanPlanTruncationAsymptoticConst roundBanPlanTruncationConst
  rw [div_lt_iff₀ (mul_pos hE hE)]
  have hmul : roundBanPlanWeight a g θ s t * R * roundBanTailNormCoeff a g θ s <
      R * roundBanPlanWeight a g θ s t * roundBanTailNormCoeff a g θ s *
        (roundPeakDInf a g θ s * roundPeakDInf a g θ s) := by
    have hEq : R * roundBanPlanWeight a g θ s t * roundBanTailNormCoeff a g θ s =
        roundBanPlanWeight a g θ s t * R * roundBanTailNormCoeff a g θ s := by ring
    rw [hEq]
    nlinarith [mul_pos hnum (sub_pos.mpr hD2)]
  exact hmul

end SafeAgents.TwoRates
