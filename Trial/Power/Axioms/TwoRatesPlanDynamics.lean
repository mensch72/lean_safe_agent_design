import Trial.Power.Axioms.TwoRatesPlanTruncation

/-!
# Sharp plan-coordinate truncation and stabilisation of the optimal ban

The merged coordinate estimate bounds the plan error by a Lipschitz constant.
Here we use the exact geometric tail of the stock normalisation to compute the
first-order coordinate asymptotics.  We also record that the canonical optimal
ban is eventually constant, hence convergent, at the first negative crossing.
-/

namespace SafeAgents.TwoRates

open Filter
open scoped Topology

/-- The canonical optimal ban is eventually equal to the first negative crossing. -/
theorem eventuallyEq_roundOptimalBan_firstBanCrossing (a g θ : ℝ) :
    (fun K : ℕ => roundOptimalBan K a g θ) =ᶠ[atTop]
      (fun _ : ℕ => roundFirstBanCrossing a g θ) := by
  filter_upwards [eventually_gt_atTop (roundFirstBanCrossing a g θ)] with K hK
  exact roundOptimalBan_eq_firstBanCrossing_of_lt hK

/-- The canonical optimal ban length converges to the first negative crossing. -/
theorem tendsto_roundOptimalBan_firstBanCrossing (a g θ : ℝ) :
    Tendsto (fun K : ℕ => roundOptimalBan K a g θ) atTop
      (nhds (roundFirstBanCrossing a g θ)) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop (roundFirstBanCrossing a g θ)] with K hK
  exact (roundOptimalBan_eq_firstBanCrossing_of_lt hK).symm

/-- The sharp constant in the geometric truncation asymptotics of one coordinate
of a fixed-ban plan. -/
noncomputable def roundBanPlanTruncationAsymptoticConst
    (a g θ R : ℝ) (s t : ℕ) : ℝ :=
  roundBanPlanWeight a g θ s t * R * roundBanTailNormCoeff a g θ s /
    (roundPeakDInf a g θ s * roundPeakDInf a g θ s)

/-- The sharp coordinate asymptotic constant is strictly positive. -/
theorem roundBanPlanTruncationAsymptoticConst_pos {a g θ R : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hg0 : 0 < g) (hg1 : g < 1)
    (hθ : 0 < θ) (hR : 0 < R) (s t : ℕ) :
    0 < roundBanPlanTruncationAsymptoticConst a g θ R s t := by
  unfold roundBanPlanTruncationAsymptoticConst
  exact div_pos
    (mul_pos
      (mul_pos (roundBanPlanWeight_pos ha0 ha1 hg0 s t) hR)
      (roundBanTailNormCoeff_pos ha1 ha0 hg0 hg1 hθ s))
    (mul_pos (roundPeakDInf_pos ha0 ha1 hg0 hg1 hθ s)
      (roundPeakDInf_pos ha0 ha1 hg0 hg1 hθ s))

/-- The exact coordinate error on a shifted horizon.  The finite-horizon
coordinate is larger because its stock normalisation is smaller. -/
theorem roundBanCandV_sub_roundBanCandVInf_add_ban {N s t : ℕ} {a g θ R : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hg0 : 0 < g) (hg1 : g < 1)
    (hθ : 0 < θ) (ht : t < N + s + 1) :
    roundBanCandV (N + s + 1) a g θ R s t - roundBanCandVInf a g θ R s t =
      roundBanPlanWeight a g θ s t * R * roundBanTailNormCoeff a g θ s *
        roundK g θ ^ N /
        (roundPeakD (N + s + 1) a g θ s * roundPeakDInf a g θ s) := by
  have hr0 : 0 < roundK g θ := roundK_pos hg0
  have hr1 : roundK g θ < 1 := roundK_lt_one hg0 hg1 hθ
  have hD : 0 < roundPeakD (N + s + 1) a g θ s :=
    roundPeakD_pos ha0 ha1 hg0 s
  have hE : 0 < roundPeakDInf a g θ s :=
    roundPeakDInf_pos ha0 ha1 hg0 hg1 hθ s
  have hfin : roundBanCandV (N + s + 1) a g θ R s t =
      roundBanPlanWeight a g θ s t *
        (R / roundPeakD (N + s + 1) a g θ s) := by
    unfold roundBanPlanWeight
    by_cases hts : t ≤ s
    · rw [ite_eq_left hts, roundBanCandV_of_ban a g θ R s ht hts]
    · have hst : s < t := by omega
      rw [ite_eq_right hts, roundBanCandV_of_tail a g θ R s ht hst]
      ring
  have hinf : roundBanCandVInf a g θ R s t =
      roundBanPlanWeight a g θ s t * (R / roundPeakDInf a g θ s) := by
    unfold roundBanPlanWeight
    by_cases hts : t ≤ s
    · rw [ite_eq_left hts]
      simp only [roundBanCandVInf, ite_eq_left hts]
    · have hst : s < t := by omega
      rw [ite_eq_right hts]
      simp only [roundBanCandVInf, ite_eq_right hts]
      ring
  rw [hfin, hinf]
  calc
    roundBanPlanWeight a g θ s t * (R / roundPeakD (N + s + 1) a g θ s) -
        roundBanPlanWeight a g θ s t * (R / roundPeakDInf a g θ s) =
        roundBanPlanWeight a g θ s t * R *
          (roundPeakDInf a g θ s - roundPeakD (N + s + 1) a g θ s) /
          (roundPeakD (N + s + 1) a g θ s * roundPeakDInf a g θ s) := by
      field_simp [hD.ne', hE.ne']
    _ = roundBanPlanWeight a g θ s t * R * roundBanTailNormCoeff a g θ s *
        roundK g θ ^ N /
        (roundPeakD (N + s + 1) a g θ s * roundPeakDInf a g θ s) := by
      rw [roundPeakDInf_sub_roundPeakD_add_ban (a := a) (g := g) (θ := θ)
        hg0 hg1 hθ N s]
      unfold roundBanTailNormCoeff
      field_simp [hD.ne', hE.ne', (sub_pos.mpr hr1).ne']

/-- Before truncation, every in-horizon fixed-ban coordinate lies strictly above
its infinite-horizon limit. -/
theorem roundBanCandVInf_lt_roundBanCandV_add_ban {N s t : ℕ} {a g θ R : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hg0 : 0 < g) (hg1 : g < 1)
    (hθ : 0 < θ) (hR : 0 < R) (ht : t < N + s + 1) :
    roundBanCandVInf a g θ R s t < roundBanCandV (N + s + 1) a g θ R s t := by
  have hEq := roundBanCandV_sub_roundBanCandVInf_add_ban
    (N := N) (s := s) (t := t) (a := a) (g := g) (θ := θ) (R := R)
    ha0 ha1 hg0 hg1 hθ ht
  have hnum : 0 < roundBanPlanWeight a g θ s t * R *
      roundBanTailNormCoeff a g θ s * roundK g θ ^ N :=
    mul_pos
      (mul_pos
        (mul_pos (roundBanPlanWeight_pos ha0 ha1 hg0 s t) hR)
        (roundBanTailNormCoeff_pos ha1 ha0 hg0 hg1 hθ s))
      (pow_pos (roundK_pos hg0) N)
  have hpos : 0 < roundBanPlanWeight a g θ s t * R *
      roundBanTailNormCoeff a g θ s * roundK g θ ^ N /
      (roundPeakD (N + s + 1) a g θ s * roundPeakDInf a g θ s) :=
    div_pos hnum
      (mul_pos (roundPeakD_pos ha0 ha1 hg0 s)
        (roundPeakDInf_pos ha0 ha1 hg0 hg1 hθ s))
  rw [← hEq] at hpos
  linarith

/-- The exact normalised coordinate error on a shifted horizon. -/
theorem roundBanCandV_sub_roundBanCandVInf_div_pow_add_ban {N s t : ℕ} {a g θ R : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hg0 : 0 < g) (hg1 : g < 1)
    (hθ : 0 < θ) (ht : t < N + s + 1) :
    (roundBanCandV (N + s + 1) a g θ R s t - roundBanCandVInf a g θ R s t) /
        roundK g θ ^ N =
      roundBanPlanWeight a g θ s t * R * roundBanTailNormCoeff a g θ s /
        (roundPeakD (N + s + 1) a g θ s * roundPeakDInf a g θ s) := by
  rw [roundBanCandV_sub_roundBanCandVInf_add_ban
    (N := N) (s := s) (t := t) (a := a) (g := g) (θ := θ) (R := R)
    ha0 ha1 hg0 hg1 hθ ht]
  have hr : roundK g θ ^ N ≠ 0 := pow_ne_zero N (roundK_pos hg0).ne'
  have hD : roundPeakD (N + s + 1) a g θ s ≠ 0 :=
    (roundPeakD_pos ha0 ha1 hg0 s).ne'
  have hE : roundPeakDInf a g θ s ≠ 0 :=
    (roundPeakDInf_pos ha0 ha1 hg0 hg1 hθ s).ne'
  field_simp [hr, hD, hE]

/-- **Sharp first-order coordinate truncation asymptotics.**  On horizons
`N + s + 1`, the fixed-ban coordinate error divided by `roundK ^ N` converges
to the explicit constant `roundBanPlanTruncationAsymptoticConst`. -/
theorem tendsto_roundBanCandV_sub_roundBanCandVInf_div_pow_add_ban
    {a g θ R : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hg0 : 0 < g) (hg1 : g < 1) (hθ : 0 < θ) (s t : ℕ) :
    Tendsto
      (fun N : ℕ =>
        (roundBanCandV (N + s + 1) a g θ R s t - roundBanCandVInf a g θ R s t) /
          roundK g θ ^ N)
      atTop (nhds (roundBanPlanTruncationAsymptoticConst a g θ R s t)) := by
  have hD := tendsto_roundPeakD_add_ban (a := a) (g := g) (θ := θ)
    hg0 hg1 hθ s
  have hE : roundPeakDInf a g θ s ≠ 0 :=
    (roundPeakDInf_pos ha0 ha1 hg0 hg1 hθ s).ne'
  have hlim : Tendsto
      (fun N : ℕ => roundBanPlanWeight a g θ s t * R *
        roundBanTailNormCoeff a g θ s /
        (roundPeakD (N + s + 1) a g θ s * roundPeakDInf a g θ s))
      atTop
      (nhds (roundBanPlanWeight a g θ s t * R * roundBanTailNormCoeff a g θ s /
        (roundPeakDInf a g θ s * roundPeakDInf a g θ s))) :=
    tendsto_const_nhds.div (hD.mul_const (roundPeakDInf a g θ s))
      (mul_ne_zero hE hE)
  apply hlim.congr'
  filter_upwards [eventually_ge_atTop t] with N hN
  exact (roundBanCandV_sub_roundBanCandVInf_div_pow_add_ban
    (N := N) (s := s) (t := t) (a := a) (g := g) (θ := θ) (R := R)
    ha0 ha1 hg0 hg1 hθ (by omega)).symm

/-- The exact coordinate error of the canonical optimal plan on the shifted
horizons beyond the first negative crossing. -/
theorem roundOptimalPlan_sub_roundOptimalPlanInf_add_firstBanCrossing
    {N t : ℕ} {a g θ R : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hg0 : 0 < g) (hg1 : g < 1)
    (hθ : 0 < θ)
    (ht : t < N + roundFirstBanCrossing a g θ + 1) :
    roundOptimalPlan (N + roundFirstBanCrossing a g θ + 1) a g θ R t -
        roundOptimalPlanInf a g θ R t =
      roundBanPlanWeight a g θ (roundFirstBanCrossing a g θ) t *
        R * roundBanTailNormCoeff a g θ (roundFirstBanCrossing a g θ) *
        roundK g θ ^ N /
        (roundPeakD (N + roundFirstBanCrossing a g θ + 1) a g θ
          (roundFirstBanCrossing a g θ) *
          roundPeakDInf a g θ (roundFirstBanCrossing a g θ)) := by
  unfold roundOptimalPlan roundOptimalPlanInf
  rw [roundOptimalBan_add_firstBanCrossing]
  exact roundBanCandV_sub_roundBanCandVInf_add_ban
    (N := N) (s := roundFirstBanCrossing a g θ) (t := t)
    (a := a) (g := g) (θ := θ) (R := R) ha0 ha1 hg0 hg1 hθ ht

/-- Every in-horizon coordinate of the canonical finite optimal plan lies
strictly above its infinite-horizon limit once the ban has stabilised. -/
theorem roundOptimalPlanInf_lt_roundOptimalPlan_add_firstBanCrossing
    {N t : ℕ} {a g θ R : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hg0 : 0 < g) (hg1 : g < 1)
    (hθ : 0 < θ) (hR : 0 < R)
    (ht : t < N + roundFirstBanCrossing a g θ + 1) :
    roundOptimalPlanInf a g θ R t <
      roundOptimalPlan (N + roundFirstBanCrossing a g θ + 1) a g θ R t := by
  unfold roundOptimalPlan roundOptimalPlanInf
  rw [roundOptimalBan_add_firstBanCrossing]
  exact roundBanCandVInf_lt_roundBanCandV_add_ban
    (N := N) (s := roundFirstBanCrossing a g θ) (t := t)
    (a := a) (g := g) (θ := θ) (R := R) ha0 ha1 hg0 hg1 hθ hR ht

/-- **Sharp coordinate asymptotics for the canonical optimal plan.** -/
theorem tendsto_roundOptimalPlan_sub_roundOptimalPlanInf_div_pow_add_firstBanCrossing
    {a g θ R : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hg0 : 0 < g) (hg1 : g < 1) (hθ : 0 < θ) (t : ℕ) :
    Tendsto
      (fun N : ℕ =>
        (roundOptimalPlan (N + roundFirstBanCrossing a g θ + 1) a g θ R t -
          roundOptimalPlanInf a g θ R t) / roundK g θ ^ N)
      atTop
      (nhds (roundBanPlanTruncationAsymptoticConst a g θ R
        (roundFirstBanCrossing a g θ) t)) := by
  simpa only [roundOptimalPlan, roundOptimalPlanInf,
    roundOptimalBan_add_firstBanCrossing] using
    (tendsto_roundBanCandV_sub_roundBanCandVInf_div_pow_add_ban
      (a := a) (g := g) (θ := θ) (R := R) ha0 ha1 hg0 hg1 hθ
      (roundFirstBanCrossing a g θ) t)

end SafeAgents.TwoRates
