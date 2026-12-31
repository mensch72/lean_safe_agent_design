import Trial.Power.Axioms.TwoRatesOptimalHorizonTruncation

/-!
# Sharp geometric asymptotics for the canonical two-rates optimum

The merged truncation estimate bounds the normalisation term by a Lipschitz
constant.  Here we compute its actual contribution to the first-order geometric
asymptotic by taking the limit of the difference quotient of `x ^ θ`.
-/

namespace SafeAgents.TwoRates

open Filter
open scoped Topology

/-- The sharp constant in the geometric truncation asymptotics of the canonical
optimal loss.  The first summand is the derivative contribution from the finite
horizon normalisation; the second is the missing geometric tail. -/
noncomputable def roundOptimalLossTruncationAsymptoticConst (a g θ R : ℝ) : ℝ :=
  let s := roundFirstBanCrossing a g θ
  let D := roundPeakDInf a g θ s
  R ^ (-θ) *
    (θ * D ^ (θ - 1) * roundBanTailNormCoeff a g θ s *
        roundBanInfWeight a g θ s +
      D ^ θ * roundBanTailWeight a g θ s / (1 - roundK g θ))

/-- The normalised gap between the infinite and finite fixed-ban
normalisation powers converges to the derivative at the infinite
normalisation times the exact normalisation-tail coefficient. -/
theorem tendsto_roundPeakDInf_rpow_sub_div_roundK_pow
    {a g θ : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hg0 : 0 < g) (hg1 : g < 1) (hθ : 0 < θ) (s : ℕ) :
    Tendsto
      (fun N : ℕ =>
        ((roundPeakDInf a g θ s) ^ θ -
          (roundPeakD (N + s + 1) a g θ s) ^ θ) / roundK g θ ^ N)
      atTop
      (nhds (θ * (roundPeakDInf a g θ s) ^ (θ - 1) *
        roundBanTailNormCoeff a g θ s)) := by
  have hr0 : 0 < roundK g θ := roundK_pos hg0
  have hr1 : roundK g θ < 1 := roundK_lt_one hg0 hg1 hθ
  have hden : 0 < 1 - roundK g θ := sub_pos.mpr hr1
  have hDinf : 0 < roundPeakDInf a g θ s :=
    roundPeakDInf_pos ha0 ha1 hg0 hg1 hθ s
  have hD := tendsto_roundPeakD_add_ban (a := a) (g := g) (θ := θ)
    hg0 hg1 hθ s
  have hΔ (N : ℕ) : 0 < roundPeakDInf a g θ s -
      roundPeakD (N + s + 1) a g θ s := by
    rw [roundPeakDInf_sub_roundPeakD_add_ban (a := a) (g := g) (θ := θ)
      hg0 hg1 hθ N s]
    exact mul_pos
      (mul_pos (sub_pos.mpr ha1) (roundBanRho_pos ha0 ha1 hg0 s))
      (div_pos (pow_pos hr0 N) hden)
  have hDwithin : Tendsto (fun N : ℕ => roundPeakD (N + s + 1) a g θ s)
      atTop (𝓝[≠] roundPeakDInf a g θ s) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hD
    filter_upwards with N
    simpa only [Set.mem_compl_iff, Set.mem_singleton_iff] using
      (sub_pos.mp (hΔ N)).ne
  have hderiv : HasDerivAt (fun x : ℝ => x ^ θ)
      (θ * (roundPeakDInf a g θ s) ^ (θ - 1)) (roundPeakDInf a g θ s) :=
    Real.hasDerivAt_rpow_const (Or.inl hDinf.ne')
  have hslope := hderiv.tendsto_slope.comp hDwithin
  have h := hslope.mul_const (roundBanTailNormCoeff a g θ s)
  apply h.congr
  intro N
  simp only [Function.comp_apply]
  have htail := roundPeakDInf_sub_roundPeakD_add_ban (a := a) (g := g)
    (θ := θ) hg0 hg1 hθ N s
  have htail' : roundPeakDInf a g θ s - roundPeakD (N + s + 1) a g θ s =
      roundBanTailNormCoeff a g θ s * roundK g θ ^ N := by
    rw [htail]
    unfold roundBanTailNormCoeff
    ring
  have hA : roundBanTailNormCoeff a g θ s ≠ 0 :=
    (roundBanTailNormCoeff_pos ha1 ha0 hg0 hg1 hθ s).ne'
  have hrN : roundK g θ ^ N ≠ 0 := pow_ne_zero N hr0.ne'
  rw [slope_def_field, show roundPeakD (N + s + 1) a g θ s -
      roundPeakDInf a g θ s =
        -(roundBanTailNormCoeff a g θ s * roundK g θ ^ N) by linarith]
  field_simp [hA, hrN]
  ring

/-- The exact canonical optimal-loss error on a shifted horizon, divided by
its geometric tail. -/
theorem roundOptimalLossInf_sub_roundOptimalLoss_div_pow_add_firstBanCrossing
    {N : ℕ} {a g θ R : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hg0 : 0 < g) (hg1 : g < 1)
    (hθ : 0 < θ) (hR : 0 < R) :
    (roundOptimalLossInf a g θ R -
        roundOptimalLoss (N + roundFirstBanCrossing a g θ + 1) a g θ R) /
        roundK g θ ^ N =
      R ^ (-θ) *
        (((((roundPeakDInf a g θ (roundFirstBanCrossing a g θ)) ^ θ -
            (roundPeakD (N + roundFirstBanCrossing a g θ + 1) a g θ
              (roundFirstBanCrossing a g θ)) ^ θ) / roundK g θ ^ N) *
          (roundBanPrefixWeight a g θ (roundFirstBanCrossing a g θ) +
            roundBanTailWeight a g θ (roundFirstBanCrossing a g θ) *
              geomSum (roundK g θ) N)) +
        (roundPeakDInf a g θ (roundFirstBanCrossing a g θ)) ^ θ *
          roundBanTailWeight a g θ (roundFirstBanCrossing a g θ) /
            (1 - roundK g θ)) := by
  have h := roundOptimalLossInf_sub_roundOptimalLoss
    (K := N + roundFirstBanCrossing a g θ + 1) (a := a) (g := g)
    (θ := θ) (R := R) ha0 ha1 hg0 hg1 hθ hR (by omega)
  rw [show N + roundFirstBanCrossing a g θ + 1 -
    roundFirstBanCrossing a g θ - 1 = N by omega] at h
  rw [h]
  have hrN : roundK g θ ^ N ≠ 0 := pow_ne_zero N (roundK_pos hg0).ne'
  have hden : 1 - roundK g θ ≠ 0 :=
    (sub_pos.mpr (roundK_lt_one hg0 hg1 hθ)).ne'
  field_simp [hrN, hden]

/-- **Sharp first-order truncation asymptotics.**  On horizons
`N + s₀ + 1`, division of the canonical optimal-loss error by `roundK ^ N`
converges to the explicit derivative-plus-missing-tail constant. -/
theorem tendsto_roundOptimalLossInf_sub_div_roundK_pow_add_firstBanCrossing
    {a g θ R : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hg0 : 0 < g) (hg1 : g < 1) (hθ : 0 < θ) (hR : 0 < R) :
    Tendsto
      (fun N : ℕ =>
        (roundOptimalLossInf a g θ R -
          roundOptimalLoss (N + roundFirstBanCrossing a g θ + 1) a g θ R) /
          roundK g θ ^ N)
      atTop (nhds (roundOptimalLossTruncationAsymptoticConst a g θ R)) := by
  let s := roundFirstBanCrossing a g θ
  have hQ := tendsto_roundPeakDInf_rpow_sub_div_roundK_pow
    ha0 ha1 hg0 hg1 hθ s
  have hgeom := geomSum_tendsto_inv (r := roundK g θ)
    (roundK_pos hg0).le (roundK_lt_one hg0 hg1 hθ)
  have hW : Tendsto
      (fun N : ℕ => roundBanPrefixWeight a g θ s +
        roundBanTailWeight a g θ s * geomSum (roundK g θ) N)
      atTop (nhds (roundBanInfWeight a g θ s)) := by
    simpa only [roundBanInfWeight] using
      (hgeom.const_mul (roundBanTailWeight a g θ s)).const_add
        (roundBanPrefixWeight a g θ s)
  have h := ((hQ.mul hW).add_const
    ((roundPeakDInf a g θ s) ^ θ * roundBanTailWeight a g θ s /
      (1 - roundK g θ))).const_mul (R ^ (-θ))
  have hlim : Tendsto
      (fun N : ℕ => R ^ (-θ) *
        (((((roundPeakDInf a g θ s) ^ θ -
            (roundPeakD (N + s + 1) a g θ s) ^ θ) / roundK g θ ^ N) *
          (roundBanPrefixWeight a g θ s +
            roundBanTailWeight a g θ s * geomSum (roundK g θ) N)) +
        (roundPeakDInf a g θ s) ^ θ * roundBanTailWeight a g θ s /
          (1 - roundK g θ)))
      atTop (nhds (roundOptimalLossTruncationAsymptoticConst a g θ R)) := by
    simpa only [roundOptimalLossTruncationAsymptoticConst, s] using h
  apply hlim.congr
  intro N
  exact (roundOptimalLossInf_sub_roundOptimalLoss_div_pow_add_firstBanCrossing
    (N := N) ha0 ha1 hg0 hg1 hθ hR).symm

/-- The sharp asymptotic constant is strictly positive. -/
theorem roundOptimalLossTruncationAsymptoticConst_pos
    {a g θ R : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hg0 : 0 < g) (hg1 : g < 1) (hθ : 0 < θ) (hR : 0 < R) :
    0 < roundOptimalLossTruncationAsymptoticConst a g θ R := by
  let s := roundFirstBanCrossing a g θ
  let D := roundPeakDInf a g θ s
  change 0 < R ^ (-θ) *
    (θ * D ^ (θ - 1) * roundBanTailNormCoeff a g θ s *
        roundBanInfWeight a g θ s +
      D ^ θ * roundBanTailWeight a g θ s / (1 - roundK g θ))
  have hD : 0 < D := roundPeakDInf_pos ha0 ha1 hg0 hg1 hθ s
  have hA : 0 < roundBanTailNormCoeff a g θ s :=
    roundBanTailNormCoeff_pos ha1 ha0 hg0 hg1 hθ s
  have hW : 0 < roundBanInfWeight a g θ s :=
    roundBanInfWeight_pos ha0 ha1 hg0 hg1 hθ s
  have hT : 0 < roundBanTailWeight a g θ s :=
    roundBanTailWeight_pos ha0 ha1 hg0 s
  apply mul_pos (Real.rpow_pos_of_pos hR _)
  apply add_pos
  · exact mul_pos
      (mul_pos (mul_pos hθ (Real.rpow_pos_of_pos hD _)) hA) hW
  · exact div_pos (mul_pos (Real.rpow_pos_of_pos hD _) hT)
      (sub_pos.mpr (roundK_lt_one hg0 hg1 hθ))

/-- A single explicit constant giving a geometric truncation bound on every
positive horizon, including those before the first negative crossing. -/
noncomputable def roundOptimalLossUniformTruncationConst (a g θ R : ℝ) : ℝ :=
  let s := roundFirstBanCrossing a g θ
  roundBanTruncationConst a g θ R s / roundK g θ ^ (s + 1) +
    roundOptimalLossInf a g θ R / roundK g θ ^ s

/-- The uniform truncation constant is strictly positive. -/
theorem roundOptimalLossUniformTruncationConst_pos
    {a g θ R : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hg0 : 0 < g) (hg1 : g < 1) (hθ : 0 < θ) (hR : 0 < R) :
    0 < roundOptimalLossUniformTruncationConst a g θ R := by
  let s := roundFirstBanCrossing a g θ
  change 0 < roundBanTruncationConst a g θ R s / roundK g θ ^ (s + 1) +
    roundOptimalLossInf a g θ R / roundK g θ ^ s
  exact add_pos
    (div_pos (roundBanTruncationConst_pos ha0 ha1 hg0 hg1 hθ hR s)
      (pow_pos (roundK_pos hg0) _))
    (div_pos (roundOptimalLossInf_pos ha0 ha1 hg0 hg1 hθ hR)
      (pow_pos (roundK_pos hg0) _))

/-- **Uniform geometric truncation on every positive horizon.**  No crossing
hypothesis is needed: the constant includes a finite-horizon term which
dominates all horizons up to the first negative crossing. -/
theorem roundOptimalLossInf_sub_roundOptimalLoss_le_uniform_geometric
    {K : ℕ} {a g θ R : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hg0 : 0 < g) (hg1 : g < 1) (hθ : 0 < θ) (hR : 0 < R) (hK : 1 ≤ K) :
    roundOptimalLossInf a g θ R - roundOptimalLoss K a g θ R ≤
      roundOptimalLossUniformTruncationConst a g θ R * roundK g θ ^ K := by
  let s := roundFirstBanCrossing a g θ
  let C := roundBanTruncationConst a g θ R s
  change roundOptimalLossInf a g θ R - roundOptimalLoss K a g θ R ≤
    (C / roundK g θ ^ (s + 1) + roundOptimalLossInf a g θ R / roundK g θ ^ s) *
      roundK g θ ^ K
  have hr0 : 0 < roundK g θ := roundK_pos hg0
  have hr1 : roundK g θ < 1 := roundK_lt_one hg0 hg1 hθ
  have hC : 0 < C := roundBanTruncationConst_pos ha0 ha1 hg0 hg1 hθ hR s
  have hInf : 0 < roundOptimalLossInf a g θ R :=
    roundOptimalLossInf_pos ha0 ha1 hg0 hg1 hθ hR
  by_cases hsK : s < K
  · have h := roundOptimalLossInf_sub_roundOptimalLoss_le_geometric
      (K := K) (a := a) (g := g) (θ := θ) (R := R)
      ha0 ha1 hg0 hg1 hθ hR (by simpa only [s] using hsK)
    change roundOptimalLossInf a g θ R - roundOptimalLoss K a g θ R ≤
      C * roundK g θ ^ (K - s - 1) at h
    have hpow : roundK g θ ^ K =
        roundK g θ ^ (K - s - 1) * roundK g θ ^ (s + 1) := by
      conv_lhs => rw [show K = (K - s - 1) + (s + 1) by omega]
      rw [pow_add]
    have hCeq : (C / roundK g θ ^ (s + 1)) * roundK g θ ^ K =
        C * roundK g θ ^ (K - s - 1) := by
      rw [hpow]
      have hrs : roundK g θ ^ (s + 1) ≠ 0 := pow_ne_zero _ hr0.ne'
      field_simp [hrs]
    have hsecond : 0 ≤ (roundOptimalLossInf a g θ R / roundK g θ ^ s) *
        roundK g θ ^ K :=
      mul_nonneg (div_nonneg hInf.le (pow_nonneg hr0.le _)) (pow_nonneg hr0.le _)
    calc
      roundOptimalLossInf a g θ R - roundOptimalLoss K a g θ R ≤
          C * roundK g θ ^ (K - s - 1) := h
      _ = (C / roundK g θ ^ (s + 1)) * roundK g θ ^ K := hCeq.symm
      _ ≤ (C / roundK g θ ^ (s + 1)) * roundK g θ ^ K +
          (roundOptimalLossInf a g θ R / roundK g θ ^ s) * roundK g θ ^ K := by
        linarith
      _ = (C / roundK g θ ^ (s + 1) +
          roundOptimalLossInf a g θ R / roundK g θ ^ s) * roundK g θ ^ K := by ring
  · have hKs : K ≤ s := by omega
    have hplan := (roundOptimalPlan_leastLoss (K := K) (a := a) (g := g)
      (θ := θ) (R := R) ha0 ha1 hg0 hg1 hθ hR hK).1
    have hfinpos : 0 < roundOptimalLoss K a g θ R :=
      roundLoss_pos hg0 (by omega) hplan.2.1
    have hpowle : roundK g θ ^ s ≤ roundK g θ ^ K :=
      pow_le_pow_of_le_one hr0.le hr1.le hKs
    have hInfterm : 0 ≤ roundOptimalLossInf a g θ R / roundK g θ ^ s :=
      div_nonneg hInf.le (pow_nonneg hr0.le _)
    have hbase : roundOptimalLossInf a g θ R ≤
        (roundOptimalLossInf a g θ R / roundK g θ ^ s) * roundK g θ ^ K := by
      calc
        roundOptimalLossInf a g θ R =
            (roundOptimalLossInf a g θ R / roundK g θ ^ s) * roundK g θ ^ s := by
          field_simp [pow_ne_zero s hr0.ne']
        _ ≤ (roundOptimalLossInf a g θ R / roundK g θ ^ s) * roundK g θ ^ K :=
          mul_le_mul_of_nonneg_left hpowle hInfterm
    have hfirst : 0 ≤ (C / roundK g θ ^ (s + 1)) * roundK g θ ^ K :=
      mul_nonneg (div_nonneg hC.le (pow_nonneg hr0.le _)) (pow_nonneg hr0.le _)
    calc
      roundOptimalLossInf a g θ R - roundOptimalLoss K a g θ R ≤
          roundOptimalLossInf a g θ R := by linarith
      _ ≤ (roundOptimalLossInf a g θ R / roundK g θ ^ s) * roundK g θ ^ K := hbase
      _ ≤ (C / roundK g θ ^ (s + 1)) * roundK g θ ^ K +
          (roundOptimalLossInf a g θ R / roundK g θ ^ s) * roundK g θ ^ K := by
        linarith
      _ = (C / roundK g θ ^ (s + 1) +
          roundOptimalLossInf a g θ R / roundK g θ ^ s) * roundK g θ ^ K := by ring

/-- The uniform geometric estimate also bounds the absolute distance between
the finite and infinite canonical optimal values on every positive horizon. -/
theorem dist_roundOptimalLoss_le_uniform_geometric
    {K : ℕ} {a g θ R : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hg0 : 0 < g) (hg1 : g < 1) (hθ : 0 < θ) (hR : 0 < R) (hK : 1 ≤ K) :
    dist (roundOptimalLoss K a g θ R) (roundOptimalLossInf a g θ R) ≤
      roundOptimalLossUniformTruncationConst a g θ R * roundK g θ ^ K := by
  have hfin : roundOptimalLoss K a g θ R ≤ roundOptimalLossInf a g θ R :=
    roundOptimalLoss_le_roundOptimalLossInf ha0 ha1 hg0 hg1 hθ hR (by omega)
  rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hfin)]
  simpa only [neg_sub] using
    (roundOptimalLossInf_sub_roundOptimalLoss_le_uniform_geometric
      (K := K) ha0 ha1 hg0 hg1 hθ hR hK)

end SafeAgents.TwoRates
