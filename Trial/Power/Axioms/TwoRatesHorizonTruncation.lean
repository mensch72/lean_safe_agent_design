import Trial.Power.Axioms.TwoRatesHorizonAsymptotics

/-!
# Explicit geometric truncation bounds for the two-rates optimal value

The canonical optimal ban stabilises at `roundFirstBanCrossing`. On the
resulting shifted horizons, the exact tail formula in
`TwoRatesHorizonAsymptotics` together with a Lipschitz estimate for `x ^ θ`
gives an explicit geometric error bound and epsilon-optimal finite plans.
-/

namespace SafeAgents.TwoRates

open Filter
open scoped Topology

/-- A Lipschitz bound for positive real powers on the part of `[1, M]` between
`x` and `y`. The constant is deliberately uniform in the two endpoints. -/
theorem rpow_sub_le_of_one_le {θ x y M : ℝ} (hθ : 0 < θ) (hx : 1 ≤ x)
    (hxy : x ≤ y) (hyM : y ≤ M) :
    y ^ θ - x ^ θ ≤ θ * (1 + M ^ (θ - 1)) * (y - x) := by
  rcases hxy.eq_or_lt with rfl | hlt
  · simp
  have hxpos : 0 < x := zero_lt_one.trans_le hx
  have hMpos : 0 < M := hxpos.trans_le (hxy.trans hyM)
  let f : ℝ → ℝ := fun t => t ^ θ
  have hcont : ContinuousOn f (Set.Icc x y) := by
    apply ContinuousOn.rpow_const continuousOn_id
    intro t ht
    exact Or.inl (ne_of_gt (hxpos.trans_le ht.1))
  have hderiv : ∀ t ∈ Set.Ioo x y, HasDerivAt f (θ * t ^ (θ - 1)) t := by
    intro t ht
    exact Real.hasDerivAt_rpow_const (Or.inl (hxpos.trans ht.1).ne')
  obtain ⟨c, hc, hcderiv⟩ := exists_hasDerivAt_eq_slope f
    (fun t => θ * t ^ (θ - 1)) hlt hcont hderiv
  have hcpos : 0 < c := hxpos.trans hc.1
  have hc1 : 1 ≤ c := hx.trans hc.1.le
  have hcM : c ≤ M := hc.2.le.trans hyM
  have hxypos : 0 < y - x := sub_pos.2 hlt
  have hslope : y ^ θ - x ^ θ = θ * c ^ (θ - 1) * (y - x) := by
    have h := hcderiv
    rw [eq_div_iff hxypos.ne'] at h
    dsimp [f] at h
    linarith
  have hpow : c ^ (θ - 1) ≤ 1 + M ^ (θ - 1) := by
    by_cases hθ1 : θ ≤ 1
    · have hcle : c ^ (θ - 1) ≤ 1 := by
        have h := Real.rpow_le_rpow_of_nonpos zero_lt_one hc1
          (sub_nonpos.mpr hθ1)
        rwa [Real.one_rpow] at h
      have hMnonneg : 0 ≤ M ^ (θ - 1) := Real.rpow_nonneg hMpos.le _
      linarith
    · have h1θ : 1 ≤ θ := le_of_not_ge hθ1
      have hcMpow : c ^ (θ - 1) ≤ M ^ (θ - 1) :=
        Real.rpow_le_rpow (zero_le_one.trans hc1) hcM (sub_nonneg.mpr h1θ)
      linarith
  rw [hslope]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hpow hθ.le) hxypos.le

/-- The coefficient of `roundK ^ N` in the infinite-minus-finite stock
normalisation gap for a fixed initial ban. -/
noncomputable def roundBanTailNormCoeff (a g θ : ℝ) (s : ℕ) : ℝ :=
  (1 - a) * roundBanRho a g θ s / (1 - roundK g θ)

/-- The infinite-horizon prefix-plus-tail weight of a fixed-ban candidate. -/
noncomputable def roundBanInfWeight (a g θ : ℝ) (s : ℕ) : ℝ :=
  roundBanPrefixWeight a g θ s +
    roundBanTailWeight a g θ s * (1 / (1 - roundK g θ))

/-- A uniform Lipschitz constant for `x ^ θ` below the infinite
normalisation. -/
noncomputable def roundBanPowLipConst (a g θ : ℝ) (s : ℕ) : ℝ :=
  θ * (1 + (roundPeakDInf a g θ s) ^ (θ - 1))

/-- The explicit constant multiplying the geometric tail in the fixed-ban
loss truncation estimate. -/
noncomputable def roundBanTruncationConst (a g θ R : ℝ) (s : ℕ) : ℝ :=
  R ^ (-θ) *
    (roundBanPowLipConst a g θ s * roundBanTailNormCoeff a g θ s *
        roundBanInfWeight a g θ s +
      (roundPeakDInf a g θ s) ^ θ * roundBanTailWeight a g θ s /
        (1 - roundK g θ))

/-- The exact infinite-minus-finite loss gap for a fixed initial ban on the
shifted horizon `N + s + 1`. -/
theorem roundBanCandVLossInf_sub_roundLoss_add_ban {N s : ℕ} {a g θ R : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hg0 : 0 < g) (hg1 : g < 1)
    (hθ : 0 < θ) (hR : 0 < R) :
    roundBanCandVLossInf a g θ R s -
        roundLoss g θ (N + s + 1) (roundBanCandV (N + s + 1) a g θ R s) =
      R ^ (-θ) *
        (((roundPeakDInf a g θ s) ^ θ - (roundPeakD (N + s + 1) a g θ s) ^ θ) *
          (roundBanPrefixWeight a g θ s +
            roundBanTailWeight a g θ s * geomSum (roundK g θ) N) +
          (roundPeakDInf a g θ s) ^ θ * roundBanTailWeight a g θ s *
            (roundK g θ ^ N / (1 - roundK g θ))) := by
  rw [roundBanCandVLossInf_eq_weights,
    roundLoss_roundBanCandV_weights (K := N + s + 1) (s := s)
      ha0 ha1 hg0 hθ hR (by omega)]
  rw [show N + s + 1 - s - 1 = N by omega]
  have hD : 0 < roundPeakD (N + s + 1) a g θ s := roundPeakD_pos ha0 ha1 hg0 s
  have hDinf : 0 < roundPeakDInf a g θ s :=
    roundPeakDInf_pos ha0 ha1 hg0 hg1 hθ s
  rw [div_rpow_neg_eq_mul hR hD, div_rpow_neg_eq_mul hR hDinf]
  have hk : roundK g θ ≠ 1 := ne_of_lt (roundK_lt_one hg0 hg1 hθ)
  rw [inv_one_sub_eq_geomSum_add hk N]
  ring

theorem roundBanTailNormCoeff_pos {a g θ : ℝ} (ha1 : a < 1) (ha0 : 0 < a)
    (hg0 : 0 < g) (hg1 : g < 1) (hθ : 0 < θ) (s : ℕ) :
    0 < roundBanTailNormCoeff a g θ s := by
  unfold roundBanTailNormCoeff
  exact div_pos
    (mul_pos (sub_pos.mpr ha1) (roundBanRho_pos ha0 ha1 hg0 s))
    (sub_pos.mpr (roundK_lt_one hg0 hg1 hθ))

theorem roundBanPrefixWeight_pos {a g θ : ℝ} (ha0 : 0 < a) (hg0 : 0 < g)
    (hθ : 0 < θ) (s : ℕ) : 0 < roundBanPrefixWeight a g θ s := by
  unfold roundBanPrefixWeight
  exact mul_pos (Real.rpow_pos_of_pos (pow_pos ha0 s) _)
    (geomSum_pos_of_pos (mul_pos hg0 (Real.rpow_pos_of_pos ha0 θ)) (Nat.succ_pos s))

theorem roundBanTailWeight_pos {a g θ : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hg0 : 0 < g) (s : ℕ) : 0 < roundBanTailWeight a g θ s := by
  unfold roundBanTailWeight
  exact mul_pos (pow_pos hg0 (s + 1))
    (Real.rpow_pos_of_pos (roundBanRho_pos ha0 ha1 hg0 s) _)

theorem roundBanInfWeight_pos {a g θ : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hg0 : 0 < g) (hg1 : g < 1) (hθ : 0 < θ) (s : ℕ) :
    0 < roundBanInfWeight a g θ s := by
  unfold roundBanInfWeight
  apply add_pos_of_pos_of_nonneg (roundBanPrefixWeight_pos ha0 hg0 hθ s)
  exact mul_nonneg (roundBanTailWeight_pos ha0 ha1 hg0 s).le
    (one_div_pos.mpr (sub_pos.mpr (roundK_lt_one hg0 hg1 hθ))).le

theorem roundBanPowLipConst_pos {a g θ : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hg0 : 0 < g) (hg1 : g < 1) (hθ : 0 < θ) (s : ℕ) :
    0 < roundBanPowLipConst a g θ s := by
  unfold roundBanPowLipConst
  apply mul_pos hθ
  have hD := roundPeakDInf_pos ha0 ha1 hg0 hg1 hθ s
  positivity

theorem roundBanTruncationConst_pos {a g θ R : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hg0 : 0 < g) (hg1 : g < 1) (hθ : 0 < θ) (hR : 0 < R) (s : ℕ) :
    0 < roundBanTruncationConst a g θ R s := by
  unfold roundBanTruncationConst
  apply mul_pos (Real.rpow_pos_of_pos hR _)
  apply add_pos
  · exact mul_pos
      (mul_pos (roundBanPowLipConst_pos ha0 ha1 hg0 hg1 hθ s)
        (roundBanTailNormCoeff_pos ha1 ha0 hg0 hg1 hθ s))
      (roundBanInfWeight_pos ha0 ha1 hg0 hg1 hθ s)
  · exact div_pos
      (mul_pos (Real.rpow_pos_of_pos (roundPeakDInf_pos ha0 ha1 hg0 hg1 hθ s) _)
        (roundBanTailWeight_pos ha0 ha1 hg0 s))
      (sub_pos.mpr (roundK_lt_one hg0 hg1 hθ))

/-- **Explicit geometric truncation bound for a fixed-ban candidate.**  The
constant is independent of `N`; the tail length on horizon `N + s + 1` is
exactly `N`. -/
theorem roundBanCandVLossInf_sub_roundLoss_add_ban_le {N s : ℕ} {a g θ R : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hg0 : 0 < g) (hg1 : g < 1)
    (hθ : 0 < θ) (hR : 0 < R) :
    roundBanCandVLossInf a g θ R s -
        roundLoss g θ (N + s + 1) (roundBanCandV (N + s + 1) a g θ R s) ≤
      roundBanTruncationConst a g θ R s * roundK g θ ^ N := by
  have hk0 : 0 < roundK g θ := roundK_pos hg0
  have hk1 : roundK g θ < 1 := roundK_lt_one hg0 hg1 hθ
  have hden : 0 < 1 - roundK g θ := sub_pos.mpr hk1
  have hD : 0 < roundPeakD (N + s + 1) a g θ s := roundPeakD_pos ha0 ha1 hg0 s
  have hDinf : 0 < roundPeakDInf a g θ s :=
    roundPeakDInf_pos ha0 ha1 hg0 hg1 hθ s
  have hDone : 1 ≤ roundPeakD (N + s + 1) a g θ s := by
    unfold roundPeakD
    apply le_add_of_nonneg_right
    exact mul_nonneg
      (mul_nonneg (sub_nonneg.mpr ha1.le) (roundBanRho_pos ha0 ha1 hg0 s).le)
      (geomSum_nonneg hk0.le _)
  have htail := roundPeakDInf_sub_roundPeakD_add_ban
    (a := a) (g := g) (θ := θ) hg0 hg1 hθ N s
  have hDle : roundPeakD (N + s + 1) a g θ s ≤ roundPeakDInf a g θ s := by
    have hnonneg : 0 ≤ roundPeakDInf a g θ s - roundPeakD (N + s + 1) a g θ s := by
      rw [htail]
      exact mul_nonneg
        (mul_nonneg (sub_nonneg.mpr ha1.le) (roundBanRho_pos ha0 ha1 hg0 s).le)
        (div_nonneg (pow_nonneg hk0.le N) hden.le)
    linarith
  have hDgap : roundPeakDInf a g θ s - roundPeakD (N + s + 1) a g θ s =
      roundBanTailNormCoeff a g θ s * roundK g θ ^ N := by
    rw [htail]
    unfold roundBanTailNormCoeff
    ring
  have hLip : (roundPeakDInf a g θ s) ^ θ -
        (roundPeakD (N + s + 1) a g θ s) ^ θ ≤
      (roundBanPowLipConst a g θ s * roundBanTailNormCoeff a g θ s) *
        roundK g θ ^ N := by
    calc
      (roundPeakDInf a g θ s) ^ θ - (roundPeakD (N + s + 1) a g θ s) ^ θ
          ≤ θ * (1 + (roundPeakDInf a g θ s) ^ (θ - 1)) *
              (roundPeakDInf a g θ s - roundPeakD (N + s + 1) a g θ s) :=
        rpow_sub_le_of_one_le hθ hDone hDle le_rfl
      _ = (roundBanPowLipConst a g θ s * roundBanTailNormCoeff a g θ s) *
          roundK g θ ^ N := by
        rw [hDgap]
        unfold roundBanPowLipConst
        ring
  have hP : 0 ≤ roundBanPrefixWeight a g θ s :=
    (roundBanPrefixWeight_pos ha0 hg0 hθ s).le
  have hT : 0 ≤ roundBanTailWeight a g θ s :=
    (roundBanTailWeight_pos ha0 ha1 hg0 s).le
  have hfiniteW : 0 ≤ roundBanPrefixWeight a g θ s +
      roundBanTailWeight a g θ s * geomSum (roundK g θ) N :=
    add_nonneg hP (mul_nonneg hT (geomSum_nonneg hk0.le N))
  have hWfinite : roundBanPrefixWeight a g θ s +
      roundBanTailWeight a g θ s * geomSum (roundK g θ) N ≤
      roundBanInfWeight a g θ s := by
    unfold roundBanInfWeight
    exact add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (geomSum_le_inv hk0.le hk1 N) hT)
  have hcoeff : 0 ≤ (roundBanPowLipConst a g θ s * roundBanTailNormCoeff a g θ s) *
      roundK g θ ^ N :=
    mul_nonneg
      (mul_nonneg (roundBanPowLipConst_pos ha0 ha1 hg0 hg1 hθ s).le
        (roundBanTailNormCoeff_pos ha1 ha0 hg0 hg1 hθ s).le)
      (pow_nonneg hk0.le N)
  have hterm1 : ((roundPeakDInf a g θ s) ^ θ -
        (roundPeakD (N + s + 1) a g θ s) ^ θ) *
        (roundBanPrefixWeight a g θ s +
          roundBanTailWeight a g θ s * geomSum (roundK g θ) N) ≤
      (roundBanPowLipConst a g θ s * roundBanTailNormCoeff a g θ s *
        roundBanInfWeight a g θ s) * roundK g θ ^ N := by
    calc
      ((roundPeakDInf a g θ s) ^ θ - (roundPeakD (N + s + 1) a g θ s) ^ θ) *
          (roundBanPrefixWeight a g θ s +
            roundBanTailWeight a g θ s * geomSum (roundK g θ) N) ≤
        ((roundBanPowLipConst a g θ s * roundBanTailNormCoeff a g θ s) *
            roundK g θ ^ N) *
          (roundBanPrefixWeight a g θ s +
            roundBanTailWeight a g θ s * geomSum (roundK g θ) N) :=
      mul_le_mul_of_nonneg_right hLip hfiniteW
      _ ≤ ((roundBanPowLipConst a g θ s * roundBanTailNormCoeff a g θ s) *
            roundK g θ ^ N) * roundBanInfWeight a g θ s :=
        mul_le_mul_of_nonneg_left hWfinite hcoeff
      _ = (roundBanPowLipConst a g θ s * roundBanTailNormCoeff a g θ s *
            roundBanInfWeight a g θ s) * roundK g θ ^ N := by ring
  have hterm2 : (roundPeakDInf a g θ s) ^ θ * roundBanTailWeight a g θ s *
        (roundK g θ ^ N / (1 - roundK g θ)) =
      ((roundPeakDInf a g θ s) ^ θ * roundBanTailWeight a g θ s /
        (1 - roundK g θ)) * roundK g θ ^ N := by ring
  rw [roundBanCandVLossInf_sub_roundLoss_add_ban
    (N := N) (s := s) ha0 ha1 hg0 hg1 hθ hR]
  calc
    R ^ (-θ) *
        (((roundPeakDInf a g θ s) ^ θ - (roundPeakD (N + s + 1) a g θ s) ^ θ) *
          (roundBanPrefixWeight a g θ s +
            roundBanTailWeight a g θ s * geomSum (roundK g θ) N) +
          (roundPeakDInf a g θ s) ^ θ * roundBanTailWeight a g θ s *
            (roundK g θ ^ N / (1 - roundK g θ))) ≤
      R ^ (-θ) *
        ((roundBanPowLipConst a g θ s * roundBanTailNormCoeff a g θ s *
            roundBanInfWeight a g θ s) * roundK g θ ^ N +
          ((roundPeakDInf a g θ s) ^ θ * roundBanTailWeight a g θ s /
            (1 - roundK g θ)) * roundK g θ ^ N) :=
      mul_le_mul_of_nonneg_left (add_le_add hterm1 hterm2.le)
        (Real.rpow_nonneg hR.le _)
    _ = roundBanTruncationConst a g θ R s * roundK g θ ^ N := by
      unfold roundBanTruncationConst
      ring

end SafeAgents.TwoRates
