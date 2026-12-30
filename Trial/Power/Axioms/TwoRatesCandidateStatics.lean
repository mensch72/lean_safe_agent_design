import Trial.Power.Axioms.TwoRatesDiscountLimits
import Trial.Power.Axioms.TwoRatesHorizonTail

/-!
# Horizon and discount statics of the no-ban round candidate

The finite-horizon normalisation was already shown to be strictly increasing and
to have explicit discount limits.  This file transfers those results to the
candidate's loss and long-term power through their closed forms.
-/

namespace SafeAgents.TwoRates

open Filter Set
open scoped Topology

/-- The no-ban candidate's loss is strictly increasing in the horizon, written
with the shifted horizons `N + 1` so that every horizon is positive. -/
theorem strictMono_roundLoss_roundCandV_succ {a g θ R : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hg0 : 0 < g) (hθ : 0 < θ) (hR : 0 < R) :
    StrictMono (fun N : ℕ =>
      roundLoss g θ (N + 1) (roundCandV (N + 1) a g θ R)) := by
  apply strictMono_nat_of_lt_succ
  intro N
  change roundLoss g θ (N + 1) (roundCandV (N + 1) a g θ R) <
    roundLoss g θ (N + 1 + 1) (roundCandV (N + 1 + 1) a g θ R)
  rw [roundLoss_roundCandV_eq_rpow ha0 ha1 hg0 hθ hR (by omega : 0 < N + 1),
    roundLoss_roundCandV_eq_rpow ha0 ha1 hg0 hθ hR (by omega : 0 < N + 1 + 1)]
  have hD : roundD (N + 1) a g θ < roundD (N + 1 + 1) a g θ :=
    strictMono_roundD_succ ha1 hg0 (Nat.lt_succ_self N)
  have hpow : roundD (N + 1) a g θ ^ (θ + 1) <
      roundD (N + 1 + 1) a g θ ^ (θ + 1) :=
    Real.rpow_lt_rpow (roundD_pos ha0 ha1 hg0).le hD (by linarith)
  exact mul_lt_mul_of_pos_left hpow (Real.rpow_pos_of_pos hR (-θ))

/-- The no-ban candidate's long-term power is strictly decreasing in the
horizon, written with the shifted horizons `N + 1`. -/
theorem strictAnti_roundL_roundCandV_succ {a g θ R : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hg0 : 0 < g) (hθ : 0 < θ) (hR : 0 < R) :
    StrictAnti (fun N : ℕ =>
      roundL g θ (N + 1) (roundCandV (N + 1) a g θ R)) := by
  apply strictAnti_nat_of_succ_lt
  intro N
  change roundL g θ (N + 1 + 1) (roundCandV (N + 1 + 1) a g θ R) <
    roundL g θ (N + 1) (roundCandV (N + 1) a g θ R)
  unfold roundL
  rw [neg_lt_neg_iff]
  apply Real.logb_lt_logb (by norm_num)
    (roundLoss_roundCandV_pos (K := N + 1) (a := a) (g := g) (θ := θ) (R := R)
      ha0 ha1 hg0 hR (by omega))
  exact strictMono_roundLoss_roundCandV_succ ha0 ha1 hg0 hθ hR (Nat.lt_succ_self N)

/-- At zero discount the no-ban candidate's loss tends to `R ^ (-θ)`. -/
theorem tendsto_roundLoss_roundCandV_zero {a θ R : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hθ : 0 < θ) (hR : 0 < R)
    (K : ℕ) (hK : 0 < K) :
    Tendsto (fun g : ℝ => roundLoss g θ K (roundCandV K a g θ R))
      (nhdsWithin 0 (Ioi 0)) (nhds (R ^ (-θ))) := by
  have hD := tendsto_roundD_zero (a := a) (θ := θ) hθ K
  have hlim : Tendsto (fun g : ℝ => R ^ (-θ) * roundD K a g θ ^ (θ + 1))
      (nhdsWithin 0 (Ioi 0)) (nhds (R ^ (-θ))) := by
    simpa using tendsto_const_nhds.mul
      (hD.rpow_const (p := θ + 1) (Or.inl one_ne_zero))
  apply hlim.congr'
  filter_upwards [self_mem_nhdsWithin] with g hg
  exact (roundLoss_roundCandV_eq_rpow ha0 ha1 hg hθ hR hK).symm

/-- At unit discount the no-ban candidate's loss tends to the value obtained by
evaluating its closed form at `g = 1`. -/
theorem tendsto_roundLoss_roundCandV_one {a θ R : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hθ : 0 < θ) (hR : 0 < R)
    (K : ℕ) (hK : 0 < K) :
    Tendsto (fun g : ℝ => roundLoss g θ K (roundCandV K a g θ R))
      (nhdsWithin 1 (Iio 1))
      (nhds (R ^ (-θ) * roundD K a 1 θ ^ (θ + 1))) := by
  have hD := tendsto_roundD_one (a := a) (θ := θ) hθ K
  have hDpos := roundD_one_pos (a := a) (θ := θ) ha1 hθ K
  have hlim : Tendsto (fun g : ℝ => R ^ (-θ) * roundD K a g θ ^ (θ + 1))
      (nhdsWithin 1 (Iio 1))
      (nhds (R ^ (-θ) * roundD K a 1 θ ^ (θ + 1))) :=
    tendsto_const_nhds.mul (hD.rpow_const (Or.inl hDpos.ne'))
  apply hlim.congr'
  have hnear : ∀ᶠ g : ℝ in nhds (1 : ℝ), 0 < g := Ioi_mem_nhds zero_lt_one
  filter_upwards [hnear.filter_mono nhdsWithin_le_nhds] with g hg
  exact (roundLoss_roundCandV_eq_rpow ha0 ha1 hg hθ hR hK).symm

/-- At zero discount the no-ban candidate's long-term power tends to
`θ * logb 2 R`. -/
theorem tendsto_roundL_roundCandV_zero {a θ R : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hθ : 0 < θ) (hR : 0 < R)
    (K : ℕ) (hK : 0 < K) :
    Tendsto (fun g : ℝ => roundL g θ K (roundCandV K a g θ R))
      (nhdsWithin 0 (Ioi 0)) (nhds (θ * Real.logb 2 R)) := by
  have hlog := (tendsto_roundD_zero (a := a) (θ := θ) hθ K).logb
    (b := 2) one_ne_zero
  have hlim : Tendsto
      (fun g : ℝ => θ * Real.logb 2 R -
        (θ + 1) * Real.logb 2 (roundD K a g θ))
      (nhdsWithin 0 (Ioi 0)) (nhds (θ * Real.logb 2 R)) := by
    simpa using tendsto_const_nhds.sub (hlog.const_mul (θ + 1))
  apply hlim.congr'
  filter_upwards [self_mem_nhdsWithin] with g hg
  exact (roundL_roundCandV ha0 ha1 hg hθ hR hK).symm

/-- At unit discount the no-ban candidate's long-term power tends to the value
obtained by evaluating its closed form at `g = 1`. -/
theorem tendsto_roundL_roundCandV_one {a θ R : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hθ : 0 < θ) (hR : 0 < R)
    (K : ℕ) (hK : 0 < K) :
    Tendsto (fun g : ℝ => roundL g θ K (roundCandV K a g θ R))
      (nhdsWithin 1 (Iio 1))
      (nhds (θ * Real.logb 2 R -
        (θ + 1) * Real.logb 2 (roundD K a 1 θ))) := by
  have hD := tendsto_roundD_one (a := a) (θ := θ) hθ K
  have hDpos := roundD_one_pos (a := a) (θ := θ) ha1 hθ K
  have hlog := hD.logb (b := 2) hDpos.ne'
  have hlim : Tendsto
      (fun g : ℝ => θ * Real.logb 2 R -
        (θ + 1) * Real.logb 2 (roundD K a g θ))
      (nhdsWithin 1 (Iio 1))
      (nhds (θ * Real.logb 2 R -
        (θ + 1) * Real.logb 2 (roundD K a 1 θ))) :=
    tendsto_const_nhds.sub (hlog.const_mul (θ + 1))
  apply hlim.congr'
  have hnear : ∀ᶠ g : ℝ in nhds (1 : ℝ), 0 < g := Ioi_mem_nhds zero_lt_one
  filter_upwards [hnear.filter_mono nhdsWithin_le_nhds] with g hg
  exact (roundL_roundCandV ha0 ha1 hg hθ hR hK).symm

/-- At unit discount the fixed-ban candidate's loss is continuous from the left.
The limit is written as the candidate loss evaluated at `g = 1`. -/
theorem tendsto_roundLoss_roundBanCandV_one {a θ R : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hθ : 0 < θ) (hR : 0 < R)
    (K s : ℕ) (hsK : s < K) :
    Tendsto (fun g : ℝ => roundLoss g θ K (roundBanCandV K a g θ R s))
      (nhdsWithin 1 (Iio 1))
      (nhds (roundLoss 1 θ K (roundBanCandV K a 1 θ R s))) := by
  have hD := tendsto_roundPeakD_one (a := a) (θ := θ) ha0 ha1 hθ K s
  have hDpos := roundPeakD_one_pos (a := a) (θ := θ) ha0 ha1 hθ K s
  have hC : Tendsto (fun g : ℝ => R / roundPeakD K a g θ s)
      (nhdsWithin 1 (Iio 1)) (nhds (R / roundPeakD K a 1 θ s)) :=
    tendsto_const_nhds.div hD hDpos.ne'
  have hCne : R / roundPeakD K a 1 θ s ≠ 0 := div_ne_zero hR.ne' hDpos.ne'
  have hCpow := hC.rpow_const (p := -θ) (Or.inl hCne)
  have hbase : Tendsto (fun g : ℝ => g * a ^ θ) (nhdsWithin 1 (Iio 1))
      (nhds (1 * a ^ θ)) := tendsto_id_one_left.mul_const (a ^ θ)
  have hgeomPre : Tendsto (fun g : ℝ => geomSum (g * a ^ θ) (s + 1))
      (nhdsWithin 1 (Iio 1)) (nhds (geomSum (1 * a ^ θ) (s + 1))) := by
    simpa only [Function.comp_def] using
      (continuousAt_geomSum (1 * a ^ θ) (s + 1)).tendsto.comp hbase
  have hpre := hgeomPre.const_mul ((a ^ s) ^ (-θ))
  have hρ := tendsto_roundBanRho_one (a := a) (θ := θ) ha0 ha1 hθ s
  have hρpos : 0 < roundBanRho a 1 θ s :=
    roundBanRho_pos ha0 ha1 zero_lt_one s
  have hρpow := hρ.rpow_const (p := -θ) (Or.inl hρpos.ne')
  have hgpow : Tendsto (fun g : ℝ => g ^ (s + 1)) (nhdsWithin 1 (Iio 1))
      (nhds (1 ^ (s + 1))) := tendsto_id_one_left.pow (s + 1)
  have hgeomTail : Tendsto
      (fun g : ℝ => geomSum (roundK g θ) (K - s - 1))
      (nhdsWithin 1 (Iio 1)) (nhds (geomSum 1 (K - s - 1))) := by
    simpa only [Function.comp_def] using
      (continuousAt_geomSum 1 (K - s - 1)).tendsto.comp (tendsto_roundK_one θ)
  have htail := (hgpow.mul hρpow).mul hgeomTail
  have hlim := hCpow.mul (hpre.add htail)
  rw [roundLoss_roundBanCandV (g := 1) ha0 ha1 zero_lt_one hθ hR hsK]
  simp only [roundK_at_one]
  apply hlim.congr'
  have hnear : ∀ᶠ g : ℝ in nhds (1 : ℝ), 0 < g := Ioi_mem_nhds zero_lt_one
  filter_upwards [hnear.filter_mono nhdsWithin_le_nhds] with g hg
  exact (roundLoss_roundBanCandV ha0 ha1 hg hθ hR hsK).symm

/-- At unit discount the fixed-ban candidate's long-term power is continuous
from the left. -/
theorem tendsto_roundL_roundBanCandV_one {a θ R : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hθ : 0 < θ) (hR : 0 < R)
    (K s : ℕ) (hsK : s < K) :
    Tendsto (fun g : ℝ => roundL g θ K (roundBanCandV K a g θ R s))
      (nhdsWithin 1 (Iio 1))
      (nhds (roundL 1 θ K (roundBanCandV K a 1 θ R s))) := by
  have hloss := tendsto_roundLoss_roundBanCandV_one ha0 ha1 hθ hR K s hsK
  have hpos : 0 < roundLoss 1 θ K (roundBanCandV K a 1 θ R s) :=
    roundLoss_roundBanCandV_pos ha0 ha1 zero_lt_one hθ hR hsK
  simpa only [roundL] using (hloss.logb (b := 2) hpos.ne').neg

end SafeAgents.TwoRates
