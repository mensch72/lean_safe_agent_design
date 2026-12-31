import Trial.Power.Axioms.TwoRatesSharpTruncation

namespace SafeAgents.TwoRates

open Filter
open scoped Topology

/-- The geometric ratio in the worked instance. -/
theorem worked_roundK : roundK (1 / 16 : ℝ) 1 = 1 / 4 := by
  unfold roundK
  convert (Real.pow_rpow_inv_natCast (x := (1 / 4 : ℝ)) (n := 2)
    (by norm_num) (by norm_num)) using 1 ; norm_num

/-- The first tail ratio in the worked instance. -/
theorem worked_roundBanRho_zero :
    roundBanRho (3 / 4 : ℝ) (1 / 16 : ℝ) 1 0 = 1 / 2 := by
  unfold roundBanRho
  norm_num [roundPeakH]

/-- The worked instance is already in the strict no-ban regime. -/
theorem worked_roundFirstBanCrossing :
    roundFirstBanCrossing (3 / 4 : ℝ) (1 / 16 : ℝ) 1 = 0 := by
  apply roundFirstBanCrossing_eq_zero_of_neg_at_zero
  norm_num [roundBanD, roundBanB, geomSum, Real.rpow_natCast]

/-- The infinite-horizon normalisation in the worked instance. -/
theorem worked_roundPeakDInf :
    roundPeakDInf (3 / 4 : ℝ) (1 / 16 : ℝ) 1 0 = 7 / 6 := by
  unfold roundPeakDInf
  rw [worked_roundBanRho_zero, worked_roundK]
  norm_num

/-- The exact finite-horizon normalisation in the worked instance. -/
theorem worked_roundPeakD (N : ℕ) :
    roundPeakD (N + 1) (3 / 4 : ℝ) (1 / 16 : ℝ) 1 0 =
      7 / 6 - (1 / 6 : ℝ) * (1 / 4 : ℝ) ^ N := by
  have hD := roundPeakD_add_ban_eq_one_add_mul_geomSum N 0
    (3 / 4 : ℝ) (1 / 16 : ℝ) 1
  simp only [Nat.add_zero] at hD
  rw [hD, worked_roundBanRho_zero, worked_roundK,
    geomSum_eq_div (by norm_num : (1 / 4 : ℝ) ≠ 1) N]
  ring

/-- The exact infinite-horizon optimal loss in the worked instance. -/
theorem worked_roundOptimalLossInf :
    roundOptimalLossInf (3 / 4 : ℝ) (1 / 16 : ℝ) 1 1 = 49 / 36 := by
  unfold roundOptimalLossInf roundBanCandVLossInf
  rw [worked_roundFirstBanCrossing, worked_roundPeakDInf,
    worked_roundBanRho_zero, worked_roundK]
  norm_num [geomSum, Real.rpow_natCast, Real.rpow_neg_one, Real.rpow_one]

/-- The exact finite-horizon optimal loss in the worked instance. -/
theorem worked_roundOptimalLoss (N : ℕ) :
    roundOptimalLoss (N + 1) (3 / 4 : ℝ) (1 / 16 : ℝ) 1 1 =
      (7 / 6 - (1 / 6 : ℝ) * (1 / 4 : ℝ) ^ N) ^ 2 := by
  have hban : roundOptimalBan (N + 1) (3 / 4 : ℝ) (1 / 16 : ℝ) 1 = 0 := by
    unfold roundOptimalBan
    rw [worked_roundFirstBanCrossing]
    simp
  have hD : 0 < roundPeakD (N + 1) (3 / 4 : ℝ) (1 / 16 : ℝ) 1 0 :=
    roundPeakD_pos (by norm_num) (by norm_num) (by norm_num) 0
  have hDform : roundPeakD (N + 1) (3 / 4 : ℝ) (1 / 16 : ℝ) 1 0 =
      1 + (1 / 8 : ℝ) * geomSum (1 / 4 : ℝ) N := by
    unfold roundPeakD
    rw [show N + 1 - 0 - 1 = N by omega,
      worked_roundBanRho_zero, worked_roundK]
    ring
  unfold roundOptimalLoss roundOptimalPlan
  rw [hban]
  rw [roundLoss_roundBanCandV_weights (K := N + 1) (s := 0)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by omega)]
  rw [show N + 1 - 0 - 1 = N by omega]
  unfold roundBanPrefixWeight roundBanTailWeight
  rw [worked_roundBanRho_zero, worked_roundK,
    div_rpow_neg_eq_mul (by norm_num : (0 : ℝ) < 1) hD]
  simp only [Real.one_rpow, Real.rpow_one, one_mul]
  norm_num [geomSum_succ, geomSum_zero, Real.rpow_natCast, Real.rpow_neg_one,
    Real.rpow_one]
  rw [hDform, geomSum_eq_div (by norm_num : (1 / 4 : ℝ) ≠ 1) N]
  ring

/-- The exact normalised truncation error in the worked instance. -/
theorem worked_roundOptimalLoss_error_div (N : ℕ) :
    (roundOptimalLossInf (3 / 4 : ℝ) (1 / 16 : ℝ) 1 1 -
      roundOptimalLoss (N + 1) (3 / 4 : ℝ) (1 / 16 : ℝ) 1 1) /
        (1 / 4 : ℝ) ^ N =
      7 / 18 - (1 / 36 : ℝ) * (1 / 4 : ℝ) ^ N := by
  rw [worked_roundOptimalLossInf, worked_roundOptimalLoss]
  have hq : (1 / 4 : ℝ) ^ N ≠ 0 := pow_ne_zero N (by norm_num)
  field_simp [hq]
  ring

/-- The general sharp asymptotic constant evaluates to `7 / 18` here. -/
theorem worked_roundOptimalLossTruncationAsymptoticConst :
    roundOptimalLossTruncationAsymptoticConst
      (3 / 4 : ℝ) (1 / 16 : ℝ) 1 1 = 7 / 18 := by
  unfold roundOptimalLossTruncationAsymptoticConst roundBanTailNormCoeff
    roundBanInfWeight roundBanPrefixWeight roundBanTailWeight
  dsimp only
  rw [worked_roundFirstBanCrossing, worked_roundPeakDInf,
    worked_roundBanRho_zero, worked_roundK]
  norm_num [geomSum_succ, geomSum_zero, Real.rpow_natCast, Real.rpow_neg_one,
    Real.rpow_one]

/-- The explicit error quotient converges to the evaluated sharp constant. -/
theorem tendsto_worked_roundOptimalLoss_error_div :
    Tendsto
      (fun N : ℕ =>
        (roundOptimalLossInf (3 / 4 : ℝ) (1 / 16 : ℝ) 1 1 -
          roundOptimalLoss (N + 1) (3 / 4 : ℝ) (1 / 16 : ℝ) 1 1) /
            (1 / 4 : ℝ) ^ N)
      atTop (nhds (7 / 18 : ℝ)) := by
  have hpow : Tendsto (fun N : ℕ => (1 / 4 : ℝ) ^ N) atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hlim : Tendsto
      (fun N : ℕ => 7 / 18 - (1 / 36 : ℝ) * (1 / 4 : ℝ) ^ N)
      atTop (nhds (7 / 18 : ℝ)) := by
    convert tendsto_const_nhds.sub (hpow.const_mul (1 / 36 : ℝ)) using 1 ; norm_num
  apply hlim.congr
  intro N
  exact (worked_roundOptimalLoss_error_div N).symm

/-- Every quotient is below `7 / 18`, but every smaller constant is exceeded
on some horizon.  Thus the worked instance is an explicit tightness witness
for the sharp truncation constant. -/
theorem worked_roundOptimalLossTruncationAsymptoticConst_sharp :
    (∀ N : ℕ,
      (roundOptimalLossInf (3 / 4 : ℝ) (1 / 16 : ℝ) 1 1 -
        roundOptimalLoss (N + 1) (3 / 4 : ℝ) (1 / 16 : ℝ) 1 1) /
          (1 / 4 : ℝ) ^ N < 7 / 18) ∧
      ∀ C : ℝ, C < 7 / 18 → ∃ N : ℕ,
        C < (roundOptimalLossInf (3 / 4 : ℝ) (1 / 16 : ℝ) 1 1 -
          roundOptimalLoss (N + 1) (3 / 4 : ℝ) (1 / 16 : ℝ) 1 1) /
            (1 / 4 : ℝ) ^ N := by
  constructor
  · intro N
    rw [worked_roundOptimalLoss_error_div]
    have hq : 0 < (1 / 4 : ℝ) ^ N := pow_pos (by norm_num) N
    linarith
  · intro C hC
    have hEventually : ∀ᶠ N : ℕ in atTop,
        C < (roundOptimalLossInf (3 / 4 : ℝ) (1 / 16 : ℝ) 1 1 -
          roundOptimalLoss (N + 1) (3 / 4 : ℝ) (1 / 16 : ℝ) 1 1) /
            (1 / 4 : ℝ) ^ N :=
      tendsto_worked_roundOptimalLoss_error_div.eventually (Ioi_mem_nhds hC)
    exact hEventually.exists

end SafeAgents.TwoRates
