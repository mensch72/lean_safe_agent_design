import Trial.Power.Axioms.TwoRatesSharpTruncation

/-!
# A third rational worked instance of sharp plan truncation

At `a = 8 / 9`, `g = 1 / 16`, `θ = 1` and `R = 1`, the canonical plan
has no initial ban and geometric ratio `1 / 4`.  Its finite and infinite
optimal losses are explicit squares, and the sharp asymptotic constant for
the normalised truncation error is `20 / 81`.
-/

namespace SafeAgents.TwoRates.WorkedEightNinths

open Filter
open scoped Topology

/-- The geometric ratio in the `a = 8 / 9` worked instance. -/
theorem eightNinths_roundK : roundK (1 / 16 : ℝ) 1 = 1 / 4 := by
  unfold roundK
  convert (Real.pow_rpow_inv_natCast (x := (1 / 4 : ℝ)) (n := 2)
    (by norm_num) (by norm_num)) using 1 <;> norm_num

/-- The first tail ratio in the `a = 8 / 9` worked instance. -/
theorem eightNinths_roundBanRho_zero :
    roundBanRho (8 / 9 : ℝ) (1 / 16 : ℝ) 1 0 = 3 / 4 := by
  unfold roundBanRho
  norm_num [roundPeakH]

/-- The `a = 8 / 9` worked instance is in the strict no-ban regime. -/
theorem eightNinths_roundFirstBanCrossing :
    roundFirstBanCrossing (8 / 9 : ℝ) (1 / 16 : ℝ) 1 = 0 := by
  apply roundFirstBanCrossing_eq_zero_of_neg_at_zero
  norm_num [roundBanD, roundBanB, geomSum, Real.rpow_natCast]

/-- The infinite-horizon normalisation in the `a = 8 / 9` instance. -/
theorem eightNinths_roundPeakDInf :
    roundPeakDInf (8 / 9 : ℝ) (1 / 16 : ℝ) 1 0 = 10 / 9 := by
  unfold roundPeakDInf
  rw [eightNinths_roundBanRho_zero, eightNinths_roundK]
  norm_num

/-- The exact finite-horizon normalisation in the `a = 8 / 9` instance. -/
theorem eightNinths_roundPeakD (N : ℕ) :
    roundPeakD (N + 1) (8 / 9 : ℝ) (1 / 16 : ℝ) 1 0 =
      10 / 9 - (1 / 9 : ℝ) * (1 / 4 : ℝ) ^ N := by
  have hD := roundPeakD_add_ban_eq_one_add_mul_geomSum N 0
    (8 / 9 : ℝ) (1 / 16 : ℝ) 1
  simp only [Nat.add_zero] at hD
  rw [hD, eightNinths_roundBanRho_zero, eightNinths_roundK,
    geomSum_eq_div (by norm_num : (1 / 4 : ℝ) ≠ 1) N]
  ring

/-- The exact infinite-horizon optimal loss in the `a = 8 / 9` instance. -/
theorem eightNinths_roundOptimalLossInf :
    roundOptimalLossInf (8 / 9 : ℝ) (1 / 16 : ℝ) 1 1 = 100 / 81 := by
  unfold roundOptimalLossInf roundBanCandVLossInf
  rw [eightNinths_roundFirstBanCrossing,
    eightNinths_roundPeakDInf, eightNinths_roundBanRho_zero,
    eightNinths_roundK]
  norm_num [geomSum, Real.rpow_natCast, Real.rpow_neg_one, Real.rpow_one]

/-- The exact finite-horizon optimal loss in the `a = 8 / 9` instance. -/
theorem eightNinths_roundOptimalLoss (N : ℕ) :
    roundOptimalLoss (N + 1) (8 / 9 : ℝ) (1 / 16 : ℝ) 1 1 =
      (10 / 9 - (1 / 9 : ℝ) * (1 / 4 : ℝ) ^ N) ^ 2 := by
  have hban : roundOptimalBan (N + 1) (8 / 9 : ℝ) (1 / 16 : ℝ) 1 = 0 := by
    unfold roundOptimalBan
    rw [eightNinths_roundFirstBanCrossing]
    simp
  have hD : 0 < roundPeakD (N + 1) (8 / 9 : ℝ) (1 / 16 : ℝ) 1 0 :=
    roundPeakD_pos (by norm_num) (by norm_num) (by norm_num) 0
  have hDform : roundPeakD (N + 1) (8 / 9 : ℝ) (1 / 16 : ℝ) 1 0 =
      1 + (1 / 12 : ℝ) * geomSum (1 / 4 : ℝ) N := by
    unfold roundPeakD
    rw [show N + 1 - 0 - 1 = N by omega,
      eightNinths_roundBanRho_zero, eightNinths_roundK]
    ring
  unfold roundOptimalLoss roundOptimalPlan
  rw [hban]
  rw [roundLoss_roundBanCandV_weights (K := N + 1) (s := 0)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by omega)]
  rw [show N + 1 - 0 - 1 = N by omega]
  unfold roundBanPrefixWeight roundBanTailWeight
  rw [eightNinths_roundBanRho_zero, eightNinths_roundK,
    div_rpow_neg_eq_mul (by norm_num : (0 : ℝ) < 1) hD]
  simp only [Real.one_rpow, Real.rpow_one, one_mul]
  norm_num [geomSum_succ, geomSum_zero, Real.rpow_natCast, Real.rpow_neg_one,
    Real.rpow_one]
  rw [hDform, geomSum_eq_div (by norm_num : (1 / 4 : ℝ) ≠ 1) N]
  ring

/-- The exact normalised truncation error in the `a = 8 / 9` instance. -/
theorem eightNinths_roundOptimalLoss_error_div (N : ℕ) :
    (roundOptimalLossInf (8 / 9 : ℝ) (1 / 16 : ℝ) 1 1 -
      roundOptimalLoss (N + 1) (8 / 9 : ℝ) (1 / 16 : ℝ) 1 1) /
        (1 / 4 : ℝ) ^ N =
      20 / 81 - (1 / 81 : ℝ) * (1 / 4 : ℝ) ^ N := by
  rw [eightNinths_roundOptimalLossInf, eightNinths_roundOptimalLoss]
  have hq : (1 / 4 : ℝ) ^ N ≠ 0 := pow_ne_zero N (by norm_num)
  field_simp [hq]
  ring

/-- The general sharp asymptotic constant evaluates to `20 / 81` here. -/
theorem eightNinths_roundOptimalLossTruncationAsymptoticConst :
    roundOptimalLossTruncationAsymptoticConst
      (8 / 9 : ℝ) (1 / 16 : ℝ) 1 1 = 20 / 81 := by
  unfold roundOptimalLossTruncationAsymptoticConst roundBanTailNormCoeff
    roundBanInfWeight roundBanPrefixWeight roundBanTailWeight
  dsimp only
  rw [eightNinths_roundFirstBanCrossing,
    eightNinths_roundPeakDInf, eightNinths_roundBanRho_zero,
    eightNinths_roundK]
  norm_num [geomSum_succ, geomSum_zero, Real.rpow_natCast, Real.rpow_neg_one,
    Real.rpow_one]

/-- The explicit error quotient converges to the evaluated sharp constant. -/
theorem tendsto_eightNinths_roundOptimalLoss_error_div :
    Tendsto
      (fun N : ℕ =>
        (roundOptimalLossInf (8 / 9 : ℝ) (1 / 16 : ℝ) 1 1 -
          roundOptimalLoss (N + 1) (8 / 9 : ℝ) (1 / 16 : ℝ) 1 1) /
            (1 / 4 : ℝ) ^ N)
      atTop (nhds (20 / 81 : ℝ)) := by
  have hpow : Tendsto (fun N : ℕ => (1 / 4 : ℝ) ^ N) atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hlim : Tendsto
      (fun N : ℕ => 20 / 81 - (1 / 81 : ℝ) * (1 / 4 : ℝ) ^ N)
      atTop (nhds (20 / 81 : ℝ)) := by
    convert tendsto_const_nhds.sub (hpow.const_mul (1 / 81 : ℝ)) using 1 <;> norm_num
  apply hlim.congr
  intro N
  exact (eightNinths_roundOptimalLoss_error_div N).symm

/-- Every error quotient is below `20 / 81`, and every smaller constant is
exceeded on some horizon; hence this instance is sharp. -/
theorem eightNinths_roundOptimalLossTruncationAsymptoticConst_sharp :
    (∀ N : ℕ,
      (roundOptimalLossInf (8 / 9 : ℝ) (1 / 16 : ℝ) 1 1 -
        roundOptimalLoss (N + 1) (8 / 9 : ℝ) (1 / 16 : ℝ) 1 1) /
          (1 / 4 : ℝ) ^ N < 20 / 81) ∧
      ∀ C : ℝ, C < 20 / 81 → ∃ N : ℕ,
        C < (roundOptimalLossInf (8 / 9 : ℝ) (1 / 16 : ℝ) 1 1 -
          roundOptimalLoss (N + 1) (8 / 9 : ℝ) (1 / 16 : ℝ) 1 1) /
            (1 / 4 : ℝ) ^ N := by
  constructor
  · intro N
    rw [eightNinths_roundOptimalLoss_error_div]
    have hq : 0 < (1 / 4 : ℝ) ^ N := pow_pos (by norm_num) N
    linarith
  · intro C hC
    have hEventually : ∀ᶠ N : ℕ in atTop,
        C < (roundOptimalLossInf (8 / 9 : ℝ) (1 / 16 : ℝ) 1 1 -
          roundOptimalLoss (N + 1) (8 / 9 : ℝ) (1 / 16 : ℝ) 1 1) /
            (1 / 4 : ℝ) ^ N :=
      tendsto_eightNinths_roundOptimalLoss_error_div.eventually
        (Ioi_mem_nhds hC)
    exact hEventually.exists

end SafeAgents.TwoRates.WorkedEightNinths
