import Trial.Power.Axioms.GeneralNoBanBoxTruncation

/-!
# A rational worked instance in the general strict-no-ban box

At `a = 55 / 64`, `g = 1 / 16`, `θ = 1` and `R = 1`, the canonical plan
has no initial ban, geometric ratio `1 / 4` and first tail ratio `2 / 3`.
Its finite and infinite optimal losses are explicit squares.  The sharp
asymptotic constant for the normalised truncation error is `9 / 32`, and
the newest uniform general-no-ban bound specialises to this instance.
-/

namespace SafeAgents.TwoRates.WorkedFiftyFiveSixtyFourths

open Filter
open SafeAgents.TwoRates.GeneralNoBanBox
open scoped Topology

/-- The geometric ratio in the `a = 55 / 64` worked instance. -/
theorem fiftyFiveSixtyFourths_roundK : roundK (1 / 16 : ℝ) 1 = 1 / 4 := by
  unfold roundK
  convert (Real.pow_rpow_inv_natCast (x := (1 / 4 : ℝ)) (n := 2)
    (by norm_num) (by norm_num)) using 1 ; norm_num

/-- The first tail ratio in the `a = 55 / 64` worked instance. -/
theorem fiftyFiveSixtyFourths_roundBanRho_zero :
    roundBanRho (55 / 64 : ℝ) (1 / 16 : ℝ) 1 0 = 2 / 3 := by
  unfold roundBanRho
  norm_num [roundPeakH]

/-- The `a = 55 / 64` worked instance is in the strict no-ban regime. -/
theorem fiftyFiveSixtyFourths_roundFirstBanCrossing :
    roundFirstBanCrossing (55 / 64 : ℝ) (1 / 16 : ℝ) 1 = 0 := by
  apply roundFirstBanCrossing_eq_zero_of_neg_at_zero
  norm_num [roundBanD, roundBanB, geomSum, Real.rpow_natCast]

/-- The infinite-horizon normalisation in the `a = 55 / 64` instance. -/
theorem fiftyFiveSixtyFourths_roundPeakDInf :
    roundPeakDInf (55 / 64 : ℝ) (1 / 16 : ℝ) 1 0 = 9 / 8 := by
  unfold roundPeakDInf
  rw [fiftyFiveSixtyFourths_roundBanRho_zero, fiftyFiveSixtyFourths_roundK]
  norm_num

/-- The exact finite-horizon normalisation in the `a = 55 / 64` instance. -/
theorem fiftyFiveSixtyFourths_roundPeakD (N : ℕ) :
    roundPeakD (N + 1) (55 / 64 : ℝ) (1 / 16 : ℝ) 1 0 =
      9 / 8 - (1 / 8 : ℝ) * (1 / 4 : ℝ) ^ N := by
  have hD := roundPeakD_add_ban_eq_one_add_mul_geomSum N 0
    (55 / 64 : ℝ) (1 / 16 : ℝ) 1
  simp only [Nat.add_zero] at hD
  rw [hD, fiftyFiveSixtyFourths_roundBanRho_zero, fiftyFiveSixtyFourths_roundK,
    geomSum_eq_div (by norm_num : (1 / 4 : ℝ) ≠ 1) N]
  ring

/-- The exact infinite-horizon optimal loss in the `a = 55 / 64` instance. -/
theorem fiftyFiveSixtyFourths_roundOptimalLossInf :
    roundOptimalLossInf (55 / 64 : ℝ) (1 / 16 : ℝ) 1 1 = 81 / 64 := by
  unfold roundOptimalLossInf roundBanCandVLossInf
  rw [fiftyFiveSixtyFourths_roundFirstBanCrossing,
    fiftyFiveSixtyFourths_roundPeakDInf, fiftyFiveSixtyFourths_roundBanRho_zero,
    fiftyFiveSixtyFourths_roundK]
  norm_num [geomSum, Real.rpow_natCast, Real.rpow_neg_one, Real.rpow_one]

/-- The exact finite-horizon optimal loss in the `a = 55 / 64` instance. -/
theorem fiftyFiveSixtyFourths_roundOptimalLoss (N : ℕ) :
    roundOptimalLoss (N + 1) (55 / 64 : ℝ) (1 / 16 : ℝ) 1 1 =
      (9 / 8 - (1 / 8 : ℝ) * (1 / 4 : ℝ) ^ N) ^ 2 := by
  have hban : roundOptimalBan (N + 1) (55 / 64 : ℝ) (1 / 16 : ℝ) 1 = 0 := by
    unfold roundOptimalBan
    rw [fiftyFiveSixtyFourths_roundFirstBanCrossing]
    simp
  have hD : 0 < roundPeakD (N + 1) (55 / 64 : ℝ) (1 / 16 : ℝ) 1 0 :=
    roundPeakD_pos (by norm_num) (by norm_num) (by norm_num) 0
  have hDform : roundPeakD (N + 1) (55 / 64 : ℝ) (1 / 16 : ℝ) 1 0 =
      1 + (3 / 32 : ℝ) * geomSum (1 / 4 : ℝ) N := by
    unfold roundPeakD
    rw [show N + 1 - 0 - 1 = N by omega,
      fiftyFiveSixtyFourths_roundBanRho_zero, fiftyFiveSixtyFourths_roundK]
    ring
  unfold roundOptimalLoss roundOptimalPlan
  rw [hban]
  rw [roundLoss_roundBanCandV_weights (K := N + 1) (s := 0)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by omega)]
  rw [show N + 1 - 0 - 1 = N by omega]
  unfold roundBanPrefixWeight roundBanTailWeight
  rw [fiftyFiveSixtyFourths_roundBanRho_zero, fiftyFiveSixtyFourths_roundK,
    div_rpow_neg_eq_mul (by norm_num : (0 : ℝ) < 1) hD]
  simp only [Real.one_rpow, Real.rpow_one, one_mul]
  norm_num [geomSum_succ, geomSum_zero, Real.rpow_natCast, Real.rpow_neg_one,
    Real.rpow_one]
  rw [hDform, geomSum_eq_div (by norm_num : (1 / 4 : ℝ) ≠ 1) N]
  ring

/-- The exact normalised truncation error in the `a = 55 / 64` instance. -/
theorem fiftyFiveSixtyFourths_roundOptimalLoss_error_div (N : ℕ) :
    (roundOptimalLossInf (55 / 64 : ℝ) (1 / 16 : ℝ) 1 1 -
      roundOptimalLoss (N + 1) (55 / 64 : ℝ) (1 / 16 : ℝ) 1 1) /
        (1 / 4 : ℝ) ^ N =
      9 / 32 - (1 / 64 : ℝ) * (1 / 4 : ℝ) ^ N := by
  rw [fiftyFiveSixtyFourths_roundOptimalLossInf, fiftyFiveSixtyFourths_roundOptimalLoss]
  have hq : (1 / 4 : ℝ) ^ N ≠ 0 := pow_ne_zero N (by norm_num)
  field_simp [hq]
  ring

/-- The general sharp asymptotic constant evaluates to `9 / 32` here. -/
theorem fiftyFiveSixtyFourths_roundOptimalLossTruncationAsymptoticConst :
    roundOptimalLossTruncationAsymptoticConst
      (55 / 64 : ℝ) (1 / 16 : ℝ) 1 1 = 9 / 32 := by
  unfold roundOptimalLossTruncationAsymptoticConst roundBanTailNormCoeff
    roundBanInfWeight roundBanPrefixWeight roundBanTailWeight
  dsimp only
  rw [fiftyFiveSixtyFourths_roundFirstBanCrossing,
    fiftyFiveSixtyFourths_roundPeakDInf, fiftyFiveSixtyFourths_roundBanRho_zero,
    fiftyFiveSixtyFourths_roundK]
  norm_num [geomSum_succ, geomSum_zero, Real.rpow_natCast, Real.rpow_neg_one,
    Real.rpow_one]

/-- The explicit error quotient converges to the evaluated sharp constant. -/
theorem tendsto_fiftyFiveSixtyFourths_roundOptimalLoss_error_div :
    Tendsto
      (fun N : ℕ =>
        (roundOptimalLossInf (55 / 64 : ℝ) (1 / 16 : ℝ) 1 1 -
          roundOptimalLoss (N + 1) (55 / 64 : ℝ) (1 / 16 : ℝ) 1 1) /
            (1 / 4 : ℝ) ^ N)
      atTop (nhds (9 / 32 : ℝ)) := by
  have hpow : Tendsto (fun N : ℕ => (1 / 4 : ℝ) ^ N) atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hlim : Tendsto
      (fun N : ℕ => 9 / 32 - (1 / 64 : ℝ) * (1 / 4 : ℝ) ^ N)
      atTop (nhds (9 / 32 : ℝ)) := by
    convert tendsto_const_nhds.sub (hpow.const_mul (1 / 64 : ℝ)) using 1 ; norm_num
  apply hlim.congr
  intro N
  exact (fiftyFiveSixtyFourths_roundOptimalLoss_error_div N).symm

/-- Every error quotient is below `9 / 32`, and every smaller constant is
exceeded on some horizon; hence this instance is sharp. -/
theorem fiftyFiveSixtyFourths_roundOptimalLossTruncationAsymptoticConst_sharp :
    (∀ N : ℕ,
      (roundOptimalLossInf (55 / 64 : ℝ) (1 / 16 : ℝ) 1 1 -
        roundOptimalLoss (N + 1) (55 / 64 : ℝ) (1 / 16 : ℝ) 1 1) /
          (1 / 4 : ℝ) ^ N < 9 / 32) ∧
      ∀ C : ℝ, C < 9 / 32 → ∃ N : ℕ,
        C < (roundOptimalLossInf (55 / 64 : ℝ) (1 / 16 : ℝ) 1 1 -
          roundOptimalLoss (N + 1) (55 / 64 : ℝ) (1 / 16 : ℝ) 1 1) /
            (1 / 4 : ℝ) ^ N := by
  constructor
  · intro N
    rw [fiftyFiveSixtyFourths_roundOptimalLoss_error_div]
    have hq : 0 < (1 / 4 : ℝ) ^ N := pow_pos (by norm_num) N
    linarith
  · intro C hC
    have hEventually : ∀ᶠ N : ℕ in atTop,
        C < (roundOptimalLossInf (55 / 64 : ℝ) (1 / 16 : ℝ) 1 1 -
          roundOptimalLoss (N + 1) (55 / 64 : ℝ) (1 / 16 : ℝ) 1 1) /
            (1 / 4 : ℝ) ^ N :=
      tendsto_fiftyFiveSixtyFourths_roundOptimalLoss_error_div.eventually
        (Ioi_mem_nhds hC)
    exact hEventually.exists

/-- The uniform bound from `GeneralNoBanBoxTruncation` applies at this new
rational parameter tuple. -/
theorem fiftyFiveSixtyFourths_roundOptimalLossInf_sub_roundOptimalLoss_le_general_noBan_box
    (N : ℕ) :
    roundOptimalLossInf (55 / 64 : ℝ) (1 / 16 : ℝ) 1 1 -
      roundOptimalLoss (N + 1) (55 / 64 : ℝ) (1 / 16 : ℝ) 1 1 ≤
        (8 / 9 : ℝ) * (1 / 4 : ℝ) ^ N := by
  apply roundOptimalLossInf_sub_roundOptimalLoss_le_general_noBan_box <;>
    norm_num [Real.rpow_natCast]

end SafeAgents.TwoRates.WorkedFiftyFiveSixtyFourths
