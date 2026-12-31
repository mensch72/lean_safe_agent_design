import Trial.Power.OwnReference.UniformBoxOcticThetaCertificates

/-!
# A nonic-theta uniform box at stock rate one 4096th

This file certifies the fresh box `B = 2`, `ρ = 1/4096`, `Θ = 9` and its
simultaneous-endpoint member `(1, 1, 1/4096, 9, 2)`.  The exact losses and
pointwise contraction constant are rational multiples of `1 / log 2`.
The uniform factor is `1 / (16 * log 2)`, strictly below `1/11`, while the
endpoint constant is strictly above `8999/100000` and below `9/100`; thus
`8999/100000` is not a uniform bound (and neither is the older octic bound
`4/45`).  The endpoint/uniform ratio is `229432/229881`, with the tight
rational window `(510/511, 511/512)`, and the exact gap is `449/229881` times
the uniform factor.  The contraction threshold `919524 * log 2 / 28679` lies
in the tight rational window `(2778/125, 889/40)`.  The halve-rate/shift-theta
law identifies the uniform factor with the merged octic (and septic) box;
its general iteration preserves the factor along every halved-rate shifted
family, and the usual unique-fixed-point and six-step millionth certificates
follow uniformly over the fresh box.
-/

namespace SafeAgents.StockChain.OwnFixedPoint.UniformBoxNonicThetaCertificates

open Filter Function Set
open SafeAgents SafeAgents.Constrained SafeAgents.TwoRates SafeAgents.ProposalEval
open SafeAgents.StockChain.OwnFixedPoint.NoDiscount
open SafeAgents.StockChain.OwnFixedPoint.Order
open SafeAgents.StockChain.OwnFixedPoint.SmallBeta
open SafeAgents.StockChain.OwnFixedPoint.Contraction
open SafeAgents.StockChain.OwnFixedPoint.UniformBoxDynamics
open SafeAgents.StockChain.OwnFixedPoint.UniformBoxResidual
open SafeAgents.StockChain.OwnFixedPoint.UniformBoxFiveSixthsSixtyFourthCubicThetaCertificates
open scoped Topology NNReal

/-- The exact start count at `(γh, ζ) = (1, 1)`. -/
theorem stockStartCount_nonicTuple :
    stockStartCount (1 : ℝ) 1 = 2 := by
  norm_num [stockStartCount, Real.rpow_one]

/-- The exact hold-tail loss at `(γh, ζ, γr, η) = (1, 1, 1/4096, 9)`. -/
theorem stockHoldTailLoss_nonicTuple :
    stockHoldTailLoss (1 : ℝ) 1 (1 / 4096 : ℝ) 9 = 4097 / 2097152 := by
  norm_num [stockHoldTailLoss, stockStartCount, Real.rpow_one,
    Real.rpow_natCast, Real.rpow_neg_natCast]

/-- The exact use-tail loss at `γr = 1/4096`. -/
theorem stockUseTailLoss_nonicTuple :
    stockUseTailLoss (1 / 4096 : ℝ) = 4097 / 4096 := by
  norm_num [stockUseTailLoss]

/-- The exact full hold loss at the fresh endpoint parameters. -/
theorem stockHoldLoss_nonicTuple :
    stockHoldLoss (1 : ℝ) 1 (1 / 4096 : ℝ) 9 = 16781313 / 8589934592 := by
  norm_num [stockHoldLoss, stockHoldTailLoss, stockStartCount, Real.rpow_one,
    Real.rpow_natCast, Real.rpow_neg_natCast]

/-- The exact full use loss at the fresh endpoint parameters. -/
theorem stockUseLoss_nonicTuple :
    stockUseLoss (1 : ℝ) 1 (1 / 4096 : ℝ) 9 = 36865 / 16777216 := by
  norm_num [stockUseLoss, stockUseTailLoss, stockStartCount, Real.rpow_one,
    Real.rpow_natCast, Real.rpow_neg_natCast]

/-- The pointwise contraction constant at the fresh tuple is linear in strength. -/
theorem stockOwnContractionConstant_nonicTuple (β : ℝ) :
    stockOwnContractionConstant (1 : ℝ) 1 (1 / 4096 : ℝ) 9 β =
      28679 * β / (919524 * Real.log 2) := by
  unfold stockOwnContractionConstant
  rw [stockHoldLoss_nonicTuple, stockUseLoss_nonicTuple]
  have hlog : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  field_simp [hlog]
  ring

/-- At boundary strength `β = 2`, the pointwise constant has a short exact form. -/
theorem stockOwnContractionConstant_nonicTuple_two :
    stockOwnContractionConstant (1 : ℝ) 1 (1 / 4096 : ℝ) 9 2 =
      28679 / (459762 * Real.log 2) := by
  rw [stockOwnContractionConstant_nonicTuple]
  have hlog : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  field_simp [hlog]
  ring

/-- The simultaneous-endpoint tuple belongs to the fresh box. -/
theorem nonicTuple_mem_uniformBox :
    UniformContractionBox 2 (1 / 4096 : ℝ) 9
      (1 : ℝ) 1 (1 / 4096 : ℝ) 9 2 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- The uniform factor of the fresh box is exactly `1 / (16 * log 2)`. -/
theorem uniformBoxContractionFactor_nonicBox :
    uniformBoxContractionFactor 2 (1 / 4096 : ℝ) 9 =
      1 / (16 * Real.log 2) := by
  unfold uniformBoxContractionFactor
  have h2 : (2 : ℝ) ^ (9 : ℝ) = 512 := by
    rw [show (9 : ℝ) = ((9 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    norm_num
  rw [h2]
  have hlog : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  field_simp [hlog]
  ring

/-- Rational bounds for `log 2` used in the windows below. -/
theorem log_two_nonic_window :
    (693147 / 1000000 : ℝ) < Real.log 2 ∧
      Real.log 2 < 693148 / 1000000 := by
  constructor
  · linarith [Real.log_two_gt_d9]
  · linarith [Real.log_two_lt_d9]

/-- The fresh uniform factor lies strictly between `9/100` and `1/11`. -/
theorem uniformBoxContractionFactor_nonicBox_window :
    (9 / 100 : ℝ) < uniformBoxContractionFactor 2 (1 / 4096 : ℝ) 9 ∧
      uniformBoxContractionFactor 2 (1 / 4096 : ℝ) 9 < 1 / 11 := by
  rw [uniformBoxContractionFactor_nonicBox]
  have hlog := log_two_nonic_window
  have hden : 0 < 16 * Real.log 2 := by
    have : 0 < Real.log 2 := Real.log_pos (by norm_num)
    positivity
  constructor
  · rw [div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 100) hden]
    norm_num
    linarith [hlog.2]
  · rw [div_lt_div_iff₀ hden (by norm_num : (0 : ℝ) < 11)]
    norm_num
    linarith [hlog.1]

/-- The fresh uniform factor is strictly below one. -/
theorem uniformBoxContractionFactor_nonicBox_lt_one :
    uniformBoxContractionFactor 2 (1 / 4096 : ℝ) 9 < 1 := by
  linarith [uniformBoxContractionFactor_nonicBox_window.2]

/-- At strength two the endpoint constant lies strictly between
`8999/100000` and `9/100`. -/
theorem stockOwnContractionConstant_nonicTuple_two_window :
    (8999 / 100000 : ℝ) <
        stockOwnContractionConstant (1 : ℝ) 1 (1 / 4096 : ℝ) 9 2 ∧
      stockOwnContractionConstant (1 : ℝ) 1 (1 / 4096 : ℝ) 9 2 < 9 / 100 := by
  rw [stockOwnContractionConstant_nonicTuple_two]
  have hlog := log_two_nonic_window
  have hden : 0 < 459762 * Real.log 2 := by
    have : 0 < Real.log 2 := Real.log_pos (by norm_num)
    positivity
  constructor
  · rw [lt_div_iff₀ hden]
    have hstep : (8999 / 100000 : ℝ) * (459762 * Real.log 2) <
        (8999 / 100000 : ℝ) * (459762 * (693148 / 1000000 : ℝ)) := by
      gcongr
      exact hlog.2
    have hnum : (8999 / 100000 : ℝ) * (459762 * (693148 / 1000000 : ℝ)) <
        28679 := by norm_num
    exact lt_trans hstep hnum
  · rw [div_lt_iff₀ hden]
    have hstep : (9 / 100 : ℝ) * (459762 * (693147 / 1000000 : ℝ)) <
        (9 / 100 : ℝ) * (459762 * Real.log 2) := by
      gcongr
      exact hlog.1
    have hnum : (28679 : ℝ) <
        (9 / 100 : ℝ) * (459762 * (693147 / 1000000 : ℝ)) := by norm_num
    exact lt_trans hnum hstep

/-- At strength two the endpoint constant also lies strictly below `1/11`. -/
theorem stockOwnContractionConstant_nonicTuple_two_lt_eleventh :
    stockOwnContractionConstant (1 : ℝ) 1 (1 / 4096 : ℝ) 9 2 < 1 / 11 := by
  linarith [stockOwnContractionConstant_nonicTuple_two_window.2]

/-- Every member of the fresh box has pointwise contraction constant below `1/11`. -/
theorem nonicBox_stockOwnContractionConstant_lt_eleventh
    {γh ζ γr η β : ℝ}
    (hbox : UniformContractionBox 2 (1 / 4096 : ℝ) 9 γh ζ γr η β) :
    stockOwnContractionConstant γh ζ γr η β < 1 / 11 :=
  (stockOwnContractionConstant_le_uniform_box hbox).trans_lt
    uniformBoxContractionFactor_nonicBox_window.2

/-- **Sharpness witness.** No constant at most `8999/100000` bounds the pointwise
contraction constant uniformly on the fresh box. -/
theorem not_nonicBox_uniform_bound_eightyNineNineThousandths :
    ¬ ∀ γh ζ γr η β : ℝ,
      UniformContractionBox 2 (1 / 4096 : ℝ) 9 γh ζ γr η β →
        stockOwnContractionConstant γh ζ γr η β ≤ 8999 / 100000 := by
  intro hbound
  have h := hbound 1 1 (1 / 4096 : ℝ) 9 2 nonicTuple_mem_uniformBox
  linarith [stockOwnContractionConstant_nonicTuple_two_window.1]

/-- The older octic rational bound `4/45` also fails on the nonic box. -/
theorem not_nonicBox_uniform_bound_four_forty_fifths :
    ¬ ∀ γh ζ γr η β : ℝ,
      UniformContractionBox 2 (1 / 4096 : ℝ) 9 γh ζ γr η β →
        stockOwnContractionConstant γh ζ γr η β ≤ 4 / 45 := by
  intro hbound
  have h := hbound 1 1 (1 / 4096 : ℝ) 9 2 nonicTuple_mem_uniformBox
  linarith [stockOwnContractionConstant_nonicTuple_two_window.1]

/-- Strict contraction at the fresh tuple has an exact linear strength threshold. -/
theorem nonicTuple_contraction_lt_one_iff (β : ℝ) :
    stockOwnContractionConstant (1 : ℝ) 1 (1 / 4096 : ℝ) 9 β < 1 ↔
      β < 919524 * Real.log 2 / 28679 := by
  rw [stockOwnContractionConstant_nonicTuple]
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hden : 0 < 919524 * Real.log 2 := by positivity
  rw [div_lt_one hden, lt_div_iff₀ (by norm_num : (0 : ℝ) < 28679)]
  constructor <;> intro h <;> nlinarith

/-- The exact contraction threshold lies in the tight rational window
`(2778/125, 889/40)`. -/
theorem nonicTuple_contraction_threshold_window :
    (2778 / 125 : ℝ) < 919524 * Real.log 2 / 28679 ∧
      (919524 * Real.log 2 / 28679 : ℝ) < 889 / 40 := by
  have hlog := log_two_nonic_window
  constructor
  · rw [lt_div_iff₀ (by norm_num : (0 : ℝ) < 28679)]
    have hstep : (2778 / 125 : ℝ) * 28679 <
        919524 * (693147 / 1000000 : ℝ) := by norm_num
    have hmono : 919524 * (693147 / 1000000 : ℝ) <
        919524 * Real.log 2 := by
      gcongr
      exact hlog.1
    exact lt_trans hstep hmono
  · rw [div_lt_iff₀ (by norm_num : (0 : ℝ) < 28679)]
    have hstep : 919524 * Real.log 2 <
        919524 * (693148 / 1000000 : ℝ) := by
      gcongr
      exact hlog.2
    have hnum : 919524 * (693148 / 1000000 : ℝ) <
        (889 / 40 : ℝ) * 28679 := by norm_num
    exact lt_trans hstep hnum

/-- At the simultaneous endpoints, the pointwise constant is exactly
`229432/229881` times the uniform box factor. -/
theorem stockOwnContractionConstant_nonicTuple_ratio :
    stockOwnContractionConstant (1 : ℝ) 1 (1 / 4096 : ℝ) 9 2 =
      (229432 / 229881) * uniformBoxContractionFactor 2 (1 / 4096 : ℝ) 9 := by
  rw [stockOwnContractionConstant_nonicTuple_two, uniformBoxContractionFactor_nonicBox]
  have hlog : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  field_simp [hlog]
  norm_num

/-- The exact endpoint ratio has the tight rational window `(510/511, 511/512)`. -/
theorem nonicTuple_ratio_window :
    (510 / 511 : ℝ) < 229432 / 229881 ∧
      (229432 / 229881 : ℝ) < 511 / 512 := by
  norm_num

/-- The exact gap between the uniform factor and the endpoint pointwise constant. -/
theorem uniformBoxContractionFactor_sub_nonicTuple :
    uniformBoxContractionFactor 2 (1 / 4096 : ℝ) 9 -
      stockOwnContractionConstant (1 : ℝ) 1 (1 / 4096 : ℝ) 9 2 =
        449 / (3678096 * Real.log 2) := by
  rw [stockOwnContractionConstant_nonicTuple_two, uniformBoxContractionFactor_nonicBox]
  have hlog : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  field_simp [hlog]
  norm_num

/-- Even with all scalar endpoints attained, the pointwise constant is strictly
below the uniform factor. -/
theorem stockOwnContractionConstant_nonicTuple_lt_uniformBox :
    stockOwnContractionConstant (1 : ℝ) 1 (1 / 4096 : ℝ) 9 2 <
      uniformBoxContractionFactor 2 (1 / 4096 : ℝ) 9 := by
  have hgap := uniformBoxContractionFactor_sub_nonicTuple
  have hpos : 0 < 449 / (3678096 * Real.log 2) := by
    have : 0 < Real.log 2 := Real.log_pos (by norm_num)
    positivity
  linarith

/-- The exact gap is `449/229881` times the uniform factor itself. -/
theorem uniformBoxContractionFactor_sub_nonicTuple_eq_ratio :
    uniformBoxContractionFactor 2 (1 / 4096 : ℝ) 9 -
      stockOwnContractionConstant (1 : ℝ) 1 (1 / 4096 : ℝ) 9 2 =
        (449 / 229881) * uniformBoxContractionFactor 2 (1 / 4096 : ℝ) 9 := by
  rw [stockOwnContractionConstant_nonicTuple_ratio]
  ring

/-- The merged halve-rate/shift-theta law identifies the fresh uniform factor
with the octic-box factor. -/
theorem uniformBoxContractionFactor_nonicBox_eq_octicBox :
    uniformBoxContractionFactor 2 (1 / 4096 : ℝ) 9 =
      uniformBoxContractionFactor 2 (1 / 2048 : ℝ) 8 := by
  have h := SafeAgents.StockChain.OwnFixedPoint.UniformBoxQuinticThetaCertificates.uniformBoxContractionFactor_halve_rate_succ_theta
    (2 : ℝ) (1 / 2048 : ℝ) 8
  simpa only [show (1 / 2048 : ℝ) / 2 = 1 / 4096 by norm_num,
    show (8 : ℝ) + 1 = 9 by norm_num] using h

/-- Composing the halve-rate/shift-theta law with the merged octic identity
also identifies the nonic uniform factor with the septic-box factor. -/
theorem uniformBoxContractionFactor_nonicBox_eq_septicBox :
    uniformBoxContractionFactor 2 (1 / 4096 : ℝ) 9 =
      uniformBoxContractionFactor 2 (1 / 1024 : ℝ) 7 := by
  rw [uniformBoxContractionFactor_nonicBox_eq_octicBox]
  exact SafeAgents.StockChain.OwnFixedPoint.UniformBoxOcticThetaCertificates.uniformBoxContractionFactor_octicBox_eq_septicBox

/-- Iterating the halve-rate/shift-theta law: halving the stock rate `n` times
and raising the discount cap by `n` leaves the uniform box factor unchanged. -/
theorem uniformBoxContractionFactor_halve_rate_iterate (B ρ Θ : ℝ) (n : ℕ) :
    uniformBoxContractionFactor B (ρ / (2 : ℝ) ^ n) (Θ + n) =
      uniformBoxContractionFactor B ρ Θ := by
  induction n with
  | zero => simp
  | succ n ih =>
      have hpow : ρ / (2 : ℝ) ^ (n + 1) = (ρ / (2 : ℝ) ^ n) / 2 := by
        rw [pow_succ]
        have h2 : (2 : ℝ) ^ n ≠ 0 := by positivity
        field_simp [h2]
      have htheta : Θ + ((n + 1 : ℕ) : ℝ) = (Θ + (n : ℝ)) + 1 := by
        push_cast
        ring
      have hstep :=
        SafeAgents.StockChain.OwnFixedPoint.UniformBoxQuinticThetaCertificates.uniformBoxContractionFactor_halve_rate_succ_theta
          B (ρ / (2 : ℝ) ^ n) (Θ + n)
      rw [hpow, htheta, hstep, ih]

/-- Every iterated halving of the stock rate together with the same shift of
the discount cap from the nonic box keeps the uniform factor `1/(16 log 2)`. -/
theorem uniformBoxContractionFactor_nonicScaled (n : ℕ) :
    uniformBoxContractionFactor 2 ((1 / 4096 : ℝ) / (2 : ℝ) ^ n) (9 + n) =
      1 / (16 * Real.log 2) := by
  rw [uniformBoxContractionFactor_halve_rate_iterate,
    uniformBoxContractionFactor_nonicBox]

/-- Doubling the stock rate from the fresh box preserves box membership. -/
theorem nonicBox_subset_rateDoubledBox
    {γh ζ γr η β : ℝ}
    (hbox : UniformContractionBox 2 (1 / 4096 : ℝ) 9 γh ζ γr η β) :
    UniformContractionBox 2 (1 / 2048 : ℝ) 9 γh ζ γr η β :=
  uniformContractionBox_mono_rate hbox (by norm_num)

/-- Doubling the stock rate doubles the fresh uniform factor. -/
theorem uniformBoxContractionFactor_nonicBox_rateDoubled :
    uniformBoxContractionFactor 2 (1 / 2048 : ℝ) 9 =
      2 * uniformBoxContractionFactor 2 (1 / 4096 : ℝ) 9 := by
  have h := uniformBoxContractionFactor_mul_rate 2 2 (1 / 4096 : ℝ) 9
  norm_num at h
  exact h

/-- The fresh boundary tuple has exactly one own-reference fixed point. -/
theorem nonicTuple_existsUnique_fixedPoint :
    ∃! x : ℝ, stockOwnFixedPoint (1 : ℝ) 1 (1 / 4096 : ℝ) 9 2 x := by
  exact existsUnique_stockOwnFixedPoint_of_uniformBox
    nonicTuple_mem_uniformBox uniformBoxContractionFactor_nonicBox_lt_one

/-- Every member of the fresh box has exactly one own-reference fixed point. -/
theorem existsUnique_stockOwnFixedPoint_nonicBox
    {γh ζ γr η β : ℝ}
    (hbox : UniformContractionBox 2 (1 / 4096 : ℝ) 9 γh ζ γr η β) :
    ∃! x : ℝ, stockOwnFixedPoint γh ζ γr η β x := by
  exact existsUnique_stockOwnFixedPoint_of_uniformBox hbox
    uniformBoxContractionFactor_nonicBox_lt_one

/-- Six steps give a millionth fixed-point error certificate simultaneously
for every parameter tuple in the fresh box and every unit-interval initial point. -/
theorem dist_stockOwnIterFrom_nonicBox_lt_millionth_of_six_le
    {γh ζ γr η β x₀ p : ℝ} {n : ℕ}
    (hbox : UniformContractionBox 2 (1 / 4096 : ℝ) 9 γh ζ γr η β)
    (hx₀ : x₀ ∈ Icc (0 : ℝ) 1)
    (hfix : stockOwnFixedPoint γh ζ γr η β p) (hn : 6 ≤ n) :
    dist (stockOwnIterFrom γh ζ γr η β x₀ n) p < 1 / 1000000 := by
  have hq0 : 0 ≤ uniformBoxContractionFactor 2 (1 / 4096 : ℝ) 9 :=
    uniformBoxContractionFactor_nonneg (by norm_num) (by norm_num)
  have hq1 : uniformBoxContractionFactor 2 (1 / 4096 : ℝ) 9 ≤ 1 :=
    uniformBoxContractionFactor_nonicBox_lt_one.le
  have hbase := dist_stockOwnIterFrom_fixedPoint_le_uniformBox hbox hx₀ hfix n
  have hpow : uniformBoxContractionFactor 2 (1 / 4096 : ℝ) 9 ^ n ≤
      uniformBoxContractionFactor 2 (1 / 4096 : ℝ) 9 ^ 6 :=
    pow_le_pow_of_le_one hq0 hq1 hn
  have hpow11 : uniformBoxContractionFactor 2 (1 / 4096 : ℝ) 9 ^ 6 ≤
      (1 / 11 : ℝ) ^ 6 :=
    pow_le_pow_left₀ hq0 uniformBoxContractionFactor_nonicBox_window.2.le 6
  exact hbase.trans_lt (lt_of_le_of_lt (hpow.trans hpow11) (by norm_num))

/-- The observable consecutive residual is below one millionth from step six
on, uniformly over the fresh box. -/
theorem dist_stockOwnIterFrom_succ_nonicBox_lt_millionth_of_six_le
    {γh ζ γr η β x₀ : ℝ} {n : ℕ}
    (hbox : UniformContractionBox 2 (1 / 4096 : ℝ) 9 γh ζ γr η β)
    (hx₀ : x₀ ∈ Icc (0 : ℝ) 1) (hn : 6 ≤ n) :
    dist (stockOwnIterFrom γh ζ γr η β x₀ n)
      (stockOwnIterFrom γh ζ γr η β x₀ (n + 1)) < 1 / 1000000 := by
  have hq0 : 0 ≤ uniformBoxContractionFactor 2 (1 / 4096 : ℝ) 9 :=
    uniformBoxContractionFactor_nonneg (by norm_num) (by norm_num)
  have hq1 : uniformBoxContractionFactor 2 (1 / 4096 : ℝ) 9 ≤ 1 :=
    uniformBoxContractionFactor_nonicBox_lt_one.le
  have hbase := dist_stockOwnIterFrom_succ_le_uniformBox_pow hbox hx₀ n
  have hpow : uniformBoxContractionFactor 2 (1 / 4096 : ℝ) 9 ^ n ≤
      uniformBoxContractionFactor 2 (1 / 4096 : ℝ) 9 ^ 6 :=
    pow_le_pow_of_le_one hq0 hq1 hn
  have hpow11 : uniformBoxContractionFactor 2 (1 / 4096 : ℝ) 9 ^ 6 ≤
      (1 / 11 : ℝ) ^ 6 :=
    pow_le_pow_left₀ hq0 uniformBoxContractionFactor_nonicBox_window.2.le 6
  exact hbase.trans_lt (lt_of_le_of_lt (hpow.trans hpow11) (by norm_num))

/-- The endpoint-envelope width is below one millionth from step six on,
uniformly over the fresh box. -/
theorem stockOwnIterOne_sub_half_nonicBox_lt_millionth_of_six_le
    {γh ζ γr η β : ℝ} {n : ℕ}
    (hbox : UniformContractionBox 2 (1 / 4096 : ℝ) 9 γh ζ γr η β) (hn : 6 ≤ n) :
    stockOwnIterOne γh ζ γr η β n - stockOwnIterHalf γh ζ γr η β n <
      1 / 1000000 := by
  have hq0 : 0 ≤ uniformBoxContractionFactor 2 (1 / 4096 : ℝ) 9 :=
    uniformBoxContractionFactor_nonneg (by norm_num) (by norm_num)
  have hq1 : uniformBoxContractionFactor 2 (1 / 4096 : ℝ) 9 ≤ 1 :=
    uniformBoxContractionFactor_nonicBox_lt_one.le
  have hbase := stockOwnIterOne_sub_half_le_uniformBox hbox
    uniformBoxContractionFactor_nonicBox_lt_one n
  have hpow : uniformBoxContractionFactor 2 (1 / 4096 : ℝ) 9 ^ n ≤
      uniformBoxContractionFactor 2 (1 / 4096 : ℝ) 9 ^ 6 :=
    pow_le_pow_of_le_one hq0 hq1 hn
  have hpow11 : uniformBoxContractionFactor 2 (1 / 4096 : ℝ) 9 ^ 6 ≤
      (1 / 11 : ℝ) ^ 6 :=
    pow_le_pow_left₀ hq0 uniformBoxContractionFactor_nonicBox_window.2.le 6
  exact hbase.trans_lt (lt_of_le_of_lt (hpow.trans hpow11) (by norm_num))

/-- At the fresh boundary tuple, every unit-interval orbit has the explicit
pointwise geometric majorant `(1/11)^n` to any fixed point. -/
theorem dist_stockOwnIterFrom_nonicTuple_le_eleventh_pow
    {x₀ p : ℝ} (hx₀ : x₀ ∈ Icc (0 : ℝ) 1)
    (hfix : stockOwnFixedPoint (1 : ℝ) 1 (1 / 4096 : ℝ) 9 2 p) (n : ℕ) :
    dist (stockOwnIterFrom (1 : ℝ) 1 (1 / 4096 : ℝ) 9 2 x₀ n) p ≤
      (1 / 11 : ℝ) ^ n := by
  have hp : p ∈ Icc (0 : ℝ) 1 :=
    ⟨(stockOwnFixedPoint_bounds hfix).1.le, (stockOwnFixedPoint_bounds hfix).2.le⟩
  have hK0 : 0 ≤ stockOwnContractionConstant (1 : ℝ) 1 (1 / 4096 : ℝ) 9 2 :=
    stockOwnContractionConstant_nonneg (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
  have hbase := dist_stockOwnIterFrom_fixedPoint_le_pow
    (γh := (1 : ℝ)) (ζ := (1 : ℝ)) (γr := (1 / 4096 : ℝ)) (η := (9 : ℝ))
    (β := (2 : ℝ)) (x₀ := x₀) (p := p)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hx₀ hp hfix n
  exact hbase.trans (pow_le_pow_left₀ hK0
    stockOwnContractionConstant_nonicTuple_two_lt_eleventh.le n)

/-- At the fresh boundary tuple itself, the sharper pointwise rate gives a
millionth fixed-point certificate from step six on. -/
theorem dist_stockOwnIterFrom_nonicTuple_lt_millionth_of_six_le
    {x₀ p : ℝ} {n : ℕ} (hx₀ : x₀ ∈ Icc (0 : ℝ) 1)
    (hfix : stockOwnFixedPoint (1 : ℝ) 1 (1 / 4096 : ℝ) 9 2 p) (hn : 6 ≤ n) :
    dist (stockOwnIterFrom (1 : ℝ) 1 (1 / 4096 : ℝ) 9 2 x₀ n) p <
      1 / 1000000 := by
  have hbase :=
    dist_stockOwnIterFrom_nonicTuple_le_eleventh_pow
      hx₀ hfix n
  have hpow : (1 / 11 : ℝ) ^ n ≤ (1 / 11 : ℝ) ^ 6 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hn
  exact hbase.trans_lt (lt_of_le_of_lt hpow (by norm_num))

end SafeAgents.StockChain.OwnFixedPoint.UniformBoxNonicThetaCertificates
