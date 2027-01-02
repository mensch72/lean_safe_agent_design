import Trial.Power.Axioms.RoughIndependentBitSoftWait

/-!
# Repeated soft choices: an explicit hold-then-choose-again model

The merged `RoughIndependentBitSoftWait` calculation is one-shot: `use`
releases immediately and `hold` releases after `T(b)`.  It does not determine
a repeated play.  This file isolates one possible additional dynamic
assumption: a hold lasts `T`, after which the robot chooses again, while `use`
ends the wait.  Under that assumption the expected accumulated wait has an
exact geometric formula.  This is a reduced repeated-choice model, not a
proof about the full discrete stock metric.

The specialization holds the choice point fixed across rounds and uses the
same holding probability and release time as the one-shot independent-bit
calculation.  Thus it also shows what extra stationarity and dynamic
assumptions are needed to transfer the one-shot unboundedness result to
repeated choices.
-/

namespace SafeAgents.TwoRates.RoughIndependentBitRepeatedWait

open Filter
open SafeAgents.Constrained
open SafeAgents.TwoRates.RoughIndependentBitSoftWait

/-- Expected accumulated wait for at most `n` repeated binary choices.  A
hold has probability `q`, costs `T`, and is followed by another choice; use
ends the wait at zero additional cost.  If all `n` choices are holds, the
finite-horizon accumulated wait is included. -/
noncomputable def repeatedHoldMeanWait (q T : ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => q * (T + repeatedHoldMeanWait q T n)

/-- The finite-horizon recurrence in equation form. -/
@[simp] theorem repeatedHoldMeanWait_succ (q T : ℝ) (n : ℕ) :
    repeatedHoldMeanWait q T (n + 1) =
      q * (T + repeatedHoldMeanWait q T n) := rfl

/-- **Exact finite-horizon mean wait.**  The expected wait is
`q * T * (1 + q + … + q^(n−1))`. -/
theorem repeatedHoldMeanWait_eq_geomSum (q T : ℝ) (n : ℕ) :
    repeatedHoldMeanWait q T n = q * T * geomSum q n := by
  induction n with
  | zero => simp [repeatedHoldMeanWait, geomSum]
  | succ n ih =>
      rw [repeatedHoldMeanWait_succ, ih, geomSum_succ_eq]
      ring

/-- For nonnegative `q`, every nonempty geometric sum is at least one. -/
theorem one_le_geomSum_of_nonneg {q : ℝ} (hq : 0 ≤ q) {n : ℕ} (hn : 0 < n) :
    1 ≤ geomSum q n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  rw [geomSum_succ_eq]
  have h := geomSum_nonneg hq m
  nlinarith

/-- **Limit of the repeated-choice mean wait.**  For `0 ≤ q < 1`, the
finite-horizon expectations converge to `q*T/(1−q)`. -/
theorem tendsto_repeatedHoldMeanWait {q T : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    Tendsto (fun n : ℕ => repeatedHoldMeanWait q T n) atTop
      (nhds (q * T / (1 - q))) := by
  have h := (geomSum_tendsto_inv hq0 hq1).const_mul (q * T)
  simpa only [repeatedHoldMeanWait_eq_geomSum, one_div, div_eq_mul_inv, mul_assoc, one_mul] using h

/-- The holding probability at the independent-bit choice point, with the
same soft-maximum reference as in the one-shot calculation. -/
noncomputable def independentBitHoldProb (P : Par) (A ωr θ b : ℝ) : ℝ :=
  holdProbability P (independentBitHoldPower A ωr θ b)
    (independentBitUsePower A ωr θ b) (independentBitSoftReference P A ωr θ b)

/-- The one-shot mean wait written using `independentBitHoldProb`. -/
theorem independentBitSoftMeanWait_eq_holdProb_mul (P : Par) (A ωr θ b : ℝ) :
    independentBitSoftMeanWait P A ωr θ b =
      independentBitHoldProb P A ωr θ b * independentBitReleaseTime A ωr θ b := by
  rfl

/-- The holding probability is positive. -/
theorem independentBitHoldProb_pos {P : Par} (hP : P.Ok) (A ωr θ b : ℝ) :
    0 < independentBitHoldProb P A ωr θ b := by
  exact holdProbability_pos hP.beta_pos _ _ _

/-- The holding probability is strictly below one. -/
theorem independentBitHoldProb_lt_one {P : Par} (hP : P.Ok) (A ωr θ b : ℝ) :
    independentBitHoldProb P A ωr θ b < 1 := by
  exact holdProbability_lt_one hP.beta_pos _ _ _

/-- Holding is strictly more likely than using in the independent-bit
short-stay model, so its probability is above one half. -/
theorem one_half_lt_independentBitHoldProb {P : Par} (hP : P.Ok)
    {A ωr θ : ℝ} (hA : 0 < A) (hωr : 0 < ωr) (hθ : 0 < θ)
    {b : ℝ} (hb : 0 ≤ b) :
    1 / 2 < independentBitHoldProb P A ωr θ b := by
  unfold independentBitHoldProb
  exact one_half_lt_holdProbability hP
    (independentBitUsePower_lt_holdPower hA hωr hθ hb)
    (independentBitHoldPower_le_softReference hP.beta_pos A ωr θ b)
    (independentBitUsePower_le_softReference hP.beta_pos A ωr θ b)

/-- Expected accumulated wait in the reduced repeated-hold independent-bit
model, with at most `n` choices. -/
noncomputable def independentBitRepeatedHoldMeanWait
    (P : Par) (A ωr θ b : ℝ) (n : ℕ) : ℝ :=
  repeatedHoldMeanWait (independentBitHoldProb P A ωr θ b)
    (independentBitReleaseTime A ωr θ b) n

/-- The limiting mean wait in the reduced repeated-hold model. -/
noncomputable def independentBitRepeatedHoldMeanWaitLimit
    (P : Par) (A ωr θ b : ℝ) : ℝ :=
  independentBitHoldProb P A ωr θ b * independentBitReleaseTime A ωr θ b /
    (1 - independentBitHoldProb P A ωr θ b)

/-- **Exact finite-horizon formula in the independent-bit model.** -/
theorem independentBitRepeatedHoldMeanWait_eq_geomSum
    (P : Par) (A ωr θ b : ℝ) (n : ℕ) :
    independentBitRepeatedHoldMeanWait P A ωr θ b n =
      independentBitHoldProb P A ωr θ b * independentBitReleaseTime A ωr θ b *
        geomSum (independentBitHoldProb P A ωr θ b) n := by
  exact repeatedHoldMeanWait_eq_geomSum _ _ _

/-- **The repeated-choice expectations converge to the stated limit** for
every fixed bit count. -/
theorem tendsto_independentBitRepeatedHoldMeanWait {P : Par} (hP : P.Ok)
    (A ωr θ b : ℝ) :
    Tendsto (fun n : ℕ => independentBitRepeatedHoldMeanWait P A ωr θ b n) atTop
      (nhds (independentBitRepeatedHoldMeanWaitLimit P A ωr θ b)) := by
  exact tendsto_repeatedHoldMeanWait
    (independentBitHoldProb_pos hP A ωr θ b).le
    (independentBitHoldProb_lt_one hP A ωr θ b)

/-- In the repeated-hold model the limiting mean wait is strictly greater
than the one-shot release time: holding has probability above one half. -/
theorem independentBitReleaseTime_lt_repeatedLimit {P : Par} (hP : P.Ok)
    {A ωr θ : ℝ} (hA : 0 < A) (hωr : 0 < ωr) (hθ : 0 < θ)
    {b : ℝ} (hb : 0 ≤ b) :
    independentBitReleaseTime A ωr θ b <
      independentBitRepeatedHoldMeanWaitLimit P A ωr θ b := by
  set q := independentBitHoldProb P A ωr θ b with hq
  set T := independentBitReleaseTime A ωr θ b with hT
  have hqhalf : 1 / 2 < q := by
    rw [hq]
    exact one_half_lt_independentBitHoldProb hP hA hωr hθ hb
  have hq1 : q < 1 := by
    rw [hq]
    exact independentBitHoldProb_lt_one hP A ωr θ b
  have hTpos : 0 < T := by
    rw [hT]
    exact independentBitReleaseTime_pos hA hωr hθ hb
  change T < q * T / (1 - q)
  rw [lt_div_iff₀ (sub_pos.mpr hq1)]
  have hprod : 0 < (q - 1 / 2) * T := mul_pos (sub_pos.mpr hqhalf) hTpos
  nlinarith

/-- **No uniform bound for any fixed positive number of repeated choices.**
The first-choice term already gives the one-shot mean wait, and the remaining
terms are nonnegative. -/
theorem independentBitRepeatedHoldMeanWait_unbounded_fixed_horizon {P : Par}
    (hP : P.Ok) {A ωr θ : ℝ} (hA : 0 < A) (hωr : 0 < ωr) (hθ : 0 < θ)
    {n : ℕ} (hn : 0 < n) :
    ¬ ∃ B : ℝ, ∀ b : ℝ, 0 ≤ b →
      independentBitRepeatedHoldMeanWait P A ωr θ b n ≤ B := by
  rintro ⟨B, hB⟩
  apply independentBitSoftMeanWait_unbounded hP hA hωr hθ
  refine ⟨B, fun b hb => ?_⟩
  have hq : 0 ≤ independentBitHoldProb P A ωr θ b :=
    (independentBitHoldProb_pos hP A ωr θ b).le
  have hT : 0 ≤ independentBitReleaseTime A ωr θ b :=
    (independentBitReleaseTime_pos hA hωr hθ hb).le
  have hgeom : 1 ≤ geomSum (independentBitHoldProb P A ωr θ b) n :=
    one_le_geomSum_of_nonneg hq hn
  have hfirst : independentBitSoftMeanWait P A ωr θ b ≤
      independentBitRepeatedHoldMeanWait P A ωr θ b n := by
    rw [independentBitSoftMeanWait_eq_holdProb_mul,
      independentBitRepeatedHoldMeanWait_eq_geomSum]
    simpa using mul_le_mul_of_nonneg_left hgeom
      (mul_nonneg hq hT)
  exact hfirst.trans (hB b hb)

/-- **No uniform bound for the limiting repeated-choice mean wait.**  The
proof compares it with the release time and then with the merged one-shot
unboundedness theorem. -/
theorem independentBitRepeatedHoldMeanWaitLimit_unbounded {P : Par}
    (hP : P.Ok) {A ωr θ : ℝ} (hA : 0 < A) (hωr : 0 < ωr) (hθ : 0 < θ) :
    ¬ ∃ B : ℝ, ∀ b : ℝ, 0 ≤ b →
      independentBitRepeatedHoldMeanWaitLimit P A ωr θ b ≤ B := by
  rintro ⟨B, hB⟩
  apply independentBitSoftMeanWait_unbounded hP hA hωr hθ
  refine ⟨B, fun b hb => ?_⟩
  have hone := independentBitSoftMeanWait_strict_bounds hP hA hωr hθ hb
  have hrep := independentBitReleaseTime_lt_repeatedLimit hP hA hωr hθ hb
  exact (hone.2.trans hrep).le.trans (hB b hb)

end SafeAgents.TwoRates.RoughIndependentBitRepeatedWait

/-! ### Finite-stock depletion: one release per one-shot decision

In this second, complementary model a stock of `n` bits is released one bit at
a time.  At remaining stock `k`, the robot makes the merged one-shot choice:
`use` releases immediately and `hold` releases after `T(k)`.  After either
release the robot repeats on stock `k−1`.  Thus the total expected wait is a
sum of one-shot expectations, not the hold-then-choose-again recurrence above.
-/

namespace SafeAgents.TwoRates.RoughIndependentBitRepeatedWait

open SafeAgents.Constrained
open SafeAgents.TwoRates.RoughIndependentBitSoftWait

/-- The constant term of the affine release-time formula. -/
noncomputable def independentBitReleaseBase (A ωr θ : ℝ) : ℝ :=
  Real.log (1 + ωr / (θ * A)) / (ωr + θ * A)

/-- The positive slope of the release time in the number of bits. -/
noncomputable def independentBitReleaseSlope (A ωr θ : ℝ) : ℝ :=
  θ * Real.log 2 / (ωr + θ * A)

/-- The release time is affine in the bit count. -/
theorem independentBitReleaseTime_eq_base_add_slope (A ωr θ b : ℝ) :
    independentBitReleaseTime A ωr θ b =
      independentBitReleaseBase A ωr θ + independentBitReleaseSlope A ωr θ * b := by
  unfold independentBitReleaseTime independentBitReleaseBase independentBitReleaseSlope
  ring

/-- The constant term is positive for positive rates. -/
theorem independentBitReleaseBase_pos {A ωr θ : ℝ}
    (hA : 0 < A) (hωr : 0 < ωr) (hθ : 0 < θ) :
    0 < independentBitReleaseBase A ωr θ := by
  unfold independentBitReleaseBase
  apply div_pos
  · apply Real.log_pos
    have h := div_pos hωr (mul_pos hθ hA)
    linarith
  · exact add_pos hωr (mul_pos hθ hA)

/-- The slope is positive for positive rates. -/
theorem independentBitReleaseSlope_pos {A ωr θ : ℝ}
    (hA : 0 < A) (hωr : 0 < ωr) (hθ : 0 < θ) :
    0 < independentBitReleaseSlope A ωr θ := by
  unfold independentBitReleaseSlope
  exact div_pos (mul_pos hθ (Real.log_pos (by norm_num : (1 : ℝ) < 2)))
    (add_pos hωr (mul_pos hθ hA))

/-- Sum of the release times at remaining stocks `1, …, n`. -/
noncomputable def sequentialBitReleaseTimeSum (A ωr θ : ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => independentBitReleaseTime A ωr θ (↑(n + 1) : ℝ) +
      sequentialBitReleaseTimeSum A ωr θ n

/-- Total expected wait until a finite stock is exhausted, with one bit
released at each one-shot decision. -/
noncomputable def sequentialBitMeanWait (P : Par) (A ωr θ : ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => independentBitSoftMeanWait P A ωr θ (↑(n + 1) : ℝ) +
      sequentialBitMeanWait P A ωr θ n

/-- The recursive stock wait is exactly the sum of the one-shot expectations
at remaining stocks `1, …, n`. -/
theorem sequentialBitMeanWait_eq_sum (P : Par) (A ωr θ : ℝ) (n : ℕ) :
    sequentialBitMeanWait P A ωr θ n =
      ∑ k ∈ Finset.range n, independentBitSoftMeanWait P A ωr θ (↑(k + 1) : ℝ) := by
  induction n with
  | zero => simp [sequentialBitMeanWait]
  | succ n ih =>
      rw [sequentialBitMeanWait, ih, Finset.sum_range_succ]
      ring

/-- The one-shot strict bounds add over the finite stock. -/
theorem sequentialBitMeanWait_bounds {P : Par} (hP : P.Ok)
    {A ωr θ : ℝ} (hA : 0 < A) (hωr : 0 < ωr) (hθ : 0 < θ) (n : ℕ) :
    sequentialBitReleaseTimeSum A ωr θ n / 2 ≤ sequentialBitMeanWait P A ωr θ n ∧
      sequentialBitMeanWait P A ωr θ n ≤ sequentialBitReleaseTimeSum A ωr θ n := by
  induction n with
  | zero => simp [sequentialBitMeanWait, sequentialBitReleaseTimeSum]
  | succ n ih =>
      have hone := independentBitSoftMeanWait_strict_bounds hP hA hωr hθ
        (b := (↑(n + 1) : ℝ)) (by positivity)
      rw [sequentialBitMeanWait, sequentialBitReleaseTimeSum]
      constructor <;> linarith [ih.1, ih.2, hone.1, hone.2]

/-- For a nonempty stock the summed bounds are strict. -/
theorem sequentialBitMeanWait_strict_bounds {P : Par} (hP : P.Ok)
    {A ωr θ : ℝ} (hA : 0 < A) (hωr : 0 < ωr) (hθ : 0 < θ)
    {n : ℕ} (hn : 0 < n) :
    sequentialBitReleaseTimeSum A ωr θ n / 2 < sequentialBitMeanWait P A ωr θ n ∧
      sequentialBitMeanWait P A ωr θ n < sequentialBitReleaseTimeSum A ωr θ n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  have hone := independentBitSoftMeanWait_strict_bounds hP hA hωr hθ
    (b := (↑(m + 1) : ℝ)) (by positivity)
  have htail := sequentialBitMeanWait_bounds hP hA hωr hθ m
  rw [sequentialBitMeanWait, sequentialBitReleaseTimeSum]
  constructor <;> linarith [htail.1, htail.2, hone.1, hone.2]

/-- **Exact release-time sum.**  If `B` is the constant term and `s` the
slope, the sum at stocks `1, …, n` is `n*B + s*n*(n+1)/2`. -/
theorem sequentialBitReleaseTimeSum_eq (A ωr θ : ℝ) (n : ℕ) :
    sequentialBitReleaseTimeSum A ωr θ n =
      (n : ℝ) * independentBitReleaseBase A ωr θ +
        independentBitReleaseSlope A ωr θ * ((n : ℝ) * ((n : ℝ) + 1) / 2) := by
  induction n with
  | zero => simp [sequentialBitReleaseTimeSum]
  | succ n ih =>
      rw [sequentialBitReleaseTimeSum, ih, independentBitReleaseTime_eq_base_add_slope]
      push_cast
      ring

/-- **Quadratic order for total stock-depletion wait.**  For every nonempty
finite stock, the total mean wait is between explicit positive constant
multiples of `n²`; the constants are the release-time slope and base. -/
theorem sequentialBitMeanWait_quadratic_bounds {P : Par} (hP : P.Ok)
    {A ωr θ : ℝ} (hA : 0 < A) (hωr : 0 < ωr) (hθ : 0 < θ)
    {n : ℕ} (hn : 0 < n) :
    independentBitReleaseSlope A ωr θ / 4 * (n : ℝ) ^ 2 <
        sequentialBitMeanWait P A ωr θ n ∧
      sequentialBitMeanWait P A ωr θ n <
        (independentBitReleaseBase A ωr θ + independentBitReleaseSlope A ωr θ) *
          (n : ℝ) ^ 2 := by
  have hstrict := sequentialBitMeanWait_strict_bounds hP hA hωr hθ hn
  rw [sequentialBitReleaseTimeSum_eq] at hstrict
  have hB := independentBitReleaseBase_pos hA hωr hθ
  have hs := independentBitReleaseSlope_pos hA hωr hθ
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hsquare : (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
  have hquad : (n : ℝ) * ((n : ℝ) + 1) / 2 ≤ (n : ℝ) ^ 2 := by nlinarith
  have hBmul : 0 < (n : ℝ) * independentBitReleaseBase A ωr θ := mul_pos hnR hB
  have hsmul : 0 < independentBitReleaseSlope A ωr θ * (n : ℝ) := mul_pos hs hnR
  constructor
  · nlinarith [hstrict.1, hBmul, hsmul]
  · have hleB : (n : ℝ) * independentBitReleaseBase A ωr θ ≤
        (n : ℝ) ^ 2 * independentBitReleaseBase A ωr θ :=
      mul_le_mul_of_nonneg_right hsquare hB.le
    have hles : independentBitReleaseSlope A ωr θ *
        ((n : ℝ) * ((n : ℝ) + 1) / 2) ≤
        independentBitReleaseSlope A ωr θ * (n : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_left hquad hs.le
    nlinarith [hstrict.2, hleB, hles]

end SafeAgents.TwoRates.RoughIndependentBitRepeatedWait

namespace SafeAgents.TwoRates.RoughIndependentBitRepeatedWait

open SafeAgents.Constrained
open SafeAgents.TwoRates.RoughIndependentBitSoftWait

/-- A positive quadratic lower bound on every nonempty natural index rules
out a uniform upper bound. -/
theorem not_exists_bound_of_quadratic_lt {f : ℕ → ℝ} {c : ℝ} (hc : 0 < c)
    (h : ∀ n : ℕ, 0 < n → c * (n : ℝ) ^ 2 < f n) :
    ¬ ∃ B : ℝ, ∀ n : ℕ, f n ≤ B := by
  rintro ⟨B, hB⟩
  obtain ⟨n, hn⟩ := exists_nat_gt (B / c)
  let N := n + 1
  have hN : 0 < N := Nat.succ_pos _
  have hnR : B / c < (N : ℝ) := by
    have hn' : B / c < (n : ℝ) := hn
    have hcast : (n : ℝ) < (N : ℝ) := by
      exact_mod_cast (Nat.lt_succ_self n)
    linarith
  have hBc : B < c * (N : ℝ) := by
    have h := (div_lt_iff₀ hc).mp hnR
    nlinarith
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hNsquare : (N : ℝ) ≤ (N : ℝ) ^ 2 := by nlinarith
  have hcmul : c * (N : ℝ) ≤ c * (N : ℝ) ^ 2 :=
    mul_le_mul_of_nonneg_left hNsquare hc.le
  have hlt := h N hN
  have hle := hB N
  linarith

/-- **No uniform bound for finite-stock depletion wait.**  This follows from
the explicit quadratic lower bound, rather than from a numerical choice of
stock size. -/
theorem sequentialBitMeanWait_unbounded {P : Par} (hP : P.Ok)
    {A ωr θ : ℝ} (hA : 0 < A) (hωr : 0 < ωr) (hθ : 0 < θ) :
    ¬ ∃ B : ℝ, ∀ n : ℕ, sequentialBitMeanWait P A ωr θ n ≤ B := by
  apply not_exists_bound_of_quadratic_lt
    (f := sequentialBitMeanWait P A ωr θ)
    (c := independentBitReleaseSlope A ωr θ / 4)
    (div_pos (independentBitReleaseSlope_pos hA hωr hθ) (by norm_num))
  intro n hn
  exact (sequentialBitMeanWait_quadratic_bounds hP hA hωr hθ hn).1

end SafeAgents.TwoRates.RoughIndependentBitRepeatedWait
