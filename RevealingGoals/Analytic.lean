import RevealingGoals.Channel

/-!
# Real-analysis facts: the Fano function, the monotone floor, binary relative entropy,
and the numbers of the worked instances

Covers Lemma 1 (monotone floor) and the closed form (Equation fano-closed-form), the
expansion and limit cases of `d` in Section 6, the optimal-weight substitution of the
decoder route, the threshold of Proposition 2 and the table entries of Section 5.
-/

open Finset
open scoped Classical

set_option linter.unusedSectionVars false

noncomputable section

namespace RevealingGoals

/-! ### Small helpers about `log2` -/

theorem Analytic.log2_eq_log_div (x : ℝ) : log2 x = Real.log x / Real.log 2 := rfl

-- Helper lemmas live in `RevealingGoals.Analytic` so that their names cannot clash with
-- helpers of other files (e.g. `InfoKL.lean` has its own `RevealingGoals.mul_log2_div`).
open Analytic

theorem Analytic.log2_two : log2 2 = 1 := Real.logb_self_eq_one one_lt_two

/-! `rw` does not see through the abbreviation `log2`, so the `Real.logb` rewriting lemmas
are restated for it. -/

theorem Analytic.log2_mul {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) : log2 (x * y) = log2 x + log2 y :=
  Real.logb_mul hx hy

theorem Analytic.log2_div {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) : log2 (x / y) = log2 x - log2 y :=
  Real.logb_div hx hy

theorem Analytic.log2_pow (x : ℝ) (k : ℕ) : log2 (x ^ k) = k * log2 x := Real.logb_pow 2 x k

theorem Analytic.log2_inv (x : ℝ) : log2 x⁻¹ = -log2 x := Real.logb_inv 2 x

theorem Analytic.log2_one : log2 1 = 0 := Real.logb_one

theorem Analytic.log2_rpow (x : ℝ) : log2 ((2 : ℝ) ^ x) = x := Real.logb_rpow two_pos (by norm_num)

/-- `x log₂ (x / y) = x log₂ x - x log₂ y` for `y ≠ 0`, every `x` (the `x = 0` case is `0 = 0`). -/
theorem Analytic.mul_log2_div (x : ℝ) {y : ℝ} (hy : y ≠ 0) :
    x * log2 (x / y) = x * log2 x - x * log2 y := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · rw [log2_div hx hy]; ring

/-- One term of Gibbs' inequality, in nats: `p - q ≤ p log (p / q)` for `p ≥ 0`, `q > 0`. -/
theorem Analytic.sub_le_mul_log_div {p q : ℝ} (hp : 0 ≤ p) (hq : 0 < q) :
    p - q ≤ p * Real.log (p / q) := by
  rcases hp.eq_or_lt with rfl | hp
  · simp; linarith
  · have h := Real.log_le_sub_one_of_pos (div_pos hq hp)
    have e : Real.log (p / q) = -Real.log (q / p) := by
      rw [← Real.log_inv, inv_div]
    rw [e]
    have : p * (q / p - 1) = q - p := by field_simp
    nlinarith

/-- `log₂ (2^a) = a` for natural `a`. -/
theorem Analytic.log2_two_pow (a : ℕ) : log2 ((2 : ℝ) ^ a) = a := by
  rw [log2_pow, log2_two, mul_one]

/-- Upper bound on `log₂ x` from an integer power comparison `x^b < 2^a`. -/
theorem Analytic.log2_lt_of_pow_lt {x : ℝ} (hx : 0 < x) {a b : ℕ} (hb : 0 < b)
    (h : x ^ b < (2 : ℝ) ^ a) : log2 x < (a : ℝ) / b := by
  have h1 : log2 (x ^ b) < log2 ((2 : ℝ) ^ a) := Real.logb_lt_logb one_lt_two (by positivity) h
  rw [log2_pow, log2_two_pow] at h1
  rw [lt_div_iff₀ (by exact_mod_cast hb)]
  linarith

/-- Lower bound on `log₂ x` from an integer power comparison `2^a < x^b`. -/
theorem Analytic.lt_log2_of_lt_pow {x : ℝ} {a b : ℕ} (hb : 0 < b)
    (h : (2 : ℝ) ^ a < x ^ b) : (a : ℝ) / b < log2 x := by
  have h1 : log2 ((2 : ℝ) ^ a) < log2 (x ^ b) := Real.logb_lt_logb one_lt_two (by positivity) h
  rw [log2_two_pow, log2_pow] at h1
  rw [div_lt_iff₀ (by exact_mod_cast hb)]
  linarith

/-- `2^(i - log₂ N) = 2^i / N` for `N > 0`. -/
theorem Analytic.two_rpow_sub_log2 {N : ℝ} (hN : 0 < N) (i : ℝ) :
    (2 : ℝ) ^ (i - log2 N) = (2 : ℝ) ^ i / N := by
  rw [Real.rpow_sub two_pos, Real.rpow_logb two_pos (by norm_num) hN]

/-! ### The Fano function `f(x) = h₂(x) + x log₂(N-1)` -/

theorem h2_eq_binEntropy (x : ℝ) : h2 x = Real.binEntropy x / Real.log 2 := by
  unfold h2 Real.binEntropy
  simp only [log2, Real.logb, Real.log_inv]
  ring

theorem fanoF_eq_qaryEntropy (N : ℕ) (x : ℝ) :
    fanoF N x = Real.qaryEntropy N x / Real.log 2 := by
  unfold fanoF Real.qaryEntropy
  rw [h2_eq_binEntropy]
  push_cast
  simp only [log2, Real.logb]
  ring

theorem fanoF_zero (N : ℝ) : fanoF N 0 = 0 := by
  simp [fanoF, h2]

/-- `f` is strictly increasing up to the random-guessing rate `(N-1)/N`. -/
theorem fanoF_strictMonoOn {N : ℕ} (hN : 2 ≤ N) :
    StrictMonoOn (fanoF N) (Set.Icc 0 (((N : ℝ) - 1) / N)) := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hset : ((N : ℝ) - 1) / N = 1 - 1 / N := by field_simp
  rw [hset]
  intro a ha b hb hab
  rw [fanoF_eq_qaryEntropy, fanoF_eq_qaryEntropy]
  exact div_lt_div_of_pos_right (Real.qaryEntropy_strictMonoOn hN ha hb hab)
    (Real.log_pos one_lt_two)

/-- `f` is strictly decreasing from the random-guessing rate `(N-1)/N` to `1`. -/
theorem Analytic.fanoF_strictAntiOn {N : ℕ} (hN : 2 ≤ N) :
    StrictAntiOn (fanoF N) (Set.Icc (((N : ℝ) - 1) / N) 1) := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hset : ((N : ℝ) - 1) / N = 1 - 1 / N := by field_simp
  rw [hset]
  intro a ha b hb hab
  rw [fanoF_eq_qaryEntropy, fanoF_eq_qaryEntropy]
  exact div_lt_div_of_pos_right (Real.qaryEntropy_strictAntiOn hN ha hb hab)
    (Real.log_pos one_lt_two)

theorem Analytic.fanoF_continuous (N : ℕ) : Continuous (fanoF N) := by
  have : fanoF N = fun x => Real.qaryEntropy N x / Real.log 2 :=
    funext (fanoF_eq_qaryEntropy N)
  rw [this]
  fun_prop

/-- At the random-guessing rate, `f` equals `log₂ N`. -/
theorem fanoF_peak {N : ℕ} (hN : 1 ≤ N) : fanoF N (((N : ℝ) - 1) / N) = log2 N := by
  rcases Nat.eq_or_lt_of_le hN with h | h
  · subst h; simp [fanoF, h2]
  · have hN2 : (1 : ℝ) < N := by exact_mod_cast h
    have hNpos : (0 : ℝ) < N := by linarith
    have h1 : 1 - ((N : ℝ) - 1) / N = 1 / N := by field_simp; ring
    unfold fanoF h2
    rw [h1, log2_div (by linarith) (by linarith), log2_div one_ne_zero (by linarith),
      log2_one]
    field_simp
    ring

/-- `f ≤ log₂ N` on the unit interval. -/
theorem fanoF_le_log {N : ℕ} (hN : 2 ≤ N) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    fanoF N x ≤ log2 N := by
  have hNpos : (0 : ℝ) < N := by have : (2 : ℝ) ≤ N := by exact_mod_cast hN
                                 linarith
  rw [← fanoF_peak (by omega : 1 ≤ N)]
  have hc0 : 0 ≤ ((N : ℝ) - 1) / N := by
    apply div_nonneg _ hNpos.le
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have hc1 : ((N : ℝ) - 1) / N ≤ 1 := by
    rw [div_le_one hNpos]; linarith
  rcases le_total x (((N : ℝ) - 1) / N) with h | h
  · exact (fanoF_strictMonoOn hN).monotoneOn ⟨hx0, h⟩ ⟨hc0, le_rfl⟩ h
  · exact (fanoF_strictAntiOn hN).antitoneOn ⟨le_rfl, hc1⟩ ⟨h, hx1⟩ h

set_option linter.unusedVariables false in
theorem fanoF_nonneg {N : ℕ} (hN : 1 ≤ N) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    0 ≤ fanoF N x := by
  rw [fanoF_eq_qaryEntropy]
  exact div_nonneg (Real.qaryEntropy_nonneg hx0 hx1) (Real.log_pos one_lt_two).le

/-! ### Lemma 1 (monotone floor) and the closed form -/

/-- On `0 ≤ i ≤ log₂ N` the error bound `1 - 2^(i - log₂ N)` lies in `[0, (N-1)/N]`. -/
theorem Analytic.pe_bounds {N : ℕ} (hN : 2 ≤ N) {i : ℝ} (hi0 : 0 ≤ i) (hi1 : i ≤ log2 N) :
    0 ≤ 1 - (2 : ℝ) ^ (i - log2 N) ∧ 1 - (2 : ℝ) ^ (i - log2 N) ≤ ((N : ℝ) - 1) / N := by
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < N := by linarith
  rw [two_rpow_sub_log2 hNpos]
  have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ i := Real.one_le_rpow (by norm_num) hi0
  have h2 : (2 : ℝ) ^ i ≤ N := by
    calc (2 : ℝ) ^ i ≤ (2 : ℝ) ^ (log2 N) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hi1
      _ = N := Real.rpow_logb two_pos (by norm_num) hNpos
  constructor
  · rw [sub_nonneg, div_le_one hNpos]; exact h2
  · rw [sub_div, div_self hNpos.ne']
    have : 1 / (N : ℝ) ≤ (2 : ℝ) ^ i / N := div_le_div_of_nonneg_right h1 hNpos.le
    linarith

/-- On `0 ≤ i ≤ log₂ N` the clamps are inactive. -/
theorem floorOfPower_eq {N : ℕ} (hN : 2 ≤ N) {i : ℝ} (hi0 : 0 ≤ i) (hi1 : i ≤ log2 N) :
    floorOfPower N i = log2 N - fanoF N (1 - (2 : ℝ) ^ (i - log2 N)) := by
  obtain ⟨h0, h1⟩ := pe_bounds hN hi0 hi1
  have hNpos : (0 : ℝ) < N := by have : (2 : ℝ) ≤ N := by exact_mod_cast hN
                                 linarith
  have hc1 : ((N : ℝ) - 1) / N ≤ 1 := by
    rw [div_le_one hNpos]; linarith
  unfold floorOfPower floorOfErr
  rw [min_eq_left h1]
  apply max_eq_right
  have := fanoF_le_log hN h0 (h1.trans hc1)
  linarith

/-- Lemma 1, first part: the floor is strictly increasing in individual power on
`0 ≤ I_h ≤ log₂ N` (individual power never exceeds `log₂ N`). -/
theorem floorOfPower_strictMonoOn {N : ℕ} (hN : 2 ≤ N) :
    StrictMonoOn (floorOfPower N) (Set.Icc 0 (log2 N)) := by
  intro a ha b hb hab
  rw [floorOfPower_eq hN ha.1 ha.2, floorOfPower_eq hN hb.1 hb.2]
  have hpa := pe_bounds hN ha.1 ha.2
  have hpb := pe_bounds hN hb.1 hb.2
  have hlt : 1 - (2 : ℝ) ^ (b - log2 N) < 1 - (2 : ℝ) ^ (a - log2 N) := by
    have : (2 : ℝ) ^ (a - log2 N) < (2 : ℝ) ^ (b - log2 N) :=
      Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
    linarith
  have := fanoF_strictMonoOn hN ⟨hpb.1, hpb.2⟩ ⟨hpa.1, hpa.2⟩ hlt
  linarith

theorem Analytic.log2_natCast_nonneg {N : ℕ} (hN : 1 ≤ N) : 0 ≤ log2 (N : ℝ) :=
  Real.logb_nonneg one_lt_two (by exact_mod_cast hN)

/-- Lemma 1, second part: at `I_h = log₂ N` the floor equals the ceiling `log₂ N`. -/
theorem floorOfPower_top {N : ℕ} (hN : 2 ≤ N) : floorOfPower N (log2 N) = log2 N := by
  rw [floorOfPower_eq hN (log2_natCast_nonneg (by omega)) le_rfl]
  simp [fanoF_zero]

/-- Lemma 1, second part as a limit: `B → log₂ N` as `I_h → log₂ N`. -/
theorem floorOfPower_tendsto {N : ℕ} (hN : 2 ≤ N) :
    Filter.Tendsto (floorOfPower N) (nhds (log2 N)) (nhds (log2 N)) := by
  have hc : Continuous (floorOfPower N) := by
    unfold floorOfPower floorOfErr
    refine continuous_const.max (continuous_const.sub ((fanoF_continuous N).comp ?_))
    refine Continuous.min ?_ continuous_const
    exact continuous_const.sub (continuous_const.rpow (continuous_id.sub continuous_const)
      (fun _ => Or.inl two_ne_zero))
  have := hc.tendsto (log2 N)
  rwa [floorOfPower_top hN] at this

/-- The closed form (Equation fano-closed-form). -/
theorem floorOfPower_closed_form {N : ℕ} (hN : 2 ≤ N) {i : ℝ} (hi0 : 0 ≤ i)
    (hi1 : i ≤ log2 N) :
    floorOfPower N i =
      (2 : ℝ) ^ i / N * i + (1 - (2 : ℝ) ^ i / N) * log2 ((N - (2 : ℝ) ^ i) / (N - 1)) := by
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < N := by linarith
  have hpb := pe_bounds hN hi0 hi1
  rw [floorOfPower_eq hN hi0 hi1, two_rpow_sub_log2 hNpos]
  rw [two_rpow_sub_log2 hNpos] at hpb
  have hcpos : 0 < (2 : ℝ) ^ i / N := div_pos (Real.rpow_pos_of_pos two_pos i) hNpos
  have hlogc : log2 ((2 : ℝ) ^ i / N) = i - log2 N := by
    rw [log2_div (Real.rpow_pos_of_pos two_pos i).ne' hNpos.ne',
      log2_rpow]
  have hc1 : (2 : ℝ) ^ i / N ≤ 1 := by linarith [hpb.1]
  unfold fanoF h2
  rw [sub_sub_cancel, hlogc]
  rcases hc1.eq_or_lt with h | h
  · rw [h]; simp
  · have e : ((N : ℝ) - (2 : ℝ) ^ i) / (N - 1) = N * (1 - (2 : ℝ) ^ i / N) / (N - 1) := by
      congr 1; field_simp
    rw [e, log2_div (by positivity) (by linarith),
      log2_mul hNpos.ne' (by linarith)]
    ring

/-- The floor is never negative. -/
theorem floorOfErr_nonneg (N pe : ℝ) : 0 ≤ floorOfErr N pe := by
  exact le_max_left _ _

/-- When the error bound is at or above the random-guessing rate the floor is zero. -/
theorem floorOfErr_eq_zero {N : ℕ} (hN : 1 ≤ N) {pe : ℝ} (h : ((N : ℝ) - 1) / N ≤ pe) :
    floorOfErr N pe = 0 := by
  unfold floorOfErr
  rw [min_eq_right h, fanoF_peak hN, sub_self, max_self]

/-! ### Binary relative entropy `d(p ‖ q)` (Section 6) -/

set_option linter.unusedVariables false in
theorem dbin_self {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : dbin p p = 0 := by
  have key : ∀ x : ℝ, log2 (x / x) = 0 := by
    intro x
    rcases eq_or_ne x 0 with rfl | hx
    · simp
    · simp [div_self hx]
  unfold dbin
  rw [key, key]
  ring

/-- `dbin` in nats, divided by `log 2`. -/
theorem Analytic.dbin_eq_log (p q : ℝ) :
    dbin p q = (p * Real.log (p / q) + (1 - p) * Real.log ((1 - p) / (1 - q))) / Real.log 2 := by
  unfold dbin
  simp only [log2, Real.logb]
  ring

theorem dbin_nonneg {p q : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 < q) (hq1 : q < 1) :
    0 ≤ dbin p q := by
  have h1 := sub_le_mul_log_div hp0 hq0
  have h2 := sub_le_mul_log_div (sub_nonneg.mpr hp1) (sub_pos.mpr hq1)
  rw [dbin_eq_log]
  apply div_nonneg _ (Real.log_pos one_lt_two).le
  linarith

set_option linter.unusedVariables false in
/-- Expansion of `d` (Equation vim-expanded). -/
theorem dbin_expand {N K p : ℝ} (hK0 : 0 < K) (hKN : K < N) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    dbin p (K / N) = log2 N - h2 p - p * log2 K - (1 - p) * log2 (N - K) := by
  have hN : 0 < N := by linarith
  have hNK : 0 < N - K := by linarith
  have h1q : 1 - K / N = (N - K) / N := by field_simp
  unfold dbin h2
  rw [h1q, mul_log2_div p (div_pos hK0 hN).ne', mul_log2_div (1 - p) (div_pos hNK hN).ne',
    log2_div hK0.ne' hN.ne', log2_div hNK.ne' hN.ne']
  ring

set_option linter.unusedVariables false in
/-- Limit case: satisfying only the pursued goal gives the ceiling. -/
theorem dbin_one_inv {N : ℝ} (hN : 1 < N) : dbin 1 (1 / N) = log2 N := by
  unfold dbin
  simp

/-- Limit case: avoiding the pursued goal while satisfying `K̄` others. -/
theorem dbin_zero_left {N K : ℝ} (hK0 : 0 < K) (hKN : K < N) :
    dbin 0 (K / N) = log2 (N / (N - K)) ∧ 0 < log2 (N / (N - K)) := by
  have hN : 0 < N := by linarith
  have hNK : 0 < N - K := by linarith
  have h1q : 1 - K / N = (N - K) / N := by field_simp
  constructor
  · unfold dbin
    rw [h1q]
    simp only [zero_mul, zero_add, sub_zero, one_mul, one_div_div]
  · apply Real.logb_pos one_lt_two
    rw [one_lt_div hNK]
    linarith

/-- `d(· ‖ q)` is increasing on `[q, 1]`: replacing efficacy by a smaller value that is
still at least the chance rate is conservative. -/
theorem dbin_mono_left {q p p' : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hqp : q ≤ p) (hpp' : p ≤ p')
    (hp' : p' ≤ 1) : dbin p q ≤ dbin p' q := by
  have hp1 : p ≤ 1 := hpp'.trans hp'
  rcases hp1.eq_or_lt with rfl | hp1
  · have : p' = 1 := le_antisymm hp' hpp'
    rw [this]
  have hp0 : 0 < p := lt_of_lt_of_le hq0 hqp
  have h1q : (1 : ℝ) - q ≠ 0 := (sub_pos.mpr hq1).ne'
  have h1p : (1 : ℝ) - p ≠ 0 := (sub_pos.mpr hp1).ne'
  have key : dbin p' q - dbin p q =
      dbin p' p + (p' - p) * (log2 p - log2 q - log2 (1 - p) + log2 (1 - q)) := by
    unfold dbin
    simp only [mul_log2_div _ hq0.ne', mul_log2_div _ h1q, mul_log2_div _ hp0.ne',
      mul_log2_div _ h1p]
    ring
  have hL : 0 ≤ log2 p - log2 q - log2 (1 - p) + log2 (1 - q) := by
    have h : log2 (q * (1 - p)) ≤ log2 (p * (1 - q)) :=
      Real.logb_le_logb_of_le one_lt_two (mul_pos hq0 (sub_pos.mpr hp1)) (by nlinarith)
    rw [log2_mul hq0.ne' h1p, log2_mul hp0.ne' h1q] at h
    linarith
  have hd := dbin_nonneg (p := p') (q := p) (by linarith) hp' hp0 hp1
  nlinarith [mul_nonneg (sub_nonneg.mpr hpp') hL]

/-! ### The decoder route: the optimal log-odds weight (Remark 2)

With `e^W = w`, the bound after the Jensen step is
`log₂ N + P̄ log₂ w - log₂ (N + (w - 1) K̄)`. -/

/-- The bound after the Jensen step, as a function of `w = e^W > 0`. -/
def decoderBound (N K p w : ℝ) : ℝ := log2 N + p * log2 w - log2 (N + (w - 1) * K)

/-- The optimal weight `e^{W*} = P̄ (N - K̄) / (K̄ (1 - P̄))`. -/
def wStar (N K p : ℝ) : ℝ := p * (N - K) / (K * (1 - p))

/-- Substituting the optimal weight returns the expanded form of the satisfaction floor. -/
theorem decoderBound_wStar {N K p : ℝ} (hK0 : 0 < K) (hKN : K < N) (hp0 : 0 < p)
    (hp1 : p < 1) :
    decoderBound N K p (wStar N K p) = dbin p (K / N) := by
  have hN : 0 < N := by linarith
  have hNK : 0 < N - K := by linarith
  have h1p : 0 < 1 - p := by linarith
  rw [dbin_expand hK0 hKN hp0.le hp1.le]
  unfold decoderBound wStar h2
  have e : N + (p * (N - K) / (K * (1 - p)) - 1) * K = (N - K) / (1 - p) := by
    field_simp; ring
  rw [e, log2_div hNK.ne' h1p.ne',
    log2_div (mul_pos hp0 hNK).ne' (mul_pos hK0 h1p).ne',
    log2_mul hp0.ne' hNK.ne', log2_mul hK0.ne' h1p.ne']
  ring

/-- No weight does better: `w*` maximises the bound over `w > 0`. -/
theorem decoderBound_le {N K p w : ℝ} (hK0 : 0 < K) (hKN : K < N) (hp0 : 0 < p)
    (hp1 : p < 1) (hw : 0 < w) :
    decoderBound N K p w ≤ dbin p (K / N) := by
  have hN : 0 < N := by linarith
  have hq0 : 0 < K / N := div_pos hK0 hN
  have hq1 : K / N < 1 := (div_lt_one hN).mpr hKN
  set q := K / N with hq
  have h1q : 0 < 1 - q := by linarith
  have hwq : 0 < w * q := mul_pos hw hq0
  set D := 1 - q + w * q with hD
  have hDpos : 0 < D := by linarith
  have hq'0 : 0 < w * q / D := div_pos hwq hDpos
  have hq'1 : w * q / D < 1 := (div_lt_one hDpos).mpr (by linarith)
  have hd := dbin_nonneg hp0.le hp1.le hq'0 hq'1
  have e1 : N + (w - 1) * K = N * D := by
    rw [hD, hq]; field_simp; ring
  have e2 : 1 - w * q / D = (1 - q) / D := by
    field_simp; ring
  have key : dbin p q - decoderBound N K p w = dbin p (w * q / D) := by
    unfold dbin decoderBound
    rw [e1, e2]
    simp only [mul_log2_div _ hq0.ne', mul_log2_div _ h1q.ne',
      mul_log2_div _ hq'0.ne', mul_log2_div _ (div_pos h1q hDpos).ne']
    rw [log2_mul hN.ne' hDpos.ne', log2_div hwq.ne' hDpos.ne',
      log2_mul hw.ne' hq0.ne', log2_div h1q.ne' hDpos.ne']
    ring
  linarith

set_option linter.unusedVariables false in
/-- `e^{W*} = 1` at the chance rate, and `W* > 0` iff `P̄ > K̄/N`. -/
theorem wStar_eq_one_iff {N K p : ℝ} (hK0 : 0 < K) (hKN : K < N) (hp0 : 0 < p) (hp1 : p < 1) :
    (wStar N K p = 1 ↔ p = K / N) ∧ (1 < wStar N K p ↔ K / N < p) := by
  have hN : 0 < N := by linarith
  have hden : 0 < K * (1 - p) := mul_pos hK0 (by linarith)
  unfold wStar
  constructor
  · rw [div_eq_one_iff_eq hden.ne', eq_div_iff hN.ne']
    constructor <;> intro h <;> linarith
  · rw [one_lt_div hden, div_lt_iff₀ hN]
    constructor <;> intro h <;> linarith

/-! ### Proposition 2: the threshold, and Table 1 -/

/-- Bernoulli's inequality in `ℕ`. -/
theorem Analytic.nat_bernoulli (a T : ℕ) : 1 + T * a ≤ (1 + a) ^ T := by
  induction T with
  | zero => simp
  | succ n ih =>
    calc 1 + (n + 1) * a ≤ (1 + n * a) * (1 + a) := by nlinarith [Nat.zero_le (n * a * a)]
      _ ≤ (1 + a) ^ n * (1 + a) := Nat.mul_le_mul_right _ ih
      _ = (1 + a) ^ (n + 1) := (pow_succ _ _).symm

/-- Threshold of Proposition 2: for `m ≥ N + 1` and `T ≥ 1`, `(m+1)^T > N T + 1`. -/
theorem capacity_threshold_pow {N m T : ℕ} (hm : N + 1 ≤ m) (hT : 1 ≤ T) :
    N * T + 1 < (m + 1) ^ T := by
  have h1 := nat_bernoulli (N + 1) T
  have h2 : (1 + (N + 1)) ^ T ≤ (m + 1) ^ T := Nat.pow_le_pow_left (by omega) T
  have h3 : N * T + 1 < 1 + T * (N + 1) := by nlinarith
  omega

/-- The same threshold in bits: `T log₂(m+1) > log₂(N T + 1)`. -/
theorem capacity_threshold {N m T : ℕ} (hm : N + 1 ≤ m) (hT : 1 ≤ T) :
    log2 ((N : ℝ) * T + 1) < T * log2 ((m : ℝ) + 1) := by
  have h := capacity_threshold_pow hm hT
  have h' : ((N : ℝ) * T + 1) < ((m : ℝ) + 1) ^ T := by exact_mod_cast h
  rw [← log2_pow]
  exact Real.logb_lt_logb one_lt_two (by positivity) h'

/-- Table 1 (`N = 4`, `m = 7`, `T = 3`): `3 log₂ 8 = 9`, `log₂ 13 ≈ 3.70`, gap `≈ 5.30`. -/
theorem table1_values :
    3 * log2 8 = 9 ∧ |log2 13 - 3.70| < 0.005 ∧ |(3 * log2 8 - log2 13) - 5.30| < 0.005 ∧
      log2 4 = 2 := by
  have h8 : log2 8 = 3 := by
    have := log2_two_pow 3
    norm_num at this
    exact this
  have h4 : log2 4 = 2 := by
    have := log2_two_pow 2
    norm_num at this
    exact this
  have hlo : (37 : ℝ) / 10 < log2 13 := by
    have := lt_log2_of_lt_pow (x := 13) (a := 37) (b := 10) (by norm_num) (by norm_num)
    norm_num at this ⊢
    exact this
  have hhi : log2 13 < (100 : ℝ) / 27 := by
    have := log2_lt_of_pow_lt (x := 13) (a := 100) (b := 27) (by norm_num) (by norm_num)
      (by norm_num)
    norm_num at this ⊢
    exact this
  refine ⟨by rw [h8]; norm_num, ?_, ?_, h4⟩
  · rw [abs_lt]; constructor <;> linarith
  · rw [h8, abs_lt]; constructor <;> linarith

/-! ### Table 2: the floor at `N = 2`, capabilities `(0.9, 0.9)`, `ζ = 1` -/

/-- With `N = 2` and error bound `0.1` the floor is `1 - h₂(0.1) ≈ 0.531` bits. -/
theorem table2_floor :
    floorOfErr 2 0.1 = 1 - h2 0.1 ∧ |floorOfErr 2 0.1 - 0.531| < 0.0005 := by
  have L3lo : (84 : ℝ) / 53 < log2 3 := by
    have := lt_log2_of_lt_pow (x := 3) (a := 84) (b := 53) (by norm_num) (by norm_num)
    norm_num at this ⊢
    exact this
  -- exponents stay at most 256, the default `exponentiation.threshold` of the evaluator
  have L3hi : log2 3 < (233 : ℝ) / 147 := by
    have := log2_lt_of_pow_lt (x := 3) (a := 233) (b := 147) (by norm_num) (by norm_num)
      (by norm_num)
    norm_num at this ⊢
    exact this
  have L5lo : (202 : ℝ) / 87 < log2 5 := by
    have := lt_log2_of_lt_pow (x := 5) (a := 202) (b := 87) (by norm_num) (by norm_num)
    norm_num at this ⊢
    exact this
  have L5hi : log2 5 < (137 : ℝ) / 59 := by
    have := log2_lt_of_pow_lt (x := 5) (a := 137) (b := 59) (by norm_num) (by norm_num)
      (by norm_num)
    norm_num at this ⊢
    exact this
  have hA : log2 (0.1 : ℝ) = -(1 + log2 5) := by
    rw [show (0.1 : ℝ) = (2 * 5)⁻¹ by norm_num, log2_inv,
      log2_mul two_ne_zero (by norm_num), log2_two]
  have hB : log2 (1 - 0.1 : ℝ) = 2 * log2 3 - 1 - log2 5 := by
    rw [show (1 - 0.1 : ℝ) = 3 ^ 2 / (2 * 5) by norm_num,
      log2_div (by norm_num) (by norm_num), log2_pow,
      log2_mul two_ne_zero (by norm_num), log2_two]
    push_cast
    ring
  have hh : h2 0.1 = 1 + log2 5 - 1.8 * log2 3 := by
    unfold h2
    rw [hA, hB]
    norm_num
    ring
  have hf : floorOfErr 2 0.1 = 1 - h2 0.1 := by
    unfold floorOfErr fanoF
    have hm : min (0.1 : ℝ) ((2 - 1) / 2) = 0.1 := by norm_num
    rw [hm, log2_two, show (2 : ℝ) - 1 = 1 by norm_num, log2_one, mul_zero, add_zero]
    apply max_eq_right
    rw [hh]
    linarith
  refine ⟨hf, ?_⟩
  rw [hf, hh, abs_lt]
  constructor <;> linarith

end RevealingGoals
