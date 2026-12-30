import Trial.Power.Axioms.TwoRatesBanned

/-!
# The initial-ban regime for Theorem C in rounds

`notes/two-rates.md`, Section 6. A finite-horizon KKT certificate and an explicit candidate
whose first positive-use date is selected by a one-dimensional peak condition. This is the
fixed-stock least-loss problem used to test the metric, not a policy for the robot:

* `roundPeakH`, `roundBanRho`, `roundPeakD`, `roundBanCandV`: the convolution `H_s`, the first
  tail ratio `ρ_s`, the stock normalisation `D K s` and the candidate with ban length `s`
  (dormant through `s`, then the geometric tail).
* `roundBanCandV_plan`, `roundBanCandV_totalUse`: the candidate is a plan using the whole stock
  whenever `a * roundBanRho a g θ s ≤ 1`; by `roundBan_step_iff` this is the peak condition
  `H_(s+1) ≤ H_s`.
* `roundPeakH_eq_roundBanH`, `roundPeakH_succ_sub`: bridge to the notation of
  `TwoRatesBanned.lean`; the increment of `H` is `a^s roundBanD`.
* `roundMarginal_roundBanCandV_of_ban`: through the ban prefix (`t ≤ s < K`), the cumulative
  marginal value `roundMarginal` at `t` is `(a^s C)^(−θ−1)` times `roundBanH a g θ t`.
* `roundBracket_roundBanCandV_prefix`: hence the exchange brackets of the candidate are
  nonnegative on its ban prefix wherever `roundBanD a g θ t ≥ 0`.
-/

namespace SafeAgents

namespace TwoRates

open Finset Filter

/-- The discounted marginal weight of a count. -/
noncomputable def roundBanWeight (g θ : ℝ) (t : ℕ) (V : ℕ → ℝ) : ℝ :=
  g ^ t * V t ^ (-(θ + 1))

/-- The stacked marginal weights through date `t`. -/
noncomputable def roundBanStack (a g θ : ℝ) (t : ℕ) (V : ℕ → ℝ) : ℝ :=
  ∑ j ∈ Finset.range (t + 1), a ^ (t - j) * roundBanWeight g θ j V

/-- The boundary coefficient in the weighted summation-by-parts identity. -/
noncomputable def roundPeakBoundary (a g θ : ℝ) (K : ℕ) (V : ℕ → ℝ) : ℝ :=
  ∑ t ∈ Finset.range K, roundBanWeight g θ t V * a ^ (K - t)

/-- The factor governing marginal weights during an initial ban. -/
noncomputable def roundPeakB (a g θ : ℝ) : ℝ := g * a ^ (θ + 1)

/-- The convolution sequence whose peak selects the initial ban length. -/
noncomputable def roundPeakH (a b : ℝ) (s : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (s + 1), a ^ (s - j) * b ^ j

theorem roundBanStack_succ {a g θ : ℝ} (t : ℕ) (V : ℕ → ℝ) :
    roundBanStack a g θ (t + 1) V =
      a * roundBanStack a g θ t V + roundBanWeight g θ (t + 1) V := by
  unfold roundBanStack
  rw [Finset.sum_range_succ]
  rw [Finset.mul_sum]
  congr 1
  · apply Finset.sum_congr rfl
    intro j hj
    have hjt : j < t + 1 := Finset.mem_range.mp hj
    rw [show t + 1 - j = (t - j) + 1 by omega, pow_succ]
    ring
  · simp [roundBanWeight]

theorem roundBanStack_eq_boundary_add_weight {a g θ : ℝ} (K : ℕ) (V : ℕ → ℝ) :
    roundBanStack a g θ K V =
      roundPeakBoundary a g θ K V + roundBanWeight g θ K V := by
  unfold roundBanStack roundPeakBoundary
  rw [Finset.sum_range_succ]
  congr 1
  · apply Finset.sum_congr rfl
    intro j hj
    ring
  · simp

theorem roundPeakBoundary_succ {a g θ : ℝ} (K : ℕ) (V : ℕ → ℝ) :
    roundPeakBoundary a g θ (K + 1) V = a * roundBanStack a g θ K V := by
  rw [roundBanStack_eq_boundary_add_weight, mul_add]
  unfold roundPeakBoundary
  rw [Finset.sum_range_succ, Finset.mul_sum]
  congr 1
  · apply Finset.sum_congr rfl
    intro j hj
    have hjK : j < K := Finset.mem_range.mp hj
    rw [show K + 1 - j = (K - j) + 1 by omega, pow_succ]
    ring
  · simp
    ring

/-- Weighted summation by parts.  The boundary term vanishes when both plans
have terminal count zero. -/
theorem roundBan_weighted_sub {a g θ : ℝ} (K : ℕ) (V W : ℕ → ℝ) :
    (∑ t ∈ Finset.range K, roundBanWeight g θ t V * (V t - W t)) =
      (∑ t ∈ Finset.range K, roundBanStack a g θ t V *
        ((V t - a * V (t + 1)) - (W t - a * W (t + 1)))) +
      roundPeakBoundary a g θ K V * (V K - W K) := by
  induction K with
  | zero => simp [roundPeakBoundary]
  | succ K ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, ih]
      rw [roundPeakBoundary_succ]
      have hS := roundBanStack_eq_boundary_add_weight (a := a) (g := g) (θ := θ) K V
      rw [hS]
      ring

/-- The tangent lower bound for the loss, with the marginal weights factored out. -/
theorem roundBan_tangent {K : ℕ} {g θ : ℝ} {V W : ℕ → ℝ}
    (hθ : 0 < θ) (hg0 : 0 < g)
    (hVpos : ∀ t < K, 0 < V t) (hWpos : ∀ t < K, 0 < W t) :
    θ * (∑ t ∈ Finset.range K, roundBanWeight g θ t V * (V t - W t)) ≤
      roundLoss g θ K W - roundLoss g θ K V := by
  have hstep : ∀ t < K,
      θ * (roundBanWeight g θ t V * (V t - W t)) ≤
        g ^ t * (W t ^ (-θ) - V t ^ (-θ)) := by
    intro t ht
    have h := rpow_neg_tangent (θ := θ) hθ (hVpos t ht) (hWpos t ht)
    have h' : θ * (V t ^ (-(θ + 1)) * (V t - W t)) =
        -(θ * V t ^ (-(θ + 1)) * (W t - V t)) := by ring
    have hmul := mul_le_mul_of_nonneg_left h (pow_nonneg hg0.le t)
    unfold roundBanWeight
    calc
      θ * (g ^ t * V t ^ (-(θ + 1)) * (V t - W t)) =
          g ^ t * (θ * (V t ^ (-(θ + 1)) * (V t - W t))) := by ring
      _ ≤ g ^ t * (W t ^ (-θ) - V t ^ (-θ)) := by
        rw [h']
        simpa [mul_assoc] using hmul
  have hsum := Finset.sum_le_sum (fun t ht => hstep t (Finset.mem_range.mp ht))
  have hdiff : roundLoss g θ K W - roundLoss g θ K V =
      ∑ t ∈ Finset.range K, g ^ t * (W t ^ (-θ) - V t ^ (-θ)) := by
    unfold roundLoss
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro t ht
    ring
  calc
    θ * (∑ t ∈ Finset.range K, roundBanWeight g θ t V * (V t - W t)) =
        ∑ t ∈ Finset.range K, θ * (roundBanWeight g θ t V * (V t - W t)) := by
      rw [Finset.mul_sum]
    _ ≤ ∑ t ∈ Finset.range K, g ^ t * (W t ^ (-θ) - V t ^ (-θ)) := hsum
    _ = roundLoss g θ K W - roundLoss g θ K V := hdiff.symm

/-- A stacked-weight complementary-slackness certificate that `V` has least loss among plans. -/
theorem roundBan_leastLoss_of_stack {K : ℕ} {a R g θ : ℝ} {V : ℕ → ℝ}
    (hV : RoundPlan K a R V) (hθ : 0 < θ) (_ha0 : 0 < a) (hg0 : 0 < g)
    {c : ℝ} (hc : 0 ≤ c)
    (hSle : ∀ t < K, roundBanStack a g θ t V ≤ c)
    (hSeq : ∀ t < K, 0 < V t - a * V (t + 1) → roundBanStack a g θ t V = c)
    (huse : roundTotalUse a K V = R) :
    ∀ W : ℕ → ℝ, RoundPlan K a R W → roundLoss g θ K V ≤ roundLoss g θ K W := by
  intro W hW
  have hVn : ∀ t < K, 0 ≤ V t - a * V (t + 1) := by
    intro t ht
    have h := hV.2.2.1 t ht
    linarith
  have hWn : ∀ t < K, 0 ≤ W t - a * W (t + 1) := by
    intro t ht
    have h := hW.2.2.1 t ht
    linarith
  have hterm : ∀ t < K,
      c * ((V t - a * V (t + 1)) - (W t - a * W (t + 1))) ≤
        roundBanStack a g θ t V *
          ((V t - a * V (t + 1)) - (W t - a * W (t + 1))) := by
    intro t ht
    by_cases hp : 0 < V t - a * V (t + 1)
    · rw [hSeq t ht hp]
    · have hz : V t - a * V (t + 1) = 0 :=
        le_antisymm (le_of_not_gt hp) (hVn t ht)
      rw [hz]
      have hnonpos : 0 - (W t - a * W (t + 1)) ≤ 0 := by
        have := hWn t ht
        linarith
      exact mul_le_mul_of_nonpos_right (hSle t ht) hnonpos
  have hsum := Finset.sum_le_sum (fun t ht => hterm t (Finset.mem_range.mp ht))
  have hleft : (∑ t ∈ Finset.range K, c *
      ((V t - a * V (t + 1)) - (W t - a * W (t + 1)))) =
      c * (roundTotalUse a K V - roundTotalUse a K W) := by
    calc
      (∑ t ∈ Finset.range K, c *
          ((V t - a * V (t + 1)) - (W t - a * W (t + 1)))) =
          (∑ t ∈ Finset.range K, c * (V t - a * V (t + 1))) -
            ∑ t ∈ Finset.range K, c * (W t - a * W (t + 1)) := by
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro t ht
        ring
      _ = c * (∑ t ∈ Finset.range K, (V t - a * V (t + 1))) -
            c * (∑ t ∈ Finset.range K, (W t - a * W (t + 1))) := by
        rw [Finset.mul_sum, Finset.mul_sum]
      _ = c * (roundTotalUse a K V - roundTotalUse a K W) := by
        unfold roundTotalUse
        ring
  have hbudget : 0 ≤ c * (roundTotalUse a K V - roundTotalUse a K W) := by
    apply mul_nonneg hc
    rw [huse]
    have hWuse := hW.2.2.2
    change roundTotalUse a K W ≤ R at hWuse
    linarith
  have hD : 0 ≤ ∑ t ∈ Finset.range K, roundBanWeight g θ t V * (V t - W t) := by
    rw [roundBan_weighted_sub K V W, hV.1, hW.1]
    simp only [sub_self, mul_zero, add_zero]
    rw [← hleft] at hbudget
    exact le_trans hbudget hsum
  have htan := roundBan_tangent (K := K) (V := V) (W := W) hθ hg0
    (fun t ht => hV.2.1 t ht) (fun t ht => hW.2.1 t ht)
  have hθD : 0 ≤ θ * (∑ t ∈ Finset.range K, roundBanWeight g θ t V * (V t - W t)) :=
    mul_nonneg hθ.le hD
  linarith

theorem roundPeakH_zero {a b : ℝ} : roundPeakH a b 0 = 1 := by
  simp [roundPeakH]

theorem roundPeakH_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (s : ℕ) :
    0 < roundPeakH a b s := by
  unfold roundPeakH
  apply Finset.sum_pos
  · intro j hj
    exact mul_pos (pow_pos ha _) (pow_pos hb _)
  · simp

/-- Pull off the last term of the convolution sum. -/
theorem roundPeakH_succ_a {a b : ℝ} (s : ℕ) :
    roundPeakH a b (s + 1) = a * roundPeakH a b s + b ^ (s + 1) := by
  unfold roundPeakH
  rw [Finset.sum_range_succ, Finset.mul_sum]
  congr 1
  · apply Finset.sum_congr rfl
    intro j hj
    have hjs : j < s + 1 := Finset.mem_range.mp hj
    rw [show s + 1 - j = (s - j) + 1 by omega, pow_succ]
    ring
  · simp

/-- Pull off the first term of the convolution sum. -/
theorem roundPeakH_succ_b {a b : ℝ} (s : ℕ) :
    roundPeakH a b (s + 1) = b * roundPeakH a b s + a ^ (s + 1) := by
  unfold roundPeakH
  rw [Finset.sum_range_succ']
  congr 1
  · rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    have hjs : j < s + 1 := Finset.mem_range.mp hj
    rw [show s + 1 - (j + 1) = s - j by omega]
    ring
  · simp

/-- Once the convolution sequence stops increasing, it never increases again. -/
theorem roundPeakH_noninc_succ {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b)
    {s : ℕ} (hs : roundPeakH a b (s + 1) ≤ roundPeakH a b s) :
    roundPeakH a b (s + 2) ≤ roundPeakH a b (s + 1) := by
  have h1 : b ^ (s + 1) ≤ (1 - a) * roundPeakH a b s := by
    rw [roundPeakH_succ_a] at hs
    linarith
  have h2 : b ^ (s + 2) ≤ (1 - a) * (b * roundPeakH a b s) := by
    calc
      b ^ (s + 2) = b * b ^ (s + 1) := by
        rw [show s + 2 = (s + 1) + 1 by omega, pow_succ]
        ring
      _ ≤ b * ((1 - a) * roundPeakH a b s) :=
        mul_le_mul_of_nonneg_left h1 hb0
      _ = (1 - a) * (b * roundPeakH a b s) := by ring
  have h3 : b * roundPeakH a b s ≤ roundPeakH a b (s + 1) := by
    rw [roundPeakH_succ_b]
    have := pow_nonneg ha0 (s + 1)
    linarith
  have h4 : (1 - a) * (b * roundPeakH a b s) ≤
      (1 - a) * roundPeakH a b (s + 1) :=
    mul_le_mul_of_nonneg_left h3 (sub_nonneg.mpr ha1)
  have h5 : b ^ (s + 2) ≤ (1 - a) * roundPeakH a b (s + 1) := le_trans h2 h4
  rw [roundPeakH_succ_a]
  linarith

theorem roundPeakH_noninc_from {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b)
    {s : ℕ} (hs : roundPeakH a b (s + 1) ≤ roundPeakH a b s) :
    ∀ t ≥ s, roundPeakH a b (t + 1) ≤ roundPeakH a b t := by
  intro t hst
  induction t, hst using Nat.le_induction with
  | base => exact hs
  | succ t hst ih => exact roundPeakH_noninc_succ ha0 ha1 hb0 ih

/-- The first tail ratio after an initial ban of length `s`. -/
noncomputable def roundBanRho (a g θ : ℝ) (s : ℕ) : ℝ :=
  (g * (roundPeakB a g θ) ^ s /
    ((1 - a) * roundPeakH a (roundPeakB a g θ) s)) ^ (1 / (θ + 1))

/-- The stock normalization for the candidate with ban length `s`. -/
noncomputable def roundPeakD (K : ℕ) (a g θ : ℝ) (s : ℕ) : ℝ :=
  1 + (1 - a) * roundBanRho a g θ s *
    geomSum (roundK g θ) (K - s - 1)

/-- The explicit initial-ban candidate.  Dates through `s` are the ban prefix
(`s` itself is the first possible positive-use date), and later counts form a
geometric tail. -/
noncomputable def roundBanCandV (K : ℕ) (a g θ R : ℝ) (s : ℕ) : ℕ → ℝ :=
  fun t => if t < K then
    if t ≤ s then a ^ (s - t) * (R / roundPeakD K a g θ s)
    else roundBanRho a g θ s * (R / roundPeakD K a g θ s) *
      roundK g θ ^ (t - s - 1)
  else 0

theorem roundPeakB_pos {a g θ : ℝ} (ha0 : 0 < a) (hg0 : 0 < g) :
    0 < roundPeakB a g θ := by
  unfold roundPeakB
  exact mul_pos hg0 (Real.rpow_pos_of_pos ha0 _)

theorem roundBanRho_pos {a g θ : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hg0 : 0 < g)
    (s : ℕ) : 0 < roundBanRho a g θ s := by
  unfold roundBanRho
  apply Real.rpow_pos_of_pos
  have hb := roundPeakB_pos (a := a) (g := g) (θ := θ) ha0 hg0
  have hH := roundPeakH_pos ha0 hb s
  positivity

theorem roundPeakD_pos {K : ℕ} {a g θ : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hg0 : 0 < g) (s : ℕ) : 0 < roundPeakD K a g θ s := by
  unfold roundPeakD
  have hρ := roundBanRho_pos (θ := θ) ha0 ha1 hg0 s
  have hk := roundK_pos (g := g) (θ := θ) hg0
  have hgeom := geomSum_nonneg hk.le (K - s - 1)
  have h1a : 0 < 1 - a := by linarith
  positivity

theorem roundBanCandV_eq_zero {K : ℕ} (a g θ R : ℝ) (s : ℕ) {t : ℕ} (ht : K ≤ t) :
    roundBanCandV K a g θ R s t = 0 := by
  simp [roundBanCandV, not_lt.mpr ht]

theorem roundBanCandV_of_ban {K : ℕ} (a g θ R : ℝ) (s : ℕ) {t : ℕ}
    (htK : t < K) (hts : t ≤ s) :
    roundBanCandV K a g θ R s t = a ^ (s - t) * (R / roundPeakD K a g θ s) := by
  simp [roundBanCandV, htK, hts]

theorem roundBanCandV_of_tail {K : ℕ} (a g θ R : ℝ) (s : ℕ) {t : ℕ}
    (htK : t < K) (hst : s < t) :
    roundBanCandV K a g θ R s t =
      roundBanRho a g θ s * (R / roundPeakD K a g θ s) *
        roundK g θ ^ (t - s - 1) := by
  simp [roundBanCandV, htK, not_le.mpr hst]

theorem roundBanCandV_at_s {K : ℕ} (a g θ R : ℝ) {s : ℕ} (hsK : s < K) :
    roundBanCandV K a g θ R s s = R / roundPeakD K a g θ s := by
  rw [roundBanCandV_of_ban a g θ R s hsK le_rfl]
  simp

theorem roundBanCandV_pos {K : ℕ} {a g θ R : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hg0 : 0 < g) (hR : 0 < R) (s : ℕ) {t : ℕ} (ht : t < K) :
    0 < roundBanCandV K a g θ R s t := by
  have hD := roundPeakD_pos (K := K) (θ := θ) ha0 ha1 hg0 s
  have hC : 0 < R / roundPeakD K a g θ s := div_pos hR hD
  by_cases hts : t ≤ s
  · rw [roundBanCandV_of_ban a g θ R s ht hts]
    positivity
  · have hst : s < t := by omega
    rw [roundBanCandV_of_tail a g θ R s ht hst]
    have hρ := roundBanRho_pos (θ := θ) ha0 ha1 hg0 s
    have hk := roundK_pos (g := g) (θ := θ) hg0
    positivity

/-- The candidate obeys every no-negative-use constraint.  The hypothesis at
`s + 1 < K` is the first-active-date constraint; later steps use `a*k ≤ 1`. -/
theorem roundBanCandV_step {K : ℕ} {a g θ R : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hg0 : 0 < g) (hg1 : g < 1) (hθ : 0 < θ) (hR : 0 < R)
    {s : ℕ} (hsK : s < K)
    (hρ : s + 1 < K → a * roundBanRho a g θ s ≤ 1) {t : ℕ} (ht : t < K) :
    a * roundBanCandV K a g θ R s (t + 1) ≤ roundBanCandV K a g θ R s t := by
  have hD := roundPeakD_pos (K := K) (θ := θ) ha0 ha1 hg0 s
  have hC : 0 ≤ R / roundPeakD K a g θ s := (div_pos hR hD).le
  have hρ0 := roundBanRho_pos (θ := θ) ha0 ha1 hg0 s
  have hk0 := roundK_pos (g := g) (θ := θ) hg0
  have hk1 := roundK_lt_one hg0 hg1 hθ
  by_cases hts : t < s
  · have ht1s : t + 1 ≤ s := by omega
    have ht1K : t + 1 < K := by omega
    rw [roundBanCandV_of_ban a g θ R s ht hts.le,
      roundBanCandV_of_ban a g θ R s ht1K ht1s]
    rw [show s - t = (s - (t + 1)) + 1 by omega, pow_succ]
    ring_nf
    exact le_rfl
  · by_cases hteq : t = s
    · subst t
      by_cases hnext : s + 1 < K
      · rw [roundBanCandV_at_s a g θ R hsK,
          roundBanCandV_of_tail a g θ R s hnext (by omega)]
        rw [show s + 1 - s - 1 = 0 by omega, pow_zero, mul_one]
        calc
          a * (roundBanRho a g θ s * (R / roundPeakD K a g θ s)) =
              (a * roundBanRho a g θ s) * (R / roundPeakD K a g θ s) := by ring
          _ ≤ 1 * (R / roundPeakD K a g θ s) :=
            mul_le_mul_of_nonneg_right (hρ hnext) hC
          _ = R / roundPeakD K a g θ s := one_mul _
      · have hEq : s + 1 = K := by omega
        rw [hEq, roundBanCandV_eq_zero a g θ R s (le_refl K), mul_zero]
        exact (roundBanCandV_pos ha0 ha1 hg0 hR s hsK).le
    · have hst : s < t := by omega
      by_cases hnext : t + 1 < K
      · rw [roundBanCandV_of_tail a g θ R s ht hst,
          roundBanCandV_of_tail a g θ R s hnext (by omega)]
        rw [show t + 1 - s - 1 = (t - s - 1) + 1 by omega, pow_succ]
        have hak : a * roundK g θ ≤ 1 := by nlinarith
        have hfac : 0 ≤ roundBanRho a g θ s * (R / roundPeakD K a g θ s) *
            roundK g θ ^ (t - s - 1) := by positivity
        calc
          a * (roundBanRho a g θ s * (R / roundPeakD K a g θ s) *
              (roundK g θ ^ (t - s - 1) * roundK g θ)) =
              (a * roundK g θ) * (roundBanRho a g θ s * (R / roundPeakD K a g θ s) *
                roundK g θ ^ (t - s - 1)) := by ring
          _ ≤ 1 * (roundBanRho a g θ s * (R / roundPeakD K a g θ s) *
                roundK g θ ^ (t - s - 1)) :=
            mul_le_mul_of_nonneg_right hak hfac
          _ = roundBanRho a g θ s * (R / roundPeakD K a g θ s) *
                roundK g θ ^ (t - s - 1) := one_mul _
      · have hEq : t + 1 = K := by omega
        rw [hEq, roundBanCandV_eq_zero a g θ R s (le_refl K), mul_zero]
        exact (roundBanCandV_pos ha0 ha1 hg0 hR s ht).le

/-- The ban-prefix telescoping identity. -/
theorem roundBan_prefix (a : ℝ) (s : ℕ) :
    a ^ s + (1 - a) * (∑ t ∈ Finset.range s, a ^ (s - (t + 1))) = 1 := by
  induction s with
  | zero => simp
  | succ s ih =>
      rw [Finset.sum_range_succ]
      have hterm : ∀ t ∈ Finset.range s,
          a ^ (s + 1 - (t + 1)) = a * a ^ (s - (t + 1)) := by
        intro t ht
        have hts : t < s := Finset.mem_range.mp ht
        rw [show s + 1 - (t + 1) = (s - (t + 1)) + 1 by omega, pow_succ]
        ring
      rw [Finset.sum_congr rfl hterm]
      rw [← Finset.mul_sum]
      rw [show s + 1 - (s + 1) = 0 by omega, pow_zero]
      rw [pow_succ]
      calc
        a ^ s * a + (1 - a) * (a * (∑ t ∈ Finset.range s, a ^ (s - (t + 1))) + 1) =
            a * (a ^ s + (1 - a) * (∑ t ∈ Finset.range s, a ^ (s - (t + 1)))) +
              (1 - a) := by ring
        _ = 1 := by rw [ih]; ring

/-- The explicit candidate uses exactly the whole stock. -/
theorem roundBanCandV_totalUse {K : ℕ} {a g θ R : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hg0 : 0 < g) (_hR : 0 < R) {s : ℕ} (hsK : s < K) :
    roundTotalUse a K (roundBanCandV K a g θ R s) = R := by
  let C := R / roundPeakD K a g θ s
  let ρ := roundBanRho a g θ s
  let k := roundK g θ
  let M := K - s - 1
  have hD := roundPeakD_pos (K := K) (θ := θ) ha0 ha1 hg0 s
  have hKC : K - 1 = s + M := by omega
  have hV0 : roundBanCandV K a g θ R s 0 = a ^ s * C := by
    have h := roundBanCandV_of_ban a g θ R s (show 0 < K by omega) (Nat.zero_le s)
    simpa [C] using h
  have hban : (∑ t ∈ Finset.range s, roundBanCandV K a g θ R s (t + 1)) =
      C * ∑ t ∈ Finset.range s, a ^ (s - (t + 1)) := by
    calc
      (∑ t ∈ Finset.range s, roundBanCandV K a g θ R s (t + 1)) =
          ∑ t ∈ Finset.range s, a ^ (s - (t + 1)) * C := by
        apply Finset.sum_congr rfl
        intro t ht
        have hts : t < s := Finset.mem_range.mp ht
        rw [roundBanCandV_of_ban a g θ R s (by omega) (by omega)]
      _ = C * ∑ t ∈ Finset.range s, a ^ (s - (t + 1)) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro t ht
        ring
  have htail : (∑ j ∈ Finset.range M, roundBanCandV K a g θ R s (s + j + 1)) =
      ρ * C * geomSum k M := by
    calc
      (∑ j ∈ Finset.range M, roundBanCandV K a g θ R s (s + j + 1)) =
          ∑ j ∈ Finset.range M, ρ * C * k ^ j := by
        apply Finset.sum_congr rfl
        intro j hj
        have hjM : j < M := Finset.mem_range.mp hj
        rw [roundBanCandV_of_tail a g θ R s (by omega) (by omega)]
        congr 2
        omega
      _ = ρ * C * geomSum k M := by
        rw [geomSum, Finset.mul_sum]
  rw [roundTotalUse_eq (roundBanCandV_eq_zero a g θ R s (le_refl K))]
  rw [hKC, Finset.sum_range_add]
  change roundBanCandV K a g θ R s 0 + (1 - a) *
    ((∑ t ∈ Finset.range s, roundBanCandV K a g θ R s (t + 1)) +
      ∑ j ∈ Finset.range M, roundBanCandV K a g θ R s (s + j + 1)) = R
  rw [hV0, hban, htail]
  have hprefix := roundBan_prefix a s
  have hCdef : C * roundPeakD K a g θ s = R := by
    dsimp [C]
    exact div_mul_cancel₀ R hD.ne'
  calc
    a ^ s * C + (1 - a) * (C * (∑ t ∈ Finset.range s, a ^ (s - (t + 1))) + ρ * C * geomSum k M) =
        C * (a ^ s + (1 - a) * (∑ t ∈ Finset.range s, a ^ (s - (t + 1)))) +
          (1 - a) * ρ * C * geomSum k M := by ring
    _ = C * (1 + (1 - a) * ρ * geomSum k M) := by rw [hprefix]; ring
    _ = C * roundPeakD K a g θ s := by rfl
    _ = R := hCdef

/-- The candidate is a round plan whenever its first active step is feasible. -/
theorem roundBanCandV_plan {K : ℕ} {a g θ R : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hg0 : 0 < g) (hg1 : g < 1) (hθ : 0 < θ) (hR : 0 < R)
    {s : ℕ} (hsK : s < K)
    (hρ : s + 1 < K → a * roundBanRho a g θ s ≤ 1) :
    RoundPlan K a R (roundBanCandV K a g θ R s) := by
  refine ⟨roundBanCandV_eq_zero a g θ R s (le_refl K), ?_, ?_, ?_⟩
  · intro t ht
    exact roundBanCandV_pos ha0 ha1 hg0 hR s ht
  · intro t ht
    exact roundBanCandV_step ha0 ha1 hg0 hg1 hθ hR hsK hρ ht
  · change roundTotalUse a K (roundBanCandV K a g θ R s) ≤ R
    rw [roundBanCandV_totalUse ha0 ha1 hg0 hR hsK]

theorem roundBanRho_pow {a g θ : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hg0 : 0 < g)
    (hθ : 0 < θ) (s : ℕ) :
    roundBanRho a g θ s ^ (θ + 1) =
      g * (roundPeakB a g θ) ^ s /
        ((1 - a) * roundPeakH a (roundPeakB a g θ) s) := by
  unfold roundBanRho
  have hbase : 0 ≤ g * (roundPeakB a g θ) ^ s /
      ((1 - a) * roundPeakH a (roundPeakB a g θ) s) := by
    have hb := roundPeakB_pos (θ := θ) ha0 hg0
    have hH := roundPeakH_pos ha0 hb s
    positivity
  rw [← Real.rpow_mul hbase]
  have h : 1 / (θ + 1) * (θ + 1) = 1 := by field_simp
  rw [h, Real.rpow_one]

/-- The first-active-step inequality is exactly the next-peak inequality. -/
theorem roundBan_step_iff {a g θ : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hg0 : 0 < g) (hθ : 0 < θ) (s : ℕ) :
    a * roundBanRho a g θ s ≤ 1 ↔
      roundPeakH a (roundPeakB a g θ) (s + 1) ≤ roundPeakH a (roundPeakB a g θ) s := by
  let b := roundPeakB a g θ
  let H := roundPeakH a b s
  let ρ := roundBanRho a g θ s
  have hb : 0 < b := roundPeakB_pos (θ := θ) ha0 hg0
  have hH : 0 < H := roundPeakH_pos ha0 hb s
  have hρ : 0 < ρ := roundBanRho_pos (θ := θ) ha0 ha1 hg0 s
  have hden : 0 < (1 - a) * H := mul_pos (by linarith) hH
  have hfactor : a ^ (θ + 1) * (g * b ^ s / ((1 - a) * H)) =
      b ^ (s + 1) / ((1 - a) * H) := by
    rw [show b ^ (s + 1) = b ^ s * b by rw [pow_succ]]
    dsimp [b]
    unfold roundPeakB
    ring
  have hρpow : ρ ^ (θ + 1) = g * b ^ s / ((1 - a) * H) := by
    exact roundBanRho_pow ha0 ha1 hg0 hθ s
  have hq : 0 < θ + 1 := by linarith
  constructor
  · intro h
    have hpow : (a * ρ) ^ (θ + 1) ≤ (1 : ℝ) ^ (θ + 1) :=
      (Real.rpow_le_rpow_iff (mul_nonneg ha0.le hρ.le) zero_le_one hq).2 h
    rw [Real.one_rpow, Real.mul_rpow ha0.le hρ.le, hρpow, hfactor] at hpow
    have hnum : b ^ (s + 1) ≤ (1 - a) * H := by
      have := (div_le_one hden).1 hpow
      linarith
    dsimp [H] at hnum
    rw [roundPeakH_succ_a]
    linarith
  · intro h
    have hnum : b ^ (s + 1) ≤ (1 - a) * H := by
      dsimp [H] at h ⊢
      rw [roundPeakH_succ_a] at h
      linarith
    have hdiv : b ^ (s + 1) / ((1 - a) * H) ≤ 1 := by
      apply (div_le_one hden).2
      linarith
    have hpow : (a * ρ) ^ (θ + 1) ≤ (1 : ℝ) ^ (θ + 1) := by
      rw [Real.one_rpow, Real.mul_rpow ha0.le hρ.le, hρpow, hfactor]
      exact hdiv
    exact (Real.rpow_le_rpow_iff (mul_nonneg ha0.le hρ.le) zero_le_one hq).1 hpow


/-! ### The buffer between the two notations for `H` and `D` -/

theorem roundPeakB_eq_roundBanE {a g θ : ℝ} (ha0 : 0 < a) :
    roundPeakB a g θ = roundBanE a g θ := by
  unfold roundPeakB roundBanE roundBanB
  rw [mul_left_comm a g, mul_comm a (a ^ θ), ← Real.rpow_add_one ha0.ne' θ]

theorem roundPeakH_eq_roundBanH {a g θ : ℝ} (ha0 : 0 < a) (s : ℕ) :
    roundPeakH a (roundPeakB a g θ) s = roundBanH a g θ s := by
  have hb : roundPeakB a g θ = a * roundBanB a g θ := by
    rw [roundPeakB_eq_roundBanE ha0, roundBanE]
  unfold roundPeakH roundBanH geomSum
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjs : j ≤ s := by have := Finset.mem_range.mp hj; omega
  rw [hb, mul_pow]
  calc a ^ (s - j) * (a ^ j * roundBanB a g θ ^ j)
      = (a ^ (s - j) * a ^ j) * roundBanB a g θ ^ j := by ring
    _ = a ^ s * roundBanB a g θ ^ j := by
          rw [← pow_add, show s - j + j = s by omega]

theorem roundPeakH_succ_sub {a g θ : ℝ} (ha0 : 0 < a) (s : ℕ) :
    roundPeakH a (roundPeakB a g θ) (s + 1) - roundPeakH a (roundPeakB a g θ) s =
      a ^ s * roundBanD a g θ s := by
  rw [roundPeakH_eq_roundBanH ha0 (s + 1), roundPeakH_eq_roundBanH ha0 s]
  exact roundBanH_succ_sub ha0 s


/-- **The cumulative marginal values of the candidate through its ban prefix**:
for `t ≤ s < K`, `roundMarginal` at `t` is `(a^s C)^(−θ−1)` times `roundBanH a g θ t`. -/
theorem roundMarginal_roundBanCandV_of_ban {K : ℕ} {a g θ R : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hg0 : 0 < g) (_hθ : 0 < θ) (hR : 0 < R)
    {s : ℕ} (hsK : s < K) :
    ∀ t, t ≤ s →
      roundMarginal a g θ (roundBanCandV K a g θ R s) t =
        (a ^ s * (R / roundPeakD K a g θ s)) ^ (-(θ + 1)) * roundBanH a g θ t := by
  intro t
  induction t with
  | zero =>
      intro hts
      rw [roundMarginal_zero]
      have hV0 : roundBanCandV K a g θ R s 0 = a ^ s * (R / roundPeakD K a g θ s) := by
        rw [roundBanCandV_of_ban a g θ R s (by omega) (by omega)]
        congr 1
      have hH0 : roundBanH a g θ 0 = 1 := by
        simp [roundBanH, geomSum]
      rw [hV0, hH0, mul_one]
  | succ t ih =>
      intro hts
      have hts' : t ≤ s := by omega
      rw [roundMarginal_succ, ih hts']
      set C : ℝ := R / roundPeakD K a g θ s with hC
      have hCpos : 0 < C := by
        rw [hC]
        exact div_pos hR (roundPeakD_pos ha0 ha1 hg0 s)
      have hVt1 : roundBanCandV K a g θ R s (t + 1) =
          a ^ (s - (t + 1)) * C := by
        rw [roundBanCandV_of_ban a g θ R s (by omega) (by omega)]
      have hHrec : roundBanH a g θ (t + 1) =
          a * roundBanH a g θ t + (roundPeakB a g θ) ^ (t + 1) := by
        rw [← roundPeakH_eq_roundBanH ha0 (t + 1), ← roundPeakH_eq_roundBanH ha0 t]
        exact roundPeakH_succ_a t
      rw [hHrec]
      have hcore : g ^ (t + 1) * (roundBanCandV K a g θ R s (t + 1)) ^ (-(θ + 1)) =
          (a ^ s * C) ^ (-(θ + 1)) * (roundPeakB a g θ) ^ (t + 1) := by
        rw [hVt1]
        have hnat : ((s - (t + 1) : ℕ) : ℝ) = (s : ℝ) - (t : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega : t + 1 ≤ s)]
          push_cast
          ring
        have hL : (a ^ (s - (t + 1))) ^ (-(θ + 1)) =
            a ^ (((s - (t + 1) : ℕ) : ℝ) * (-(θ + 1))) := by
          rw [Real.rpow_natCast_mul ha0.le]
        have hR : (a ^ s * C) ^ (-(θ + 1)) =
            (a ^ s) ^ (-(θ + 1)) * C ^ (-(θ + 1)) :=
          Real.mul_rpow (pow_pos ha0 s).le hCpos.le
        rw [hR]
        rw [Real.mul_rpow (pow_pos ha0 (s - (t + 1))).le hCpos.le]
        have hRs : (a ^ s) ^ (-(θ + 1)) = a ^ ((s : ℝ) * (-(θ + 1))) := by
          rw [Real.rpow_natCast_mul ha0.le]
        rw [hL, hRs]
        have hsplit : a ^ ((s : ℝ) * (-(θ + 1))) * a ^ ((θ + 1) * ((t + 1 : ℕ) : ℝ)) =
            a ^ (((s - (t + 1) : ℕ) : ℝ) * (-(θ + 1))) := by
          rw [← Real.rpow_add ha0]
          congr 1
          rw [hnat]
          push_cast
          ring
        rw [← hsplit]
        have hb : (roundPeakB a g θ) ^ (t + 1) =
            g ^ (t + 1) * a ^ ((θ + 1) * ((t + 1 : ℕ) : ℝ)) := by
          unfold roundPeakB
          rw [mul_pow]
          congr 1
          rw [← Real.rpow_mul_natCast ha0.le]
        rw [hb]
        ring
      rw [hcore]
      ring


/-- **Prefix brackets of the candidate are nonnegative** when the crossing sequence is:
for `t < s < K` and `0 ≤ roundBanD a g θ t`, `0 ≤ roundBracket a g θ t
(roundBanCandV K a g θ R s)`. -/
theorem roundBracket_roundBanCandV_prefix {K : ℕ} {a g θ R : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hg0 : 0 < g) (hθ : 0 < θ) (hR : 0 < R)
    {s : ℕ} (hsK : s < K) {t : ℕ} (hts : t < s) (hD : 0 ≤ roundBanD a g θ t) :
    0 ≤ roundBracket a g θ t (roundBanCandV K a g θ R s) := by
  rw [roundBracket_eq_roundMarginal_sub]
  have h0 := roundMarginal_roundBanCandV_of_ban ha0 ha1 hg0 hθ hR hsK t (by omega)
  have h1 := roundMarginal_roundBanCandV_of_ban ha0 ha1 hg0 hθ hR hsK (t + 1) (by omega)
  have hCpos : 0 < R / roundPeakD K a g θ s :=
    div_pos hR (roundPeakD_pos ha0 ha1 hg0 s)
  have hfac : 0 < (a ^ s * (R / roundPeakD K a g θ s)) ^ (-(θ + 1)) :=
    Real.rpow_pos_of_pos (mul_pos (pow_pos ha0 s) hCpos) _
  rw [h1, h0, ← mul_sub, roundBanH_succ_sub ha0 t]
  exact mul_nonneg hfac.le (mul_nonneg (pow_nonneg ha0.le t) hD)


theorem roundPeakB_pow {a g θ : ℝ} (ha0 : 0 < a) (s : ℕ) :
    (roundPeakB a g θ) ^ s = g ^ s * a ^ ((θ + 1) * (s : ℝ)) := by
  unfold roundPeakB
  rw [mul_pow]
  congr 1
  rw [← Real.rpow_mul_natCast ha0.le]

/-- **The marginal value at the first active date**: for `s + 1 < K`, the candidate satisfies
`g^(s+1) V_(s+1)^(−θ−1) = (1 − a) P_s`, so its exchange bracket at `s` vanishes. -/
theorem roundBanCandV_weight_at_succ {K : ℕ} {a g θ R : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hg0 : 0 < g) (hθ : 0 < θ) (hR : 0 < R)
    {s : ℕ} (hsK : s < K) (hs1 : s + 1 < K) :
    g ^ (s + 1) * (roundBanCandV K a g θ R s (s + 1)) ^ (-(θ + 1)) =
      (1 - a) * roundMarginal a g θ (roundBanCandV K a g θ R s) s := by
  set C : ℝ := R / roundPeakD K a g θ s with hC
  set ρ : ℝ := roundBanRho a g θ s with hρ
  have hCpos : 0 < C := by rw [hC]; exact div_pos hR (roundPeakD_pos ha0 ha1 hg0 s)
  have hρpos : 0 < ρ := by rw [hρ]; exact roundBanRho_pos ha0 ha1 hg0 s
  have hq : 0 < θ + 1 := by linarith
  have hV1 : roundBanCandV K a g θ R s (s + 1) = ρ * C := by
    rw [roundBanCandV_of_tail a g θ R s hs1 (by omega)]
    simp
    rw [← hρ, ← hC]
  have hP : roundMarginal a g θ (roundBanCandV K a g θ R s) s =
      (a ^ s * C) ^ (-(θ + 1)) * roundBanH a g θ s := by
    have h := roundMarginal_roundBanCandV_of_ban ha0 ha1 hg0 hθ hR hsK s le_rfl
    simpa [hC, hρ] using h
  have hH : roundBanH a g θ s = roundPeakH a (roundPeakB a g θ) s :=
    (roundPeakH_eq_roundBanH ha0 s).symm
  rw [hV1, hP, hH]
  have hρq := roundBanRho_pow (a := a) (g := g) (θ := θ) ha0 ha1 hg0 hθ s
  rw [← hρ] at hρq
  have hρqpos : 0 < ρ ^ (θ + 1) := Real.rpow_pos_of_pos hρpos _
  rw [Real.rpow_neg (mul_pos hρpos hCpos).le, Real.rpow_neg (mul_pos (pow_pos ha0 s) hCpos).le,
    Real.mul_rpow hρpos.le hCpos.le, Real.mul_rpow (pow_pos ha0 s).le hCpos.le]
  have hbpow := roundPeakB_pow (a := a) (g := g) (θ := θ) ha0 s
  have hHpos : 0 < roundPeakH a (roundPeakB a g θ) s :=
    roundPeakH_pos ha0 (roundPeakB_pos (θ := θ) ha0 hg0) s
  have hHpos' : 0 < roundBanH a g θ s := by rwa [hH]
  have hsq : (a ^ s) ^ (θ + 1) = a ^ ((θ + 1) * (s : ℝ)) := by
    rw [← Real.rpow_natCast_mul ha0.le s (θ + 1)]
    congr 1; ring
  rw [hsq]
  rw [hρq, hbpow]
  have hρne : ρ ^ (θ + 1) ≠ 0 := hρqpos.ne'
  have hCne : C ^ (θ + 1) ≠ 0 := (Real.rpow_pos_of_pos hCpos _).ne'
  have hne : g * (roundPeakB a g θ) ^ s ≠ 0 := by
    have := roundPeakB_pos (a := a) (g := g) (θ := θ) ha0 hg0
    positivity
  have hne2 : (1 - a) * roundPeakH a (roundPeakB a g θ) s ≠ 0 := by
    have := sub_pos.mpr ha1
    positivity
  field_simp [hCne, hne, hne2, hHpos'.ne', (sub_pos.mpr ha1).ne', hg0.ne']
  ring


/-- **The tail weights of the candidate**: for `s + 1 ≤ u < K`,
`g^u V_u^(−θ−1)` is `g^(s+1) V_(s+1)^(−θ−1)`. -/
theorem roundBanCandV_tail_weight {K : ℕ} {a g θ R : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hg0 : 0 < g) (hθ : 0 < θ) (hR : 0 < R)
    {s u : ℕ} (hs1 : s + 1 < K) (hsu : s + 1 ≤ u) (huK : u < K) :
    g ^ u * (roundBanCandV K a g θ R s u) ^ (-(θ + 1)) =
      g ^ (s + 1) * (roundBanCandV K a g θ R s (s + 1)) ^ (-(θ + 1)) := by
  set C : ℝ := R / roundPeakD K a g θ s with hC
  set ρ : ℝ := roundBanRho a g θ s with hρ
  have hCpos : 0 < C := by rw [hC]; exact div_pos hR (roundPeakD_pos ha0 ha1 hg0 s)
  have hρpos : 0 < ρ := by rw [hρ]; exact roundBanRho_pos ha0 ha1 hg0 s
  set t : ℕ := u - s - 1 with ht
  have hu_eq : u = s + 1 + t := by omega
  have hkpos : 0 < roundK g θ := roundK_pos hg0
  have hVu : roundBanCandV K a g θ R s u = ρ * C * roundK g θ ^ t := by
    rw [roundBanCandV_of_tail a g θ R s huK (by omega)]
  have hVs : roundBanCandV K a g θ R s (s + 1) = ρ * C := by
    rw [roundBanCandV_of_tail a g θ R s hs1 (by omega)]
    rw [show s + 1 - s - 1 = 0 by omega]
    simp only [pow_zero, mul_one]
    rw [← hρ, ← hC]
  rw [hVu, hVs]
  have hprodpos : 0 < ρ * C := mul_pos hρpos hCpos
  have hkpow : (roundK g θ ^ t) ^ (-(θ + 1)) = (g⁻¹) ^ t := by
    rw [← Real.rpow_natCast_mul hkpos.le t (-(θ + 1))]
    rw [show ((t : ℕ) : ℝ) * (-(θ + 1)) = (-(θ + 1)) * ((t : ℕ) : ℝ) by ring]
    rw [← rpow_pow_nat hkpos.le t, roundK_inv_pow hg0 hθ]
  rw [hu_eq, pow_add, Real.mul_rpow hprodpos.le (pow_pos hkpos t).le, hkpow]
  have hgt : g ^ t * (g⁻¹) ^ t = 1 := by
    rw [inv_pow, mul_inv_cancel₀ (pow_ne_zero _ hg0.ne')]
  calc g ^ (s + 1) * g ^ t * ((ρ * C) ^ (-(θ + 1)) * (g⁻¹) ^ t)
      = (ρ * C) ^ (-(θ + 1)) * (g ^ (s + 1) * (g ^ t * (g⁻¹) ^ t)) := by ring
    _ = (ρ * C) ^ (-(θ + 1)) * (g ^ (s + 1) * 1) := by rw [hgt]
    _ = g ^ (s + 1) * (ρ * C) ^ (-(θ + 1)) := by ring

/-- **The cumulative marginal value is constant on the active tail**:
for `s ≤ t < K`, `roundMarginal` at `t` equals `roundMarginal` at `s`. -/
theorem roundMarginal_roundBanCandV_tail {K : ℕ} {a g θ R : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hg0 : 0 < g) (hθ : 0 < θ) (hR : 0 < R)
    {s : ℕ} (hsK : s < K) :
    ∀ t, s ≤ t → t < K →
      roundMarginal a g θ (roundBanCandV K a g θ R s) t =
        roundMarginal a g θ (roundBanCandV K a g θ R s) s := by
  intro t hst
  induction t, hst using Nat.le_induction with
  | base => intro _; rfl
  | succ t hst ih =>
      intro htK
      have htk : t < K := by omega
      have hP := ih htk
      rw [roundMarginal_succ, hP]
      by_cases hts : t = s
      · subst hts
        have hw := roundBanCandV_weight_at_succ ha0 ha1 hg0 hθ hR hsK htK
        rw [hw]
        ring
      · have hts' : s + 1 ≤ t + 1 := by omega
        have hs1K : s + 1 < K := by omega
        have hw1 := roundBanCandV_tail_weight ha0 ha1 hg0 hθ hR hs1K hts' htK
        have hws := roundBanCandV_weight_at_succ ha0 ha1 hg0 hθ hR hsK hs1K
        rw [hw1, hws]
        ring

/-- **The exchange brackets of the candidate vanish on its active tail**:
for `s ≤ t` and `t + 1 < K`, `roundBracket a g θ t (roundBanCandV K a g θ R s) = 0`. -/
theorem roundBracket_roundBanCandV_tail {K : ℕ} {a g θ R : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hg0 : 0 < g) (hθ : 0 < θ) (hR : 0 < R)
    {s : ℕ} (hsK : s < K) {t : ℕ} (hst : s ≤ t) (ht1 : t + 1 < K) :
    roundBracket a g θ t (roundBanCandV K a g θ R s) = 0 := by
  rw [roundBracket_eq_roundMarginal_sub]
  have h0 := roundMarginal_roundBanCandV_tail ha0 ha1 hg0 hθ hR hsK t hst (by omega)
  have h1 := roundMarginal_roundBanCandV_tail ha0 ha1 hg0 hθ hR hsK (t + 1) (by omega) ht1
  rw [h0, h1, sub_self]

/-- **The candidate plan is least-loss in the ban regime**: if `s < K` is a first-active date with
`roundBanD a g θ t ≥ 0` for `t < s` and `a * roundBanRho a g θ s ≤ 1` when `s + 1 < K`, then
`roundBanCandV K a g θ R s` is a plan and no plan has a smaller loss. -/
theorem roundBanCandV_leastLoss {K : ℕ} {a g θ R : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hg0 : 0 < g) (hg1 : g < 1) (hθ : 0 < θ) (hR : 0 < R)
    {s : ℕ} (hsK : s < K)
    (hρ : s + 1 < K → a * roundBanRho a g θ s ≤ 1)
    (hDpre : ∀ t < s, 0 ≤ roundBanD a g θ t) :
    RoundPlan K a R (roundBanCandV K a g θ R s) ∧
      ∀ W : ℕ → ℝ, RoundPlan K a R W →
        roundLoss g θ K (roundBanCandV K a g θ R s) ≤ roundLoss g θ K W := by
  have hplan := roundBanCandV_plan ha0 ha1 hg0 hg1 hθ hR hsK hρ
  have hfull := roundBanCandV_totalUse (θ := θ) ha0 ha1 hg0 hR hsK
  refine ⟨hplan, ?_⟩
  refine roundLeastLoss_of_initialBan_brackets hplan ha0 hg0 hθ hfull hsK ?_ ?_ ?_
  · intro t ht
    rw [roundUse]
    have h1 := roundBanCandV_of_ban (K := K) a g θ R s (by omega) (by omega : t ≤ s)
    have h2 := roundBanCandV_of_ban (K := K) a g θ R s (by omega) (by omega : t + 1 ≤ s)
    rw [h1, h2]
    have hpow : a ^ (s - t) = a * a ^ (s - (t + 1)) := by
      rw [show s - t = (s - (t + 1)) + 1 by omega, pow_succ']
    rw [hpow]
    ring
  · intro t ht
    exact roundBracket_roundBanCandV_prefix ha0 ha1 hg0 hθ hR hsK ht (hDpre t ht)
  · intro t hst ht1
    exact roundBracket_roundBanCandV_tail ha0 ha1 hg0 hθ hR hsK hst ht1


/-- **A least-loss plan in the ban regime exists for every `K ≥ 1`**: choosing the first active date
`s` as the first negative crossing `roundBanD` truncated at `K − 1`, the candidate
`roundBanCandV K a g θ R s` is a plan and no plan has a smaller loss. -/
theorem exists_leastLossRoundPlan_ban {K : ℕ} {a g θ R : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hg0 : 0 < g) (hg1 : g < 1) (hθ : 0 < θ) (hR : 0 < R)
    (hK : 1 ≤ K) :
    ∃ V : ℕ → ℝ, RoundPlan K a R V ∧
      ∀ W : ℕ → ℝ, RoundPlan K a R W → roundLoss g θ K V ≤ roundLoss g θ K W := by
  obtain ⟨s0, hsneg, hsmin⟩ := exists_roundBanD_crossing ha0 ha1 hg0 hg1 hθ
  set s : ℕ := min s0 (K - 1) with hs
  have hsK : s < K := by omega
  have hDpre : ∀ t < s, 0 ≤ roundBanD a g θ t := by
    intro t ht
    exact hsmin t (by omega)
  have hρ : s + 1 < K → a * roundBanRho a g θ s ≤ 1 := by
    intro hs1
    have hseq : s = s0 := by omega
    rw [hseq]
    rw [roundBan_step_iff ha0 ha1 hg0 hθ s0]
    have hsub := roundPeakH_succ_sub (g := g) (θ := θ) ha0 s0
    have hpow : 0 < a ^ s0 := pow_pos ha0 s0
    -- H(s0+1) − H(s0) = a^s0 * D(s0) < 0
    have hdiff : roundPeakH a (roundPeakB a g θ) (s0 + 1) -
        roundPeakH a (roundPeakB a g θ) s0 < 0 := by
      rw [hsub]
      exact mul_neg_of_pos_of_neg hpow hsneg
    linarith
  have hleast := roundBanCandV_leastLoss (K := K) (a := a) (g := g) (θ := θ) (R := R)
    ha0 ha1 hg0 hg1 hθ hR hsK hρ hDpre
  exact ⟨roundBanCandV K a g θ R s, hleast⟩

end TwoRates

end SafeAgents
