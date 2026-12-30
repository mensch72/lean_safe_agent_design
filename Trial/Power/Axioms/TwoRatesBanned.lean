import Trial.Power.Axioms.TwoRatesRounds

/-!
# The banned-start regime for Theorem C in rounds

`notes/two-rates.md`, Section 6. A dual optimality certificate in terms of the cumulative
marginal values `roundMarginal`, and the discrete crossing `roundBanD` that determines the
initial ban:
* `roundMarginal`: the discounted marginal value of one more unit used at date `s`, without the
  factor `θ`; its increments are the exchange brackets (`roundBracket_eq_roundMarginal_sub`).
* `roundWeightedUse_eq_weightedCounts`: summation by parts, relating the weighted uses to the
  weighted counts.
* `roundOptimal_of_roundMarginal_le`: if all cumulative marginal values are at most `lam`, with
  equality at every date where `V` uses stock, and `V` uses the whole budget, then `V` is optimal.
* `roundBanB`: the base `g a^θ`; `roundBanD`: a multiple of the exchange-bracket increment after a
  banned prefix, with `roundBanD s + 1 = b * roundBanD s − (1 − a)` and
  `roundBanD 0 = a + g a^(θ+1) − 1`; `exists_roundBanD_neg`: in the ban regime it becomes
  negative.
-/

namespace SafeAgents
namespace TwoRates

open Finset Filter

/-- The amount of stock used at date `t`. -/
noncomputable def roundUse (a : ℝ) (V : ℕ → ℝ) (t : ℕ) : ℝ :=
  V t - a * V (t + 1)

/-- The discounted marginal value of one more unit used at date `s`, without the
factor `θ`.  This is the cumulative sum whose increments are `roundBracket`. -/
noncomputable def roundMarginal (a g θ : ℝ) (V : ℕ → ℝ) (s : ℕ) : ℝ :=
  ∑ t ∈ Finset.range (s + 1), g ^ t * a ^ (s - t) * V t ^ (-(θ + 1))

@[simp] theorem roundMarginal_zero (a g θ : ℝ) (V : ℕ → ℝ) :
    roundMarginal a g θ V 0 = V 0 ^ (-(θ + 1)) := by
  simp [roundMarginal]

/-- Recurrence for the cumulative marginal value. -/
theorem roundMarginal_succ (a g θ : ℝ) (V : ℕ → ℝ) (s : ℕ) :
    roundMarginal a g θ V (s + 1) =
      a * roundMarginal a g θ V s + g ^ (s + 1) * V (s + 1) ^ (-(θ + 1)) := by
  unfold roundMarginal
  conv_lhs => rw [Finset.sum_range_succ]
  rw [Finset.mul_sum]
  have hterm : ∀ t ∈ Finset.range (s + 1),
      g ^ t * a ^ (s + 1 - t) * V t ^ (-(θ + 1)) =
        a * (g ^ t * a ^ (s - t) * V t ^ (-(θ + 1))) := by
    intro t ht
    have hts : t < s + 1 := Finset.mem_range.mp ht
    rw [show s + 1 - t = (s - t) + 1 by omega, pow_succ']
    ring
  rw [Finset.sum_congr rfl hterm]
  simp only [Nat.sub_self, pow_zero, mul_one]

/-- The exchange bracket is exactly the increment of `roundMarginal`. -/
theorem roundBracket_eq_roundMarginal_sub (a g θ : ℝ) (V : ℕ → ℝ) (s : ℕ) :
    roundBracket a g θ s V =
      roundMarginal a g θ V (s + 1) - roundMarginal a g θ V s := by
  rw [roundMarginal_succ]
  unfold roundBracket roundMarginal
  ring

/-- Summation by parts, including the terminal correction. -/
theorem roundWeightedUse_eq_weightedCounts_sub_terminal {K : ℕ} (hK : 1 ≤ K)
    (a g θ : ℝ) (V W : ℕ → ℝ) :
    (∑ s ∈ Finset.range K, roundMarginal a g θ V s *
        (roundUse a V s - roundUse a W s)) =
      (∑ t ∈ Finset.range K, g ^ t * V t ^ (-(θ + 1)) * (V t - W t)) -
        a * roundMarginal a g θ V (K - 1) * (V K - W K) := by
  induction K, hK using Nat.le_induction with
  | base =>
      simp only [Finset.range_one, Finset.sum_singleton, Nat.zero_add,
        Nat.reduceSub, roundMarginal_zero, roundUse]
      ring
  | succ K hK ih =>
      have hrec := roundMarginal_succ a g θ V (K - 1)
      rw [Nat.sub_add_cancel hK] at hrec
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      rw [show K + 1 - 1 = K by omega]
      rw [ih]
      -- Keep the recurrence in the form `P_K - a*P_(K-1) = lam_K`.
      have hrec' : roundMarginal a g θ V K -
          a * roundMarginal a g θ V (K - 1) =
          g ^ K * V K ^ (-(θ + 1)) := by linarith
      unfold roundUse
      linear_combination (V K - W K) * hrec'

/-- Summation by parts when both plans have the same zero terminal count. -/
theorem roundWeightedUse_eq_weightedCounts {K : ℕ} (a g θ : ℝ) (V W : ℕ → ℝ)
    (hVK : V K = 0) (hWK : W K = 0) :
    (∑ s ∈ Finset.range K, roundMarginal a g θ V s *
        (roundUse a V s - roundUse a W s)) =
      ∑ t ∈ Finset.range K, g ^ t * V t ^ (-(θ + 1)) * (V t - W t) := by
  rcases Nat.eq_zero_or_pos K with hK | hK
  · subst K; simp
  · rw [roundWeightedUse_eq_weightedCounts_sub_terminal hK]
    rw [hVK, hWK]
    ring

/-- **A convex dual certificate.**  If all cumulative marginal values are at most
`lam`, with equality at every date where `V` uses stock, and `V` uses the whole
budget, then `V` is optimal. -/
theorem roundOptimal_of_roundMarginal_le {K : ℕ} {a R g θ lam : ℝ} {V : ℕ → ℝ}
    (hV : RoundPlan K a R V) (hθ : 0 < θ) (hg0 : 0 < g)
    (hlam : 0 ≤ lam) (hfull : roundTotalUse a K V = R)
    (hle : ∀ s < K, roundMarginal a g θ V s ≤ lam)
    (heq : ∀ s < K, 0 < roundUse a V s → roundMarginal a g θ V s = lam) :
    ∀ W : ℕ → ℝ, RoundPlan K a R W → roundLoss g θ K V ≤ roundLoss g θ K W := by
  intro W hW
  have hVuse : ∀ s < K, 0 ≤ roundUse a V s := by
    intro s hs
    exact sub_nonneg.mpr (hV.2.2.1 s hs)
  have hWuse : ∀ s < K, 0 ≤ roundUse a W s := by
    intro s hs
    exact sub_nonneg.mpr (hW.2.2.1 s hs)
  have hdate : ∀ s < K, lam * (roundUse a V s - roundUse a W s) ≤
      roundMarginal a g θ V s * (roundUse a V s - roundUse a W s) := by
    intro s hs
    by_cases hpos : 0 < roundUse a V s
    · rw [heq s hs hpos]
    · have hzero : roundUse a V s = 0 := le_antisymm (le_of_not_gt hpos) (hVuse s hs)
      rw [hzero]
      have hnonpos : 0 - roundUse a W s ≤ 0 := sub_nonpos.mpr (hWuse s hs)
      simpa using mul_le_mul_of_nonpos_right (hle s hs) hnonpos
  have hsumΔ : (∑ s ∈ Finset.range K, (roundUse a V s - roundUse a W s)) =
      R - roundTotalUse a K W := by
    rw [Finset.sum_sub_distrib]
    change roundTotalUse a K V - roundTotalUse a K W = _
    rw [hfull]
  have hbudget : 0 ≤ R - roundTotalUse a K W := by
    have := hW.2.2.2
    change roundTotalUse a K W ≤ R at this
    linarith
  have hweighted : 0 ≤ ∑ s ∈ Finset.range K, roundMarginal a g θ V s *
      (roundUse a V s - roundUse a W s) := by
    calc
      0 ≤ lam * (R - roundTotalUse a K W) := mul_nonneg hlam hbudget
      _ = ∑ s ∈ Finset.range K, lam * (roundUse a V s - roundUse a W s) := by
            rw [← hsumΔ, Finset.mul_sum]
      _ ≤ _ := Finset.sum_le_sum fun s hs => hdate s (Finset.mem_range.mp hs)
  have hstep : ∀ t < K, θ * (g ^ t * V t ^ (-(θ + 1)) * (V t - W t)) ≤
      g ^ t * (W t ^ (-θ) - V t ^ (-θ)) := by
    intro t ht
    have hVt : 0 < V t := hV.2.1 t ht
    have hWt : 0 < W t := hW.2.1 t ht
    have h := rpow_neg_tangent hθ hVt hWt
    have hmul := mul_le_mul_of_nonneg_left h (pow_nonneg hg0.le t)
    calc
      θ * (g ^ t * V t ^ (-(θ + 1)) * (V t - W t)) =
          g ^ t * (θ * (V t ^ (-(θ + 1)) * (V t - W t))) := by ring
      _ = g ^ t * (-(θ * V t ^ (-(θ + 1)) * (W t - V t))) := by ring
      _ ≤ g ^ t * (W t ^ (-θ) - V t ^ (-θ)) := hmul
  have htangent : θ * (∑ t ∈ Finset.range K,
      g ^ t * V t ^ (-(θ + 1)) * (V t - W t)) ≤
      roundLoss g θ K W - roundLoss g θ K V := by
    rw [Finset.mul_sum]
    calc
      (∑ t ∈ Finset.range K, θ * (g ^ t * V t ^ (-(θ + 1)) * (V t - W t))) ≤
          ∑ t ∈ Finset.range K, g ^ t * (W t ^ (-θ) - V t ^ (-θ)) :=
        Finset.sum_le_sum fun t ht => hstep t (Finset.mem_range.mp ht)
      _ = roundLoss g θ K W - roundLoss g θ K V := by
            unfold roundLoss
            rw [← Finset.sum_sub_distrib]
            apply Finset.sum_congr rfl
            intro t ht
            ring
  rw [← roundWeightedUse_eq_weightedCounts a g θ V W hV.1 hW.1] at htangent
  have hnonneg : 0 ≤ θ * (∑ s ∈ Finset.range K, roundMarginal a g θ V s *
      (roundUse a V s - roundUse a W s)) := mul_nonneg hθ.le hweighted
  linarith

/-! ### The discrete crossing -/

/-- The base appearing in the banned-prefix calculation. -/
noncomputable def roundBanB (a g θ : ℝ) : ℝ := g * a ^ θ

/-- A positive scalar multiple of the exchange-bracket increment after a banned
prefix.  Its sign is the sign of that increment. -/
noncomputable def roundBanD (a g θ : ℝ) (s : ℕ) : ℝ :=
  a ^ (θ + 1) * g * (roundBanB a g θ) ^ s -
    (1 - a) * geomSum (roundBanB a g θ) (s + 1)

@[simp] theorem roundBanD_zero (a g θ : ℝ) :
    roundBanD a g θ 0 = a + g * a ^ (θ + 1) - 1 := by
  simp [roundBanD, geomSum]
  ring

theorem roundBanD_succ (a g θ : ℝ) (s : ℕ) :
    roundBanD a g θ (s + 1) =
      roundBanB a g θ * roundBanD a g θ s - (1 - a) := by
  unfold roundBanD
  rw [geomSum_succ_eq (roundBanB a g θ) (s + 1)]
  simp only [pow_succ]
  ring

theorem roundBanB_pos {a g θ : ℝ} (ha0 : 0 < a) (hg0 : 0 < g) :
    0 < roundBanB a g θ :=
  mul_pos hg0 (Real.rpow_pos_of_pos ha0 θ)

theorem roundBanB_lt_one {a g θ : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hg0 : 0 < g) (hg1 : g < 1) (hθ : 0 < θ) : roundBanB a g θ < 1 := by
  have haθ : a ^ θ < 1 := Real.rpow_lt_one ha0.le ha1 hθ
  have haθ0 : 0 < a ^ θ := Real.rpow_pos_of_pos ha0 θ
  unfold roundBanB
  nlinarith [mul_pos hg0 haθ0]

/-- While the crossing sequence is nonnegative it drops by at least `1-a` per step. -/
theorem roundBanD_le_sub_of_nonneg {a g θ : ℝ}
    (hb1 : roundBanB a g θ < 1) (hD : ∀ s, 0 ≤ roundBanD a g θ s) (s : ℕ) :
    roundBanD a g θ s ≤ roundBanD a g θ 0 - (s : ℝ) * (1 - a) := by
  induction s with
  | zero => simp
  | succ s ih =>
      rw [roundBanD_succ]
      have hs := hD s
      push_cast
      nlinarith [mul_le_mul_of_nonneg_right (le_of_lt hb1) hs]

/-- In the ban regime the crossing sequence eventually becomes negative. -/
theorem exists_roundBanD_neg {a g θ : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hg0 : 0 < g) (hg1 : g < 1) (hθ : 0 < θ)
    : ∃ s, roundBanD a g θ s < 0 := by
  by_contra h
  push Not at h
  have hb1 := roundBanB_lt_one ha0 ha1 hg0 hg1 hθ
  obtain ⟨s, hs⟩ := exists_nat_gt (roundBanD a g θ 0 / (1 - a))
  have hbound := roundBanD_le_sub_of_nonneg hb1 h s
  have hpos : 0 < 1 - a := sub_pos.mpr ha1
  have hs' : roundBanD a g θ 0 < (s : ℝ) * (1 - a) := by
    have := (div_lt_iff₀ hpos).mp hs
    linarith
  have hneg : roundBanD a g θ s < 0 := by linarith
  exact (not_lt_of_ge (h s)) hneg

end TwoRates
end SafeAgents
