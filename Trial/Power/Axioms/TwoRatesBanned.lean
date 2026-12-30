import Trial.Power.Axioms.TwoRatesRounds

/-!
# The banned-start regime for Theorem C in rounds

`notes/two-rates.md`, Section 6. A dual least-loss certificate in terms of the cumulative
marginal values `roundMarginal`, and the discrete crossing `roundBanD` that determines the
initial ban. The least-loss plan is the variational comparison object of `TwoRatesRounds.lean`
(what the metric itself rewards), not a rule for the robot:
* `roundMarginal`: the discounted marginal value of one more unit used at date `s`, without the
  factor `θ`; its increments are the exchange brackets (`roundBracket_eq_roundMarginal_sub`).
* `roundWeightedUse_eq_weightedCounts`: summation by parts, relating the weighted uses to the
  weighted counts.
* `roundLeastLoss_of_roundMarginal_le`, `roundLeastLoss_of_initialBan_brackets`: if all cumulative
  marginal values are at most `lam`, with equality at every date where `V` uses stock, and `V`
  uses the whole budget, then `V` is least-loss; in particular a plan with an initial zero-use
  prefix, nonnegative brackets on the prefix and zero brackets on its active tail is least-loss.
* `roundBanB`: the base `g a^θ`; `roundBanD`: a multiple of the exchange-bracket increment after
  a banned prefix, with `roundBanD s + 1 = b * roundBanD s − (1 − a)` and
  `roundBanD 0 = a + g a^(θ+1) − 1`; `exists_roundBanD_crossing`: in the ban regime there is a
  first negative crossing index.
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
budget, then `V` is least-loss. -/
theorem roundLeastLoss_of_roundMarginal_le {K : ℕ} {a R g θ lam : ℝ} {V : ℕ → ℝ}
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

/-- The crossing sequence has an explicit fixed-point form. -/
theorem roundBanD_add_const {a g θ : ℝ} (hb1 : roundBanB a g θ < 1) (s : ℕ) :
    roundBanD a g θ s + (1 - a) / (1 - roundBanB a g θ) =
      (roundBanB a g θ) ^ s *
        (roundBanD a g θ 0 + (1 - a) / (1 - roundBanB a g θ)) := by
  have hbne : 1 - roundBanB a g θ ≠ 0 := ne_of_gt (sub_pos.mpr hb1)
  induction s with
  | zero => simp
  | succ s ih =>
      rw [roundBanD_succ]
      calc
        roundBanB a g θ * roundBanD a g θ s - (1 - a) +
            (1 - a) / (1 - roundBanB a g θ) =
            roundBanB a g θ * (roundBanD a g θ s +
              (1 - a) / (1 - roundBanB a g θ)) := by
                field_simp [hbne]
                ring
        _ = roundBanB a g θ * ((roundBanB a g θ) ^ s *
              (roundBanD a g θ 0 + (1 - a) / (1 - roundBanB a g θ))) := by rw [ih]
        _ = (roundBanB a g θ) ^ (s + 1) *
              (roundBanD a g θ 0 + (1 - a) / (1 - roundBanB a g θ)) := by
                rw [pow_succ]
                ring

theorem roundBanD_succ_lt_of_nonneg {a g θ : ℝ} {s : ℕ}
    (ha1 : a < 1) (hb1 : roundBanB a g θ < 1)
    (hs : 0 ≤ roundBanD a g θ s) :
    roundBanD a g θ (s + 1) < roundBanD a g θ s := by
  rw [roundBanD_succ]
  have hmul := mul_le_mul_of_nonneg_right (le_of_lt hb1) hs
  have ha : 0 < 1 - a := sub_pos.mpr ha1
  nlinarith

theorem roundBanD_succ_neg_of_neg {a g θ : ℝ} {s : ℕ}
    (ha1 : a < 1) (hb0 : 0 < roundBanB a g θ)
    (hs : roundBanD a g θ s < 0) : roundBanD a g θ (s + 1) < 0 := by
  rw [roundBanD_succ]
  have hmul : roundBanB a g θ * roundBanD a g θ s < 0 := mul_neg_of_pos_of_neg hb0 hs
  have ha : 0 < 1 - a := sub_pos.mpr ha1
  linarith

/-- The first negative crossing index, with all earlier terms nonnegative. -/
theorem exists_roundBanD_crossing {a g θ : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hg0 : 0 < g) (hg1 : g < 1) (hθ : 0 < θ) :
    ∃ s, roundBanD a g θ s < 0 ∧ ∀ j < s, 0 ≤ roundBanD a g θ j := by
  have hex : ∃ s, roundBanD a g θ s < 0 :=
    exists_roundBanD_neg ha0 ha1 hg0 hg1 hθ
  let s := Nat.find hex
  refine ⟨s, Nat.find_spec hex, ?_⟩
  intro j hj
  exact le_of_not_gt (Nat.find_min hex hj)

/-- Nonnegative exchange brackets make the cumulative marginal values monotone. -/
theorem roundMarginal_le_of_bracket_nonneg {a g θ : ℝ} {V : ℕ → ℝ} {s t : ℕ}
    (hts : t ≤ s) (h : ∀ j, t ≤ j → j < s → 0 ≤ roundBracket a g θ j V) :
    roundMarginal a g θ V t ≤ roundMarginal a g θ V s := by
  induction s, hts using Nat.le_induction with
  | base => exact le_rfl
  | succ s hts ih =>
      have hstep : roundMarginal a g θ V s ≤ roundMarginal a g θ V (s + 1) := by
        have hj := h s (by omega) (by omega)
        rw [roundBracket_eq_roundMarginal_sub] at hj
        exact sub_nonneg.mp hj
      exact (ih fun j hj1 hj2 => h j hj1 (by omega)).trans hstep

/-- A plan with an initial zero-use prefix, nonnegative brackets on that prefix,
and zero brackets on its active tail satisfies the dual certificate. -/
theorem roundLeastLoss_of_initialBan_brackets {K : ℕ} {a R g θ : ℝ} {V : ℕ → ℝ}
    (hV : RoundPlan K a R V) (ha0 : 0 < a) (hg0 : 0 < g) (hθ : 0 < θ)
    (hfull : roundTotalUse a K V = R) {s : ℕ} (hsK : s < K)
    (husezero : ∀ t < s, roundUse a V t = 0)
    (hprefix : ∀ t < s, 0 ≤ roundBracket a g θ t V)
    (htail : ∀ t, s ≤ t → t + 1 < K → roundBracket a g θ t V = 0) :
    ∀ W : ℕ → ℝ, RoundPlan K a R W → roundLoss g θ K V ≤ roundLoss g θ K W := by
  let lam := roundMarginal a g θ V s
  have hlam : 0 ≤ lam := by
    unfold lam roundMarginal
    apply Finset.sum_nonneg
    intro t ht
    have hts : t < s + 1 := Finset.mem_range.mp ht
    have htK : t < K := by omega
    exact mul_nonneg
      (mul_nonneg (pow_nonneg hg0.le t) (pow_nonneg ha0.le (s - t)))
      (Real.rpow_pos_of_pos (hV.2.1 t htK) _).le
  have htail_eq : ∀ t, s ≤ t → t < K → roundMarginal a g θ V t = lam := by
    intro t hst htK
    induction t, hst using Nat.le_induction with
    | base => rfl
    | succ t hst ih =>
        have hb := htail t (by omega) (by omega)
        rw [roundBracket_eq_roundMarginal_sub] at hb
        have hi := ih (by omega)
        dsimp [lam]
        linarith
  apply roundLeastLoss_of_roundMarginal_le hV hθ hg0 hlam hfull
  · intro t htK
    by_cases hts : s ≤ t
    · rw [htail_eq t hts htK]
    · have hts' : t ≤ s := by omega
      have hle := roundMarginal_le_of_bracket_nonneg (a := a) (g := g) (θ := θ)
        (V := V) hts' (fun j hj1 hj2 => hprefix j (by omega))
      exact hle.trans_eq (htail_eq s le_rfl hsK)
  · intro t htK huse
    by_cases hts : s ≤ t
    · exact htail_eq t hts htK
    · have : t < s := by omega
      rw [husezero t this] at huse
      exact (lt_irrefl 0 huse).elim

/-! ### Explicit banned-prefix quantities -/

/-- `e = a*b = g*a^(θ+1)`, used in the first active ratio. -/
noncomputable def roundBanE (a g θ : ℝ) : ℝ := a * roundBanB a g θ

/-- The banned-prefix sum `H_s = a^s * ∑_{j=0}^s b^j`. -/
noncomputable def roundBanH (a g θ : ℝ) (s : ℕ) : ℝ :=
  a ^ s * geomSum (roundBanB a g θ) (s + 1)

/-- The ratio `V_(s+1)/V_s` at the first active date. -/
noncomputable def roundBanC (a g θ : ℝ) (s : ℕ) : ℝ :=
  (g * (roundBanE a g θ) ^ s / ((1 - a) * roundBanH a g θ s)) ^ (1 / (θ + 1))

theorem roundBanE_eq {a g θ : ℝ} (ha0 : 0 < a) :
    roundBanE a g θ = g * a ^ (θ + 1) := by
  unfold roundBanE roundBanB
  rw [Real.rpow_add ha0, Real.rpow_one]
  ring

theorem roundBanE_pos {a g θ : ℝ} (ha0 : 0 < a) (hg0 : 0 < g) :
    0 < roundBanE a g θ :=
  mul_pos ha0 (roundBanB_pos ha0 hg0)

theorem roundBanH_pos {a g θ : ℝ} (ha0 : 0 < a) (hg0 : 0 < g) (s : ℕ) :
    0 < roundBanH a g θ s := by
  have hb0 := roundBanB_pos (a := a) (g := g) (θ := θ) ha0 hg0
  have hsum : 0 < geomSum (roundBanB a g θ) (s + 1) := by
    rw [geomSum_succ]
    have hpow : 0 < (roundBanB a g θ) ^ s := pow_pos hb0 s
    have hnonneg := geomSum_nonneg hb0.le s
    linarith
  exact mul_pos (pow_pos ha0 s) hsum

theorem roundBanC_pos {a g θ : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hg0 : 0 < g) (s : ℕ) : 0 < roundBanC a g θ s := by
  apply Real.rpow_pos_of_pos
  apply div_pos
  · exact mul_pos hg0 (pow_pos (roundBanE_pos ha0 hg0) s)
  · exact mul_pos (sub_pos.mpr ha1) (roundBanH_pos ha0 hg0 s)

theorem roundBanC_pow {a g θ : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hg0 : 0 < g) (hθ : 0 < θ) (s : ℕ) :
    roundBanC a g θ s ^ (θ + 1) =
      g * (roundBanE a g θ) ^ s / ((1 - a) * roundBanH a g θ s) := by
  have hbase : 0 < g * (roundBanE a g θ) ^ s / ((1 - a) * roundBanH a g θ s) := by
    apply div_pos
    · exact mul_pos hg0 (pow_pos (roundBanE_pos ha0 hg0) s)
    · exact mul_pos (sub_pos.mpr ha1) (roundBanH_pos ha0 hg0 s)
  unfold roundBanC
  rw [← Real.rpow_mul hbase.le]
  have h : 1 / (θ + 1) * (θ + 1) = 1 := by field_simp
  rw [h, Real.rpow_one]

theorem roundBanC_inv_pow {a g θ : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hg0 : 0 < g) (hθ : 0 < θ) (s : ℕ) :
    roundBanC a g θ s ^ (-(θ + 1)) =
      ((1 - a) * roundBanH a g θ s) / (g * (roundBanE a g θ) ^ s) := by
  have hbase : 0 < g * (roundBanE a g θ) ^ s / ((1 - a) * roundBanH a g θ s) := by
    apply div_pos
    · exact mul_pos hg0 (pow_pos (roundBanE_pos ha0 hg0) s)
    · exact mul_pos (sub_pos.mpr ha1) (roundBanH_pos ha0 hg0 s)
  unfold roundBanC
  rw [← Real.rpow_mul hbase.le]
  have h : 1 / (θ + 1) * (-(θ + 1)) = -1 := by field_simp
  rw [h, Real.rpow_neg_one, inv_div]

/-- The increment of `H` is a positive multiple of the crossing sequence. -/
theorem roundBanH_succ_sub {a g θ : ℝ} (ha0 : 0 < a) (s : ℕ) :
    roundBanH a g θ (s + 1) - roundBanH a g θ s =
      a ^ s * roundBanD a g θ s := by
  have hA : a ^ (θ + 1) * g = a * roundBanB a g θ := by
    calc
      a ^ (θ + 1) * g = g * a ^ (θ + 1) := by ring
      _ = roundBanE a g θ := (roundBanE_eq ha0).symm
      _ = a * roundBanB a g θ := rfl
  unfold roundBanH roundBanD
  rw [geomSum_succ (roundBanB a g θ) (s + 1)]
  simp only [pow_succ]
  rw [hA]
  ring

end TwoRates
end SafeAgents
