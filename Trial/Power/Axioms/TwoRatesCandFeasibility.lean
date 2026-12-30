import Trial.Power.Axioms.TwoRatesRounds

/-!
# Feasibility of the explicit no-ban candidate across the ban threshold

For at least two rounds, the only feasibility condition not already satisfied by
`roundCandV` is its date-zero step. This file proves that this step is equivalent to
`a + g * a ^ (θ + 1) ≤ 1`, including the boundary case.
-/

namespace SafeAgents.TwoRates

/-- The date-zero step of the no-ban candidate is equivalent to the non-strict
no-ban threshold. Unlike `roundCandV_step_zero`, this includes equality. -/
theorem roundCandV_step_zero_iff_threshold_le {a g θ : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hg0 : 0 < g) (hθ : 0 < θ) :
    a * roundC0 a g θ ≤ 1 ↔ a + g * a ^ (θ + 1) ≤ 1 := by
  have hq : 0 < θ + 1 := by linarith
  have hc0 : 0 < roundC0 a g θ := roundC0_pos ha1 hg0
  have hpos : 0 ≤ a * roundC0 a g θ := mul_nonneg ha0.le hc0.le
  rw [← Real.rpow_le_rpow_iff hpos zero_le_one hq]
  rw [Real.one_rpow, Real.mul_rpow ha0.le hc0.le, roundC0_pow ha1 hg0 hθ,
    mul_div_assoc', div_le_one (sub_pos.2 ha1)]
  constructor <;> intro h <;> nlinarith

/-- Every step of the no-ban candidate is feasible at or below the threshold.
The existing `roundCandV_step` assumes a strict inequality; this version also
handles the boundary. -/
theorem roundCandV_step_of_threshold_le {K : ℕ} {a g θ R : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hg0 : 0 < g) (hg1 : g < 1) (hθ : 0 < θ)
    (hcond : a + g * a ^ (θ + 1) ≤ 1) (hR : 0 < R) {t : ℕ} (ht : t < K) :
    a * roundCandV K a g θ R (t + 1) ≤ roundCandV K a g θ R t := by
  have hD : 0 < roundD K a g θ := roundD_pos ha0 ha1 hg0
  have hC : 0 < R / roundD K a g θ := div_pos hR hD
  have hk0 : 0 < roundK g θ := roundK_pos hg0
  have hk1 : roundK g θ < 1 := roundK_lt_one hg0 hg1 hθ
  have hac0 : a * roundC0 a g θ ≤ 1 :=
    (roundCandV_step_zero_iff_threshold_le ha0 ha1 hg0 hθ).2 hcond
  by_cases ht0 : t = 0
  · subst t
    by_cases hK1 : K = 1
    · subst K
      rw [roundCandV_eq_zero, mul_zero]
      exact hC.le
    · have hlt1 : 1 < K := by omega
      have hV1 : roundCandV K a g θ R 1 =
          roundC0 a g θ * (R / roundD K a g θ) := by
        rw [roundCandV_of_pos a g θ R hlt1 (by norm_num)]
        simp
      rw [roundCandV_zero_date a g θ R (by omega), hV1]
      calc
        a * (roundC0 a g θ * (R / roundD K a g θ)) =
            (a * roundC0 a g θ) * (R / roundD K a g θ) := by ring
        _ ≤ 1 * (R / roundD K a g θ) :=
          mul_le_mul_of_nonneg_right hac0 hC.le
        _ = R / roundD K a g θ := one_mul _
  · have ht1 : 1 ≤ t := by omega
    by_cases hnext : t + 1 < K
    · have hVt := roundCandV_of_pos a g θ R ht ht0
      have hVt1 := roundCandV_of_pos a g θ R hnext (by omega)
      rw [show t + 1 - 1 = t by omega] at hVt1
      rw [hVt, hVt1]
      have hpow : roundK g θ ^ t = roundK g θ ^ (t - 1) * roundK g θ := by
        have := pow_succ (roundK g θ) (t - 1)
        rwa [show t - 1 + 1 = t by omega] at this
      rw [hpow]
      have hak : a * roundK g θ ≤ 1 := by nlinarith
      have hfac : 0 ≤ roundC0 a g θ * (R / roundD K a g θ) *
          roundK g θ ^ (t - 1) := by
        have hc0 : 0 < roundC0 a g θ := roundC0_pos ha1 hg0
        positivity
      have h1 : (a * roundK g θ) *
          (roundC0 a g θ * (R / roundD K a g θ) * roundK g θ ^ (t - 1)) ≤
          1 * (roundC0 a g θ * (R / roundD K a g θ) * roundK g θ ^ (t - 1)) :=
        mul_le_mul_of_nonneg_right hak hfac
      calc
        a * (roundC0 a g θ * (R / roundD K a g θ) *
            (roundK g θ ^ (t - 1) * roundK g θ)) =
            (a * roundK g θ) * (roundC0 a g θ * (R / roundD K a g θ) *
              roundK g θ ^ (t - 1)) := by ring
        _ ≤ 1 * (roundC0 a g θ * (R / roundD K a g θ) *
              roundK g θ ^ (t - 1)) := h1
        _ = roundC0 a g θ * (R / roundD K a g θ) *
              roundK g θ ^ (t - 1) := by rw [one_mul]
    · have hKt1 : t + 1 = K := by omega
      rw [hKt1, roundCandV_eq_zero, mul_zero]
      exact (roundCandV_pos ha0 ha1 hg0 hR ht).le

/-- For `K ≥ 2`, the explicit no-ban profile is a feasible round plan exactly
when the non-strict no-ban threshold holds. In particular, it remains feasible
at equality, but not in a strict ban regime. -/
theorem roundCandV_plan_iff_threshold_le {K : ℕ} {a g θ R : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hg0 : 0 < g) (hg1 : g < 1) (hθ : 0 < θ)
    (hR : 0 < R) (hK : 2 ≤ K) :
    RoundPlan K a R (roundCandV K a g θ R) ↔ a + g * a ^ (θ + 1) ≤ 1 := by
  constructor
  · intro hplan
    have hstep := hplan.2.2.1 0 (by omega)
    have hV0 := roundCandV_zero_date (K := K) a g θ R (by omega)
    have hV1 : roundCandV K a g θ R 1 =
        roundC0 a g θ * (R / roundD K a g θ) := by
      rw [roundCandV_of_pos a g θ R (by omega) (by norm_num)]
      simp
    rw [hV0, hV1] at hstep
    have hC : 0 < R / roundD K a g θ :=
      div_pos hR (roundD_pos ha0 ha1 hg0)
    have hstep' : (a * roundC0 a g θ) * (R / roundD K a g θ) ≤
        1 * (R / roundD K a g θ) := by
      calc
        (a * roundC0 a g θ) * (R / roundD K a g θ) =
            a * (roundC0 a g θ * (R / roundD K a g θ)) := by ring
        _ ≤ R / roundD K a g θ := by simpa using hstep
        _ = 1 * (R / roundD K a g θ) := by ring
    have hac0 : a * roundC0 a g θ ≤ 1 :=
      le_of_mul_le_mul_right hstep' hC
    exact (roundCandV_step_zero_iff_threshold_le ha0 ha1 hg0 hθ).1 hac0
  · intro hcond
    refine ⟨roundCandV_eq_zero K a g θ R, ?_, ?_, ?_⟩
    · intro t ht
      exact roundCandV_pos ha0 ha1 hg0 hR ht
    · intro t ht
      exact roundCandV_step_of_threshold_le ha0 ha1 hg0 hg1 hθ hcond hR ht
    · change roundTotalUse a K (roundCandV K a g θ R) ≤ R
      rw [roundCandV_totalUse ha0 ha1 hg0 hR (by omega)]

/-- In a strict ban regime and with at least two rounds, the explicit no-ban
profile is not feasible: its date-zero step already fails. -/
theorem not_roundCandV_plan_of_strict_ban {K : ℕ} {a g θ R : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hg0 : 0 < g) (hg1 : g < 1) (hθ : 0 < θ)
    (hR : 0 < R) (hK : 2 ≤ K) (hban : 1 < a + g * a ^ (θ + 1)) :
    ¬ RoundPlan K a R (roundCandV K a g θ R) := by
  intro hplan
  have hle := (roundCandV_plan_iff_threshold_le ha0 ha1 hg0 hg1 hθ hR hK).1 hplan
  linarith

/-- The strict-ban obstruction is specific to `K ≥ 2`: in one round the same
explicit profile is feasible, independently of the ban threshold. -/
theorem roundCandV_plan_one_of_strict_ban {a g θ R : ℝ}
    (hθ : 0 < θ) (hR : 0 < R) (_hban : 1 < a + g * a ^ (θ + 1)) :
    RoundPlan 1 a R (roundCandV 1 a g θ R) :=
  (roundCandV_leastLoss_one hθ hR).1

/-- A concrete boundary example: `a = 3/4`, `g = 4/9`, `θ = 1` gives
`a + g * a ^ (θ + 1) = 1`, and the two-round no-ban profile is feasible. -/
theorem roundCandV_plan_boundary_example :
    RoundPlan 2 (3 / 4 : ℝ) 1 (roundCandV 2 (3 / 4 : ℝ) (4 / 9 : ℝ) 1 1) := by
  apply (roundCandV_plan_iff_threshold_le (K := 2) (a := (3 / 4 : ℝ))
    (g := (4 / 9 : ℝ)) (θ := (1 : ℝ)) (R := (1 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)).2
  norm_num [Real.rpow_two]

/-- A concrete strict-ban example: with `a = 3/4`, `g = 1/2`, `θ = 1`, the
threshold is `33/32 > 1`, and the two-round no-ban profile is infeasible. -/
theorem not_roundCandV_plan_strict_ban_example :
    ¬ RoundPlan 2 (3 / 4 : ℝ) 1 (roundCandV 2 (3 / 4 : ℝ) (1 / 2 : ℝ) 1 1) := by
  apply not_roundCandV_plan_of_strict_ban (K := 2) (a := (3 / 4 : ℝ))
    (g := (1 / 2 : ℝ)) (θ := (1 : ℝ)) (R := (1 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  norm_num [Real.rpow_two]

end SafeAgents.TwoRates
