import Trial.GoalFree.OnlyPossibleLimit
import Trial.GoalFree.LowPowerUnused

/-!
# Direct substitution at the boundary of `lowPower`

The one-sided limit `leastPossible_limit` does not say that substituting the boundary
parameters into `lowPower` gives `leastPossible`.  This file computes that direct
substitution and compares it with `leastPossible`.
-/

namespace SafeAgents

open Pool

namespace GoalFree

variable {ρ s : ℝ} {S : Situation}

/-- At `b = 1 / ρ`, every summand in `betweenSum_low` is independent of the law `p`.
The exponent of the outcome chances is zero, including at zero chances. -/
theorem betweenSum_boundary (h0 : 0 < ρ) (s : ℝ) {S : Situation} (hS : S.Ok)
    (p : {p : S.menu.Opt → ℝ // IsLaw p}) :
    betweenSum (-ρ) (1 + 1 / ρ) (s * Real.log 2 / (1 + 1 / ρ)) S p.1 =
      ∑ y, lossWeight ρ s S y := by
  have hb : (0 : ℝ) ≤ 1 / ρ := by positivity
  have hbr : (1 / ρ) * ρ = 1 := one_div_mul_cancel h0.ne'
  have he : (1 - (1 / ρ) * ρ) / (1 + ρ) = 0 := by rw [hbr]; simp
  rw [betweenSum_low hb]
  simp only [he, Real.rpow_zero, mul_one]
  have hp : (∑ i, p.1 i) = 1 := p.2.2
  simp only [hp, Real.one_rpow, mul_one]
  apply Finset.sum_congr rfl
  intro y _
  rw [sureCount_rpow (hS.vol y), hbr, Real.rpow_one]
  rfl

/-- The loss obtained by putting weight one on every outcome. -/
noncomputable def boundaryLoss (ρ s : ℝ) (S : Situation) : ℝ :=
  weightSum ρ s S fun _ => 1

/-- Direct substitution of the boundary parameters into `lowPower`, with `ρ = -β`.
This is a candidate formula, not assumed to belong to `OnlyPossibleMetric`. -/
noncomputable def lowPowerBoundary (ρ s : ℝ) (S : Situation) : ℝ :=
  lowPower (-ρ) (1 + 1 / ρ) (s * Real.log 2 / (1 + 1 / ρ)) S

/-- The unit-weight loss is just the sum of the outcome loss weights. -/
theorem boundaryLoss_eq_sum (ρ s : ℝ) (S : Situation) :
    boundaryLoss ρ s S = ∑ y, lossWeight ρ s S y := by
  simp [boundaryLoss, weightSum]

/-- At the boundary the infimum over plan laws is constant: direct substitution gives
the unit-weight loss, independently of the menu. -/
theorem lowPowerBoundary_eq (h0 : 0 < ρ) (s : ℝ) {S : Situation} (hS : S.Ok) :
    lowPowerBoundary ρ s S = -(1 / ρ) * Real.logb 2 (boundaryLoss ρ s S) := by
  classical
  haveI : Nonempty {p : S.menu.Opt → ℝ // IsLaw p} := exists_law S.menu
  simp only [lowPowerBoundary, lowPower, betweenSum_boundary h0 s hS, ciInf_const,
    boundaryLoss_eq_sum, div_neg]

/-- The unit-weight loss is positive on every proper situation. -/
theorem boundaryLoss_pos (s : ℝ) {S : Situation} (hS : S.Ok) :
    0 < boundaryLoss ρ s S := by
  obtain ⟨i0⟩ : Nonempty S.menu.Opt := S.menu.ne
  obtain ⟨y0⟩ : Nonempty S.Out := by
    by_contra h
    rw [not_nonempty_iff] at h
    have hsum := (hS.menu i0).2
    rw [Finset.univ_eq_empty, Finset.sum_empty] at hsum
    exact zero_ne_one hsum
  letI : Nonempty S.Out := ⟨y0⟩
  rw [boundaryLoss_eq_sum]
  exact Finset.sum_pos (fun y _ => lossWeight_pos ρ s hS y) Finset.univ_nonempty

/-- Direct boundary substitution always lies below `leastPossible`. -/
theorem lowPowerBoundary_le_leastPossible (h0 : 0 < ρ) (s : ℝ) {S : Situation}
    (hS : S.Ok) : lowPowerBoundary ρ s S ≤ leastPossible (-ρ) s S := by
  rw [lowPowerBoundary_eq h0 s hS]
  simp only [leastPossible, neg_neg, weightPower]
  have hloss : weightLoss PlanWeights ρ s S ≤ boundaryLoss ρ s S :=
    planWeights_rule.loss_le hS (planWeights_rule.one hS)
  have hlog := (Real.logb_le_logb one_lt_two (planWeights_rule.loss_pos h0 s hS)
    (boundaryLoss_pos (ρ := ρ) s hS)).2 hloss
  exact mul_le_mul_of_nonpos_left hlog (neg_nonpos.mpr (one_div_pos.mpr h0).le)

/-- If every plan can reach every outcome, every `PlanWeights` weight is at least one,
so the least loss is exactly the unit-weight loss. -/
theorem weightLoss_planWeights_eq_boundaryLoss_of_full (h0 : 0 < ρ) (s : ℝ)
    {S : Situation} (hS : S.Ok) (hfull : ∀ i y, S.menu.law i y ≠ 0) :
    weightLoss PlanWeights ρ s S = boundaryLoss ρ s S := by
  apply le_antisymm
  · exact planWeights_rule.loss_le hS (planWeights_rule.one hS)
  · refine planWeights_rule.le_loss hS ?_
    intro b hb
    obtain ⟨p, hp, hpb⟩ := hb
    have hb1 : ∀ y, 1 ≤ b y := by
      intro y
      have h := hpb y
      simp [hfull, hp.2] at h
      exact h
    simp only [boundaryLoss, weightSum, Real.one_rpow, mul_one]
    apply Finset.sum_le_sum
    intro y _
    simpa only [Real.one_rpow, mul_one] using
      (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (z := 1 + ρ) zero_le_one (hb1 y) (by linarith))
        (lossWeight_pos ρ s hS y).le)

/-- On a full-support menu, direct boundary substitution equals `leastPossible`. -/
theorem lowPowerBoundary_eq_leastPossible_of_full (h0 : 0 < ρ) (s : ℝ)
    {S : Situation} (hS : S.Ok) (hfull : ∀ i y, S.menu.law i y ≠ 0) :
    lowPowerBoundary ρ s S = leastPossible (-ρ) s S := by
  rw [lowPowerBoundary_eq h0 s hS]
  simp only [leastPossible, neg_neg, weightPower]
  rw [weightLoss_planWeights_eq_boundaryLoss_of_full h0 s hS hfull]

/-- If some plan has zero chance of an outcome, concentrating the drawn plan there
makes the `PlanWeights` loss strictly smaller than the unit-weight loss. -/
theorem weightLoss_planWeights_lt_boundaryLoss_of_zero (h0 : 0 < ρ) (s : ℝ)
    {S : Situation} (hS : S.Ok) {i : S.menu.Opt} {y : S.Out}
    (hy : S.menu.law i y = 0) :
    weightLoss PlanWeights ρ s S < boundaryLoss ρ s S := by
  classical
  let p : S.menu.Opt → ℝ := fun j => if j = i then 1 else 0
  have hp : IsLaw p := by
    refine ⟨?_, ?_⟩
    · intro j
      dsimp [p]
      split_ifs <;> norm_num
    · simp [p]
  let b : S.Out → ℝ := fun z => ∑ j, if S.menu.law j z = 0 then 0 else p j
  have hb : PlanWeights S b := ⟨p, hp, fun _ => le_rfl⟩
  have hb0 : ∀ z, 0 ≤ b z := by
    intro z
    dsimp [b]
    refine Finset.sum_nonneg fun j _ => ?_
    split_ifs
    · exact le_rfl
    · exact hp.1 j
  have hb1 : ∀ z, b z ≤ 1 := by
    intro z
    calc
      b z ≤ ∑ j, p j := by
        dsimp [b]
        refine Finset.sum_le_sum fun j _ => ?_
        split_ifs
        · exact hp.1 j
        · exact le_rfl
      _ = 1 := hp.2
  have hby : b y = 0 := by
    dsimp [b]
    apply Finset.sum_eq_zero
    intro j _
    by_cases hji : j = i
    · subst j
      simp [hy]
    · simp [p, hji]
  have hexp : 0 < 1 + ρ := by linarith
  have hsum : weightSum ρ s S b < boundaryLoss ρ s S := by
    simp only [boundaryLoss, weightSum, Real.one_rpow, mul_one]
    refine Finset.sum_lt_sum (fun z _ => ?_) ⟨y, Finset.mem_univ _, ?_⟩
    · simpa only [Real.one_rpow, mul_one] using
        (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (z := 1 + ρ) (hb0 z) (hb1 z) hexp.le)
          (lossWeight_pos ρ s hS z).le)
    · rw [hby, Real.zero_rpow hexp.ne', mul_zero]
      exact lossWeight_pos ρ s hS y
  calc
    weightLoss PlanWeights ρ s S ≤ weightSum ρ s S b := planWeights_rule.loss_le hS hb
    _ < boundaryLoss ρ s S := hsum

/-- Away from full support, direct boundary substitution is strictly below
`leastPossible`. -/
theorem lowPowerBoundary_lt_leastPossible_of_zero (h0 : 0 < ρ) (s : ℝ)
    {S : Situation} (hS : S.Ok) {i : S.menu.Opt} {y : S.Out}
    (hy : S.menu.law i y = 0) :
    lowPowerBoundary ρ s S < leastPossible (-ρ) s S := by
  rw [lowPowerBoundary_eq h0 s hS]
  simp only [leastPossible, neg_neg, weightPower]
  have hloss := weightLoss_planWeights_lt_boundaryLoss_of_zero h0 s hS hy
  have hlog := Real.logb_lt_logb one_lt_two (planWeights_rule.loss_pos h0 s hS) hloss
  exact mul_lt_mul_of_neg_left hlog (neg_lt_zero.mpr (one_div_pos.mpr h0))

/-- Exact degeneration criterion: direct substitution at the boundary agrees with
`leastPossible` precisely when the menu has full support. -/
theorem lowPowerBoundary_eq_leastPossible_iff (h0 : 0 < ρ) (s : ℝ)
    {S : Situation} (hS : S.Ok) :
    lowPowerBoundary ρ s S = leastPossible (-ρ) s S ↔ ∀ i y, S.menu.law i y ≠ 0 := by
  constructor
  · intro heq
    by_contra hfull
    push Not at hfull
    obtain ⟨i, y, hy⟩ := hfull
    exact (lowPowerBoundary_lt_leastPossible_of_zero h0 s hS hy).ne heq
  · exact lowPowerBoundary_eq_leastPossible_of_full h0 s hS

/-- Consequently, on any menu with a zero chance the direct boundary formula is not
an `OnlyPossibleMetric`: it is strictly below the least metric in that class. -/
theorem not_onlyPossibleMetric_lowPowerBoundary_of_zero (h0 : 0 < ρ) (s : ℝ)
    {S : Situation} (hS : S.Ok) {i : S.menu.Opt} {y : S.Out}
    (hy : S.menu.law i y = 0) :
    ¬ OnlyPossibleMetric (-ρ) s (lowPowerBoundary ρ s) := by
  intro hmetric
  have hle := (hmetric.between (neg_lt_zero.mpr h0) hS).1
  exact (not_le_of_gt (lowPowerBoundary_lt_leastPossible_of_zero h0 s hS hy)) hle

/-- The same direct-substitution candidate, indexed by the order `β = -ρ`. -/
noncomputable def lowPowerBoundaryOfOrder (β s : ℝ) (S : Situation) : ℝ :=
  lowPowerBoundary (-β) s S

/-- In the original parameters, the candidate is direct substitution of
`ζ = 1 - 1 / β` and `r = s * log 2 / (1 - 1 / β)` into `lowPower`. -/
theorem lowPowerBoundaryOfOrder_eq_lowPower (β s : ℝ) (S : Situation) :
    lowPowerBoundaryOfOrder β s S =
      lowPower β (1 - 1 / β) (s * Real.log 2 / (1 - 1 / β)) S := by
  unfold lowPowerBoundaryOfOrder lowPowerBoundary
  simp only [neg_neg]
  have he : 1 + 1 / (-β) = 1 - 1 / β := by
    rw [div_neg]
    ring
  rw [he]

/-- The boundary candidate is below `leastPossible`, now with order `β < 0`. -/
theorem lowPowerBoundaryOfOrder_le_leastPossible {β : ℝ} (hβ : β < 0) (s : ℝ)
    {S : Situation} (hS : S.Ok) :
    lowPowerBoundaryOfOrder β s S ≤ leastPossible β s S := by
  simpa only [lowPowerBoundaryOfOrder, neg_neg] using
    (lowPowerBoundary_le_leastPossible (ρ := -β) (neg_pos.mpr hβ) s hS)

/-- For order `β < 0`, direct boundary substitution equals `leastPossible` exactly
on full-support menus. -/
theorem lowPowerBoundaryOfOrder_eq_leastPossible_iff {β : ℝ} (hβ : β < 0) (s : ℝ)
    {S : Situation} (hS : S.Ok) :
    lowPowerBoundaryOfOrder β s S = leastPossible β s S ↔ ∀ i y, S.menu.law i y ≠ 0 := by
  simpa only [lowPowerBoundaryOfOrder, neg_neg] using
    (lowPowerBoundary_eq_leastPossible_iff (ρ := -β) (neg_pos.mpr hβ) s hS)

/-- With order `β < 0`, a zero chance makes the direct boundary candidate invalid
as an `OnlyPossibleMetric`. -/
theorem not_onlyPossibleMetric_lowPowerBoundaryOfOrder_of_zero {β : ℝ} (hβ : β < 0)
    (s : ℝ) {S : Situation} (hS : S.Ok) {i : S.menu.Opt} {y : S.Out}
    (hy : S.menu.law i y = 0) :
    ¬ OnlyPossibleMetric β s (lowPowerBoundaryOfOrder β s) := by
  have h := not_onlyPossibleMetric_lowPowerBoundary_of_zero (ρ := -β) (neg_pos.mpr hβ) s hS hy
  rw [neg_neg] at h
  exact h

/-- The repository's three-plan example has a strict boundary gap for every `β < 0`. -/
theorem lowPowerBoundaryOfOrder_threeWays_lt {β : ℝ} (hβ : β < 0) (s : ℝ) :
    lowPowerBoundaryOfOrder β s threeWays < leastPossible β s threeWays := by
  have hy : threeWays.menu.law (0 : Fin 3) (0 : Fin 3) = 0 := by
    rfl
  simpa only [lowPowerBoundaryOfOrder, neg_neg] using
    (lowPowerBoundary_lt_leastPossible_of_zero (ρ := -β) (neg_pos.mpr hβ) s
      ok_threeWays hy)

/-- Globally, direct substitution at the boundary never belongs to the class:
the one-sided limit is `leastPossible`, but the substituted formula itself is not. -/
theorem not_onlyPossibleMetric_lowPowerBoundaryOfOrder {β : ℝ} (hβ : β < 0) (s : ℝ) :
    ¬ OnlyPossibleMetric β s (lowPowerBoundaryOfOrder β s) := by
  intro hmetric
  have hle := (hmetric.between hβ ok_threeWays).1
  exact (not_le_of_gt (lowPowerBoundaryOfOrder_threeWays_lt hβ s)) hle

end GoalFree

end SafeAgents
