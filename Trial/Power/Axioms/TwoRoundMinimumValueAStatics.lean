import Trial.Power.Axioms.TwoRoundMinimizerStatics
import Trial.Power.Axioms.TwoRatesFixedStateExistence
import Trial.Power.Axioms.TwoRatesOptimalDiscountEndpoints

/-!
# The two-round minimum value and its count-discount statics

The explicit fixed-stock minimiser also minimises over the initial count.  When
`0 < g < 1`, fixed-state existence identifies its value with the canonical
two-round optimal loss.  The merged canonical comparative statics then give
strict monotonicity of the explicit minimum value in the count discount `a`.
-/

namespace SafeAgents.TwoRates

open Set

/-- The fixed-state value is bounded by the loss of every feasible plan with
that initial state. -/
theorem roundFixedStateValue_le_roundLoss_of_plan {K : ℕ} {a R x g θ : ℝ}
    (ha : 0 < a) (hg : 0 < g) (hg1 : g < 1) (hθ : 0 < θ)
    {V : ℕ → ℝ} (hV : RoundPlanFrom K a R x V) :
    roundFixedStateValue K a R x g θ ≤ roundLoss g θ K V := by
  obtain ⟨W, hW⟩ := exists_roundLeastLossFrom_of_feasible ha hg hg1 hθ hV
  rw [roundFixedStateValue_eq hW]
  exact hW.2 V hV

/-- At two rounds, minimising the fixed-state value over the initial count gives
exactly the canonical optimal loss. -/
theorem twoRoundMinimumValue_eq_roundOptimalLoss {a R g θ : ℝ}
    (ha : 0 < a) (ha1 : a < 1) (hg : 0 < g) (hg1 : g < 1)
    (hθ : 0 < θ) (hR : 0 < R) :
    twoRoundMinimumValue a R g θ = roundOptimalLoss 2 a g θ R := by
  let x := twoRoundMinimizer a R g θ
  let W := roundOptimalPlan 2 a g θ R
  have hx : x ∈ Ioo 0 R :=
    ⟨twoRoundMinimizer_pos ha ha1 hg hθ hR,
      twoRoundMinimizer_lt_stock ha ha1 hg hθ hR⟩
  have hmin : IsMinOn (fun y => roundFixedStateValue 2 a R y g θ) (Ioo 0 R) x :=
    twoRoundMinimizer_isMinOn ha ha1 hg hθ hR
  have hxvalue : roundFixedStateValue 2 a R x g θ = twoRoundMinimumValue a R g θ :=
    roundFixedStateValue_two_minimizer ha ha1 hg hθ hR
  have hopt := roundOptimalPlan_leastLoss (K := 2) (a := a) (g := g) (θ := θ)
    (R := R) ha ha1 hg hg1 hθ hR (by omega)
  have hWplan : RoundPlan 2 a R W := hopt.1
  have hWfrom : RoundPlanFrom 2 a R (W 0) W := ⟨hWplan, rfl⟩
  have hWpos : 0 < W 0 := hWplan.2.1 0 (by omega)
  have hWlt : W 0 < R :=
    (roundPlanFrom_totalUse_gt (V := W) ha1 (by omega) hWfrom).trans_le
      hWplan.2.2.2
  have hmin_le : twoRoundMinimumValue a R g θ ≤ roundOptimalLoss 2 a g θ R := by
    rw [← hxvalue]
    exact ((isMinOn_iff.mp hmin) (W 0) ⟨hWpos, hWlt⟩).trans
      (roundFixedStateValue_le_roundLoss_of_plan ha hg hg1 hθ hWfrom)
  obtain ⟨U, hU⟩ := (exists_roundPlanFrom_ge_two_iff_of_lt_one
    (K := 2) (a := a) (R := R) (x := x) ha1 (by omega)).2 hx
  obtain ⟨V, hV⟩ := exists_roundLeastLossFrom_of_feasible ha hg hg1 hθ hU
  have hopt_le : roundOptimalLoss 2 a g θ R ≤ twoRoundMinimumValue a R g θ := by
    rw [← hxvalue, roundFixedStateValue_eq hV]
    exact hopt.2 V hV.1.1
  exact le_antisymm hmin_le hopt_le

/-- Increasing the count discount strictly decreases the explicit two-round
minimum value, including across a change of minimiser regime. -/
theorem twoRoundMinimumValue_lt_of_a_lt {a b R g θ : ℝ}
    (ha : 0 < a) (hab : a < b) (hb1 : b < 1)
    (hg : 0 < g) (hg1 : g < 1) (hθ : 0 < θ) (hR : 0 < R) :
    twoRoundMinimumValue b R g θ < twoRoundMinimumValue a R g θ := by
  have ha1 : a < 1 := hab.trans hb1
  have hb : 0 < b := ha.trans hab
  rw [twoRoundMinimumValue_eq_roundOptimalLoss ha ha1 hg hg1 hθ hR,
    twoRoundMinimumValue_eq_roundOptimalLoss hb hb1 hg hg1 hθ hR]
  exact roundOptimalLoss_lt_of_a_lt ha hab hb1 hg hg1 hθ hR (by omega)

end SafeAgents.TwoRates
