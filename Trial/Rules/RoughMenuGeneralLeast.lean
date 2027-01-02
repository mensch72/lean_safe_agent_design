import Trial.Rules.RoughPaceCollapse
import Trial.Rules.RoughCapThreeSharpBudget

/-!
# General action-budget bounds from the sharp menu constant

The sharp universal menu constant gives an upper bound for every action budget.
The existing two-action witnesses give the matching lower bound whenever that
constant is at most `1 + 2β`.  No equality with `max (1 + 2β) (sharpMenuConstant …)`
is asserted in the opposite regime: a dynamic realization lower bound would be
needed for that additional claim.
-/

namespace SafeAgents.Rough.MenuGeneralM7

open Hierarchy Constrained OpenHier Finset
open SafeAgents.Rough.Cap3.SharpBudget
open SafeAgents.Rough.FiniteMenuCap
open SafeAgents.Rough.LeastInfimum

/-- The canonical pace obtained from the sharp menu constant at the metric's tilt ratio. -/
noncomputable def sharpMenuPace (m : MetricPar) (K : ℕ) : ℝ :=
  meanPace m.β (sharpMenuConstant K (m.β / m.η))

/-- The sharp-menu pace is definitionally the proposed maximum of the two factors. -/
lemma sharpMenuPace_eq_max (m : MetricPar) (K : ℕ) :
    sharpMenuPace m K = max (1 + 2 * m.β) (sharpMenuConstant K (m.β / m.η)) :=
  rfl

/-- The sharp-menu pace equals the self-pace exactly when the menu constant is dominated. -/
lemma sharpMenuPace_eq_selfPace_iff (m : MetricPar) (K : ℕ) :
    sharpMenuPace m K = 1 + 2 * m.β ↔
      sharpMenuConstant K (m.β / m.η) ≤ 1 + 2 * m.β := by
  rw [sharpMenuPace_eq_max]
  constructor
  · intro h
    have hc := le_max_right (1 + 2 * m.β) (sharpMenuConstant K (m.β / m.η))
    rwa [h] at hc
  · intro h
    exact max_eq_left h

/-- The sharp menu constant gives valid level and power bounds for every `K`-action budget. -/
theorem sharpMenu_evenBoundsAtMost {m : MetricPar} {K : ℕ} {ε₀ : ℝ}
    (hK : 0 < K) (hξ : 0 < m.ξ) (hη : 0 < m.η) (hβ : 0 ≤ m.β) (h0 : 0 ≤ ε₀)
    (hs : 1 ≤ m.β / m.η) :
    EvenBoundsAtMost m K ε₀ (fun n => sharpMenuPace m K ^ n * ε₀)
      (pacedPower m.β (sharpMenuPace m K) ε₀) := by
  unfold sharpMenuPace
  exact evenBoundsAtMost_meanPace hξ hη hβ h0
    (one_le_sharpMenuConstant hK hs)
    (fun Ar => universalMenuBound_sharpMenuConstant (K := K) hs Ar)

/-- The exact least sequences lie between the universal two-action lower bound and
the sharp-menu upper bound.  This is a sandwich, not an equality at the upper endpoint. -/
theorem leastInf_sharpMenu_sandwich {m : MetricPar} {K : ℕ} {ε₀ : ℝ}
    (hζ : 0 < m.ζ) (hξ : 0 < m.ξ) (hη : 0 < m.η) (hβ : 0 < m.β)
    (hp₀ : 0 < m.p₀) (hω : 0 < m.ωr) (h0 : 0 ≤ ε₀) (hK : 2 ≤ K)
    (hs : 1 ≤ m.β / m.η) (n : ℕ) :
    (1 + 2 * m.β) ^ n * ε₀ ≤ leastLevelBound m K ε₀ n ∧
      leastLevelBound m K ε₀ n ≤ sharpMenuPace m K ^ n * ε₀ ∧
      (1 + 2 * m.β) ^ n * ε₀ ≤ leastPowerBound m K ε₀ n ∧
      leastPowerBound m K ε₀ n ≤ pacedPower m.β (sharpMenuPace m K) ε₀ n := by
  have hleast := isLeastEvenBoundsAtMost_inf (m := m) (K := K) (ε₀ := ε₀)
    hζ hξ hη hβ hp₀ hω h0 hK
  have hupper := hleast.2 _ _
    (sharpMenu_evenBoundsAtMost (m := m) (K := K) (ε₀ := ε₀)
      (by omega) hξ hη hβ.le h0 hs) n
  have hlower := BudgetGap.evenBoundsAtMost_lower_of_two_le
    hζ hξ hη hβ hp₀ hω h0 hK hleast.1 n
  exact ⟨hlower.1, hupper.1, hlower.2, hupper.2⟩

/-- If the sharp menu constant is dominated by power feedback, the self-paced
exponential is the pointwise least valid bound pair for every budget `K ≥ 2`. -/
theorem isLeastEvenBoundsAtMost_of_sharpMenuConstant_le {m : MetricPar} {K : ℕ} {ε₀ : ℝ}
    (hζ : 0 < m.ζ) (hξ : 0 < m.ξ) (hη : 0 < m.η) (hβ : 0 < m.β)
    (hp₀ : 0 < m.p₀) (hω : 0 < m.ωr) (h0 : 0 ≤ ε₀) (hK : 2 ≤ K)
    (hs : 1 ≤ m.β / m.η)
    (hsharp : sharpMenuConstant K (m.β / m.η) ≤ 1 + 2 * m.β) :
    IsLeastEvenBoundsAtMost m K ε₀
      (fun n => (1 + 2 * m.β) ^ n * ε₀)
      (fun n => (1 + 2 * m.β) ^ n * ε₀) := by
  have hupper := sharpMenu_evenBoundsAtMost (m := m) (K := K) (ε₀ := ε₀)
    (by omega) hξ hη hβ.le h0 hs
  have hpace : sharpMenuPace m K = 1 + 2 * m.β := by
    unfold sharpMenuPace meanPace
    exact max_eq_left hsharp
  rw [hpace] at hupper
  have hpower : pacedPower m.β (1 + 2 * m.β) ε₀ =
      (fun n => (1 + 2 * m.β) ^ n * ε₀) := by
    funext n
    exact PaceCollapse.pacedPower_selfPace hβ.ne' n
  rw [hpower] at hupper
  refine ⟨hupper, ?_⟩
  intro E' F' h' n
  exact BudgetGap.evenBoundsAtMost_lower_of_two_le
    hζ hξ hη hβ hp₀ hω h0 hK h' n

/-- Exact least level and power sequences whenever the sharp menu constant is at most `1 + 2β`. -/
theorem leastInf_eq_selfPace_of_sharpMenuConstant_le {m : MetricPar} {K : ℕ} {ε₀ : ℝ}
    (hζ : 0 < m.ζ) (hξ : 0 < m.ξ) (hη : 0 < m.η) (hβ : 0 < m.β)
    (hp₀ : 0 < m.p₀) (hω : 0 < m.ωr) (h0 : 0 ≤ ε₀) (hK : 2 ≤ K)
    (hs : 1 ≤ m.β / m.η)
    (hsharp : sharpMenuConstant K (m.β / m.η) ≤ 1 + 2 * m.β) :
    leastLevelBound m K ε₀ = (fun n => (1 + 2 * m.β) ^ n * ε₀) ∧
      leastPowerBound m K ε₀ = (fun n => (1 + 2 * m.β) ^ n * ε₀) := by
  have hinf := isLeastEvenBoundsAtMost_inf (m := m) (K := K) (ε₀ := ε₀)
    hζ hξ hη hβ hp₀ hω h0 hK
  have hself := isLeastEvenBoundsAtMost_of_sharpMenuConstant_le
    hζ hξ hη hβ hp₀ hω h0 hK hs hsharp
  exact isLeastEvenBoundsAtMost_unique hinf hself

/-- The cardinality envelope gives a sufficient condition for the same exact collapse,
without needing a closed form for the sharp menu constant. -/
theorem leastInf_eq_selfPace_of_cardFactor_le {m : MetricPar} {K : ℕ} {ε₀ : ℝ}
    (hζ : 0 < m.ζ) (hξ : 0 < m.ξ) (hη : 0 < m.η) (hβ : 0 < m.β)
    (hp₀ : 0 < m.p₀) (hω : 0 < m.ωr) (h0 : 0 ≤ ε₀) (hK : 2 ≤ K)
    (hs : 1 ≤ m.β / m.η)
    (hcard : cardFactor K (m.β / m.η) ≤ 1 + 2 * m.β) :
    leastLevelBound m K ε₀ = (fun n => (1 + 2 * m.β) ^ n * ε₀) ∧
      leastPowerBound m K ε₀ = (fun n => (1 + 2 * m.β) ^ n * ε₀) := by
  apply leastInf_eq_selfPace_of_sharpMenuConstant_le
    hζ hξ hη hβ hp₀ hω h0 hK hs
  exact (sharpMenuConstant_le_cardFactor (by omega) hs).trans hcard

/-- At horizon zero both least bounds equal the edge error for every budget `K ≥ 2`,
in every parameter regime. -/
theorem leastInf_zero {m : MetricPar} {K : ℕ} {ε₀ : ℝ}
    (hζ : 0 < m.ζ) (hξ : 0 < m.ξ) (hη : 0 < m.η) (hβ : 0 < m.β)
    (hp₀ : 0 < m.p₀) (hω : 0 < m.ωr) (h0 : 0 ≤ ε₀) (hK : 2 ≤ K) :
    leastLevelBound m K ε₀ 0 = ε₀ ∧ leastPowerBound m K ε₀ 0 = ε₀ := by
  have hleast := isLeastEvenBoundsAtMost_inf (m := m) (K := K) (ε₀ := ε₀)
    hζ hξ hη hβ hp₀ hω h0 hK
  have hupper := hleast.2 _ _
    (BudgetGap.evenBoundsAtMost_generic_upper hξ hη hβ.le h0 K) 0
  have hlower := BudgetGap.evenBoundsAtMost_lower_of_two_le
    hζ hξ hη hβ hp₀ hω h0 hK hleast.1 0
  simp only [pow_zero, one_mul, evenPower_zero] at hupper hlower
  exact ⟨le_antisymm hupper.1 hlower.1, le_antisymm hupper.2 hlower.2⟩

/-- After one move the least power bound is exactly `(1 + 2β) ε₀` for every budget
`K ≥ 2`, in every parameter regime.  The level bound is not asserted to have this value. -/
theorem leastPowerBound_one {m : MetricPar} {K : ℕ} {ε₀ : ℝ}
    (hζ : 0 < m.ζ) (hξ : 0 < m.ξ) (hη : 0 < m.η) (hβ : 0 < m.β)
    (hp₀ : 0 < m.p₀) (hω : 0 < m.ωr) (h0 : 0 ≤ ε₀) (hK : 2 ≤ K) :
    leastPowerBound m K ε₀ 1 = (1 + 2 * m.β) * ε₀ := by
  have hleast := isLeastEvenBoundsAtMost_inf (m := m) (K := K) (ε₀ := ε₀)
    hζ hξ hη hβ hp₀ hω h0 hK
  have hupper := hleast.2 _ _
    (BudgetGap.evenBoundsAtMost_generic_upper hξ hη hβ.le h0 K) 1
  have hlower := BudgetGap.evenBoundsAtMost_lower_of_two_le
    hζ hξ hη hβ hp₀ hω h0 hK hleast.1 1
  have heven : evenPower m ε₀ 1 = (1 + 2 * m.β) * ε₀ := by
    calc
      evenPower m ε₀ 1 = evenPower m ε₀ 0 +
          2 * (m.β * (evenPace m ^ 0 * ε₀)) := by
        simpa using evenPower_succ (m := m) hβ.le ε₀ 0
      _ = (1 + 2 * m.β) * ε₀ := by
        rw [evenPower_zero]
        simp only [pow_zero, one_mul]
        ring
  rw [heven] at hupper
  simp only [pow_one] at hlower
  exact le_antisymm hupper.2 hlower.2

end SafeAgents.Rough.MenuGeneralM7
