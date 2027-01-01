import Trial.Rules.RoughExplicitMenuGrowth
import Trial.Rules.RoughLeastInfimum
import Trial.Rules.RoughHorizonGrowth

/-!
# Finite-budget horizon bounds approach the unrestricted equal-length bounds

The exact-menu copy construction gives, at every fixed horizon, lawful hierarchies
whose menu cardinality is finite and explicitly known.  This module transfers those
witnesses to the pointwise least bounds for a fixed action budget.  In the high-tilt
regime, the supremum over all budgets `K ≥ 2` is therefore exactly the unrestricted
level and power bound; no fixed budget is needed in the limiting statement.
-/

namespace SafeAgents.Rough.FiniteBudgetHorizon

open Hierarchy Constrained OpenHier Finset Set
open SafeAgents.Rough.LeastInfimum

/-- At a fixed horizon, one finite action budget simultaneously realizes every pair of
targets strictly below the unrestricted high-tilt level and power bounds. -/
theorem exists_leastBounds_gt_high {m : MetricPar} {ε₀ : ℝ}
    (hζ : 0 < m.ζ) (hξ : 0 < m.ξ) (hη : 0 < m.η) (hβ : 0 < m.β)
    (hp₀ : 0 < m.p₀) (hω : 0 < m.ωr)
    (hregime : m.η * (1 + m.β) ≤ m.β) (h0 : 0 ≤ ε₀) (n : ℕ) {B B' : ℝ}
    (hB : B < (2 * m.β / m.η - 1) ^ n * ε₀)
    (hB' : B' < (1 + 2 * m.β / (2 * m.β / m.η - 1 - 1) *
      ((2 * m.β / m.η - 1) ^ n - 1)) * ε₀) :
    ∃ K : ℕ, 2 ≤ K ∧
      B < leastLevelBound m K ε₀ n ∧ B' < leastPowerBound m K ε₀ n := by
  have hηβ : m.η < m.β :=
    (lt_mul_of_one_lt_right hη (lt_add_of_pos_right 1 hβ)).trans_le hregime
  obtain ⟨N, N', j, hj, hpar, hEven, hEven', hNear, hN, hN', hS, hS', hL,
    hcard, hcardnot, hcard', hcardnot', p, p', hp, hp', s, hrank, hBle, hBpe⟩ :=
    ExplicitMenuGrowth.copies_grow_exact_menu hζ hξ hη hηβ hp₀ hω h0 n 2 hB hB'
  have hbound := (evenBoundsAtMost_leastInf (m := m) (K := j + 3) (ε₀ := ε₀)
    hξ hη hβ.le h0 ℕ N N' hpar hEven hcard hNear hN hN' hS hS' hL p p' hp hp' s)
  have hLbound := hbound.1
  have hPbound := hbound.2
  rw [hrank] at hLbound hPbound
  rw [abs_sub_comm] at hLbound
  refine ⟨j + 3, by omega, ?_, ?_⟩
  · exact hBle.trans_le ((le_abs_self _).trans hLbound)
  · exact hBpe.trans_le ((le_abs_self _).trans hPbound)

/-- The supremum of the fixed-budget least level bounds over all budgets `K ≥ 2` is
exactly the unrestricted high-tilt level bound at each finite horizon. -/
theorem sSup_leastLevelBound_high {m : MetricPar} {ε₀ : ℝ}
    (hζ : 0 < m.ζ) (hξ : 0 < m.ξ) (hη : 0 < m.η) (hβ : 0 < m.β)
    (hp₀ : 0 < m.p₀) (hω : 0 < m.ωr)
    (hregime : m.η * (1 + m.β) ≤ m.β) (h0 : 0 ≤ ε₀) (n : ℕ) :
    sSup ((fun K : ℕ => leastLevelBound m K ε₀ n) '' Set.Ici 2) =
      (2 * m.β / m.η - 1) ^ n * ε₀ := by
  let S : Set ℝ := (fun K : ℕ => leastLevelBound m K ε₀ n) '' Set.Ici 2
  change sSup S = _
  have hupper : ∀ K : ℕ, 2 ≤ K →
      leastLevelBound m K ε₀ n ≤ (2 * m.β / m.η - 1) ^ n * ε₀ := by
    intro K hK
    have hleast := isLeastEvenBoundsAtMost_inf (m := m) (K := K) (ε₀ := ε₀)
      hζ hξ hη hβ hp₀ hω h0 hK
    have hgen := BudgetGap.evenBoundsAtMost_high_upper hξ hη hβ hregime h0 K
    exact (hleast.2 _ _ hgen n).1
  have hSupper : ∀ x ∈ S, x ≤ (2 * m.β / m.η - 1) ^ n * ε₀ := by
    rintro x ⟨K, hK, rfl⟩
    exact hupper K hK
  have hne : S.Nonempty := by
    refine ⟨leastLevelBound m 2 ε₀ n, ?_⟩
    exact ⟨2, by simp, rfl⟩
  have hbdd : BddAbove S := ⟨(2 * m.β / m.η - 1) ^ n * ε₀, hSupper⟩
  apply le_antisymm
  · exact csSup_le hne hSupper
  · apply le_of_forall_lt
    intro B hB
    obtain ⟨K, hK, hBle, -⟩ := exists_leastBounds_gt_high hζ hξ hη hβ hp₀ hω
      hregime h0 n (B' := (1 + 2 * m.β / (2 * m.β / m.η - 1 - 1) *
        ((2 * m.β / m.η - 1) ^ n - 1)) * ε₀ - 1) hB (sub_one_lt _)
    have hmem : leastLevelBound m K ε₀ n ∈ S := ⟨K, hK, rfl⟩
    exact lt_of_lt_of_le hBle (le_csSup hbdd hmem)

/-- The supremum of the fixed-budget least power bounds over all budgets `K ≥ 2` is
exactly the unrestricted high-tilt power bound at each finite horizon. -/
theorem sSup_leastPowerBound_high {m : MetricPar} {ε₀ : ℝ}
    (hζ : 0 < m.ζ) (hξ : 0 < m.ξ) (hη : 0 < m.η) (hβ : 0 < m.β)
    (hp₀ : 0 < m.p₀) (hω : 0 < m.ωr)
    (hregime : m.η * (1 + m.β) ≤ m.β) (h0 : 0 ≤ ε₀) (n : ℕ) :
    sSup ((fun K : ℕ => leastPowerBound m K ε₀ n) '' Set.Ici 2) =
      (1 + 2 * m.β / (2 * m.β / m.η - 1 - 1) *
        ((2 * m.β / m.η - 1) ^ n - 1)) * ε₀ := by
  let S : Set ℝ := (fun K : ℕ => leastPowerBound m K ε₀ n) '' Set.Ici 2
  change sSup S = _
  have hupper : ∀ K : ℕ, 2 ≤ K → leastPowerBound m K ε₀ n ≤
      (1 + 2 * m.β / (2 * m.β / m.η - 1 - 1) *
        ((2 * m.β / m.η - 1) ^ n - 1)) * ε₀ := by
    intro K hK
    have hleast := isLeastEvenBoundsAtMost_inf (m := m) (K := K) (ε₀ := ε₀)
      hζ hξ hη hβ hp₀ hω h0 hK
    have hgen := BudgetGap.evenBoundsAtMost_high_upper hξ hη hβ hregime h0 K
    exact (hleast.2 _ _ hgen n).2
  have hSupper : ∀ x ∈ S, x ≤
      (1 + 2 * m.β / (2 * m.β / m.η - 1 - 1) *
        ((2 * m.β / m.η - 1) ^ n - 1)) * ε₀ := by
    rintro x ⟨K, hK, rfl⟩
    exact hupper K hK
  have hne : S.Nonempty := by
    refine ⟨leastPowerBound m 2 ε₀ n, ?_⟩
    exact ⟨2, by simp, rfl⟩
  have hbdd : BddAbove S := ⟨(1 + 2 * m.β / (2 * m.β / m.η - 1 - 1) *
    ((2 * m.β / m.η - 1) ^ n - 1)) * ε₀, hSupper⟩
  apply le_antisymm
  · exact csSup_le hne hSupper
  · apply le_of_forall_lt
    intro B hB
    obtain ⟨K, hK, -, hBpe⟩ := exists_leastBounds_gt_high hζ hξ hη hβ hp₀ hω
      hregime h0 n (B := (2 * m.β / m.η - 1) ^ n * ε₀ - 1) (sub_one_lt _) hB
    have hmem : leastPowerBound m K ε₀ n ∈ S := ⟨K, hK, rfl⟩
    exact lt_of_lt_of_le hBpe (le_csSup hbdd hmem)

end SafeAgents.Rough.FiniteBudgetHorizon
