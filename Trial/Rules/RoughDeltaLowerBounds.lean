import Trial.Rules.RoughMenuLeastBounds

/-!
# Quantitative separation for a one-step mismatch

For zero edge error, the least rank-one power and long-term-level bounds grow at
least linearly in the one-step error `δ`.  The slope is explicit:
`1 + 2β/η` for power, divided by `η` for the long-term level.  Existing `both_grow`
witnesses realize errors above every number below these least bounds, so the linear
lower growth is not merely a property of the recurrence.
-/

namespace SafeAgents.Rough.MenuLeast

open Hierarchy Constrained Finset

/-- The guaranteed rank-one power-bound slope in the one-step error. -/
noncomputable def deltaSlope (m : MetricPar) : ℝ := 1 + 2 * m.β / m.η

@[simp] theorem ruleStepFloor_delta_zero (m : MetricPar) (δ : ℝ) :
    ruleStepFloor m δ 0 = δ * deltaSlope m := by
  unfold ruleStepFloor shiftOf deltaSlope
  ring

theorem deltaSlope_pos {m : MetricPar} (hβ : 0 < m.β) (hη : 0 < m.η) :
    0 < deltaSlope m := by
  unfold deltaSlope
  positivity

/-- The least rank-one power bound has an explicit linear lower bound in `δ`. -/
theorem ruleP_one_lower_delta (m : MetricPar) {δ : ℝ}
    (hβ : 0 ≤ m.β) (hη : 0 < m.η) (hδ : 0 ≤ δ) :
    δ * deltaSlope m ≤ ruleP m δ 0 1 := by
  have h := ruleP_lower_linear (ε := δ) (ε₀ := 0) m hβ hη hδ le_rfl 1
  rw [ruleStepFloor_delta_zero] at h
  simpa using h

/-- The least rank-one long-term-level bound has an explicit linear lower bound in `δ`. -/
theorem ruleL_one_lower_delta (m : MetricPar) {δ : ℝ}
    (hβ : 0 ≤ m.β) (hη : 0 < m.η) (hδ : 0 ≤ δ) :
    δ * deltaSlope m / m.η ≤ ruleL m δ 0 1 := by
  have h := ruleL_lower_linear (ε := δ) (ε₀ := 0) m hβ hη hδ le_rfl 1
  rw [ruleStepFloor_delta_zero] at h
  simpa using h

/-- Every valid pair of bounds at one-step error `δ` and zero edge error must
contain the explicit mismatch contribution at rank one. -/
theorem bothBounds_delta_lower {m : MetricPar} {δ : ℝ} {E F : ℕ → ℝ}
    (hζ : 0 < m.ζ) (hξ : 0 < m.ξ) (hη : 0 < m.η) (hβ : 0 < m.β)
    (hp₀ : 0 < m.p₀) (hω : 0 < m.ωr) (hδ : 0 ≤ δ)
    (h : BothBounds m δ 0 E F) :
    δ * deltaSlope m / m.η ≤ E 1 ∧ δ * deltaSlope m ≤ F 1 := by
  have hleast := (bothBounds_iff hζ hξ hη hβ hp₀ hω hδ le_rfl).1 h 1
  exact ⟨(ruleL_one_lower_delta m hβ.le hη hδ).trans hleast.1,
    (ruleP_one_lower_delta m hβ.le hη hδ).trans hleast.2⟩

/-- A lawful, sound finite-tree pair with one-step error `δ`, zero edge error,
and consistent soft-rule policies. -/
def DeltaNearWitness (m : MetricPar) (δ : ℝ) : Prop :=
  ∃ (N N' : TreeHier) (p p' : Sit Unit TreeSt → Bool → ℝ),
    N.par = m ∧ Near N N' δ 0 ∧ N.Ok ∧ N'.Ok ∧ N.Sound ∧ N'.Sound ∧
      (∀ t, Upto (m.η * 0) (N.edgeVL t) (N'.edgeVL t)) ∧
      N.Consistent p ∧ N'.Consistent p'

/-- The existing finite-tree `grove` family supplies a witness for every `δ ≥ 0`,
including the zero-mismatch case. -/
theorem exists_deltaNearWitness {m : MetricPar} {δ : ℝ}
    (hζ : 0 < m.ζ) (hξ : 0 < m.ξ) (hη : 0 < m.η) (hβ : 0 < m.β)
    (hp₀ : 0 < m.p₀) (hω : 0 < m.ωr) (hδ : 0 ≤ δ) :
    DeltaNearWitness m δ := by
  obtain ⟨N, N', hpar, hnear, hN, hN', hS, hS', hedge, p, p', hp, hp', _⟩ :=
    both_grow (m := m) (ε := δ) (ε₀ := 0) hζ hξ hη hβ hp₀ hω hδ le_rfl
  exact ⟨N, N', p, p', hpar, hnear, hN, hN', hS, hS', hedge, hp, hp'⟩

/-- A realized rank-one power separation at one-step error `δ`.  All well-formedness,
soundness, edge comparison and soft-rule consistency hypotheses are retained. -/
def DeltaPowerWitness (m : MetricPar) (δ B : ℝ) : Prop :=
  ∃ (N N' : TreeHier) (p p' : Sit Unit TreeSt → Bool → ℝ) (s : Sit Unit TreeSt),
    N.par = m ∧ Near N N' δ 0 ∧ N.Ok ∧ N'.Ok ∧ N.Sound ∧ N'.Sound ∧
      (∀ t, Upto (m.η * 0) (N.edgeVL t) (N'.edgeVL t)) ∧
      N.Consistent p ∧ N'.Consistent p' ∧ N.base.rank s = 1 ∧
      B < |N.P p s - N'.P p' s|

/-- For every positive `δ`, the existing sharp family realizes a rank-one power
error greater than half the explicit linear lower bound. -/
theorem exists_deltaPowerWitness {m : MetricPar} {δ : ℝ}
    (hζ : 0 < m.ζ) (hξ : 0 < m.ξ) (hη : 0 < m.η) (hβ : 0 < m.β)
    (hp₀ : 0 < m.p₀) (hω : 0 < m.ωr) (hδ : 0 < δ) :
    DeltaPowerWitness m δ (δ * deltaSlope m / 2) := by
  obtain ⟨N, N', hpar, hnear, hN, hN', hS, hS', hedge, p, p', hp, hp', hgrow⟩ :=
    both_grow (m := m) (ε := δ) (ε₀ := 0) hζ hξ hη hβ hp₀ hω hδ.le le_rfl
  have hpos : 0 < δ * deltaSlope m := mul_pos hδ (deltaSlope_pos hβ hη)
  have hB : δ * deltaSlope m / 2 < ruleP m δ 0 1 :=
    (half_lt_self hpos).trans_le (ruleP_one_lower_delta m hβ.le hη hδ.le)
  obtain ⟨s, hsrank, hs⟩ := (hgrow 1).2 (δ * deltaSlope m / 2) hB
  exact ⟨N, N', p, p', s, hpar, hnear, hN, hN', hS, hS', hedge, hp, hp', hsrank, hs⟩

/-- No fixed pair of rank bounds can work for every nonnegative one-step mismatch:
the realized least power bound forces `F 1` to grow without bound with `δ`. -/
theorem no_delta_independent_bothBounds {m : MetricPar} (E F : ℕ → ℝ)
    (hζ : 0 < m.ζ) (hξ : 0 < m.ξ) (hη : 0 < m.η) (hβ : 0 < m.β)
    (hp₀ : 0 < m.p₀) (hω : 0 < m.ωr) :
    ¬ (∀ δ : ℝ, 0 ≤ δ → BothBounds m δ 0 E F) := by
  intro h
  obtain ⟨n, hn⟩ := exists_nat_gt (F 1 / deltaSlope m)
  have hslope : 0 < deltaSlope m := deltaSlope_pos hβ hη
  have hn' : F 1 < (n : ℝ) * deltaSlope m := (div_lt_iff₀ hslope).1 hn
  have hlower := (bothBounds_delta_lower (m := m) (δ := (n : ℝ))
    hζ hξ hη hβ hp₀ hω (Nat.cast_nonneg n) (h n (Nat.cast_nonneg n))).2
  linarith

end SafeAgents.Rough.MenuLeast
