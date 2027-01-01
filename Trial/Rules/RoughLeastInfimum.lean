import Trial.Rules.RoughActionBudgetGap
import Trial.Rules.RoughDualScalar

/-!
# Least equal-length error bounds as pointwise infima

For a fixed action budget and horizon, the numerical bounds valid for every
eligible pair of hierarchies form a nonempty, lower-bounded, upward-closed set.
Its infimum is therefore itself valid.  We construct the least long-term-level
and power sequences simultaneously and specialize the resulting sandwich to the
certified two-action `dualScalarPace` bound.
-/

namespace SafeAgents.Rough.LeastInfimum

open Hierarchy Constrained OpenHier Finset

/-- All values at horizon `n` taken by the level component of a valid bound pair. -/
def LevelValues (m : MetricPar) (K : ℕ) (ε₀ : ℝ) (n : ℕ) : Set ℝ :=
  {B | ∃ E F : ℕ → ℝ, EvenBoundsAtMost m K ε₀ E F ∧ E n = B}

/-- All values at horizon `n` taken by the power component of a valid bound pair. -/
def PowerValues (m : MetricPar) (K : ℕ) (ε₀ : ℝ) (n : ℕ) : Set ℝ :=
  {B | ∃ E F : ℕ → ℝ, EvenBoundsAtMost m K ε₀ E F ∧ F n = B}

/-- The pointwise least level sequence, constructed as an infimum of valid values. -/
noncomputable def leastLevelBound (m : MetricPar) (K : ℕ) (ε₀ : ℝ) (n : ℕ) : ℝ :=
  sInf (LevelValues m K ε₀ n)

/-- The pointwise least power sequence, constructed as an infimum of valid values. -/
noncomputable def leastPowerBound (m : MetricPar) (K : ℕ) (ε₀ : ℝ) (n : ℕ) : ℝ :=
  sInf (PowerValues m K ε₀ n)

/-- The unrestricted equal-length upper bound makes every level-value set nonempty. -/
theorem levelValues_nonempty {m : MetricPar} {K : ℕ} {ε₀ : ℝ}
    (hξ : 0 < m.ξ) (hη : 0 < m.η) (hβ : 0 ≤ m.β) (h0 : 0 ≤ ε₀) (n : ℕ) :
    (LevelValues m K ε₀ n).Nonempty := by
  refine ⟨evenPace m ^ n * ε₀, ?_⟩
  refine ⟨fun k => evenPace m ^ k * ε₀, evenPower m ε₀, ?_, rfl⟩
  exact BudgetGap.evenBoundsAtMost_generic_upper hξ hη hβ h0 K

/-- The unrestricted equal-length upper bound makes every power-value set nonempty. -/
theorem powerValues_nonempty {m : MetricPar} {K : ℕ} {ε₀ : ℝ}
    (hξ : 0 < m.ξ) (hη : 0 < m.η) (hβ : 0 ≤ m.β) (h0 : 0 ≤ ε₀) (n : ℕ) :
    (PowerValues m K ε₀ n).Nonempty := by
  refine ⟨evenPower m ε₀ n, ?_⟩
  refine ⟨fun k => evenPace m ^ k * ε₀, evenPower m ε₀, ?_, rfl⟩
  exact BudgetGap.evenBoundsAtMost_generic_upper hξ hη hβ h0 K

/-- The two-action lower-bound family bounds every level-value set below. -/
theorem levelValues_bddBelow {m : MetricPar} {K : ℕ} {ε₀ : ℝ}
    (hζ : 0 < m.ζ) (hξ : 0 < m.ξ) (hη : 0 < m.η) (hβ : 0 < m.β)
    (hp₀ : 0 < m.p₀) (hω : 0 < m.ωr) (h0 : 0 ≤ ε₀) (hK : 2 ≤ K) (n : ℕ) :
    BddBelow (LevelValues m K ε₀ n) := by
  refine ⟨(1 + 2 * m.β) ^ n * ε₀, ?_⟩
  intro B hB
  rcases hB with ⟨E, F, hE, rfl⟩
  exact (BudgetGap.evenBoundsAtMost_lower_of_two_le hζ hξ hη hβ hp₀ hω h0 hK hE n).1

/-- The two-action lower-bound family bounds every power-value set below. -/
theorem powerValues_bddBelow {m : MetricPar} {K : ℕ} {ε₀ : ℝ}
    (hζ : 0 < m.ζ) (hξ : 0 < m.ξ) (hη : 0 < m.η) (hβ : 0 < m.β)
    (hp₀ : 0 < m.p₀) (hω : 0 < m.ωr) (h0 : 0 ≤ ε₀) (hK : 2 ≤ K) (n : ℕ) :
    BddBelow (PowerValues m K ε₀ n) := by
  refine ⟨(1 + 2 * m.β) ^ n * ε₀, ?_⟩
  intro B hB
  rcases hB with ⟨E, F, hE, rfl⟩
  exact (BudgetGap.evenBoundsAtMost_lower_of_two_le hζ hξ hη hβ hp₀ hω h0 hK hE n).2

/-- The two pointwise infima form a valid bound pair.  The proof applies each
hierarchy inequality to every member of the corresponding value set. -/
theorem evenBoundsAtMost_leastInf {m : MetricPar} {K : ℕ} {ε₀ : ℝ}
    (hξ : 0 < m.ξ) (hη : 0 < m.η) (hβ : 0 ≤ m.β) (h0 : 0 ≤ ε₀) :
    EvenBoundsAtMost m K ε₀ (leastLevelBound m K ε₀) (leastPowerBound m K ε₀) := by
  intro Ar N N' hpar hEven hbudget hNear hN hN' hS hS' hL p p' hc hc' s
  constructor
  · unfold leastLevelBound
    apply le_csInf (levelValues_nonempty hξ hη hβ h0 _)
    intro B hB
    rcases hB with ⟨E, F, hE, rfl⟩
    exact (hE Ar N N' hpar hEven hbudget hNear hN hN' hS hS' hL p p' hc hc' s).1
  · unfold leastPowerBound
    apply le_csInf (powerValues_nonempty hξ hη hβ h0 _)
    intro B hB
    rcases hB with ⟨E, F, hE, rfl⟩
    exact (hE Ar N N' hpar hEven hbudget hNear hN hN' hS hS' hL p p' hc hc' s).2

/-- A valid pair is least when it is valid and pointwise below every valid pair. -/
def IsLeastEvenBoundsAtMost (m : MetricPar) (K : ℕ) (ε₀ : ℝ)
    (E F : ℕ → ℝ) : Prop :=
  EvenBoundsAtMost m K ε₀ E F ∧
    ∀ E' F' : ℕ → ℝ, EvenBoundsAtMost m K ε₀ E' F' →
      ∀ n, E n ≤ E' n ∧ F n ≤ F' n

/-- The infimum pair is the pointwise least valid pair. -/
theorem isLeastEvenBoundsAtMost_inf {m : MetricPar} {K : ℕ} {ε₀ : ℝ}
    (hζ : 0 < m.ζ) (hξ : 0 < m.ξ) (hη : 0 < m.η) (hβ : 0 < m.β)
    (hp₀ : 0 < m.p₀) (hω : 0 < m.ωr) (h0 : 0 ≤ ε₀) (hK : 2 ≤ K) :
    IsLeastEvenBoundsAtMost m K ε₀ (leastLevelBound m K ε₀) (leastPowerBound m K ε₀) := by
  refine ⟨evenBoundsAtMost_leastInf hξ hη hβ.le h0, ?_⟩
  intro E' F' h' n
  constructor
  · unfold leastLevelBound
    exact csInf_le (levelValues_bddBelow hζ hξ hη hβ hp₀ hω h0 hK n) ⟨E', F', h', rfl⟩
  · unfold leastPowerBound
    exact csInf_le (powerValues_bddBelow hζ hξ hη hβ hp₀ hω h0 hK n) ⟨E', F', h', rfl⟩

/-- Pointwise least valid bound pairs are unique as pairs of sequences. -/
theorem isLeastEvenBoundsAtMost_unique {m : MetricPar} {K : ℕ} {ε₀ : ℝ}
    {E F E' F' : ℕ → ℝ} (h : IsLeastEvenBoundsAtMost m K ε₀ E F)
    (h' : IsLeastEvenBoundsAtMost m K ε₀ E' F') : E = E' ∧ F = F' := by
  constructor
  · funext n
    exact le_antisymm (h.2 E' F' h'.1 n).1 (h'.2 E F h.1 n).1
  · funext n
    exact le_antisymm (h.2 E' F' h'.1 n).2 (h'.2 E F h.1 n).2

/-- Increasing one level value at a fixed horizon preserves membership in `LevelValues`. -/
theorem levelValues_mono_bound {m : MetricPar} {K : ℕ} {ε₀ : ℝ} {n : ℕ} {B C : ℝ}
    (hBC : B ≤ C) (hB : B ∈ LevelValues m K ε₀ n) : C ∈ LevelValues m K ε₀ n := by
  rcases hB with ⟨E, F, hE, rfl⟩
  refine ⟨Function.update E n C, F, ?_, by simp⟩
  intro Ar
  refine evenBoundsMenu_mono_bounds (E' := Function.update E n C) (F' := F) ?_
    (fun _ => le_rfl) (hE Ar)
  intro k
  by_cases hkn : k = n
  · subst k
    simpa using hBC
  · simp [Function.update, hkn]

/-- Increasing one power value at a fixed horizon preserves membership in `PowerValues`. -/
theorem powerValues_mono_bound {m : MetricPar} {K : ℕ} {ε₀ : ℝ} {n : ℕ} {B C : ℝ}
    (hBC : B ≤ C) (hB : B ∈ PowerValues m K ε₀ n) : C ∈ PowerValues m K ε₀ n := by
  rcases hB with ⟨E, F, hE, rfl⟩
  refine ⟨E, Function.update F n C, ?_, by simp⟩
  intro Ar
  refine evenBoundsMenu_mono_bounds (E' := E) (F' := Function.update F n C)
    (fun _ => le_rfl) ?_ (hE Ar)
  intro k
  by_cases hkn : k = n
  · subst k
    simpa using hBC
  · simp [Function.update, hkn]

/-- At a fixed horizon, valid level values are exactly the upper ray above their infimum. -/
theorem levelValues_eq_Ici {m : MetricPar} {K : ℕ} {ε₀ : ℝ}
    (hζ : 0 < m.ζ) (hξ : 0 < m.ξ) (hη : 0 < m.η) (hβ : 0 < m.β)
    (hp₀ : 0 < m.p₀) (hω : 0 < m.ωr) (h0 : 0 ≤ ε₀) (hK : 2 ≤ K) (n : ℕ) :
    LevelValues m K ε₀ n = Set.Ici (leastLevelBound m K ε₀ n) := by
  ext B
  constructor
  · intro hB
    change leastLevelBound m K ε₀ n ≤ B
    unfold leastLevelBound
    exact csInf_le (levelValues_bddBelow hζ hξ hη hβ hp₀ hω h0 hK n) hB
  · intro hB
    change leastLevelBound m K ε₀ n ≤ B at hB
    apply levelValues_mono_bound hB
    exact ⟨leastLevelBound m K ε₀, leastPowerBound m K ε₀,
      evenBoundsAtMost_leastInf hξ hη hβ.le h0, rfl⟩

/-- At a fixed horizon, valid power values are exactly the upper ray above their infimum. -/
theorem powerValues_eq_Ici {m : MetricPar} {K : ℕ} {ε₀ : ℝ}
    (hζ : 0 < m.ζ) (hξ : 0 < m.ξ) (hη : 0 < m.η) (hβ : 0 < m.β)
    (hp₀ : 0 < m.p₀) (hω : 0 < m.ωr) (h0 : 0 ≤ ε₀) (hK : 2 ≤ K) (n : ℕ) :
    PowerValues m K ε₀ n = Set.Ici (leastPowerBound m K ε₀ n) := by
  ext B
  constructor
  · intro hB
    change leastPowerBound m K ε₀ n ≤ B
    unfold leastPowerBound
    exact csInf_le (powerValues_bddBelow hζ hξ hη hβ hp₀ hω h0 hK n) hB
  · intro hB
    change leastPowerBound m K ε₀ n ≤ B at hB
    apply powerValues_mono_bound hB
    exact ⟨leastLevelBound m K ε₀, leastPowerBound m K ε₀,
      evenBoundsAtMost_leastInf hξ hη hβ.le h0, rfl⟩

/-- Enlarging the action budget can only increase the pointwise least bounds. -/
theorem leastInf_mono_budget {m : MetricPar} {K K' : ℕ} {ε₀ : ℝ}
    (hζ : 0 < m.ζ) (hξ : 0 < m.ξ) (hη : 0 < m.η) (hβ : 0 < m.β)
    (hp₀ : 0 < m.p₀) (hω : 0 < m.ωr) (h0 : 0 ≤ ε₀)
    (hK : 2 ≤ K) (hKK' : K ≤ K') (n : ℕ) :
    leastLevelBound m K ε₀ n ≤ leastLevelBound m K' ε₀ n ∧
      leastPowerBound m K ε₀ n ≤ leastPowerBound m K' ε₀ n := by
  have hK' : 2 ≤ K' := hK.trans hKK'
  have hlarge : EvenBoundsAtMost m K' ε₀
      (leastLevelBound m K' ε₀) (leastPowerBound m K' ε₀) :=
    evenBoundsAtMost_leastInf hξ hη hβ.le h0
  have hsmall : EvenBoundsAtMost m K ε₀
      (leastLevelBound m K' ε₀) (leastPowerBound m K' ε₀) :=
    evenBoundsAtMost_mono_budget hKK' hlarge
  exact (isLeastEvenBoundsAtMost_inf hζ hξ hη hβ hp₀ hω h0 hK).2
    _ _ hsmall n

/-- **Validity is exactly pointwise domination of the infimum pair.**  This reduces
all questions about valid bound sequences to the two explicitly defined sequences
`leastLevelBound` and `leastPowerBound`. -/
theorem evenBoundsAtMost_iff_leastInf {m : MetricPar} {K : ℕ} {ε₀ : ℝ}
    (hζ : 0 < m.ζ) (hξ : 0 < m.ξ) (hη : 0 < m.η) (hβ : 0 < m.β)
    (hp₀ : 0 < m.p₀) (hω : 0 < m.ωr) (h0 : 0 ≤ ε₀) (hK : 2 ≤ K)
    {E F : ℕ → ℝ} :
    EvenBoundsAtMost m K ε₀ E F ↔
      ∀ n, leastLevelBound m K ε₀ n ≤ E n ∧ leastPowerBound m K ε₀ n ≤ F n := by
  constructor
  · intro h
    exact (isLeastEvenBoundsAtMost_inf hζ hξ hη hβ hp₀ hω h0 hK).2 E F h
  · intro h Ar
    exact evenBoundsMenu_mono_bounds (fun n => (h n).1) (fun n => (h n).2)
      (evenBoundsAtMost_leastInf hξ hη hβ.le h0 Ar)

/-- **High-tilt two-action sandwich for the exact least sequences.**  The universal
two-action lower bound and the certified `dualScalarPace` upper bound apply to the
infimum pair itself, not merely to an arbitrarily chosen valid pair. -/
theorem leastInf_two_sandwich {m : MetricPar} {ε₀ : ℝ}
    (hζ : 0 < m.ζ) (hξ : 0 < m.ξ) (hη : 0 < m.η) (hβ : 0 < m.β)
    (hp₀ : 0 < m.p₀) (hω : 0 < m.ωr) (h0 : 0 ≤ ε₀)
    (hs : 1 ≤ m.β / m.η) (n : ℕ) :
    (1 + 2 * m.β) ^ n * ε₀ ≤ leastLevelBound m 2 ε₀ n ∧
      leastLevelBound m 2 ε₀ n ≤ DualScalar.dualScalarPace m ^ n * ε₀ ∧
      (1 + 2 * m.β) ^ n * ε₀ ≤ leastPowerBound m 2 ε₀ n ∧
      leastPowerBound m 2 ε₀ n ≤ pacedPower m.β (DualScalar.dualScalarPace m) ε₀ n := by
  have hleast := isLeastEvenBoundsAtMost_inf (m := m) (K := 2) (ε₀ := ε₀)
    hζ hξ hη hβ hp₀ hω h0 (by omega)
  have hlower := BudgetGap.evenBoundsAtMost_lower_of_two_le (m := m) (K := 2)
    hζ hξ hη hβ hp₀ hω h0 (by omega) hleast.1 n
  have hupper := hleast.2 _ _
    (DualScalar.dualScalar_evenBoundsAtMost_two hξ hη hβ.le h0 hs) n
  exact ⟨hlower.1, hupper.1, hlower.2, hupper.2⟩

/-- The infimum sandwich in the strict-or-weak high-`β` regime from the open problem. -/
theorem leastInf_two_sandwich_of_high {m : MetricPar} {ε₀ : ℝ}
    (hζ : 0 < m.ζ) (hξ : 0 < m.ξ) (hη : 0 < m.η) (hβ : 0 < m.β)
    (hp₀ : 0 < m.p₀) (hω : 0 < m.ωr)
    (hregime : m.η * (1 + m.β) ≤ m.β) (h0 : 0 ≤ ε₀) (n : ℕ) :
    (1 + 2 * m.β) ^ n * ε₀ ≤ leastLevelBound m 2 ε₀ n ∧
      leastLevelBound m 2 ε₀ n ≤ DualScalar.dualScalarPace m ^ n * ε₀ ∧
      (1 + 2 * m.β) ^ n * ε₀ ≤ leastPowerBound m 2 ε₀ n ∧
      leastPowerBound m 2 ε₀ n ≤ pacedPower m.β (DualScalar.dualScalarPace m) ε₀ n :=
  leastInf_two_sandwich hζ hξ hη hβ hp₀ hω h0
    (m10_one_lt_ratio_of_high hη hβ hregime).le n

/-- At horizon zero both exact least two-action bounds equal the edge error. -/
theorem leastInf_two_zero {m : MetricPar} {ε₀ : ℝ}
    (hζ : 0 < m.ζ) (hξ : 0 < m.ξ) (hη : 0 < m.η) (hβ : 0 < m.β)
    (hp₀ : 0 < m.p₀) (hω : 0 < m.ωr) (h0 : 0 ≤ ε₀)
    (hs : 1 ≤ m.β / m.η) :
    leastLevelBound m 2 ε₀ 0 = ε₀ ∧ leastPowerBound m 2 ε₀ 0 = ε₀ := by
  have h := leastInf_two_sandwich hζ hξ hη hβ hp₀ hω h0 hs 0
  simp only [pow_zero, one_mul, pacedPower_zero] at h
  exact ⟨le_antisymm h.2.1 h.1, le_antisymm h.2.2.2 h.2.2.1⟩

/-- One paced power step is independent of the chosen pace. -/
theorem pacedPower_one_eq {β g ε₀ : ℝ} (hβ : 0 ≤ β) (hbase : 1 + 2 * β ≤ g) :
    pacedPower β g ε₀ 1 = (1 + 2 * β) * ε₀ := by
  have h := pacedPower_succ hβ hbase ε₀ 0
  simp only [Nat.zero_add, pacedPower_zero, pow_zero, one_mul] at h
  rw [h]
  ring

/-- **Exact horizon-one power value.**  Although the least level pace remains open,
the least two-action power bound after one move is exactly `(1 + 2β) ε₀`: every
paced upper bound has this value at horizon one, and the universal lower bound agrees. -/
theorem leastPowerBound_two_one {m : MetricPar} {ε₀ : ℝ}
    (hζ : 0 < m.ζ) (hξ : 0 < m.ξ) (hη : 0 < m.η) (hβ : 0 < m.β)
    (hp₀ : 0 < m.p₀) (hω : 0 < m.ωr) (h0 : 0 ≤ ε₀)
    (hs : 1 ≤ m.β / m.η) :
    leastPowerBound m 2 ε₀ 1 = (1 + 2 * m.β) * ε₀ := by
  have h := leastInf_two_sandwich hζ hξ hη hβ hp₀ hω h0 hs 1
  have hbase : 1 + 2 * m.β ≤ DualScalar.dualScalarPace m := by
    unfold DualScalar.dualScalarPace meanPace
    exact le_max_left _ _
  rw [pacedPower_one_eq hβ.le hbase] at h
  apply le_antisymm h.2.2.2
  simpa using h.2.2.1

/-- The exact horizon-one power value in the high-`β` regime of the open problem. -/
theorem leastPowerBound_two_one_of_high {m : MetricPar} {ε₀ : ℝ}
    (hζ : 0 < m.ζ) (hξ : 0 < m.ξ) (hη : 0 < m.η) (hβ : 0 < m.β)
    (hp₀ : 0 < m.p₀) (hω : 0 < m.ωr)
    (hregime : m.η * (1 + m.β) ≤ m.β) (h0 : 0 ≤ ε₀) :
    leastPowerBound m 2 ε₀ 1 = (1 + 2 * m.β) * ε₀ :=
  leastPowerBound_two_one hζ hξ hη hβ hp₀ hω h0
    (m10_one_lt_ratio_of_high hη hβ hregime).le

end SafeAgents.Rough.LeastInfimum
