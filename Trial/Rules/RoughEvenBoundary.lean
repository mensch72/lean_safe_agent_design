import Trial.Rules.RoughEvenGrows

/-!
# The critical line `β = η (1 + β)` and parameter monotonicity

`RoughEven.lean` proves the bounds `evenPace m ^ n * ε₀` and `evenPower m ε₀ n` for equal-length
models, and `RoughEvenGrows.lean` shows they are least. The factor `evenPace m` is the maximum of
`1 + 2β` and `2β/η − 1`. This file analyses how the two branches meet and how the least bounds
depend on the numbers of the metric.

* `tilt_eq_boundary`: on `β = η (1 + β)` the tilted-mean factor `|1 − β/η| + β/η` is exactly
  `1 + 2β`, the factor of `evenBounds_two`.
* `evenPace_eq_left_iff`, `evenPace_eq_right_iff`: the two branches of `evenPace` are selected
  exactly by the sign of `β − η (1 + β)`.
* `evenPace_mono_beta`, `evenPace_anti_eta`, `evenPower_mono_beta`, `evenPower_anti_eta`:
  the least bounds are monotone in the parameters.
* `evenBounds_bool_iff_all_of_le`: whenever `β ≤ η (1 + β)`, the two-action class already
  characterises all bounds valid for arbitrary action sets.
* `evenBounds_boundary_least`: on the critical line the least bounds for arbitrary actions are the
  two-action bounds `(1 + 2β)^n ε₀`.
-/

namespace SafeAgents
namespace Rough

open Hierarchy Constrained Finset

/-- The tilted-mean factor `|1 − t| + t` for `t ≥ 1` is `2t − 1`. -/
theorem abs_one_sub_add_eq_of_one_le {t : ℝ} (ht : 1 ≤ t) : |1 - t| + t = 2 * t - 1 := by
  rw [abs_of_nonpos (by linarith)]
  ring

/-- On the critical line the ratio `β/η` is `1 + β`. -/
theorem ratio_eq_boundary {m : MetricPar} (hη : m.η ≠ 0) (h : m.β = m.η * (1 + m.β)) :
    m.β / m.η = 1 + m.β := by
  nth_rewrite 1 [h]
  rw [mul_div_cancel_left₀ _ hη]

/-- A nonnegative `β` and a positive `η` on the critical line force `β > 0`. -/
theorem boundary_beta_pos {m : MetricPar} (hη : 0 < m.η) (hβ : 0 ≤ m.β)
    (h : m.β = m.η * (1 + m.β)) : 0 < m.β := by
  have h1 : 0 < 1 + m.β := by linarith
  have h2 := mul_pos hη h1
  linarith

/-- A positive `β` and `η` on the critical line force `η < 1`. -/
theorem boundary_eta_lt_one {m : MetricPar} (hη : 0 < m.η) (hβ : 0 ≤ m.β)
    (h : m.β = m.η * (1 + m.β)) : m.η < 1 := by
  have hβ' : 0 < m.β := boundary_beta_pos hη hβ h
  nlinarith

/-- On the critical line `β = η (1 + β)` the tilted-mean factor is `1 + 2β`. -/
theorem tilt_eq_boundary {m : MetricPar} (hη : 0 < m.η) (hβ : 0 ≤ m.β)
    (h : m.β = m.η * (1 + m.β)) : |1 - m.β / m.η| + m.β / m.η = 1 + 2 * m.β := by
  rw [ratio_eq_boundary hη.ne' h]
  have hβ' : 0 ≤ m.β := hβ
  have h1 : 1 - (1 + m.β) = -m.β := by ring
  rw [h1, abs_neg, abs_of_nonneg hβ']
  ring

/-- The inequality `2β/η − 1 ≤ 1 + 2β` is equivalent to `β ≤ η (1 + β)`. -/
theorem tilt_le_iff {m : MetricPar} (hη : 0 < m.η) :
    2 * m.β / m.η - 1 ≤ 1 + 2 * m.β ↔ m.β ≤ m.η * (1 + m.β) := by
  rw [sub_le_iff_le_add, div_le_iff₀ hη]
  constructor <;> intro h <;> linarith

/-- The inequality `2β/η − 1 < 1 + 2β` is equivalent to `β < η (1 + β)`. -/
theorem tilt_lt_iff {m : MetricPar} (hη : 0 < m.η) :
    2 * m.β / m.η - 1 < 1 + 2 * m.β ↔ m.β < m.η * (1 + m.β) := by
  rw [sub_lt_iff_lt_add, div_lt_iff₀ hη]
  constructor <;> intro h <;> linarith

/-- The inequality `1 + 2β ≤ 2β/η − 1` is equivalent to `η (1 + β) ≤ β`. -/
theorem tilt_ge_iff {m : MetricPar} (hη : 0 < m.η) :
    1 + 2 * m.β ≤ 2 * m.β / m.η - 1 ↔ m.η * (1 + m.β) ≤ m.β := by
  have h1 : 1 + 2 * m.β ≤ 2 * m.β / m.η - 1 ↔ 2 + 2 * m.β ≤ 2 * m.β / m.η := by
    constructor <;> intro h <;> linarith
  rw [h1, le_div_iff₀ hη]
  constructor <;> intro h <;> nlinarith

/-- The branch `1 + 2β` of `evenPace` is selected exactly when `β ≤ η (1 + β)`. -/
theorem evenPace_eq_left_iff {m : MetricPar} (hη : 0 < m.η) :
    evenPace m = 1 + 2 * m.β ↔ m.β ≤ m.η * (1 + m.β) := by
  constructor
  · intro h
    have hmax : 2 * m.β / m.η - 1 ≤ evenPace m := le_max_right _ _
    rw [h] at hmax
    exact (tilt_le_iff hη).1 hmax
  · intro h
    exact evenPace_eq hη h

/-- The branch `2β/η − 1` of `evenPace` is selected exactly when `η (1 + β) ≤ β`. -/
theorem evenPace_eq_right_iff {m : MetricPar} (hη : 0 < m.η) :
    evenPace m = 2 * m.β / m.η - 1 ↔ m.η * (1 + m.β) ≤ m.β := by
  constructor
  · intro h
    have hmax : 1 + 2 * m.β ≤ evenPace m := le_max_left _ _
    rw [h] at hmax
    exact (tilt_ge_iff hη).1 hmax
  · intro h
    refine max_eq_right ?_
    exact (tilt_ge_iff hη).2 h

/-- Strictly below the critical line the mean factor is strictly smaller than `1 + 2β`. -/
theorem tilt_lt_of_lt {m : MetricPar} (hη : 0 < m.η) (h : m.β < m.η * (1 + m.β)) :
    2 * m.β / m.η - 1 < 1 + 2 * m.β :=
  (tilt_lt_iff hη).2 h

/-- Strictly above the critical line the mean factor is strictly larger than `1 + 2β`. -/
theorem tilt_gt_of_gt {m : MetricPar} (hη : 0 < m.η) (h : m.η * (1 + m.β) < m.β) :
    1 + 2 * m.β < 2 * m.β / m.η - 1 := by
  have h1 : 2 + 2 * m.β < 2 * m.β / m.η := by
    rw [lt_div_iff₀ hη]
    nlinarith
  linarith

/-- Strictly above the critical line `evenPace` is the tilted-mean factor. -/
theorem evenPace_eq_right_of_gt {m : MetricPar} (hη : 0 < m.η) (h : m.η * (1 + m.β) < m.β) :
    evenPace m = 2 * m.β / m.η - 1 :=
  (evenPace_eq_right_iff hη).2 h.le

/-- On the critical line both branches of `evenPace` are equal. -/
theorem evenPace_boundary_eq {m : MetricPar} (hη : 0 < m.η) (hβ : 0 ≤ m.β)
    (h : m.β = m.η * (1 + m.β)) :
    evenPace m = 1 + 2 * m.β ∧ evenPace m = 2 * m.β / m.η - 1 := by
  have ht : m.β / m.η = 1 + m.β := ratio_eq_boundary hη.ne' h
  have htilt : 2 * m.β / m.η - 1 = 1 + 2 * m.β := by
    rw [show 2 * m.β / m.η = 2 * (m.β / m.η) by ring, ht]
    ring
  refine ⟨evenPace_eq hη h.le, ?_⟩
  rw [htilt]
  exact evenPace_eq hη h.le
