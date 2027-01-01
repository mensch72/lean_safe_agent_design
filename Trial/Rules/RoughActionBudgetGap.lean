import Trial.Rules.RoughActionBudget
import Trial.Rules.RoughEvenBoundary

/-!
# Structural lower and upper bounds for fixed action budgets

For every budget `K ≥ 2`, the `Bool` action type automatically obeys the menu budget.  The
existing `error_grows` family therefore applies unchanged, in every parameter regime, and forces
both valid bound sequences to majorise `(1 + 2β)^n ε₀`.  On the other side, `evenBounds_of`
gives the unrestricted equal-length upper bounds for every `K`.

In the high-`β` regime the upper long-term pace simplifies to `2β/η - 1`.  These are lower and
upper bounds, not an exact characterisation for `K ≥ 2`: closing the gap between them remains
open.  The exact one-action characterisation is in `OneActionBounds.lean`.
-/

namespace SafeAgents.Rough.BudgetGap

open Hierarchy Constrained OpenHier Finset

/-- Restricting a budget bound to `Bool` loses no hierarchies when `K ≥ 2`. -/
theorem evenBounds_bool_of_atMost {m : MetricPar} {K : ℕ} (hK : 2 ≤ K) {ε₀ : ℝ}
    {E F : ℕ → ℝ} (h : EvenBoundsAtMost m K ε₀ E F) : EvenBounds Bool m ε₀ E F :=
  (evenBoundsMenu_iff_evenBounds_of_card_le (Ar := Bool) (by simpa using hK)).1 (h Bool)

/-- **Two-action lower bound for every fixed budget `K ≥ 2`, in every regime.** The existing
`error_grows` witnesses have equal-length moves and two actions, so they obey every such budget.
They approach `(1 + 2β)^n ε₀` from below for both `L` and `P`. -/
theorem evenBoundsAtMost_lower_of_two_le {m : MetricPar} (hζ : 0 < m.ζ) (hξ : 0 < m.ξ)
    (hη : 0 < m.η) (hβ : 0 < m.β) (hp₀ : 0 < m.p₀) (hω : 0 < m.ωr) {ε₀ : ℝ}
    (h0 : 0 ≤ ε₀) {K : ℕ} (hK : 2 ≤ K) {E F : ℕ → ℝ}
    (h : EvenBoundsAtMost m K ε₀ E F) (n : ℕ) :
    (1 + 2 * m.β) ^ n * ε₀ ≤ E n ∧ (1 + 2 * m.β) ^ n * ε₀ ≤ F n := by
  have key : ∀ B, B < (1 + 2 * m.β) ^ n * ε₀ → B < E n ∧ B < F n := by
    intro B hB
    obtain ⟨N, N', k1, k2, k3, k4, k5, k6, k7, k0, p, p', k8, k9, s, k10, k11, k12⟩ :=
      error_grows hζ hξ hη hβ hp₀ hω h0 n hB
    have hEven : EvenMoves N := fun i x _ => ⟨1, fun a _ => k0 i x a⟩
    have hbudget : MenuCardLe K N := menuCardLe_of_card_le (by simpa using hK) N
    have hb := h Bool N N' k1 hEven hbudget k2 k3 k4 k5 k6 k7 p p' k8 k9 s
    rw [k10, abs_sub_comm, abs_sub_comm (N.P p s)] at hb
    exact ⟨(k12.trans_le (le_abs_self _)).trans_le hb.1,
      (k11.trans_le (le_abs_self _)).trans_le hb.2⟩
  exact ⟨le_of_forall_lt fun B hB => (key B hB).1,
    le_of_forall_lt fun B hB => (key B hB).2⟩

/-- The unrestricted equal-length formulas are valid for every action budget. -/
theorem evenBoundsAtMost_generic_upper {m : MetricPar} (hξ : 0 < m.ξ) (hη : 0 < m.η)
    (hβ : 0 ≤ m.β) {ε₀ : ℝ} (h0 : 0 ≤ ε₀) (K : ℕ) :
    EvenBoundsAtMost m K ε₀ (fun n => evenPace m ^ n * ε₀) (evenPower m ε₀) :=
  evenBoundsAtMost_of_forall fun Ar => evenBounds_of hξ hη hβ h0 Ar

/-- Any sequences majorising the unrestricted equal-length formulas are valid for every budget. -/
theorem evenBoundsAtMost_of_upper_le {m : MetricPar} (hξ : 0 < m.ξ) (hη : 0 < m.η)
    (hβ : 0 ≤ m.β) {ε₀ : ℝ} (h0 : 0 ≤ ε₀) (K : ℕ) {E F : ℕ → ℝ}
    (hle : ∀ n, evenPace m ^ n * ε₀ ≤ E n ∧ evenPower m ε₀ n ≤ F n) :
    EvenBoundsAtMost m K ε₀ E F := by
  intro Ar
  exact evenBoundsMenu_mono_bounds (fun n => (hle n).1) (fun n => (hle n).2)
    (evenBounds_imp_menu (evenBounds_of hξ hη hβ h0 Ar))

/-- The power formula with the high-`β` branch written explicitly. -/
theorem evenPower_eq_of_high {m : MetricPar} (hη : 0 < m.η)
    (hregime : m.η * (1 + m.β) ≤ m.β) (ε₀ : ℝ) (n : ℕ) :
    evenPower m ε₀ n =
      (1 + 2 * m.β / ((2 * m.β / m.η - 1) - 1) *
        ((2 * m.β / m.η - 1) ^ n - 1)) * ε₀ := by
  rw [evenPower, (evenPace_eq_right_iff hη).2 hregime]

/-- Explicit high-`β` upper bounds for every fixed action budget. -/
theorem evenBoundsAtMost_high_upper {m : MetricPar} (hξ : 0 < m.ξ) (hη : 0 < m.η)
    (hβ : 0 < m.β) (hregime : m.η * (1 + m.β) ≤ m.β) {ε₀ : ℝ} (h0 : 0 ≤ ε₀) (K : ℕ) :
    EvenBoundsAtMost m K ε₀ (fun n => (2 * m.β / m.η - 1) ^ n * ε₀)
      (fun n => (1 + 2 * m.β / ((2 * m.β / m.η - 1) - 1) *
        ((2 * m.β / m.η - 1) ^ n - 1)) * ε₀) := by
  have h := evenBoundsAtMost_generic_upper hξ hη hβ.le h0 K
  rw [show evenPace m = 2 * m.β / m.η - 1 from (evenPace_eq_right_iff hη).2 hregime] at h
  have hF : evenPower m ε₀ = (fun n =>
      (1 + 2 * m.β / ((2 * m.β / m.η - 1) - 1) *
        ((2 * m.β / m.η - 1) ^ n - 1)) * ε₀) := by
    funext n
    exact evenPower_eq_of_high hη hregime ε₀ n
  rwa [hF] at h

/-- **The currently proved high-`β` sandwich for `K ≥ 2`.** Validity implies the two-action
lower bounds; majorising the explicit unrestricted formulas implies validity.  Equality of the
least bounds with either side is not asserted. -/
theorem evenBoundsAtMost_high_sandwich {m : MetricPar} (hζ : 0 < m.ζ) (hξ : 0 < m.ξ)
    (hη : 0 < m.η) (hβ : 0 < m.β) (hp₀ : 0 < m.p₀) (hω : 0 < m.ωr)
    (hregime : m.η * (1 + m.β) ≤ m.β) {ε₀ : ℝ} (h0 : 0 ≤ ε₀) {K : ℕ} (hK : 2 ≤ K)
    {E F : ℕ → ℝ} :
    (EvenBoundsAtMost m K ε₀ E F →
      ∀ n, (1 + 2 * m.β) ^ n * ε₀ ≤ E n ∧ (1 + 2 * m.β) ^ n * ε₀ ≤ F n) ∧
    ((∀ n, (2 * m.β / m.η - 1) ^ n * ε₀ ≤ E n ∧
      (1 + 2 * m.β / ((2 * m.β / m.η - 1) - 1) *
        ((2 * m.β / m.η - 1) ^ n - 1)) * ε₀ ≤ F n) →
      EvenBoundsAtMost m K ε₀ E F) := by
  constructor
  · intro h n
    exact evenBoundsAtMost_lower_of_two_le hζ hξ hη hβ hp₀ hω h0 hK h n
  · intro hle
    have h := evenBoundsAtMost_high_upper hξ hη hβ hregime h0 K
    intro Ar
    exact evenBoundsMenu_mono_bounds (fun n => (hle n).1) (fun n => (hle n).2) (h Ar)

/-- Strictly above the critical line, the proved lower and upper long-term pacing factors are
strictly different. -/
theorem high_lowerPace_lt_upperPace {m : MetricPar} (hη : 0 < m.η)
    (hregime : m.η * (1 + m.β) < m.β) :
    1 + 2 * m.β < 2 * m.β / m.η - 1 :=
  tilt_gt_of_gt hη hregime

end SafeAgents.Rough.BudgetGap
