import Trial.Power.Axioms.RoughSoftWaitContraction
import Mathlib

/-!
# The boundary `s = 1` of the repeated soft-rule scalar recurrence

This module separates two notions that coincide in the strict long-stay regime
but not at the boundary.  At `s = 1`, pointwise strict contraction is equivalent
to `2 * g ≤ 1`, whereas a single uniform contraction factor below one exists
exactly when `2 * g < 1`.  The rate form uses `g = exp (-(ωr * d))` and
`s = β / η`, so the boundary is `β = η`.

The final theorem is only an unboundedness statement over jointly chosen finite
bit counts and horizons.  It does not assert an exponential lower bound at a
fixed horizon, convergence of a path-space law, or a boundedness assertion at
the equality `2 * g = 1`.
-/

namespace SafeAgents.TwoRates.RoughSoftWaitBoundary

open Filter Topology
open SafeAgents.TwoRates.RoughSoftWaitRecurrence
open SafeAgents.TwoRates.RoughSoftWaitObstruction
open SafeAgents.TwoRates.RoughSoftWaitContraction

/-- At the boundary exponent one, the scalar factor is `2R / (1 + R)`. -/
theorem phi_one_eq (R : ℝ) : phi 1 R = 2 * R / (1 + R) := by
  unfold phi
  rw [Real.rpow_one]
  ring

/-- Pointwise strict contraction at `s = 1`, after clearing the positive
 denominator and the positive ratio. -/
theorem g_phi_one_lt_iff {g R : ℝ} (hR : 0 < R) :
    g * phi 1 R < R ↔ 2 * g < 1 + R := by
  have hd : 0 < 1 + R := by linarith
  have hform : g * phi 1 R = (2 * g * R) / (1 + R) := by
    rw [phi_one_eq]
    ring
  rw [hform, div_lt_iff₀ hd]
  constructor
  · intro h
    exact lt_of_mul_lt_mul_right (by simpa only [mul_comm] using h) hR.le
  · intro h
    simpa only [mul_comm, mul_left_comm, mul_assoc] using
      (mul_lt_mul_of_pos_right h hR)

/-- The non-strict form used for a uniform contraction factor. -/
theorem g_phi_one_le_iff {g ρ R : ℝ} (hR : 0 < R) :
    g * phi 1 R ≤ ρ * R ↔ 2 * g ≤ ρ * (1 + R) := by
  have hd : 0 < 1 + R := by linarith
  have hform : g * phi 1 R = (2 * g * R) / (1 + R) := by
    rw [phi_one_eq]
    ring
  rw [hform, div_le_iff₀ hd]
  constructor
  · intro h
    exact le_of_mul_le_mul_right
      (by simpa only [mul_comm, mul_left_comm, mul_assoc] using h) hR
  · intro h
    simpa only [mul_comm, mul_left_comm, mul_assoc] using
      (mul_le_mul_of_nonneg_right h hR.le)

/-- **Sharp pointwise boundary criterion.**  For every real `g`, strict
contraction at every positive ratio holds exactly when `2g ≤ 1`.  Equality is
included because the supremum as `R → 0` is not attained at a positive `R`. -/
theorem strict_contraction_one_iff (g : ℝ) :
    (∀ {R : ℝ}, 0 < R → g * phi 1 R < R) ↔ 2 * g ≤ 1 := by
  constructor
  · intro h
    by_contra hn
    have hg : 1 < 2 * g := lt_of_not_ge hn
    let R : ℝ := (2 * g - 1) / 2
    have hR : 0 < R := by
      dsimp [R]
      linarith
    have hc := (g_phi_one_lt_iff (g := g) hR).1 (h hR)
    dsimp [R] at hc
    linarith
  · intro hg R hR
    apply (g_phi_one_lt_iff hR).2
    linarith

/-- **Sharp uniform boundary criterion.**  A positive factor `ρ < 1` works at
all positive ratios exactly when `2g < 1`.  At `2g = 1`, pointwise contraction
still holds, but the required factor would have to approach one as `R → 0`. -/
theorem uniform_contraction_one_iff (g : ℝ) :
    (∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧
      ∀ {R : ℝ}, 0 < R → g * phi 1 R ≤ ρ * R) ↔ 2 * g < 1 := by
  constructor
  · rintro ⟨ρ, hρ0, hρ1, h⟩
    by_contra hn
    have hg : 1 ≤ 2 * g := le_of_not_gt hn
    let R : ℝ := (1 - ρ) / (2 * ρ)
    have hR : 0 < R := by
      dsimp [R]
      exact div_pos (sub_pos.mpr hρ1) (mul_pos (by norm_num) hρ0)
    have hc := (g_phi_one_le_iff (g := g) (ρ := ρ) hR).1 (h hR)
    have hRdef : ρ * (1 + R) = (1 + ρ) / 2 := by
      dsimp [R]
      field_simp [hρ0.ne']
      ring
    rw [hRdef] at hc
    linarith
  · intro hg
    let ρ : ℝ := max (1 / 2) (2 * g)
    have hρ0 : 0 < ρ := by
      exact (by norm_num : (0 : ℝ) < 1 / 2).trans_le (le_max_left _ _)
    have hρ1 : ρ < 1 := by
      exact max_lt (by norm_num) (by linarith)
    refine ⟨ρ, hρ0, hρ1, ?_⟩
    intro R hR
    apply (g_phi_one_le_iff hR).2
    have hgρ : 2 * g ≤ ρ := le_max_right _ _
    have hpos : 0 < ρ * R := mul_pos hρ0 hR
    nlinarith

/-- At `g = 1/2`, every positive ratio contracts strictly. -/
theorem strict_contraction_one_half :
    ∀ {R : ℝ}, 0 < R → (1 / 2 : ℝ) * phi 1 R < R := by
  apply (strict_contraction_one_iff (1 / 2 : ℝ)).2
  norm_num

/-- The equality case has no single uniform factor below one. -/
theorem not_uniform_contraction_one_half :
    ¬ ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧
      ∀ {R : ℝ}, 0 < R → (1 / 2 : ℝ) * phi 1 R ≤ ρ * R := by
  intro h
  have hc := (uniform_contraction_one_iff (1 / 2 : ℝ)).1 h
  norm_num at hc

/-- The exponential rate condition `2 * exp (-x) < 1` is exactly `log 2 < x`. -/
theorem two_exp_neg_lt_one_iff (x : ℝ) :
    2 * Real.exp (-x) < 1 ↔ Real.log 2 < x := by
  have hexp : 2 * Real.exp (-x) = Real.exp (Real.log 2 + -x) := by
    rw [Real.exp_add, Real.exp_log (by norm_num)]
  rw [hexp, Real.exp_lt_one_iff]
  constructor <;> intro h <;> linarith

/-- The fixed-horizon bits-first obstruction needs only `0 < s`, not `1 < s`.
This is the same iterated-limit argument as
`exists_meanWait_gt_of_uniform_long`, with its hypothesis made as weak as the
scalar convergence theorem requires. -/
theorem exists_meanWait_gt_of_uniform_long_of_pos {a g θ ζ s ρ : ℝ}
    (ha : 0 < a) (ha1 : a < 1) (hg : 0 < g) (hg1 : g < 1)
    (hθ : 0 < θ) (hζ : 0 < ζ) (hs : 0 < s)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hcontract : ∀ {X : ℝ}, 0 < X → g * phi s X ≤ ρ * X) :
    ∀ B : ℝ, ∃ (b n : ℕ), B < meanWait (natParams a g θ ζ s b) n := by
  intro B
  obtain ⟨n, hn⟩ := unbounded_limitE_of_uniform_long ha ha1 hg hg1 hs hρ0 hρ1 hcontract B
  have hlim := tendsto_state_E ha ha1 hg hg1 hθ hζ hs n
  have hev := (tendsto_order.1 hlim).1 B hn
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.1 hev
  exact ⟨K, n, hK K le_rfl⟩

/-- **All-parameter boundary unboundedness.**  For valid natural-bit parameters
with exponent `s = 1`, `2g < 1` gives arbitrarily large finite-horizon mean
waits in the iterated bits-then-horizon order.  This is not a fixed-horizon
exponential lower bound. -/
theorem exists_meanWait_gt_of_boundary_of_two_g_lt {a g θ ζ : ℝ}
    (ha : 0 < a) (ha1 : a < 1) (hg : 0 < g) (hg1 : g < 1)
    (hθ : 0 < θ) (hζ : 0 < ζ) (hg2 : 2 * g < 1) :
    ∀ B : ℝ, ∃ (b n : ℕ), B < meanWait (natParams a g θ ζ 1 b) n := by
  obtain ⟨ρ, hρ0, hρ1, hcontract⟩ := (uniform_contraction_one_iff g).2 hg2
  exact exists_meanWait_gt_of_uniform_long_of_pos ha ha1 hg hg1 hθ hζ
    (by norm_num) hρ0 hρ1 hcontract

/-- At equal rates `β = η`, the recurrence's exponent is exactly one. -/
theorem rateParams_s_eq_one_of_eq {β η ζ ωH ωr d b : ℝ}
    (hη : 0 < η) (hβη : β = η) :
    (rateParams β η ζ ωH ωr d b).s = 1 := by
  change β / η = 1
  rw [hβη]
  exact div_self hη.ne'

/-- **Rate-form uniform criterion at `β = η`.**  For the actual `rateParams`
discount `g = exp (-(ωr*d))`, a uniform scalar contraction factor exists
exactly when `log 2 < ωr*d`.  This is a criterion for the scalar recurrence,
not by itself a path-space convergence theorem. -/
theorem rate_boundary_uniform_contraction_iff {β η ζ ωH ωr d b : ℝ}
    (hη : 0 < η) (hβη : β = η) :
    (∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ ∀ {R : ℝ}, 0 < R →
      (rateParams β η ζ ωH ωr d b).g * phi (rateParams β η ζ ωH ωr d b).s R ≤ ρ * R) ↔
    Real.log 2 < ωr * d := by
  have hs : (rateParams β η ζ ωH ωr d b).s = 1 :=
    rateParams_s_eq_one_of_eq hη hβη
  change (∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ ∀ {R : ℝ}, 0 < R →
    Real.exp (-(ωr * d)) * phi (β / η) R ≤ ρ * R) ↔ _
  rw [show β / η = 1 by exact hs]
  exact (uniform_contraction_one_iff _).trans (two_exp_neg_lt_one_iff _)

/-- **Boundary unboundedness in the iterated bits-then-horizon order.**  If
`β = η` and `log 2 < ωr*d`, then for every `B` there are finite `b` and `n`
with mean wait above `B`.  The proof first uses the scalar `limitE` tail and
then fixed-horizon convergence as `b → ∞`; it gives no exponential lower bound
at fixed `n` and no assertion about the equality case `log 2 = ωr*d`. -/
theorem exists_meanWait_rate_gt_of_boundary_of_log_lt {β η ζ ωH ωr d : ℝ}
    (hη : 0 < η) (hβη : β = η) (hζ : 0 < ζ)
    (hωH : 0 < ωH) (hωr : 0 < ωr) (hd : 0 < d)
    (hlog : Real.log 2 < ωr * d) :
    ∀ B : ℝ, ∃ (b n : ℕ), B < meanWait (rateParams β η ζ ωH ωr d (b : ℝ)) n := by
  have hs : β / η = 1 := by
    rw [hβη]
    exact div_self hη.ne'
  have hg : 0 < Real.exp (-(ωr * d)) := Real.exp_pos _
  have hg1 : Real.exp (-(ωr * d)) < 1 := by
    rw [Real.exp_lt_one_iff]
    have : 0 < ωr * d := mul_pos hωr hd
    linarith
  have ha : 0 < Real.exp (-(ζ * ωH * d)) := Real.exp_pos _
  have ha1 : Real.exp (-(ζ * ωH * d)) < 1 := by
    rw [Real.exp_lt_one_iff]
    have : 0 < ζ * ωH * d := by positivity
    linarith
  have hθ : 0 < η / ζ := div_pos hη hζ
  have hg2 : 2 * Real.exp (-(ωr * d)) < 1 :=
    (two_exp_neg_lt_one_iff (ωr * d)).2 hlog
  intro B
  obtain ⟨b, n, hn⟩ := exists_meanWait_gt_of_boundary_of_two_g_lt
    ha ha1 hg hg1 hθ hζ hg2 B
  refine ⟨b, n, ?_⟩
  simpa only [rateParams, bitParams, natParams, Real.rpow_natCast, hs] using hn

end SafeAgents.TwoRates.RoughSoftWaitBoundary
