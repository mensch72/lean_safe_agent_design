import Trial.Rules.RoughPacedEven
import Trial.Rules.RoughActionBudgetGap

/-!
# Horizon asymptotics for fixed action budgets

This module studies the closed-form paced bounds as the number of moves grows.  It proves
that `pacedPower β g ε₀ n / g^n` has the explicit limit `(2β / (g - 1)) * ε₀`, gives a
two-sided geometric estimate, and shows that no valid fixed-budget bound sequence can have a
geometric majorant with base smaller than `1 + 2β`.  The last result applies in particular to
every budget `K ≥ 3`; its proof uses the existing two-action lower-bound witnesses, not a new
scalar menu optimization.
-/

namespace SafeAgents.Rough.HorizonGrowth

open Filter
open scoped Topology

/-- A positive geometric majorant cannot have base smaller than the base of a positive
geometric lower bound.  The constant factors may be arbitrary, with `C ≥ 0`. -/
lemma le_of_forall_pow_mul_le_mul_pow {r g C ε : ℝ} (hr : 0 < r) (hC : 0 ≤ C)
    (hε : 0 < ε) (h : ∀ n : ℕ, r ^ n * ε ≤ C * g ^ n) : r ≤ g := by
  have h1 := h 1
  simp only [pow_one] at h1
  have hg : 0 < g := by
    by_contra! hg
    have hCg : C * g ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hC hg
    linarith [mul_pos hr hε]
  by_contra! hgr
  have hratio : 1 < r / g := (one_lt_div hg).2 hgr
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (C / ε) hratio
  have hle := h n
  have hid : r ^ n = (r / g) ^ n * g ^ n := by
    rw [div_pow]
    field_simp [hg.ne']
  rw [hid] at hle
  have hgpow : 0 < g ^ n := pow_pos hg n
  have hcancel : (r / g) ^ n * ε ≤ C := by
    apply (mul_le_mul_iff_left₀ hgpow).1
    convert hle using 1
    ring
  have hle' : (r / g) ^ n ≤ C / ε := (le_div_iff₀ hε).2 hcancel
  exact (not_le_of_gt hn) hle'

/-- The paced power bound is trapped between two explicit geometric sequences.  The lower
coefficient is positive when `β > 0`, so in that case both sides have exactly base `g`. -/
theorem pacedPower_geometric_bounds {β g ε₀ : ℝ} (hβ : 0 ≤ β) (hg : 1 < g)
    (hbase : 1 + 2 * β ≤ g) (hε : 0 ≤ ε₀) (n : ℕ) :
    (2 * β / (g - 1)) * (g ^ n * ε₀) ≤ pacedPower β g ε₀ n ∧
      pacedPower β g ε₀ n ≤ g ^ n * ε₀ := by
  have hgden : 0 < g - 1 := sub_pos.mpr hg
  have ha1 : 2 * β / (g - 1) ≤ 1 := by
    apply (div_le_iff₀ hgden).2
    linarith
  constructor
  · calc
      (2 * β / (g - 1)) * (g ^ n * ε₀) ≤
          (2 * β / (g - 1)) * (g ^ n * ε₀) +
            (1 - 2 * β / (g - 1)) * ε₀ :=
        le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr ha1) hε)
      _ = pacedPower β g ε₀ n := by
        rw [pacedPower]
        ring
  · exact pacedPower_le hβ hg.le hbase hε n

/-- The lower geometric coefficient is strictly positive for positive softness. -/
theorem pacedPower_geometric_coeff_pos {β g : ℝ} (hβ : 0 < β) (hg : 1 < g) :
    0 < 2 * β / (g - 1) :=
  div_pos (mul_pos (by norm_num) hβ) (sub_pos.mpr hg)

/-- Exact asymptotic constant of the paced power bound relative to `g^n`. -/
theorem tendsto_pacedPower_div_pow {β g ε₀ : ℝ} (hg : 1 < g) :
    Tendsto (fun n : ℕ => pacedPower β g ε₀ n / g ^ n) atTop
      (𝓝 ((2 * β / (g - 1)) * ε₀)) := by
  have hg0 : 0 < g := zero_lt_one.trans hg
  have hg1ne : g - 1 ≠ 0 := sub_ne_zero.mpr hg.ne'
  have hpow : Tendsto (fun n : ℕ => (g⁻¹) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr hg0.le)
      (inv_lt_one_of_one_lt₀ hg)
  have hlim : Tendsto
      (fun n : ℕ => (2 * β / (g - 1)) * ε₀ +
        ((1 - 2 * β / (g - 1)) * ε₀) * (g⁻¹) ^ n) atTop
      (𝓝 ((2 * β / (g - 1)) * ε₀ +
        ((1 - 2 * β / (g - 1)) * ε₀) * 0)) :=
    tendsto_const_nhds.add (hpow.const_mul _)
  have heq : (fun n : ℕ => pacedPower β g ε₀ n / g ^ n) =
      (fun n : ℕ => (2 * β / (g - 1)) * ε₀ +
        ((1 - 2 * β / (g - 1)) * ε₀) * (g⁻¹) ^ n) := by
    funext n
    rw [pacedPower, inv_pow]
    field_simp [pow_ne_zero n hg0.ne', hg1ne]
    ring
  rw [heq]
  simpa using hlim

/-- Normalizing by the long-term bound `g^n * ε₀` removes the initial-error factor from
the asymptotic constant. -/
theorem tendsto_pacedPower_div_longTerm {β g ε₀ : ℝ} (hg : 1 < g) (hε : 0 < ε₀) :
    Tendsto (fun n : ℕ => pacedPower β g ε₀ n / (g ^ n * ε₀)) atTop
      (𝓝 (2 * β / (g - 1))) := by
  have h := (tendsto_pacedPower_div_pow (β := β) (g := g) (ε₀ := ε₀) hg).div_const ε₀
  have heq : (fun n : ℕ => pacedPower β g ε₀ n / (g ^ n * ε₀)) =
      (fun n : ℕ => (pacedPower β g ε₀ n / g ^ n) / ε₀) := by
    funext n
    field_simp [hε.ne']
  rw [heq]
  convert h using 1
  field_simp [hε.ne']

/-- The same exact asymptotic constant for the original `evenPower` formula. -/
theorem tendsto_evenPower_div_pow {m : MetricPar} {ε₀ : ℝ} (hg : 1 < evenPace m) :
    Tendsto (fun n : ℕ => evenPower m ε₀ n / evenPace m ^ n) atTop
      (𝓝 ((2 * m.β / (evenPace m - 1)) * ε₀)) := by
  simpa only [evenPower, pacedPower] using
    (tendsto_pacedPower_div_pow (β := m.β) (g := evenPace m) (ε₀ := ε₀) hg)

/-- The normalized asymptotic constant for the original `evenPower` formula. -/
theorem tendsto_evenPower_div_longTerm {m : MetricPar} {ε₀ : ℝ}
    (hg : 1 < evenPace m) (hε : 0 < ε₀) :
    Tendsto (fun n : ℕ => evenPower m ε₀ n / (evenPace m ^ n * ε₀)) atTop
      (𝓝 (2 * m.β / (evenPace m - 1))) := by
  simpa only [evenPower, pacedPower] using
    (tendsto_pacedPower_div_longTerm (β := m.β) (g := evenPace m) (ε₀ := ε₀) hg hε)

/-- On the strict high-`β` side, the normalized power/long-term upper-bound ratio has the
explicit limit `β * η / (β - η)`. -/
theorem tendsto_evenPower_div_longTerm_high {m : MetricPar} {ε₀ : ℝ}
    (hη : 0 < m.η) (hβ : 0 < m.β) (hhigh : m.η * (1 + m.β) < m.β)
    (hε : 0 < ε₀) :
    Tendsto (fun n : ℕ => evenPower m ε₀ n /
      ((2 * m.β / m.η - 1) ^ n * ε₀)) atTop
      (𝓝 (m.β * m.η / (m.β - m.η))) := by
  have hβη : m.η < m.β := by
    nlinarith [mul_pos hη hβ]
  have hg : 1 < evenPace m := by
    rw [evenPace_eq_right_of_gt hη hhigh]
    have hdiv : 2 < 2 * m.β / m.η := by
      apply (lt_div_iff₀ hη).2
      nlinarith
    linarith
  have h := tendsto_evenPower_div_longTerm (m := m) (ε₀ := ε₀) hg hε
  rw [evenPace_eq_right_of_gt hη hhigh] at h
  have hβηden : 0 < m.β - m.η := sub_pos.mpr hβη
  have hcoef : 2 * m.β / (2 * m.β / m.η - 1 - 1) =
      m.β * m.η / (m.β - m.η) := by
    have hrewrite : 2 * m.β / m.η - 1 - 1 = 2 * (m.β - m.η) / m.η := by
      field_simp [hη.ne']
      ring
    rw [hrewrite]
    field_simp [hη.ne', hβηden.ne']
  simpa only [hcoef] using h

/-- Two-sided geometric estimates for the original `evenPower` formula. -/
theorem evenPower_geometric_bounds {m : MetricPar} {ε₀ : ℝ} (hβ : 0 ≤ m.β)
    (hg : 1 < evenPace m) (hε : 0 ≤ ε₀) (n : ℕ) :
    (2 * m.β / (evenPace m - 1)) * (evenPace m ^ n * ε₀) ≤ evenPower m ε₀ n ∧
      evenPower m ε₀ n ≤ evenPace m ^ n * ε₀ := by
  have hbase : 1 + 2 * m.β ≤ evenPace m := by
    exact le_max_left _ _
  simpa only [evenPower, pacedPower] using
    (pacedPower_geometric_bounds (β := m.β) (g := evenPace m) (ε₀ := ε₀)
      hβ hg hbase hε n)

/-- **Fixed-budget exponential lower rate for the long-term bound.**  If a valid bound sequence
for any budget `K ≥ 2` has a geometric majorant `C * g^n`, then its base is at least `1 + 2β`.
In particular this applies to every `K ≥ 3`. -/
theorem lowerPace_le_of_geometric_upper_left {m : MetricPar} {K : ℕ}
    (hζ : 0 < m.ζ) (hξ : 0 < m.ξ) (hη : 0 < m.η) (hβ : 0 < m.β)
    (hp₀ : 0 < m.p₀) (hω : 0 < m.ωr) {ε₀ C g : ℝ} (hε : 0 < ε₀) (hC : 0 ≤ C)
    (hK : 2 ≤ K) {E F : ℕ → ℝ} (hvalid : EvenBoundsAtMost m K ε₀ E F)
    (hupper : ∀ n, E n ≤ C * g ^ n) : 1 + 2 * m.β ≤ g := by
  refine le_of_forall_pow_mul_le_mul_pow (r := 1 + 2 * m.β) (g := g) (C := C)
    (ε := ε₀) (by positivity) hC hε ?_
  intro n
  exact ((BudgetGap.evenBoundsAtMost_lower_of_two_le hζ hξ hη hβ hp₀ hω hε.le hK
    hvalid n).1).trans (hupper n)

/-- **Fixed-budget exponential lower rate for the power bound.**  This is the power-bound
companion of `lowerPace_le_of_geometric_upper_left`. -/
theorem lowerPace_le_of_geometric_upper_right {m : MetricPar} {K : ℕ}
    (hζ : 0 < m.ζ) (hξ : 0 < m.ξ) (hη : 0 < m.η) (hβ : 0 < m.β)
    (hp₀ : 0 < m.p₀) (hω : 0 < m.ωr) {ε₀ C g : ℝ} (hε : 0 < ε₀) (hC : 0 ≤ C)
    (hK : 2 ≤ K) {E F : ℕ → ℝ} (hvalid : EvenBoundsAtMost m K ε₀ E F)
    (hupper : ∀ n, F n ≤ C * g ^ n) : 1 + 2 * m.β ≤ g := by
  refine le_of_forall_pow_mul_le_mul_pow (r := 1 + 2 * m.β) (g := g) (C := C)
    (ε := ε₀) (by positivity) hC hε ?_
  intro n
  exact ((BudgetGap.evenBoundsAtMost_lower_of_two_le hζ hξ hη hβ hp₀ hω hε.le hK
    hvalid n).2).trans (hupper n)

end SafeAgents.Rough.HorizonGrowth
