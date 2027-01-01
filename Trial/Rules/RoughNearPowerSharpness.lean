import Trial.Rules.RoughBothLeast
import Trial.Rules.RoughGrowsLeast

/-!
# `near_power` is not the least bound when chances and times can be wrong

`near_both` gives the smaller bound `ruleP`, and `both_grow` shows that this bound is
approached by valid examples.  This file makes the comparison with `powerSharp` explicit.
The two bounds agree at ranks zero and one.  If `β > 0` and `ε > 0`, they differ strictly
at rank two, so `powerSharp` is a valid but non-least bound.  The power-only characterisation
`nearPowerBounds_iff` identifies `ruleP` as the least bound on the same explicit class of
tree hierarchies used by `bothBounds_iff`.
-/

namespace SafeAgents.Rough.NearPowerSharpness

open SafeAgents SafeAgents.Rough Hierarchy Constrained OpenHier Finset

variable {m : MetricPar} {ε ε₀ : ℝ}

/-- The power bound from `near_both` is nowhere above `powerSharp`. -/
theorem ruleP_le_powerSharp (hβ : 0 ≤ m.β) (hη : 0 < m.η)
    (hε : 0 ≤ ε) (h0 : 0 ≤ ε₀) (n : ℕ) :
    ruleP m ε ε₀ n ≤ powerSharp m ε ε₀ n := by
  induction n with
  | zero => exact (powerSharp_zero m ε ε₀).ge
  | succ n ih =>
      rw [ruleP_succ, powerSharp_succ]
      have hL := (rule_le_sharp (m := m) hβ hη hε h0 n).2
      have hs : shiftOf m ε (ruleL m ε ε₀ n) ≤
          2 * (m.β * (sharp m ε ε₀ n + ε / m.η)) := by
        unfold shiftOf
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (add_le_add hL le_rfl) hβ) (by norm_num)
      linarith

/-- At the edge, `ruleP` and `powerSharp` agree. -/
theorem ruleP_eq_powerSharp_zero (m : MetricPar) (ε ε₀ : ℝ) :
    ruleP m ε ε₀ 0 = powerSharp m ε ε₀ 0 := by
  rw [powerSharp_zero]
  rfl

/-- With one move left, `ruleP` and `powerSharp` agree. -/
theorem ruleP_eq_powerSharp_one (m : MetricPar) (ε ε₀ : ℝ) :
    ruleP m ε ε₀ 1 = powerSharp m ε ε₀ 1 := by
  rw [ruleP_succ, powerSharp_succ, ruleP_eq_powerSharp_zero]
  have hL : ruleL m ε ε₀ 0 = sharp m ε ε₀ 0 := by
    simp [ruleL, ruleBounds, sharp]
  rw [hL]
  unfold shiftOf
  ring

/-- After one move the long-term-level bound used by `near_both` is strictly below
the older `sharp` bound when both the reaction and the chance/time error are positive. -/
theorem ruleL_one_lt_sharp (hβ : 0 < m.β) (hη : 0 < m.η)
    (hε : 0 < ε) (h0 : 0 ≤ ε₀) :
    ruleL m ε ε₀ 1 < sharp m ε ε₀ 1 := by
  rcases le_total 1 m.η with hη1 | hη1
  · have hp := (rule_slow (m := m) hβ.le hη1 hε.le h0 0).1
    have hl := (rule_slow (m := m) hβ.le hη1 hε.le h0 0).2
    simp only [zero_add, pow_zero, pow_one, range_one, sum_singleton, one_mul] at hp hl
    rw [hp] at hl
    have hg : sharp m ε ε₀ 1 = ruleL m ε ε₀ 1 + 2 * m.β * ε := by
      rw [hl]
      simp only [sharp, pow_one, Nat.cast_one, one_mul]
      unfold pace
      rw [max_eq_left ((div_le_one hη).2 hη1)]
      field_simp [hη.ne']
      ring
    rw [hg]
    have : 0 < 2 * m.β * ε := by positivity
    linarith
  · have hl := (rule_fast (m := m) hβ.le hη hη1 hε.le h0 0).2
    simp only [zero_add, pow_zero, pow_one, range_one, sum_singleton, one_mul] at hl
    have hg : sharp m ε ε₀ 1 = ruleL m ε ε₀ 1 + (2 * m.β / m.η) * ε := by
      rw [hl]
      simp only [sharp, pow_one, Nat.cast_one, one_mul]
      unfold pace
      rw [max_eq_right ((one_le_div hη).2 hη1)]
      field_simp [hη.ne']
      ring
    rw [hg]
    have : 0 < (2 * m.β / m.η) * ε := by positivity
    linarith

/-- The first strict gap between the two power bounds occurs at rank two. -/
theorem ruleP_lt_powerSharp_two (hβ : 0 < m.β) (hη : 0 < m.η)
    (hε : 0 < ε) (h0 : 0 ≤ ε₀) :
    ruleP m ε ε₀ 2 < powerSharp m ε ε₀ 2 := by
  rw [show 2 = 1 + 1 by omega, ruleP_succ, powerSharp_succ,
    ruleP_eq_powerSharp_one]
  have hL := ruleL_one_lt_sharp (m := m) (ε := ε) (ε₀ := ε₀) hβ hη hε h0
  have hm : m.β * (ruleL m ε ε₀ 1 + ε / m.η) <
      m.β * (sharp m ε ε₀ 1 + ε / m.η) := by
    have hadd : ruleL m ε ε₀ 1 + ε / m.η < sharp m ε ε₀ 1 + ε / m.η := by
      linarith
    exact mul_lt_mul_of_pos_left hadd hβ
  have hs : shiftOf m ε (ruleL m ε ε₀ 1) <
      2 * (m.β * (sharp m ε ε₀ 1 + ε / m.η)) := by
    unfold shiftOf
    exact mul_lt_mul_of_pos_left hm (by norm_num)
  linarith

/-- Numbers `F n` bound the power error on the explicit tree hierarchies of
`RoughBothLeast`: one person, one model, two robot actions, and consistent behaviour
in both hierarchies. -/
def NearPowerBounds (m : MetricPar) (ε ε₀ : ℝ) (F : ℕ → ℝ) : Prop :=
  ∀ N N' : OpenHier Unit Unit Bool Unit TreeSt, N.par = m → Near N N' ε ε₀ → N.Ok →
    N'.Ok → N.Sound → N'.Sound → (∀ s, Upto (m.η * ε₀) (N.edgeVL s) (N'.edgeVL s)) →
      ∀ p p', N.Consistent p → N'.Consistent p' → ∀ s,
        |N.P p s - N'.P p' s| ≤ F (N.base.rank s)

/-- **The least power bounds when chances, times and edge values can all be wrong.**
On the explicit tree class, `F` is valid exactly when it majorises `ruleP` at every rank.
The reverse direction is `near_both`, hence it also applies to arbitrary hierarchies;
the forward direction uses the matching lower examples `both_grow`. -/
theorem nearPowerBounds_iff (hζ : 0 < m.ζ) (hξ : 0 < m.ξ) (hη : 0 < m.η)
    (hβ : 0 < m.β) (hp₀ : 0 < m.p₀) (hω : 0 < m.ωr)
    (hε : 0 ≤ ε) (h0 : 0 ≤ ε₀) {F : ℕ → ℝ} :
    NearPowerBounds m ε ε₀ F ↔ ∀ n, ruleP m ε ε₀ n ≤ F n := by
  refine ⟨fun hF n => ?_, fun hF N N' h1 h2 h3 h4 h5 h6 h7 p p' h8 h9 s => ?_⟩
  · obtain ⟨N, N', k1, k2, k3, k4, k5, k6, k7, p, p', k8, k9, k10⟩ :=
      both_grow hζ hξ hη hβ hp₀ hω hε h0
    have key := hF N N' k1 k2 k3 k4 k5 k6 k7 p p' k8 k9
    apply le_of_forall_lt
    intro B hB
    obtain ⟨s, hs, hs'⟩ := (k10 n).2 B hB
    exact hs'.trans_le (hs ▸ key s)
  · subst h1
    exact ((near_both h2 h7 h3 h4 h5 h6 hξ hη hβ.le hε h0 h8 h9 s).2.1).trans (hF _)

/-- **`powerSharp` is valid but is not least when `β > 0` and `ε > 0`.**
The first component is the bound from `near_power`, restricted to the explicit tree class.
The second supplies the strictly smaller valid bound `ruleP`, with a strict inequality at
rank two.  By `nearPowerBounds_iff`, no valid bound on this class can go below `ruleP`. -/
theorem near_power_not_least (hζ : 0 < m.ζ) (hξ : 0 < m.ξ) (hη : 0 < m.η)
    (hβ : 0 < m.β) (hp₀ : 0 < m.p₀) (hω : 0 < m.ωr)
    (hε : 0 < ε) (h0 : 0 ≤ ε₀) :
    NearPowerBounds m ε ε₀ (powerSharp m ε ε₀) ∧
      ∃ F, NearPowerBounds m ε ε₀ F ∧ ∃ n, F n < powerSharp m ε ε₀ n := by
  constructor
  · intro N N' h1 h2 h3 h4 h5 h6 h7 p p' h8 h9 s
    subst h1
    exact (near_power h2 h7 h3 h4 h5 h6 hξ hη hβ.le hε.le h0 h8 h9 s).2
  · refine ⟨ruleP m ε ε₀, ?_, 2, ruleP_lt_powerSharp_two hβ hη hε h0⟩
    intro N N' h1 h2 h3 h4 h5 h6 h7 p p' h8 h9 s
    subst h1
    exact (near_both h2 h7 h3 h4 h5 h6 hξ hη hβ.le hε.le h0 h8 h9 s).2.1

end SafeAgents.Rough.NearPowerSharpness
