import Trial.Rules.RoughGrowsLeast
import Trial.Rules.RoughBothLeast

/-!
# The least power bound when chances and times are wrong

`near_power` uses the common bound `sharp` for the power and the long-term level.  The separate
recursions `ruleP` and `ruleL` of `RoughBoth` are smaller, and `RoughBothLeast` already supplies
matching lower examples.  This file compares the two power bounds and characterises all valid power
bounds on the same finite-tree class as `BothBounds`.
-/

namespace SafeAgents.Rough

open Hierarchy Constrained OpenHier Finset

variable {m : MetricPar} {ε ε₀ : ℝ}

/-- The power bound at the edge. -/
theorem ruleP_zero' (m : MetricPar) (ε ε₀ : ℝ) : ruleP m ε ε₀ 0 = ε₀ := rfl

/-- The long-term-level bound at the edge. -/
theorem ruleL_zero' (m : MetricPar) (ε ε₀ : ℝ) : ruleL m ε ε₀ 0 = ε₀ := rfl

/-- At the edge, `ruleP` and `powerSharp` agree. -/
theorem ruleP_zero_powerSharp (m : MetricPar) (ε ε₀ : ℝ) :
    ruleP m ε ε₀ 0 = powerSharp m ε ε₀ 0 := by
  rw [ruleP_zero', powerSharp_zero]

/-- With one move left, `ruleP` and `powerSharp` agree. -/
theorem ruleP_one_powerSharp (m : MetricPar) (ε ε₀ : ℝ) :
    ruleP m ε ε₀ 1 = powerSharp m ε ε₀ 1 := by
  rw [show 1 = 0 + 1 by rfl, ruleP_succ, powerSharp_succ, ruleP_zero', powerSharp_zero,
    ruleL_zero']
  have hs : sharp m ε ε₀ 0 = ε₀ := by simp [sharp]
  rw [hs, shiftOf]
  ring

/-- The separate power/long-term-level recursion is nowhere above `powerSharp`. -/
theorem ruleP_le_powerSharp {m : MetricPar} (hβ : 0 ≤ m.β) (hη : 0 < m.η)
    {ε ε₀ : ℝ} (hε : 0 ≤ ε) (h0 : 0 ≤ ε₀) (n : ℕ) :
    ruleP m ε ε₀ n ≤ powerSharp m ε ε₀ n := by
  induction n with
  | zero => exact (ruleP_zero_powerSharp m ε ε₀).le
  | succ n ih =>
    rw [ruleP_succ, powerSharp_succ]
    have hL := (rule_le_sharp hβ hη hε h0 n).2
    have hs : shiftOf m ε (ruleL m ε ε₀ n) ≤
        2 * (m.β * (sharp m ε ε₀ n + ε / m.η)) := by
      unfold shiftOf
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (add_le_add hL le_rfl) hβ) (by norm_num)
    linarith

/-- At one move, the exact gap between the common long-term-level bound and `ruleL`. -/
theorem sharp_one_sub_ruleL_one {m : MetricPar} (hβ : 0 ≤ m.β) (hη : 0 < m.η)
    {ε ε₀ : ℝ} (hε : 0 ≤ ε) (h0 : 0 ≤ ε₀) :
    sharp m ε ε₀ 1 - ruleL m ε ε₀ 1 =
      2 * m.β * max 1 (1 / m.η) * ε := by
  let x := shiftOf m ε ε₀
  let μ := max 1 (1 / m.η)
  have hμ : 1 / m.η ≤ μ := le_max_right _ _
  have hx : 0 ≤ x := by
    dsimp [x, shiftOf]
    positivity
  have hmax : ruleL m ε ε₀ 0 + shiftOf m ε (ruleL m ε ε₀ 0) / m.η ≤
      ruleP m ε ε₀ 0 + ε + shiftOf m ε (ruleL m ε ε₀ 0) * μ := by
    rw [ruleP_zero', ruleL_zero']
    change ε₀ + x / m.η ≤ ε₀ + ε + x * μ
    have hdiv : x / m.η ≤ x * μ := by
      rw [div_eq_mul_one_div]
      exact mul_le_mul_of_nonneg_left hμ hx
    linarith
  rw [ruleL_succ m ε ε₀ 0, max_eq_left hmax]
  simp only [sharp, pow_one, Nat.cast_one, one_mul, ruleP_zero', ruleL_zero']
  change pace m * (ε₀ + (1 + 1 / m.η) * ε) -
    (ε₀ + ε + x * μ + ε / m.η) = 2 * m.β * μ * ε
  rw [show pace m = 1 + 2 * m.β * μ by rfl, show x = 2 * (m.β * (ε₀ + ε / m.η)) by rfl]
  ring

/-- If chance/time errors and the softness are positive, `ruleL` is strictly below `sharp`
after one move. -/
theorem ruleL_one_lt_sharp {m : MetricPar} (hβ : 0 < m.β) (hη : 0 < m.η)
    {ε ε₀ : ℝ} (hε : 0 < ε) (h0 : 0 ≤ ε₀) :
    ruleL m ε ε₀ 1 < sharp m ε ε₀ 1 := by
  have hμ : 0 < max 1 (1 / m.η) := zero_lt_one.trans_le (le_max_left _ _)
  have hpos : 0 < 2 * m.β * max 1 (1 / m.η) * ε :=
    mul_pos (mul_pos (by linarith) hμ) hε
  have hd := sharp_one_sub_ruleL_one hβ.le hη hε.le h0
  linarith

/-- From two moves onward, `ruleP` is strictly smaller than `powerSharp` when `β, ε > 0`.
The nonnegativity hypotheses are those needed for the upper-bound comparison. -/
theorem ruleP_lt_powerSharp_add_two {m : MetricPar} (hβ : 0 < m.β) (hη : 0 < m.η)
    {ε ε₀ : ℝ} (hε : 0 < ε) (h0 : 0 ≤ ε₀) (k : ℕ) :
    ruleP m ε ε₀ (k + 2) < powerSharp m ε ε₀ (k + 2) := by
  induction k with
  | zero =>
    have h1 := ruleP_one_powerSharp m ε ε₀
    have hL := ruleL_one_lt_sharp (m := m) hβ hη (ε₀ := ε₀) hε h0
    have hs : shiftOf m ε (ruleL m ε ε₀ 1) < shiftOf m ε (sharp m ε ε₀ 1) := by
      unfold shiftOf
      have hadd : ruleL m ε ε₀ 1 + ε / m.η < sharp m ε ε₀ 1 + ε / m.η := by
        linarith
      exact mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hadd hβ) (by linarith)
    rw [show 0 + 2 = 1 + 1 by rfl, ruleP_succ, powerSharp_succ, h1]
    change powerSharp m ε ε₀ 1 + ε + shiftOf m ε (ruleL m ε ε₀ 1) <
      powerSharp m ε ε₀ 1 + (ε + shiftOf m ε (sharp m ε ε₀ 1))
    linarith
  | succ k ih =>
    rw [show Nat.succ k + 2 = (k + 2) + 1 by omega, ruleP_succ, powerSharp_succ]
    have hL := (rule_le_sharp hβ.le hη hε.le h0 (k + 2)).2
    have hs : shiftOf m ε (ruleL m ε ε₀ (k + 2)) ≤
        2 * (m.β * (sharp m ε ε₀ (k + 2) + ε / m.η)) := by
      unfold shiftOf
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (add_le_add hL le_rfl) hβ.le) (by norm_num)
    linarith

/-- `near_both` gives a strictly better power bound than `near_power` from horizon two onward. -/
theorem near_power_ruleP {H A Ar ι : Type} {St : ι → Type} [Fintype H] [Nonempty H]
    {N N' : OpenHier H A Ar ι St}
    (h : Near N N' ε ε₀) (hL : ∀ s, Upto (N.par.η * ε₀) (N.edgeVL s) (N'.edgeVL s))
    (hN : N.Ok) (hN' : N'.Ok) (hS : N.Sound) (hS' : N'.Sound)
    (hξ : 0 < N.par.ξ) (hη : 0 < N.par.η) (hβ : 0 ≤ N.par.β)
    (hε : 0 ≤ ε) (h0 : 0 ≤ ε₀) {p p' : Sit ι St → Ar → ℝ}
    (hc : N.Consistent p) (hc' : N'.Consistent p') (s : Sit ι St) :
    |N.P p s - N'.P p' s| ≤ ruleP N.par ε ε₀ (N.base.rank s) :=
  (near_both h hL hN hN' hS hS' hξ hη hβ hε h0 hc hc' s).2.1

/-- Numbers `F n` bound the power error on the finite-tree examples used by `BothBounds`. -/
def PowerBounds (m : MetricPar) (ε ε₀ : ℝ) (F : ℕ → ℝ) : Prop :=
  ∀ N N' : OpenHier Unit Unit Bool Unit TreeSt, N.par = m → Near N N' ε ε₀ → N.Ok →
    N'.Ok → N.Sound → N'.Sound → (∀ s, Upto (m.η * ε₀) (N.edgeVL s) (N'.edgeVL s)) →
      ∀ p p', N.Consistent p → N'.Consistent p' → ∀ s,
        |N.P p s - N'.P p' s| ≤ F (N.base.rank s)

/-- **The least power bound is `ruleP`, not `powerSharp`.**  A sequence bounds all the finite-tree
pairs exactly when it is nowhere below `ruleP`.  The reverse implication applies to all hierarchies
by `near_both`; the forward implication uses the matching examples from `both_grow`. -/
theorem powerBounds_iff {m : MetricPar} (hζ : 0 < m.ζ) (hξ : 0 < m.ξ) (hη : 0 < m.η)
    (hβ : 0 < m.β) (hp₀ : 0 < m.p₀) (hω : 0 < m.ωr) {ε ε₀ : ℝ}
    (hε : 0 ≤ ε) (h0 : 0 ≤ ε₀) {F : ℕ → ℝ} :
    PowerBounds m ε ε₀ F ↔ ∀ n, ruleP m ε ε₀ n ≤ F n := by
  constructor
  · intro hF n
    obtain ⟨N, N', k1, k2, k3, k4, k5, k6, k7, p, p', k8, k9, k10⟩ :=
      both_grow hζ hξ hη hβ hp₀ hω hε h0
    apply le_of_forall_lt
    intro B hB
    obtain ⟨s, hs, hs'⟩ := (k10 n).2 B hB
    have h := hF N N' k1 k2 k3 k4 k5 k6 k7 p p' k8 k9 s
    rw [hs] at h
    exact hs'.trans_le h
  · intro hF N N' hpar hNear hN hN' hS hS' hL p p' hc hc' s
    subst hpar
    have h := (near_both hNear hL hN hN' hS hS' hξ hη hβ.le hε h0 hc hc' s).2.1
    exact h.trans (hF _)

/-- At horizons zero and one, every valid bound on the finite-tree class is at least `powerSharp`.
Together with `near_power`, this says that `powerSharp` is exact at these two horizons. -/
theorem powerSharp_least_zero_one {m : MetricPar} (hζ : 0 < m.ζ) (hξ : 0 < m.ξ)
    (hη : 0 < m.η) (hβ : 0 < m.β) (hp₀ : 0 < m.p₀) (hω : 0 < m.ωr)
    {ε ε₀ : ℝ} (hε : 0 ≤ ε) (h0 : 0 ≤ ε₀) {F : ℕ → ℝ}
    (hF : PowerBounds m ε ε₀ F) :
    powerSharp m ε ε₀ 0 ≤ F 0 ∧ powerSharp m ε ε₀ 1 ≤ F 1 := by
  have h := (powerBounds_iff hζ hξ hη hβ hp₀ hω hε h0).1 hF
  constructor
  · rw [← ruleP_zero_powerSharp m ε ε₀]
    exact h 0
  · rw [← ruleP_one_powerSharp m ε ε₀]
    exact h 1

/-- **`powerSharp` is not the least power bound when `β, ε > 0`.**  At every horizon `k + 2`,
the valid bound `ruleP` is strictly smaller. -/
theorem powerSharp_not_least {m : MetricPar} (hζ : 0 < m.ζ) (hξ : 0 < m.ξ)
    (hη : 0 < m.η) (hβ : 0 < m.β) (hp₀ : 0 < m.p₀) (hω : 0 < m.ωr)
    {ε ε₀ : ℝ} (hε : 0 < ε) (h0 : 0 ≤ ε₀) (k : ℕ) :
    ∃ F : ℕ → ℝ, PowerBounds m ε ε₀ F ∧
      F (k + 2) < powerSharp m ε ε₀ (k + 2) := by
  refine ⟨ruleP m ε ε₀, (powerBounds_iff hζ hξ hη hβ hp₀ hω hε.le h0).2
    (fun _ => le_rfl), ?_⟩
  exact ruleP_lt_powerSharp_add_two hβ hη hε h0 k

end SafeAgents.Rough
