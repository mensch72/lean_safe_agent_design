import Trial.Rules.RoughBothLeast
import Trial.Rules.RoughGrowsLeast

/-!
# The algebraic gap between `powerSharp` and the least bound `ruleP`

`near_both` has the same hypotheses as `near_power`.  This file compares their numerical
bounds directly.  The two power bounds agree at ranks zero and one.  If `β > 0` and `ε > 0`,
`ruleP` is strictly smaller at rank two and at every larger rank.  Together with
`bothBounds_iff`, this identifies `ruleP`, rather than `powerSharp`, as the least bound.
-/

namespace SafeAgents.Rough

open Hierarchy Constrained Finset

namespace PowerSharpAudit

variable {m : MetricPar} {ε ε₀ : ℝ}

/-- The long-term-level estimate used by `ruleP` is no larger than the one used by
`powerSharp`, after multiplication by the softness parameter. -/
theorem shiftOf_ruleL_le_sharp (hβ : 0 ≤ m.β) (hη : 0 < m.η) (hε : 0 ≤ ε)
    (h0 : 0 ≤ ε₀) (n : ℕ) :
    shiftOf m ε (ruleL m ε ε₀ n) ≤
      2 * (m.β * (sharp m ε ε₀ n + ε / m.η)) := by
  unfold shiftOf
  have h := (rule_le_sharp (m := m) hβ hη hε h0 n).2
  have hadd : ruleL m ε ε₀ n + ε / m.η ≤ sharp m ε ε₀ n + ε / m.η := by
    linarith
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hadd hβ) (by norm_num)

/-- `ruleP` is everywhere at most `powerSharp`.  This is an algebraic comparison of the
two recursions; it does not require constructing another hierarchy. -/
theorem ruleP_le_powerSharp (hβ : 0 ≤ m.β) (hη : 0 < m.η) (hε : 0 ≤ ε)
    (h0 : 0 ≤ ε₀) (n : ℕ) : ruleP m ε ε₀ n ≤ powerSharp m ε ε₀ n := by
  induction n with
  | zero => simp [ruleP, ruleBounds, powerSharp]
  | succ n ih =>
      rw [ruleP_succ, powerSharp_succ]
      have hs := shiftOf_ruleL_le_sharp (m := m) (ε := ε) (ε₀ := ε₀) hβ hη hε h0 n
      linarith

/-- At the edge the two power bounds coincide. -/
theorem ruleP_powerSharp_zero : ruleP m ε ε₀ 0 = powerSharp m ε ε₀ 0 := by
  simp [ruleP, ruleBounds, powerSharp]

/-- After one move the two power bounds still coincide. -/
theorem ruleP_powerSharp_one : ruleP m ε ε₀ 1 = powerSharp m ε ε₀ 1 := by
  rw [show (1 : ℕ) = 0 + 1 by rfl, ruleP_succ, powerSharp_succ]
  have hP0 : ruleP m ε ε₀ 0 = ε₀ := rfl
  have hL0 : ruleL m ε ε₀ 0 = ε₀ := rfl
  have hs0 : sharp m ε ε₀ 0 = ε₀ := by simp [sharp]
  rw [hP0, hL0, hs0, powerSharp_zero]
  unfold shiftOf
  ring

/-- The exact one-step identity for the gap between the two power bounds. -/
theorem powerSharp_succ_sub_ruleP_succ (n : ℕ) :
    powerSharp m ε ε₀ (n + 1) - ruleP m ε ε₀ (n + 1) =
      (powerSharp m ε ε₀ n - ruleP m ε ε₀ n) +
        2 * m.β * (sharp m ε ε₀ n - ruleL m ε ε₀ n) := by
  rw [powerSharp_succ, ruleP_succ]
  unfold shiftOf
  ring

/-- The long-term-level bound after one move, written without the maximum in `ruleL_succ`.
The first branch of that maximum always wins under the nonnegativity hypotheses. -/
theorem ruleL_one (hβ : 0 ≤ m.β) (hη : 0 < m.η) (hε : 0 ≤ ε) (h0 : 0 ≤ ε₀) :
    ruleL m ε ε₀ 1 = ε₀ + ε + ε / m.η +
      2 * m.β * (ε₀ + ε / m.η) * max 1 (1 / m.η) := by
  have hP0 : ruleP m ε ε₀ 0 = ε₀ := rfl
  have hL0 : ruleL m ε ε₀ 0 = ε₀ := rfl
  have hE : 0 ≤ ε₀ + ε / m.η := add_nonneg h0 (div_nonneg hε hη.le)
  have hs : 0 ≤ shiftOf m ε ε₀ := by
    unfold shiftOf
    exact mul_nonneg (by norm_num) (mul_nonneg hβ hE)
  have hdiv : shiftOf m ε ε₀ / m.η ≤
      shiftOf m ε ε₀ * max 1 (1 / m.η) := by
    rw [div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left (le_max_right _ _) hs
  have hmax : ruleL m ε ε₀ 0 + shiftOf m ε (ruleL m ε ε₀ 0) / m.η ≤
      ruleP m ε ε₀ 0 + ε + shiftOf m ε (ruleL m ε ε₀ 0) * max 1 (1 / m.η) := by
    rw [hP0, hL0]
    linarith
  rw [ruleL_succ m ε ε₀ 0, max_eq_left hmax, hP0, hL0]
  unfold shiftOf
  ring

/-- After one move, `sharp` exceeds `ruleL` by exactly the chance-error part of the
one-step growth factor. -/
theorem sharp_one_sub_ruleL_one (hβ : 0 ≤ m.β) (hη : 0 < m.η) (hε : 0 ≤ ε)
    (h0 : 0 ≤ ε₀) :
    sharp m ε ε₀ 1 - ruleL m ε ε₀ 1 =
      2 * m.β * max 1 (1 / m.η) * ε := by
  rw [ruleL_one hβ hη hε h0]
  simp only [sharp, Nat.cast_one, pow_one, one_mul]
  unfold pace
  ring

/-- The exact gap between the power bounds at rank two. -/
theorem powerSharp_two_sub_ruleP_two (hβ : 0 ≤ m.β) (hη : 0 < m.η) (hε : 0 ≤ ε)
    (h0 : 0 ≤ ε₀) :
    powerSharp m ε ε₀ 2 - ruleP m ε ε₀ 2 =
      4 * m.β ^ 2 * max 1 (1 / m.η) * ε := by
  have h := powerSharp_succ_sub_ruleP_succ (m := m) (ε := ε) (ε₀ := ε₀) 1
  norm_num at h
  rw [ruleP_powerSharp_one, sharp_one_sub_ruleL_one hβ hη hε h0] at h
  linear_combination h

/-- A positive gap remains positive after one more move. -/
theorem powerSharp_sub_ruleP_succ_pos (hβ : 0 ≤ m.β) (hη : 0 < m.η) (hε : 0 ≤ ε)
    (h0 : 0 ≤ ε₀) {n : ℕ} (hn : 0 < powerSharp m ε ε₀ n - ruleP m ε ε₀ n) :
    0 < powerSharp m ε ε₀ (n + 1) - ruleP m ε ε₀ (n + 1) := by
  rw [powerSharp_succ_sub_ruleP_succ]
  have hL := (rule_le_sharp (m := m) hβ hη hε h0 n).2
  have hnonneg : 0 ≤ 2 * m.β * (sharp m ε ε₀ n - ruleL m ε ε₀ n) :=
    mul_nonneg (mul_nonneg (by norm_num) hβ) (sub_nonneg.2 hL)
  linarith

/-- For positive softness and positive chance/time error, `powerSharp` is strictly above
`ruleP` at rank two. -/
theorem ruleP_two_lt_powerSharp (hβ : 0 < m.β) (hη : 0 < m.η) (hε : 0 < ε)
    (h0 : 0 ≤ ε₀) : ruleP m ε ε₀ 2 < powerSharp m ε ε₀ 2 := by
  have hgap := powerSharp_two_sub_ruleP_two (m := m) (ε := ε) (ε₀ := ε₀) hβ.le hη hε.le h0
  have hμ : 0 < max 1 (1 / m.η) := zero_lt_one.trans_le (le_max_left _ _)
  have hpos : 0 < 4 * m.β ^ 2 * max 1 (1 / m.η) * ε := by positivity
  linarith

/-- For positive softness and positive chance/time error, `powerSharp` is strictly above
`ruleP` at every rank at least two. -/
theorem ruleP_lt_powerSharp_of_two_le (hβ : 0 < m.β) (hη : 0 < m.η) (hε : 0 < ε)
    (h0 : 0 ≤ ε₀) {n : ℕ} (hn : 2 ≤ n) : ruleP m ε ε₀ n < powerSharp m ε ε₀ n := by
  induction n, hn using Nat.le_induction with
  | base => exact ruleP_two_lt_powerSharp hβ hη hε h0
  | succ n hn ih =>
      exact sub_pos.1 (powerSharp_sub_ruleP_succ_pos (m := m) (ε := ε) (ε₀ := ε₀)
        hβ.le hη hε.le h0 (sub_pos.2 ih))

/-- Exact equality characterization: under positive `β` and `ε`, the two bounds agree
precisely at ranks zero and one. -/
theorem ruleP_eq_powerSharp_iff (hβ : 0 < m.β) (hη : 0 < m.η) (hε : 0 < ε)
    (h0 : 0 ≤ ε₀) (n : ℕ) :
    ruleP m ε ε₀ n = powerSharp m ε ε₀ n ↔ n = 0 ∨ n = 1 := by
  constructor
  · intro h
    by_cases hn0 : n = 0
    · exact Or.inl hn0
    by_cases hn1 : n = 1
    · exact Or.inr hn1
    have hn2 : 2 ≤ n := by omega
    have hlt := ruleP_lt_powerSharp_of_two_le hβ hη hε h0 hn2
    exact ((ne_of_lt hlt) h).elim
  · rintro (rfl | rfl)
    · exact ruleP_powerSharp_zero
    · exact ruleP_powerSharp_one

variable {H A Ar ι : Type} {St : ι → Type} {N N' : OpenHier H A Ar ι St}

/-- A drop-in strengthening of `near_power`: exactly the same hypotheses give the smaller
`ruleP` bound for every person and for aggregate power. -/
theorem near_power_ruleP [Fintype H] [Nonempty H] (h : Near N N' ε ε₀)
    (hL : ∀ s, Upto (N.par.η * ε₀) (N.edgeVL s) (N'.edgeVL s)) (hN : N.Ok) (hN' : N'.Ok)
    (hS : N.Sound) (hS' : N'.Sound) (hξ : 0 < N.par.ξ) (hη : 0 < N.par.η) (hβ : 0 ≤ N.par.β)
    (hε : 0 ≤ ε) (h0 : 0 ≤ ε₀) {p p' : Sit ι St → Ar → ℝ} (hc : N.Consistent p)
    (hc' : N'.Consistent p') (s : Sit ι St) :
    (∀ j, |levelI N.par.ζ (N.V p j s) - levelI N.par.ζ (N'.V p' j s)| ≤
        ruleP N.par ε ε₀ (N.base.rank s)) ∧
      |N.P p s - N'.P p' s| ≤ ruleP N.par ε ε₀ (N.base.rank s) := by
  obtain ⟨hI, hP, -, -⟩ := near_both h hL hN hN' hS hS' hξ hη hβ hε h0 hc hc' s
  exact ⟨hI, hP⟩

/-- At rank at least two, with `β > 0` and `ε > 0`, the hypotheses of `near_power` give a
strictly smaller valid numerical bound than `powerSharp`. -/
theorem near_power_strictly_improved [Fintype H] [Nonempty H] (h : Near N N' ε ε₀)
    (hL : ∀ s, Upto (N.par.η * ε₀) (N.edgeVL s) (N'.edgeVL s)) (hN : N.Ok) (hN' : N'.Ok)
    (hS : N.Sound) (hS' : N'.Sound) (hξ : 0 < N.par.ξ) (hη : 0 < N.par.η) (hβ : 0 < N.par.β)
    (hε : 0 < ε) (h0 : 0 ≤ ε₀) {p p' : Sit ι St → Ar → ℝ} (hc : N.Consistent p)
    (hc' : N'.Consistent p') (s : Sit ι St) (hs : 2 ≤ N.base.rank s) :
    |N.P p s - N'.P p' s| ≤ ruleP N.par ε ε₀ (N.base.rank s) ∧
      ruleP N.par ε ε₀ (N.base.rank s) < powerSharp N.par ε ε₀ (N.base.rank s) := by
  constructor
  · exact (near_both h hL hN hN' hS hS' hξ hη hβ.le hε.le h0 hc hc' s).2.1
  · exact ruleP_lt_powerSharp_of_two_le hβ hη hε h0 hs

end PowerSharpAudit

end SafeAgents.Rough
