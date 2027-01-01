import Trial.Rules.RoughTightRecurrence
import Trial.Rules.RoughMissingSoft

/-!
# Ordering the refined and one-sided soft-rule recurrences

For zero direct long-term error, `wayPower` and `wayLevel` feed the policy shift
back from `wayLevel`, while `powerRec` and `longRec` still use the old `ruleBound`
in `ruleHalf`.  The two pairs agree at horizons zero and one; the one-sided pair is
strictly smaller from horizon two when `β` and the direct error are positive.
-/

namespace SafeAgents.Rough.RecurrenceCompare

open Hierarchy Constrained OpenHier Finset
open SafeAgents.Rough
open SafeAgents.Rough.TightRecurrence
open SafeAgents.Rough.MissingSoft

variable {εV εL ε₀ ε : ℝ}

/-- The long-term refined recurrence majorizes the power refined recurrence. -/
theorem powerRec_le_longRec (m : MetricPar) (hη : 0 < m.η) (hβ : 0 ≤ m.β)
    (h1 : 0 ≤ εV) (h2 : 0 ≤ εL) (h0 : 0 ≤ ε₀) (n : ℕ) :
    powerRec m εV εL ε₀ n ≤ longRec m εV εL ε₀ n := by
  cases n with
  | zero => simp [powerRec, longRec]
  | succ n =>
      rw [powerRec, longRec]
      have hH : 0 ≤ ruleHalf m εV εL ε₀ (n + 1) := by
        simp only [ruleHalf]
        exact mul_nonneg hβ (add_nonneg (ruleBound_nonneg hβ h1 h2 h0 n) h2)
      have hμ : 1 ≤ max 1 (1 / m.η) := le_max_left _ _
      have hmul := mul_le_mul_of_nonneg_right hμ
        (show 0 ≤ 2 * ruleHalf m εV εL ε₀ (n + 1) by positivity)
      apply le_trans ?_ (le_max_left _ _)
      nlinarith

/-- The one-sided long-term level majorizes the one-sided power bound. -/
theorem wayPower_le_wayLevel (m : MetricPar) (hη : 0 < m.η) (hβ : 0 ≤ m.β)
    (hε : 0 ≤ ε) (h0 : 0 ≤ ε₀) (n : ℕ) :
    wayPower m ε ε₀ n ≤ wayLevel m ε ε₀ n := by
  cases n with
  | zero => simp [wayPower_zero, wayLevel_zero]
  | succ n =>
      rw [wayPower_succ, wayLevel_succ]
      have hx : 0 ≤ wayHalf m ε ε₀ (n + 1) := wayHalf_nonneg hβ hη hε h0 (n + 1)
      have hμ : 1 ≤ max 1 (1 / m.η) := le_max_left _ _
      have hmul := mul_le_mul_of_nonneg_right hμ
        (show 0 ≤ 2 * wayHalf m ε ε₀ (n + 1) by positivity)
      apply le_trans ?_ (le_max_left _ _)
      nlinarith

/-- With zero direct long-term error, the one-sided recurrence is nowhere above
the refined recurrence that still uses `ruleBound` for its policy shift. -/
theorem way_le_tight (m : MetricPar) (hη : 0 < m.η) (hβ : 0 ≤ m.β)
    (hε : 0 ≤ ε) (h0 : 0 ≤ ε₀) (n : ℕ) :
    wayPower m ε ε₀ n ≤ powerRec m ε 0 ε₀ n ∧
      wayLevel m ε ε₀ n ≤ longRec m ε 0 ε₀ n := by
  induction n with
  | zero => simp [wayPower_zero, wayLevel_zero, powerRec, longRec]
  | succ n ih =>
      have hB : wayLevel m ε ε₀ n ≤ ruleBound m ε 0 ε₀ n :=
        ih.2.trans (rec_le_ruleBound (εV := ε) (εL := 0) (ε₀ := ε₀)
          m hη hβ hε le_rfl h0 n).2
      have hH : wayHalf m ε ε₀ (n + 1) ≤ ruleHalf m ε 0 ε₀ (n + 1) := by
        change m.β * wayLevel m ε ε₀ n ≤ m.β * (ruleBound m ε 0 ε₀ n + 0)
        exact mul_le_mul_of_nonneg_left (by simpa using hB) hβ
      have hμ0 : 0 ≤ max 1 (1 / m.η) := zero_le_one.trans (le_max_left _ _)
      have hinv0 : 0 ≤ 1 / m.η := by positivity
      constructor
      · rw [wayPower_succ, powerRec]
        linarith
      · rw [wayLevel_succ, longRec]
        apply max_le_max
        · have hmul := mul_le_mul_of_nonneg_right
            (show 2 * wayHalf m ε ε₀ (n + 1) ≤ 2 * ruleHalf m ε 0 ε₀ (n + 1) by linarith) hμ0
          simp only [ruleHalf] at hmul ⊢
          nlinarith [ih.1]
        · have hmul := mul_le_mul_of_nonneg_right
            (show 2 * wayHalf m ε ε₀ (n + 1) ≤ 2 * ruleHalf m ε 0 ε₀ (n + 1) by linarith) hinv0
          have hdiv : 2 * wayHalf m ε ε₀ (n + 1) / m.η ≤
              2 * ruleHalf m ε 0 ε₀ (n + 1) / m.η := by
            simpa only [div_eq_mul_inv, one_div, one_mul] using hmul
          simp only [ruleHalf] at hdiv ⊢
          linarith [ih.2]

/-- The policy shifts are ordered at every horizon. -/
theorem wayHalf_le_ruleHalf (m : MetricPar) (hη : 0 < m.η) (hβ : 0 ≤ m.β)
    (hε : 0 ≤ ε) (h0 : 0 ≤ ε₀) (n : ℕ) :
    wayHalf m ε ε₀ n ≤ ruleHalf m ε 0 ε₀ n := by
  cases n with
  | zero => simp [wayHalf, ruleHalf]
  | succ n =>
      change m.β * wayLevel m ε ε₀ n ≤ m.β * (ruleBound m ε 0 ε₀ n + 0)
      apply mul_le_mul_of_nonneg_left _ hβ
      have h := (way_le_tight m hη hβ hε h0 n).2.trans
        (rec_le_ruleBound (εV := ε) (εL := 0) (ε₀ := ε₀)
          m hη hβ hε le_rfl h0 n).2
      simpa using h

/-- The power bounds agree at horizon one. -/
theorem wayPower_one_eq_powerRec_one (m : MetricPar) (ε ε₀ : ℝ) :
    wayPower m ε ε₀ 1 = powerRec m ε 0 ε₀ 1 := by
  rw [powerRec_one']
  simp [wayPower, wayBounds, wayHalf]
  ring

/-- The long-term bounds agree at horizon one. -/
theorem wayLevel_one_eq_longRec_one (m : MetricPar) (ε ε₀ : ℝ) :
    wayLevel m ε ε₀ 1 = longRec m ε 0 ε₀ 1 := by
  rw [longRec_one']
  simp [wayLevel, wayBounds, wayHalf, wayPower]
  congr 1 <;> ring

/-- A strictly smaller policy shift makes both one-sided bounds strictly smaller
at the next horizon. -/
theorem way_lt_tight_step_of_half_lt (m : MetricPar) (hη : 0 < m.η) (hβ : 0 ≤ m.β)
    (hε : 0 ≤ ε) (h0 : 0 ≤ ε₀) {n : ℕ}
    (hH : wayHalf m ε ε₀ (n + 1) < ruleHalf m ε 0 ε₀ (n + 1)) :
    wayPower m ε ε₀ (n + 1) < powerRec m ε 0 ε₀ (n + 1) ∧
      wayLevel m ε ε₀ (n + 1) < longRec m ε 0 ε₀ (n + 1) := by
  have hle := way_le_tight m hη hβ hε h0 n
  have hμ0 : 0 < max 1 (1 / m.η) := zero_lt_one.trans_le (le_max_left _ _)
  have hinv0 : 0 < 1 / m.η := by positivity
  have htwo : 2 * wayHalf m ε ε₀ (n + 1) < 2 * ruleHalf m ε 0 ε₀ (n + 1) := by
    linarith
  constructor
  · rw [wayPower_succ, powerRec]
    linarith [hle.1]
  · rw [wayLevel_succ, longRec]
    apply max_lt
    · have hmul := mul_lt_mul_of_pos_right htwo hμ0
      have hcurrent : wayPower m ε ε₀ n + ε +
          2 * wayHalf m ε ε₀ (n + 1) * max 1 (1 / m.η) <
          2 * max 1 (1 / m.η) * ruleHalf m ε 0 ε₀ (n + 1) +
            (powerRec m ε 0 ε₀ n + ε + 0) := by
        nlinarith [hle.1]
      exact hcurrent.trans_le (le_max_left _ _)
    · have hmul := mul_lt_mul_of_pos_right htwo hinv0
      have hdiv : 2 * wayHalf m ε ε₀ (n + 1) / m.η <
          2 * ruleHalf m ε 0 ε₀ (n + 1) / m.η := by
        simpa only [div_eq_mul_inv, one_div, one_mul] using hmul
      have hlater : wayLevel m ε ε₀ n + 2 * wayHalf m ε ε₀ (n + 1) / m.η <
          2 * ruleHalf m ε 0 ε₀ (n + 1) / m.η + (longRec m ε 0 ε₀ n + 0) := by
        linarith [hle.2]
      exact hlater.trans_le (le_max_right _ _)

/-- Strict component gaps propagate to the next horizon. -/
theorem way_lt_tight_step_of_lt (m : MetricPar) (hη : 0 < m.η) (hβ : 0 ≤ m.β)
    (hε : 0 ≤ ε) (h0 : 0 ≤ ε₀) {n : ℕ}
    (hstrict : wayPower m ε ε₀ n < powerRec m ε 0 ε₀ n ∧
      wayLevel m ε ε₀ n < longRec m ε 0 ε₀ n) :
    wayPower m ε ε₀ (n + 1) < powerRec m ε 0 ε₀ (n + 1) ∧
      wayLevel m ε ε₀ (n + 1) < longRec m ε 0 ε₀ (n + 1) := by
  have hH := wayHalf_le_ruleHalf m hη hβ hε h0 (n + 1)
  have hμ0 : 0 ≤ max 1 (1 / m.η) := zero_le_one.trans (le_max_left _ _)
  have hinv0 : 0 ≤ 1 / m.η := by positivity
  have htwo : 2 * wayHalf m ε ε₀ (n + 1) ≤ 2 * ruleHalf m ε 0 ε₀ (n + 1) := by
    linarith
  constructor
  · rw [wayPower_succ, powerRec]
    linarith [hstrict.1]
  · rw [wayLevel_succ, longRec]
    apply max_lt
    · have hmul := mul_le_mul_of_nonneg_right htwo hμ0
      have hcurrent : wayPower m ε ε₀ n + ε +
          2 * wayHalf m ε ε₀ (n + 1) * max 1 (1 / m.η) <
          2 * max 1 (1 / m.η) * ruleHalf m ε 0 ε₀ (n + 1) +
            (powerRec m ε 0 ε₀ n + ε + 0) := by
        nlinarith [hstrict.1]
      exact hcurrent.trans_le (le_max_left _ _)
    · have hmul := mul_le_mul_of_nonneg_right htwo hinv0
      have hdiv : 2 * wayHalf m ε ε₀ (n + 1) / m.η ≤
          2 * ruleHalf m ε 0 ε₀ (n + 1) / m.η := by
        simpa only [div_eq_mul_inv, one_div, one_mul] using hmul
      have hlater : wayLevel m ε ε₀ n + 2 * wayHalf m ε ε₀ (n + 1) / m.η <
          2 * ruleHalf m ε 0 ε₀ (n + 1) / m.η + (longRec m ε 0 ε₀ n + 0) := by
        linarith [hstrict.2]
      exact hlater.trans_le (le_max_right _ _)

/-- From two moves onward, the one-sided recurrence is strictly sharper than the
refined recurrence whose policy shift still uses `ruleBound`. -/
theorem way_lt_tight_of_two_le (m : MetricPar) (hη : 0 < m.η) (hβ : 0 < m.β)
    (hε : 0 < ε) (h0 : 0 ≤ ε₀) {n : ℕ} (hn : 2 ≤ n) :
    wayPower m ε ε₀ n < powerRec m ε 0 ε₀ n ∧
      wayLevel m ε ε₀ n < longRec m ε 0 ε₀ n := by
  have hHalf : wayHalf m ε ε₀ 2 < ruleHalf m ε 0 ε₀ 2 := by
    change m.β * wayLevel m ε ε₀ 1 < m.β * (ruleBound m ε 0 ε₀ 1 + 0)
    have hz : wayLevel m ε ε₀ 1 < ruleBound m ε 0 ε₀ 1 := by
      rw [wayLevel_one_eq_longRec_one m ε ε₀]
      exact longRec_one_lt_ruleBound (εV := ε) (εL := 0) (ε₀ := ε₀)
        m hβ hε le_rfl h0
    simpa only [add_zero] using mul_lt_mul_of_pos_left hz hβ
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  induction k with
  | zero =>
      simpa using way_lt_tight_step_of_half_lt (ε := ε) (ε₀ := ε₀)
        m hη hβ.le hε.le h0 (n := 1) hHalf
  | succ k ih =>
      rw [show k + 1 + 2 = (k + 2) + 1 by omega]
      exact way_lt_tight_step_of_lt (ε := ε) (ε₀ := ε₀)
        m hη hβ.le hε.le h0 (n := k + 2) (ih (by omega))

end SafeAgents.Rough.RecurrenceCompare
