import Trial.Rules.RoughTightRecurrence

/-!
# Strict improvement of the refined recurrences at every positive horizon

The one-move strict inequalities in `RoughTightRecurrence` extend to every horizon.
The proof compares a successor directly with
`pace m * (ruleBound m εV εL ε₀ n + (εV + εL))`, and then uses
`ruleBound_succ`.  No model construction is involved.
-/

namespace SafeAgents.Rough.TightRecurrence

open Hierarchy Constrained OpenHier Finset
open SafeAgents.Rough

variable {εV εL ε₀ : ℝ}

/-- The refined power recurrence is strictly below the old common bound after every
positive number of moves, when softness and the direct power error are positive. -/
theorem powerRec_lt_ruleBound_succ (m : MetricPar) (hη : 0 < m.η) (hβ : 0 < m.β)
    (h1 : 0 < εV) (h2 : 0 ≤ εL) (h0 : 0 ≤ ε₀) (n : ℕ) :
    powerRec m εV εL ε₀ (n + 1) < ruleBound m εV εL ε₀ (n + 1) := by
  have hle := (rec_le_ruleBound (εV := εV) (εL := εL) (ε₀ := ε₀)
    m hη hβ.le h1.le h2 h0 n)
  have hB : 0 ≤ ruleBound m εV εL ε₀ n :=
    ruleBound_nonneg hβ.le h1.le h2 h0 n
  have hC : pace m * (ruleBound m εV εL ε₀ n + (εV + εL)) ≤
      ruleBound m εV εL ε₀ (n + 1) :=
    ruleBound_succ hβ.le h1.le h2 n
  have hμ : 1 ≤ max 1 (1 / m.η) := le_max_left _ _
  have hμ0 : 0 < max 1 (1 / m.η) := zero_lt_one.trans_le hμ
  have hβ0 : 0 ≤ 2 * m.β := mul_nonneg (by norm_num) hβ.le
  have hfirst : 0 ≤ 2 * m.β * (max 1 (1 / m.η) - 1) *
      ruleBound m εV εL ε₀ n :=
    mul_nonneg (mul_nonneg hβ0 (sub_nonneg.mpr hμ)) hB
  have hmiddle : 0 < (pace m - 1) * εV := by
    have he : pace m - 1 = 2 * m.β * max 1 (1 / m.η) := by
      unfold pace
      ring
    rw [he]
    exact mul_pos (mul_pos (mul_pos (by norm_num) hβ) hμ0) h1
  have hlast : 0 ≤ (pace m - 2 * m.β) * εL := by
    apply mul_nonneg _ h2
    unfold pace
    nlinarith [mul_nonneg hβ0 (sub_nonneg.mpr hμ)]
  have hid : pace m * (ruleBound m εV εL ε₀ n + (εV + εL)) -
      (ruleBound m εV εL ε₀ n + εV +
        2 * (m.β * (ruleBound m εV εL ε₀ n + εL))) =
      2 * m.β * (max 1 (1 / m.η) - 1) * ruleBound m εV εL ε₀ n +
        (pace m - 1) * εV + (pace m - 2 * m.β) * εL := by
    unfold pace
    ring
  have hdiff : 0 < pace m * (ruleBound m εV εL ε₀ n + (εV + εL)) -
      (ruleBound m εV εL ε₀ n + εV +
        2 * (m.β * (ruleBound m εV εL ε₀ n + εL))) := by
    rw [hid]
    linarith
  rw [powerRec]
  simp only [ruleHalf]
  linarith [hle.1]

/-- The refined long-term-level recurrence is strictly below the old common bound
after every positive number of moves, when softness and the direct power error are positive. -/
theorem longRec_lt_ruleBound_succ (m : MetricPar) (hη : 0 < m.η) (hβ : 0 < m.β)
    (h1 : 0 < εV) (h2 : 0 ≤ εL) (h0 : 0 ≤ ε₀) (n : ℕ) :
    longRec m εV εL ε₀ (n + 1) < ruleBound m εV εL ε₀ (n + 1) := by
  have hle := (rec_le_ruleBound (εV := εV) (εL := εL) (ε₀ := ε₀)
    m hη hβ.le h1.le h2 h0 n)
  have hB : 0 ≤ ruleBound m εV εL ε₀ n :=
    ruleBound_nonneg hβ.le h1.le h2 h0 n
  have hC : pace m * (ruleBound m εV εL ε₀ n + (εV + εL)) ≤
      ruleBound m εV εL ε₀ (n + 1) :=
    ruleBound_succ hβ.le h1.le h2 n
  have hμ : 1 ≤ max 1 (1 / m.η) := le_max_left _ _
  have hμ0 : 0 < max 1 (1 / m.η) := zero_lt_one.trans_le hμ
  have hμinv : 1 / m.η ≤ max 1 (1 / m.η) := le_max_right _ _
  have hinv0 : 0 ≤ 1 / m.η := by positivity
  have hBS : 0 ≤ ruleBound m εV εL ε₀ n + (εV + εL) :=
    add_nonneg hB (add_nonneg h1.le h2)
  have hBe : 0 ≤ ruleBound m εV εL ε₀ n + εL := add_nonneg hB h2
  have hCurrent : 2 * max 1 (1 / m.η) *
        (m.β * (ruleBound m εV εL ε₀ n + εL)) +
        (ruleBound m εV εL ε₀ n + εV + εL) <
      pace m * (ruleBound m εV εL ε₀ n + (εV + εL)) := by
    have hid : pace m * (ruleBound m εV εL ε₀ n + (εV + εL)) -
        (2 * max 1 (1 / m.η) * (m.β * (ruleBound m εV εL ε₀ n + εL)) +
          (ruleBound m εV εL ε₀ n + εV + εL)) =
        2 * m.β * max 1 (1 / m.η) * εV := by
      unfold pace
      ring
    have hp : 0 < 2 * m.β * max 1 (1 / m.η) * εV := by positivity
    linarith
  have hR : 0 ≤ max 1 (1 / m.η) *
      (ruleBound m εV εL ε₀ n + (εV + εL)) -
      (ruleBound m εV εL ε₀ n + εL) / m.η := by
    have hsub : ruleBound m εV εL ε₀ n + εL ≤
        ruleBound m εV εL ε₀ n + (εV + εL) := by linarith
    have hdiv := mul_le_mul_of_nonneg_left hsub hinv0
    have hmul := mul_le_mul_of_nonneg_right hμinv hBS
    calc
      0 ≤ (1 / m.η) * (ruleBound m εV εL ε₀ n + (εV + εL)) -
          (ruleBound m εV εL ε₀ n + εL) / m.η := by
        rw [show (ruleBound m εV εL ε₀ n + εL) / m.η =
          (1 / m.η) * (ruleBound m εV εL ε₀ n + εL) by ring]
        exact sub_nonneg.mpr hdiv
      _ ≤ max 1 (1 / m.η) * (ruleBound m εV εL ε₀ n + (εV + εL)) -
          (ruleBound m εV εL ε₀ n + εL) / m.η := sub_le_sub_right hmul _
  have hLater : 2 * (m.β * (ruleBound m εV εL ε₀ n + εL)) / m.η +
        (ruleBound m εV εL ε₀ n + εL) <
      pace m * (ruleBound m εV εL ε₀ n + (εV + εL)) := by
    have hid : pace m * (ruleBound m εV εL ε₀ n + (εV + εL)) -
        (2 * (m.β * (ruleBound m εV εL ε₀ n + εL)) / m.η +
          (ruleBound m εV εL ε₀ n + εL)) =
        εV + 2 * m.β * (max 1 (1 / m.η) *
          (ruleBound m εV εL ε₀ n + (εV + εL)) -
          (ruleBound m εV εL ε₀ n + εL) / m.η) := by
      unfold pace
      ring
    have hn : 0 ≤ 2 * m.β * (max 1 (1 / m.η) *
        (ruleBound m εV εL ε₀ n + (εV + εL)) -
        (ruleBound m εV εL ε₀ n + εL) / m.η) :=
      mul_nonneg (by positivity) hR
    linarith
  rw [longRec]
  simp only [ruleHalf]
  apply max_lt
  · linarith [hle.1]
  · linarith [hle.2]

/-- Positive-horizon form of `powerRec_lt_ruleBound_succ`. -/
theorem powerRec_lt_ruleBound_of_pos (m : MetricPar) (hη : 0 < m.η) (hβ : 0 < m.β)
    (h1 : 0 < εV) (h2 : 0 ≤ εL) (h0 : 0 ≤ ε₀) {n : ℕ} (hn : 0 < n) :
    powerRec m εV εL ε₀ n < ruleBound m εV εL ε₀ n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  exact powerRec_lt_ruleBound_succ m hη hβ h1 h2 h0 k

/-- Positive-horizon form of `longRec_lt_ruleBound_succ`. -/
theorem longRec_lt_ruleBound_of_pos (m : MetricPar) (hη : 0 < m.η) (hβ : 0 < m.β)
    (h1 : 0 < εV) (h2 : 0 ≤ εL) (h0 : 0 ≤ ε₀) {n : ℕ} (hn : 0 < n) :
    longRec m εV εL ε₀ n < ruleBound m εV εL ε₀ n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  exact longRec_lt_ruleBound_succ m hη hβ h1 h2 h0 k

section MissingAndMisplaced

variable {δ d : ℝ}

/-- For missing waypoints, the refined power bound is strictly below `ruleBound` at
every positive horizon, not just at one move. -/
theorem missing_power_lt_ruleBound_of_pos (m : MetricPar) (hζ : 0 < m.ζ) (hη : 0 < m.η)
    (hβ : 0 < m.β) (hd : 0 ≤ d) (hδ : 0 < δ) (h1 : δ < 1) (h0 : 0 ≤ ε₀)
    {n : ℕ} (hn : 0 < n) :
    powerRec m ((bitsLost δ + |1 - m.ζ| * d) / m.ζ) 0 ε₀ n <
      ruleBound m ((bitsLost δ + |1 - m.ζ| * d) / m.ζ) 0 ε₀ n := by
  apply powerRec_lt_ruleBound_of_pos m hη hβ _ le_rfl h0 hn
  exact div_pos (add_pos_of_pos_of_nonneg (bitsLost_pos' hδ h1)
    (mul_nonneg (abs_nonneg _) hd)) hζ

/-- For missing waypoints, the refined long-term-level bound is strictly below
`ruleBound` at every positive horizon. -/
theorem missing_long_lt_ruleBound_of_pos (m : MetricPar) (hζ : 0 < m.ζ) (hη : 0 < m.η)
    (hβ : 0 < m.β) (hd : 0 ≤ d) (hδ : 0 < δ) (h1 : δ < 1) (h0 : 0 ≤ ε₀)
    {n : ℕ} (hn : 0 < n) :
    longRec m ((bitsLost δ + |1 - m.ζ| * d) / m.ζ) 0 ε₀ n <
      ruleBound m ((bitsLost δ + |1 - m.ζ| * d) / m.ζ) 0 ε₀ n := by
  apply longRec_lt_ruleBound_of_pos m hη hβ _ le_rfl h0 hn
  exact div_pos (add_pos_of_pos_of_nonneg (bitsLost_pos' hδ h1)
    (mul_nonneg (abs_nonneg _) hd)) hζ

/-- For misplaced chance, the refined power bound is strictly below `ruleBound`
at every positive horizon. -/
theorem misplaced_power_lt_ruleBound_of_pos (m : MetricPar) (hζ : 0 < m.ζ)
    (hη : 0 < m.η) (hβ : 0 < m.β) (hδ : 0 < δ) (h1 : δ < 1) (h0 : 0 ≤ ε₀)
    {n : ℕ} (hn : 0 < n) :
    powerRec m (bitsLost δ / min m.ζ 1) (bitsLost δ / m.η) ε₀ n <
      ruleBound m (bitsLost δ / min m.ζ 1) (bitsLost δ / m.η) ε₀ n := by
  apply powerRec_lt_ruleBound_of_pos m hη hβ _ _ h0 hn
  · exact div_pos (bitsLost_pos' hδ h1) (lt_min hζ zero_lt_one)
  · exact div_nonneg (bitsLost_pos' hδ h1).le hη.le

/-- For misplaced chance, the refined long-term-level bound is strictly below
`ruleBound` at every positive horizon. -/
theorem misplaced_long_lt_ruleBound_of_pos (m : MetricPar) (hζ : 0 < m.ζ)
    (hη : 0 < m.η) (hβ : 0 < m.β) (hδ : 0 < δ) (h1 : δ < 1) (h0 : 0 ≤ ε₀)
    {n : ℕ} (hn : 0 < n) :
    longRec m (bitsLost δ / min m.ζ 1) (bitsLost δ / m.η) ε₀ n <
      ruleBound m (bitsLost δ / min m.ζ 1) (bitsLost δ / m.η) ε₀ n := by
  apply longRec_lt_ruleBound_of_pos m hη hβ _ _ h0 hn
  · exact div_pos (bitsLost_pos' hδ h1) (lt_min hζ zero_lt_one)
  · exact div_nonneg (bitsLost_pos' hδ h1).le hη.le

end MissingAndMisplaced

end SafeAgents.Rough.TightRecurrence
