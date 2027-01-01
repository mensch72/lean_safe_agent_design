import Trial.Rules.LedgerTwoPersonRadialExact
import Trial.Rules.LedgerTwoPersonSlack

/-!
# Sharp necessary conditions for radial slack saturation

The sufficient slack condition is `n * G ≤ 2 * |h|`.  This file proves a
horizon-independent necessary condition for equality when `n ≥ 2`: saturation
cannot occur for `|h| < G`.  The proof compares with the exact two-step value.
It also gives the exact equality threshold at horizon two.  The exact threshold
for horizons at least three is not determined here.
-/

namespace SafeAgents.Ledger.TwoPersonSlackSharpness

open SafeAgents.Ledger.TwoPersonValue
open SafeAgents.Ledger.TwoPersonMetric
open SafeAgents.Ledger.TwoPersonRadialExact
open SafeAgents.Ledger.TwoPersonSlack
open SafeAgents.Ledger.TwoPersonSmallHorizons

/-- Horizon monotonicity from step two to any later step. -/
theorem value_two_le_value_of_two_le {G : ℝ} (hG : 0 ≤ G)
    {n : ℕ} (hn : 2 ≤ n) (D : ℝ × ℝ) : value G 2 D ≤ value G n D := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  clear hn
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
      rw [Nat.add_succ]
      exact ih.trans (value_horizon_mono hG (2 + k) D)

/-- The radial form of horizon monotonicity from step two. -/
theorem radialValue_two_le_radialValue_of_two_le {G : ℝ} (hG : 0 ≤ G)
    {n : ℕ} (hn : 2 ≤ n) (h : ℝ) : radialValue G 2 h ≤ radialValue G n h := by
  exact value_two_le_value_of_two_le hG hn (h, -h)

/-- The exact two-step radial formula on its nontrivial branch, including the
origin (which the nonzero-centred-state theorem in `RadialExact` excludes). -/
theorem radialValue_two_eq_of_le {G h : ℝ} (hG : 0 < G) (hh : |h| ≤ G) :
    radialValue G 2 h = 4 * G - |h| - 2 * G * Real.sqrt (3 - 2 * (|h| / G)) := by
  by_cases h0 : h = 0
  · subst h
    simp only [radialValue, neg_zero, abs_zero, zero_div, mul_zero, sub_zero]
    rw [value_two_origin_pos hG]
    ring
  · rw [radialValue_two_eq_of_ne hG h0, if_pos hh]

/-- The explicit two-step deficit is strictly positive below `G`. -/
lemma two_step_deficit_pos {G h : ℝ} (hG : 0 < G) (hh : 0 ≤ h) (hhG : h < G) :
    0 < 4 * G - 2 * h - 2 * G * Real.sqrt (3 - 2 * (h / G)) := by
  have ht0 : 0 ≤ h / G := div_nonneg hh hG.le
  have ht1 : h / G < 1 := (div_lt_one hG).2 hhG
  have hright : 0 < 2 - h / G := by linarith
  have hsquare : 0 < (1 - h / G) ^ 2 := sq_pos_of_ne_zero (by linarith)
  have hsqrt : Real.sqrt (3 - 2 * (h / G)) < 2 - h / G := by
    rw [Real.sqrt_lt' hright]
    nlinarith
  have hmul := mul_lt_mul_of_pos_left hsqrt (show 0 < 2 * G by positivity)
  have hid : 2 * G * (2 - h / G) = 4 * G - 2 * h := by
    field_simp [hG.ne']
    ring
  rw [hid] at hmul
  linarith

/-- At horizon two, the value strictly exceeds the terminal cost whenever
`|h| < G`. -/
theorem radialValue_two_deficit_pos {G h : ℝ} (hG : 0 < G) (hh : |h| < G) :
    0 < radialValue G 2 h - |h| := by
  rw [radialValue_two_eq_of_le hG hh.le]
  have h := two_step_deficit_pos hG (abs_nonneg h) hh
  linarith

/-- Every horizon `n ≥ 2` inherits the explicit two-step deficit. -/
theorem two_step_deficit_le_radialValue_sub_abs {G : ℝ} {n : ℕ} {h : ℝ}
    (hG : 0 < G) (hn : 2 ≤ n) (hh : |h| < G) :
    4 * G - 2 * |h| - 2 * G * Real.sqrt (3 - 2 * (|h| / G)) ≤
      radialValue G n h - |h| := by
  have hm := radialValue_two_le_radialValue_of_two_le hG.le hn h
  rw [radialValue_two_eq_of_le hG hh.le] at hm
  linarith

/-- Slack saturation is impossible below `G` at every horizon `n ≥ 2`. -/
theorem radialValue_deficit_pos_of_two_le {G : ℝ} {n : ℕ} {h : ℝ}
    (hG : 0 < G) (hn : 2 ≤ n) (hh : |h| < G) :
    0 < radialValue G n h - |h| := by
  have h := two_step_deficit_pos hG (abs_nonneg h) hh
  exact h.trans_le (two_step_deficit_le_radialValue_sub_abs hG hn hh)

/-- A horizon-independent necessary condition for equality in the radial slack
bound. -/
theorem le_abs_of_radialValue_eq_abs_of_two_le {G : ℝ} {n : ℕ} {h : ℝ}
    (hG : 0 < G) (hn : 2 ≤ n) (heq : radialValue G n h = |h|) : G ≤ |h| := by
  by_contra! hh
  have hpos := radialValue_deficit_pos_of_two_le hG hn hh
  linarith

/-- At horizon two the necessary condition is also sufficient, so the exact
saturation threshold is `|h| = G`. -/
theorem radialValue_two_eq_abs_iff {G h : ℝ} (hG : 0 < G) :
    radialValue G 2 h = |h| ↔ G ≤ |h| := by
  constructor
  · exact le_abs_of_radialValue_eq_abs_of_two_le hG (by norm_num)
  · intro hh
    apply radialValue_eq_abs_of_slack hG.le 2 h
    norm_num
    linarith

end SafeAgents.Ledger.TwoPersonSlackSharpness
