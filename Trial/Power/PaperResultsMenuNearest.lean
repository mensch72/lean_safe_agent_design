import SafeAgents.Power.PaperResultsMenu

/-!
# Trial: the optimal size of a menu is not always the nearest integer to the peak

Plan task 3.7 (b), Proposition 7 of the EMPO paper (`notes/phase-b-paper-results.md`).  The
proposition says that the robot will likely choose `k ≈ t*` options, `t* = (b − 1)/(ζ − 1)` with
`b = e^(β_h)`.  The reading "`k` is an integer nearest to `t*`" is the claim
`MenuNearestInteger`.  It is false (`not_menuNearestInteger`): for `ζ = 2` and `b = 49/20` the peak
is `t* = 1.45`, nearest to 1, but the menu of two options has the larger sum (the ratio of the two
sums is `4802/4761`).

What holds instead, in `SafeAgents/Power/PaperResultsMenu.lean` and `PaperResultsMenuRound.lean`:
an optimal size is at distance less than 1 from `t*` (`MenuOptimal.abs_sub_peak_lt_one`), and `t*`
is below `k + 1/2` if one more option was possible (`MenuOptimal.peak_lt_add_half`); so the nearest
integer or the integer above it is optimal.

**Status**: the disproof is complete, with the standard axioms only.
-/

namespace SafeAgents

/-- **The reading "nearest integer" of Proposition 7 of the EMPO paper** (false,
`not_menuNearestInteger`): every optimal menu size among `1, …, N` is at least as close to the peak
`t* = (b − 1)/(ζ − 1)` as every other size, for a human better than chance (`b > 1`), a discount
factor `γ ∈ (0, 1)`, an exponent `ζ > 1`, and a peak in `[1, N]`.
In a formula: `|k − t*| ≤ |j − t*|` for every optimal `k` and every `j ∈ {1, …, N}`.

The definition has no parameters; it is a closed proposition. -/
def MenuNearestInteger : Prop :=
  ∀ (b γ ζ : ℝ) (N k : ℕ), 1 < b → 0 < γ → γ < 1 → 1 < ζ →
    1 ≤ menuPeak b ζ → menuPeak b ζ ≤ N → MenuOptimal b γ ζ (Set.Icc 1 N) k →
    ∀ j ∈ Set.Icc 1 N, |(k : ℝ) - menuPeak b ζ| ≤ |(j : ℝ) - menuPeak b ζ|

/-- **For `b = 49/20` and `ζ = 2` the menu of two options is the only optimal one** among the menus
of one and two options, for every discount factor.

* `γ`: the discount factor (implicit)
* `hγ`: `0 < γ`

The result is that `2` is optimal among `{1, 2}`, and that the size 1 has a smaller sum. -/
theorem menuOptimal_two {γ : ℝ} (hγ : 0 < γ) :
    MenuOptimal (49 / 20) γ 2 (Set.Icc 1 2) 2 ∧
      menuSum (49 / 20) γ 2 1 < menuSum (49 / 20) γ 2 2 := by
  have h1 : menuSum (49 / 20) γ 2 1 < menuSum (49 / 20) γ 2 2 := by
    have h2 := (menuSum_two_lt_iff (b := 49 / 20) (γ := γ) (t := 1) (by norm_num) hγ
      (by norm_num)).2 (by norm_num)
    have h3 : (1 : ℝ) + 1 = 2 := by norm_num
    rwa [h3] at h2
  refine ⟨⟨⟨by norm_num, le_rfl⟩, fun j hj => ?_⟩, h1⟩
  obtain ⟨hj1, hj2⟩ := hj
  rcases (by omega : j = 1 ∨ j = 2) with rfl | rfl
  · push_cast
    exact h1.le
  · exact le_rfl

/-- **The reading "nearest integer" is false**: `b = 49/20`, `ζ = 2`, `γ = 1/2`, sizes 1 and 2.  The
peak is `29/20`, at distance `9/20` from 1 and `11/20` from 2, but 2 is optimal.

The theorem has no parameters; the result is `¬ MenuNearestInteger`. -/
theorem not_menuNearestInteger : ¬ MenuNearestInteger := by
  intro h
  have hp : menuPeak (49 / 20) 2 = 29 / 20 := by
    rw [menuPeak]
    norm_num
  have h1 := h (49 / 20) (1 / 2) 2 2 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by rw [hp]; norm_num) (by rw [hp]; norm_num) (menuOptimal_two (by norm_num)).1 1
    ⟨le_rfl, by norm_num⟩
  rw [hp] at h1
  norm_num [abs_of_pos, abs_of_neg] at h1

end SafeAgents
