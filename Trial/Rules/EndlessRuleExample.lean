import Trial.Rules.EndlessRoom

/-!
# Where situations recur, three policies may be consistent with the note's rule (trial)

A robot is in a room. Each move takes the same time. The robot may stay, and then the same situation
comes back; or it may leave for good, to a place where long-term power is low (`V_L = 15`; staying
for ever would give `V_L = 1`). The human's power in the room is 0, whatever the robot does. The
robot's policy gives the chance of staying, the same each time.

The note's rule with `β = 2η` makes the robot leave the more often the worse staying is. How good
staying is depends on how often the robot will leave later. So a robot that expects to leave soon
has less reason to stay now.

**`steady_iff`**: with a discount of `13/16` per move exactly three policies are consistent: the
robot stays with chance `4/5`, `25/26` or `64/65`. In the room `V_L` is then `15/2`, `3` or `15/8`,
so long-term power differs, too.

Where every play ends there is exactly one consistent policy (`OpenHier.consistent_exactly_one`).
So where situations recur something has to be added that tells which of the three is meant.
`Trial/Rules/EndlessRuleExampleCut.lean` looks at one candidate, the limit of plays that are cut off
later and later.

**Status**: every theorem is proved in Lean, with the standard axioms only.
-/

namespace SafeAgents.OpenHier.EndlessExample

open Hierarchy Constrained EndlessRoom

/-- **The data of the metric and the rule.** The exponents are `ζ = 2`, `ξ = 1`, `η = 1`, and
`β = 2`; the unit of volume and both rates are 1. Each move takes the time `d` with
`e^(−d) = 13/16`. The human has no waypoints. Outside `V_L = 15`. -/
noncomputable abbrev data : OpenHier Unit Unit Bool Unit Room :=
  roomData ⟨2, 1, 1, 2, 1, 1, 1⟩ (Real.log (16 / 13)) ∅ (fun _ => 0) 1 15

/-! ### The equations in the room -/

/-- The discount of a move is `13/16`. -/
theorem disc_move : expFactor 1 (Real.log (16 / 13)) = 13 / 16 := by
  rw [expFactor, one_mul, Real.exp_neg, Real.exp_log (by norm_num)]
  norm_num

/-- The weight of the time of a move is `3/16`. -/
theorem stay_move : stayExp 1 (Real.log (16 / 13)) = 3 / 16 := by
  rw [stayExp, disc_move]
  norm_num

/-- With no goals but the trivial one the power of the human is 0, and the recursion for `V_L` in
the room is a mean of two numbers.

* `p`: the policy
* `V`, `h`: numbers of goals that are 1 in the room
* `w`: the value after the move

The result is an equation. -/
theorem lowStep_eq (p : Sit Unit Room → Bool → ℝ) {V : Unit → Sit Unit Room → ℝ}
    (h : V () home = 1) (w : ℝ) :
    lowStepRoom ⟨2, 1, 1, 2, 1, 1, 1⟩ (Real.log (16 / 13)) ∅ (fun _ => 0) 1 15 p V w =
      p home true * (3 / 16 + 13 / 16 * w) + p home false * (3 / 16 + 13 / 16 * 15) := by
  unfold lowStepRoom
  rw [powerOf_eq one_ne_zero, h, Real.logb_one, disc_move, stay_move]
  norm_num

/-- **The rule in the room**: the robot stays with chance `15² / (15² + w²)`, where `w` is the value
of `V_L` in the room and 15 the one outside.

* `W`, `h1`, `h2`: the values of `V_L`

The result is the chance of staying and the chance of leaving. -/
theorem rule_eq {W : Sit Unit Room → ℝ} (h1 : 0 < W home) (h2 : W away = 15) :
    data.ruleOf W home true = 225 / (225 + W home ^ 2) ∧
      data.ruleOf W home false = W home ^ 2 / (225 + W home ^ 2) := by
  have p1 : ∀ x : ℝ, 0 < x → x ^ (-((2 : ℝ) / 1)) = (x ^ 2)⁻¹ := fun x hx => by
    rw [div_one, Real.rpow_neg hx.le, show ((2 : ℝ)) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have h3 : 0 < W home ^ 2 := by positivity
  have h4 : 0 < W away := by rw [h2]; norm_num
  have e1 : data.ruleOf W home true = _ := rule_home h1 h4 true
  have e2 : data.ruleOf W home false = _ := rule_home h1 h4 false
  constructor
  · rw [e1]
    show W home ^ (-((2 : ℝ) / 1)) / (W home ^ (-((2 : ℝ) / 1)) + W away ^ (-((2 : ℝ) / 1))) = _
    rw [h2, p1 _ h1, p1 _ (by norm_num)]
    field_simp
    ring
  · rw [e2]
    show W away ^ (-((2 : ℝ) / 1)) / (W home ^ (-((2 : ℝ) / 1)) + W away ^ (-((2 : ℝ) / 1))) = _
    rw [h2, p1 _ h1, p1 _ (by norm_num)]
    field_simp
    ring

/-! ### Exactly three consistent policies -/

/-- **The value of `V_L` in the room is one of three numbers**, if the policy is consistent.

* `p`, `V`, `W`, `h`: a consistent policy with its numbers

The result is that `V_L` is `15/8`, `3` or `15/2`, and that the chance of staying follows from it.
-/
theorem steady_value {p : Sit Unit Room → Bool → ℝ} {V : Unit → Sit Unit Room → ℝ}
    {W : Sit Unit Room → ℝ} (h : data.Steady places p V W) :
    (W home = 15 / 8 ∨ W home = 3 ∨ W home = 15 / 2) ∧
      p home true = 225 / (225 + W home ^ 2) ∧ p home false = W home ^ 2 / (225 + W home ^ 2) := by
  have h1 : 0 < W home := h.lows.pos home home_mem
  have h2 : W away = 15 := h.lows.edge away away_mem (no_hand away_mem) edge_away
  obtain ⟨r1, r2⟩ := rule_eq h1 h2
  have e1 := (h.rule home home_mem moves_home true).trans r1
  have e2 := (h.rule home home_mem moves_home false).trans r2
  refine ⟨?_, e1, e2⟩
  obtain ⟨hV, e⟩ := steady_home h
  rw [lowStep_eq p (hV.trans (add_eq_left.2 Finset.sum_empty)), e1, e2] at e
  have h3 : 0 < 225 + W home ^ 2 := by positivity
  have hroot : (8 * W home - 15) * ((W home - 3) * (2 * W home - 15)) = 0 := by
    field_simp at e
    linarith
  rcases mul_eq_zero.1 hroot with h4 | h4
  · exact Or.inl (by linarith)
  · rcases mul_eq_zero.1 h4 with h5 | h5
    · exact Or.inr (Or.inl (by linarith))
    · exact Or.inr (Or.inr (by linarith))

/-- **Each of the three values belongs to a consistent policy.**

* `p`: a policy
* `w`, `hw`: one of the three values
* `h1`, `h2`: the chances of staying and leaving that belong to it

The result is that the policy is consistent, with the number of goals 1 and with this value of `V_L`
in the room. -/
theorem steady_of_value {p : Sit Unit Room → Bool → ℝ} {w : ℝ}
    (hw : w = 15 / 8 ∨ w = 3 ∨ w = 15 / 2) (h1 : p home true = 225 / (225 + w ^ 2))
    (h2 : p home false = w ^ 2 / (225 + w ^ 2)) :
    data.Steady places p (fun _ => vals 1 1) (vals 15 w) := by
  have hpos : 0 < w := by rcases hw with h | h | h <;> rw [h] <;> norm_num
  obtain ⟨r1, r2⟩ := rule_eq (W := vals 15 w) hpos rfl
  refine steady_mk le_rfl (by norm_num) le_rfl hpos (add_eq_left.2 Finset.sum_empty).symm ?_
    fun a => ?_
  · rw [lowStep_eq p rfl, h1, h2]
    rcases hw with h | h | h <;> rw [h] <;> norm_num
  · cases a
    · exact h2.trans r2.symm
    · exact h1.trans r1.symm

/-- **Exactly three policies are consistent with the note's rule**: the robot stays with chance
`4/5`, `25/26` or `64/65`, and otherwise leaves.

* `p`: a policy

The result is an equivalence; only the law in the room matters. -/
theorem steady_iff (p : Sit Unit Room → Bool → ℝ) :
    (∃ V W, data.Steady places p V W) ↔
      (p home true = 4 / 5 ∨ p home true = 25 / 26 ∨ p home true = 64 / 65) ∧
        p home false = 1 - p home true := by
  constructor
  · rintro ⟨V, W, h⟩
    obtain ⟨hw, h1, h2⟩ := steady_value h
    rcases hw with h3 | h3 | h3
    · rw [h3] at h1 h2
      exact ⟨Or.inr (Or.inr (h1.trans (by norm_num))), by rw [h1, h2]; norm_num⟩
    · rw [h3] at h1 h2
      exact ⟨Or.inr (Or.inl (h1.trans (by norm_num))), by rw [h1, h2]; norm_num⟩
    · rw [h3] at h1 h2
      exact ⟨Or.inl (h1.trans (by norm_num)), by rw [h1, h2]; norm_num⟩
  · rintro ⟨h | h | h, h'⟩
    · exact ⟨_, _, steady_of_value (w := 15 / 2) (Or.inr (Or.inr rfl)) (h.trans (by norm_num))
        (by rw [h', h]; norm_num)⟩
    · exact ⟨_, _, steady_of_value (w := 3) (Or.inr (Or.inl rfl)) (h.trans (by norm_num))
        (by rw [h', h]; norm_num)⟩
    · exact ⟨_, _, steady_of_value (w := 15 / 8) (Or.inl rfl) (h.trans (by norm_num))
        (by rw [h', h]; norm_num)⟩

end SafeAgents.OpenHier.EndlessExample
