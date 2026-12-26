import Trial.Rules.EndlessRoom
import Trial.Rules.EndlessRuleOne

/-!
# Where situations recur: power that feeds on itself, three consistent policies with `β = η` (trial)

`Trial/Rules/EndlessRuleOne.lean` proves that exactly one policy is consistent with the note's rule
if `β ≤ η`, if all moves from a situation take the same time, and if the robot has no hand in what
the humans can reach. This file shows that the last condition cannot be left out.

A robot is in a room with a human. It may help them, and then the same situation comes back; or it
may leave for good. Only with the robot's help can the human reach the place outside, if they want
to; the robot expects that they will not go. So the more likely the robot is to help, the greater is
the human's power in the room, the better is it for long-term power to be there, and the more reason
has the robot to stay and help. A habit of helping keeps itself up, and so does a habit of leaving.

* **`three`**: with `β = η = 4` and the numbers below three policies are consistent. The robot helps
  with a chance above `1/2`, between `1/10` and `1/2`, or below `1/10`.

**Status**: every theorem is proved in Lean, with the standard axioms only.
-/

namespace SafeAgents.OpenHier.EndlessHelp

open Hierarchy Constrained EndlessRoom

/-- The numbers of the metric: `ζ = 2`, `ξ = 4`, `η = 4`, `β = 4`; the unit of volume and both rates
are 1. -/
noncomputable abbrev numbers : MetricPar := ⟨2, 4, 4, 4, 1, 1, 1⟩

/-- **The data.** Each move takes the time `log 2`, so that the discount is `1/2`. The only waypoint
of the human is the place outside; they can reach it in the time of the move if the robot helps, and
not if it leaves. Outside the weighted number of goals is 396, and `V_L = 1/128`. -/
noncomputable abbrev data : OpenHier Unit Unit Bool Unit Room :=
  roomData numbers (Real.log 2) {(none, false)}
    (fun a => if a then Meas.pure (Real.log 2) else 0) 396 (1 / 128)

/-- The discount of a move is `1/2`. -/
theorem disc_move : expFactor 1 (Real.log 2) = 1 / 2 := by
  rw [expFactor, one_mul, Real.exp_neg, Real.exp_log two_pos]
  norm_num

/-- The weight of the time of a move is `1/2`. -/
theorem stay_move : stayExp 1 (Real.log 2) = 1 / 2 := by
  rw [stayExp, disc_move]
  norm_num

/-- **The weighted number of goals in the room** is `1 + 99 π²`, if the robot helps with chance `π`.

* `p`: the policy
* `V`, `h`: numbers of goals that are 396 outside

The result is an equation. -/
theorem goals_eq (p : Sit Unit Room → Bool → ℝ) {V : Sit Unit Room → ℝ} (h : V away = 396) :
    goalsAdd numbers (Real.log 2) {(none, false)}
      (fun a => if a then Meas.pure (Real.log 2) else 0) 396 (1 / 128) p V =
      99 * p home true ^ 2 := by
  unfold goalsAdd
  rw [Finset.sum_singleton]
  have e : data.wayTerm p () (⟨(), true⟩ : Σ i, Room i) [] (none, false) =
      (1 / 2 * p home true) ^ 2 := by
    have q : (∑ a : Bool, p home a * Meas.expect
        (if a then Meas.pure (Real.log 2) else (0 : Meas ℝ ℝ)) (expFactor 1)) =
        1 / 2 * p home true := by
      rw [Fintype.sum_bool, ite_eq_left rfl, ite_eq_right (by simp), Meas.expect_pure, disc_move,
        show Meas.expect (0 : Meas ℝ ℝ) (expFactor 1) = 0 from Finsupp.sum_zero_index, mul_zero,
        add_zero, mul_comm]
    show termReal 2 _ (∑ a : Bool, p home a * Meas.expect
        (if a then Meas.pure (Real.log 2) else (0 : Meas ℝ ℝ)) (expFactor 1)) = _
    rw [q]
    show (((1 : ℝ) * 1) / 1) ^ ((1 : ℝ) - 2) * (1 / 2 * p home true) ^ (2 : ℝ) = _
    rw [mul_one, div_one, Real.one_rpow, one_mul, Real.rpow_two]
  rw [e, show V [⟨(), ((none, false) : Option Unit × Bool).2⟩] = 396 from h]
  ring

/-- **The recursion for `V_L` in the room.**

* `p`: the policy
* `V`, `c`, `h`, `hc`: the number of goals in the room, which is positive
* `w`: the value after the move

The result is an equation. -/
theorem lowStep_eq (p : Sit Unit Room → Bool → ℝ) {V : Unit → Sit Unit Room → ℝ} {c : ℝ}
    (h : V () home = c) (hc : 0 < c) (w : ℝ) :
    lowStepRoom numbers (Real.log 2) {(none, false)}
      (fun a => if a then Meas.pure (Real.log 2) else 0) 396 (1 / 128) p V w =
      p home true * (1 / 2 / c ^ 2 + 1 / 2 * w) + p home false * (1 / 2 / c ^ 2 + 1 / 256) := by
  have e : (2 : ℝ) ^ (-((4 : ℝ) * (1 / 2 * Real.logb 2 c))) = (c ^ 2)⁻¹ := by
    rw [show (4 : ℝ) * (1 / 2 * Real.logb 2 c) = Real.logb 2 c * 2 by ring,
      Real.rpow_neg two_pos.le, Real.rpow_mul two_pos.le, Real.rpow_logb two_pos (by norm_num) hc,
      Real.rpow_two]
  unfold lowStepRoom
  rw [powerOf_eq four_ne_zero, h, e, disc_move, stay_move]
  ring

/-- **The rule in the room**: the robot helps with chance `1/(1 + u)`, where `u` is the value of
`V_L` in the room divided by the one outside.

* `u`, `hu`: the quotient

The result is the chance of helping and the chance of leaving. -/
theorem rule_eq {u : ℝ} (hu : 0 < u) :
    data.ruleOf (vals (1 / 128) (u / 128)) home true = 1 / (1 + u) ∧
      data.ruleOf (vals (1 / 128) (u / 128)) home false = u / (1 + u) := by
  have p1 : ∀ x : ℝ, 0 < x → x ^ (-((4 : ℝ) / 4)) = x⁻¹ := fun x hx => by
    rw [div_self four_ne_zero, Real.rpow_neg hx.le, Real.rpow_one]
  have h1 : 0 < u / 128 := by positivity
  have h2 : (0 : ℝ) < 1 / 128 := by norm_num
  have e1 : data.ruleOf (vals (1 / 128) (u / 128)) home true = _ :=
    rule_home (W := vals (1 / 128) (u / 128)) h1 h2 true
  have e2 : data.ruleOf (vals (1 / 128) (u / 128)) home false = _ :=
    rule_home (W := vals (1 / 128) (u / 128)) h1 h2 false
  constructor
  · rw [e1]
    show (u / 128) ^ (-((4 : ℝ) / 4)) /
      ((u / 128) ^ (-((4 : ℝ) / 4)) + (1 / 128) ^ (-((4 : ℝ) / 4))) = _
    rw [p1 _ h1, p1 _ h2]
    field_simp
  · rw [e2]
    show (1 / 128) ^ (-((4 : ℝ) / 4)) /
      ((u / 128) ^ (-((4 : ℝ) / 4)) + (1 / 128) ^ (-((4 : ℝ) / 4))) = _
    rw [p1 _ h1, p1 _ h2]
    field_simp

/-- **A solution of the equation gives a consistent policy.**

* `u`, `hu`, `h`: a positive solution of `64/(1 + 99/(1 + u)²)² = u²/(1 + u)`

The result is that the rule for the value `u/128` in the room is consistent. -/
theorem steady_of_root {u : ℝ} (hu : 0 < u)
    (h : 64 / (1 + 99 * (1 / (1 + u)) ^ 2) ^ 2 = u ^ 2 / (1 + u)) :
    data.Steady places (data.ruleOf (vals (1 / 128) (u / 128)))
      (fun _ => vals 396 (1 + 99 * (1 / (1 + u)) ^ 2)) (vals (1 / 128) (u / 128)) := by
  obtain ⟨r1, r2⟩ := rule_eq hu
  have hc : (1 : ℝ) ≤ 1 + 99 * (1 / (1 + u)) ^ 2 := le_add_of_nonneg_right (by positivity)
  refine steady_mk (by norm_num) (by norm_num) hc (by positivity) ?_ ?_ fun a => rfl
  · rw [goals_eq _ rfl, r1]
  · rw [lowStep_eq _ (c := 1 + 99 * (1 / (1 + u)) ^ 2) rfl (zero_lt_one.trans_le hc), r1, r2]
    generalize (1 + 99 * (1 / (1 + u)) ^ 2) ^ 2 = c at h
    have e : 1 / 2 / c = 64 / c / 128 := by ring
    rw [e, h]
    field_simp
    ring

/-- **Three consistent policies with `β = η`**, although all moves take the same time. The human's
power in the room depends on the robot's policy there. -/
theorem three : data.Sound ∧ data.SameTime places ∧ ∃ p₁ p₂ p₃ V₁ V₂ V₃ W₁ W₂ W₃,
    data.Steady places p₁ V₁ W₁ ∧ data.Steady places p₂ V₂ W₂ ∧ data.Steady places p₃ V₃ W₃ ∧
      p₁ home true < 1 / 10 ∧ (1 / 10 < p₂ home true ∧ p₂ home true < 1 / 2) ∧
        1 / 2 < p₃ home true := by
  let h : ℝ → ℝ := fun u => 64 / (1 + 99 * (1 / (1 + u)) ^ 2) ^ 2 - u ^ 2 / (1 + u)
  have hcont : ContinuousOn h (Set.Ici 0) := by
    have n : ∀ u ∈ Set.Ici (0 : ℝ), 1 + u ≠ 0 := fun u hu =>
      (add_pos_of_pos_of_nonneg zero_lt_one hu).ne'
    have c1 : ContinuousOn (fun u : ℝ => 1 + u) (Set.Ici 0) :=
      continuousOn_const.add continuousOn_id
    refine (continuousOn_const.div ((continuousOn_const.add (continuousOn_const.mul
      ((continuousOn_const.div c1 n).pow 2))).pow 2) fun u _ => ?_).sub
        ((continuousOn_id.pow 2).div c1 n)
    show (1 + 99 * (1 / (1 + u)) ^ 2) ^ 2 ≠ 0
    positivity
  have h0 : 0 < h 0 := by norm_num [h]
  have h1 : h 1 < 0 := by norm_num [h]
  have h9 : 0 < h 9 := by norm_num [h]
  have h99 : h 99 < 0 := by norm_num [h]
  obtain ⟨x, ⟨x1, x2⟩, x3⟩ := intermediate_value_Icc' (zero_le_one (α := ℝ))
    (hcont.mono fun u hu => hu.1) ⟨h1.le, h0.le⟩
  obtain ⟨y, ⟨y1, y2⟩, y3⟩ := intermediate_value_Icc (show (1 : ℝ) ≤ 9 by norm_num)
    (hcont.mono fun u hu => zero_le_one.trans hu.1) ⟨h1.le, h9.le⟩
  obtain ⟨z, ⟨z1, z2⟩, z3⟩ := intermediate_value_Icc' (show (9 : ℝ) ≤ 99 by norm_num)
    (hcont.mono fun u hu => (show (0 : ℝ) ≤ 9 by norm_num).trans hu.1) ⟨h99.le, h9.le⟩
  have x0 : 0 < x := lt_of_le_of_ne x1 fun e => h0.ne' (e ▸ x3)
  have x4 : x < 1 := lt_of_le_of_ne x2 fun e => h1.ne (e ▸ x3)
  have y4 : 1 < y := lt_of_le_of_ne y1 fun e => h1.ne (e ▸ y3)
  have y5 : y < 9 := lt_of_le_of_ne y2 fun e => h9.ne' (e ▸ y3)
  have z4 : 9 < z := lt_of_le_of_ne z1 fun e => h9.ne' (e ▸ z3)
  have y0 : 0 < y := zero_lt_one.trans y4
  have z0 : 0 < z := (show (0 : ℝ) < 9 by norm_num).trans z4
  refine ⟨sound zero_le_one two_pos one_pos (Real.log_pos one_lt_two).le (fun a => ?_)
    (by norm_num) (by norm_num), fun ix up hs hm => ?_, _, _, _, _, _, _, _, _, _,
    steady_of_root z0 (sub_eq_zero.1 z3), steady_of_root y0 (sub_eq_zero.1 y3),
    steady_of_root x0 (sub_eq_zero.1 x3), ?_, ⟨?_, ?_⟩, ?_⟩
  · cases a
    · exact fun _ => le_rfl
    · exact (Meas.isProb_pure _).1
  · cases eq_home hs hm
    exact ⟨_, Real.log_pos one_lt_two, fun a _ m' hm' => by
      obtain rfl := Finset.mem_singleton.1 (Finsupp.support_single_subset hm')
      rfl⟩
  · rw [(rule_eq z0).1, one_div_lt_one_div (by positivity) (by norm_num)]
    linarith
  · rw [(rule_eq y0).1, one_div_lt_one_div (by norm_num) (by positivity)]
    linarith
  · rw [(rule_eq y0).1, one_div_lt_one_div (by positivity) (by norm_num)]
    linarith
  · rw [(rule_eq x0).1, one_div_lt_one_div (by norm_num) (by positivity)]
    linarith

end SafeAgents.OpenHier.EndlessHelp
