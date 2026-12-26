import Trial.Rules.EndlessRoom

/-!
# Plays that are cut off later and later need not have a limit (trial)

A robot is in a room with a human. It may stay, and then the same situation comes back; or it may do
the human a favour and leave for good. The human's only goal is that the favour is done next. So the
human's power in the room is the greater the more likely the robot is to do the favour, and it is
the greater the more often the robot leaves.

* If the robot is likely to leave, the human has much power in the room. Then staying is good for
  long-term power, and the rule makes the robot stay more often.
* If the robot is likely to stay, the human has little power in the room. Then staying is worse, and
  the rule makes the robot leave more often.

Now the plays are cut off after `n` moves (`OpenHier.CutRun`). With `n + 1` moves left the robot
reads what it will do with `n` moves left, and does the opposite.

* **`swing`**: with the numbers below, and `V_L = 13/198` in the room at the cut, the chance of
  leaving is `1/5`, `4/5`, `1/5`, `4/5`, … as the number of moves grows. So there is no limit
  (`no_limit`).
* **`exactly_one`**: still exactly one policy is consistent with the rule.

So where situations recur, consistent policies cannot always be found by cutting the plays off later
and later, not even where only one exists.

**Status**: every theorem is proved in Lean, with the standard axioms only.
-/

namespace SafeAgents.OpenHier.EndlessSwing

open Hierarchy Constrained EndlessRoom Filter Topology

/-- The numbers of the metric: `ζ = 2`, `ξ = 2`, `η = 2`, `β = 4`; the unit of volume and both rates
are 1. -/
noncomputable abbrev numbers : MetricPar := ⟨2, 2, 2, 4, 1, 1, 1⟩

/-- **The data.** Each move takes the time `d` with `e^(−d) = 5/18`. The only waypoint of the human
is the place outside; they reach it in the time of the move if the robot leaves, and not if it
stays. Outside the weighted number of goals is 648, and `V_L = 13/99`. -/
noncomputable abbrev data : OpenHier Unit Unit Bool Unit Room :=
  roomData numbers (Real.log (18 / 5)) {(none, false)}
    (fun a => if a then 0 else Meas.pure (Real.log (18 / 5))) 648 (13 / 99)

/-- The discount of a move is `5/18`. -/
theorem disc_move : discExp 1 (Real.log (18 / 5)) = 5 / 18 := by
  rw [discExp, one_mul, Real.exp_neg, Real.exp_log (by norm_num)]
  norm_num

/-- The weight of the time of a move is `13/18`. -/
theorem stay_move : stayExp 1 (Real.log (18 / 5)) = 13 / 18 := by
  rw [stayExp, disc_move]
  norm_num

/-- **The weighted number of goals in the room** is `1 + 50 π²`, if the robot leaves with chance
`π`.

* `p`: the policy
* `V`, `h`: numbers of goals that are 648 outside

The result is an equation. -/
theorem goals_eq (p : Sit Unit Room → Bool → ℝ) {V : Sit Unit Room → ℝ} (h : V away = 648) :
    goalsAdd numbers (Real.log (18 / 5)) {(none, false)}
      (fun a => if a then 0 else Meas.pure (Real.log (18 / 5))) 648 (13 / 99) p V =
      50 * p home false ^ 2 := by
  unfold goalsAdd
  rw [Finset.sum_singleton]
  have e : data.wayTerm p () (⟨(), true⟩ : Σ i, Room i) [] (none, false) =
      (5 / 18 * p home false) ^ 2 := by
    have q : (∑ a : Bool, p home a * Meas.expect
        (if a then (0 : Meas ℝ ℝ) else Meas.pure (Real.log (18 / 5))) (discExp 1)) =
        5 / 18 * p home false := by
      rw [Fintype.sum_bool, ite_eq_left rfl, ite_eq_right (by simp), Meas.expect_pure, disc_move,
        show Meas.expect (0 : Meas ℝ ℝ) (discExp 1) = 0 from Finsupp.sum_zero_index, mul_zero,
        zero_add, mul_comm]
    show termReal 2 _ (∑ a : Bool, p home a * Meas.expect
        (if a then (0 : Meas ℝ ℝ) else Meas.pure (Real.log (18 / 5))) (discExp 1)) = _
    rw [q]
    show (((1 : ℝ) * 1) / 1) ^ ((1 : ℝ) - 2) * (5 / 18 * p home false) ^ (2 : ℝ) = _
    rw [mul_one, div_one, Real.one_rpow, one_mul, Real.rpow_two]
  rw [e, show V [⟨(), ((none, false) : Option Unit × Bool).2⟩] = 648 from h]
  ring

/-- **The recursion for `V_L` in the room.**

* `p`: the policy
* `V`, `c`, `h`, `hc`: the number of goals in the room, which is positive
* `w`: the value after the move

The result is an equation. -/
theorem lowStep_eq (p : Sit Unit Room → Bool → ℝ) {V : Unit → Sit Unit Room → ℝ} {c : ℝ}
    (h : V () home = c) (hc : 0 < c) (w : ℝ) :
    lowStepRoom numbers (Real.log (18 / 5)) {(none, false)}
      (fun a => if a then 0 else Meas.pure (Real.log (18 / 5))) 648 (13 / 99) p V w =
      p home true * (13 / 18 / c + 5 / 18 * w) +
        p home false * (13 / 18 / c + 5 / 18 * (13 / 99)) := by
  have e : (2 : ℝ) ^ (-((2 : ℝ) * (1 / 2 * Real.logb 2 c))) = c⁻¹ := by
    rw [show (2 : ℝ) * (1 / 2 * Real.logb 2 c) = Real.logb 2 c by ring, Real.rpow_neg two_pos.le,
      Real.rpow_logb two_pos (by norm_num) hc]
  unfold lowStepRoom
  rw [powerOf_eq two_ne_zero, h, e, disc_move, stay_move]
  ring

/-- **The rule in the room**: the robot leaves with chance `w² / (k² + w²)`, where `w` is the value
of `V_L` in the room and `k = 13/99` the one outside.

* `W`, `h1`, `h2`: the values of `V_L`

The result is the chance of staying and the chance of leaving. -/
theorem rule_eq {W : Sit Unit Room → ℝ} (h1 : 0 < W home) (h2 : W away = 13 / 99) :
    data.ruleOf W home true = (13 / 99) ^ 2 / ((13 / 99) ^ 2 + W home ^ 2) ∧
      data.ruleOf W home false = W home ^ 2 / ((13 / 99) ^ 2 + W home ^ 2) := by
  have p1 : ∀ x : ℝ, 0 < x → x ^ (-((4 : ℝ) / 2)) = (x ^ 2)⁻¹ := fun x hx => by
    rw [show (4 : ℝ) / 2 = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hx.le, Real.rpow_natCast]
  have h3 : 0 < W home ^ 2 := by positivity
  have h4 : 0 < W away := by rw [h2]; norm_num
  have e1 : data.ruleOf W home true = _ := rule_home h1 h4 true
  have e2 : data.ruleOf W home false = _ := rule_home h1 h4 false
  constructor
  · rw [e1]
    show W home ^ (-((4 : ℝ) / 2)) / (W home ^ (-((4 : ℝ) / 2)) + W away ^ (-((4 : ℝ) / 2))) = _
    rw [h2, p1 _ h1, p1 _ (by norm_num)]
    field_simp
  · rw [e2]
    show W away ^ (-((4 : ℝ) / 2)) / (W home ^ (-((4 : ℝ) / 2)) + W away ^ (-((4 : ℝ) / 2))) = _
    rw [h2, p1 _ h1, p1 _ (by norm_num)]
    field_simp

/-! ### The plays that are cut off -/

/-- **One move more.** The value of `V_L` in the room with one move more, if it is `w` before. -/
noncomputable def oneMore (w : ℝ) : ℝ :=
  (13 / 99) ^ 2 / ((13 / 99) ^ 2 + w ^ 2) *
      (13 / 18 / (1 + 50 * (w ^ 2 / ((13 / 99) ^ 2 + w ^ 2)) ^ 2) + 5 / 18 * w) +
    w ^ 2 / ((13 / 99) ^ 2 + w ^ 2) *
      (13 / 18 / (1 + 50 * (w ^ 2 / ((13 / 99) ^ 2 + w ^ 2)) ^ 2) + 5 / 18 * (13 / 99))

/-- `13/198` becomes `26/99`. -/
theorem oneMore_low : oneMore (13 / 198) = 26 / 99 := by
  norm_num [oneMore]

/-- `26/99` becomes `13/198`. -/
theorem oneMore_high : oneMore (26 / 99) = 13 / 198 := by
  norm_num [oneMore]

/-- It is positive for a positive number.

* `w`, `hw`: the number

The result is an inequality. -/
theorem oneMore_pos {w : ℝ} (hw : 0 < w) : 0 < oneMore w := by
  unfold oneMore
  positivity

/-- **In a play that is cut off, one move more is one step of `oneMore`.**

* `V`, `W`, `h`: the numbers of the plays that are cut off
* `n`: the number of moves

The result is an equation. -/
theorem cut_step {V : ℕ → Unit → Sit Unit Room → ℝ} {W : ℕ → Sit Unit Room → ℝ}
    (h : data.CutRun places V W) (n : ℕ) : W (n + 1) home = oneMore (W n home) := by
  obtain ⟨e1, e2⟩ := cut_home h n
  obtain ⟨h1, h2⟩ := h.edge n away away_mem (no_hand away_mem) edge_away
  obtain ⟨r1, r2⟩ := rule_eq (h.pos n home home_mem) h2
  rw [goals_eq _ (h1 ()), r2] at e1
  rw [e2, lowStep_eq _ e1 (by positivity), r1, r2]
  rfl

/-- **There are such plays** for every positive value that is assumed for `V_L` in the room at the
cut.

* `w`, `hw`: the value

The result is that the numbers of the plays exist. -/
theorem cut_exists {w : ℝ} (hw : 0 < w) :
    ∃ V W, data.CutRun places V W ∧ W 0 home = w := by
  have hpos : ∀ n, 0 < oneMore^[n] w := fun n => by
    induction n with
    | zero => exact hw
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact oneMore_pos ih
  let c : ℕ → ℝ := fun n => n.casesOn 1 fun k =>
    1 + 50 * ((oneMore^[k] w) ^ 2 / ((13 / 99) ^ 2 + (oneMore^[k] w) ^ 2)) ^ 2
  have hc : ∀ n, 1 ≤ c n := fun n => by
    cases n with
    | zero => exact le_rfl
    | succ k => exact le_add_of_nonneg_right (by positivity)
  refine ⟨fun n _ => vals 648 (c n), fun n => vals (13 / 99) (oneMore^[n] w), cutRun_mk (c := c)
    (w := fun n => oneMore^[n] w) (by norm_num) (by norm_num) hc hpos (fun n => ?_) fun n => ?_,
    rfl⟩
  · obtain ⟨-, r2⟩ := rule_eq (W := vals (13 / 99) (oneMore^[n] w)) (hpos n) rfl
    rw [goals_eq _ rfl, r2]
    rfl
  · obtain ⟨r1, r2⟩ := rule_eq (W := vals (13 / 99) (oneMore^[n] w)) (hpos n) rfl
    rw [lowStep_eq _ rfl (zero_lt_one.trans_le (hc (n + 1))), r1, r2,
      Function.iterate_succ_apply']
    rfl

/-- **The values swing for ever**: if `V_L = 13/198` is assumed in the room at the cut, then `V_L`
in the room is `13/198`, `26/99`, `13/198`, `26/99`, … as the number of moves grows.

* `V`, `W`, `h`: the numbers of the plays that are cut off
* `h0`: the value that is assumed at the cut
* `n`: half of the number of moves

The result is the two values. -/
theorem swing_value {V : ℕ → Unit → Sit Unit Room → ℝ} {W : ℕ → Sit Unit Room → ℝ}
    (h : data.CutRun places V W) (h0 : W 0 home = 13 / 198) (n : ℕ) :
    W (2 * n) home = 13 / 198 ∧ W (2 * n + 1) home = 26 / 99 := by
  have key : W (2 * n) home = 13 / 198 := by
    induction n with
    | zero => exact h0
    | succ n ih =>
      rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, cut_step h, cut_step h, ih, oneMore_low,
        oneMore_high]
  exact ⟨key, by rw [cut_step h, key, oneMore_low]⟩

/-- **The behaviour swings for ever**: if `V_L = 13/198` is assumed in the room at the cut, then the
robot leaves with chance `1/5` if the number of moves left is odd, and with chance `4/5` if it is
even.

* `V`, `W`, `h`: the numbers of the plays that are cut off
* `h0`: the value that is assumed at the cut
* `n`: a number; `2 n + 1` and `2 n + 2` moves are left

The result is the two chances. -/
theorem swing {V : ℕ → Unit → Sit Unit Room → ℝ} {W : ℕ → Sit Unit Room → ℝ}
    (h : data.CutRun places V W) (h0 : W 0 home = 13 / 198) (n : ℕ) :
    data.ruleOf (W (2 * n)) home false = 1 / 5 ∧
      data.ruleOf (W (2 * n + 1)) home false = 4 / 5 := by
  obtain ⟨k1, k2⟩ := swing_value h h0 n
  have hw : ∀ k, W k away = 13 / 99 := fun k =>
    (h.edge k away away_mem (no_hand away_mem) edge_away).2
  constructor
  · rw [(rule_eq (h.pos _ home home_mem) (hw _)).2, k1]
    norm_num
  · rw [(rule_eq (h.pos _ home home_mem) (hw _)).2, k2]
    norm_num

/-- **A sequence that takes two values in turn has no limit.**

* `f`: the sequence
* `x`, `y`, `hxy`: the two values
* `h`: the sequence takes them in turn

The result is that no number is the limit. -/
theorem not_tendsto {f : ℕ → ℝ} {x y : ℝ} (hxy : x ≠ y)
    (h : ∀ n, f (2 * n) = x ∧ f (2 * n + 1) = y) : ¬∃ l, Tendsto f atTop (𝓝 l) := by
  rintro ⟨l, hl⟩
  have t1 : Tendsto (fun n : ℕ => 2 * n) atTop atTop :=
    tendsto_atTop_mono (fun n => show n ≤ 2 * n by omega) tendsto_id
  have t2 : Tendsto (fun n : ℕ => 2 * n + 1) atTop atTop :=
    tendsto_atTop_mono (fun n => show n ≤ 2 * n + 1 by omega) tendsto_id
  have e1 : l = x := tendsto_nhds_unique (hl.comp t1)
    (tendsto_const_nhds.congr fun n => (h n).1.symm)
  have e2 : l = y := tendsto_nhds_unique (hl.comp t2)
    (tendsto_const_nhds.congr fun n => (h n).2.symm)
  exact hxy (e1.symm.trans e2)

/-- **The plays have no limit**: there are plays that are cut off after `n` moves, for every `n`,
for which neither the values of `V_L` nor the chances of leaving converge. -/
theorem no_limit : ∃ V W, data.CutRun places V W ∧
    (¬∃ l, Tendsto (fun n => W n home) atTop (𝓝 l)) ∧
      ¬∃ l, Tendsto (fun n => data.ruleOf (W n) home false) atTop (𝓝 l) := by
  obtain ⟨V, W, h, h0⟩ := cut_exists (w := 13 / 198) (by norm_num)
  exact ⟨V, W, h, not_tendsto (by norm_num) (swing_value h h0),
    not_tendsto (by norm_num) (swing h h0)⟩

/-! ### Exactly one consistent policy -/

/-- **The value of `V_L` in the room is a fixed point of `oneMore`**, if the policy is consistent.

* `p`, `V`, `W`, `h`: a consistent policy with its numbers

The result is an equation, and the chances that follow from the value. -/
theorem steady_value {p : Sit Unit Room → Bool → ℝ} {V : Unit → Sit Unit Room → ℝ}
    {W : Sit Unit Room → ℝ} (h : data.Steady places p V W) :
    W home = oneMore (W home) ∧
      p home true = (13 / 99) ^ 2 / ((13 / 99) ^ 2 + W home ^ 2) ∧
        p home false = W home ^ 2 / ((13 / 99) ^ 2 + W home ^ 2) := by
  have h2 : W away = 13 / 99 := h.lows.edge away away_mem (no_hand away_mem) edge_away
  obtain ⟨r1, r2⟩ := rule_eq (h.lows.pos home home_mem) h2
  have e1 := (h.rule home home_mem moves_home true).trans r1
  have e2 := (h.rule home home_mem moves_home false).trans r2
  refine ⟨?_, e1, e2⟩
  obtain ⟨g1, g2⟩ := steady_home h
  rw [goals_eq _ (h.counts.edge () away away_mem (no_hand away_mem) edge_away), e2] at g1
  rw [lowStep_eq _ g1 (by positivity), e1, e2] at g2
  exact g2

/-- **`oneMore` as a sum** of what the time of the move adds, which falls with `w`, and of the
discounted value after it.

* `w`, `hw`: a positive number

The result is an equation. -/
theorem oneMore_eq {w : ℝ} (hw : 0 < w) :
    oneMore w = 13 / 18 / (1 + 50 * (w ^ 2 / ((13 / 99) ^ 2 + w ^ 2)) ^ 2) +
      5 / 18 * (13 / 99 + (13 / 99) ^ 2 * (w - 13 / 99) / ((13 / 99) ^ 2 + w ^ 2)) := by
  have h : (0 : ℝ) < (13 / 99) ^ 2 + w ^ 2 := by positivity
  unfold oneMore
  generalize 13 / 18 / (1 + 50 * (w ^ 2 / ((13 / 99) ^ 2 + w ^ 2)) ^ 2) = c
  field_simp
  ring

/-- `oneMore` has no two fixed points among the positive numbers.

* `u`, `v`, `hu`, `h`: two positive numbers, the second greater
* `eu`, `ev`: they are fixed points

The result is a contradiction. -/
theorem no_two {u v : ℝ} (hu : 0 < u) (h : u < v) (eu : u = oneMore u) (ev : v = oneMore v) :
    False := by
  have hv : 0 < v := hu.trans h
  have du : (0 : ℝ) < (13 / 99) ^ 2 + u ^ 2 := by positivity
  have dv : (0 : ℝ) < (13 / 99) ^ 2 + v ^ 2 := by positivity
  rw [oneMore_eq hu] at eu
  rw [oneMore_eq hv] at ev
  have h1 : u ^ 2 / ((13 / 99) ^ 2 + u ^ 2) < v ^ 2 / ((13 / 99) ^ 2 + v ^ 2) := by
    rw [div_lt_div_iff₀ du dv]
    nlinarith [mul_pos (sub_pos.2 h) (add_pos hu hv)]
  have h2 : 13 / 18 / (1 + 50 * (v ^ 2 / ((13 / 99) ^ 2 + v ^ 2)) ^ 2) <
      13 / 18 / (1 + 50 * (u ^ 2 / ((13 / 99) ^ 2 + u ^ 2)) ^ 2) := by
    have h0 : 0 ≤ u ^ 2 / ((13 / 99) ^ 2 + u ^ 2) := by positivity
    refine div_lt_div_of_pos_left (by norm_num) (by positivity) ?_
    nlinarith [mul_pos (sub_pos.2 h1) (add_pos_of_nonneg_of_pos h0 (h0.trans_lt h1))]
  have h3 : 5 / 18 * ((13 / 99) ^ 2 * (v - 13 / 99) / ((13 / 99) ^ 2 + v ^ 2) -
      (13 / 99) ^ 2 * (u - 13 / 99) / ((13 / 99) ^ 2 + u ^ 2)) < v - u := by
    have e : (13 / 99) ^ 2 * (v - 13 / 99) / ((13 / 99) ^ 2 + v ^ 2) -
        (13 / 99) ^ 2 * (u - 13 / 99) / ((13 / 99) ^ 2 + u ^ 2) =
        (v - u) * ((13 / 99) ^ 2 * ((13 / 99) ^ 2 - u * v + 13 / 99 * (u + v)) /
          (((13 / 99) ^ 2 + v ^ 2) * ((13 / 99) ^ 2 + u ^ 2))) := by
      field_simp
      ring
    have e' : (13 / 99) ^ 2 * ((13 / 99) ^ 2 - u * v + 13 / 99 * (u + v)) /
        (((13 / 99) ^ 2 + v ^ 2) * ((13 / 99) ^ 2 + u ^ 2)) < 18 / 5 := by
      rw [div_lt_iff₀ (mul_pos dv du)]
      nlinarith [mul_pos hu hv, sq_nonneg (u - 13 / 99), sq_nonneg (v - 13 / 99), sq_nonneg (u * v),
        sq_nonneg u, sq_nonneg v]
    rw [e]
    nlinarith [mul_pos (sub_pos.2 h) (sub_pos.2 e')]
  linarith

/-- **Exactly one policy is consistent with the note's rule** in this example, although the plays
that are cut off need not have a limit: one exists, and any two agree in the room. -/
theorem exactly_one : ∃ p V W, data.LawsIn places p ∧ data.Steady places p V W ∧
    ∀ p' V' W', data.Steady places p' V' W' → ∀ a, p' home a = p home a := by
  have hS : data.Sound := sound zero_le_one two_pos one_pos (Real.log_nonneg (by norm_num))
    (fun a => by
      cases a
      · exact (Meas.isProb_pure _).1
      · exact fun _ => le_rfl) (by norm_num) (by norm_num)
  obtain ⟨p, V, W, hp, h⟩ := steady_exists handLaw hS staysIn
    (timeRuns (Real.log_pos (by norm_num))) (fun s hs hm => menu hs hm)
    fun p hp => countsOn_exists hS (by norm_num) (fun y hy => by
      obtain rfl := Finset.mem_singleton.1 hy
      rfl) p hp
  refine ⟨p, V, W, hp, h, fun p' V' W' h' a => ?_⟩
  obtain ⟨e, r1, r2⟩ := steady_value h
  obtain ⟨e', r1', r2'⟩ := steady_value h'
  have hw : W' home = W home := by
    rcases lt_trichotomy (W' home) (W home) with h1 | h1 | h1
    · exact (no_two (h'.lows.pos home home_mem) h1 e' e).elim
    · exact h1
    · exact (no_two (h.lows.pos home home_mem) h1 e e').elim
  cases a
  · rw [r2, r2', hw]
  · rw [r1, r1', hw]

end SafeAgents.OpenHier.EndlessSwing
