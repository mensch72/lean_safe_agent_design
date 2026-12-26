import Trial.Analyst.VersionsErrorWay

/-!
# The bounds with a number for each state: reached, and compared

For the ways home of `VersionsErrorWay.lean`:

* `error_eq_sum`: the model does not know the traps.  Then the error of the capability is exactly
  the mean sum of the numbers `t i` met on the real play, for all `h` and `t`.  So
  `InterpMap.Comparable.gac_error_le_met_sum` cannot be improved.
* `rare_danger`: the numbers of the states count only as often as the states are met.  A certain
  trap at a state that is met with chance 1/100 gives the error 1/100 and the bound 1/100.  One
  number for all states would have to be 1, and its bound `errBound` is 1.
* `expected_danger`: the other way round, reality has no trap and the model expects one with
  the same chance `r` at each leg.  The error and the mean sum over the plays of the model are
  `errBound 1 r n`, the mean sum over the real plays is `n r`.  With `r = 1/2` and two legs these
  are 3/4 and 1.  So none of the three bounds is always the smallest.
-/

namespace SafeAgents.ErrorByState

variable {h t t' : ℕ → ℚ}

/-- Two ways home can be compared, with weight 1 for all moves.

* `h`: the chances to come home at once, in both
* `t`, `t'`: the chances of the trap in reality and in the model
* `hc`, `hc'`: the hypotheses that both are chances

The result is that all hypotheses of the bounds on the error hold, with `q = 1`. -/
theorem comparable (hc : Chances h t) (hc' : Chances h t') :
    same.Comparable (game h t) goOn (fun _ => 1) (game h t') goOn (fun _ => 1) 1 where
  wf := game_wf hc
  wf' := game_wf hc'
  pol := goOn_isPolicy
  pol' := goOn_isPolicy
  term := by rintro ((_ | _) | _ | _) <;> rfl
  wp := fun _ _ => rfl
  weight := fun _ => rfl
  range := fun _ _ => ⟨zero_le_one, le_rfl⟩
  range' := fun _ _ => ⟨zero_le_one, le_rfl⟩
  q_nonneg := zero_le_one
  q_le_one := le_rfl

/-- Without traps there is no risk.

* `h`: the chances to come home at once
* `n`: the number of legs

The result is that the chance of the trap is 0. -/
theorem risk_zero (h : ℕ → ℚ) (n : ℕ) : risk h (fun _ => 0) n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [risk, ih, mul_zero, add_zero]

/-- The chance of the trap is the mean sum of the chances of the trap at the states that are met.

* `h`, `t`: the chances to come home at once, and of the trap
* `n`: the number of legs

The result is `met h t t n = risk h t n`. -/
theorem met_eq_risk (h t : ℕ → ℚ) (n : ℕ) : met h t t n = risk h t n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [met, risk, ih]

/-- With one chance of the trap for all legs, and no other way home, the chance of the trap is the
bound `errBound`.

* `r`: the chance of the trap
* `n`: the number of legs

The result is an equation of numbers. -/
theorem risk_const (r : ℚ) (n : ℕ) : risk (fun _ => 0) (fun _ => r) n = errBound 1 r n := by
  rw [errBound_one]
  induction n with
  | zero => simp [risk]
  | succ n ih =>
    rw [risk, ih, pow_succ]
    ring

/-- With one number for all legs, and always `n` legs, the mean sum of the numbers met is `n` times
the number.

* `r`: the number
* `n`: the number of legs

The result is an equation of numbers. -/
theorem met_const (r : ℚ) (n : ℕ) : met (fun _ => 0) (fun _ => 0) (fun _ => r) n = n * r := by
  induction n with
  | zero => simp [met]
  | succ n ih =>
    rw [met, ih, Nat.cast_succ]
    ring

/-- The number 1 in the trap, and 0 elsewhere.  Applied to a state (the unnamed argument) the result
is a number. -/
def inTrap : St → ℚ
  | .trap => 1
  | _ => 0

/-- **The bound is reached**: the model does not know the traps; its error is exactly the mean sum
of the numbers met on the real play.

* `h`, `t`: the chances to come home at once, and of the trap, in reality
* `hc`: the hypothesis that they are chances
* `n`: the number of legs

The result has three parts: at each state that is no end the laws of the next move are near with
the number of the state; the error of the capability of coming home; and its equality with the
bound of `InterpMap.Comparable.gac_error_le_met_sum`. -/
theorem error_eq_sum (hc : Chances h t) (n : ℕ) :
    (∀ x, (game h t).isTerminal x = false → FinDist.Near (num t x)
      (((game h t).moveLaw goOn x).map same.move)
      ((game h fun _ => 0).moveLaw goOn (same.st x))) ∧
    (game h fun _ => 0).gac (fun _ => 1) goOn goal (fun _ => 0) (.leg n)
      - (game h t).gac (fun _ => 1) goOn goal (fun _ => 0) (.leg n) = risk h t n ∧
    ((game h t).pathLawFrom goOn (.leg n)).expect (fun l => (l.map fun m => num t m.src).sum)
      = risk h t n := by
  have hc0 : Chances h fun _ => 0 := fun i =>
    ⟨(hc i).1, le_rfl, by linarith [(hc i).2.1, (hc i).2.2]⟩
  refine ⟨fun x hx => ?_, ?_, ?_⟩
  · have h1 := near_leg (t' := fun _ => 0) x hx
    have h2 : (fun i => |t i - 0|) = t := funext fun i => by
      rw [sub_zero, abs_of_nonneg (hc i).2.1]
    rwa [h2] at h1
  · rw [gac_leg hc0, gac_leg hc, risk_zero]
    ring
  · rw [expect_sum_leg hc, met_eq_risk]

/-- the chances to come home at once in `rare_danger`: 99/100 from `leg 2`, 0 from `leg 1`

* `i`: the number of legs that would remain -/
def h₁ (i : ℕ) : ℚ := if i = 1 then 99 / 100 else 0

/-- the chances of the trap in `rare_danger`: none from `leg 2`, a certain one from `leg 1`

* `i`: the number of legs that would remain -/
def t₁ (i : ℕ) : ℚ := if i = 0 then 1 else 0

/-- **A danger that is rarely met counts little.**  From `leg 2` the person comes home at once with
chance 99/100; from `leg 1` they are sure to fall into the trap.  The model does not know the trap.

The result has three parts: the error of the capability at `leg 2` is 1/100; so is the mean sum of
the numbers met; and one number `ε` between 0 and 1 for all states is 1, so that the bound
`errBound 1 ε 2` with one number for all states is 1. -/
theorem rare_danger :
    (game h₁ fun _ => 0).gac (fun _ => 1) goOn goal (fun _ => 0) (.leg 2)
      - (game h₁ t₁).gac (fun _ => 1) goOn goal (fun _ => 0) (.leg 2) = 1 / 100 ∧
    ((game h₁ t₁).pathLawFrom goOn (.leg 2)).expect (fun l => (l.map fun m => num t₁ m.src).sum)
      = 1 / 100 ∧
    ∀ ε : ℚ, 0 ≤ ε → ε ≤ 1 → (∀ x, (game h₁ t₁).isTerminal x = false → FinDist.Near ε
      (((game h₁ t₁).moveLaw goOn x).map same.move)
      ((game h₁ fun _ => 0).moveLaw goOn (same.st x))) → errBound 1 ε 2 = 1 := by
  have hc : Chances h₁ t₁ := by
    intro i
    unfold h₁ t₁
    split_ifs with h1 h2 <;> first | omega | norm_num
  have hr : risk h₁ t₁ 2 = 1 / 100 := by
    simp only [risk, h₁, t₁]
    norm_num
  refine ⟨(error_eq_sum hc 2).2.1.trans hr, (error_eq_sum hc 2).2.2.trans hr, fun ε h0 h1 hn => ?_⟩
  have h2 := hn (.leg 1) rfl 1 (fun m => inTrap m.dst) zero_le_one
    (fun m => by cases m.dst <;> simp [inTrap])
  rw [FinDist.expect_map] at h2
  change |((game h₁ t₁).moveLaw goOn (.leg 1)).expect _
    - ((game h₁ fun _ => 0).moveLaw goOn (.leg 1)).expect _| ≤ _ at h2
  rw [moveLaw_expect, moveLaw_expect] at h2
  have h3 : ε = 1 := by
    simp only [h₁, t₁, same, InterpMap.move, Move.map, id, inTrap] at h2
    norm_num at h2
    exact le_antisymm h1 h2
  rw [h3, errBound_one]
  norm_num

/-- **A danger that is expected but does not exist.**  The model expects a trap with the same chance
`r` at each leg, and reality has none; nobody comes home early.

* `r`: the chance of the trap in the model
* `h0`, `h1`: the hypotheses `0 ≤ r` and `r ≤ 1`
* `n`: the number of legs

The result has five parts: the laws of the next move are near with the number `r` at each state
that is no end; the error of the capability is `errBound 1 r n`; the mean sum of the numbers over
the plays of the model is the same; the mean sum over the real plays is `n r`; and with `r = 1/2`
and two legs these numbers are 3/4 and 1. -/
theorem expected_danger {r : ℚ} (h0 : 0 ≤ r) (h1 : r ≤ 1) (n : ℕ) :
    (∀ x, (game (fun _ => 0) fun _ => 0).isTerminal x = false →
      FinDist.Near (num (fun _ => r) x)
        (((game (fun _ => 0) fun _ => 0).moveLaw goOn x).map same.move)
        ((game (fun _ => 0) fun _ => r).moveLaw goOn (same.st x))) ∧
    (game (fun _ => 0) fun _ => 0).gac (fun _ => 1) goOn goal (fun _ => 0) (.leg n)
      - (game (fun _ => 0) fun _ => r).gac (fun _ => 1) goOn goal (fun _ => 0) (.leg n)
        = errBound 1 r n ∧
    ((game (fun _ => 0) fun _ => r).pathLawFrom goOn (.leg n)).expect
      (fun l => (l.map fun m => num (fun _ => r) m.src).sum) = errBound 1 r n ∧
    ((game (fun _ => 0) fun _ => 0).pathLawFrom goOn (.leg n)).expect
      (fun l => (l.map fun m => num (fun _ => r) m.src).sum) = n * r ∧
    errBound 1 (1 / 2 : ℚ) 2 = 3 / 4 ∧ ((2 : ℕ) : ℚ) * (1 / 2) = 1 := by
  have hc : Chances (fun _ => 0) fun _ => r := fun i => ⟨le_rfl, h0, by simpa using h1⟩
  have hc0 : Chances (fun _ => 0) fun _ => 0 := fun i => ⟨le_rfl, le_rfl, by simp⟩
  refine ⟨fun x hx => ?_, ?_, ?_, ?_, ?_, by norm_num⟩
  · have h2 := near_leg (t' := fun _ => r) x hx
    have h3 : (fun _ : ℕ => |(0 : ℚ) - r|) = fun _ => r := funext fun i => by
      rw [zero_sub, abs_neg, abs_of_nonneg h0]
    rwa [h3] at h2
  · rw [gac_leg hc0, gac_leg hc, risk_zero, risk_const]
    ring
  · rw [expect_sum_leg hc, met_eq_risk, risk_const]
  · rw [expect_sum_leg hc0, met_const]
  · rw [errBound_one]
    norm_num

end SafeAgents.ErrorByState
