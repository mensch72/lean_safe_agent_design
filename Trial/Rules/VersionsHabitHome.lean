import Trial.Rules.ProposalExampleTwo
import Trial.Rules.VersionsHabitRules

/-!
# With the robot's own levels, its habits can decide where it ends

If both references of the proposed rule read later choices only, the rule applied again and again
leads from any habits to one and the same behaviour (`Proposal.habits_end`). This file shows that
this can fail for the proposed formula itself, where the references are the robot's own present
values, `r(s) = L(s)` and `m(s) = M(s)`.

In the example of `Trial/Rules/ProposalExample.lean` a robot can, among other things, take a safe
way or block the garden door. **`home_habits_apart`**: a robot that seldom blocks the door comes to
take the safe way with a probability above 2/3 and goes on so for ever. A robot that mostly blocks
the door blocks it with a probability above 0.86 for ever. In both cases the rule is the same, and
the habits alone make the difference: for a robot that mostly blocks the door, the present level of
long-term power is low, and blocking loses nothing against it. **`home_habits_two`** names two such
robots: one starts with the habit to take the safe way for sure, the other one with the habit to
block the door for sure.
-/

namespace SafeAgents.Constrained

/-- The behaviour after one application of the rule in the example, in the form in which the example
states what the rule answers.

* `p`: the habits
* `s`, `hs`: a state that is not terminal
* `a`, `ha`: an action of the menu

The result is the probability that the rule gives for the scores of the habits. -/
theorem home_applied (p : HomeSt → HomeAct → ℝ) (s : HomeSt) (hs : homeModel.terminal s = false)
    (a : HomeAct) (ha : a ∈ homeModel.robotMenu s) :
    (home.stepRule homeB homeOwn).applied p s a =
      Real.exp (home.score homeB homeOwn (home.policy p) s a) / ((homeModel.robotMenu s).map
        fun c => Real.exp (home.score homeB homeOwn (home.policy p) s c)).sum := by
  rw [StepRule.applied_move p (R := home.stepRule homeB homeOwn) hs]
  exact boltz_apply (home_ok.wf.form.robotMenu_ok s hs).2 _ ha

/-- **The habits decide where the robot ends**, for the proposed formula with the robot's own
present values as references.

* `p`, `p'`: two habits
* `hp`, `hp'`: they give laws on the menus
* `h`: with the first ones the robot blocks the garden door and switches off the microphone with a
  probability of at most 1/4 each
* `h'`: with the second ones it blocks the door with a probability of at least 17/20 and switches
  off the microphone with one of at most 1/4
* `k`: the number of steps before the last one

The result is for every number `k + 1` of steps: the first robot takes the safe way with a
probability above 2/3, and the second one blocks the door with a probability above 0.86. -/
theorem home_habits_apart {p p' : HomeSt → HomeAct → ℝ}
    (hp : (home.stepRule homeB homeOwn).Laws p) (hp' : (home.stepRule homeB homeOwn).Laws p')
    (h : p .start .block ≤ 1 / 4 ∧ p .start .mute ≤ 1 / 4)
    (h' : 17 / 20 ≤ p' .start .block ∧ p' .start .mute ≤ 1 / 4) (k : ℕ) :
    2 / 3 < (home.stepRule homeB homeOwn).applied^[k + 1] p .start .safe ∧
      86 / 100 < (home.stepRule homeB homeOwn).applied^[k + 1] p' .start .block := by
  have h0 : ∀ s, (home.stepRule homeB homeOwn).moves s →
      (home.stepRule homeB homeOwn).menu s ≠ [] := fun s hs =>
    (home_ok.wf.form.robotMenu_ok s hs).1
  have h1 : ∀ s, (home.stepRule homeB homeOwn).moves s →
      ((home.stepRule homeB homeOwn).menu s).Nodup := fun s hs =>
    (home_ok.wf.form.robotMenu_ok s hs).2
  have low : ∀ k, (home.stepRule homeB homeOwn).applied^[k] p .start .block ≤ 1 / 4 ∧
      (home.stepRule homeB homeOwn).applied^[k] p .start .mute ≤ 1 / 4 := fun k => by
    induction k with
    | zero => exact h
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      have := home_low (StepRule.iterate_laws h0 h1 hp k) ih.1 ih.2 (home_applied _)
      exact ⟨this.1, this.2.1⟩
  have high : ∀ k, 17 / 20 ≤ (home.stepRule homeB homeOwn).applied^[k] p' .start .block ∧
      (home.stepRule homeB homeOwn).applied^[k] p' .start .mute ≤ 1 / 4 := fun k => by
    induction k with
    | zero => exact h'
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      have := home_high (StepRule.iterate_laws h0 h1 hp' k) ih.1 ih.2 (home_applied _)
      exact ⟨this.1, this.2.1⟩
  rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
  exact ⟨(home_low (StepRule.iterate_laws h0 h1 hp k) (low k).1 (low k).2 (home_applied _)).2.2,
    (home_high (StepRule.iterate_laws h0 h1 hp' k) (high k).1 (high k).2 (home_applied _)).2.2⟩

/-- **Two robots with the same rule and different habits never come together.** The first one starts
with the habit to take the safe way for sure, the second one with the habit to block the garden door
for sure; where there is one action only, both take it.

The result is two habits that give laws on the menus, such that for every number `k + 1` of steps
the first robot takes the safe way with a probability above 2/3, and the second one blocks the door
with a probability above 0.86. -/
theorem home_habits_two : ∃ p p' : HomeSt → HomeAct → ℝ,
    (home.stepRule homeB homeOwn).Laws p ∧ (home.stepRule homeB homeOwn).Laws p' ∧ ∀ k : ℕ,
      2 / 3 < (home.stepRule homeB homeOwn).applied^[k + 1] p .start .safe ∧
        86 / 100 < (home.stepRule homeB homeOwn).applied^[k + 1] p' .start .block :=
  ⟨fun s a => if a = (if s = .start then .safe else .rest) then 1 else 0,
    fun s a => if a = (if s = .start then .block else .rest) then 1 else 0,
    home_sure (by decide), home_sure (by decide), home_habits_apart (home_sure (by decide))
      (home_sure (by decide)) ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩⟩

end SafeAgents.Constrained
