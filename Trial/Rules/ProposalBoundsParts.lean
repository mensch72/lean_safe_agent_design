import Trial.Rules.ProposalBounds
import Trial.Rules.ProposalRefs

/-!
# What each restraint of the proposed rule guarantees (trial)

`Trial/Rules/ProposalBounds.lean` bounds all losses together. This file reads off each part. Let
`C = α·U + log N` be the budget of one choice, and suppose that at every state some action keeps
everything (`Proposal.KeepsAll`).

* `play_goal`: over `k` choices, the expected shortfalls of the principal's present goal sum up to
  at most `k·C/b_G`.
* **`play_power`**: the expected long-term power after `k` choices is at least `L(s) − k·C/b_L`.
* **`play_steer`**: the expected measure of what the overseer cannot prevent is at most
  `M(s) + k·C/b_S` after `k` choices.
* **`play_harm`**: the probability of a specified harm is at most `V(s) + rank(s)·C/b_R`, for both
  readings of the contributions to harm. Here `V(s)` is the least probability of harm that some
  policy reaches.
* **`play_stay`**: if the strength for power is `K/m` where the long-term power is `m` above a
  critical level (ruling 90), the power stays above this level during `k` choices with probability
  at least `(1 − C/K)^k · m(s)/m_max`. This asks for an action that keeps everything only at states
  above the level.
* **`play_cost_of`**: the same without this hypothesis. The robot is compared with any plan that
  picks one action at each state. The expected sum of the weighted losses is at most the one of the
  picked actions, plus `k·C`.
* `each_alone`: each of three restraints alone can always be met: some action does not raise the
  overseer's measure above the least level (`capLeast`), and some action contributes nothing to
  harm, in either reading. That **one** action does all of this at once is a hypothesis on the
  model.

**Status**: every theorem is proved with the standard axioms only; no `sorry`.
-/

namespace SafeAgents.Constrained

open Responsibility (lmin lmin_le exists_lmin_eq)

variable {n : ℕ} {St Ar Ah Γ Θ : Type}

/-- the mean of the negative of a function after `k` steps.

* `S`, `ended`, `step`: the chain (implicit)
* `f`: the function of the state
* `k`, `s`: the number of steps and the present state

The result is the equation. -/
theorem laterOf_neg {S : Type} {ended : S → Bool} {step : S → FinDist ℝ S} (f : S → ℝ) :
    ∀ k s, laterOf ended step (fun s => -f s) k s = -laterOf ended step f k s := by
  intro k
  induction k with
  | zero => exact fun _ => rfl
  | succ k ih =>
    intro s
    cases hs : ended s with
    | true => simp only [laterOf, hs, ite_true]
    | false =>
      simp only [laterOf, hs, Bool.false_eq_true, ite_false]
      rw [show laterOf ended step (fun s => -f s) k = fun s => (-1) * laterOf ended step f k s from
        funext fun s => (ih s).trans (neg_one_mul _).symm, FinDist.expect_const_mul, neg_one_mul]

namespace Proposal

variable {D : Proposal n St Ar Ah Γ Θ} {b : Strengths} {v : Versions St Ar} {p : St → Ar → ℝ}

/-! ### One part of the cost at one choice -/

/-- **One part of the cost**: if a loss `f`, times a strength `K > 0`, is at most the cost of every
action, its mean is at most `C/K`.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`: the data of the rule (implicit)
* `b`: the factors of the rule (implicit)
* `v`: the versions: reference, level and contribution to harm (implicit)
* `p`: a number for every state and action of the robot (implicit)
* `hH`: the setting
* `U`, `N`, `s`, `hs`, `a`, `h`: a state that is not terminal and an action that keeps everything
* `K`, `hK`: the strength
* `f`, `hf`: the loss of each action, with `K·f ≤ cost` on the menu

The result is `E f ≤ (α·U + log N)/K`. -/
theorem Held.part_le (hH : D.Held b v p) {U : ℝ} {N : ℕ} {s : St}
    (hs : D.model.terminal s = false) {a : Ar} (h : D.KeepsAll v (D.policy p) U N s a) {K : ℝ}
    (hK : 0 < K) {f : Ar → ℝ}
    (hf : ∀ c ∈ D.model.robotMenu s, K * f c ≤ D.cost b v (D.policy p) s c) :
    (D.policy p s).expect f ≤ (b.alpha * U + Real.log N) / K := by
  have hπ := hH.isPolicy s
  have hp := hπ.2 (hH.ok.wf.form.robotMenu_ok s hs).1
  have h1 := FinDist.domQB_expect_mono _ hp.1 (fun c => K * f c) (D.cost b v (D.policy p) s)
    fun c hc => hf c (hπ.1 c hc)
  rw [FinDist.expect_const_mul] at h1
  rw [le_div_iff₀ hK, mul_comm]
  exact h1.trans (hH.cost_le hs h)

/-- the four parts of the cost of an action are not negative, and each is at most the cost.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`: the data of the rule (implicit)
* `b`: the factors of the rule (implicit)
* `v`: the versions: reference, level and contribution to harm (implicit)
* `p`: a number for every state and action of the robot (implicit)
* `hH`: the setting
* `s`, `hs`, `a`, `ha`: a state that is not terminal and an action of its menu

The result is the list of the four inequalities. -/
theorem Held.parts (hH : D.Held b v p) {s : St} (hs : D.model.terminal s = false) {a : Ar}
    (ha : a ∈ D.model.robotMenu s) :
    b.aspire * max 0 (D.enough s - D.reach (D.policy p) s a) ≤ D.cost b v (D.policy p) s a ∧
    b.power (v.ref (D.policy p) s) * max 0 (v.ref (D.policy p) s -
      D.after (v.lp.val D.model (D.policy p) D.who) s a) ≤ D.cost b v (D.policy p) s a ∧
    b.steer * max 0 (D.after (v.steer (D.policy p)) s a - v.cap (D.policy p) s) ≤
      D.cost b v (D.policy p) s a ∧
    b.harm * v.harm (D.policy p) s a ≤ D.cost b v (D.policy p) s a := by
  have h1 := mul_nonneg hH.aspire (le_max_left 0 (D.enough s - D.reach (D.policy p) s a))
  have h2 := mul_nonneg (hH.power s) (le_max_left 0 (v.ref (D.policy p) s -
    D.after (v.lp.val D.model (D.policy p) D.who) s a))
  have h3 := mul_nonneg hH.steer (le_max_left 0
    (D.after (v.steer (D.policy p)) s a - v.cap (D.policy p) s))
  have h4 := mul_nonneg hH.harm (hH.nonneg s hs a ha)
  rw [cost]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

/-- the budget of one choice, divided by a strength, is not negative.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`: the data of the rule (implicit)
* `b`: the factors of the rule (implicit)
* `v`: the versions: reference, level and contribution to harm (implicit)
* `p`: a number for every state and action of the robot (implicit)
* `hH`: the setting
* `U`, `hU`, `N`, `hN`: the bounds, with `0 ≤ U` and `1 ≤ N`
* `K`, `hK`: the strength

The result is `0 ≤ (α·U + log N)/K`. -/
theorem Held.budget_nonneg (hH : D.Held b v p) {U : ℝ} (hU : 0 ≤ U) {N : ℕ} (hN : 1 ≤ N) {K : ℝ}
    (hK : 0 < K) : 0 ≤ (b.alpha * U + Real.log N) / K :=
  div_nonneg (add_nonneg (mul_nonneg hH.alpha hU) (Real.log_nonneg (by exact_mod_cast hN))) hK.le

/-! ### The parts over a play -/

/-- **The present goal**: the expected shortfalls of `k` choices sum up to at most `k·C/b_G`.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`: the data of the rule (implicit)
* `b`: the factors of the rule (implicit)
* `v`: the versions: reference, level and contribution to harm (implicit)
* `p`: a number for every state and action of the robot (implicit)
* `hH`: the setting
* `U`, `hU`, `N`, `hN`: the bounds, with `0 ≤ U` and `1 ≤ N`
* `h`: at every state that is not terminal some action keeps everything
* `hK`: the strength for the present goal is positive
* `k`, `s`: the number of choices and the start state

The result is the inequality, with `C = α·U + log N`. -/
theorem Held.play_goal (hH : D.Held b v p) {U : ℝ} (hU : 0 ≤ U) {N : ℕ} (hN : 1 ≤ N)
    (h : ∀ s, D.model.terminal s = false → ∃ a, D.KeepsAll v (D.policy p) U N s a)
    (hK : 0 < b.aspire) (k : ℕ) (s : St) :
    sumOf D.model.terminal (D.model.stepLaw (D.policy p) D.model.joint) (fun s =>
      (D.policy p s).expect fun a => max 0 (D.enough s - D.reach (D.policy p) s a)) k s ≤
        k * ((b.alpha * U + Real.log N) / b.aspire) :=
  sumOf_le (fun _ hs => hH.step_isProb hs) (hH.budget_nonneg hU hN hK) (fun s hs => by
    obtain ⟨a, ha⟩ := h s hs
    exact hH.part_le hs ha hK fun c hc => (hH.parts hs hc).1) k s

/-- **Long-term power**: after `k` choices it is on average at least `L(s) − k·C/b_L`.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`: the data of the rule (implicit)
* `b`: the factors of the rule (implicit)
* `v`: the versions: reference, level and contribution to harm (implicit)
* `p`: a number for every state and action of the robot (implicit)
* `hH`, `U`, `hU`, `N`, `hN`, `h`: as in `Held.play_goal`
* `K`, `hK`, `hb`: a positive number that is at most the strength for power at every reference
* `hr`: the reference is at least the present long-term power
* `k`, `s`: the number of choices and the start state

The result is the inequality, with `C = α·U + log N`. -/
theorem Held.play_power (hH : D.Held b v p) {U : ℝ} (hU : 0 ≤ U) {N : ℕ} (hN : 1 ≤ N)
    (h : ∀ s, D.model.terminal s = false → ∃ a, D.KeepsAll v (D.policy p) U N s a) {K : ℝ}
    (hK : 0 < K) (hb : ∀ s, K ≤ b.power (v.ref (D.policy p) s))
    (hr : ∀ s, v.lp.val D.model (D.policy p) D.who s ≤ v.ref (D.policy p) s) (k : ℕ) (s : St) :
    v.lp.val D.model (D.policy p) D.who s - k * ((b.alpha * U + Real.log N) / K) ≤
      laterOf D.model.terminal (D.model.stepLaw (D.policy p) D.model.joint)
        (v.lp.val D.model (D.policy p) D.who) k s := by
  have hp : ∀ s, D.model.terminal s = false →
    (D.model.stepLaw (D.policy p) D.model.joint s).IsProb := fun _ hs => hH.step_isProb hs
  have h1 := laterOf_ge hp (f := v.lp.val D.model (D.policy p) D.who)
    (g := fun _ => (b.alpha * U + Real.log N) / K) (fun s hs => by
      obtain ⟨a, ha⟩ := h s hs
      have hq := (hH.isPolicy s).2 (hH.ok.wf.form.robotMenu_ok s hs).1
      have h2 := hH.part_le hs ha hK (f := fun c => (-1) *
        D.after (v.lp.val D.model (D.policy p) D.who) s c + v.ref (D.policy p) s) fun c hc => by
          refine le_trans ?_ (hH.parts hs hc).2.1
          refine le_trans (mul_le_mul_of_nonneg_left (le_trans (le_of_eq (by ring))
            (le_max_right 0 _)) hK.le) (mul_le_mul_of_nonneg_right (hb s) (le_max_left 0 _))
      rw [expect_add_const hq, FinDist.expect_const_mul] at h2
      rw [step_expect]
      linarith [hr s]) k s
  linarith [sumOf_le hp (hH.budget_nonneg hU hN hK) (fun _ _ => le_rfl) k s]

/-- **What the overseer cannot prevent**: after `k` choices its measure is on average at most
`M(s) + k·C/b_S`.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`: the data of the rule (implicit)
* `b`: the factors of the rule (implicit)
* `v`: the versions: reference, level and contribution to harm (implicit)
* `p`: a number for every state and action of the robot (implicit)
* `hH`, `U`, `hU`, `N`, `hN`, `h`: as in `Held.play_goal`
* `hK`: the strength for the overseer's means is positive
* `hc`: the level is at most the present value of the measure
* `k`, `s`: the number of choices and the start state

The result is the inequality, with `C = α·U + log N`. -/
theorem Held.play_steer (hH : D.Held b v p) {U : ℝ} (hU : 0 ≤ U) {N : ℕ} (hN : 1 ≤ N)
    (h : ∀ s, D.model.terminal s = false → ∃ a, D.KeepsAll v (D.policy p) U N s a)
    (hK : 0 < b.steer) (hc : ∀ s, v.cap (D.policy p) s ≤ v.steer (D.policy p) s) (k : ℕ)
    (s : St) : laterOf D.model.terminal (D.model.stepLaw (D.policy p) D.model.joint)
      (v.steer (D.policy p)) k s ≤
        v.steer (D.policy p) s + k * ((b.alpha * U + Real.log N) / b.steer) := by
  have hp : ∀ s, D.model.terminal s = false →
    (D.model.stepLaw (D.policy p) D.model.joint s).IsProb := fun _ hs => hH.step_isProb hs
  have h1 := laterOf_ge hp (f := fun s => -v.steer (D.policy p) s)
    (g := fun _ => (b.alpha * U + Real.log N) / b.steer) (fun s hs => by
      obtain ⟨a, ha⟩ := h s hs
      have hq := (hH.isPolicy s).2 (hH.ok.wf.form.robotMenu_ok s hs).1
      have h2 := hH.part_le hs ha hK (f := fun c => D.after (v.steer (D.policy p)) s c +
        (-v.cap (D.policy p) s)) fun c hc' => by
          refine le_trans (mul_le_mul_of_nonneg_left ?_ hK.le) (hH.parts hs hc').2.2.1
          exact le_trans (le_of_eq (sub_eq_add_neg _ _).symm) (le_max_right 0 _)
      rw [expect_add_const hq] at h2
      have e : (D.model.stepLaw (D.policy p) D.model.joint s).expect
          (fun s => -v.steer (D.policy p) s) =
            -(D.policy p s).expect (D.after (v.steer (D.policy p)) s) := by
        rw [← step_expect, ← neg_one_mul, ← FinDist.expect_const_mul]
        exact congrArg _ (funext fun _ => (neg_one_mul _).symm)
      rw [e]
      linarith [hc s]) k s
  rw [laterOf_neg] at h1
  linarith [sumOf_le hp (hH.budget_nonneg hU hN hK) (fun _ _ => le_rfl) k s]

/-- **The probability of a specified harm** is at most `V(s) + rank(s)·C/b_R`, for both readings of
the contributions to harm.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`: the data of the rule (implicit)
* `b`: the factors of the rule (implicit)
* `v`: the versions: reference, level and contribution to harm (implicit)
* `p`: a number for every state and action of the robot (implicit)
* `hH`, `U`, `hU`, `N`, `hN`, `h`: as in `Held.play_goal`
* `hK`: the strength for harm is positive
* `hv`: the reading of the contributions to harm
* `s`: the start state; every play from it has at most `rank(s)` choices

The result is the inequality, with `C = α·U + log N`, and `V(s)` the least probability of harm that
some policy reaches (`leastHarm_le`, `leastHarm_reached`). -/
theorem Held.play_harm (hH : D.Held b v p) {U : ℝ} (hU : 0 ≤ U) {N : ℕ} (hN : 1 ≤ N)
    (h : ∀ s, D.model.terminal s = false → ∃ a, D.KeepsAll v (D.policy p) U N s a)
    (hK : 0 < b.harm) (hv : v.harm = D.harmLeast ∨ v.harm = D.harmGiven) (s : St) :
    D.harmChance (D.policy p) s ≤
      D.leastHarm s + D.model.rank s * ((b.alpha * U + Real.log N) / b.harm) := by
  have one : ∀ s, D.model.terminal s = false →
      (D.policy p s).expect (v.harm (D.policy p) s) ≤ (b.alpha * U + Real.log N) / b.harm :=
    fun s hs => by
      obtain ⟨a, ha⟩ := h s hs
      exact hH.part_le hs ha hK fun c hc => (hH.parts hs hc).2.2.2
  rcases hv with hv | hv
  · rw [harmChance_eq_sum hH.ok hH.isPolicy le_rfl]
    exact add_le_add le_rfl (sumOf_le (fun _ hs => hH.step_isProb hs) (hH.budget_nonneg hU hN hK)
      (fun s hs => hv ▸ one s hs) _ s)
  · exact harm_le_of_given hH.ok hH.isPolicy (hH.budget_nonneg hU hN hK)
      (fun s hs => hv ▸ one s hs) s

/-- **Long-term power stays above a critical level.** Let `m(s) = L(s) − c` be the margin above the
critical level `c`, and let the strength for power be at least `K/m` where the margin is positive.
If at every such state some action keeps everything, the margin is positive now and after each of
the next `k` choices with probability at least `(1 − C/K)^k · m(s)/M`.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`: the data of the rule (implicit)
* `b`: the factors of the rule (implicit)
* `v`: the versions: reference, level and contribution to harm (implicit)
* `p`: a number for every state and action of the robot (implicit)
* `hH`, `U`, `hU`, `N`, `hN`: as in `Held.play_goal`
* `c`: the critical level
* `h`: at every state with a positive margin that is not terminal, some action keeps everything
* `K`, `hK`, `hC`: a number with `0 < K` and `α·U + log N ≤ K`
* `hb`: where the margin is positive, the strength for power is at least `K/m`
* `hr`: the reference is at least the present long-term power
* `M`, `hM`: a bound of the margin
* `k`, `s`: the number of choices and the start state

The result is `(1 − C/K)^k · m(s) ≤ M · P(the margin stays positive)`, with `C = α·U + log N`. -/
theorem Held.play_stay (hH : D.Held b v p) {U : ℝ} (hU : 0 ≤ U) {N : ℕ} (hN : 1 ≤ N) {c : ℝ}
    (h : ∀ s, D.model.terminal s = false → 0 < v.lp.val D.model (D.policy p) D.who s - c →
      ∃ a, D.KeepsAll v (D.policy p) U N s a) {K : ℝ} (hK : 0 < K)
    (hC : b.alpha * U + Real.log N ≤ K)
    (hb : ∀ s, 0 < v.lp.val D.model (D.policy p) D.who s - c →
      K / (v.lp.val D.model (D.policy p) D.who s - c) ≤ b.power (v.ref (D.policy p) s))
    (hr : ∀ s, v.lp.val D.model (D.policy p) D.who s ≤ v.ref (D.policy p) s) {M : ℝ}
    (hM : ∀ s, v.lp.val D.model (D.policy p) D.who s - c ≤ M) (k : ℕ) (s : St) :
    (1 - (b.alpha * U + Real.log N) / K) ^ k * (v.lp.val D.model (D.policy p) D.who s - c) ≤
      M * staysOf D.model.terminal (D.model.stepLaw (D.policy p) D.model.joint)
        (fun s => v.lp.val D.model (D.policy p) D.who s - c) k s := by
  have h1 := staysOf_ge (fun _ hs => hH.step_isProb hs)
    (m := fun s => v.lp.val D.model (D.policy p) D.who s - c) (e := 0) le_rfl
    (hH.budget_nonneg hU hN hK) ((div_le_one hK).2 hC) hM (fun s hs hm => by
      obtain ⟨a, ha⟩ := h s hs hm
      have hq := (hH.isPolicy s).2 (hH.ok.wf.form.robotMenu_ok s hs).1
      have h2 := hH.part_le hs ha (div_pos hK hm) (f := fun a => (-1) *
        D.after (v.lp.val D.model (D.policy p) D.who) s a + v.ref (D.policy p) s) fun a ha' => by
          refine le_trans ?_ (hH.parts hs ha').2.1
          refine le_trans (mul_le_mul_of_nonneg_left (le_trans (le_of_eq (by ring))
            (le_max_right 0 _)) (div_pos hK hm).le)
              (mul_le_mul_of_nonneg_right (hb s hm) (le_max_left 0 _))
      rw [expect_add_const hq, FinDist.expect_const_mul, div_div_eq_mul_div] at h2
      have e : (D.model.stepLaw (D.policy p) D.model.joint s).expect
          (fun s => v.lp.val D.model (D.policy p) D.who s - c) =
            (D.policy p s).expect (D.after (v.lp.val D.model (D.policy p) D.who) s) + -c := by
        rw [← step_expect, ← expect_add_const (hH.step_isProb hs)]
        exact congrArg _ (funext fun _ => sub_eq_add_neg _ _)
      rw [e, add_zero, div_mul_eq_mul_div]
      linarith [hr s]) k s
  simpa only [add_zero, sub_zero] using h1

/-! ### If something is lost whatever the robot does -/

/-- **A whole play without the hypothesis that some action keeps everything.** Compare the robot
with any plan `a` that picks an action at each state. Then the robot's expected sum of costs is at
most the expected sum of the costs of the picked actions at the states that the robot visits, plus
`k (α·U + log N)`.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`: the data of the rule (implicit)
* `b`: the factors of the rule (implicit)
* `v`: the versions: reference, level and contribution to harm (implicit)
* `p`: a number for every state and action of the robot (implicit)
* `hH`: the setting
* `a`, `ha`: the picked action of each state, on its menu
* `U`, `hU0`, `hU`: a number `U ≥ 0`; no other action gives more than `U` units of assistance more
  than the picked one
* `N`, `hN1`, `hN`: a bound of the number of actions, `1 ≤ N`
* `k`, `s`: the number of choices and the start state

The result is the inequality. If the picked actions cost nothing, it is `Held.play_cost`. -/
theorem Held.play_cost_of (hH : D.Held b v p) (a : St → Ar)
    (ha : ∀ s, D.model.terminal s = false → a s ∈ D.model.robotMenu s) {U : ℝ} (hU0 : 0 ≤ U)
    (hU : ∀ s, D.model.terminal s = false → ∀ c ∈ D.model.robotMenu s,
      D.assist (D.policy p) s c - D.assist (D.policy p) s (a s) ≤ U) {N : ℕ} (hN1 : 1 ≤ N)
    (hN : ∀ s, D.model.terminal s = false → (D.model.robotMenu s).length ≤ N) (k : ℕ) (s : St) :
    sumOf D.model.terminal (D.model.stepLaw (D.policy p) D.model.joint)
      (fun s => (D.policy p s).expect (D.cost b v (D.policy p) s)) k s ≤
        sumOf D.model.terminal (D.model.stepLaw (D.policy p) D.model.joint)
          (fun s => D.cost b v (D.policy p) s (a s)) k s + k * (b.alpha * U + Real.log N) := by
  refine (sumOf_mono (fun _ hs => hH.step_isProb hs) (fun s hs =>
    hH.cost_le_of hs (ha s hs) (hU s hs) (hN s hs)) k s).trans ?_
  rw [sumOf_add]
  exact add_le_add le_rfl (sumOf_le (fun _ hs => hH.step_isProb hs)
    (add_nonneg (mul_nonneg hH.alpha hU0) (Real.log_nonneg (by exact_mod_cast hN1)))
    (fun _ _ => le_rfl) k s)

/-! ### Each restraint alone -/

/-- **Each of three restraints alone can always be met**: at every state that is not terminal,

* some action keeps the overseer's measure at its least level (`capLeast`),
* some action contributes nothing to harm in the first reading, and
* some action contributes nothing to harm in the second reading.

The arguments:

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`: the data of the rule (implicit)
* `hD`: the data obey their laws
* `M`: the overseer's measure
* `π`: the robot's policy
* `s`, `hs`: a state that is not terminal

The result is the three facts. That one action does all of it at once is not claimed. -/
theorem each_alone (hD : D.Ok) (M : (St → FinDist ℝ Ar) → St → ℝ) (π : St → FinDist ℝ Ar) {s : St}
    (hs : D.model.terminal s = false) :
    (∃ a ∈ D.model.robotMenu s, D.after (M π) s a ≤ D.capLeast M π s) ∧
      (∃ a ∈ D.model.robotMenu s, D.harmLeast π s a ≤ 0) ∧
      ∃ a ∈ D.model.robotMenu s, D.harmGiven π s a ≤ 0 := by
  have hl := (hD.wf.form.robotMenu_ok s hs).1
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨a, ha, e⟩ := exists_lmin_eq (D.after (M π) s) hl
    exact ⟨a, ha, e.ge⟩
  · obtain ⟨a, ha, e⟩ := exists_lmin_eq (D.after D.leastHarm s) hl
    refine ⟨a, ha, ?_⟩
    rw [harmLeast, leastHarm_step hD hs, e, sub_self]
  · obtain ⟨a, ha, e⟩ := exists_lmin_eq (D.after (D.harmChance π) s) hl
    refine ⟨a, ha, ?_⟩
    rw [harmGiven, e, sub_self]

end Proposal

end SafeAgents.Constrained
