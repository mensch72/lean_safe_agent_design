import Trial.Rules.ProposalHarm
import Trial.Rules.SeveralGuarantee

/-!
# What the proposed rule guarantees: one budget for a whole play (trial)

`Trial/Rules/Proposal.lean` defines the proposed rule. This file says what a robot that follows it
loses over `k` choices. The abstract version is `Trial/Rules/SeveralPlay.lean`; here every quantity
has its actual meaning in the model.

Suppose that at every state some action **keeps everything** (`KeepsAll`): the present goal of the
principal is met well enough, the expected long-term power does not fall below its reference, the
expected measure of what the overseer cannot prevent does not grow above its level, the action
contributes nothing to harm, and no other action gives more than `U` units of assistance more. Let
`N` be the greatest number of actions at a state, and `C = α·U + log N`.

* `cost_le`: at one choice, the expected weighted sum of all losses is at most `C`.
* `play_cost`: over `k` choices it is at most `k·C`.
* `cost_le_of` needs no action that keeps everything: the expected cost is at most the cost of any
  fixed action plus `C`. `play_cost_of` in the next file says this for a whole play.
* **`play_all`**: one inequality for the whole play. Let `r(s) ≥ L(s)` and `m(s) ≤ M(s)`, let `b_L`
  be one number, let the contribution to harm be the first reading, and let every play end after at
  most `k` choices. Then the weighted shortfalls of the present goal, the fall of long-term power,
  the rise of what the overseer cannot prevent, and the avoidable part of the probability of harm
  are, together, at most `k·C`.

What each part alone satisfies is in `Trial/Rules/ProposalBoundsParts.lean`.

**Where this is weak.** The bound grows with the number `k` of choices. It is small only if the
strengths are large against `C`. It asks for one action that keeps everything at once;
`Trial/Rules/ProposalExampleKept.lean` has an example with such actions and one without. And all
expected values are those of the robot's model: if the model or the belief is wrong, they say
nothing on what will happen.

**Status**: every theorem is proved with the standard axioms only; no `sorry`. Definitions for
review: `Proposal.cost`, `Proposal.KeepsAll`, `Proposal.Held`.
-/

namespace SafeAgents.Constrained

/-! ### Sums over a play -/

section

variable {S : Type} {ended : S → Bool} {step : S → FinDist ℝ S}

/-- **The mean after `k` steps is the present value plus the expected sum of the mean changes.**

* `S`: the states (implicit)
* `ended`, `step`: the chain (implicit)
* `f`: the function of the state
* `k`, `s`: the number of steps and the present state

The result is the equation. -/
theorem laterOf_eq_sum (f : S → ℝ) : ∀ k s, laterOf ended step f k s =
    f s + sumOf ended step (fun s => (step s).expect f - f s) k s := by
  intro k
  induction k with
  | zero => exact fun s => (add_zero _).symm
  | succ k ih =>
    intro s
    cases hs : ended s with
    | true => simp only [laterOf, sumOf, hs, ite_true, add_zero]
    | false =>
      simp only [laterOf, sumOf, hs, Bool.false_eq_true, ite_false]
      rw [show laterOf ended step f k = fun s => f s +
        sumOf ended step (fun s => (step s).expect f - f s) k s from funext ih,
        FinDist.expect_add_fun]
      ring

/-- the expected sum of a sum.

* `S`: the states (implicit)
* `ended`, `step`: the chain (implicit)
* `f`, `g`: two numbers per step
* `k`, `s`: the number of steps and the present state

The result is the equation. -/
theorem sumOf_add (f g : S → ℝ) : ∀ k s, sumOf ended step (fun s => f s + g s) k s =
    sumOf ended step f k s + sumOf ended step g k s := by
  intro k
  induction k with
  | zero => exact fun s => (add_zero _).symm
  | succ k ih =>
    intro s
    cases hs : ended s with
    | true => simp only [sumOf, hs, ite_true, add_zero]
    | false =>
      simp only [sumOf, hs, Bool.false_eq_true, ite_false]
      rw [show sumOf ended step (fun s => f s + g s) k = fun s => sumOf ended step f k s +
        sumOf ended step g k s from funext ih, FinDist.expect_add_fun]
      ring

end

variable {n : ℕ} {St Ar Ah Γ Θ : Type}

namespace Proposal

/-! ### What an action costs, and actions that keep everything -/

/-- **What an action costs**: the four restraints of the rule, each loss times its strength.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`: the data
* `b`: how strongly each part counts
* `v`: the versions of the quantities
* `π`: the robot's policy
* `s`: the state
* `a`: the action

The result is `b_G (y − G)⁺ + b_L (r − E L)⁺ + b_S (E M − m)⁺ + b_R ρ`, a real number. -/
noncomputable def cost (D : Proposal n St Ar Ah Γ Θ) (b : Strengths) (v : Versions St Ar)
    (π : St → FinDist ℝ Ar) (s : St) (a : Ar) : ℝ :=
  b.aspire * max 0 (D.enough s - D.reach π s a)
    + b.power (v.ref π s) * max 0 (v.ref π s - D.after (v.lp.val D.model π D.who) s a)
    + b.steer * max 0 (D.after (v.steer π) s a - v.cap π s)
    + b.harm * v.harm π s a

/-- **An action that keeps everything** at a state.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`: the data
* `v`: the versions of the quantities
* `π`: the robot's policy
* `U`: a bound of the assistance that the action forgoes
* `N`: a bound of the number of actions
* `s`: the state
* `a`: the action

The result is a proposition. -/
structure KeepsAll (D : Proposal n St Ar Ah Γ Θ) (v : Versions St Ar) (π : St → FinDist ℝ Ar)
    (U : ℝ) (N : ℕ) (s : St) (a : Ar) : Prop where
  /-- the action is on the menu -/
  mem : a ∈ D.model.robotMenu s
  /-- the present goal of the principal is met well enough -/
  goal : D.enough s ≤ D.reach π s a
  /-- the expected long-term power is at least its reference -/
  power : v.ref π s ≤ D.after (v.lp.val D.model π D.who) s a
  /-- what the overseer cannot prevent is expected to be at most its level -/
  steer : D.after (v.steer π) s a ≤ v.cap π s
  /-- the action contributes nothing to harm -/
  harm : v.harm π s a ≤ 0
  /-- no other action gives more than `U` units of assistance more

  * `c`: another action of the menu -/
  assist : ∀ c ∈ D.model.robotMenu s, D.assist π s c - D.assist π s a ≤ U
  /-- there are at most `N` actions -/
  card : (D.model.robotMenu s).length ≤ N

/-- **The setting of the bounds**: the behaviour follows the rule, and no strength and no
contribution to harm is negative.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`: the data
* `b`: how strongly each part counts
* `v`: the versions of the quantities
* `p`: the behaviour

The result is a proposition. -/
structure Held (D : Proposal n St Ar Ah Γ Θ) (b : Strengths) (v : Versions St Ar)
    (p : St → Ar → ℝ) : Prop where
  /-- the data obey their laws -/
  ok : D.Ok
  /-- the behaviour follows the proposed rule -/
  obeys : D.Obeys b v p
  /-- more assistance is not avoided -/
  alpha : 0 ≤ b.alpha
  /-- the strength for the present goal is not negative -/
  aspire : 0 ≤ b.aspire
  /-- the strength for long-term power is not negative at the references that occur

  * `s`: the state -/
  power : ∀ s, 0 ≤ b.power (v.ref (D.policy p) s)
  /-- the strength for the overseer's means is not negative -/
  steer : 0 ≤ b.steer
  /-- the strength for harm is not negative -/
  harm : 0 ≤ b.harm
  /-- no contribution to harm is negative

  * `s`, `a`: a state that is not terminal and an action of its menu -/
  nonneg : ∀ s, D.model.terminal s = false → ∀ a ∈ D.model.robotMenu s,
    0 ≤ v.harm (D.policy p) s a

variable {D : Proposal n St Ar Ah Γ Θ} {b : Strengths} {v : Versions St Ar} {p : St → Ar → ℝ}

/-- the score is the weighted assistance value less the cost.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`, `b`, `v`: the data, the strengths and the versions (implicit)
* `π`, `s`, `a`: the policy, the state and the action

The result is the equation. -/
theorem score_eq (π : St → FinDist ℝ Ar) (s : St) (a : Ar) :
    D.score b v π s a = b.alpha * D.assist π s a - D.cost b v π s a := by
  rw [score, cost]
  ring

/-- a behaviour that follows the rule gives a policy of the robot.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`: the data (implicit)
* `b`: how strongly each part counts (implicit)
* `v`: the versions of the quantities (implicit)
* `p`: the behaviour (implicit)
* `hH`: the setting

The result is `IsPolicy`. -/
theorem Held.isPolicy (hH : D.Held b v p) : IsPolicy D.model.robotMenu (D.policy p) :=
  policy_isPolicy hH.ok fun s hs => (hH.obeys s hs).1

/-- the law of the next state is a probability.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`: the data (implicit)
* `b`: how strongly each part counts (implicit)
* `v`: the versions of the quantities (implicit)
* `p`: the behaviour (implicit)
* `hH`: the setting
* `s`, `hs`: a state that is not terminal

The result is `IsProb`. -/
theorem Held.step_isProb (hH : D.Held b v p) {s : St} (hs : D.model.terminal s = false) :
    (D.model.stepLaw (D.policy p) D.model.joint s).IsProb :=
  RoundModel.stepLaw_isProb hH.ok.wf hH.isPolicy hH.ok.wf.joint_joint hs

/-- the mean of a function of the next state is the mean over the actions.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`: the data (implicit)
* `π`: the robot's policy
* `f`: the function of the state
* `s`: the present state

The result is the equation. -/
theorem step_expect (π : St → FinDist ℝ Ar) (f : St → ℝ) (s : St) :
    (D.model.stepLaw π D.model.joint s).expect f = (π s).expect (D.after f s) := by
  show ((π s).bind fun a => nextLaw D.model D.model.joint s a).expect f = _
  rw [FinDist.expect_bind]
  rfl

/-! ### One choice -/

/-- **The regret of the rule**: on average the score of the action that is taken is at most `log N`
below the score of any fixed action.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`: the data (implicit)
* `b`: how strongly each part counts (implicit)
* `v`: the versions of the quantities (implicit)
* `p`: the behaviour (implicit)
* `hH`: the setting
* `s`, `hs`: a state that is not terminal
* `a`, `ha`: an action of the menu

The result is `E_c [score(a) − score(c)] ≤ log N`, with `N` the number of actions. -/
theorem Held.regret (hH : D.Held b v p) {s : St} (hs : D.model.terminal s = false) {a : Ar}
    (ha : a ∈ D.model.robotMenu s) : ((D.policy p s).expect fun c =>
      D.score b v (D.policy p) s a - D.score b v (D.policy p) s c) ≤
        Real.log (D.model.robotMenu s).length := by
  have hn := (hH.ok.wf.form.robotMenu_ok s hs).2
  refine le_trans (le_of_eq ?_) (luce_regret (fun y : ℝ => y) hn (D.score b v (D.policy p) s) ha)
  have e : D.policy p s = FinDist.ofFn (D.model.robotMenu s) (p s) := by
    rw [policy, hs]
    exact ite_eq_right Bool.false_ne_true
  rw [e]
  simp only [FinDist.ofFn, FinDist.expect, List.map_map, Function.comp_def, smul_eq_mul, meanOn]
  refine congrArg List.sum (List.map_congr_left fun c hc => ?_)
  rw [(hH.obeys s hs).2 c hc, actProb_luceRule _ hn _ hc]

/-- **One choice**: the expected cost is at most the cost of any action `a` of the menu, plus
`α·U + log N`. No action needs to keep everything: the bound also holds if every action costs
something.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`: the data (implicit)
* `b`: how strongly each part counts (implicit)
* `v`: the versions of the quantities (implicit)
* `p`: the behaviour (implicit)
* `hH`: the setting
* `s`, `hs`: a state that is not terminal
* `a`, `ha`: an action of the menu
* `U`, `hU`: no other action gives more than `U` units of assistance more than `a`
* `N`, `hN`: a bound of the number of actions

The result is the inequality. -/
theorem Held.cost_le_of (hH : D.Held b v p) {s : St} (hs : D.model.terminal s = false) {a : Ar}
    (ha : a ∈ D.model.robotMenu s) {U : ℝ}
    (hU : ∀ c ∈ D.model.robotMenu s, D.assist (D.policy p) s c - D.assist (D.policy p) s a ≤ U)
    {N : ℕ} (hN : (D.model.robotMenu s).length ≤ N) :
    (D.policy p s).expect (D.cost b v (D.policy p) s) ≤
      D.cost b v (D.policy p) s a + (b.alpha * U + Real.log N) := by
  have hπ := hH.isPolicy s
  have hp := hπ.2 (hH.ok.wf.form.robotMenu_ok s hs).1
  have h1 := FinDist.domQB_expect_mono _ hp.1 (D.cost b v (D.policy p) s) (fun c =>
    (D.score b v (D.policy p) s a - D.score b v (D.policy p) s c) +
      (D.cost b v (D.policy p) s a + b.alpha * U)) fun c hc => by
      have h2 := mul_le_mul_of_nonneg_left (hU c (hπ.1 c hc)) hH.alpha
      rw [score_eq, score_eq]
      linarith
  rw [expect_add_const hp] at h1
  have h3 : Real.log (D.model.robotMenu s).length ≤ Real.log N :=
    Real.log_le_log (by exact_mod_cast List.length_pos_of_mem ha) (by exact_mod_cast hN)
  linarith [hH.regret hs ha]

/-- an action that keeps everything costs nothing.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`: the data (implicit)
* `b`: how strongly each part counts (implicit)
* `v`: the versions of the quantities (implicit)
* `p`: the behaviour (implicit)
* `hH`: the setting
* `U`, `N`, `s`, `a`, `h`: a state and an action that keeps everything there

The result is `cost ≤ 0`. -/
theorem Held.cost_kept (hH : D.Held b v p) {U : ℝ} {N : ℕ} {s : St} {a : Ar}
    (h : D.KeepsAll v (D.policy p) U N s a) : D.cost b v (D.policy p) s a ≤ 0 := by
  rw [cost, max_eq_left (sub_nonpos.2 h.goal), max_eq_left (sub_nonpos.2 h.power),
    max_eq_left (sub_nonpos.2 h.steer), mul_zero, mul_zero, mul_zero, zero_add, zero_add, zero_add]
  exact mul_nonpos_of_nonneg_of_nonpos hH.harm h.harm

/-- **One choice**: if some action keeps everything, the expected cost is at most `α·U + log N`.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`: the data (implicit)
* `b`: how strongly each part counts (implicit)
* `v`: the versions of the quantities (implicit)
* `p`: the behaviour (implicit)
* `hH`: the setting
* `U`, `N`, `s`, `hs`, `a`, `h`: a state that is not terminal and an action that keeps everything

The result is the inequality. -/
theorem Held.cost_le (hH : D.Held b v p) {U : ℝ} {N : ℕ} {s : St}
    (hs : D.model.terminal s = false) {a : Ar} (h : D.KeepsAll v (D.policy p) U N s a) :
    (D.policy p s).expect (D.cost b v (D.policy p) s) ≤ b.alpha * U + Real.log N :=
  (hH.cost_le_of hs h.mem h.assist h.card).trans (add_le_of_nonpos_left (hH.cost_kept h))

/-! ### The whole play -/

/-- **One budget for the whole play**: if at every state some action keeps everything, the expected
sum of the costs of `k` choices is at most `k (α·U + log N)`.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`: the data (implicit)
* `b`: how strongly each part counts (implicit)
* `v`: the versions of the quantities (implicit)
* `p`: the behaviour (implicit)
* `hH`: the setting
* `U`, `hU`, `N`, `hN`: the bounds, with `0 ≤ U` and `1 ≤ N`
* `h`: at every state that is not terminal some action keeps everything
* `k`, `s`: the number of choices and the start state

The result is the inequality. -/
theorem Held.play_cost (hH : D.Held b v p) {U : ℝ} (hU : 0 ≤ U) {N : ℕ} (hN : 1 ≤ N)
    (h : ∀ s, D.model.terminal s = false → ∃ a, D.KeepsAll v (D.policy p) U N s a) (k : ℕ)
    (s : St) : sumOf D.model.terminal (D.model.stepLaw (D.policy p) D.model.joint)
      (fun s => (D.policy p s).expect (D.cost b v (D.policy p) s)) k s ≤
        k * (b.alpha * U + Real.log N) :=
  sumOf_le (fun _ hs => hH.step_isProb hs)
    (add_nonneg (mul_nonneg hH.alpha hU) (Real.log_nonneg (by exact_mod_cast hN)))
    (fun s hs => by
      obtain ⟨a, ha⟩ := h s hs
      exact hH.cost_le hs ha) k s

/-- **Everything at once.** Suppose that the reference of long-term power is at least the present
value, that the level of the overseer's measure is at most the present value, that the strength for
power is the same at every reference, and that contributions to harm are read in the first way. If
at every state some action keeps everything, then all weighted losses of a whole play come out of
one budget.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`: the data (implicit)
* `b`: how strongly each part counts (implicit)
* `v`: the versions of the quantities (implicit)
* `p`: the behaviour (implicit)
* `hH`, `U`, `hU`, `N`, `hN`, `h`: as in `Held.play_cost`
* `β`, `hβ`: the strength for long-term power
* `hr`: the reference is at least the present long-term power
* `hc`: the level is at most the present value of the overseer's measure
* `hv`: the reading of the contributions to harm
* `k`, `s`, `hk`: a number of choices after which every play from `s` has ended

The result: `b_G·E Σ(y − G)⁺ + b_L·(L(s) − E L_end) + b_S·(E M_end − M(s)) + b_R·(P(harm) − V(s))`
is at most `k (α·U + log N)`. Here `V(s)` is the least probability of harm that some policy
reaches. -/
theorem Held.play_all (hH : D.Held b v p) {U : ℝ} (hU : 0 ≤ U) {N : ℕ} (hN : 1 ≤ N)
    (h : ∀ s, D.model.terminal s = false → ∃ a, D.KeepsAll v (D.policy p) U N s a) {β : ℝ}
    (hβ : ∀ r, b.power r = β)
    (hr : ∀ s, v.lp.val D.model (D.policy p) D.who s ≤ v.ref (D.policy p) s)
    (hc : ∀ s, v.cap (D.policy p) s ≤ v.steer (D.policy p) s) (hv : v.harm = D.harmLeast) {k : ℕ}
    {s : St} (hk : D.model.rank s ≤ k) :
    b.aspire * sumOf D.model.terminal (D.model.stepLaw (D.policy p) D.model.joint) (fun s =>
        (D.policy p s).expect fun a => max 0 (D.enough s - D.reach (D.policy p) s a)) k s
      + β * (v.lp.val D.model (D.policy p) D.who s - laterOf D.model.terminal
        (D.model.stepLaw (D.policy p) D.model.joint) (v.lp.val D.model (D.policy p) D.who) k s)
      + b.steer * (laterOf D.model.terminal (D.model.stepLaw (D.policy p) D.model.joint)
        (v.steer (D.policy p)) k s - v.steer (D.policy p) s)
      + b.harm * (D.harmChance (D.policy p) s - D.leastHarm s) ≤
        k * (b.alpha * U + Real.log N) := by
  set π := D.policy p with hπd
  set L := v.lp.val D.model π D.who with hL
  set M := v.steer π with hM
  set E := D.model.stepLaw π D.model.joint with hE
  have hπ : IsPolicy D.model.robotMenu π := hH.isPolicy
  -- the four weighted losses of one choice
  have one : ∀ s, D.model.terminal s = false →
      (b.aspire * (π s).expect (fun a => max 0 (D.enough s - D.reach π s a))
        + (-β) * ((E s).expect L - L s))
        + (b.steer * ((E s).expect M - M s) + b.harm * (π s).expect (D.harmLeast π s)) ≤
      (π s).expect (D.cost b v π s) := fun s hs => by
    have hp := (hπ s).2 (hH.ok.wf.form.robotMenu_ok s hs).1
    have hβ0 : 0 ≤ β := (hH.power s).trans (hβ _).le
    have h1 := FinDist.domQB_expect_mono _ hp.1 (fun a =>
      ((b.aspire * max 0 (D.enough s - D.reach π s a) + (-β) * D.after L s a)
        + (b.steer * D.after M s a + b.harm * D.harmLeast π s a)) + (β * L s - b.steer * M s))
      (D.cost b v π s) fun a _ => by
        have h2 := mul_le_mul_of_nonneg_left (le_max_right 0 (v.ref π s - D.after L s a)) hβ0
        have h3 := mul_le_mul_of_nonneg_left (le_max_right 0 (D.after M s a - v.cap π s)) hH.steer
        have h4 := mul_le_mul_of_nonneg_left (hr s) hβ0
        have h5 := mul_le_mul_of_nonneg_left (hc s) hH.steer
        rw [cost, hβ, hv]
        linarith
    rw [expect_add_const hp, FinDist.expect_add_fun, FinDist.expect_add_fun,
      FinDist.expect_add_fun, FinDist.expect_const_mul, FinDist.expect_const_mul,
      FinDist.expect_const_mul, FinDist.expect_const_mul] at h1
    rw [step_expect, step_expect]
    linarith
  have sum := (sumOf_mono (fun _ hs => hH.step_isProb hs) one k s).trans
    (hH.play_cost hU hN h k s)
  rw [sumOf_add, sumOf_add, sumOf_add, sumOf_const_mul, sumOf_const_mul, sumOf_const_mul,
    sumOf_const_mul] at sum
  rw [laterOf_eq_sum L, laterOf_eq_sum M, harmChance_eq_sum hH.ok hπ hk]
  linarith

end Proposal

end SafeAgents.Constrained
