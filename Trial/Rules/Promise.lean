import SafeAgents.Rules.ProposalBoundsParts
import Trial.Rules.ProposalPlus

/-!
# Helping well enough: a level that is promised is kept, up to a known loss

The proposed rule (`SafeAgents/Rules/Proposal.lean`) takes the loss `b_G (y(s) − G(s,a))⁺` from the
score of an action: `G(s,a)` is the chance that the principal attains their present goal after the
action, and `y(s) = D.enough s` is the chance that is enough. The rule leaves open which numbers
`y(s)` one writes in. This file says when such numbers can be kept, and how well the rule keeps
them.

A **promise** for a goal is a number `y(s)` for every state (`Promise`): at most 1 where the goal is
attained, at most 0 where the play has ended without it, and elsewhere there is an action with which
the promise can be handed on: `y(s) ≤ γ·E[y(s') ∣ s, a]`, `γ` the discount factor. The action may
cost something on the other parts of the rule, at most `e`, and may forgo at most `U` units of
assistance.

* **`Promise.kept`**: under the rule the principal's real chance `C(s)` is at least
  `y(s) − k·(γ + γ² + … + γ^r)`, with `k = (α·U + log N + e)/b_G`, `N` the greatest number of
  actions and `r` the rank of the state, a bound of the number of choices that are left.
  So the loss is small if the strength `b_G` is large; for `γ < 1` it does not grow with the length
  of the play beyond `k·γ/(1 − γ)` (`Promise.kept_patient`).
* **`ExactPromise.kept`**: if the rule also takes `b₊ (G(s,a) − y(s))⁺` from the score, the chance
  stays near the promise from both sides: `b_G (y − C)⁺ + b₊ (C − y)⁺` has the same kind of bound.

`Trial/Rules/PromiseBest.lean` makes promises out of the model alone: a fraction of the best chance
that the actions of a given list can give.

**Where this is weak.** All chances are those of the robot's model of the principal. The bound says
nothing if the goal of the principal is taken for another one, and the promise is for one goal: the
hypothesis asks that the present goal is this goal wherever something is still promised.
-/

namespace SafeAgents.Constrained

variable {n : ℕ} {St Ar Ah Γ Θ : Type}

/-! ### Losses that count less the later they come -/

/-- **The sum `γ + γ² + … + γ^k`**: how often a loss that occurs at each of `k` choices counts, if a
loss counts less by the factor `γ` for every step that passes.

* `γ`: the discount factor
* `k`: the number of choices

The result is a real number. -/
noncomputable def discCount (γ : ℝ) (k : ℕ) : ℝ := ∑ i ∈ Finset.range k, γ ^ (i + 1)

/-- no choice, no loss.

* `γ`: the discount factor

The result is the equation. -/
theorem discCount_zero (γ : ℝ) : discCount γ 0 = 0 := rfl

/-- one more choice: the loss of now, and all later ones, are discounted once.

* `γ`: the discount factor
* `k`: the number of choices

The result is the equation. -/
theorem discCount_succ (γ : ℝ) (k : ℕ) : discCount γ (k + 1) = γ * (discCount γ k + 1) := by
  rw [discCount, Finset.sum_range_succ', discCount, mul_add, Finset.mul_sum]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ => pow_succ' γ (i + 1)) ?_
  rw [zero_add, pow_one, mul_one]

/-- the sum is not negative.

* `γ`, `h0`: the discount factor, not negative
* `k`: the number of choices

The result is the inequality. -/
theorem discCount_nonneg {γ : ℝ} (h0 : 0 ≤ γ) (k : ℕ) : 0 ≤ discCount γ k :=
  Finset.sum_nonneg fun _ _ => pow_nonneg h0 _

/-- more choices, a greater sum.

* `γ`, `h0`: the discount factor, not negative

The result is that the sum is monotone in the number of choices. -/
theorem discCount_mono {γ : ℝ} (h0 : 0 ≤ γ) : Monotone (discCount γ) := fun _ _ h =>
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h) fun _ _ _ => pow_nonneg h0 _

/-- the sum is at most the number of choices.

* `γ`, `h0`, `h1`: the discount factor, between 0 and 1
* `k`: the number of choices

The result is the inequality. -/
theorem discCount_le {γ : ℝ} (h0 : 0 ≤ γ) (h1 : γ ≤ 1) (k : ℕ) : discCount γ k ≤ k := by
  refine (Finset.sum_le_sum fun i _ => pow_le_one₀ h0 h1).trans ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]

/-- the sum stays below `γ/(1 − γ)`, however many choices there are.

* `γ`, `h0`, `h1`: the discount factor, `0 ≤ γ < 1`
* `k`: the number of choices

The result is the inequality. -/
theorem discCount_le_patient {γ : ℝ} (h0 : 0 ≤ γ) (h1 : γ < 1) (k : ℕ) :
    discCount γ k ≤ γ / (1 - γ) := by
  have h : 0 < 1 - γ := sub_pos.2 h1
  induction k with
  | zero => exact (discCount_zero γ).le.trans (div_nonneg h0 h.le)
  | succ k ih =>
    rw [discCount_succ]
    refine (mul_le_mul_of_nonneg_left (add_le_add_left ih 1) h0).trans (le_of_eq ?_)
    field_simp
    ring

/-- the mean of a fixed number less a function, for a probability.

* `α`: the points (implicit)
* `d`, `hd`: a weighted list, a probability
* `f`, `e`: the function and the number

The result is `E[e − f] = e − E[f]`. -/
theorem expect_const_sub {α : Type} {d : FinDist ℝ α} (hd : d.IsProb) (f : α → ℝ) (e : ℝ) :
    (d.expect fun a => e - f a) = e - d.expect f := by
  have h := expect_add_const hd (fun a => (-1) * f a) e
  rw [FinDist.expect_const_mul] at h
  rw [show (fun a => e - f a) = fun a => (-1) * f a + e from funext fun a => by ring, h]
  ring

/-- the mean of a difference is the difference of the means.

* `α`: the points (implicit)
* `d`: a weighted list
* `f`, `g`: the two functions

The result is the equation. -/
theorem expect_sub_eq {α : Type} (d : FinDist ℝ α) (f g : α → ℝ) :
    (d.expect fun a => f a - g a) = d.expect f - d.expect g := by
  rw [show (fun a => f a - g a) = fun a => f a + (-1) * g a from funext fun a => by ring,
    FinDist.expect_add_fun, FinDist.expect_const_mul]
  ring

namespace Proposal

variable {D : Proposal n St Ar Ah Γ Θ} {b : Strengths} {v : Versions St Ar} {p : St → Ar → ℝ}

/-! ### What the other parts cost -/

/-- **What an action costs on the other parts of the rule**: long-term power, the overseer's means,
and harm.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`: the data
* `b`: how strongly each part counts
* `v`: the versions of the quantities
* `π`: the robot's policy
* `s`: the state
* `a`: the action

The result is `b_L (r − E L)⁺ + b_S (E M − m)⁺ + b_R ρ`, a real number. -/
noncomputable def otherCost (D : Proposal n St Ar Ah Γ Θ) (b : Strengths) (v : Versions St Ar)
    (π : St → FinDist ℝ Ar) (s : St) (a : Ar) : ℝ :=
  b.power (v.ref π s) * max 0 (v.ref π s - D.after (v.lp.val D.model π D.who) s a)
    + b.steer * max 0 (D.after (v.steer π) s a - v.cap π s)
    + b.harm * v.harm π s a

/-- the cost is the loss on the present goal and the cost of the other parts.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`, `b`, `v`: the data, the strengths and the versions (implicit)
* `π`, `s`, `a`: the policy, the state and the action

The result is the equation. -/
theorem cost_eq_other (π : St → FinDist ℝ Ar) (s : St) (a : Ar) : D.cost b v π s a =
    b.aspire * max 0 (D.enough s - D.reach π s a) + D.otherCost b v π s a := by
  rw [cost, otherCost]
  ring

/-- the other parts cost nothing negative.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`, `b`, `v`, `p`: the data, the strengths, the versions and the behaviour (implicit)
* `hH`: the behaviour follows the rule, and no strength is negative
* `s`, `hs`: a state that is not terminal
* `a`, `ha`: an action of its menu

The result is the inequality. -/
theorem Held.otherCost_nonneg (hH : D.Held b v p) {s : St} (hs : D.model.terminal s = false)
    {a : Ar} (ha : a ∈ D.model.robotMenu s) : 0 ≤ D.otherCost b v (D.policy p) s a :=
  add_nonneg (add_nonneg (mul_nonneg (hH.power s) (le_max_left _ _))
    (mul_nonneg hH.steer (le_max_left _ _))) (mul_nonneg hH.harm (hH.nonneg s hs a ha))

/-! ### A promise from below -/

/-- **A promise for a goal**: numbers that can be handed on from each state to the next.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`: the data; `D.enough` is the level that the rule reads
* `b`: how strongly each part counts
* `v`: the versions of the quantities
* `π`: the robot's policy, read by the other parts of the rule
* `g`: the goal of the principal
* `U`: a bound of the assistance that the actions which hand the promise on forgo
* `e`: a bound of what these actions cost on the other parts
* `N`: a bound of the number of actions
* `y`: the promise, a chance for every state

The result is a proposition. -/
structure Promise (D : Proposal n St Ar Ah Γ Θ) (b : Strengths) (v : Versions St Ar)
    (π : St → FinDist ℝ Ar) (g : Γ) (U e : ℝ) (N : ℕ) (y : St → ℝ) : Prop where
  /-- it is a goal of the principal -/
  goal_mem : g ∈ D.model.goals D.principal
  /-- where the goal is attained, at most 1 is promised

  * `s`: the state -/
  target : ∀ s, D.model.target g s = true → y s ≤ 1
  /-- where the play has ended without the goal, nothing is promised

  * `s`: the state -/
  ended : ∀ s, D.model.terminal s = true → D.model.target g s = false → y s ≤ 0
  /-- elsewhere, if something is promised, the present goal is this goal, the promise is at most the
  discounted level, and some action hands the level on

  * `s`: the state -/
  step : ∀ s, D.model.terminal s = false → D.model.target g s = false → 0 < y s →
    D.goal s = g ∧ y s ≤ D.patience * D.enough s ∧ (D.model.robotMenu s).length ≤ N ∧
      ∃ a ∈ D.model.robotMenu s,
        D.enough s ≤ (nextLaw D.model (D.model.cond D.principal g) s a).expect y ∧
        D.otherCost b v π s a ≤ e ∧
        ∀ c ∈ D.model.robotMenu s, D.assist π s c - D.assist π s a ≤ U

/-- outside the goal and the ends, the principal's chance is the discounted mean of what the robot's
actions make of it.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`, `b`, `v`, `p`: the data, the strengths, the versions and the behaviour (implicit)
* `hH`: the setting
* `g`, `hg`: a goal of the principal
* `s`, `hs`, `ht`: a state that is neither terminal nor in the goal
* `hgs`: at `s` the present goal is this goal

The result is `C(s) = γ·E_a[G(s,a)]`. -/
theorem Held.chance_eq (hH : D.Held b v p) {g : Γ} (hg : g ∈ D.model.goals D.principal) {s : St}
    (hs : D.model.terminal s = false) (ht : D.model.target g s = false) (hgs : D.goal s = g) :
    (paperC D.patience).val D.model (D.policy p) D.principal g s =
      D.patience * (D.policy p s).expect (D.reach (D.policy p) s) := by
  rw [paperC_step ⟨hH.ok.wf, hH.isPolicy⟩ hg hs ht]
  refine congrArg (D.patience * ·) ?_
  subst hgs
  show ((D.policy p s).bind fun a =>
    nextLaw D.model (D.model.cond D.principal (D.goal s)) s a).expect _ = _
  rw [FinDist.expect_bind]
  rfl

/-- the law of the next state, given the goal, is a probability on states of lower rank.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`, `hD`: the data and their laws
* `g`, `hg`: a goal of the principal
* `s`, `hs`: a state that is not terminal
* `a`, `ha`: an action of the robot's menu

The result: it is a probability, and every state that can come has lower rank. -/
theorem next_given (hD : D.Ok) {g : Γ} (hg : g ∈ D.model.goals D.principal) {s : St}
    (hs : D.model.terminal s = false) {a : Ar} (ha : a ∈ D.model.robotMenu s) :
    (nextLaw D.model (D.model.cond D.principal g) s a).IsProb ∧
      ∀ s', (nextLaw D.model (D.model.cond D.principal g) s a).Charges s' →
        D.model.rank s' < D.model.rank s := by
  have hJ := hD.wf.cond_joint _ _ hg s hs
  exact ⟨hJ.1.bind fun q hq h => hD.wf.form.trans_prob s hs a ha q.1 (hJ.2 q.1 ⟨q.2, hq, h⟩),
    fun s' h => nextLaw_lt hD.wf hs hJ.2 ha h⟩

/-- **A promise is kept, up to a known loss.** Under the rule the principal's chance is at least the
promise less `k·(γ + γ² + … + γ^r)`, with `k = (α·U + log N + e)/b_G` and `r` the rank of the state.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`: the data (implicit)
* `b`: how strongly each part counts (implicit)
* `v`: the versions of the quantities (implicit)
* `p`: the behaviour (implicit)
* `hH`: the behaviour follows the rule, and no strength is negative
* `h0`: the discount factor is not negative
* `hb`: the strength for the present goal is positive
* `g`: the goal (implicit)
* `U`, `hU`: a bound of the assistance forgone, not negative
* `e`, `he`: a bound of the cost on the other parts, not negative
* `N`, `hN`: a bound of the number of actions, at least 1
* `y`, `hY`: the promise
* `s`: the state

The result is the inequality. -/
theorem Promise.kept (hH : D.Held b v p) (h0 : 0 ≤ D.patience) (hb : 0 < b.aspire) {g : Γ} {U : ℝ}
    (hU : 0 ≤ U) {e : ℝ} (he : 0 ≤ e) {N : ℕ} (hN : 1 ≤ N) {y : St → ℝ}
    (hY : D.Promise b v (D.policy p) g U e N y) (s : St) :
    y s - (b.alpha * U + Real.log N + e) / b.aspire * discCount D.patience (D.model.rank s) ≤
      (paperC D.patience).val D.model (D.policy p) D.principal g s := by
  have hK : 0 ≤ b.alpha * U + Real.log N + e :=
    add_nonneg (add_nonneg (mul_nonneg hH.alpha hU) (Real.log_nonneg (by exact_mod_cast hN))) he
  set K := b.alpha * U + Real.log N + e with hKd
  have hk : 0 ≤ K / b.aspire := div_nonneg hK hb.le
  have hA : Adm (roundDomain ℝ) D.model (D.policy p) := ⟨hH.ok.wf, hH.isPolicy⟩
  induction hr : D.model.rank s using Nat.strong_induction_on generalizing s with
  | _ r ih =>
    subst hr
    have hl := mul_nonneg hk (discCount_nonneg h0 (D.model.rank s))
    cases ht : D.model.target g s with
    | true =>
      rw [paperC_target hA hY.goal_mem ht]
      linarith [hY.target s ht]
    | false =>
      cases hs : D.model.terminal s with
      | true =>
        rw [paperC_terminal hs ht]
        linarith [hY.ended s hs ht]
      | false =>
        rcases le_or_gt (y s) 0 with h | h
        · linarith [paperC_nonneg hA hY.goal_mem h0 s]
        obtain ⟨hgs, hy, hc, a, ha, hG, ho, hu⟩ := hY.step s hs ht h
        obtain ⟨hP, hlt⟩ := next_given hH.ok hY.goal_mem hs ha
        have hrk : 1 ≤ D.model.rank s := by
          obtain ⟨x, hx⟩ := FinDist.exists_charges_of_isProb hP
          exact (Nat.zero_le _).trans_lt (hlt x hx)
        obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hrk
        -- the action that hands the level on reaches the level up to the later losses
        have h3 : D.enough s - K / b.aspire * discCount D.patience m ≤
            D.reach (D.policy p) s a := by
          have h4 : (nextLaw D.model (D.model.cond D.principal g) s a).expect y ≤
              (nextLaw D.model (D.model.cond D.principal g) s a).expect (fun s' =>
                (paperC D.patience).val D.model (D.policy p) D.principal g s' +
                  K / b.aspire * discCount D.patience m) :=
            FinDist.domQB_expect_mono _ hP.1 _ _ fun s' hs' => by
              have h5 := ih _ (hlt s' hs') s' rfl
              have h6 := mul_le_mul_of_nonneg_left
                (discCount_mono h0 (Nat.lt_succ_iff.1 ((hlt s' hs').trans_eq hm))) hk
              linarith
          rw [expect_add_const hP] at h4
          have h7 : D.reach (D.policy p) s a =
              (nextLaw D.model (D.model.cond D.principal g) s a).expect
                ((paperC D.patience).val D.model (D.policy p) D.principal g) := by
            rw [reach, hgs]
          rw [h7]
          linarith
        have h8 : max 0 (D.enough s - D.reach (D.policy p) s a) ≤
            K / b.aspire * discCount D.patience m :=
          max_le (mul_nonneg hk (discCount_nonneg h0 m)) (by linarith)
        -- one choice: the expected shortfall
        have h9 := hH.cost_le_of hs ha hu hc
        rw [cost_eq_other] at h9
        have hπ := hH.isPolicy s
        have hp := hπ.2 (hH.ok.wf.form.robotMenu_ok s hs).1
        have h10 : (D.policy p s).expect (fun c =>
            b.aspire * (D.enough s - D.reach (D.policy p) s c)) ≤
              (D.policy p s).expect (D.cost b v (D.policy p) s) :=
          FinDist.domQB_expect_mono _ hp.1 _ _ fun c hc =>
            (mul_le_mul_of_nonneg_left (le_max_right _ _) hb.le).trans (hH.parts hs (hπ.1 c hc)).1
        have h11 : (D.policy p s).expect (fun c =>
            b.aspire * (D.enough s - D.reach (D.policy p) s c)) =
              b.aspire * (D.enough s - (D.policy p s).expect (D.reach (D.policy p) s)) := by
          rw [FinDist.expect_const_mul, expect_const_sub hp]
        rw [h11] at h10
        have h12 : b.aspire * (D.enough s - (D.policy p s).expect (D.reach (D.policy p) s)) ≤
            b.aspire * (K / b.aspire * discCount D.patience m) + K := by
          have := mul_le_mul_of_nonneg_left h8 hb.le
          rw [hKd]
          linarith
        have h13 : D.enough s - (D.policy p s).expect (D.reach (D.policy p) s) ≤
            K / b.aspire * (discCount D.patience m + 1) := by
          have h14 : b.aspire * (K / b.aspire * discCount D.patience m) + K =
              b.aspire * (K / b.aspire * (discCount D.patience m + 1)) := by
            field_simp
          rw [h14] at h12
          exact le_of_mul_le_mul_left h12 hb
        rw [hH.chance_eq hY.goal_mem hs ht hgs, hm, discCount_succ]
        have h15 := mul_le_mul_of_nonneg_left h13 h0
        nlinarith [h15, hy]

/-- the loss is at most `k` for each choice that may be left.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`, `b`, `v`, `p`: the data, the strengths, the versions and the behaviour (implicit)
* `hH`, `h0`, `hb`, `g`, `U`, `hU`, `e`, `he`, `N`, `hN`, `y`, `hY`: as in `Promise.kept`
* `h1`: the discount factor is at most 1
* `s`: the state

The result is `y(s) − r·k ≤ C(s)`, with `k = (α·U + log N + e)/b_G` and `r` the rank of `s`. -/
theorem Promise.kept_rank (hH : D.Held b v p) (h0 : 0 ≤ D.patience) (h1 : D.patience ≤ 1)
    (hb : 0 < b.aspire) {g : Γ} {U : ℝ} (hU : 0 ≤ U) {e : ℝ} (he : 0 ≤ e) {N : ℕ} (hN : 1 ≤ N)
    {y : St → ℝ} (hY : D.Promise b v (D.policy p) g U e N y) (s : St) :
    y s - D.model.rank s * ((b.alpha * U + Real.log N + e) / b.aspire) ≤
      (paperC D.patience).val D.model (D.policy p) D.principal g s := by
  have hk : 0 ≤ (b.alpha * U + Real.log N + e) / b.aspire := div_nonneg (add_nonneg
    (add_nonneg (mul_nonneg hH.alpha hU) (Real.log_nonneg (by exact_mod_cast hN))) he) hb.le
  have h2 := mul_le_mul_of_nonneg_left (discCount_le h0 h1 (D.model.rank s)) hk
  linarith [Promise.kept hH h0 hb hU he hN hY s]

/-- where later attainment counts less (`γ < 1`), the loss is bounded whatever the length of the
play.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`, `b`, `v`, `p`: the data, the strengths, the versions and the behaviour (implicit)
* `hH`, `h0`, `hb`, `g`, `U`, `hU`, `e`, `he`, `N`, `hN`, `y`, `hY`: as in `Promise.kept`
* `h1`: the discount factor is less than 1
* `s`: the state

The result is `y(s) − k·γ/(1 − γ) ≤ C(s)`, with `k = (α·U + log N + e)/b_G`. -/
theorem Promise.kept_patient (hH : D.Held b v p) (h0 : 0 ≤ D.patience) (h1 : D.patience < 1)
    (hb : 0 < b.aspire) {g : Γ} {U : ℝ} (hU : 0 ≤ U) {e : ℝ} (he : 0 ≤ e) {N : ℕ} (hN : 1 ≤ N)
    {y : St → ℝ} (hY : D.Promise b v (D.policy p) g U e N y) (s : St) :
    y s - (b.alpha * U + Real.log N + e) / b.aspire * (D.patience / (1 - D.patience)) ≤
      (paperC D.patience).val D.model (D.policy p) D.principal g s := by
  have hk : 0 ≤ (b.alpha * U + Real.log N + e) / b.aspire := div_nonneg (add_nonneg
    (add_nonneg (mul_nonneg hH.alpha hU) (Real.log_nonneg (by exact_mod_cast hN))) he) hb.le
  have h2 := mul_le_mul_of_nonneg_left (discCount_le_patient h0 h1 (D.model.rank s)) hk
  linarith [Promise.kept hH h0 hb hU he hN hY s]

/-! ### A promise from both sides -/

end Proposal

/-- **The loss for missing a level**: `lo` per unit below the level, `hi` per unit above it.

* `lo`, `hi`: the two strengths
* `x`: how far above the level one is (negative: below it)

The result is `lo·(−x)⁺ + hi·x⁺`. -/
noncomputable def offLevel (lo hi x : ℝ) : ℝ := lo * max 0 (-x) + hi * max 0 x

/-- the loss is one of the two lines.

* `lo`, `hi`, `hl`, `hh`: the two strengths, not negative
* `x`: the distance from the level

The result: both lines lie below the loss. -/
theorem le_offLevel {lo hi : ℝ} (hl : 0 ≤ lo) (hh : 0 ≤ hi) (x : ℝ) :
    lo * (-x) ≤ offLevel lo hi x ∧ hi * x ≤ offLevel lo hi x := by
  have h1 := mul_le_mul_of_nonneg_left (le_max_right 0 (-x)) hl
  have h2 := mul_le_mul_of_nonneg_left (le_max_right 0 x) hh
  have h3 := mul_nonneg hl (le_max_left 0 (-x))
  have h4 := mul_nonneg hh (le_max_left 0 x)
  rw [offLevel]
  constructor <;> linarith

/-- the loss is at most what both lines are at most.

* `lo`, `hi`: the two strengths
* `x`: the distance from the level
* `t`, `h1`, `h2`: a bound of both lines

The result is the inequality. -/
theorem offLevel_le {lo hi x t : ℝ} (h1 : lo * (-x) ≤ t) (h2 : hi * x ≤ t) :
    offLevel lo hi x ≤ t := by
  rw [offLevel]
  rcases le_total 0 x with h | h
  · rw [max_eq_left (neg_nonpos.2 h), max_eq_right h, mul_zero, zero_add]
    exact h2
  · rw [max_eq_left h, max_eq_right (neg_nonneg.2 h), mul_zero, add_zero]
    exact h1

/-- on the level nothing is lost.

* `lo`, `hi`: the two strengths

The result is the equation. -/
theorem offLevel_zero (lo hi : ℝ) : offLevel lo hi 0 = 0 := by
  rw [offLevel, neg_zero, max_self, mul_zero, mul_zero, add_zero]

/-- a distance that counts `γ` times gives a loss that counts `γ` times, at most.

* `lo`, `hi`, `hl`, `hh`: the two strengths, not negative
* `γ`, `h0`: the factor, not negative
* `x`: the distance from the level

The result is the inequality. -/
theorem offLevel_mul_le {lo hi : ℝ} (hl : 0 ≤ lo) (hh : 0 ≤ hi) {γ : ℝ} (h0 : 0 ≤ γ) (x : ℝ) :
    offLevel lo hi (γ * x) ≤ γ * offLevel lo hi x := by
  have h := le_offLevel hl hh x
  refine offLevel_le ?_ ?_
  · calc lo * (-(γ * x)) = γ * (lo * (-x)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h.1 h0
  · calc hi * (γ * x) = γ * (hi * x) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h.2 h0

/-- the loss of a mean is at most the mean of the losses.

* `α`: the points (implicit)
* `lo`, `hi`, `hl`, `hh`: the two strengths, not negative
* `d`, `hd`: a weighted list, a probability
* `f`: the distances from the level

The result is the inequality. -/
theorem offLevel_expect_le {α : Type} {lo hi : ℝ} (hl : 0 ≤ lo) (hh : 0 ≤ hi) {d : FinDist ℝ α}
    (hd : d.IsProb) (f : α → ℝ) :
    offLevel lo hi (d.expect f) ≤ d.expect fun a => offLevel lo hi (f a) := by
  refine offLevel_le ?_ ?_
  · rw [show lo * (-d.expect f) = d.expect fun a => (-lo) * f a by
      rw [FinDist.expect_const_mul]; ring]
    exact FinDist.domQB_expect_mono _ hd.1 _ _ fun a _ =>
      (le_of_eq (by ring)).trans (le_offLevel hl hh (f a)).1
  · rw [← FinDist.expect_const_mul]
    exact FinDist.domQB_expect_mono _ hd.1 _ _ fun a _ => (le_offLevel hl hh (f a)).2

namespace Proposal

variable {D : Proposal n St Ar Ah Γ Θ} {b : Strengths} {v : Versions St Ar} {p : St → Ar → ℝ}

/-- **The cost of doing more than enough** for the present goal of the principal.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`: the data
* `hi`: the strength
* `π`: the robot's policy
* `s`: the state
* `a`: the action

The result is `hi·(G(s,a) − y(s))⁺`, a real number. -/
noncomputable def tooMuch (D : Proposal n St Ar Ah Γ Θ) (hi : ℝ) (π : St → FinDist ℝ Ar) (s : St)
    (a : Ar) : ℝ := hi * max 0 (D.reach π s a - D.enough s)

/-- **An exact promise for a goal**: at every state the promise is the discounted level, and some
action hands the level on exactly. Then the promise is the chance that this way to act gives.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`: the data; `D.enough` is the level that the rule reads
* `b`: how strongly each part counts
* `v`: the versions of the quantities
* `π`: the robot's policy, read by the other parts of the rule
* `g`: the goal of the principal
* `U`: a bound of the assistance that the actions which hand the promise on forgo
* `e`: a bound of what these actions cost on the other parts
* `N`: a bound of the number of actions
* `y`: the promise, a chance for every state

The result is a proposition. -/
structure ExactPromise (D : Proposal n St Ar Ah Γ Θ) (b : Strengths) (v : Versions St Ar)
    (π : St → FinDist ℝ Ar) (g : Γ) (U e : ℝ) (N : ℕ) (y : St → ℝ) : Prop where
  /-- it is a goal of the principal -/
  goal_mem : g ∈ D.model.goals D.principal
  /-- where the goal is attained, 1 is promised

  * `s`: the state -/
  target : ∀ s, D.model.target g s = true → y s = 1
  /-- where the play has ended without the goal, 0 is promised

  * `s`: the state -/
  ended : ∀ s, D.model.terminal s = true → D.model.target g s = false → y s = 0
  /-- elsewhere the present goal is this goal, the promise is the discounted level, and some action
  hands the level on exactly

  * `s`: the state -/
  step : ∀ s, D.model.terminal s = false → D.model.target g s = false →
    D.goal s = g ∧ y s = D.patience * D.enough s ∧ (D.model.robotMenu s).length ≤ N ∧
      ∃ a ∈ D.model.robotMenu s,
        D.enough s = (nextLaw D.model (D.model.cond D.principal g) s a).expect y ∧
        D.otherCost b v π s a ≤ e ∧
        ∀ c ∈ D.model.robotMenu s, D.assist π s c - D.assist π s a ≤ U

/-- **An exact promise is kept from both sides, up to a known loss**, if the rule also takes
`hi·(G(s,a) − y(s))⁺` from the score (`tooMuch`).

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`: the data (implicit)
* `b`: how strongly each part counts (implicit)
* `v`: the versions of the quantities (implicit)
* `p`: the behaviour (implicit)
* `hi`, `hhi`: the strength against doing more than enough, not negative
* `hH`: the behaviour follows the rule with this further cost
* `hv`: no contribution to harm is negative
* `hB`: the factor of the harm is not negative
* `h0`: the discount factor is not negative
* `g`: the goal (implicit)
* `U`, `hU`: a bound of the assistance forgone, not negative
* `e`, `he`: a bound of the cost on the other parts, not negative
* `N`, `hN`: a bound of the number of actions, at least 1
* `y`, `hY`: the promise
* `s`: the state

The result is `b_G (y − C)⁺ + hi (C − y)⁺ ≤ (α·U + log N + e)·(γ + γ² + … + γ^r)`. -/
theorem ExactPromise.kept {hi : ℝ} (hhi : 0 ≤ hi) (hB : 0 ≤ b.harm)
    (hH : D.Held b.plus (v.plus b.harm (D.tooMuch hi)) p)
    (hv : ∀ s, D.model.terminal s = false → ∀ a ∈ D.model.robotMenu s,
      0 ≤ v.harm (D.policy p) s a) (h0 : 0 ≤ D.patience) {g : Γ} {U : ℝ} (hU : 0 ≤ U) {e : ℝ}
    (he : 0 ≤ e) {N : ℕ} (hN : 1 ≤ N) {y : St → ℝ}
    (hY : D.ExactPromise b v (D.policy p) g U e N y) (s : St) :
    offLevel b.aspire hi ((paperC D.patience).val D.model (D.policy p) D.principal g s - y s) ≤
      (b.alpha * U + Real.log N + e) * discCount D.patience (D.model.rank s) := by
  have hα : 0 ≤ b.alpha := hH.alpha
  have hG : 0 ≤ b.aspire := hH.aspire
  have hK : 0 ≤ b.alpha * U + Real.log N + e :=
    add_nonneg (add_nonneg (mul_nonneg hα hU) (Real.log_nonneg (by exact_mod_cast hN))) he
  set K := b.alpha * U + Real.log N + e with hKd
  have hA : Adm (roundDomain ℝ) D.model (D.policy p) := ⟨hH.ok.wf, hH.isPolicy⟩
  -- the cost of an action in this rule
  have hcost : ∀ s a, D.cost b.plus (v.plus b.harm (D.tooMuch hi)) (D.policy p) s a =
      offLevel b.aspire hi (D.reach (D.policy p) s a - D.enough s) +
        D.otherCost b v (D.policy p) s a := fun s a => by
    rw [cost_plus, cost_eq_other, tooMuch, offLevel, neg_sub]
    ring
  induction hr : D.model.rank s using Nat.strong_induction_on generalizing s with
  | _ r ih =>
    subst hr
    have hl := mul_nonneg hK (discCount_nonneg h0 (D.model.rank s))
    cases ht : D.model.target g s with
    | true =>
      rw [paperC_target hA hY.goal_mem ht, hY.target s ht, sub_self, offLevel_zero]
      exact hl
    | false =>
      cases hs : D.model.terminal s with
      | true =>
        rw [paperC_terminal hs ht, hY.ended s hs ht, sub_self, offLevel_zero]
        exact hl
      | false =>
        obtain ⟨hgs, hy, hc, a, ha, hG', ho, hu⟩ := hY.step s hs ht
        obtain ⟨hP, hlt⟩ := next_given hH.ok hY.goal_mem hs ha
        have hrk : 1 ≤ D.model.rank s := by
          obtain ⟨x, hx⟩ := FinDist.exists_charges_of_isProb hP
          exact (Nat.zero_le _).trans_lt (hlt x hx)
        obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hrk
        -- the action that hands the level on misses it by the later losses at most
        have h3 : offLevel b.aspire hi (D.reach (D.policy p) s a - D.enough s) ≤
            K * discCount D.patience m := by
          have h7 : D.reach (D.policy p) s a - D.enough s =
              (nextLaw D.model (D.model.cond D.principal g) s a).expect fun s' =>
                (paperC D.patience).val D.model (D.policy p) D.principal g s' - y s' := by
            rw [reach, hgs, hG', expect_sub_eq]
          rw [h7]
          refine (offLevel_expect_le hG hhi hP _).trans (expect_le_of_charged hP fun s' hs' => ?_)
          exact (ih _ (hlt s' hs') s' rfl).trans (mul_le_mul_of_nonneg_left
            (discCount_mono h0 (Nat.lt_succ_iff.1 ((hlt s' hs').trans_eq hm))) hK)
        -- one choice
        have h9 := hH.cost_le_of hs ha hu hc
        have hπ := hH.isPolicy s
        have hp := hπ.2 (hH.ok.wf.form.robotMenu_ok s hs).1
        have h10 : (D.policy p s).expect (fun c =>
            offLevel b.aspire hi (D.reach (D.policy p) s c - D.enough s)) ≤
              (D.policy p s).expect (D.cost b.plus (v.plus b.harm (D.tooMuch hi)) (D.policy p) s) :=
          FinDist.domQB_expect_mono _ hp.1 _ _ fun c hc' => by
            rw [hcost]
            have h5 : 0 ≤ D.otherCost b v (D.policy p) s c :=
              add_nonneg (add_nonneg (mul_nonneg (hH.power s) (le_max_left _ _))
                (mul_nonneg hH.steer (le_max_left _ _)))
                (mul_nonneg hB (hv s hs c (hπ.1 c hc')))
            linarith
        have h11 : offLevel b.aspire hi ((D.policy p s).expect (D.reach (D.policy p) s) -
            D.enough s) ≤ K * (discCount D.patience m + 1) := by
          have h12 : (D.policy p s).expect (D.reach (D.policy p) s) - D.enough s =
              (D.policy p s).expect fun c => D.reach (D.policy p) s c - D.enough s := by
            have h := expect_add_const hp (D.reach (D.policy p) s) (-D.enough s)
            simpa only [sub_eq_add_neg] using h.symm
          rw [h12]
          refine (offLevel_expect_le hG hhi hp _).trans (h10.trans (h9.trans ?_))
          rw [hcost]
          have h13 : b.plus.alpha = b.alpha := rfl
          rw [h13, mul_add, mul_one]
          rw [hKd] at h3 ⊢
          linarith
        rw [hH.chance_eq hY.goal_mem hs ht hgs, hy, ← mul_sub, hm, discCount_succ]
        refine (offLevel_mul_le hG hhi h0 _).trans ?_
        calc _ ≤ D.patience * (K * (discCount D.patience m + 1)) := mul_le_mul_of_nonneg_left h11 h0
          _ = _ := by ring

end Proposal

end SafeAgents.Constrained
