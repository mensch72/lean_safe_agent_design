import SafeAgents.Rules.ProposalBounds

/-!
# How likely the losses of one play exceed the average bound

`SafeAgents/Rules/ProposalBounds.lean` bounds the losses of a play on average: if at every state
some action keeps everything, `k` choices cost at most `k (α U + log N)` together. This file bounds
the chance that a single play costs more.

* `Held.exp_excess_le`: in one choice the mean of `exp (cost)` is at most `N e^(α U)`, not only the
  mean of the cost at most `log N + α U`. The rule takes an action with a probability proportional
  to `exp (α Q − cost)`, so the factor `exp (cost)` cancels the cost.
* `lossMean`: the mean of any function of the sum of the losses of one play. `lossChance`: the
  chance that this sum is at least `x`.
* **`Held.play_tail`: the chance that the losses of one play, as the rule reads them, add up to at
  least `k (α U + log N) + t` is at most `e^(−t)`.** `Held.play_tail_of` compares with any plan that
  picks one action at each state.

What the rule reads is a mean after the action; what happens may differ. What holds for the losses
that happen is in `Trial/Rules/VersionsTailHappens.lean`. The same on hierarchies of models is in
`Trial/Rules/VersionsTailHier.lean`.

Definitions: `lossMean`, `lossChance`.
-/

namespace SafeAgents.Constrained

/-! ### One choice -/

/-- **Under exponential weights the mean of `exp` of a cost is at most `N e^B`**, if no value `q` is
more than `B` above `q − c` at some action `a`.

* `A`: the actions (implicit)
* `l`: the menu
* `q`, `c`: the value and the cost of each action; the weights are `exp (q − c)`
* `a`, `ha`: an action of the menu (the first implicit)
* `B`, `hB`: the bound (the first implicit)

The result is the inequality. -/
theorem exp_cost_sum_le {A : Type} (l : List A) (q c : A → ℝ) {a : A} (ha : a ∈ l) {B : ℝ}
    (hB : ∀ x ∈ l, q x - (q a - c a) ≤ B) :
    (l.map fun x => Real.exp (q x - c x) / (l.map fun y => Real.exp (q y - c y)).sum *
      Real.exp (c x)).sum ≤ l.length * Real.exp B := by
  have hZ : Real.exp (q a - c a) ≤ (l.map fun y => Real.exp (q y - c y)).sum :=
    List.single_le_sum (fun y hy => by
      obtain ⟨b, -, rfl⟩ := List.mem_map.1 hy
      exact (Real.exp_pos _).le) _ (List.mem_map_of_mem ha)
  have h0 := (Real.exp_pos (q a - c a)).trans_le hZ
  have h1 := List.sum_le_length_nsmul (l.map fun x => Real.exp (q x - c x) /
    (l.map fun y => Real.exp (q y - c y)).sum * Real.exp (c x)) (Real.exp B) fun y hy => by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
      rw [div_mul_eq_mul_div, ← Real.exp_add, sub_add_cancel, div_le_iff₀ h0]
      calc Real.exp (q x) ≤ Real.exp B * Real.exp (q a - c a) := by
            rw [← Real.exp_add]
            exact Real.exp_le_exp.2 (by linarith [hB x hx])
        _ ≤ _ := mul_le_mul_of_nonneg_left hZ (Real.exp_pos B).le
  rwa [List.length_map, nsmul_eq_mul] at h1

/-! ### The sum of the losses of one play -/

section

variable {S A : Type}

/-- **The mean of a function of the sum of the losses of one play.** At each state where the play
goes on an action is drawn, then the next state; the loss may read all three. The sum is over the
next `k` choices.

* `S`, `A`: the states and the actions (implicit)
* `ended`: whether the play is over at a state
* `act`: the law of the action at a state
* `next`: the law of the next state after an action at a state
* `ℓ`: the loss, for a state, the action and the next state
* the number: `k`
* the state: the present one
* the function: `f`, of the sum of the losses

The result is a real number. -/
noncomputable def lossMean (ended : S → Bool) (act : S → FinDist ℝ A) (next : S → A → FinDist ℝ S)
    (ℓ : S → A → S → ℝ) : ℕ → S → (ℝ → ℝ) → ℝ
  | 0, _, f => f 0
  | k + 1, s, f => if ended s then f 0 else (act s).expect fun a => (next s a).expect fun s' =>
      lossMean ended act next ℓ k s' fun x => f (ℓ s a s' + x)

/-- **The chance that the losses of one play add up to at least `x`.**

* `S`, `A`, `ended`, `act`, `next`, `ℓ`: as in `lossMean`
* `k`: the number of choices
* `s`: the present state
* `x`: the level

The result is a number between 0 and 1. -/
noncomputable def lossChance (ended : S → Bool) (act : S → FinDist ℝ A)
    (next : S → A → FinDist ℝ S) (ℓ : S → A → S → ℝ) (k : ℕ) (s : S) (x : ℝ) : ℝ :=
  lossMean ended act next ℓ k s fun y => if x ≤ y then 1 else 0

variable {ended : S → Bool} {act : S → FinDist ℝ A} {next : S → A → FinDist ℝ S}
  {ℓ : S → A → S → ℝ}

/-- a mean over the action and the next state compares functions.

* `S`, `A`, `ended`, `act`, `next`: the play (implicit)
* `ha`, `hn`: the laws of the action and of the next state are probabilities
* `s`, `hs`: a state where the play goes on
* `f`, `g`: two functions of the action and the next state (implicit)
* `h`: the first is at most the second at every pair that may occur

The result is the inequality. -/
theorem expect_two_mono (ha : ∀ s, ended s = false → (act s).IsProb)
    (hn : ∀ s, ended s = false → ∀ a, (act s).Charges a → (next s a).IsProb) {s : S}
    (hs : ended s = false) {f g : A → S → ℝ}
    (h : ∀ a, (act s).Charges a → ∀ s', (next s a).Charges s' → f a s' ≤ g a s') :
    ((act s).expect fun a => (next s a).expect (f a)) ≤
      (act s).expect fun a => (next s a).expect (g a) :=
  FinDist.domQB_expect_mono _ (ha s hs).1 _ _ fun a hac =>
    FinDist.domQB_expect_mono _ (hn s hs a hac).1 _ _ (h a hac)

/-- a greater function of the sum has a greater mean.

* `S`, `A`, `ended`, `act`, `next`, `ℓ`: the play and the losses (implicit)
* `ha`, `hn`: the laws of the action and of the next state are probabilities
* `k`, `s`: the number of choices and the present state
* `f`, `g`, `h`: two functions, the first at most the second

The result is the inequality. -/
theorem lossMean_mono (ha : ∀ s, ended s = false → (act s).IsProb)
    (hn : ∀ s, ended s = false → ∀ a, (act s).Charges a → (next s a).IsProb) :
    ∀ (k : ℕ) (s : S) (f g : ℝ → ℝ), (∀ x, f x ≤ g x) →
      lossMean ended act next ℓ k s f ≤ lossMean ended act next ℓ k s g
  | 0, _, _, _, h => h 0
  | k + 1, s, f, g, h => by
    cases ho : ended s with
    | true => simpa [lossMean, ho] using h 0
    | false =>
      simp only [lossMean, ho, Bool.false_eq_true, ite_false]
      exact expect_two_mono ha hn ho fun a _ s' _ => lossMean_mono ha hn k s' _ _ fun x => h _

/-- the mean of a constant multiple.

* `S`, `A`, `ended`, `act`, `next`, `ℓ`: the play and the losses (implicit)
* `c`: the constant
* `k`, `s`, `f`: the number of choices, the present state and the function of the sum

The result is the equation. -/
theorem lossMean_mul (c : ℝ) : ∀ (k : ℕ) (s : S) (f : ℝ → ℝ),
    lossMean ended act next ℓ k s (fun x => c * f x) = c * lossMean ended act next ℓ k s f
  | 0, _, _ => rfl
  | k + 1, s, f => by
    cases ho : ended s with
    | true => simp [lossMean, ho]
    | false =>
      simp only [lossMean, ho, Bool.false_eq_true, ite_false]
      rw [← FinDist.expect_const_mul]
      refine congrArg _ (funext fun a => ?_)
      rw [← FinDist.expect_const_mul]
      exact congrArg _ (funext fun s' => lossMean_mul c k s' _)

/-- **The mean of `exp` of the sum**: if in one choice the mean of `exp (loss)` is at most `e^C`,
over `k` choices it is at most `e^(k C)`.

* `S`, `A`, `ended`, `act`, `next`, `ℓ`: the play and the losses (implicit)
* `ha`, `hn`: the laws of the action and of the next state are probabilities
* `C`, `hC`: the bound (implicit), not negative
* `h`: the bound for one choice
* `k`, `s`: the number of choices and the present state

The result is the inequality. -/
theorem lossMean_exp_le (ha : ∀ s, ended s = false → (act s).IsProb)
    (hn : ∀ s, ended s = false → ∀ a, (act s).Charges a → (next s a).IsProb) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ s, ended s = false → ((act s).expect fun a => (next s a).expect fun s' =>
      Real.exp (ℓ s a s')) ≤ Real.exp C) :
    ∀ (k : ℕ) (s : S), lossMean ended act next ℓ k s Real.exp ≤ Real.exp (k * C)
  | 0, _ => by simp [lossMean]
  | k + 1, s => by
    cases ho : ended s with
    | true =>
      simp only [lossMean, ho, ite_true]
      exact Real.exp_le_exp.2 (by positivity)
    | false =>
      simp only [lossMean, ho, Bool.false_eq_true, ite_false]
      have h1 := expect_two_mono ha hn ho
        (f := fun a s' => lossMean ended act next ℓ k s' fun x => Real.exp (ℓ s a s' + x))
        (g := fun a s' => Real.exp (k * C) * Real.exp (ℓ s a s')) fun a _ s' _ => by
          simp only [Real.exp_add]
          rw [lossMean_mul, mul_comm]
          exact mul_le_mul_of_nonneg_right (lossMean_exp_le ha hn hC h k s') (Real.exp_pos _).le
      refine h1.trans ?_
      have e : ((act s).expect fun a => (next s a).expect fun s' =>
          Real.exp (k * C) * Real.exp (ℓ s a s')) = Real.exp (k * C) *
            (act s).expect fun a => (next s a).expect fun s' => Real.exp (ℓ s a s') := by
        rw [← FinDist.expect_const_mul]
        exact congrArg _ (funext fun a => FinDist.expect_const_mul _ _ _)
      rw [e, show ((k + 1 : ℕ) : ℝ) * C = k * C + C by push_cast; ring, Real.exp_add]
      exact mul_le_mul_of_nonneg_left (h s ho) (Real.exp_pos _).le

/-- **The chance that one play costs `t` more than `k C` is at most `e^(−t)`** (Markov).

* `S`, `A`, `ended`, `act`, `next`, `ℓ`, `ha`, `hn`, `C`, `hC`, `h`: as in `lossMean_exp_le`
* `k`, `s`: the number of choices and the present state
* `t`: the excess

The result is the inequality. -/
theorem lossChance_le (ha : ∀ s, ended s = false → (act s).IsProb)
    (hn : ∀ s, ended s = false → ∀ a, (act s).Charges a → (next s a).IsProb) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ s, ended s = false → ((act s).expect fun a => (next s a).expect fun s' =>
      Real.exp (ℓ s a s')) ≤ Real.exp C) (k : ℕ) (s : S) (t : ℝ) :
    lossChance ended act next ℓ k s (k * C + t) ≤ Real.exp (-t) := by
  have h1 := (lossMean_mono (ℓ := ℓ) ha hn k s
    (fun y => Real.exp (k * C + t) * if k * C + t ≤ y then 1 else 0) Real.exp fun x => by
      split
      · rw [mul_one]; exact Real.exp_le_exp.2 ‹_›
      · rw [mul_zero]; exact (Real.exp_pos x).le).trans (lossMean_exp_le ha hn hC h k s)
  rw [lossMean_mul, mul_comm, ← le_div_iff₀ (Real.exp_pos _), ← Real.exp_sub] at h1
  exact h1.trans (Real.exp_le_exp.2 (by linarith))

/-- a constant that is added to the sum is added to the mean.

* `S`, `A`, `ended`, `act`, `next`, `ℓ`: the play and the losses (implicit)
* `ha`, `hn`: the laws of the action and of the next state are probabilities
* `c`: the constant
* `k`, `s`: the number of choices and the present state
* `f`: the function of the sum of the losses

The result is the equation. -/
theorem lossMean_add (ha : ∀ s, ended s = false → (act s).IsProb)
    (hn : ∀ s, ended s = false → ∀ a, (act s).Charges a → (next s a).IsProb) (c : ℝ) :
    ∀ (k : ℕ) (s : S) (f : ℝ → ℝ), lossMean ended act next ℓ k s (fun x => f x + c) =
      lossMean ended act next ℓ k s f + c
  | 0, _, _ => rfl
  | k + 1, s, f => by
    cases ho : ended s with
    | true => simp [lossMean, ho]
    | false =>
      simp only [lossMean, ho, Bool.false_eq_true, ite_false]
      rw [← expect_add_const (ha s ho)]
      refine FinDist.expect_congr _ _ _ fun q hq hq0 => ?_
      rw [← expect_add_const (hn s ho q.1 ⟨q.2, hq, hq0⟩)]
      exact congrArg _ (funext fun s' => lossMean_add ha hn c k s' _)

/-- **The mean of the sum** is the expected sum of `SafeAgents/Rules/PlayBounds.lean`, which the
average bound speaks of.

* `S`, `A`, `ended`, `act`, `next`: the play (implicit)
* `ℓ`: the loss, for a state and the action
* `ha`, `hn`: the laws of the action and of the next state are probabilities
* `k`, `s`: the number of choices and the present state

The result is the equation. -/
theorem lossMean_id (ℓ : S → A → ℝ) (ha : ∀ s, ended s = false → (act s).IsProb)
    (hn : ∀ s, ended s = false → ∀ a, (act s).Charges a → (next s a).IsProb) :
    ∀ (k : ℕ) (s : S), lossMean ended act next (fun s a _ => ℓ s a) k s (fun x => x) =
      sumOf ended (fun s => (act s).bind (next s)) (fun s => (act s).expect (ℓ s)) k s
  | 0, _ => rfl
  | k + 1, s => by
    cases ho : ended s with
    | true => simp [lossMean, sumOf, ho]
    | false =>
      simp only [lossMean, sumOf, ho, Bool.false_eq_true, ite_false]
      rw [FinDist.expect_bind, ← FinDist.expect_add_fun]
      refine FinDist.expect_congr _ _ _ fun q hq hq0 => ?_
      rw [add_comm, ← expect_add_const (hn s ho q.1 ⟨q.2, hq, hq0⟩)]
      refine congrArg _ (funext fun s' => ?_)
      rw [← lossMean_id ℓ ha hn k s', ← lossMean_add ha hn]
      exact congrArg _ (funext fun x => add_comm _ _)

end

/-! ### The proposed rule in rounds -/

namespace Proposal

variable {n : ℕ} {St Ar Ah Γ Θ : Type} {D : Proposal n St Ar Ah Γ Θ} {b : Strengths}
  {v : Versions St Ar} {p : St → Ar → ℝ}

/-- **One choice**: the mean of `exp` of what an action costs more than a fixed action `a` is at
most `N e^(α U)`.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`, `b`, `v`, `p`: the data, the strengths, the versions and the behaviour (implicit)
* `hH`: the setting
* `s`, `hs`: a state that is not terminal (the first implicit)
* `a`, `ha`: an action of the menu (the first implicit)
* `U`, `hU`: no other action gives more than `U` units of assistance more than `a` (the first
  implicit)
* `N`, `hN`: a bound of the number of actions (the first implicit)

The result is the inequality, with `N e^(α U)` written as `exp (α U + log N)`. -/
theorem Held.exp_excess_le (hH : D.Held b v p) {s : St} (hs : D.model.terminal s = false) {a : Ar}
    (ha : a ∈ D.model.robotMenu s) {U : ℝ}
    (hU : ∀ c ∈ D.model.robotMenu s, D.assist (D.policy p) s c - D.assist (D.policy p) s a ≤ U)
    {N : ℕ} (hN : (D.model.robotMenu s).length ≤ N) :
    ((D.policy p s).expect fun c =>
      Real.exp (D.cost b v (D.policy p) s c - D.cost b v (D.policy p) s a)) ≤
        Real.exp (b.alpha * U + Real.log N) := by
  have hl : 0 < (D.model.robotMenu s).length := List.length_pos_of_mem ha
  have h1 := exp_cost_sum_le (D.model.robotMenu s)
    (fun c => b.alpha * D.assist (D.policy p) s c - D.cost b v (D.policy p) s a)
    (fun c => D.cost b v (D.policy p) s c - D.cost b v (D.policy p) s a) ha (B := b.alpha * U)
    fun x hx => by linarith [mul_le_mul_of_nonneg_left (hU x hx) hH.alpha]
  have h2 : ((D.model.robotMenu s).length : ℝ) * Real.exp (b.alpha * U) ≤
      Real.exp (b.alpha * U + Real.log N) := by
    have h3 : ((D.model.robotMenu s).length : ℝ) ≤ N := by exact_mod_cast hN
    rw [Real.exp_add, Real.exp_log ((Nat.cast_pos.2 hl).trans_le h3), mul_comm]
    exact mul_le_mul_of_nonneg_left h3 (Real.exp_pos _).le
  refine le_trans (le_of_eq ?_) (h1.trans h2)
  have e : D.policy p s = FinDist.ofFn (D.model.robotMenu s) (p s) := by
    rw [policy, hs]
    exact ite_eq_right Bool.false_ne_true
  have e2 : ∀ c, b.alpha * D.assist (D.policy p) s c - D.cost b v (D.policy p) s a -
      (D.cost b v (D.policy p) s c - D.cost b v (D.policy p) s a) = D.score b v (D.policy p) s c :=
    fun c => by rw [score_eq]; ring
  simp only [e2]
  conv_lhs => rw [show (D.policy p s).expect = (FinDist.ofFn (D.model.robotMenu s) (p s)).expect
    from congrArg _ e]
  simp only [FinDist.ofFn, FinDist.expect, List.map_map, Function.comp_def, smul_eq_mul]
  exact congrArg List.sum (List.map_congr_left fun c hc => by rw [(hH.obeys s hs).2 c hc])

/-- **One play, compared with any plan** that picks one action at each state: the chance that its
losses, as the rule reads them, are together at least `k (α U + log N) + t` above those of the
picked actions is at most `e^(−t)`.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`, `b`, `v`, `p`: the data, the strengths, the versions and the behaviour (implicit)
* `hH`: the setting
* `U`, `hU0`, `N`, `hN1`: the bounds, with `0 ≤ U` and `1 ≤ N` (`U`, `N` implicit)
* `pick`, `h`: the plan; at every state that is not terminal it picks an action of the menu that
  forgoes at most `U` units of assistance, and there are at most `N` actions
* `k`, `s`, `t`: the number of choices, the start state and the excess

The result is the inequality. -/
theorem Held.play_tail_of (hH : D.Held b v p) {U : ℝ} (hU0 : 0 ≤ U) {N : ℕ} (hN1 : 1 ≤ N)
    (pick : St → Ar) (h : ∀ s, D.model.terminal s = false → pick s ∈ D.model.robotMenu s ∧
      (∀ c ∈ D.model.robotMenu s, D.assist (D.policy p) s c - D.assist (D.policy p) s (pick s) ≤
        U) ∧ (D.model.robotMenu s).length ≤ N) (k : ℕ) (s : St) (t : ℝ) :
    lossChance D.model.terminal (D.policy p) (nextLaw D.model D.model.joint) (fun s a _ =>
      D.cost b v (D.policy p) s a - D.cost b v (D.policy p) s (pick s)) k s
        (k * (b.alpha * U + Real.log N) + t) ≤ Real.exp (-t) :=
  lossChance_le (fun s hs => (hH.isPolicy s).2 (hH.ok.wf.form.robotMenu_ok s hs).1)
    (fun _ hs a ha => nextLaw_isProb hH.ok hs ((hH.isPolicy _).1 a ha))
    (add_nonneg (mul_nonneg hH.alpha hU0) (Real.log_nonneg (by exact_mod_cast hN1)))
    (fun s hs => by
      obtain ⟨ha, hu, hc⟩ := h s hs
      refine le_trans (le_of_eq ?_) (hH.exp_excess_le hs ha hu hc)
      refine FinDist.expect_congr _ _ _ fun q hq hq0 => ?_
      have h1 := expect_add_const (nextLaw_isProb hH.ok hs ((hH.isPolicy s).1 q.1 ⟨q.2, hq, hq0⟩))
        (fun _ => (0 : ℝ))
        (Real.exp (D.cost b v (D.policy p) s q.1 - D.cost b v (D.policy p) s (pick s)))
      have h2 : ((nextLaw D.model D.model.joint s q.1).expect fun _ => (0 : ℝ)) = 0 := by
        simpa using FinDist.expect_const_mul (nextLaw D.model D.model.joint s q.1)
          (fun _ => (1 : ℝ)) 0
      rw [h2] at h1
      simpa using h1) k s t

/-- **One play**: if at every state some action keeps everything, the chance that the losses of `k`
choices, as the rule reads them, add up to at least `k (α U + log N) + t` is at most `e^(−t)`.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`, `b`, `v`, `p`: the data, the strengths, the versions and the behaviour (implicit)
* `hH`: the setting
* `U`, `hU0`, `N`, `hN1`: the bounds, with `0 ≤ U` and `1 ≤ N` (`U`, `N` implicit)
* `h`: at every state that is not terminal some action keeps everything
* `k`, `s`, `t`: the number of choices, the start state and the excess

The result is the inequality. The mean of the same sum is at most `k (α U + log N)`
(`Held.play_cost`, `Held.play_mean`). -/
theorem Held.play_tail (hH : D.Held b v p) {U : ℝ} (hU0 : 0 ≤ U) {N : ℕ} (hN1 : 1 ≤ N)
    (h : ∀ s, D.model.terminal s = false → ∃ a, D.KeepsAll v (D.policy p) U N s a) (k : ℕ)
    (s : St) (t : ℝ) :
    lossChance D.model.terminal (D.policy p) (nextLaw D.model D.model.joint)
      (fun s a _ => D.cost b v (D.policy p) s a) k s (k * (b.alpha * U + Real.log N) + t) ≤
        Real.exp (-t) := by
  have hq : ∀ s, D.model.terminal s = false → (D.policy p s).IsProb := fun s hs =>
    (hH.isPolicy s).2 (hH.ok.wf.form.robotMenu_ok s hs).1
  refine lossChance_le hq (fun _ hs a ha => nextLaw_isProb hH.ok hs ((hH.isPolicy _).1 a ha))
    (add_nonneg (mul_nonneg hH.alpha hU0) (Real.log_nonneg (by exact_mod_cast hN1)))
    (fun s hs => ?_) k s t
  obtain ⟨a, ha⟩ := h s hs
  refine le_trans ?_ (hH.exp_excess_le hs ha.mem ha.assist ha.card)
  refine FinDist.domQB_expect_mono _ (hq s hs).1 _ _ fun c hc => ?_
  have hp := nextLaw_isProb hH.ok hs ((hH.isPolicy s).1 c hc)
  refine (FinDist.domQB_expect_mono _ hp.1 _ (fun _ => 0 + Real.exp (D.cost b v (D.policy p) s c -
    D.cost b v (D.policy p) s a)) fun s' _ => ?_).trans (le_of_eq ?_)
  · rw [zero_add]
    exact Real.exp_le_exp.2 (by linarith [hH.cost_kept ha])
  · have h2 : ((nextLaw D.model D.model.joint s c).expect fun _ => (0 : ℝ)) = 0 := by
      simpa using FinDist.expect_const_mul (nextLaw D.model D.model.joint s c)
        (fun _ => (1 : ℝ)) 0
    rw [expect_add_const hp, h2, zero_add]

/-- **The mean of the losses of one play** is the expected sum that `Held.play_cost` bounds.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`, `b`, `v`, `p`: the data, the strengths, the versions and the behaviour (implicit)
* `hH`: the setting
* `k`, `s`: the number of choices and the start state

The result is the equation. -/
theorem Held.play_mean (hH : D.Held b v p) (k : ℕ) (s : St) :
    lossMean D.model.terminal (D.policy p) (nextLaw D.model D.model.joint)
      (fun s a _ => D.cost b v (D.policy p) s a) k s (fun x => x) =
        sumOf D.model.terminal (D.model.stepLaw (D.policy p) D.model.joint)
          (fun s => (D.policy p s).expect (D.cost b v (D.policy p) s)) k s :=
  lossMean_id _ (fun s hs => (hH.isPolicy s).2 (hH.ok.wf.form.robotMenu_ok s hs).1)
    (fun _ hs a ha => nextLaw_isProb hH.ok hs ((hH.isPolicy _).1 a ha)) k s

end Proposal

end SafeAgents.Constrained
