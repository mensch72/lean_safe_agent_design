import Trial.Rules.PlayBounds
import Trial.Rules.SeveralGuarantee

/-!
# Several constraints over a whole play (trial, for review)

`SeveralGuarantee.lean` bounds what the exponential rule with several constraints can lose at one
choice. This file adds the losses up over a play (`ManyPlay`): at every state a menu, after each
action a law of the next state, and for each action a level per constraint and an assistance value.
The humans' behaviour is a part of the law of the next state. The data of an action may depend on
how the robot will choose later, as a long-term power does; the results hold for the data that
belong to the behaviour that is studied.

Let `N` bound the number of available actions, and let no action give more than `U` units of
assistance more than an action `a₀(s)` that is singled out at each state.

* **One budget for the whole play** (`play_budget`): the expected sum, over the choices, of all
  shortfalls, each times its factor, is at most the expected sum of `α U + log N` and of the
  shortfalls of `a₀`. If `a₀` always meets all targets, the bound is `k (α U + log N)` for `k`
  choices, however many constraints there are (`play_kept`). It grows with the number of choices.
* **A level that is a function of the state** and whose target is its present value, as
  steerability, falls over `k` choices on average by at most `k (α U + log N)/b_j` (`play_level`).
* **Long-term power.** Its level after an action is the mean of the next margin `m = L − L_crit`,
  its target is the present margin. Let `a₀` keep the margin and leave every other constraint `j` a
  shortfall of at most `D_j`, and let `C = ∑_{j≠p} β_j D_j + α U + log N`.
  * Where nothing gives way (penalty `K/m`): the margin stays positive throughout `k` choices with
    probability at least `(1 − C/K)^k m/M`, where `M` bounds the margin (`stay_play`).
  * **For ever** with probability at least `(1 − D) m/M`, if `K` may depend on the state and the sum
    of the shares `C/K(s)` along every path is at most `D` (`stay_forever`). So in a play of at most
    `n` choices `K = n C/D` is enough (`stay_length`).
  * Where everything else gives way (weight `min(1, m/h)`, penalty `K/max(m, e)`): with probability
    at least `((1 − C/K)^k (m + e) − e)/M` (`yield_play`).

  All three ask their hypotheses at the states with a positive margin only (`ManyPlay.Keeps`). That
  a condition as in `stay_forever` is needed is shown in `SeveralRepeat.lean`.

**Status**: every theorem is proved with the standard axioms only; no `sorry`. Definitions for
review: `ManyPlay`, `ManyPlay.Ok`, `ManyPlay.step`, `othersCost`, `ManyPlay.Keeps`.
-/

namespace SafeAgents.Constrained

variable {I S A : Type}

/-! ### Plays -/

/-- **A play in which a robot chooses under several constraints.** The state may hold the past.

* `I`, `S`, `A`: the constraints, the states and the actions of the robot -/
structure ManyPlay (I S A : Type) where
  /-- whether the play is over at a state -/
  ended : S → Bool
  /-- the available actions at a state -/
  menu : S → List A
  /-- the law of the next state after an action at a state, over chance and the humans' behaviour -/
  next : S → A → FinDist ℝ S
  /-- the data of an action at a state: the level of each constraint, and the assistance value -/
  data : S → A → ManyData I

/-- **The laws of a play**, at the states where it goes on.

* `I`, `S`, `A`: the constraints, the states and the actions
* `G`: the play

The result is a proposition. -/
structure ManyPlay.Ok (G : ManyPlay I S A) : Prop where
  /-- no action is listed twice

  * `I`, `S`, `A`, `G`: as in `ManyPlay.Ok`
  * `self`: the proof of the laws
  * `s`: the state -/
  nodup : ∀ s, G.ended s = false → (G.menu s).Nodup
  /-- some action is available

  * `I`, `S`, `A`, `G`: as in `ManyPlay.Ok`
  * `self`: the proof of the laws
  * `s`: the state -/
  ne_nil : ∀ s, G.ended s = false → G.menu s ≠ []
  /-- the law of the next state is a probability

  * `I`, `S`, `A`, `G`: as in `ManyPlay.Ok`
  * `self`: the proof of the laws
  * `s`, `a`: the state and an available action -/
  isProb : ∀ s, G.ended s = false → ∀ a ∈ G.menu s, (G.next s a).IsProb

/-- **The law of the next state when the robot follows a rule.**

* `I`, `S`, `A`: the constraints, the states and the actions
* `G`: the play
* `R`: the rule at each state
* `s`: the present state

The result is a weighted list of states. -/
noncomputable def ManyPlay.step (G : ManyPlay I S A) (R : S → DataRule (ManyData I) A) (s : S) :
    FinDist ℝ S := (R s (G.menu s) (G.data s)).bind (G.next s)

/-! ### Means under a rule -/

/-- the mean of a number per action under a rule is the sum over the menu.

* `hR`, `h`: `DataRule.IsRuleOn D R`; `IsMenu D l x`
* `V`, `A`: the data and the actions (implicit)
* `D`: the admissible data (implicit)
* `R`: the rule (implicit), with `hR`: its laws
* `l`, `x`: the menu (implicit), with `h`: it is one
* `g`: the number of each action

The result is the equation. -/
theorem rule_expect {V : Type} {D : Set V} {R : DataRule V A} (hR : R.IsRuleOn D) {l : List A}
    {x : A → V} (h : IsMenu D l x) (g : A → ℝ) :
    (R l x).expect g = meanOn l (actProb R l x) g := by
  classical
  have h1 : (R l x).expect g = ∑ a ∈ l.toFinset, (R l x).toFinsupp a * g a := by
    rw [← FinDist.expect_toFinsupp]
    refine Finsupp.sum_of_support_subset _ (fun a ha => ?_) _ fun a _ => by simp
    exact List.mem_toFinset.2 (hR.onList l x a h
      (FinDist.charges_of_mem_support ha))
  rw [h1, List.sum_toFinset _ h.nodup]
  rfl

/-- the law of the next state under a rule is a probability.

* `I`, `S`, `A`: the constraints, the states, the actions (implicit)
* `hG`, `hR`, `hs`: `G.Ok`; `∀ (s : S), DataRule.IsRuleOn Set.univ (R s)`; `G.ended s = false`
* `G`: the play (implicit), with `hG`: its laws
* `R`: the rule at each state (implicit), with `hR`: the laws of a rule
* `s`: a state (implicit), with `hs`: the play goes on

The result is the property. -/
theorem ManyPlay.step_isProb {G : ManyPlay I S A} (hG : G.Ok) {R : S → DataRule (ManyData I) A}
    (hR : ∀ s, (R s).IsRuleOn Set.univ) {s : S} (hs : G.ended s = false) :
    (G.step R s).IsProb := by
  have hm : IsMenu Set.univ (G.menu s) (G.data s) :=
    ⟨hG.ne_nil s hs, hG.nodup s hs, fun _ _ => Set.mem_univ _⟩
  exact ((hR s).prob _ _ hm).bind fun q hq hq0 =>
    hG.isProb s hs q.1 ((hR s).onList _ _ _ hm ⟨q.2, hq, hq0⟩)

/-- the mean of a function of the next state is the mean over the actions.

* `I`, `S`, `A`: the constraints, the states, the actions (implicit)
* `hG`, `hR`, `hs`: `G.Ok`; `∀ (s : S), DataRule.IsRuleOn Set.univ (R s)`; `G.ended s = false`
* `G`: the play (implicit), with `hG`: its laws
* `R`: the rule at each state (implicit), with `hR`: the laws of a rule
* `s`: a state (implicit), with `hs`: the play goes on
* `f`: the function of the state

The result is the equation. -/
theorem ManyPlay.step_mean {G : ManyPlay I S A} (hG : G.Ok) {R : S → DataRule (ManyData I) A}
    (hR : ∀ s, (R s).IsRuleOn Set.univ) {s : S} (hs : G.ended s = false) (f : S → ℝ) :
    (G.step R s).expect f =
      meanOn (G.menu s) (actProb (R s) (G.menu s) (G.data s)) fun a => (G.next s a).expect f := by
  rw [ManyPlay.step, FinDist.expect_bind, rule_expect (hR s)
    ⟨hG.ne_nil s hs, hG.nodup s hs, fun _ _ => Set.mem_univ _⟩]

/-- the mean level is at least the target less the expected shortfall.

* `I`, `A`: the constraints, the actions (implicit)
* `hR`, `hm`: `DataRule.IsRuleOn Set.univ R`; `IsMenu Set.univ l x`
* `T`: the targets
* `R`: the rule (implicit), with `hR`: its laws
* `l`, `x`: the menu (implicit), with `hm`: it is one
* `h0`: no probability is negative
* `i`: the constraint

The result is the inequality. -/
theorem mean_ge_short (T : I → ℝ) {R : DataRule (ManyData I) A} (hR : R.IsRuleOn Set.univ)
    {l : List A} {x : A → ManyData I} (hm : IsMenu Set.univ l x)
    (h0 : ∀ a ∈ l, 0 ≤ actProb R l x a) (i : I) :
    T i - meanShort T R l x i ≤ meanOn l (actProb R l x) fun a => (x a).1 i := by
  have h1 : (l.map fun a => actProb R l x a * T i).sum = T i := by
    rw [List.sum_map_mul_right, hR.sum_actProb hm, one_mul]
  have h2 : T i - meanShort T R l x i = (l.map fun a =>
      actProb R l x a * T i - actProb R l x a * shortfall (T i) ((x a).1 i)).sum := by
    rw [sum_map_diff, h1]
    rfl
  rw [h2]
  refine List.sum_le_sum fun a ha => ?_
  rw [← mul_sub]
  refine mul_le_mul_of_nonneg_left ?_ (h0 a ha)
  have : T i - (x a).1 i ≤ shortfall (T i) ((x a).1 i) := le_max_right _ _
  linarith

/-! ### The budget over a play -/

/-- the exponential rule without surplus terms has the laws of a rule.

* `I`, `[Fintype I]`, `A`: the constraints and the actions
* `T`, `α`, `b`: the targets and the factors

The result is the property. -/
theorem several_isRuleOn [Fintype I] (T : I → ℝ) (α : ℝ) (b : I → ℝ) :
    (severalRule T α b 0 : DataRule (ManyData I) A).IsRuleOn Set.univ :=
  luceRule_isRuleOn fun y _ => severalWeight_pos T α b 0 y

/-- **One budget for the whole play.** The expected sum over the next `k` choices of all shortfalls,
each times its factor, is at most the expected sum of `α U + log N` and of the shortfalls of one
action that is singled out at each state, each times its factor. Here `N` is the number of available
actions, so a state with a single action and no loss there adds nothing.

* `hG`, `hα`, `ha`: `G.Ok`; `∀ (s : S), 0 ≤ α s`; `∀ (s : S), G.ended s = false → a₀ s ∈ G.menu s`
* `hU`: `∀ (s : S), G.ended s = false → ∀ a ∈ G.menu s, (G.data s a).2 - (G.data s (a₀ s)).2 ≤ U s`
* `I`, `[Fintype I]`, `S`, `A`: the constraints, the states and the actions
* `G`: the play (implicit), with `hG`: its laws
* `T`: the targets at each state
* `α`: the factor of assistance at each state (implicit), with `hα`: not negative
* `b`: the factors of the shortfalls at each state
* `a₀`: the action that is singled out (implicit), with `ha`: it is available
* `U`: a bound at each state (implicit), with `hU`: no action gives more than `U` units of
  assistance more than `a₀`
* `k`, `s`: the number of choices and the present state

The result is the inequality. -/
theorem ManyPlay.play_budget [Fintype I] {G : ManyPlay I S A} (hG : G.Ok) (T : S → I → ℝ)
    {α : S → ℝ} (hα : ∀ s, 0 ≤ α s) (b : S → I → ℝ) {a₀ : S → A}
    (ha : ∀ s, G.ended s = false → a₀ s ∈ G.menu s) {U : S → ℝ}
    (hU : ∀ s, G.ended s = false → ∀ a ∈ G.menu s, (G.data s a).2 - (G.data s (a₀ s)).2 ≤ U s)
    (k : ℕ) (s : S) :
    sumOf G.ended (G.step fun s => severalRule (T s) (α s) (b s) 0) (fun s => ∑ i, b s i *
        meanShort (T s) (severalRule (T s) (α s) (b s) 0) (G.menu s) (G.data s) i) k s ≤
      sumOf G.ended (G.step fun s => severalRule (T s) (α s) (b s) 0) (fun s =>
        ∑ i, b s i * shortfall (T s i) ((G.data s (a₀ s)).1 i) + α s * U s +
          Real.log (G.menu s).length) k s :=
  sumOf_mono (fun _ hs => ManyPlay.step_isProb hG (fun _ => several_isRuleOn _ _ _) hs)
    (fun s hs => several_budget (T s) (hα s) (b s) (hG.nodup s hs) (G.data s) (ha s hs) (hU s hs))
    k s

/-- the loss of one choice, if some action meets all targets, with a bound on the number of actions.

* `hN`: `l.length ≤ N`
* `I`, `[Fintype I]`, `A`, `T`, `α`, `hα`, `b`, `l`, `hn`, `x`, `a₀`, `ha`, `h`, `U`, `hU`: as in
  `several_kept`
* `N`: a bound of the number of actions (implicit), with `hN`

The result is the inequality. -/
theorem several_kept_le [Fintype I] (T : I → ℝ) {α : ℝ} (hα : 0 ≤ α) (b : I → ℝ) {l : List A}
    (hn : l.Nodup) (x : A → ManyData I) {a₀ : A} (ha : a₀ ∈ l) (h : ∀ i, T i ≤ (x a₀).1 i) {U : ℝ}
    (hU : ∀ a ∈ l, (x a).2 - (x a₀).2 ≤ U) {N : ℕ} (hN : l.length ≤ N) :
    ∑ i, b i * meanShort T (severalRule T α b 0) l x i ≤ α * U + Real.log N := by
  have h1 : Real.log l.length ≤ Real.log N :=
    Real.log_le_log (by exact_mod_cast List.length_pos_of_mem ha) (by exact_mod_cast hN)
  linarith [several_kept T hα b hn x ha h hU]

/-- **If at every state some action meets all targets, `k` choices lose at most `k (α U + log N)`**,
however many constraints there are.

* `hα`, `ha`, `hU0`, `hN1`: `0 ≤ α`; `∀ (s : S), G.ended s = false → a₀ s ∈ G.menu s`; `0 ≤ U`; `1 ≤
  N`
* `hN`: `∀ (s : S), G.ended s = false → (G.menu s).length ≤ N`
* `hT`: `∀ (s : S), G.ended s = false → ∀ (i : I), T s i ≤ (G.data s (a₀ s)).1 i`
* `hU`: `∀ (s : S), G.ended s = false → ∀ a ∈ G.menu s, (G.data s a).2 - (G.data s (a₀ s)).2 ≤ U`
* `I`, `[Fintype I]`, `S`, `A`, `G`, `hG`, `T`: as in `ManyPlay.play_budget`
* `α`, `b`: the factors of assistance (implicit) and of the shortfalls, the same at every state,
  with `hα`: not negative
* `a₀`: an action at each state (implicit), with `ha`: it is available, and `hT`: it meets all
  targets
* `U`: a bound (implicit), with `hU0`: not negative, and `hU`: no action gives more than `U` units
  of assistance more than `a₀`
* `N`: a bound of the number of actions (implicit), with `hN1`: at least 1, and `hN`
* `k`, `s`: the number of choices and the present state

The result is the inequality. -/
theorem ManyPlay.play_kept [Fintype I] {G : ManyPlay I S A} (hG : G.Ok) (T : S → I → ℝ) {α : ℝ}
    (hα : 0 ≤ α) (b : I → ℝ) {a₀ : S → A} (ha : ∀ s, G.ended s = false → a₀ s ∈ G.menu s)
    (hT : ∀ s, G.ended s = false → ∀ i, T s i ≤ (G.data s (a₀ s)).1 i) {U : ℝ} (hU0 : 0 ≤ U)
    (hU : ∀ s, G.ended s = false → ∀ a ∈ G.menu s, (G.data s a).2 - (G.data s (a₀ s)).2 ≤ U)
    {N : ℕ} (hN1 : 1 ≤ N) (hN : ∀ s, G.ended s = false → (G.menu s).length ≤ N) (k : ℕ) (s : S) :
    sumOf G.ended (G.step fun s => severalRule (T s) α b 0) (fun s => ∑ i, b i *
        meanShort (T s) (severalRule (T s) α b 0) (G.menu s) (G.data s) i) k s ≤
      k * (α * U + Real.log N) :=
  sumOf_le (fun _ hs => ManyPlay.step_isProb hG (fun _ => several_isRuleOn _ _ _) hs)
    (add_nonneg (mul_nonneg hα hU0) (Real.log_nonneg (by exact_mod_cast hN1)))
    (fun s hs => several_kept_le (T s) hα b (hG.nodup s hs) (G.data s) (ha s hs) (hT s hs) (hU s hs)
      (hN s hs)) k s

/-- **A level that is a function of the state falls on average by at most `(α U + log N)/b_j` per
choice.** Its level after an action is its mean at the next state, and its target is its present
value.

* `hb`, `hN1`, `hj`, `hf`: `∀ (i : I), 0 ≤ b i`; `1 ≤ N`; `0 < b j`; `∀ (s : S), G.ended s = false →
  T s j = f s`
* `hd`: `∀ (s : S), G.ended s = false → ∀ a ∈ G.menu s, (G.data s a).1 j = (G.next s a).expect f`
* `I`, `[Fintype I]`, `S`, `A`, `G`, `hG`, `T`, `α`, `hα`, `a₀`, `ha`, `hT`, `U`, `hU0`, `hU`, `N`,
  `hN`: as in `ManyPlay.play_kept`
* `b`: the factors of the shortfalls (implicit), with `hb`: not negative
* `j`: the constraint (implicit), with `hj`: its factor is positive
* `f`: the function of the state (implicit), with `hf`: its present value is the target of `j`, and
  `hd`: its mean at the next state is the level of `j`
* `k`, `s`: the number of choices and the present state

The result is the bound of the mean after `k` choices. -/
theorem ManyPlay.play_level [Fintype I] {G : ManyPlay I S A} (hG : G.Ok) (T : S → I → ℝ) {α : ℝ}
    (hα : 0 ≤ α) {b : I → ℝ} (hb : ∀ i, 0 ≤ b i) {a₀ : S → A}
    (ha : ∀ s, G.ended s = false → a₀ s ∈ G.menu s)
    (hT : ∀ s, G.ended s = false → ∀ i, T s i ≤ (G.data s (a₀ s)).1 i) {U : ℝ} (hU0 : 0 ≤ U)
    (hU : ∀ s, G.ended s = false → ∀ a ∈ G.menu s, (G.data s a).2 - (G.data s (a₀ s)).2 ≤ U)
    {N : ℕ} (hN1 : 1 ≤ N) (hN : ∀ s, G.ended s = false → (G.menu s).length ≤ N) {j : I}
    (hj : 0 < b j) {f : S → ℝ} (hf : ∀ s, G.ended s = false → T s j = f s)
    (hd : ∀ s, G.ended s = false → ∀ a ∈ G.menu s, (G.data s a).1 j = (G.next s a).expect f)
    (k : ℕ) (s : S) :
    f s - k * ((α * U + Real.log N) / b j) ≤
      laterOf G.ended (G.step fun s => severalRule (T s) α b 0) f k s := by
  have hp : ∀ s, G.ended s = false → (G.step (fun s => severalRule (T s) α b 0) s).IsProb :=
    fun _ hs => ManyPlay.step_isProb hG (fun _ => several_isRuleOn _ _ _) hs
  have hc : 0 ≤ (α * U + Real.log N) / b j :=
    div_nonneg (add_nonneg (mul_nonneg hα hU0) (Real.log_nonneg (by exact_mod_cast hN1))) hj.le
  have h1 := laterOf_ge hp (f := f) (g := fun _ => (α * U + Real.log N) / b j) (fun s hs => by
    have hm : IsMenu Set.univ (G.menu s) (G.data s) :=
      ⟨hG.ne_nil s hs, hG.nodup s hs, fun _ _ => Set.mem_univ _⟩
    have h2 := mean_ge_short (T s) (several_isRuleOn (T s) α b) hm (fun a ha' =>
      (luceRule_axiomD3 (fun y _ => severalWeight_pos (T s) α b 0 y) _ _ hm a ha').le) j
    have h3 : b j * meanShort (T s) (severalRule (T s) α b 0) (G.menu s) (G.data s) j ≤
        α * U + Real.log N :=
      (Finset.single_le_sum (f := fun i => b i *
        meanShort (T s) (severalRule (T s) α b 0) (G.menu s) (G.data s) i) (fun i _ =>
          mul_nonneg (hb i) (meanShort_nonneg (T s) α b (hG.nodup s hs) (G.data s) i))
        (Finset.mem_univ j)).trans (several_kept_le (T s) hα b (hG.nodup s hs) (G.data s) (ha s hs)
          (hT s hs) (hU s hs) (hN s hs))
    have h4 : meanShort (T s) (severalRule (T s) α b 0) (G.menu s) (G.data s) j ≤
        (α * U + Real.log N) / b j := by
      rw [le_div_iff₀ hj, mul_comm]
      exact h3
    have h5 : (G.step (fun s => severalRule (T s) α b 0) s).expect f = meanOn (G.menu s)
        (actProb (severalRule (T s) α b 0) (G.menu s) (G.data s)) fun a => (G.data s a).1 j := by
      rw [ManyPlay.step_mean hG (fun _ => several_isRuleOn _ _ _) hs]
      exact congrArg List.sum (List.map_congr_left fun a ha' =>
        congrArg _ (hd s hs a ha').symm)
    rw [h5]
    rw [hf s hs] at h2
    linarith) k s
  have h2 := sumOf_le hp hc (fun _ _ => le_rfl) k s
  linarith

/-! ### Long-term power over a play -/

/-- **What everything but long-term power can cost at one choice**: the shortfalls that the action
which keeps the margin leaves to the other constraints, the assistance it forgoes, and the softness.

* `I`, `[Fintype I]`, `[DecidableEq I]`: the constraints
* `p`: the constraint that stands for long-term power
* `β`: the factors of the other constraints
* `D`: bounds of their shortfalls
* `α`, `U`: the factor of assistance and the bound of the assistance forgone
* `N`: a bound of the number of actions

The result is the number `∑_{j≠p} β_j D_j + α U + log N`. -/
noncomputable def othersCost [Fintype I] [DecidableEq I] (p : I) (β D : I → ℝ) (α U : ℝ) (N : ℕ) :
    ℝ := ∑ j ∈ Finset.univ.erase p, β j * D j + α * U + Real.log N

/-- **What is asked of the states with a positive margin** `m`: some available action keeps the
margin on average, leaves every other constraint `j` a shortfall of at most `D_j`, and forgoes at
most `U` units of assistance; there are at most `N` actions.

* `I`, `S`, `A`: the constraints, the states and the actions
* `G`: the play
* `p`, `t`: the constraint that stands for long-term power, and the targets of the others at each
  state
* `m`: the margin at each state
* `D`, `U`, `N`: the bounds
* `a₀`: the action at each state

The result is a proposition. -/
structure ManyPlay.Keeps (G : ManyPlay I S A) (p : I) (t : S → I → ℝ) (m : S → ℝ) (D : I → ℝ)
    (U : ℝ) (N : ℕ) (a₀ : S → A) : Prop where
  /-- the level of `p` after an action is the mean of the next margin

  * `I`, `S`, `A`, `G`, `p`, `t`, `m`, `D`, `U`, `N`, `a₀`: as in `ManyPlay.Keeps`
  * `self`: the proof of the properties
  * `s`, `a`: a state with a positive margin and an available action -/
  level : ∀ s, G.ended s = false → 0 < m s → ∀ a ∈ G.menu s,
    (G.data s a).1 p = (G.next s a).expect m
  /-- the action is available

  * `I`, `S`, `A`, `G`, `p`, `t`, `m`, `D`, `U`, `N`, `a₀`: as in `ManyPlay.Keeps`
  * `self`: the proof of the properties
  * `s`: a state with a positive margin -/
  mem : ∀ s, G.ended s = false → 0 < m s → a₀ s ∈ G.menu s
  /-- the action keeps the margin on average

  * `I`, `S`, `A`, `G`, `p`, `t`, `m`, `D`, `U`, `N`, `a₀`: as in `ManyPlay.Keeps`
  * `self`: the proof of the properties
  * `s`: a state with a positive margin -/
  keep : ∀ s, G.ended s = false → 0 < m s → m s ≤ (G.data s (a₀ s)).1 p
  /-- the action leaves small shortfalls to the other constraints

  * `I`, `S`, `A`, `G`, `p`, `t`, `m`, `D`, `U`, `N`, `a₀`: as in `ManyPlay.Keeps`
  * `self`: the proof of the properties
  * `s`, `j`: a state with a positive margin and another constraint -/
  short : ∀ s, G.ended s = false → 0 < m s → ∀ j, j ≠ p →
    shortfall (t s j) ((G.data s (a₀ s)).1 j) ≤ D j
  /-- the action forgoes little assistance

  * `I`, `S`, `A`, `G`, `p`, `t`, `m`, `D`, `U`, `N`, `a₀`: as in `ManyPlay.Keeps`
  * `self`: the proof of the properties
  * `s`, `a`: a state with a positive margin and an available action -/
  assist : ∀ s, G.ended s = false → 0 < m s → ∀ a ∈ G.menu s,
    (G.data s a).2 - (G.data s (a₀ s)).2 ≤ U
  /-- there are at most `N` actions

  * `I`, `S`, `A`, `G`, `p`, `t`, `m`, `D`, `U`, `N`, `a₀`: as in `ManyPlay.Keeps`
  * `self`: the proof of the properties
  * `s`: a state with a positive margin -/
  card : ∀ s, G.ended s = false → 0 < m s → (G.menu s).length ≤ N

/-- the shortfalls of the others and the softness are at most `othersCost`.

* `I`: the constraints (implicit)
* `[Fintype I]`, `[DecidableEq I]`: `I` is finite; equality in `I` can be decided
* `hβ`, `hv`, `h0`, `hN`: `∀ (j : I), 0 ≤ β j`; `∀ (j : I), j ≠ p → v j ≤ D j`; `0 < n`; `n ≤ N`
* `p`, `β`, `D`, `N`: as in `othersCost` (implicit), with `hβ`: no factor is negative
* `v`: the shortfalls (implicit), with `hv`: they are at most `D`
* `n`: the number of actions (implicit), with `h0`: positive, and `hN`: at most `N`
* `α`, `U`: the factor of assistance and the bound of the assistance forgone

The result is the inequality. -/
theorem le_othersCost [Fintype I] [DecidableEq I] {p : I} {β D v : I → ℝ} (hβ : ∀ j, 0 ≤ β j)
    (hv : ∀ j, j ≠ p → v j ≤ D j) {n N : ℕ} (h0 : 0 < n) (hN : n ≤ N) (α U : ℝ) :
    ∑ j ∈ Finset.univ.erase p, β j * v j + α * U + Real.log n ≤ othersCost p β D α U N := by
  have h1 : Real.log n ≤ Real.log N :=
    Real.log_le_log (by exact_mod_cast h0) (by exact_mod_cast hN)
  have h2 : ∑ j ∈ Finset.univ.erase p, β j * v j ≤ ∑ j ∈ Finset.univ.erase p, β j * D j :=
    Finset.sum_le_sum fun j hj =>
      mul_le_mul_of_nonneg_left (hv j (Finset.ne_of_mem_erase hj)) (hβ j)
  rw [othersCost]
  linarith

/-- the mean of the next margin is at least the margin less the expected shortfall.

* `I`, `S`, `A`: the constraints, the states, the actions (implicit)
* `[Fintype I]`, `[DecidableEq I]`: `I` is finite; equality in `I` can be decided
* `hG`, `hK`, `hR`, `hF`: `G.Ok`; `G.Keeps p t m D U N a₀`; `∀ (s : S), DataRule.IsRuleOn Set.univ
  (R s)`; `F.surplus (m s) = 0`
* `hs`, `hm`, `hv`: `G.ended s = false`; `0 < m s`; `R s = Constrained.marginRule p (t s) F (m s)`
* `G`: the play (implicit), with `hG`: its laws
* `p`, `t`, `m`, `D`, `U`, `N`, `a₀`: as in `ManyPlay.Keeps` (implicit), with `hK`: the properties
* `R`: the rule at each state (implicit), with `hR`: the laws of a rule
* `F`: the factors at the state (implicit), with `hF`: no surplus term
* `s`: a state (implicit), with `hs`: the play goes on, `hm`: its margin is positive, and `hv`: the
  rule there has the factors `F`

The result is the inequality. -/
theorem ManyPlay.margin_step [Fintype I] [DecidableEq I] {G : ManyPlay I S A} (hG : G.Ok) {p : I}
    {t : S → I → ℝ} {m : S → ℝ} {D : I → ℝ} {U : ℝ} {N : ℕ} {a₀ : S → A}
    (hK : G.Keeps p t m D U N a₀) {R : S → DataRule (ManyData I) A}
    (hR : ∀ s, (R s).IsRuleOn Set.univ) {F : Factors I} {s : S} (hF : F.surplus (m s) = 0)
    (hs : G.ended s = false) (hm : 0 < m s) (hv : R s = marginRule p (t s) F (m s)) :
    m s - meanShort (aimAt p (t s) (m s)) (marginRule p (t s) F (m s)) (G.menu s) (G.data s) p ≤
      (G.step R s).expect m := by
  have hme : IsMenu Set.univ (G.menu s) (G.data s) :=
    ⟨hG.ne_nil s hs, hG.nodup s hs, fun _ _ => Set.mem_univ _⟩
  have e : marginRule p (t s) F (m s) =
      (severalRule (aimAt p (t s) (m s)) (F.assist (m s)) (F.short (m s)) 0 :
        DataRule (ManyData I) A) := by rw [marginRule, hF]
  have h2 := mean_ge_short (aimAt p (t s) (m s)) (R := marginRule p (t s) F (m s))
    (e ▸ several_isRuleOn _ _ _) hme (fun a ha => by
      rw [e]
      exact (luceRule_axiomD3 (fun y _ => severalWeight_pos _ _ _ 0 y) _ _ hme a ha).le) p
  rw [show aimAt p (t s) (m s) p = m s from Function.update_self _ _ _] at h2
  refine h2.trans (le_of_eq ?_)
  rw [ManyPlay.step_mean hG hR hs, hv]
  exact congrArg List.sum (List.map_congr_left fun a ha => congrArg _ (hK.level s hs hm a ha))

/-- **One choice where nothing gives way**: the mean of the next margin is at least `(1 − C/K) m`.

* `I`, `S`, `A`: the constraints, the states, the actions (implicit)
* `[Fintype I]`, `[DecidableEq I]`: `I` is finite; equality in `I` can be decided
* `hα`, `h0`, `hβ`, `hs`: `0 ≤ α`; `0 < K`; `∀ (j : I), 0 ≤ β j`; `G.ended s = false`
* `hm`: `0 < m s`
* `hv`: `R s = Constrained.marginRule p (t s) (Constrained.stayFactors p α K β) (m s)`
* `G`, `hG`, `p`, `t`, `m`, `D`, `U`, `N`, `a₀`, `hK`, `R`, `hR`: as in `ManyPlay.margin_step`
* `α`, `K`, `β`: the numbers of the version at the state (implicit), with `hα`, `hβ`: not negative,
  `h0`: `K > 0`
* `s`: a state (implicit), with `hs`: the play goes on, `hm`: its margin is positive, and `hv`: the
  rule there is this version

The result is the inequality, with `C = othersCost p β D α U N`. -/
theorem ManyPlay.stay_step [Fintype I] [DecidableEq I] {G : ManyPlay I S A} (hG : G.Ok) {p : I}
    {t : S → I → ℝ} {m : S → ℝ} {D : I → ℝ} {U : ℝ} {N : ℕ} {a₀ : S → A}
    (hK : G.Keeps p t m D U N a₀) {R : S → DataRule (ManyData I) A}
    (hR : ∀ s, (R s).IsRuleOn Set.univ) {α K : ℝ} {β : I → ℝ} (hα : 0 ≤ α) (h0 : 0 < K)
    (hβ : ∀ j, 0 ≤ β j) {s : S} (hs : G.ended s = false) (hm : 0 < m s)
    (hv : R s = marginRule p (t s) (stayFactors p α K β) (m s)) :
    (1 - othersCost p β D α U N / K) * m s ≤ (G.step R s).expect m := by
  have h1 := ManyPlay.margin_step hG hK hR (F := stayFactors p α K β) rfl hs hm hv
  have h2 := stay_share p (t s) hα h0 hβ hm (hG.nodup s hs) (G.data s) (hK.mem s hs hm)
    (hK.keep s hs hm) (hK.assist s hs hm)
  have h3 := le_othersCost (α := α) (U := U) hβ (hK.short s hs hm)
    (List.length_pos_of_mem (hK.mem s hs hm)) (hK.card s hs hm)
  have h4 := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h3 h0.le) hm.le
  linarith

/-- **Where nothing gives way: the probability that the margin is never used up during `k` choices**
is at least `(1 − C/K)^k m/M`. What the robot does where the margin is used up is not read.

* `I`, `S`, `A`: the constraints, the states, the actions (implicit)
* `[Fintype I]`, `[DecidableEq I]`: `I` is finite; equality in `I` can be decided
* `hα`, `h0`, `hβ`, `hM`: `0 ≤ α`; `0 < K`; `∀ (j : I), 0 ≤ β j`; `∀ (s : S), m s ≤ M`
* `G`, `hG`, `p`, `t`, `m`, `D`, `U`, `N`, `a₀`, `hK`, `R`, `hR`: as in `ManyPlay.margin_step`
* `α`, `K`, `β`: the numbers of the version (implicit), with `hα`, `hβ`: not negative, `h0`: `K > 0`
* `hv`: the rule is this version at every state with a positive margin
* `hC0`, `hC`: the cost `C = othersCost p β D α U N` is not negative and at most `K`
* `M`: an upper bound of the margin (implicit), with `hM`
* `k`, `s`: the number of choices and the present state

The result is the inequality. -/
theorem ManyPlay.stay_play [Fintype I] [DecidableEq I] {G : ManyPlay I S A} (hG : G.Ok) {p : I}
    {t : S → I → ℝ} {m : S → ℝ} {D : I → ℝ} {U : ℝ} {N : ℕ} {a₀ : S → A}
    (hK : G.Keeps p t m D U N a₀) {R : S → DataRule (ManyData I) A}
    (hR : ∀ s, (R s).IsRuleOn Set.univ) {α K : ℝ} {β : I → ℝ} (hα : 0 ≤ α) (h0 : 0 < K)
    (hβ : ∀ j, 0 ≤ β j) (hv : ∀ s, G.ended s = false → 0 < m s →
      R s = marginRule p (t s) (stayFactors p α K β) (m s))
    (hC0 : 0 ≤ othersCost p β D α U N) (hC : othersCost p β D α U N ≤ K) {M : ℝ}
    (hM : ∀ s, m s ≤ M) (k : ℕ) (s : S) :
    (1 - othersCost p β D α U N / K) ^ k * m s ≤ M * staysOf G.ended (G.step R) m k s := by
  have h1 := staysOf_ge (fun _ hs => ManyPlay.step_isProb hG hR hs) le_rfl
    (div_nonneg hC0 h0.le) (div_le_one_of_le₀ hC h0.le) hM (fun s hs hm => by
      have := ManyPlay.stay_step hG hK hR hα h0 hβ hs hm (hv s hs hm)
      linarith) k s
  simpa using h1

/-- **Where nothing gives way: the margin is never used up, for ever.** The number `K` may depend on
the state, and `B(s)` bounds the sum of the shares `C/K` along every path that starts at `s`.

* `I`, `S`, `A`: the constraints, the states, the actions (implicit)
* `[Fintype I]`, `[DecidableEq I]`: `I` is finite; equality in `I` can be decided
* `hα`, `h0`, `hβ`, `hB0`: `0 ≤ α`; `∀ (s : S), 0 < K s`; `∀ (j : I), 0 ≤ β j`; `∀ (s : S), 0 ≤ B s`
* `hB1`, `hM`, `hm`: `∀ (s : S), B s ≤ 1`; `∀ (s : S), m s ≤ M`; `0 < m s`
* `hB`: `∀ (s : S), G.ended s = false → ∀ (s' : S), (G.step R s).Charges s' → Constrained.othersCost
  p β D α U N / K s + B s' ≤ B s`
* `G`, `hG`, `p`, `t`, `m`, `D`, `U`, `N`, `a₀`, `hK`, `R`, `hR`: as in `ManyPlay.margin_step`
* `α`, `K`, `β`: the numbers of the version, `K` at each state (implicit), with `hα`, `hβ`: not
  negative, `h0`: `K > 0`
* `hv`: the rule is this version at every state with a positive margin
* `hC0`: the cost `C = othersCost p β D α U N` is not negative
* `B`: the budgets (implicit), with `hB0`, `hB1`: between 0 and 1, and `hB`: the share of a step and
  the budget at any next state are together at most the budget at the state
* `M`: an upper bound of the margin (implicit), with `hM`
* `k`: the number of choices, which the bound does not read
* `s`: the present state (implicit), with `hm`: its margin is positive

The result is `(1 − B) m ≤ M · (the probability)`. -/
theorem ManyPlay.stay_forever [Fintype I] [DecidableEq I] {G : ManyPlay I S A} (hG : G.Ok) {p : I}
    {t : S → I → ℝ} {m : S → ℝ} {D : I → ℝ} {U : ℝ} {N : ℕ} {a₀ : S → A}
    (hK : G.Keeps p t m D U N a₀) {R : S → DataRule (ManyData I) A}
    (hR : ∀ s, (R s).IsRuleOn Set.univ) {α : ℝ} {K : S → ℝ} {β : I → ℝ} (hα : 0 ≤ α)
    (h0 : ∀ s, 0 < K s) (hβ : ∀ j, 0 ≤ β j) (hv : ∀ s, G.ended s = false → 0 < m s →
      R s = marginRule p (t s) (stayFactors p α (K s) β) (m s))
    (hC0 : 0 ≤ othersCost p β D α U N) {B : S → ℝ} (hB0 : ∀ s, 0 ≤ B s) (hB1 : ∀ s, B s ≤ 1)
    (hB : ∀ s, G.ended s = false → ∀ s', (G.step R s).Charges s' →
      othersCost p β D α U N / K s + B s' ≤ B s) {M : ℝ} (hM : ∀ s, m s ≤ M) (k : ℕ) {s : S}
    (hm : 0 < m s) : (1 - B s) * m s ≤ M * staysOf G.ended (G.step R) m k s :=
  staysOf_budget (fun _ hs => ManyPlay.step_isProb hG hR hs) (fun s => div_nonneg hC0 (h0 s).le)
    hB0 hB1 hB hM
    (fun s hs hm => ManyPlay.stay_step hG hK hR hα (h0 s) hβ hs hm (hv s hs hm)) k s hm

/-- **How strong the penalty must be in a play of bounded length.** If at most `n` choices can
follow from any state, then `K ≥ n C/ε` keeps the margin from being used up with probability at
least `(1 − ε) m/M`.

* `I`, `S`, `A`: the constraints, the states, the actions (implicit)
* `[Fintype I]`, `[DecidableEq I]`: `I` is finite; equality in `I` can be decided
* `h0`, `hn`, `hε`, `hnK`: `0 < K`; `∀ (s : S), len s ≤ n`; `ε ≤ 1`; `↑n * Constrained.othersCost p
  β D α U N ≤ ε * K`
* `hl`: `∀ (s : S), G.ended s = false → ∀ (s' : S), (G.step R s).Charges s' → len s' + 1 ≤ len s`
* `G`, `hG`, `p`, `t`, `m`, `D`, `U`, `N`, `a₀`, `hK`, `R`, `hR`, `α`, `β`, `hα`, `hβ`, `hC0`, `M`,
  `hM`, `k`, `s`, `hm`: as in `ManyPlay.stay_forever`
* `K`: the number of the version (implicit), with `h0`: `K > 0`
* `hv`: the rule is this version at every state with a positive margin
* `len`: a bound of the number of choices that can follow (implicit), with `hl`: it falls by at
  least one with every choice, and `n`, `hn`: it is at most `n`
* `ε`: a number (implicit), with `hε`: at most 1, and `hnK`: `n C ≤ ε K`

The result is `(1 − ε) m ≤ M · (the probability)`. -/
theorem ManyPlay.stay_length [Fintype I] [DecidableEq I] {G : ManyPlay I S A} (hG : G.Ok) {p : I}
    {t : S → I → ℝ} {m : S → ℝ} {D : I → ℝ} {U : ℝ} {N : ℕ} {a₀ : S → A}
    (hK : G.Keeps p t m D U N a₀) {R : S → DataRule (ManyData I) A}
    (hR : ∀ s, (R s).IsRuleOn Set.univ) {α K : ℝ} {β : I → ℝ} (hα : 0 ≤ α) (h0 : 0 < K)
    (hβ : ∀ j, 0 ≤ β j) (hv : ∀ s, G.ended s = false → 0 < m s →
      R s = marginRule p (t s) (stayFactors p α K β) (m s))
    (hC0 : 0 ≤ othersCost p β D α U N) {len : S → ℕ}
    (hl : ∀ s, G.ended s = false → ∀ s', (G.step R s).Charges s' → len s' + 1 ≤ len s) {n : ℕ}
    (hn : ∀ s, len s ≤ n) {ε : ℝ} (hε : ε ≤ 1) (hnK : n * othersCost p β D α U N ≤ ε * K) {M : ℝ}
    (hM : ∀ s, m s ≤ M) (k : ℕ) {s : S} (hm : 0 < m s) :
    (1 - ε) * m s ≤ M * staysOf G.ended (G.step R) m k s := by
  have hq : 0 ≤ othersCost p β D α U N / K := div_nonneg hC0 h0.le
  have hle : ∀ s, (len s : ℝ) * (othersCost p β D α U N / K) ≤ ε := fun s => by
    refine (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (hn s)) hq).trans ?_
    rw [← mul_div_assoc, div_le_iff₀ h0]
    exact hnK
  have h1 := ManyPlay.stay_forever hG hK hR hα (fun _ => h0) hβ hv hC0
    (B := fun s => len s * (othersCost p β D α U N / K))
    (fun s => mul_nonneg (Nat.cast_nonneg _) hq) (fun s => (hle s).trans hε) (fun s hs s' hs' => by
      have : ((len s' + 1 : ℕ) : ℝ) ≤ len s := Nat.cast_le.2 (hl s hs s' hs')
      push_cast at this
      nlinarith [mul_le_mul_of_nonneg_right this hq]) hM k hm
  exact (mul_le_mul_of_nonneg_right (by linarith [hle s]) hm.le).trans h1

/-- **Where everything but long-term power gives way: the probability that the margin is never used
up during `k` choices** is at least `((1 − C/K)^k (m + e) − e)/M`, although the penalty is finite.

* `I`, `S`, `A`: the constraints, the states, the actions (implicit)
* `[Fintype I]`, `[DecidableEq I]`: `I` is finite; equality in `I` can be decided
* `hD`, `hU`, `hN`, `hα`: `∀ (j : I), 0 ≤ D j`; `0 ≤ U`; `1 ≤ N`; `0 ≤ α`
* `h0`, `hh`, `he`, `hβ`: `0 < K`; `0 < h`; `0 < e`; `∀ (j : I), 0 ≤ β j`
* `hM`: `∀ (s : S), m s ≤ M`
* `G`, `hG`, `p`, `t`, `m`, `D`, `U`, `N`, `a₀`, `hK`, `R`, `hR`: as in `ManyPlay.margin_step`, with
  `hD`, `hU`: the bounds `D` and `U` are not negative
* `α`, `K`, `h`, `e`, `β`: the numbers of the version (implicit), with `hα`, `hβ`: not negative,
  `h0`, `hh`, `he`: positive
* `hv`: the rule is this version at every state with a positive margin
* `hC`: the cost `C = othersCost p β D α U N` is at most `K`; `hN`: `N ≥ 1`
* `M`: an upper bound of the margin (implicit), with `hM`
* `k`, `s`: the number of choices and the present state

The result is the inequality. -/
theorem ManyPlay.yield_play [Fintype I] [DecidableEq I] {G : ManyPlay I S A} (hG : G.Ok) {p : I}
    {t : S → I → ℝ} {m : S → ℝ} {D : I → ℝ} (hD : ∀ j, 0 ≤ D j) {U : ℝ} (hU : 0 ≤ U) {N : ℕ}
    (hN : 1 ≤ N) {a₀ : S → A} (hK : G.Keeps p t m D U N a₀) {R : S → DataRule (ManyData I) A}
    (hR : ∀ s, (R s).IsRuleOn Set.univ) {α K h e : ℝ} {β : I → ℝ} (hα : 0 ≤ α) (h0 : 0 < K)
    (hh : 0 < h) (he : 0 < e) (hβ : ∀ j, 0 ≤ β j) (hv : ∀ s, G.ended s = false → 0 < m s →
      R s = marginRule p (t s) (yieldFactors p α K h e β) (m s))
    (hC : othersCost p β D α U N ≤ K) {M : ℝ} (hM : ∀ s, m s ≤ M) (k : ℕ) (s : S) :
    (1 - othersCost p β D α U N / K) ^ k * (m s + e) - e ≤
      M * staysOf G.ended (G.step R) m k s := by
  have hX : 0 ≤ ∑ j ∈ Finset.univ.erase p, β j * D j + α * U :=
    add_nonneg (Finset.sum_nonneg fun j _ => mul_nonneg (hβ j) (hD j)) (mul_nonneg hα hU)
  have hL : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast hN)
  have hC0 : 0 ≤ othersCost p β D α U N := add_nonneg hX hL
  refine staysOf_ge (fun _ hs => ManyPlay.step_isProb hG hR hs) he.le (div_nonneg hC0 h0.le)
    (div_le_one_of_le₀ hC h0.le) hM (fun s hs hm => ?_) k s
  have h1 := ManyPlay.margin_step hG hK hR (F := yieldFactors p α K h e β) rfl hs hm (hv s hs hm)
  have h2 := yield_share (e := e) p (t s) hα h0 hh hβ hm (hG.nodup s hs) (G.data s)
    (hK.mem s hs hm) (hK.keep s hs hm) (hK.assist s hs hm)
  -- the weight `min(1, m/h)` is at most 1
  have h3 := le_othersCost (α := α) (U := U) hβ (hK.short s hs hm)
    (List.length_pos_of_mem (hK.mem s hs hm)) (hK.card s hs hm)
  have h5 : 0 ≤ ∑ j ∈ Finset.univ.erase p, β j * shortfall (t s j) ((G.data s (a₀ s)).1 j) +
      α * U :=
    add_nonneg (Finset.sum_nonneg fun j _ => mul_nonneg (hβ j) (le_max_left _ _)) (mul_nonneg hα hU)
  have h6 := mul_le_of_le_one_left h5 (min_le_left 1 (m s / h))
  have h7 : (min 1 (m s / h) * (∑ j ∈ Finset.univ.erase p, β j *
      shortfall (t s j) ((G.data s (a₀ s)).1 j) + α * U) + Real.log (G.menu s).length) / K ≤
        othersCost p β D α U N / K := div_le_div_of_nonneg_right (by linarith) h0.le
  have h8 : max (m s) e ≤ m s + e := max_le (by linarith) (by linarith)
  have h9 := (mul_le_mul_of_nonneg_left h7 (hm.le.trans (le_max_left _ e))).trans
    (mul_le_mul_of_nonneg_right h8 (div_nonneg hC0 h0.le))
  linarith

end SafeAgents.Constrained
