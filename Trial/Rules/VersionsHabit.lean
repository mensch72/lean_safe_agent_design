import SafeAgents.Rules.StepRule

/-!
# A soft rule applied again and again, from any habits

A soft rule that is computed state by state (`StepRule`) is an equation for the robot's behaviour,
since its scores read the behaviour that it gives. One can also start from some given behaviour,
the robot's *habits*: compute the scores under them, let the rule give a new behaviour, compute the
scores under the new one, and so on. This file says where this leads.

* **`StepRule.applied`**: the rule applied once to a behaviour. `applied_iff`: a behaviour is given
  back if and only if it follows the rule.
* **`StepRule.habits_end`**: if the scores read later choices only, the rule applied again and again
  reaches, from any habits, the one behaviour that follows the rule, and stays there. A state is
  settled after as many steps as its rank plus 1. **`StepRule.habits_end_finite`**: with finitely
  many states one number of steps is enough for all of them.
* **`chain_needs_all`**: this number of steps cannot be lowered in general, and with infinitely many
  states no number of steps may be enough for all of them at once (the example `chainRule`).

The rules of the project are treated in `Trial/Rules/VersionsHabitRules.lean`.
-/

namespace SafeAgents.Constrained

variable {X A : Type}

namespace StepRule

variable (R : StepRule X A)

/-! ### The rule applied once -/

open Classical in
/-- **The rule applied once to given habits.** The scores are computed under the habits, and at
every state where the robot chooses, the new behaviour takes the actions of the menu with
probabilities proportional to `exp` of these scores. Elsewhere nothing changes.

* `X`, `A`: the states, the actions (implicit)
* `R`: the rule
* `p`: the habits: a probability for every state and action
* `s`: the state

The result is the new law at the state. -/
noncomputable def applied (p : X → A → ℝ) (s : X) : A → ℝ :=
  if R.moves s then (boltz (R.menu s) (R.score p s)).toFinsupp else p s

variable {R}

/-- The new law at a state where the robot chooses.

* `X`, `A`: the states, the actions (implicit)
* `R`: the rule (implicit)
* `p`: the habits
* `s`, `hs`: a state where the robot chooses

The result is an equation: the law is the soft choice for the scores under the habits. -/
theorem applied_move (p : X → A → ℝ) {s : X} (hs : R.moves s) :
    R.applied p s = (boltz (R.menu s) (R.score p s)).toFinsupp := ite_eq_left hs

/-- Where the robot does not choose, nothing changes.

* `X`, `A`: the states, the actions (implicit)
* `R`: the rule (implicit)
* `p`: the habits
* `s`, `hs`: a state where the robot does not choose

The result is an equation. -/
theorem applied_rest (p : X → A → ℝ) {s : X} (hs : ¬ R.moves s) : R.applied p s = p s :=
  ite_eq_right hs

/-- **The new behaviour gives laws on the menus**, whatever the habits are.

* `X`, `A`: the states, the actions (implicit)
* `R`: the rule (implicit)
* `h0`, `h1`: the menus are not empty and name no action twice
* `p`: the habits; any weights

The result is `R.Laws (R.applied p)`. -/
theorem applied_laws (h0 : ∀ s, R.moves s → R.menu s ≠ [])
    (h1 : ∀ s, R.moves s → (R.menu s).Nodup) (p : X → A → ℝ) : R.Laws (R.applied p) :=
  fun s hs => by
    rw [applied_move p hs]
    exact boltz_mem (h0 s hs) (h1 s hs) _

/-- **A behaviour is given back if and only if it follows the rule.**

* `X`, `A`: the states, the actions (implicit)
* `R`: the rule (implicit)
* `h0`, `h1`: the menus are not empty and name no action twice
* `p`: the behaviour

The result is an equivalence. -/
theorem applied_iff (h0 : ∀ s, R.moves s → R.menu s ≠ [])
    (h1 : ∀ s, R.moves s → (R.menu s).Nodup) (p : X → A → ℝ) : R.applied p = p ↔ R.Follows p := by
  constructor
  · intro h s hs
    refine ⟨h ▸ applied_laws h0 h1 p s hs, fun a ha => ?_⟩
    conv_lhs => rw [← h, applied_move p hs]
    exact boltz_apply (h1 s hs) _ ha
  · intro h
    funext s
    by_cases hs : R.moves s
    · rw [applied_move p hs]
      refine lawsOn_ext (boltz_mem (h0 s hs) (h1 s hs) _) (h s hs).1 fun a ha => ?_
      rw [boltz_apply (h1 s hs) _ ha, (h s hs).2 a ha]
    · exact applied_rest p hs

/-- Applied again and again, the rule keeps giving laws on the menus.

* `X`, `A`: the states, the actions (implicit)
* `R`: the rule (implicit)
* `h0`, `h1`: the menus are not empty and name no action twice
* `p`, `hp`: the habits, laws on the menus
* `k`: how often the rule is applied

The result is `R.Laws` for the behaviour after `k` steps. -/
theorem iterate_laws (h0 : ∀ s, R.moves s → R.menu s ≠ [])
    (h1 : ∀ s, R.moves s → (R.menu s).Nodup) {p : X → A → ℝ} (hp : R.Laws p) :
    ∀ k, R.Laws (R.applied^[k] p)
  | 0 => hp
  | k + 1 => by
    rw [Function.iterate_succ_apply']
    exact applied_laws h0 h1 _

/-! ### Applied again and again -/

/-- **After `k` steps every state of rank below `k` is settled.**

* `X`, `A`: the states, the actions (implicit)
* `R`: the rule (implicit)
* `h0`, `h1`: the menus are not empty and name no action twice
* `h`: the scores read later choices only
* `q`, `hq`: a behaviour that follows the rule
* `p`, `hp`: the habits, laws on the menus
* `k`: how often the rule is applied
* `s`, `hs`, `hk`: a state of rank below `k` where the robot chooses

The result is that the behaviour after `k` steps has the law of `q` at the state. -/
theorem iterate_settles (h0 : ∀ s, R.moves s → R.menu s ≠ [])
    (h1 : ∀ s, R.moves s → (R.menu s).Nodup)
    (h : ∀ p p', R.Laws p → R.Laws p' → ∀ s, R.moves s → R.SameLater p p' s →
      ∀ a ∈ R.menu s, R.score p s a = R.score p' s a) {q : X → A → ℝ} (hq : R.Follows q)
    {p : X → A → ℝ} (hp : R.Laws p) (k : ℕ) :
    ∀ s, R.moves s → R.rank s < k → R.applied^[k] p s = q s := by
  induction k with
  | zero => exact fun s _ hk => absurd hk (Nat.not_lt_zero _)
  | succ k ih =>
    intro s hs hk
    have e : ∀ a ∈ R.menu s, R.score (R.applied^[k] p) s a = R.score q s a :=
      h _ _ (iterate_laws h0 h1 hp k) hq.laws s hs fun s' hs' h' =>
        ih s' hs' (h'.trans_le (Nat.le_of_lt_succ hk))
    rw [Function.iterate_succ_apply', applied_move _ hs]
    refine lawsOn_ext (boltz_mem (h0 s hs) (h1 s hs) _) (hq s hs).1 fun a ha => ?_
    rw [boltz_apply (h1 s hs) _ ha, (hq s hs).2 a ha, e a ha]
    exact congrArg (fun z => _ / z) (congrArg List.sum (List.map_congr_left fun c hc => by
      rw [e c hc]))

/-- **From any habits to the behaviour that fits its own consequences.** If the scores read later
choices only, there is one behaviour that follows the rule, and the rule applied again and again
ends at it, from whatever habits it starts.

* `X`, `A`: the states, the actions (implicit); there may be infinitely many
* `R`: the rule (implicit)
* `h0`, `h1`: the menus are not empty and name no action twice
* `h`: the scores read later choices only

The result is a behaviour `q` that follows the rule. For all habits `p` that give laws on the menus,
at every state where the robot chooses, the behaviour after `k` steps is `q` as soon as `k` is
greater than the rank of the state. -/
theorem habits_end (h0 : ∀ s, R.moves s → R.menu s ≠ [])
    (h1 : ∀ s, R.moves s → (R.menu s).Nodup)
    (h : ∀ p p', R.Laws p → R.Laws p' → ∀ s, R.moves s → R.SameLater p p' s →
      ∀ a ∈ R.menu s, R.score p s a = R.score p' s a) :
    ∃ q, R.Follows q ∧ ∀ p, R.Laws p → ∀ s, R.moves s → ∀ k, R.rank s < k →
      R.applied^[k] p s = q s := by
  obtain ⟨q, hq, -⟩ := exactly_one h0 h1 h
  exact ⟨q, hq, fun p hp s hs k hk => iterate_settles h0 h1 h hq hp k s hs hk⟩

/-- **With finitely many states, finitely many steps are enough for all of them at once.** The
number of steps does not depend on the habits.

* `X`, `A`: the states, the actions (implicit)
* `[Finite X]`: finitely many states
* `R`: the rule (implicit)
* `h0`, `h1`: the menus are not empty and name no action twice
* `h`: the scores read later choices only

The result is a behaviour `q` that follows the rule and a number `K` of steps. From all habits that
give laws on the menus, the behaviour after `K` or more steps is `q` wherever the robot chooses. -/
theorem habits_end_finite [Finite X] (h0 : ∀ s, R.moves s → R.menu s ≠ [])
    (h1 : ∀ s, R.moves s → (R.menu s).Nodup)
    (h : ∀ p p', R.Laws p → R.Laws p' → ∀ s, R.moves s → R.SameLater p p' s →
      ∀ a ∈ R.menu s, R.score p s a = R.score p' s a) :
    ∃ q, R.Follows q ∧ ∃ K : ℕ, ∀ p, R.Laws p → ∀ k, K ≤ k → ∀ s, R.moves s →
      R.applied^[k] p s = q s := by
  obtain ⟨q, hq, hk⟩ := habits_end h0 h1 h
  obtain ⟨K, hK⟩ := (Set.finite_range R.rank).bddAbove
  exact ⟨q, hq, K + 1, fun p hp k hk' s hs =>
    hk p hp s hs k ((Nat.lt_succ_of_le (hK ⟨s, rfl⟩)).trans_le hk')⟩

end StepRule

/-! ### The number of steps cannot be lowered -/

/-- **A chain of choices, each about the next one.** The states are the numbers, counted from the
end of the play. In each state the robot says yes or no. The score of yes is the chance with which
the robot will say yes in the next state, and 1 in the last one; the score of no is 0.

The result is a rule that is computed state by state. -/
noncomputable def chainRule : StepRule ℕ Bool where
  rank n := n
  moves _ := True
  menu _ := [true, false]
  score p n a := if a then Nat.casesOn n 1 fun m => p m true else 0

/-- The chance of an action with the score `x` beside one with the score 0.

* `x`: the score

The result is `exp x / (exp x + 1)`. -/
noncomputable def yesChance (x : ℝ) : ℝ := Real.exp x / (Real.exp x + 1)

/-- Different scores give different chances.

The result is that `yesChance` is injective. -/
theorem yesChance_injective : Function.Injective yesChance := by
  intro x y h
  have hx := Real.exp_pos x
  have hy := Real.exp_pos y
  unfold yesChance at h
  rw [div_eq_div_iff (by positivity) (by positivity)] at h
  exact Real.exp_injective (by linarith)

/-- The rule of the chain applied once.

* `p`: the habits
* `n`: the state

The result is the new chance of yes in the last state of a play, and in the state before `n`. -/
theorem chain_applied (p : ℕ → Bool → ℝ) (n : ℕ) :
    chainRule.applied p 0 true = yesChance 1 ∧
      chainRule.applied p (n + 1) true = yesChance (p n true) := by
  have key : ∀ m, chainRule.applied p m true = yesChance (chainRule.score p m true) := fun m => by
    rw [StepRule.applied_move p (R := chainRule) trivial]
    refine (boltz_apply (by decide : [true, false].Nodup) _ (by decide)).trans ?_
    show _ / (Real.exp _ + (Real.exp 0 + 0)) = _
    rw [Real.exp_zero, add_zero]
    rfl
  exact ⟨key 0, key (n + 1)⟩

/-- **The number of steps cannot be lowered.** In the chain, the scores read later choices only.
From the habit to say yes with probability 1/2 everywhere, the state of rank `k` is not settled
after `k` steps, for every `k`. So a chain with `N` choices needs `N` steps, and for the endless
list of states no number of steps is enough.

The result is that the scores read later choices only, and habits that give laws on the menus and
differ after `k` steps, in the state of rank `k`, from every behaviour that follows the rule. -/
theorem chain_needs_all :
    (∀ p p' : ℕ → Bool → ℝ, ∀ n, chainRule.SameLater p p' n →
      ∀ a, chainRule.score p n a = chainRule.score p' n a) ∧
    ∃ p, chainRule.Laws p ∧ ∀ q, chainRule.Follows q → ∀ k, chainRule.applied^[k] p k ≠ q k := by
  refine ⟨fun p p' n h a => ?_, fun _ _ => 1 / 2, fun n _ => ⟨fun _ => by norm_num, fun a ha => ?_,
    ?_⟩, fun q hq k h => ?_⟩
  · cases a with
    | false => rfl
    | true =>
      cases n with
      | zero => rfl
      | succ m => exact congrFun (h m trivial (Nat.lt_succ_self m)) true
  · refine absurd ?_ ha
    show a ∈ [true, false]
    cases a <;> decide
  · show (1 / 2 : ℝ) + (1 / 2 + 0) = 1
    norm_num
  · have hq' : chainRule.applied q = q :=
      (StepRule.applied_iff (fun _ _ => List.cons_ne_nil _ _) (fun _ _ => by
        show [true, false].Nodup
        decide) q).2 hq
    -- the chance of yes in the fitting behaviour, and in the habits after `k` steps
    have e1 : ∀ n, q n true = yesChance^[n] (yesChance 1) := fun n => by
      induction n with
      | zero => exact (congrFun (congrFun hq' 0) true).symm.trans (chain_applied q 0).1
      | succ n ih =>
        rw [Function.iterate_succ_apply', ← ih]
        exact (congrFun (congrFun hq' (n + 1)) true).symm.trans (chain_applied q n).2
    have e2 : ∀ k j, chainRule.applied^[k] (fun _ _ => 1 / 2) (k + j) true =
        yesChance^[k] (1 / 2) := fun k => by
      induction k with
      | zero => exact fun _ => rfl
      | succ k ih =>
        intro j
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih j,
          show k + 1 + j = k + j + 1 by omega]
        exact (chain_applied _ (k + j)).2
    have e3 := (e2 k 0).symm.trans ((congrFun h true).trans (e1 k))
    have e4 : (1 / 2 : ℝ) = Real.exp 1 / (Real.exp 1 + 1) := yesChance_injective.iterate k e3
    have h5 := Real.exp_one_gt_d9
    rw [eq_div_iff (by positivity)] at e4
    linarith

end SafeAgents.Constrained
