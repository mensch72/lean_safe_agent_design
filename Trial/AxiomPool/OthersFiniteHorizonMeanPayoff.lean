import Trial.AxiomPool.OthersTwoStateMeanPayoff

/-!
# Finite-horizon backward induction on finite turn-based mean-payoff arenas

This file develops the finite-horizon theory of deterministic turn-based
zero-sum games on the finite arenas of
`Trial/AxiomPool/OthersMeanPayoff.lean`.

We define `horizonValue G n s`, the optimal total reward of the next `n`
moves starting from `s`, recursively by backward induction:
`horizonValue G 0 = 0` and `horizonValue G (n+1) = G.bellman 1 (horizonValue G n)`.
Because the discount factor `1` is allowed in the Bellman operator, this is
exactly the `n`-step total-reward game.

A strategy is time-dependent: `σ h s` is the action prescribed at state `s`
when `h` moves remain.  We prove finite-horizon determinacy: the greedy
strategy for Max guarantees at least `horizonValue G n s` against every valid
Min strategy, the greedy strategy for Min guarantees at most `horizonValue G n s`
against every valid Max strategy, and when both play greedily the payoff is
exactly `horizonValue G n s`.
-/

namespace SafeAgents.Others.FiniteHorizonMeanPayoff

open Finset
open scoped BigOperators

open SafeAgents.Others.MeanPayoff

section General

variable {S A : Type*} [Fintype S] [Fintype A]

/-! ## Finite-horizon values -/

/-- The optimal total reward of the next `n` moves in the arena `G`. -/
noncomputable def horizonValue (G : Arena S A) : ℕ → S → ℝ
  | 0 => fun _ => 0
  | n + 1 => G.bellman (1 : ℝ) (horizonValue G n)

@[simp] theorem horizonValue_zero (G : Arena S A) :
    horizonValue G 0 = fun _ => 0 := rfl

theorem horizonValue_succ (G : Arena S A) (n : ℕ) :
    horizonValue G (n + 1) = G.bellman (1 : ℝ) (horizonValue G n) := rfl

theorem horizonValue_succ_apply (G : Arena S A) (n : ℕ) (s : S) :
    horizonValue G (n + 1) s = G.bellman (1 : ℝ) (horizonValue G n) s :=
  congrFun (horizonValue_succ G n) s

theorem horizonValue_succ_of_max (G : Arena S A) (n : ℕ) {s : S}
    (hs : G.owner s = .max) :
    horizonValue G (n + 1) s =
      (G.actions s).sup' (G.actions_nonempty s)
        (fun a => G.reward s a + horizonValue G n (G.step s a)) := by
  have hfun : (fun a => G.reward s a + horizonValue G n (G.step s a))
      = G.table (1 : ℝ) (horizonValue G n) s := by
    funext a
    simp [Arena.table]
  rw [hfun, horizonValue_succ, G.bellman_max _ _ hs]

theorem horizonValue_succ_of_min (G : Arena S A) (n : ℕ) {s : S}
    (hs : G.owner s = .min) :
    horizonValue G (n + 1) s =
      (G.actions s).inf' (G.actions_nonempty s)
        (fun a => G.reward s a + horizonValue G n (G.step s a)) := by
  have hfun : (fun a => G.reward s a + horizonValue G n (G.step s a))
      = G.table (1 : ℝ) (horizonValue G n) s := by
    funext a
    simp [Arena.table]
  rw [hfun, horizonValue_succ, G.bellman_min _ _ hs]

/-! ## Time-dependent strategies and greedy choices -/

/-- A time-dependent strategy prescribes an action at every state and every
remaining horizon.  `IsStrategy` asks for the prescribed action to be valid
everywhere; this is stronger than needed at states owned by the other player
but is never restrictive because every state has a valid action. -/
def IsStrategy (G : Arena S A) (σ : ℕ → S → A) : Prop :=
  ∀ h s, G.valid s (σ h s)

/-- The action taken at state `s` with `h` moves remaining when Max uses `σ`
and Min uses `τ`. -/
noncomputable def profileAction (G : Arena S A) (σ τ : ℕ → S → A) (h : ℕ) (s : S) : A :=
  if G.owner s = .max then σ h s else τ h s

/-- Total reward over the next `n` moves starting from `s`, with `σ` and `τ`
playing according to the remaining horizon. -/
noncomputable def rewardSum (G : Arena S A) (σ τ : ℕ → S → A) : ℕ → S → ℝ
  | 0, _ => 0
  | n + 1, s =>
      G.reward s (profileAction G σ τ (n + 1) s) +
        rewardSum G σ τ n (G.step s (profileAction G σ τ (n + 1) s))

@[simp] theorem rewardSum_zero (G : Arena S A) (σ τ : ℕ → S → A) (s : S) :
    rewardSum G σ τ 0 s = 0 := rfl

theorem rewardSum_succ (G : Arena S A) (σ τ : ℕ → S → A) (n : ℕ) (s : S) :
    rewardSum G σ τ (n + 1) s =
      G.reward s (profileAction G σ τ (n + 1) s) +
        rewardSum G σ τ n (G.step s (profileAction G σ τ (n + 1) s)) := rfl

/-- At a Max state `greedyMaxAction G V s` is a valid action attaining the
supremum in the Bellman operator with continuation value `V`; at a Min state
it is an arbitrary valid action. -/
noncomputable def greedyMaxAction (G : Arena S A) (V : S → ℝ) (s : S) : A :=
  if G.owner s = .max then
    Classical.choose (Finset.exists_mem_eq_sup' (G.actions_nonempty s)
      (G.table (1 : ℝ) V s))
  else
    Classical.choose (G.exists_valid s)

theorem greedyMaxAction_valid (G : Arena S A) (V : S → ℝ) (s : S) :
    G.valid s (greedyMaxAction G V s) := by
  classical
  by_cases hs : G.owner s = .max
  · rw [greedyMaxAction, if_pos hs]
    exact G.mem_actions.mp
      (Classical.choose_spec (Finset.exists_mem_eq_sup' (G.actions_nonempty s)
        (G.table (1 : ℝ) V s))).1
  · rw [greedyMaxAction, if_neg hs]
    exact Classical.choose_spec (G.exists_valid s)

theorem greedyMaxAction_table_eq (G : Arena S A) (V : S → ℝ) {s : S}
    (hs : G.owner s = .max) :
    G.table (1 : ℝ) V s (greedyMaxAction G V s) = G.bellman (1 : ℝ) V s := by
  classical
  rw [G.bellman_max _ _ hs]
  unfold greedyMaxAction
  rw [if_pos hs]
  exact (Classical.choose_spec (Finset.exists_mem_eq_sup' (G.actions_nonempty s)
    (G.table (1 : ℝ) V s))).2.symm

/-- The dual greedy choice for Min: at a Min state it attains the infimum,
and at a Max state it is an arbitrary valid action. -/
noncomputable def greedyMinAction (G : Arena S A) (V : S → ℝ) (s : S) : A :=
  if G.owner s = .min then
    Classical.choose (Finset.exists_mem_eq_inf' (G.actions_nonempty s)
      (G.table (1 : ℝ) V s))
  else
    Classical.choose (G.exists_valid s)

theorem greedyMinAction_valid (G : Arena S A) (V : S → ℝ) (s : S) :
    G.valid s (greedyMinAction G V s) := by
  classical
  by_cases hs : G.owner s = .min
  · rw [greedyMinAction, if_pos hs]
    exact G.mem_actions.mp
      (Classical.choose_spec (Finset.exists_mem_eq_inf' (G.actions_nonempty s)
        (G.table (1 : ℝ) V s))).1
  · rw [greedyMinAction, if_neg hs]
    exact Classical.choose_spec (G.exists_valid s)

theorem greedyMinAction_table_eq (G : Arena S A) (V : S → ℝ) {s : S}
    (hs : G.owner s = .min) :
    G.table (1 : ℝ) V s (greedyMinAction G V s) = G.bellman (1 : ℝ) V s := by
  classical
  rw [G.bellman_min _ _ hs]
  unfold greedyMinAction
  rw [if_pos hs]
  exact (Classical.choose_spec (Finset.exists_mem_eq_inf' (G.actions_nonempty s)
    (G.table (1 : ℝ) V s))).2.symm

/-- The greedy Max strategy: with `h + 1` moves remaining, choose an action
attaining the supremum for the continuation value of the remaining `h` moves. -/
noncomputable def greedyMaxStrategy (G : Arena S A) : ℕ → S → A
  | 0 => fun s => Classical.choose (G.exists_valid s)
  | h + 1 => fun s => greedyMaxAction G (horizonValue G h) s

theorem greedyMaxStrategy_valid (G : Arena S A) :
    IsStrategy G (greedyMaxStrategy G) := by
  intro h s
  cases h with
  | zero => exact Classical.choose_spec (G.exists_valid s)
  | succ h => exact greedyMaxAction_valid G (horizonValue G h) s

/-- The greedy Min strategy. -/
noncomputable def greedyMinStrategy (G : Arena S A) : ℕ → S → A
  | 0 => fun s => Classical.choose (G.exists_valid s)
  | h + 1 => fun s => greedyMinAction G (horizonValue G h) s

theorem greedyMinStrategy_valid (G : Arena S A) :
    IsStrategy G (greedyMinStrategy G) := by
  intro h s
  cases h with
  | zero => exact Classical.choose_spec (G.exists_valid s)
  | succ h => exact greedyMinAction_valid G (horizonValue G h) s

/-! ## Finite-horizon determinacy -/

/-- The greedy Max strategy guarantees at least the backward-induction value
against every valid Min strategy. -/
theorem horizonValue_le_rewardSum_greedyMax (G : Arena S A)
    (n : ℕ) (s : S) (τ : ℕ → S → A) (hτ : IsStrategy G τ) :
    horizonValue G n s ≤ rewardSum G (greedyMaxStrategy G) τ n s := by
  induction n generalizing s with
  | zero => simp [rewardSum]
  | succ n ih =>
      rw [rewardSum_succ]
      set a := profileAction G (greedyMaxStrategy G) τ (n + 1) s with ha
      by_cases hs : G.owner s = .max
      · have hact : a = greedyMaxAction G (horizonValue G n) s := by
          rw [ha]
          simp [profileAction, hs, greedyMaxStrategy, greedyMinStrategy]
        rw [hact]
        have hval : horizonValue G (n + 1) s =
            G.reward s (greedyMaxAction G (horizonValue G n) s) +
              horizonValue G n (G.step s (greedyMaxAction G (horizonValue G n) s)) := by
          rw [horizonValue_succ_apply G n s]
          have htable : G.reward s (greedyMaxAction G (horizonValue G n) s) +
              horizonValue G n (G.step s (greedyMaxAction G (horizonValue G n) s)) =
              G.bellman (1 : ℝ) (horizonValue G n) s := by
            simpa [Arena.table] using (greedyMaxAction_table_eq G) (horizonValue G n) hs
          exact htable.symm
        have htail := ih (G.step s (greedyMaxAction G (horizonValue G n) s))
        rw [hval]
        linarith
      · have hmin : G.owner s = .min := by
          cases h : G.owner s <;> simp_all
        have hact : a = τ (n + 1) s := by
          rw [ha]
          simp [profileAction, hs, greedyMaxStrategy, greedyMinStrategy]
        have hvalid : G.valid s a := by
          rw [hact]
          exact hτ (n + 1) s
        have hmem : a ∈ G.actions s := G.mem_actions.mpr hvalid
        have hval : horizonValue G (n + 1) s ≤
            G.reward s a + horizonValue G n (G.step s a) := by
          rw [horizonValue_succ_of_min G n hmin]
          exact Finset.inf'_le _ hmem
        have htail := ih (G.step s a)
        linarith

/-- The greedy Min strategy guarantees at most the backward-induction value
against every valid Max strategy. -/
theorem rewardSum_greedyMin_le_horizonValue (G : Arena S A)
    (n : ℕ) (s : S) (σ : ℕ → S → A) (hσ : IsStrategy G σ) :
    rewardSum G σ (greedyMinStrategy G) n s ≤ horizonValue G n s := by
  induction n generalizing s with
  | zero => simp [rewardSum]
  | succ n ih =>
      rw [rewardSum_succ]
      set a := profileAction G σ (greedyMinStrategy G) (n + 1) s with ha
      by_cases hs : G.owner s = .max
      · have hact : a = σ (n + 1) s := by
          rw [ha]
          simp [profileAction, hs, greedyMaxStrategy, greedyMinStrategy]
        have hvalid : G.valid s a := by
          rw [hact]
          exact hσ (n + 1) s
        have hmem : a ∈ G.actions s := G.mem_actions.mpr hvalid
        have hval : G.reward s a + horizonValue G n (G.step s a) ≤
            horizonValue G (n + 1) s := by
          rw [horizonValue_succ_of_max G n hs]
          exact Finset.le_sup' (fun a => G.reward s a + horizonValue G n (G.step s a)) hmem
        have htail := ih (G.step s a)
        linarith
      · have hmin : G.owner s = .min := by
          cases h : G.owner s <;> simp_all
        have hact : a = greedyMinAction G (horizonValue G n) s := by
          rw [ha]
          simp [profileAction, hs, greedyMaxStrategy, greedyMinStrategy]
        have hval : horizonValue G (n + 1) s =
            G.reward s (greedyMinAction G (horizonValue G n) s) +
              horizonValue G n (G.step s (greedyMinAction G (horizonValue G n) s)) := by
          rw [horizonValue_succ_apply G n s]
          have htable : G.reward s (greedyMinAction G (horizonValue G n) s) +
              horizonValue G n (G.step s (greedyMinAction G (horizonValue G n) s)) =
              G.bellman (1 : ℝ) (horizonValue G n) s := by
            simpa [Arena.table] using (greedyMinAction_table_eq G) (horizonValue G n) hmin
          exact htable.symm
        have htail := ih (G.step s (greedyMinAction G (horizonValue G n) s))
        rw [hval]
        have ha' : a = greedyMinAction G (horizonValue G n) s := hact
        rw [ha']
        linarith

/-- **Finite-horizon determinacy.**  For every finite horizon `n`, the greedy
Max strategy guarantees at least `horizonValue G n s` and the greedy Min
strategy guarantees at most `horizonValue G n s`, against every valid
opposing strategy. -/
theorem finite_horizon_determinacy (G : Arena S A) (n : ℕ) (s : S) :
    (∀ τ : ℕ → S → A, IsStrategy G τ →
        horizonValue G n s ≤ rewardSum G (greedyMaxStrategy G) τ n s) ∧
      (∀ σ : ℕ → S → A, IsStrategy G σ →
        rewardSum G σ (greedyMinStrategy G) n s ≤ horizonValue G n s) :=
  ⟨fun τ hτ => horizonValue_le_rewardSum_greedyMax G n s τ hτ,
    fun σ hσ => rewardSum_greedyMin_le_horizonValue G n s σ hσ⟩

/-- When both players use their greedy strategies, the total reward over the
first `n` moves is exactly the backward-induction value. -/
theorem greedy_profile_rewardSum (G : Arena S A) (n : ℕ) (s : S) :
    rewardSum G (greedyMaxStrategy G) (greedyMinStrategy G) n s = horizonValue G n s := by
  apply le_antisymm
  · exact rewardSum_greedyMin_le_horizonValue G n s (greedyMaxStrategy G)
      (greedyMaxStrategy_valid G)
  · exact horizonValue_le_rewardSum_greedyMax G n s (greedyMinStrategy G)
      (greedyMinStrategy_valid G)

end General

end SafeAgents.Others.FiniteHorizonMeanPayoff
