import Mathlib

/-!
# Undiscounted total reward with absorption

A finite deterministic contest has nonnegative, bounded running rewards and
absorbing terminal states.  The undiscounted Bellman operator maximizes the
immediate reward plus the continuation value.  A ranked properness hypothesis
says that every nonterminal transition strictly decreases a natural-number
rank; consequently every play reaches a terminal state within that rank.

Value iteration from zero is monotone.  Under ranked properness it stabilizes
at the rank, and the resulting value is the unique Bellman fixed point and the
greatest total reward over all history-dependent strategies.  The final
one-state example shows that, without properness, a zero-reward loop has every
constant as a fixed point.
-/

namespace SafeAgents.Others.AbsorbingTotalReward

open Classical
open scoped BigOperators

variable {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]

/-- A finite-state deterministic total-reward contest.  Terminal states are
absorbing and give zero reward, so rewards after absorption do not change the
total. -/
structure Contest (S A : Type*) [Fintype S] [Fintype A] [Nonempty A] where
  step : S → A → S
  reward : S → A → ℝ
  terminal : S → Prop
  reward_nonneg : ∀ s a, 0 ≤ reward s a
  bound : ℝ
  reward_le_bound : ∀ s a, reward s a ≤ bound
  step_terminal : ∀ s a, terminal s → step s a = s
  reward_terminal : ∀ s a, terminal s → reward s a = 0

namespace Contest

variable (G : Contest S A)

/-- The undiscounted one-step Bellman operator.  The value at a terminal state
is zero; elsewhere it is the finite maximum over the available actions. -/
noncomputable def bellman (V : S → ℝ) (s : S) : ℝ :=
  if G.terminal s then 0
  else Finset.univ.sup' Finset.univ_nonempty
    (fun a => G.reward s a + V (G.step s a))

/-- Finite-horizon values, starting from zero. -/
noncomputable def valueIter (G : Contest S A) : ℕ → S → ℝ
  | 0 => fun _ => 0
  | n + 1 => G.bellman (G.valueIter n)

@[simp] theorem valueIter_zero_apply (s : S) : G.valueIter 0 s = 0 := rfl

@[simp] theorem valueIter_succ_apply (n : ℕ) (s : S) :
    G.valueIter (n + 1) s = G.bellman (G.valueIter n) s := rfl

@[simp] theorem bellman_terminal (V : S → ℝ) {s : S} (hs : G.terminal s) :
    G.bellman V s = 0 := by
  simp [bellman, hs]

theorem bellman_nonterminal (V : S → ℝ) {s : S} (hs : ¬ G.terminal s) :
    G.bellman V s = Finset.univ.sup' Finset.univ_nonempty
      (fun a => G.reward s a + V (G.step s a)) := by
  simp [bellman, hs]

/-- The Bellman operator is monotone for the pointwise order. -/
theorem bellman_mono {V W : S → ℝ} (h : ∀ s, V s ≤ W s) (s : S) :
    G.bellman V s ≤ G.bellman W s := by
  by_cases hs : G.terminal s
  · rw [G.bellman_terminal V hs, G.bellman_terminal W hs]
  · rw [G.bellman_nonterminal V hs, G.bellman_nonterminal W hs]
    apply Finset.sup'_le
    intro a _
    exact (add_le_add (le_refl (G.reward s a)) (h (G.step s a))).trans
      (Finset.le_sup' (fun a : A => G.reward s a + W (G.step s a))
        (Finset.mem_univ a))

/-- The Bellman operator preserves nonnegativity. -/
theorem bellman_nonneg {V : S → ℝ} (hV : ∀ s, 0 ≤ V s) (s : S) :
    0 ≤ G.bellman V s := by
  by_cases hs : G.terminal s
  · rw [G.bellman_terminal V hs]
  · rw [G.bellman_nonterminal V hs]
    let a : A := Classical.arbitrary A
    have hle := Finset.le_sup'
      (fun a : A => G.reward s a + V (G.step s a)) (Finset.mem_univ a)
    have hr := G.reward_nonneg s a
    have hv := hV (G.step s a)
    linarith

/-- Every finite-horizon value is nonnegative. -/
theorem valueIter_nonneg (n : ℕ) : ∀ s, 0 ≤ G.valueIter n s := by
  induction n with
  | zero => intro s; exact le_rfl
  | succ n ih =>
      intro s
      rw [valueIter_succ_apply]
      exact G.bellman_nonneg ih s

/-- One more iteration cannot decrease a finite-horizon value. -/
theorem valueIter_le_succ (n : ℕ) : ∀ s, G.valueIter n s ≤ G.valueIter (n + 1) s := by
  induction n with
  | zero =>
      intro s
      simp only [valueIter_zero_apply, valueIter_succ_apply]
      exact G.bellman_nonneg (fun _ => le_rfl) s
  | succ n ih =>
      intro s
      simp only [valueIter_succ_apply]
      exact G.bellman_mono (fun t => ih t) s

/-- Value iteration from zero is monotone in the horizon. -/
theorem valueIter_mono (s : S) : Monotone (fun n => G.valueIter n s) :=
  monotone_nat_of_le_succ (fun n => G.valueIter_le_succ n s)

/-- Every nonnegative Bellman fixed point bounds every finite-horizon value. -/
theorem valueIter_le_fixed {V : S → ℝ} (hV : G.bellman V = V)
    (hV0 : ∀ s, 0 ≤ V s) (n : ℕ) : ∀ s, G.valueIter n s ≤ V s := by
  induction n with
  | zero => exact hV0
  | succ n ih =>
      intro s
      calc
        G.valueIter (n + 1) s = G.bellman (G.valueIter n) s :=
          G.valueIter_succ_apply n s
        _ ≤ G.bellman V s := G.bellman_mono ih s
        _ = V s := congrFun hV s

/-- At a terminal state all finite-horizon values are zero. -/
theorem valueIter_terminal {s : S} (hs : G.terminal s) : ∀ n, G.valueIter n s = 0
  | 0 => rfl
  | n + 1 => by rw [valueIter_succ_apply, G.bellman_terminal _ hs]

/-- A rank is proper when every action at every nonterminal state strictly
lowers it.  Thus `r s` is a uniform absorption bound from `s`. -/
def RankedProper (r : S → ℕ) : Prop :=
  ∀ s a, ¬ G.terminal s → r (G.step s a) < r s

/-- The stabilized value associated with a properness rank.  The main theorems
show that this is independent of the particular proper rank. -/
noncomputable def value (r : S → ℕ) (s : S) : ℝ :=
  G.valueIter (r s) s

theorem rank_pos_of_not_terminal {r : S → ℕ} (hr : G.RankedProper r)
    {s : S} (hs : ¬ G.terminal s) : 0 < r s := by
  have hlt := hr s (Classical.arbitrary A) hs
  by_contra! h
  omega

/-- Once the horizon reaches the properness rank, value iteration has stabilized. -/
theorem valueIter_eq_value_of_rank_le {r : S → ℕ} (hr : G.RankedProper r)
    {s : S} {n : ℕ} (hn : r s ≤ n) : G.valueIter n s = G.value r s := by
  by_cases hs : G.terminal s
  · rw [G.valueIter_terminal hs n, value, G.valueIter_terminal hs]
  · have hrpos : 0 < r s := G.rank_pos_of_not_terminal hr hs
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hrpos)
    have hnpos : 0 < n := hrpos.trans_le hn
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hnpos)
    rw [hm, value, hk]
    simp only [valueIter_succ_apply]
    rw [G.bellman_nonterminal _ hs, G.bellman_nonterminal _ hs]
    have hnext (a : A) : G.valueIter m (G.step s a) = G.valueIter k (G.step s a) := by
      have hlt : r (G.step s a) < r s := hr s a hs
      rw [valueIter_eq_value_of_rank_le hr (s := G.step s a) (n := m) (by omega),
        valueIter_eq_value_of_rank_le hr (s := G.step s a) (n := k) (by omega)]
    refine Finset.sup'_congr Finset.univ_nonempty rfl ?_
    intro a _
    rw [hnext a]
termination_by r s
decreasing_by
  all_goals exact hlt

/-- The stabilized value is nonnegative. -/
theorem value_nonneg (r : S → ℕ) (s : S) : 0 ≤ G.value r s :=
  G.valueIter_nonneg (r s) s

/-- **The stabilized value satisfies the undiscounted Bellman equation.** -/
theorem bellman_value {r : S → ℕ} (hr : G.RankedProper r) :
    G.bellman (G.value r) = G.value r := by
  funext s
  by_cases hs : G.terminal s
  · have hvs : G.value r s = 0 := by
      rw [value, G.valueIter_terminal hs]
    rw [G.bellman_terminal _ hs, hvs]
  · have hrpos : 0 < r s := G.rank_pos_of_not_terminal hr hs
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hrpos)
    have hvs : G.value r s = G.bellman (G.valueIter k) s := by
      rw [value, hk, G.valueIter_succ_apply]
    rw [hvs, G.bellman_nonterminal _ hs, G.bellman_nonterminal _ hs]
    refine Finset.sup'_congr Finset.univ_nonempty rfl ?_
    intro a _
    have hlt : r (G.step s a) < r s := hr s a hs
    have h := G.valueIter_eq_value_of_rank_le hr
      (s := G.step s a) (n := k) (by omega)
    rw [h]

/-- Under ranked properness, every Bellman fixed point equals the stabilized value. -/
theorem eq_value_of_fixed {r : S → ℕ} (hr : G.RankedProper r)
    {V : S → ℝ} (hV : G.bellman V = V) (s : S) : V s = G.value r s := by
  by_cases hs : G.terminal s
  · calc
      V s = G.bellman V s := (congrFun hV s).symm
      _ = 0 := G.bellman_terminal V hs
      _ = G.value r s := by rw [value, G.valueIter_terminal hs]
  · have hnext (a : A) : V (G.step s a) = G.value r (G.step s a) := by
      have hlt : r (G.step s a) < r s := hr s a hs
      exact eq_value_of_fixed hr hV (G.step s a)
    calc
      V s = G.bellman V s := (congrFun hV s).symm
      _ = G.bellman (G.value r) s := by
        rw [G.bellman_nonterminal V hs, G.bellman_nonterminal (G.value r) hs]
        refine Finset.sup'_congr Finset.univ_nonempty rfl ?_
        intro a _
        rw [hnext a]
      _ = G.value r s := congrFun (G.bellman_value hr) s
termination_by r s
decreasing_by
  all_goals exact hlt

/-- Ranked properness makes the undiscounted Bellman fixed point unique. -/
theorem fixed_unique {r : S → ℕ} (hr : G.RankedProper r)
    {V W : S → ℝ} (hV : G.bellman V = V) (hW : G.bellman W = W) : V = W := by
  funext s
  exact (G.eq_value_of_fixed hr hV s).trans (G.eq_value_of_fixed hr hW s).symm

/-- **Existence and uniqueness of the undiscounted value under properness.** -/
theorem exists_unique_value {r : S → ℕ} (hr : G.RankedProper r) :
    ∃! V : S → ℝ, G.bellman V = V := by
  refine ⟨G.value r, G.bellman_value hr, ?_⟩
  intro V hV
  funext s
  exact G.eq_value_of_fixed hr hV s

/-- **The value is the least nonnegative Bellman fixed point.** -/
theorem value_isLeast_nonneg_fixed {r : S → ℕ} (hr : G.RankedProper r) :
    IsLeast {V : S → ℝ | G.bellman V = V ∧ ∀ s, 0 ≤ V s} (G.value r) := by
  constructor
  · exact ⟨G.bellman_value hr, fun s => G.value_nonneg r s⟩
  · intro V hV s
    rw [value]
    exact G.valueIter_le_fixed hV.1 hV.2 (r s) s

/-- The stabilized value does not depend on the chosen properness rank. -/
theorem value_independent {r q : S → ℕ} (hr : G.RankedProper r)
    (hq : G.RankedProper q) : G.value r = G.value q := by
  funext s
  exact (G.eq_value_of_fixed hr (G.bellman_value hq) s).symm

/-- A strategy may use the current state and the list of previous actions. -/
abbrev Strategy (S A : Type*) := S → List A → A

/-- The state after `n` rounds of a history-dependent strategy.  The most
recent action is consed onto the history. -/
def play (G : Contest S A) (σ : Strategy S A) : ℕ → S → List A → S
  | 0, s, _ => s
  | n + 1, s, h => G.play σ n (G.step s (σ s h)) (σ s h :: h)

/-- The reward collected in `n` rounds.  Terminal rewards and transitions are
zero/self-loops by the contest axioms, so this sum stops growing at absorption. -/
noncomputable def rewardPlay (G : Contest S A) (σ : Strategy S A) :
    ℕ → S → List A → ℝ
  | 0, _, _ => 0
  | n + 1, s, h =>
      G.reward s (σ s h) + G.rewardPlay σ n (G.step s (σ s h)) (σ s h :: h)

@[simp] theorem play_zero (σ : Strategy S A) (s : S) (h : List A) :
    G.play σ 0 s h = s := rfl

@[simp] theorem play_succ (σ : Strategy S A) (n : ℕ) (s : S) (h : List A) :
    G.play σ (n + 1) s h = G.play σ n (G.step s (σ s h)) (σ s h :: h) := rfl

@[simp] theorem rewardPlay_zero (σ : Strategy S A) (s : S) (h : List A) :
    G.rewardPlay σ 0 s h = 0 := rfl

@[simp] theorem rewardPlay_succ (σ : Strategy S A) (n : ℕ) (s : S) (h : List A) :
    G.rewardPlay σ (n + 1) s h =
      G.reward s (σ s h) + G.rewardPlay σ n (G.step s (σ s h)) (σ s h :: h) := rfl

/-- A terminal state remains terminal under every strategy. -/
theorem play_terminal (σ : Strategy S A) {s : S} (hs : G.terminal s) :
    ∀ n h, G.play σ n s h = s := by
  intro n
  induction n with
  | zero => intro h; rfl
  | succ n ih =>
      intro h
      rw [G.play_succ, G.step_terminal s (σ s h) hs]
      exact ih (σ s h :: h)

/-- No reward is collected from a terminal state, at any horizon or history. -/
theorem rewardPlay_terminal (σ : Strategy S A) {s : S} (hs : G.terminal s) :
    ∀ n h, G.rewardPlay σ n s h = 0 := by
  intro n
  induction n with
  | zero => intro h; rfl
  | succ n ih =>
      intro h
      rw [G.rewardPlay_succ, G.reward_terminal s (σ s h) hs,
        G.step_terminal s (σ s h) hs, ih (σ s h :: h), add_zero]

/-- **Ranked properness is finite-horizon absorption for every strategy.** -/
theorem exists_terminal_play {r : S → ℕ} (hr : G.RankedProper r)
    (σ : Strategy S A) (s : S) (h : List A) :
    ∃ n ≤ r s, G.terminal (G.play σ n s h) := by
  by_cases hs : G.terminal s
  · exact ⟨0, Nat.zero_le _, by simpa using hs⟩
  · have hlt : r (G.step s (σ s h)) < r s := hr s (σ s h) hs
    obtain ⟨n, hn, hterm⟩ :=
      exists_terminal_play hr σ (G.step s (σ s h)) (σ s h :: h)
    refine ⟨n + 1, by omega, ?_⟩
    rw [G.play_succ]
    exact hterm
termination_by r s
decreasing_by
  all_goals exact hlt

/-- Once the horizon reaches the properness rank, the collected reward has
stabilized.  Thus the ranked horizon defines the total reward of an infinite play. -/
theorem rewardPlay_eq_of_rank_le {r : S → ℕ} (hr : G.RankedProper r)
    (σ : Strategy S A) {s : S} {n : ℕ} (hn : r s ≤ n) (h : List A) :
    G.rewardPlay σ n s h = G.rewardPlay σ (r s) s h := by
  by_cases hs : G.terminal s
  · rw [G.rewardPlay_terminal σ hs n h, G.rewardPlay_terminal σ hs (r s) h]
  · have hrpos : 0 < r s := G.rank_pos_of_not_terminal hr hs
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hrpos)
    have hnpos : 0 < n := hrpos.trans_le hn
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hnpos)
    rw [hm, hk]
    simp only [G.rewardPlay_succ]
    have hnext :
        G.rewardPlay σ m (G.step s (σ s h)) (σ s h :: h) =
          G.rewardPlay σ k (G.step s (σ s h)) (σ s h :: h) := by
      have hlt : r (G.step s (σ s h)) < r s := hr s (σ s h) hs
      rw [rewardPlay_eq_of_rank_le hr σ (s := G.step s (σ s h)) (n := m)
          (by omega) (σ s h :: h),
        rewardPlay_eq_of_rank_le hr σ (s := G.step s (σ s h)) (n := k)
          (by omega) (σ s h :: h)]
    rw [hnext]
termination_by r s
decreasing_by
  all_goals exact hlt

/-- Total reward from an arbitrary initial action history. -/
noncomputable def totalRewardFrom (r : S → ℕ) (σ : Strategy S A)
    (s : S) (h : List A) : ℝ :=
  G.rewardPlay σ (r s) s h

/-- Total reward of an infinite play starting with no previous actions. -/
noncomputable def totalReward (r : S → ℕ) (σ : Strategy S A) (s : S) : ℝ :=
  G.totalRewardFrom r σ s []

theorem totalRewardFrom_eq_of_rank_le {r : S → ℕ} (hr : G.RankedProper r)
    (σ : Strategy S A) {s : S} {n : ℕ} (hn : r s ≤ n) (h : List A) :
    G.rewardPlay σ n s h = G.totalRewardFrom r σ s h :=
  G.rewardPlay_eq_of_rank_le hr σ hn h

/-- Nonnegative running rewards give nonnegative finite-horizon returns. -/
theorem rewardPlay_nonneg (σ : Strategy S A) (n : ℕ) :
    ∀ s h, 0 ≤ G.rewardPlay σ n s h := by
  induction n with
  | zero => intro s h; exact le_rfl
  | succ n ih =>
      intro s h
      rw [G.rewardPlay_succ]
      exact add_nonneg (G.reward_nonneg s (σ s h)) (ih _ _)

/-- The running-reward bound bounds every finite-horizon return. -/
theorem rewardPlay_le_horizon_mul_bound (σ : Strategy S A) (n : ℕ) :
    ∀ s h, G.rewardPlay σ n s h ≤ (n : ℝ) * G.bound := by
  induction n with
  | zero => intro s h; simp
  | succ n ih =>
      intro s h
      rw [G.rewardPlay_succ]
      calc
        G.reward s (σ s h) + G.rewardPlay σ n (G.step s (σ s h)) (σ s h :: h) ≤
            G.bound + (n : ℝ) * G.bound :=
          add_le_add (G.reward_le_bound s (σ s h)) (ih _ _)
        _ = ((n + 1 : ℕ) : ℝ) * G.bound := by push_cast; ring

/-- Every finite-horizon return is bounded by the Bellman value. -/
theorem rewardPlay_le_value {r : S → ℕ} (hr : G.RankedProper r)
    (σ : Strategy S A) (n : ℕ) : ∀ s h, G.rewardPlay σ n s h ≤ G.value r s := by
  induction n with
  | zero =>
      intro s h
      rw [G.rewardPlay_zero]
      exact G.value_nonneg r s
  | succ n ih =>
      intro s h
      by_cases hs : G.terminal s
      · rw [G.rewardPlay_terminal σ hs (n + 1) h]
        exact G.value_nonneg r s
      · rw [G.rewardPlay_succ]
        calc
          G.reward s (σ s h) + G.rewardPlay σ n (G.step s (σ s h)) (σ s h :: h) ≤
              G.reward s (σ s h) + G.value r (G.step s (σ s h)) :=
            add_le_add (le_refl _) (ih _ _)
          _ ≤ G.bellman (G.value r) s := by
            rw [G.bellman_nonterminal _ hs]
            exact Finset.le_sup'
              (fun a : A => G.reward s a + G.value r (G.step s a))
              (Finset.mem_univ (σ s h))
          _ = G.value r s := congrFun (G.bellman_value hr) s

/-- No history-dependent strategy can obtain more than the value. -/
theorem totalReward_le_value {r : S → ℕ} (hr : G.RankedProper r)
    (σ : Strategy S A) (s : S) : G.totalReward r σ s ≤ G.value r s :=
  G.rewardPlay_le_value hr σ (r s) s []

/-- A finite nonempty action set has an action attaining the Bellman maximum. -/
theorem exists_action_eq_bellman (V : S → ℝ) {s : S} (hs : ¬ G.terminal s) :
    ∃ a : A, G.reward s a + V (G.step s a) = G.bellman V s := by
  rw [G.bellman_nonterminal V hs]
  obtain ⟨a, _, ha⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun a : A => G.reward s a + V (G.step s a))
  exact ⟨a, ha.symm⟩

/-- A memoryless strategy choosing a Bellman-maximizing action at each state. -/
noncomputable def optimalStrategy (r : S → ℕ) (s : S) : A :=
  if hs : G.terminal s then Classical.arbitrary A
  else Classical.choose (G.exists_action_eq_bellman (G.value r) hs)

theorem optimalStrategy_spec (r : S → ℕ) {s : S} (hs : ¬ G.terminal s) :
    G.reward s (G.optimalStrategy r s) + G.value r (G.step s (G.optimalStrategy r s)) =
      G.bellman (G.value r) s := by
  rw [optimalStrategy, dif_neg hs]
  exact Classical.choose_spec (G.exists_action_eq_bellman (G.value r) hs)

theorem optimalStrategy_value {r : S → ℕ} (hr : G.RankedProper r)
    {s : S} (hs : ¬ G.terminal s) :
    G.reward s (G.optimalStrategy r s) + G.value r (G.step s (G.optimalStrategy r s)) =
      G.value r s := by
  rw [G.optimalStrategy_spec r hs, congrFun (G.bellman_value hr) s]

/-- The memoryless Bellman strategy attains the value at every horizon beyond
its properness rank, from every initial history. -/
theorem rewardPlay_optimalStrategy {r : S → ℕ} (hr : G.RankedProper r)
    {s : S} {n : ℕ} (hn : r s ≤ n) (h : List A) :
    G.rewardPlay (fun t _ => G.optimalStrategy r t) n s h = G.value r s := by
  by_cases hs : G.terminal s
  · have hvs : G.value r s = 0 := by rw [value, G.valueIter_terminal hs]
    rw [G.rewardPlay_terminal _ hs n h, hvs]
  · have hrpos : 0 < r s := G.rank_pos_of_not_terminal hr hs
    have hnpos : 0 < n := hrpos.trans_le hn
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hnpos)
    rw [hm, G.rewardPlay_succ]
    have hlt : r (G.step s (G.optimalStrategy r s)) < r s :=
      hr s (G.optimalStrategy r s) hs
    have hrec := rewardPlay_optimalStrategy hr
      (s := G.step s (G.optimalStrategy r s)) (n := m) (by omega)
      (G.optimalStrategy r s :: h)
    rw [hrec]
    exact G.optimalStrategy_value hr hs
termination_by r s
decreasing_by
  all_goals exact hlt

/-- **The memoryless Bellman strategy is optimal for the infinite total reward.** -/
theorem totalReward_optimalStrategy {r : S → ℕ} (hr : G.RankedProper r) (s : S) :
    G.totalReward r (fun t _ => G.optimalStrategy r t) s = G.value r s :=
  G.rewardPlay_optimalStrategy hr (n := r s) (le_refl _) []

/-- **The value is the greatest total reward over all history-dependent strategies,
and it is attained by a memoryless strategy.** -/
theorem value_isGreatest_totalReward {r : S → ℕ} (hr : G.RankedProper r) (s : S) :
    IsGreatest {v : ℝ | ∃ σ : Strategy S A, v = G.totalReward r σ s} (G.value r s) := by
  constructor
  · refine ⟨fun t _ => G.optimalStrategy r t, ?_⟩
    exact (G.totalReward_optimalStrategy hr s).symm
  · rintro v ⟨σ, rfl⟩
    exact G.totalReward_le_value hr σ s

/-- Explicit memoryless optimality, with the strategy given as a function of
only the current state. -/
theorem exists_memoryless_optimal_strategy {r : S → ℕ} (hr : G.RankedProper r) :
    ∃ σ : S → A, ∀ s, G.totalReward r (fun t _ => σ t) s = G.value r s :=
  ⟨G.optimalStrategy r, fun s => G.totalReward_optimalStrategy hr s⟩

end Contest

/-! ## The zero-reward loop and its proper repair -/

/-- A nonterminal zero-reward self-loop.  It has no properness rank. -/
def zeroLoop : Contest Unit Unit where
  step _ _ := ()
  reward _ _ := 0
  terminal _ := False
  reward_nonneg _ _ := le_rfl
  bound := 0
  reward_le_bound _ _ := le_rfl
  step_terminal _ _ h := h.elim
  reward_terminal _ _ h := h.elim

namespace zeroLoop

/-- Every constant function is a fixed point of the zero-reward loop. -/
theorem bellman_constant (c : ℝ) :
    zeroLoop.bellman (fun _ : Unit => c) = (fun _ : Unit => c) := by
  funext s
  cases s
  simp [Contest.bellman, zeroLoop]

/-- Value iteration from zero stays at zero on the loop. -/
theorem valueIter_zero (n : ℕ) : zeroLoop.valueIter n = (fun _ : Unit => 0) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      funext s
      rw [zeroLoop.valueIter_succ_apply, ih]
      exact congrFun (bellman_constant 0) s

/-- **Without properness, the undiscounted fixed point is not unique.** -/
theorem not_exists_unique_fixed : ¬ ∃! V : Unit → ℝ, zeroLoop.bellman V = V := by
  rintro ⟨V, _, hunique⟩
  have h01 : (fun _ : Unit => (0 : ℝ)) = (fun _ : Unit => (1 : ℝ)) :=
    (hunique _ (bellman_constant 0)).trans (hunique _ (bellman_constant 1)).symm
  have h := congrFun h01 ()
  norm_num at h

/-- No rank can be proper for the nonterminal self-loop. -/
theorem not_rankedProper (r : Unit → ℕ) : ¬ zeroLoop.RankedProper r := by
  intro hr
  have h := hr () () (by simp [zeroLoop])
  simp [zeroLoop] at h

end zeroLoop

/-- The same zero-reward state, but now the unique action forces absorption.
The nonterminal state has reward two, so its total value is two. -/
def repairContest : Contest Bool Unit where
  step _ _ := true
  reward s _ := if s then 0 else 2
  terminal s := s = true
  reward_nonneg := by
    intro s a
    cases s <;> norm_num
  bound := 2
  reward_le_bound := by
    intro s a
    cases s <;> norm_num
  step_terminal := by
    intro s a hs
    cases s <;> simp at hs ⊢
  reward_terminal := by
    intro s a hs
    cases s <;> simp at hs ⊢

/-- Rank one at the nonterminal state and rank zero at the absorbing state. -/
def repairRank : Bool → ℕ
  | false => 1
  | true => 0

namespace repairContest

theorem rankedProper : repairContest.RankedProper repairRank := by
  intro s a hs
  cases s <;> simp [Contest.RankedProper, repairContest, repairRank] at hs ⊢

/-- **Properness repairs the zero-loop ambiguity: this contest has exactly one
fixed point.** -/
theorem exists_unique_fixed : ∃! V : Bool → ℝ, repairContest.bellman V = V :=
  repairContest.exists_unique_value rankedProper

/-- The unique value at the nonterminal state is the one-step reward `2`. -/
theorem value_false : repairContest.value repairRank false = 2 := by
  norm_num [Contest.value, repairRank, Contest.valueIter_succ_apply,
    Contest.bellman, repairContest]

/-- The optimal infinite total reward at the nonterminal state is `2`. -/
theorem totalReward_false (σ : Contest.Strategy Bool Unit) :
    repairContest.totalReward repairRank σ false ≤ 2 := by
  rw [← value_false]
  exact repairContest.totalReward_le_value rankedProper σ false

end repairContest

end SafeAgents.Others.AbsorbingTotalReward
