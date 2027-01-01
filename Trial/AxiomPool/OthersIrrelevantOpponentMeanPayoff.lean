import Trial.AxiomPool.OthersOneControllerMeanPayoff

/-!
# Mean-payoff determinacy with a payoff-and-transition-irrelevant opponent

At a state owned by Min, suppose all valid actions have the same successor and
the same reward.  Min's memoryless strategy then cannot change the induced
transition map, the reward weight, or the profile value.  The finite max-min
and min-max extrema consequently collapse to the same supremum.  The dual
statement for an irrelevant Max opponent is proved in the same way.

This allows arbitrary finite state and action types, arbitrary rewards and
transitions at the effective player's states, and arbitrary ownership at the
irrelevant player's states.  It does not solve arenas where both players have
effective choices.
-/

namespace SafeAgents.Others.IrrelevantOpponentMeanPayoff

open Finset Filter
open scoped BigOperators Topology

open SafeAgents.Others.MeanPayoff
open SafeAgents.Others.MemorylessProfileEnergy
  (MaxValid MinValid action action_max action_min step weight play valid_action)
open SafeAgents.Others.MemorylessMeanPayoff
open SafeAgents.Others.OneControllerMeanPayoff
  (inf'_eq_of_forall_eq sup'_eq_of_forall_eq sup'_congr inf'_congr)

variable {S A : Type*} [Fintype S] [Fintype A]

/-- Every valid Min action at a Min-owned state has the same successor and
reward.  Max-owned states are unrestricted. -/
def MinEdgeIrrelevant (G : Arena S A) : Prop :=
  ∀ s, G.owner s = .min → ∀ a b, G.valid s a → G.valid s b →
    G.step s a = G.step s b ∧ G.reward s a = G.reward s b

/-- Every valid Max action at a Max-owned state has the same successor and
reward.  Min-owned states are unrestricted. -/
def MaxEdgeIrrelevant (G : Arena S A) : Prop :=
  ∀ s, G.owner s = .max → ∀ a b, G.valid s a → G.valid s b →
    G.step s a = G.step s b ∧ G.reward s a = G.reward s b

/-! ## Irrelevant Min edges make the profile independent of Min -/

theorem step_eq_of_minEdgeIrrelevant (G : Arena S A) (hG : MinEdgeIrrelevant G)
    (σ τ τ' : S → A) (hτ : MinValid G τ) (hτ' : MinValid G τ') :
    step G σ τ = step G σ τ' := by
  funext s
  change G.step s (action G σ τ s) = G.step s (action G σ τ' s)
  cases hs : G.owner s with
  | max => rw [action_max G σ τ hs, action_max G σ τ' hs]
  | min =>
      rw [action_min G σ τ hs, action_min G σ τ' hs]
      exact (hG s hs (τ s) (τ' s) (hτ s hs) (hτ' s hs)).1

theorem weight_eq_of_minEdgeIrrelevant (G : Arena S A) (hG : MinEdgeIrrelevant G)
    (σ τ τ' : S → A) (hτ : MinValid G τ) (hτ' : MinValid G τ') :
    weight G σ τ = weight G σ τ' := by
  funext s
  change G.reward s (action G σ τ s) = G.reward s (action G σ τ' s)
  cases hs : G.owner s with
  | max => rw [action_max G σ τ hs, action_max G σ τ' hs]
  | min =>
      rw [action_min G σ τ hs, action_min G σ τ' hs]
      exact (hG s hs (τ s) (τ' s) (hτ s hs) (hτ' s hs)).2

theorem profileCesaro_eq_of_minEdgeIrrelevant (G : Arena S A)
    (hG : MinEdgeIrrelevant G) (σ τ τ' : S → A)
    (hτ : MinValid G τ) (hτ' : MinValid G τ') (s : S) (n : ℕ) :
    profileCesaro G σ τ s n = profileCesaro G σ τ' s n := by
  rw [profileCesaro_eq_sum, profileCesaro_eq_sum,
    step_eq_of_minEdgeIrrelevant G hG σ τ τ' hτ hτ',
    weight_eq_of_minEdgeIrrelevant G hG σ τ τ' hτ hτ']

theorem profileValue_eq_of_minEdgeIrrelevant (G : Arena S A)
    (hG : MinEdgeIrrelevant G) (σ τ τ' : S → A)
    (hτ : MinValid G τ) (hτ' : MinValid G τ') (s : S) :
    profileValue G σ τ s = profileValue G σ τ' s := by
  have hfun : profileCesaro G σ τ s = profileCesaro G σ τ' s := by
    funext n
    exact profileCesaro_eq_of_minEdgeIrrelevant G hG σ τ τ' hτ hτ' s n
  unfold profileValue
  rw [hfun]

/-! ## Irrelevant Max edges make the profile independent of Max -/

theorem step_eq_of_maxEdgeIrrelevant (G : Arena S A) (hG : MaxEdgeIrrelevant G)
    (σ σ' τ : S → A) (hσ : MaxValid G σ) (hσ' : MaxValid G σ') :
    step G σ τ = step G σ' τ := by
  funext s
  change G.step s (action G σ τ s) = G.step s (action G σ' τ s)
  cases hs : G.owner s with
  | max =>
      rw [action_max G σ τ hs, action_max G σ' τ hs]
      exact (hG s hs (σ s) (σ' s) (hσ s hs) (hσ' s hs)).1
  | min => rw [action_min G σ τ hs, action_min G σ' τ hs]

theorem weight_eq_of_maxEdgeIrrelevant (G : Arena S A) (hG : MaxEdgeIrrelevant G)
    (σ σ' τ : S → A) (hσ : MaxValid G σ) (hσ' : MaxValid G σ') :
    weight G σ τ = weight G σ' τ := by
  funext s
  change G.reward s (action G σ τ s) = G.reward s (action G σ' τ s)
  cases hs : G.owner s with
  | max =>
      rw [action_max G σ τ hs, action_max G σ' τ hs]
      exact (hG s hs (σ s) (σ' s) (hσ s hs) (hσ' s hs)).2
  | min => rw [action_min G σ τ hs, action_min G σ' τ hs]

theorem profileCesaro_eq_of_maxEdgeIrrelevant (G : Arena S A)
    (hG : MaxEdgeIrrelevant G) (σ σ' τ : S → A)
    (hσ : MaxValid G σ) (hσ' : MaxValid G σ') (s : S) (n : ℕ) :
    profileCesaro G σ τ s n = profileCesaro G σ' τ s n := by
  rw [profileCesaro_eq_sum, profileCesaro_eq_sum,
    step_eq_of_maxEdgeIrrelevant G hG σ σ' τ hσ hσ',
    weight_eq_of_maxEdgeIrrelevant G hG σ σ' τ hσ hσ']

theorem profileValue_eq_of_maxEdgeIrrelevant (G : Arena S A)
    (hG : MaxEdgeIrrelevant G) (σ σ' τ : S → A)
    (hσ : MaxValid G σ) (hσ' : MaxValid G σ') (s : S) :
    profileValue G σ τ s = profileValue G σ' τ s := by
  have hfun : profileCesaro G σ τ s = profileCesaro G σ' τ s := by
    funext n
    exact profileCesaro_eq_of_maxEdgeIrrelevant G hG σ σ' τ hσ hσ' s n
  unfold profileValue
  rw [hfun]

/-! ## Start-state-local irrelevance

The global hypotheses above can be relaxed to states reachable from the chosen
start state.  Reachability uses arbitrary valid finite paths, so it contains
every state visited by every valid memoryless profile. -/

inductive Reachable (G : Arena S A) (s₀ : S) : S → Prop where
  | refl : Reachable G s₀ s₀
  | edge {t u : S} (a : A) : Reachable G s₀ t → G.valid t a →
      G.step t a = u → Reachable G s₀ u

/-- Min's valid actions are irrelevant at every state reachable from `s₀`. -/
def MinEdgeIrrelevantFrom (G : Arena S A) (s₀ : S) : Prop :=
  ∀ t, Reachable G s₀ t → G.owner t = .min → ∀ a b,
    G.valid t a → G.valid t b →
      G.step t a = G.step t b ∧ G.reward t a = G.reward t b

/-- Max's valid actions are irrelevant at every state reachable from `s₀`. -/
def MaxEdgeIrrelevantFrom (G : Arena S A) (s₀ : S) : Prop :=
  ∀ t, Reachable G s₀ t → G.owner t = .max → ∀ a b,
    G.valid t a → G.valid t b →
      G.step t a = G.step t b ∧ G.reward t a = G.reward t b

theorem play_succ (G : Arena S A) (σ τ : S → A) (s : S) (n : ℕ) :
    play G σ τ s (n + 1) = step G σ τ (play G σ τ s n) := by
  simp [play, Function.iterate_succ_apply']

/-- Every state on a valid joint memoryless orbit is reachable from its start. -/
theorem reachable_play (G : Arena S A) (σ τ : S → A)
    (hσ : MaxValid G σ) (hτ : MinValid G τ) (s : S) (n : ℕ) :
    Reachable G s (play G σ τ s n) := by
  induction n with
  | zero => exact Reachable.refl
  | succ n ih =>
      rw [play_succ]
      exact Reachable.edge (action G σ τ (play G σ τ s n)) ih
        (valid_action G hσ hτ _) rfl

theorem step_apply_eq_of_minEdgeIrrelevantFrom (G : Arena S A) {s₀ : S}
    (hG : MinEdgeIrrelevantFrom G s₀) (σ τ τ' : S → A)
    (hτ : MinValid G τ) (hτ' : MinValid G τ') {t : S}
    (ht : Reachable G s₀ t) :
    step G σ τ t = step G σ τ' t := by
  change G.step t (action G σ τ t) = G.step t (action G σ τ' t)
  cases hs : G.owner t with
  | max => rw [action_max G σ τ hs, action_max G σ τ' hs]
  | min =>
      rw [action_min G σ τ hs, action_min G σ τ' hs]
      exact (hG t ht hs (τ t) (τ' t) (hτ t hs) (hτ' t hs)).1

theorem weight_apply_eq_of_minEdgeIrrelevantFrom (G : Arena S A) {s₀ : S}
    (hG : MinEdgeIrrelevantFrom G s₀) (σ τ τ' : S → A)
    (hτ : MinValid G τ) (hτ' : MinValid G τ') {t : S}
    (ht : Reachable G s₀ t) :
    weight G σ τ t = weight G σ τ' t := by
  change G.reward t (action G σ τ t) = G.reward t (action G σ τ' t)
  cases hs : G.owner t with
  | max => rw [action_max G σ τ hs, action_max G σ τ' hs]
  | min =>
      rw [action_min G σ τ hs, action_min G σ τ' hs]
      exact (hG t ht hs (τ t) (τ' t) (hτ t hs) (hτ' t hs)).2

theorem play_eq_of_minEdgeIrrelevantFrom (G : Arena S A) {s₀ : S}
    (hG : MinEdgeIrrelevantFrom G s₀) (σ τ τ' : S → A)
    (hσ : MaxValid G σ) (hτ : MinValid G τ) (hτ' : MinValid G τ')
    (n : ℕ) :
    play G σ τ s₀ n = play G σ τ' s₀ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [play_succ, play_succ, ih]
      exact step_apply_eq_of_minEdgeIrrelevantFrom G hG σ τ τ' hτ hτ'
        (reachable_play G σ τ' hσ hτ' s₀ n)

theorem weight_play_eq_of_minEdgeIrrelevantFrom (G : Arena S A) {s₀ : S}
    (hG : MinEdgeIrrelevantFrom G s₀) (σ τ τ' : S → A)
    (hσ : MaxValid G σ) (hτ : MinValid G τ) (hτ' : MinValid G τ')
    (n : ℕ) :
    weight G σ τ (play G σ τ s₀ n) = weight G σ τ' (play G σ τ' s₀ n) := by
  rw [play_eq_of_minEdgeIrrelevantFrom G hG σ τ τ' hσ hτ hτ' n]
  exact weight_apply_eq_of_minEdgeIrrelevantFrom G hG σ τ τ' hτ hτ'
    (reachable_play G σ τ' hσ hτ' s₀ n)

theorem profileCesaro_eq_of_minEdgeIrrelevantFrom (G : Arena S A) {s₀ : S}
    (hG : MinEdgeIrrelevantFrom G s₀) (σ τ τ' : S → A)
    (hσ : MaxValid G σ) (hτ : MinValid G τ) (hτ' : MinValid G τ')
    (n : ℕ) :
    profileCesaro G σ τ s₀ n = profileCesaro G σ τ' s₀ n := by
  rw [profileCesaro_eq_sum, profileCesaro_eq_sum]
  apply congrArg (fun x : ℝ => x / (n : ℝ))
  apply Finset.sum_congr rfl
  intro k _hk
  exact weight_play_eq_of_minEdgeIrrelevantFrom G hG σ τ τ' hσ hτ hτ' k

theorem profileValue_eq_of_minEdgeIrrelevantFrom (G : Arena S A) {s₀ : S}
    (hG : MinEdgeIrrelevantFrom G s₀) (σ τ τ' : S → A)
    (hσ : MaxValid G σ) (hτ : MinValid G τ) (hτ' : MinValid G τ') :
    profileValue G σ τ s₀ = profileValue G σ τ' s₀ := by
  have hfun : profileCesaro G σ τ s₀ = profileCesaro G σ τ' s₀ := by
    funext n
    exact profileCesaro_eq_of_minEdgeIrrelevantFrom G hG σ τ τ' hσ hτ hτ' n
  unfold profileValue
  rw [hfun]

theorem step_apply_eq_of_maxEdgeIrrelevantFrom (G : Arena S A) {s₀ : S}
    (hG : MaxEdgeIrrelevantFrom G s₀) (σ σ' τ : S → A)
    (hσ : MaxValid G σ) (hσ' : MaxValid G σ') {t : S}
    (ht : Reachable G s₀ t) :
    step G σ τ t = step G σ' τ t := by
  change G.step t (action G σ τ t) = G.step t (action G σ' τ t)
  cases hs : G.owner t with
  | max =>
      rw [action_max G σ τ hs, action_max G σ' τ hs]
      exact (hG t ht hs (σ t) (σ' t) (hσ t hs) (hσ' t hs)).1
  | min => rw [action_min G σ τ hs, action_min G σ' τ hs]

theorem weight_apply_eq_of_maxEdgeIrrelevantFrom (G : Arena S A) {s₀ : S}
    (hG : MaxEdgeIrrelevantFrom G s₀) (σ σ' τ : S → A)
    (hσ : MaxValid G σ) (hσ' : MaxValid G σ') {t : S}
    (ht : Reachable G s₀ t) :
    weight G σ τ t = weight G σ' τ t := by
  change G.reward t (action G σ τ t) = G.reward t (action G σ' τ t)
  cases hs : G.owner t with
  | max =>
      rw [action_max G σ τ hs, action_max G σ' τ hs]
      exact (hG t ht hs (σ t) (σ' t) (hσ t hs) (hσ' t hs)).2
  | min => rw [action_min G σ τ hs, action_min G σ' τ hs]

theorem play_eq_of_maxEdgeIrrelevantFrom (G : Arena S A) {s₀ : S}
    (hG : MaxEdgeIrrelevantFrom G s₀) (σ σ' τ : S → A)
    (hσ : MaxValid G σ) (hσ' : MaxValid G σ') (hτ : MinValid G τ)
    (n : ℕ) :
    play G σ τ s₀ n = play G σ' τ s₀ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [play_succ, play_succ, ih]
      exact step_apply_eq_of_maxEdgeIrrelevantFrom G hG σ σ' τ hσ hσ'
        (reachable_play G σ' τ hσ' hτ s₀ n)

theorem weight_play_eq_of_maxEdgeIrrelevantFrom (G : Arena S A) {s₀ : S}
    (hG : MaxEdgeIrrelevantFrom G s₀) (σ σ' τ : S → A)
    (hσ : MaxValid G σ) (hσ' : MaxValid G σ') (hτ : MinValid G τ)
    (n : ℕ) :
    weight G σ τ (play G σ τ s₀ n) = weight G σ' τ (play G σ' τ s₀ n) := by
  rw [play_eq_of_maxEdgeIrrelevantFrom G hG σ σ' τ hσ hσ' hτ n]
  exact weight_apply_eq_of_maxEdgeIrrelevantFrom G hG σ σ' τ hσ hσ'
    (reachable_play G σ' τ hσ' hτ s₀ n)

theorem profileCesaro_eq_of_maxEdgeIrrelevantFrom (G : Arena S A) {s₀ : S}
    (hG : MaxEdgeIrrelevantFrom G s₀) (σ σ' τ : S → A)
    (hσ : MaxValid G σ) (hσ' : MaxValid G σ') (hτ : MinValid G τ)
    (n : ℕ) :
    profileCesaro G σ τ s₀ n = profileCesaro G σ' τ s₀ n := by
  rw [profileCesaro_eq_sum, profileCesaro_eq_sum]
  apply congrArg (fun x : ℝ => x / (n : ℝ))
  apply Finset.sum_congr rfl
  intro k _hk
  exact weight_play_eq_of_maxEdgeIrrelevantFrom G hG σ σ' τ hσ hσ' hτ k

theorem profileValue_eq_of_maxEdgeIrrelevantFrom (G : Arena S A) {s₀ : S}
    (hG : MaxEdgeIrrelevantFrom G s₀) (σ σ' τ : S → A)
    (hσ : MaxValid G σ) (hσ' : MaxValid G σ') (hτ : MinValid G τ) :
    profileValue G σ τ s₀ = profileValue G σ' τ s₀ := by
  have hfun : profileCesaro G σ τ s₀ = profileCesaro G σ' τ s₀ := by
    funext n
    exact profileCesaro_eq_of_maxEdgeIrrelevantFrom G hG σ σ' τ hσ hσ' hτ n
  unfold profileValue
  rw [hfun]

/-! ## Finite-extremum collapse -/

/-- If, against a reference Min strategy, every profile value is independent
of the Min strategy, then the finite max-min and min-max values coincide. -/
theorem maxMinValue_eq_minMaxValue_of_min_independent (G : Arena S A) (s : S)
    (τ₀ : S → A)
    (hindep : ∀ σ ∈ maxStrategies G, ∀ τ ∈ minStrategies G,
      profileValue G σ τ s = profileValue G σ τ₀ s) :
    maxMinValue G s = minMaxValue G s := by
  classical
  let v : (S → A) → ℝ := fun σ => profileValue G σ τ₀ s
  let supv : ℝ := (maxStrategies G).sup' (maxStrategies_nonempty G s) v
  calc
    maxMinValue G s = supv := by
      unfold maxMinValue supv
      apply sup'_congr (maxStrategies_nonempty G s)
      intro σ hσ
      apply inf'_eq_of_forall_eq (minStrategies_nonempty G s)
      intro τ hτ
      exact hindep σ hσ τ hτ
    _ = minMaxValue G s := by
      unfold minMaxValue supv
      symm
      apply inf'_eq_of_forall_eq (minStrategies_nonempty G s)
      intro τ hτ
      apply sup'_congr (maxStrategies_nonempty G s)
      intro σ hσ
      exact hindep σ hσ τ hτ

/-- The dual finite-extremum collapse when every profile value is independent
of the Max strategy, relative to a reference Max strategy. -/
theorem maxMinValue_eq_minMaxValue_of_max_independent (G : Arena S A) (s : S)
    (σ₀ : S → A)
    (hindep : ∀ τ ∈ minStrategies G, ∀ σ ∈ maxStrategies G,
      profileValue G σ τ s = profileValue G σ₀ τ s) :
    maxMinValue G s = minMaxValue G s := by
  classical
  let v : (S → A) → ℝ := fun τ => profileValue G σ₀ τ s
  let infv : ℝ := (minStrategies G).inf' (minStrategies_nonempty G s) v
  calc
    maxMinValue G s = infv := by
      unfold maxMinValue infv
      apply sup'_eq_of_forall_eq (maxStrategies_nonempty G s)
      intro σ hσ
      apply inf'_congr (minStrategies_nonempty G s)
      intro τ hτ
      exact hindep τ hτ σ hσ
    _ = minMaxValue G s := by
      unfold minMaxValue infv
      apply inf'_congr (minStrategies_nonempty G s)
      intro τ hτ
      symm
      apply sup'_eq_of_forall_eq (maxStrategies_nonempty G s)
      intro σ hσ
      exact hindep τ hτ σ hσ

/-! ## Determinacy for the two structural subclasses -/

/-- **Finite memoryless determinacy with irrelevant Min edges.**  All valid
actions at every Min-owned state have identical successors and rewards; Max's
states and actions are arbitrary. -/
theorem maxMinValue_eq_minMaxValue_of_minEdgeIrrelevant (G : Arena S A)
    (hG : MinEdgeIrrelevant G) (s : S) :
    maxMinValue G s = minMaxValue G s := by
  let τ₀ : S → A := defaultMinStrategy G s
  apply maxMinValue_eq_minMaxValue_of_min_independent G s τ₀
  intro σ _hσ τ hτ
  exact profileValue_eq_of_minEdgeIrrelevant G hG σ τ τ₀
    (mem_minStrategies.mp hτ) (defaultMinStrategy_valid G s) s

/-- **Finite memoryless determinacy with irrelevant Max edges.**  All valid
actions at every Max-owned state have identical successors and rewards; Min's
states and actions are arbitrary. -/
theorem maxMinValue_eq_minMaxValue_of_maxEdgeIrrelevant (G : Arena S A)
    (hG : MaxEdgeIrrelevant G) (s : S) :
    maxMinValue G s = minMaxValue G s := by
  let σ₀ : S → A := defaultMaxStrategy G s
  apply maxMinValue_eq_minMaxValue_of_max_independent G s σ₀
  intro τ _hτ σ hσ
  exact profileValue_eq_of_maxEdgeIrrelevant G hG σ σ₀ τ
    (mem_maxStrategies.mp hσ) (defaultMaxStrategy_valid G s) s

/-- The irrelevant-Min subclass also has attained memoryless optimal
strategies at the common value. -/
theorem memorylessDeterminedAt_of_minEdgeIrrelevant (G : Arena S A)
    (hG : MinEdgeIrrelevant G) (s : S) :
    MemorylessDeterminedAt G s (maxMinValue G s) :=
  determined_of_maxMinValue_eq_minMaxValue G s
    (maxMinValue_eq_minMaxValue_of_minEdgeIrrelevant G hG s)

/-- The irrelevant-Max subclass also has attained memoryless optimal
strategies at the common value. -/
theorem memorylessDeterminedAt_of_maxEdgeIrrelevant (G : Arena S A)
    (hG : MaxEdgeIrrelevant G) (s : S) :
    MemorylessDeterminedAt G s (maxMinValue G s) :=
  determined_of_maxMinValue_eq_minMaxValue G s
    (maxMinValue_eq_minMaxValue_of_maxEdgeIrrelevant G hG s)

/-- Combined form of the irrelevant-Min result. -/
theorem finite_memoryless_minimax_of_minEdgeIrrelevant (G : Arena S A)
    (hG : MinEdgeIrrelevant G) (s : S) :
    maxMinValue G s = minMaxValue G s ∧
      MemorylessDeterminedAt G s (maxMinValue G s) :=
  ⟨maxMinValue_eq_minMaxValue_of_minEdgeIrrelevant G hG s,
    memorylessDeterminedAt_of_minEdgeIrrelevant G hG s⟩

/-- Combined form of the irrelevant-Max result. -/
theorem finite_memoryless_minimax_of_maxEdgeIrrelevant (G : Arena S A)
    (hG : MaxEdgeIrrelevant G) (s : S) :
    maxMinValue G s = minMaxValue G s ∧
      MemorylessDeterminedAt G s (maxMinValue G s) :=
  ⟨maxMinValue_eq_minMaxValue_of_maxEdgeIrrelevant G hG s,
    memorylessDeterminedAt_of_maxEdgeIrrelevant G hG s⟩

/-! ## Determinacy from start-state-local irrelevance -/

/-- If Min's actions are irrelevant only on states reachable from `s`, the
finite memoryless max-min and min-max values at `s` still coincide. -/
theorem maxMinValue_eq_minMaxValue_of_minEdgeIrrelevantFrom (G : Arena S A)
    (s : S) (hG : MinEdgeIrrelevantFrom G s) :
    maxMinValue G s = minMaxValue G s := by
  let τ₀ : S → A := defaultMinStrategy G s
  apply maxMinValue_eq_minMaxValue_of_min_independent G s τ₀
  intro σ hσ τ hτ
  exact profileValue_eq_of_minEdgeIrrelevantFrom G hG σ τ τ₀
    (mem_maxStrategies.mp hσ) (mem_minStrategies.mp hτ)
    (defaultMinStrategy_valid G s)

/-- The dual start-state-local irrelevant-Max determinacy theorem. -/
theorem maxMinValue_eq_minMaxValue_of_maxEdgeIrrelevantFrom (G : Arena S A)
    (s : S) (hG : MaxEdgeIrrelevantFrom G s) :
    maxMinValue G s = minMaxValue G s := by
  let σ₀ : S → A := defaultMaxStrategy G s
  apply maxMinValue_eq_minMaxValue_of_max_independent G s σ₀
  intro τ hτ σ hσ
  exact profileValue_eq_of_maxEdgeIrrelevantFrom G hG σ σ₀ τ
    (mem_maxStrategies.mp hσ) (defaultMaxStrategy_valid G s)
    (mem_minStrategies.mp hτ)

theorem memorylessDeterminedAt_of_minEdgeIrrelevantFrom (G : Arena S A)
    (s : S) (hG : MinEdgeIrrelevantFrom G s) :
    MemorylessDeterminedAt G s (maxMinValue G s) :=
  determined_of_maxMinValue_eq_minMaxValue G s
    (maxMinValue_eq_minMaxValue_of_minEdgeIrrelevantFrom G s hG)

theorem memorylessDeterminedAt_of_maxEdgeIrrelevantFrom (G : Arena S A)
    (s : S) (hG : MaxEdgeIrrelevantFrom G s) :
    MemorylessDeterminedAt G s (maxMinValue G s) :=
  determined_of_maxMinValue_eq_minMaxValue G s
    (maxMinValue_eq_minMaxValue_of_maxEdgeIrrelevantFrom G s hG)

/-- Global irrelevant-Min edges imply the start-local hypothesis. -/
theorem minEdgeIrrelevantFrom_of_minEdgeIrrelevant (G : Arena S A)
    (hG : MinEdgeIrrelevant G) (s : S) : MinEdgeIrrelevantFrom G s :=
  fun t _ht => hG t

/-- Global irrelevant-Max edges imply the start-local hypothesis. -/
theorem maxEdgeIrrelevantFrom_of_maxEdgeIrrelevant (G : Arena S A)
    (hG : MaxEdgeIrrelevant G) (s : S) : MaxEdgeIrrelevantFrom G s :=
  fun t _ht => hG t

end SafeAgents.Others.IrrelevantOpponentMeanPayoff
