import Trial.AxiomPool.OthersMemorylessMeanPayoff
import Trial.AxiomPool.OthersRewardOnlyMeanPayoff

/-!
# Mean-payoff determinacy with one exceptional state

Every valid action at a state other than `s₀` is a self-loop.  A memoryless
profile started away from `s₀` therefore stays at its initial state forever;
one started at `s₀` either stays there or reaches such an absorbing state in
one step.  We choose an extremal action at every absorbing state and an
extremal one-step value at `s₀`.  The resulting single action function is
optimal for both players, from every initial state.
-/

namespace SafeAgents.Others.OneExceptionalMeanPayoff

open Finset Filter
open scoped BigOperators Topology

open SafeAgents.Others.MeanPayoff
open SafeAgents.Others.MemorylessMeanPayoff
open SafeAgents.Others.MemorylessProfileEnergy
open SafeAgents.Others.EnergyGames (cycleWeight)
open SafeAgents.Others.RewardOnlyMeanPayoff

variable {S A : Type*} [Fintype S] [Fintype A]

/-- All valid actions outside the exceptional state `s₀` are self-loops. -/
def SelfLoopsExcept (G : Arena S A) (s₀ : S) : Prop :=
  ∀ s a, s ≠ s₀ → G.valid s a → G.step s a = s

/-! ## Exact values of absorbing memoryless profiles -/

lemma profileValue_eq_weight_of_step_eq_self (G : Arena S A) (σ τ : S → A)
    {s : S} (h : step G σ τ s = s) :
    profileValue G σ τ s = weight G σ τ s := by
  have hrep : (step G σ τ)^[0] s = (step G σ τ)^[1] s := by
    simp [h]
  have hv := profileValue_eq_cycleWeight_of_repeat G σ τ s
    (i := 0) (j := 1) (by omega) hrep
  simpa [cycleWeight] using hv

lemma profileValue_eq_weight_of_step_eq_of_step_eq_self (G : Arena S A)
    (σ τ : S → A) {s t : S} (hst : step G σ τ s = t)
    (htt : step G σ τ t = t) :
    profileValue G σ τ s = weight G σ τ t := by
  have hrep : (step G σ τ)^[1] s = (step G σ τ)^[2] s := by
    simp [Function.iterate_succ_apply, hst, htt]
  have hv := profileValue_eq_cycleWeight_of_repeat G σ τ s
    (i := 1) (j := 2) (by omega) hrep
  simpa [cycleWeight, Function.iterate_succ_apply, hst] using hv

omit [Fintype S] [Fintype A] in
lemma step_eq_self_of_selfLoopsExcept (G : Arena S A) {s₀ s : S}
    (hG : SelfLoopsExcept G s₀) (hs : s ≠ s₀) (σ τ : S → A)
    (hvalid : G.valid s (action G σ τ s)) :
    step G σ τ s = s := by
  exact hG s (action G σ τ s) hs hvalid

lemma profileValue_eq_reward_of_ne (G : Arena S A) {s₀ s : S}
    (hG : SelfLoopsExcept G s₀) (hs : s ≠ s₀) (σ τ : S → A)
    (hσ : MaxValid G σ) (hτ : MinValid G τ) :
    profileValue G σ τ s = G.reward s (action G σ τ s) := by
  rw [profileValue_eq_weight_of_step_eq_self G σ τ
    (step_eq_self_of_selfLoopsExcept G hG hs σ τ (valid_action G hσ hτ s))]
  rfl

lemma profileValue_eq_reward_step_of_ne (G : Arena S A) {s₀ : S}
    (hG : SelfLoopsExcept G s₀) (σ τ : S → A)
    (hσ : MaxValid G σ) (hτ : MinValid G τ)
    (ht : G.step s₀ (action G σ τ s₀) ≠ s₀) :
    profileValue G σ τ s₀ =
      G.reward (G.step s₀ (action G σ τ s₀))
        (action G σ τ (G.step s₀ (action G σ τ s₀))) := by
  let t := G.step s₀ (action G σ τ s₀)
  have hst : step G σ τ s₀ = t := rfl
  have htt : step G σ τ t = t :=
    step_eq_self_of_selfLoopsExcept G hG ht σ τ (valid_action G hσ hτ t)
  rw [profileValue_eq_weight_of_step_eq_of_step_eq_self G σ τ hst htt]
  rfl

/-! ## Extremal one-step values at the exceptional state -/

/-- The long-run value obtained by taking action `a` at `s₀`, assuming that
all other states use owner-optimal absorbing actions. -/
noncomputable def exitValue (G : Arena S A) (s₀ : S) (a : A) : ℝ := by
  classical
  exact if G.step s₀ a = s₀ then G.reward s₀ a
    else extremalReward G (G.step s₀ a)

lemma exists_max_exitValue (G : Arena S A) (s₀ : S) :
    ∃ a, G.valid s₀ a ∧ ∀ b, G.valid s₀ b →
      exitValue G s₀ b ≤ exitValue G s₀ a := by
  classical
  obtain ⟨a, ha, hmax⟩ := Finset.exists_max_image (G.actions s₀)
    (exitValue G s₀) (G.actions_nonempty s₀)
  exact ⟨a, Arena.mem_actions.mp ha, fun b hb => hmax b (Arena.mem_actions.mpr hb)⟩

lemma exists_min_exitValue (G : Arena S A) (s₀ : S) :
    ∃ a, G.valid s₀ a ∧ ∀ b, G.valid s₀ b →
      exitValue G s₀ a ≤ exitValue G s₀ b := by
  classical
  obtain ⟨a, ha, hmin⟩ := Finset.exists_min_image (G.actions s₀)
    (exitValue G s₀) (G.actions_nonempty s₀)
  exact ⟨a, Arena.mem_actions.mp ha, fun b hb => hmin b (Arena.mem_actions.mpr hb)⟩

noncomputable def maxExitAction (G : Arena S A) (s₀ : S) : A :=
  Classical.choose (exists_max_exitValue G s₀)

noncomputable def minExitAction (G : Arena S A) (s₀ : S) : A :=
  Classical.choose (exists_min_exitValue G s₀)

lemma maxExitAction_valid (G : Arena S A) (s₀ : S) :
    G.valid s₀ (maxExitAction G s₀) :=
  (Classical.choose_spec (exists_max_exitValue G s₀)).1

lemma minExitAction_valid (G : Arena S A) (s₀ : S) :
    G.valid s₀ (minExitAction G s₀) :=
  (Classical.choose_spec (exists_min_exitValue G s₀)).1

lemma exitValue_le_maxExitAction (G : Arena S A) {s₀ : S}
    {a : A} (ha : G.valid s₀ a) :
    exitValue G s₀ a ≤ exitValue G s₀ (maxExitAction G s₀) :=
  (Classical.choose_spec (exists_max_exitValue G s₀)).2 a ha

lemma minExitAction_le_exitValue (G : Arena S A) {s₀ : S}
    {a : A} (ha : G.valid s₀ a) :
    exitValue G s₀ (minExitAction G s₀) ≤ exitValue G s₀ a :=
  (Classical.choose_spec (exists_min_exitValue G s₀)).2 a ha

/-- The owner's optimal action at the exceptional state. -/
noncomputable def bestExitAction (G : Arena S A) (s₀ : S) : A :=
  if G.owner s₀ = .max then maxExitAction G s₀ else minExitAction G s₀

lemma bestExitAction_valid (G : Arena S A) (s₀ : S) :
    G.valid s₀ (bestExitAction G s₀) := by
  cases h : G.owner s₀ with
  | max => simpa [bestExitAction, h] using maxExitAction_valid G s₀
  | min => simpa [bestExitAction, h] using minExitAction_valid G s₀

lemma exitValue_le_bestExitAction_of_max (G : Arena S A)
    {s₀ : S} (howner : G.owner s₀ = .max) {a : A} (ha : G.valid s₀ a) :
    exitValue G s₀ a ≤ exitValue G s₀ (bestExitAction G s₀) := by
  simpa [bestExitAction, howner] using exitValue_le_maxExitAction G ha

lemma bestExitAction_le_exitValue_of_min (G : Arena S A)
    {s₀ : S} (howner : G.owner s₀ = .min) {a : A} (ha : G.valid s₀ a) :
    exitValue G s₀ (bestExitAction G s₀) ≤ exitValue G s₀ a := by
  simpa [bestExitAction, howner] using minExitAction_le_exitValue G ha

/-- The candidate value and the common optimal action function. -/
noncomputable def value (G : Arena S A) (s₀ s : S) : ℝ := by
  classical
  exact if s = s₀ then exitValue G s₀ (bestExitAction G s₀) else extremalReward G s

noncomputable def optimalAction (G : Arena S A) (s₀ s : S) : A := by
  classical
  exact if s = s₀ then bestExitAction G s₀ else extremalAction G s

@[simp] lemma value_self (G : Arena S A) (s₀ : S) :
    value G s₀ s₀ = exitValue G s₀ (bestExitAction G s₀) := by
  simp [value]

@[simp] lemma value_of_ne (G : Arena S A) {s₀ s : S}
    (hs : s ≠ s₀) : value G s₀ s = extremalReward G s := by
  simp [value, hs]

@[simp] lemma optimalAction_self (G : Arena S A) (s₀ : S) :
    optimalAction G s₀ s₀ = bestExitAction G s₀ := by
  simp [optimalAction]

@[simp] lemma optimalAction_of_ne (G : Arena S A) {s₀ s : S}
    (hs : s ≠ s₀) : optimalAction G s₀ s = extremalAction G s := by
  simp [optimalAction, hs]

lemma optimalAction_valid (G : Arena S A) (s₀ s : S) :
    G.valid s (optimalAction G s₀ s) := by
  by_cases hs : s = s₀
  · subst s
    rw [optimalAction_self]
    exact bestExitAction_valid G s₀
  · rw [optimalAction_of_ne G hs]
    exact extremalAction_valid G s

lemma optimalAction_maxValid (G : Arena S A) (s₀ : S) :
    MaxValid G (optimalAction G s₀) := by
  intro s _hs
  exact optimalAction_valid G s₀ s

lemma optimalAction_minValid (G : Arena S A) (s₀ : S) :
    MinValid G (optimalAction G s₀) := by
  intro s _hs
  exact optimalAction_valid G s₀ s

/-! ## One-step saddle comparisons -/

lemma extremalReward_le_weight_optimalAction_left (G : Arena S A)
    {s₀ s : S} (hs : s ≠ s₀) (τ : S → A) (hτ : MinValid G τ) :
    extremalReward G s ≤ weight G (optimalAction G s₀) τ s := by
  change extremalReward G s ≤ G.reward s (action G (optimalAction G s₀) τ s)
  cases howner : G.owner s with
  | max =>
      rw [action_max G _ _ howner, optimalAction_of_ne G hs]
      exact le_rfl
  | min =>
      rw [action_min G _ _ howner]
      exact extremalReward_le_reward G howner (hτ s howner)

lemma weight_optimalAction_right_le_extremalReward (G : Arena S A)
    {s₀ s : S} (hs : s ≠ s₀) (σ : S → A) (hσ : MaxValid G σ) :
    weight G σ (optimalAction G s₀) s ≤ extremalReward G s := by
  change G.reward s (action G σ (optimalAction G s₀) s) ≤ extremalReward G s
  cases howner : G.owner s with
  | max =>
      rw [action_max G _ _ howner]
      exact reward_le_extremalReward G howner (hσ s howner)
  | min =>
      rw [action_min G _ _ howner, optimalAction_of_ne G hs]
      exact le_rfl

lemma exitValue_le_profileValue_optimalAction_left (G : Arena S A)
    {s₀ : S} (hG : SelfLoopsExcept G s₀) (τ : S → A) (hτ : MinValid G τ) :
    exitValue G s₀ (action G (optimalAction G s₀) τ s₀) ≤
      profileValue G (optimalAction G s₀) τ s₀ := by
  let a := action G (optimalAction G s₀) τ s₀
  change exitValue G s₀ a ≤ profileValue G (optimalAction G s₀) τ s₀
  by_cases ht : G.step s₀ a = s₀
  · have hstep : step G (optimalAction G s₀) τ s₀ = s₀ := by
      exact ht
    rw [profileValue_eq_weight_of_step_eq_self G _ _ hstep]
    simp [exitValue, ht, a, weight]
  · have hst : step G (optimalAction G s₀) τ s₀ = G.step s₀ a := rfl
    have htt : step G (optimalAction G s₀) τ (G.step s₀ a) = G.step s₀ a :=
      step_eq_self_of_selfLoopsExcept G hG ht _ _
        (valid_action G (optimalAction_maxValid G s₀) hτ _)
    have hv := profileValue_eq_weight_of_step_eq_of_step_eq_self
      G (optimalAction G s₀) τ hst htt
    rw [hv]
    calc
      exitValue G s₀ a = extremalReward G (G.step s₀ a) := by
        simp [exitValue, ht]
      _ ≤ weight G (optimalAction G s₀) τ (G.step s₀ a) :=
        extremalReward_le_weight_optimalAction_left G ht τ hτ

lemma profileValue_optimalAction_right_le_exitValue (G : Arena S A)
    {s₀ : S} (hG : SelfLoopsExcept G s₀) (σ : S → A) (hσ : MaxValid G σ) :
    profileValue G σ (optimalAction G s₀) s₀ ≤
      exitValue G s₀ (action G σ (optimalAction G s₀) s₀) := by
  let a := action G σ (optimalAction G s₀) s₀
  change profileValue G σ (optimalAction G s₀) s₀ ≤ exitValue G s₀ a
  by_cases ht : G.step s₀ a = s₀
  · have hstep : step G σ (optimalAction G s₀) s₀ = s₀ := by
      exact ht
    rw [profileValue_eq_weight_of_step_eq_self G _ _ hstep]
    simp [exitValue, ht, a, weight]
  · have hst : step G σ (optimalAction G s₀) s₀ = G.step s₀ a := rfl
    have htt : step G σ (optimalAction G s₀) (G.step s₀ a) = G.step s₀ a :=
      step_eq_self_of_selfLoopsExcept G hG ht _ _
        (valid_action G hσ (optimalAction_minValid G s₀) _)
    have hv := profileValue_eq_weight_of_step_eq_of_step_eq_self
      G σ (optimalAction G s₀) hst htt
    rw [hv]
    calc
      weight G σ (optimalAction G s₀) (G.step s₀ a) ≤
          extremalReward G (G.step s₀ a) :=
        weight_optimalAction_right_le_extremalReward G ht σ hσ
      _ = exitValue G s₀ a := by simp [exitValue, ht]

/-! ## Memoryless determinacy from every start state -/

lemma value_le_profileValue_optimalAction_left (G : Arena S A)
    {s₀ : S} (hG : SelfLoopsExcept G s₀) (s : S)
    (τ : S → A) (hτ : MinValid G τ) :
    value G s₀ s ≤ profileValue G (optimalAction G s₀) τ s := by
  by_cases hs : s = s₀
  · subst s
    let a := action G (optimalAction G s₀) τ s₀
    have ha : G.valid s₀ a := by
      exact valid_action G (optimalAction_maxValid G s₀) hτ s₀
    have hvalue : value G s₀ s₀ ≤ exitValue G s₀ a := by
      rw [value_self]
      cases howner : G.owner s₀ with
      | max =>
          have ha_eq : a = bestExitAction G s₀ := by
            dsimp [a]
            rw [action_max G _ _ howner, optimalAction_self]
          rw [ha_eq]
      | min =>
          exact bestExitAction_le_exitValue_of_min G howner ha
    exact hvalue.trans (exitValue_le_profileValue_optimalAction_left G hG τ hτ)
  · rw [value_of_ne G hs, profileValue_eq_reward_of_ne G hG hs _ _
      (optimalAction_maxValid G s₀) hτ]
    exact extremalReward_le_weight_optimalAction_left G hs τ hτ

lemma profileValue_optimalAction_right_le_value (G : Arena S A)
    {s₀ : S} (hG : SelfLoopsExcept G s₀) (s : S)
    (σ : S → A) (hσ : MaxValid G σ) :
    profileValue G σ (optimalAction G s₀) s ≤ value G s₀ s := by
  by_cases hs : s = s₀
  · subst s
    let a := action G σ (optimalAction G s₀) s₀
    have ha : G.valid s₀ a := by
      exact valid_action G hσ (optimalAction_minValid G s₀) s₀
    have hvalue : exitValue G s₀ a ≤ value G s₀ s₀ := by
      rw [value_self]
      cases howner : G.owner s₀ with
      | max =>
          exact exitValue_le_bestExitAction_of_max G howner ha
      | min =>
          have ha_eq : a = bestExitAction G s₀ := by
            dsimp [a]
            rw [action_min G _ _ howner, optimalAction_self]
          rw [ha_eq]
    exact (profileValue_optimalAction_right_le_exitValue G hG σ hσ).trans hvalue
  · rw [profileValue_eq_reward_of_ne G hG hs _ _ hσ
      (optimalAction_minValid G s₀), value_of_ne G hs]
    exact weight_optimalAction_right_le_extremalReward G hs σ hσ

/-- The same valid action function is an optimal memoryless strategy for both
players, with the explicit candidate value `value G s₀ s`. -/
theorem memorylessDeterminedAt_of_selfLoopsExcept (G : Arena S A)
    {s₀ : S} (hG : SelfLoopsExcept G s₀) (s : S) :
    MemorylessDeterminedAt G s (value G s₀ s) := by
  constructor
  · refine ⟨optimalAction G s₀,
      mem_maxStrategies.mpr (optimalAction_maxValid G s₀), ?_⟩
    intro τ hτ
    exact value_le_profileValue_optimalAction_left G hG s τ
      (mem_minStrategies.mp hτ)
  · refine ⟨optimalAction G s₀,
      mem_minStrategies.mpr (optimalAction_minValid G s₀), ?_⟩
    intro σ hσ
    exact profileValue_optimalAction_right_le_value G hG s σ
      (mem_maxStrategies.mp hσ)

theorem maxMinValue_eq_value_of_selfLoopsExcept (G : Arena S A)
    {s₀ : S} (hG : SelfLoopsExcept G s₀) (s : S) :
    maxMinValue G s = value G s₀ s :=
  (maxMinValue_eq_minMaxValue_of_determined G s
    (memorylessDeterminedAt_of_selfLoopsExcept G hG s)).1

theorem minMaxValue_eq_value_of_selfLoopsExcept (G : Arena S A)
    {s₀ : S} (hG : SelfLoopsExcept G s₀) (s : S) :
    minMaxValue G s = value G s₀ s :=
  (maxMinValue_eq_minMaxValue_of_determined G s
    (memorylessDeterminedAt_of_selfLoopsExcept G hG s)).2

/-- **Finite memoryless minimax for arenas with one exceptional state.** -/
theorem maxMinValue_eq_minMaxValue_of_selfLoopsExcept (G : Arena S A)
    {s₀ : S} (hG : SelfLoopsExcept G s₀) (s : S) :
    maxMinValue G s = minMaxValue G s := by
  rw [maxMinValue_eq_value_of_selfLoopsExcept G hG s,
    minMaxValue_eq_value_of_selfLoopsExcept G hG s]

theorem memorylessDetermined_of_selfLoopsExcept (G : Arena S A)
    {s₀ : S} (hG : SelfLoopsExcept G s₀) (s : S) :
    MemorylessDeterminedAt G s (maxMinValue G s) :=
  determined_of_maxMinValue_eq_minMaxValue G s
    (maxMinValue_eq_minMaxValue_of_selfLoopsExcept G hG s)

end SafeAgents.Others.OneExceptionalMeanPayoff
