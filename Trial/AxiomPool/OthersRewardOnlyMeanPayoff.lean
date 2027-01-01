import Trial.AxiomPool.OthersPotentialMeanPayoff
import Trial.AxiomPool.OthersOnePlayerMeanPayoff

/-!
# Mean-payoff determinacy for reward-only arenas

In a reward-only arena, all valid actions at a state have the same successor.
Consequently every valid infinite play has the same state sequence, independently
of either player's history.  Choosing a largest-reward valid action at Max states
and a smallest-reward valid action at Min states therefore gives optimal
memoryless strategies.  The exact value is the mean weight of a repeated-state
cycle of this extremal policy.  No potential certificate is used.
-/

namespace SafeAgents.Others.RewardOnlyMeanPayoff

open Finset Filter
open scoped BigOperators Topology

open SafeAgents.Others.MeanPayoff
open SafeAgents.Others.PotentialMeanPayoff
open SafeAgents.Others.EnergyGames

noncomputable section

variable {S A : Type*}

/-- All valid actions at a state have the same successor.  Rewards may still
depend arbitrarily on the state and action. -/
def SuccessorIndependent (G : Arena S A) : Prop :=
  ∀ s a b, G.valid s a → G.valid s b → G.step s a = G.step s b

/-! ## Extremal immediate-reward actions -/

lemma exists_max_reward_action (G : Arena S A) [Fintype A] (s : S) :
    ∃ a, G.valid s a ∧ ∀ b, G.valid s b → G.reward s b ≤ G.reward s a := by
  classical
  let validActions : Finset A := Finset.univ.filter (G.valid s)
  have hne : validActions.Nonempty := by
    obtain ⟨a, ha⟩ := G.exists_valid s
    exact ⟨a, by simp [validActions, ha]⟩
  obtain ⟨a, ha, hmax⟩ := Finset.exists_max_image validActions (G.reward s) hne
  have ha' : G.valid s a := by simpa [validActions] using ha
  refine ⟨a, ha', fun b hb => hmax b ?_⟩
  simp [validActions, hb]

lemma exists_min_reward_action (G : Arena S A) [Fintype A] (s : S) :
    ∃ a, G.valid s a ∧ ∀ b, G.valid s b → G.reward s a ≤ G.reward s b := by
  classical
  let validActions : Finset A := Finset.univ.filter (G.valid s)
  have hne : validActions.Nonempty := by
    obtain ⟨a, ha⟩ := G.exists_valid s
    exact ⟨a, by simp [validActions, ha]⟩
  obtain ⟨a, ha, hmin⟩ := Finset.exists_min_image validActions (G.reward s) hne
  have ha' : G.valid s a := by simpa [validActions] using ha
  refine ⟨a, ha', fun b hb => hmin b ?_⟩
  simp [validActions, hb]

/-- A valid action with maximal immediate reward. -/
def maxRewardAction (G : Arena S A) [Fintype A] (s : S) : A :=
  Classical.choose (exists_max_reward_action G s)

/-- A valid action with minimal immediate reward. -/
def minRewardAction (G : Arena S A) [Fintype A] (s : S) : A :=
  Classical.choose (exists_min_reward_action G s)

theorem maxRewardAction_valid (G : Arena S A) [Fintype A] (s : S) :
    G.valid s (maxRewardAction G s) :=
  (Classical.choose_spec (exists_max_reward_action G s)).1

theorem minRewardAction_valid (G : Arena S A) [Fintype A] (s : S) :
    G.valid s (minRewardAction G s) :=
  (Classical.choose_spec (exists_min_reward_action G s)).1

theorem reward_le_maxRewardAction (G : Arena S A) [Fintype A] (s : S)
    {a : A} (ha : G.valid s a) :
    G.reward s a ≤ G.reward s (maxRewardAction G s) :=
  (Classical.choose_spec (exists_max_reward_action G s)).2 a ha

theorem minRewardAction_le_reward (G : Arena S A) [Fintype A] (s : S)
    {a : A} (ha : G.valid s a) :
    G.reward s (minRewardAction G s) ≤ G.reward s a :=
  (Classical.choose_spec (exists_min_reward_action G s)).2 a ha

/-- The action optimal for the player who owns the state. -/
def extremalAction (G : Arena S A) [Fintype A] (s : S) : A :=
  if G.owner s = .max then maxRewardAction G s else minRewardAction G s

/-- Immediate reward under `extremalAction`. -/
def extremalReward (G : Arena S A) [Fintype A] (s : S) : ℝ :=
  G.reward s (extremalAction G s)

theorem extremalAction_valid (G : Arena S A) [Fintype A] (s : S) :
    G.valid s (extremalAction G s) := by
  cases h : G.owner s with
  | max => simpa [extremalAction, h] using maxRewardAction_valid G s
  | min => simpa [extremalAction, h] using minRewardAction_valid G s

/-- At a Max state no valid action has larger immediate reward than the
extremal action. -/
theorem reward_le_extremalReward (G : Arena S A) [Fintype A] {s : S}
    (hs : G.owner s = .max) {a : A} (ha : G.valid s a) :
    G.reward s a ≤ extremalReward G s := by
  simpa [extremalReward, extremalAction, hs] using
    reward_le_maxRewardAction G s ha

/-- At a Min state no valid action has smaller immediate reward than the
extremal action. -/
theorem extremalReward_le_reward (G : Arena S A) [Fintype A] {s : S}
    (hs : G.owner s = .min) {a : A} (ha : G.valid s a) :
    extremalReward G s ≤ G.reward s a := by
  simpa [extremalReward, extremalAction, hs] using
    minRewardAction_le_reward G s ha

/-- The owner-wise extremal actions form a valid memoryless strategy. -/
def extremalStrategy (G : Arena S A) [Fintype A] : Strategy G where
  choose := extremalAction G
  valid := extremalAction_valid G

/-! ## The state sequence shared by all valid plays -/

/-- An arbitrary valid action, used only to name the common successor. -/
def defaultAction (G : Arena S A) (s : S) : A :=
  Classical.choose (G.exists_valid s)

theorem defaultAction_valid (G : Arena S A) (s : S) :
    G.valid s (defaultAction G s) :=
  Classical.choose_spec (G.exists_valid s)

/-- The common successor function of a reward-only arena. -/
def fixedNext (G : Arena S A) (s : S) : S :=
  G.step s (defaultAction G s)

/-- The state after `n` moves, independently of the actions chosen. -/
def fixedState (G : Arena S A) (s : S) (n : ℕ) : S :=
  (fixedNext G)^[n] s

@[simp] theorem fixedState_zero (G : Arena S A) (s : S) :
    fixedState G s 0 = s := rfl

theorem fixedState_succ (G : Arena S A) (s : S) (n : ℕ) :
    fixedState G s (n + 1) = fixedNext G (fixedState G s n) := by
  simp only [fixedState, Function.iterate_succ_apply']

/-- Every valid play has the state sequence determined by `fixedNext`. -/
theorem state_eq_fixedState (G : Arena S A) (hG : SuccessorIndependent G)
    {s : S} (p : Play G s) (n : ℕ) :
    p.state n = fixedState G s n := by
  induction n with
  | zero => simpa using p.state_zero
  | succ n ih =>
      calc
        p.state (n + 1) = G.step (p.state n) (p.action n) := p.state_succ n
        _ = G.step (p.state n) (defaultAction G (p.state n)) :=
          hG _ _ _ (p.valid n) (defaultAction_valid G _)
        _ = G.step (fixedState G s n) (defaultAction G (fixedState G s n)) := by
          rw [ih]
        _ = fixedNext G (fixedState G s n) := rfl
        _ = fixedState G s (n + 1) := (fixedState_succ G s n).symm

/-- The extremal one-player policy has the same transition function as the
common successor function. -/
theorem policyNext_extremal_eq_fixedNext (G : Arena S A) [Fintype A]
    (hG : SuccessorIndependent G) :
    SafeAgents.Others.OnePlayerMeanPayoff.policyNext G (extremalAction G) =
      fixedNext G := by
  funext s
  change G.step s (extremalAction G s) = G.step s (defaultAction G s)
  exact hG s _ _ (extremalAction_valid G s) (defaultAction_valid G s)

/-- The extremal one-player policy orbit is the common state sequence. -/
theorem play_extremal_eq_fixedState (G : Arena S A) [Fintype A]
    (hG : SuccessorIndependent G) (s : S) (n : ℕ) :
    SafeAgents.Others.OnePlayerMeanPayoff.play G (extremalAction G) s n =
      fixedState G s n := by
  change (SafeAgents.Others.OnePlayerMeanPayoff.policyNext G
    (extremalAction G))^[n] s = (fixedNext G)^[n] s
  rw [policyNext_extremal_eq_fixedNext G hG]

/-! ## Reference averages and their exact cycle value -/

/-- Reward sum along the common state sequence under extremal actions. -/
def referenceSum (G : Arena S A) [Fintype A] (s : S) (n : ℕ) : ℝ :=
  ∑ k ∈ range n, extremalReward G (fixedState G s k)

/-- Cesàro average along the common state sequence under extremal actions. -/
def referenceCesaro (G : Arena S A) [Fintype A] (s : S) (n : ℕ) : ℝ :=
  referenceSum G s n / (n : ℝ)

/-- The exact mean-payoff value, defined as the limsup of the extremal
one-player policy.  The theorems below identify it with an actual limit and
with a cycle mean. -/
def value (G : Arena S A) [Fintype A] (s : S) : ℝ :=
  SafeAgents.Others.OnePlayerMeanPayoff.limsupCesaro G (extremalAction G) s

/-- The reference average is the Cesàro average of the extremal one-player
policy. -/
theorem referenceCesaro_eq_policyCesaro (G : Arena S A) [Fintype A]
    (hG : SuccessorIndependent G) (s : S) (n : ℕ) :
    referenceCesaro G s n =
      SafeAgents.Others.OnePlayerMeanPayoff.cesaro G (extremalAction G) s n := by
  apply congrArg (fun x : ℝ => x / (n : ℝ))
  apply Finset.sum_congr rfl
  intro k _hk
  change extremalReward G (fixedState G s k) =
    G.reward (SafeAgents.Others.OnePlayerMeanPayoff.play G (extremalAction G) s k)
      (extremalAction G
        (SafeAgents.Others.OnePlayerMeanPayoff.play G (extremalAction G) s k))
  rw [play_extremal_eq_fixedState G hG]
  rfl

/-- The value is the mean weight of any repeated-state cycle of the extremal
one-player policy. -/
theorem value_eq_cycleWeight_over (G : Arena S A) [Fintype S] [Fintype A]
    (s : S) {i j : ℕ} (hij : i < j)
    (heq : (SafeAgents.Others.OnePlayerMeanPayoff.policyNext G
      (extremalAction G))^[i] s =
      (SafeAgents.Others.OnePlayerMeanPayoff.policyNext G
        (extremalAction G))^[j] s) :
    value G s =
      cycleWeight
        (SafeAgents.Others.OnePlayerMeanPayoff.policyNext G (extremalAction G))
        (SafeAgents.Others.OnePlayerMeanPayoff.policyReward G (extremalAction G))
        s i j / ((j - i : ℕ) : ℝ) := by
  simpa only [value] using
    SafeAgents.Others.OnePlayerMeanPayoff.limsup_cesaro_policy_of_repeat
      G (extremalAction G) s hij heq

/-- The reference averages converge to the exact value. -/
theorem tendsto_referenceCesaro_value (G : Arena S A) [Fintype S] [Fintype A]
    (hG : SuccessorIndependent G) (s : S) :
    Tendsto (referenceCesaro G s) atTop (𝓝 (value G s)) := by
  obtain ⟨i, j, hij, heq⟩ := exists_iterate_repeat
    (SafeAgents.Others.OnePlayerMeanPayoff.policyNext G (extremalAction G)) s
  have ht := SafeAgents.Others.OnePlayerMeanPayoff.tendsto_cesaro_policy_of_repeat
    G (extremalAction G) s hij heq
  rw [value_eq_cycleWeight_over G s hij heq]
  have hfun : referenceCesaro G s =
      SafeAgents.Others.OnePlayerMeanPayoff.cesaro G (extremalAction G) s := by
    funext n
    exact referenceCesaro_eq_policyCesaro G hG s n
  rw [hfun]
  exact ht

/-- In a reward-only arena the value is explicitly the mean weight of a
repeated-state cycle of the common successor graph. -/
theorem value_eq_fixedCycleWeight_over (G : Arena S A) [Fintype S] [Fintype A]
    (hG : SuccessorIndependent G) (s : S) {i j : ℕ} (hij : i < j)
    (heq : (fixedNext G)^[i] s = (fixedNext G)^[j] s) :
    value G s = cycleWeight (fixedNext G) (extremalReward G) s i j /
      ((j - i : ℕ) : ℝ) := by
  have heq' : (SafeAgents.Others.OnePlayerMeanPayoff.policyNext G
      (extremalAction G))^[i] s =
      (SafeAgents.Others.OnePlayerMeanPayoff.policyNext G
        (extremalAction G))^[j] s := by
    rw [policyNext_extremal_eq_fixedNext G hG]
    exact heq
  rw [value_eq_cycleWeight_over G s hij heq']
  rw [policyNext_extremal_eq_fixedNext G hG]
  rfl

/-- Some finite repeated-state cycle computes the exact value. -/
theorem exists_fixedCycle_value_eq (G : Arena S A) [Fintype S] [Fintype A]
    (hG : SuccessorIndependent G) (s : S) :
    ∃ i j : ℕ, i < j ∧ (fixedNext G)^[i] s = (fixedNext G)^[j] s ∧
      value G s = cycleWeight (fixedNext G) (extremalReward G) s i j /
        ((j - i : ℕ) : ℝ) := by
  obtain ⟨i, j, hij, heq⟩ := exists_iterate_repeat (fixedNext G) s
  exact ⟨i, j, hij, heq, value_eq_fixedCycleWeight_over G hG s hij heq⟩

/-! ## Pointwise guarantees against history-dependent plays -/

/-- Following the extremal strategy at Max states makes every immediate reward
at least the reference reward: Max's action is maximal and Min's arbitrary
valid action is bounded below by the minimum. -/
theorem extremalReward_le_rewardAt_of_followsMax (G : Arena S A) [Fintype A]
    {s : S} (p : Play G s) (hp : FollowsMax G p (extremalStrategy G)) (n : ℕ) :
    extremalReward G (p.state n) ≤ p.rewardAt n := by
  change G.reward (p.state n) (extremalAction G (p.state n)) ≤
    G.reward (p.state n) (p.action n)
  cases h : G.owner (p.state n) with
  | max =>
      rw [hp n h]
      exact le_rfl
  | min =>
      exact extremalReward_le_reward G h (p.valid n)

/-- Following the extremal strategy at Min states makes every immediate reward
at most the reference reward. -/
theorem rewardAt_le_extremalReward_of_followsMin (G : Arena S A) [Fintype A]
    {s : S} (p : Play G s) (hp : FollowsMin G p (extremalStrategy G)) (n : ℕ) :
    p.rewardAt n ≤ extremalReward G (p.state n) := by
  change G.reward (p.state n) (p.action n) ≤
    G.reward (p.state n) (extremalAction G (p.state n))
  cases h : G.owner (p.state n) with
  | max =>
      exact reward_le_extremalReward G h (p.valid n)
  | min =>
      rw [hp n h]
      exact le_rfl

/-- Every finite reward sum of a play following extremal Max is bounded below
by the reference sum. -/
theorem referenceSum_le_rewardSum_of_followsMax (G : Arena S A) [Fintype A]
    (hG : SuccessorIndependent G) {s : S} (p : Play G s)
    (hp : FollowsMax G p (extremalStrategy G)) (n : ℕ) :
    referenceSum G s n ≤ p.rewardSum n := by
  apply Finset.sum_le_sum
  intro k _hk
  rw [← state_eq_fixedState G hG p k]
  exact extremalReward_le_rewardAt_of_followsMax G p hp k

/-- Every finite reward sum of a play following extremal Min is bounded above
by the reference sum. -/
theorem rewardSum_le_referenceSum_of_followsMin (G : Arena S A) [Fintype A]
    (hG : SuccessorIndependent G) {s : S} (p : Play G s)
    (hp : FollowsMin G p (extremalStrategy G)) (n : ℕ) :
    p.rewardSum n ≤ referenceSum G s n := by
  apply Finset.sum_le_sum
  intro k _hk
  rw [← state_eq_fixedState G hG p k]
  exact rewardAt_le_extremalReward_of_followsMin G p hp k

/-- Finite-horizon lower comparison for every history-dependent Min response. -/
theorem referenceCesaro_le_cesaro_of_followsMax (G : Arena S A) [Fintype A]
    (hG : SuccessorIndependent G) {s : S} (p : Play G s)
    (hp : FollowsMax G p (extremalStrategy G)) (n : ℕ) :
    referenceCesaro G s n ≤ p.cesaro n := by
  exact div_le_div_of_nonneg_right
    (referenceSum_le_rewardSum_of_followsMax G hG p hp n) (Nat.cast_nonneg n)

/-- Finite-horizon upper comparison for every history-dependent Max response. -/
theorem cesaro_le_referenceCesaro_of_followsMin (G : Arena S A) [Fintype A]
    (hG : SuccessorIndependent G) {s : S} (p : Play G s)
    (hp : FollowsMin G p (extremalStrategy G)) (n : ℕ) :
    p.cesaro n ≤ referenceCesaro G s n := by
  exact div_le_div_of_nonneg_right
    (rewardSum_le_referenceSum_of_followsMin G hG p hp n) (Nat.cast_nonneg n)

/-- Extremal Max guarantees the exact value as a Cesàro liminf against every
valid history-dependent opposing play. -/
theorem value_le_liminf_cesaro_of_followsMax (G : Arena S A)
    [Fintype S] [Fintype A] (hG : SuccessorIndependent G) {s : S}
    (p : Play G s) (hp : FollowsMax G p (extremalStrategy G)) :
    value G s ≤ liminf (fun n => p.cesaro n) atTop := by
  refine le_liminf_of_tendsto_of_eventually_le
    (tendsto_referenceCesaro_value G hG s) ?_ (exists_abs_cesaro_le G p)
  exact Eventually.of_forall (referenceCesaro_le_cesaro_of_followsMax G hG p hp)

/-- Extremal Min guarantees the exact value as a Cesàro limsup against every
valid history-dependent opposing play. -/
theorem limsup_cesaro_le_value_of_followsMin (G : Arena S A)
    [Fintype S] [Fintype A] (hG : SuccessorIndependent G) {s : S}
    (p : Play G s) (hp : FollowsMin G p (extremalStrategy G)) :
    limsup (fun n => p.cesaro n) atTop ≤ value G s := by
  refine limsup_le_of_tendsto_of_eventually_le
    (tendsto_referenceCesaro_value G hG s) ?_ (exists_abs_cesaro_le G p)
  exact Eventually.of_forall (cesaro_le_referenceCesaro_of_followsMin G hG p hp)

/-! ## Memoryless determinacy and the joint profile -/

/-- **Potential-free mean-payoff determinacy for reward-only arenas.**  The
same owner-wise extremal memoryless strategy gives both optimal guarantees,
from every initial state and against arbitrary history-dependent opposition. -/
theorem meanPayoff_determinacy_of_successorIndependent (G : Arena S A)
    [Fintype S] [Fintype A] (hG : SuccessorIndependent G) (s : S) :
    (∀ p : Play G s, FollowsMax G p (extremalStrategy G) →
      value G s ≤ liminf (fun n => p.cesaro n) atTop) ∧
    (∀ p : Play G s, FollowsMin G p (extremalStrategy G) →
      limsup (fun n => p.cesaro n) atTop ≤ value G s) := by
  constructor
  · intro p hp
    exact value_le_liminf_cesaro_of_followsMax G hG p hp
  · intro p hp
    exact limsup_cesaro_le_value_of_followsMin G hG p hp

/-- A joint profile using the same strategy on both sides selects that strategy's
action at every state. -/
theorem profileAction_self (G : Arena S A) (σ : Strategy G) (s : S) :
    profileAction G σ σ s = σ.choose s := by
  cases h : G.owner s <;> simp [profileAction, h]

/-- The joint extremal memoryless profile has exactly the reference Cesàro
averages. -/
theorem profilePlay_cesaro_eq_reference (G : Arena S A) [Fintype A]
    (hG : SuccessorIndependent G) (s : S) (n : ℕ) :
    (profilePlay G (extremalStrategy G) (extremalStrategy G) s).cesaro n =
      referenceCesaro G s n := by
  apply congrArg (fun x : ℝ => x / (n : ℝ))
  apply Finset.sum_congr rfl
  intro k _hk
  have hs := state_eq_fixedState G hG
    (profilePlay G (extremalStrategy G) (extremalStrategy G) s) k
  change G.reward
      ((profilePlay G (extremalStrategy G) (extremalStrategy G) s).state k)
      (profileAction G (extremalStrategy G) (extremalStrategy G)
        ((profilePlay G (extremalStrategy G) (extremalStrategy G) s).state k)) =
    G.reward (fixedState G s k) (extremalAction G (fixedState G s k))
  rw [hs, profileAction_self]
  rfl

/-- The joint extremal memoryless profile attains the exact value as an actual
Cesàro limit. -/
theorem tendsto_profilePlay_cesaro_value (G : Arena S A)
    [Fintype S] [Fintype A] (hG : SuccessorIndependent G) (s : S) :
    Tendsto
      (fun n => (profilePlay G (extremalStrategy G) (extremalStrategy G) s).cesaro n)
      atTop (𝓝 (value G s)) := by
  have hfun : (fun n =>
      (profilePlay G (extremalStrategy G) (extremalStrategy G) s).cesaro n) =
      referenceCesaro G s := by
    funext n
    exact profilePlay_cesaro_eq_reference G hG s n
  rw [hfun]
  exact tendsto_referenceCesaro_value G hG s

/-- The joint extremal profile has both Cesàro liminf and limsup equal to the
exact value. -/
theorem profile_liminf_eq_and_limsup_eq_value (G : Arena S A)
    [Fintype S] [Fintype A] (hG : SuccessorIndependent G) (s : S) :
    liminf (fun n =>
      (profilePlay G (extremalStrategy G) (extremalStrategy G) s).cesaro n) atTop =
        value G s ∧
      limsup (fun n =>
      (profilePlay G (extremalStrategy G) (extremalStrategy G) s).cesaro n) atTop =
        value G s := by
  have ht := tendsto_profilePlay_cesaro_value G hG s
  exact ⟨ht.liminf_eq, ht.limsup_eq⟩

end

end SafeAgents.Others.RewardOnlyMeanPayoff
