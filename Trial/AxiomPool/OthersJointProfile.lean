import Trial.AxiomPool.OthersMeanPayoffDeterminacy
import Trial.AxiomPool.OthersHistoryEnergy

/-!
# The Cesàro limit of a joint optimal memoryless profile

Two memoryless strategies determine every state and action of a play that
follows both of them.  Consequently the existing finite-profile convergence
theorem applies to every such play, including when it is presented as an
arbitrary `Play`.  Memoryless determinacy identifies the limiting profile value
with `maxMinValue`; no arbitrary-opponent optimality theorem is needed here.

Scope: this proves the joint-profile corollary (goal 3), in both function and
total-`Strategy` forms.  It does not prove the one-sided guarantees against
arbitrary history-dependent opponents (goal 1) or construct potential
certificates (goal 2).
-/

namespace SafeAgents.Others.JointProfile

open Finset Filter
open scoped BigOperators Topology

open SafeAgents.Others.MeanPayoff
open SafeAgents.Others.PotentialMeanPayoff (Play Strategy FollowsMax FollowsMin)
open SafeAgents.Others.MemorylessProfileEnergy
open SafeAgents.Others.MemorylessMeanPayoff
open SafeAgents.Others.HistoryEnergy (FollowsFixedMax)

variable {S A : Type*}

/-- A play follows the fixed memoryless Min function; Max actions are
unrestricted.  This is the dual of `HistoryEnergy.FollowsFixedMax`. -/
def FollowsFixedMin (G : Arena S A) {s : S} (p : Play G s) (τ : S → A) : Prop :=
  ∀ n, G.owner (p.state n) = .min → p.action n = τ (p.state n)

/-- A play following both memoryless functions has the finite profile orbit as
its state sequence. -/
theorem state_eq_play_of_followsBoth (G : Arena S A) (σ τ : S → A) {s : S}
    (p : Play G s) (hmax : FollowsFixedMax G p σ)
    (hmin : FollowsFixedMin G p τ) (n : ℕ) :
    p.state n = play G σ τ s n := by
  induction n with
  | zero => simpa [play] using p.state_zero
  | succ n ih =>
      have ha : p.action n = action G σ τ (play G σ τ s n) := by
        cases ho : G.owner (play G σ τ s n) with
        | max =>
            rw [action_max G σ τ ho]
            have h := hmax n (show G.owner (p.state n) = .max by rwa [ih])
            rwa [ih] at h
        | min =>
            rw [action_min G σ τ ho]
            have h := hmin n (show G.owner (p.state n) = .min by rwa [ih])
            rwa [ih] at h
      calc
        p.state (n + 1) = G.step (p.state n) (p.action n) := p.state_succ n
        _ = G.step (play G σ τ s n) (action G σ τ (play G σ τ s n)) := by
          rw [ih, ha]
        _ = play G σ τ s (n + 1) := by
          simp [play, step, Function.iterate_succ_apply']

/-- A play following both memoryless functions uses the finite profile action
at every time. -/
theorem action_eq_profileAction_of_followsBoth (G : Arena S A) (σ τ : S → A)
    {s : S} (p : Play G s) (hmax : FollowsFixedMax G p σ)
    (hmin : FollowsFixedMin G p τ) (n : ℕ) :
    p.action n = action G σ τ (play G σ τ s n) := by
  have hs := state_eq_play_of_followsBoth G σ τ p hmax hmin n
  cases ho : G.owner (play G σ τ s n) with
  | max =>
      rw [action_max G σ τ ho]
      have h := hmax n (show G.owner (p.state n) = .max by rwa [hs])
      rwa [hs] at h
  | min =>
      rw [action_min G σ τ ho]
      have h := hmin n (show G.owner (p.state n) = .min by rwa [hs])
      rwa [hs] at h

section Finite

variable [Fintype S] [Fintype A]

omit [Fintype S] [Fintype A] in
/-- The Cesàro averages of a play following both memoryless functions are
exactly the finite profile averages.  Validity is not needed for this
algebraic identification. -/
theorem cesaro_eq_profileCesaro_of_followsBoth (G : Arena S A) (σ τ : S → A)
    {s : S} (p : Play G s) (hmax : FollowsFixedMax G p σ)
    (hmin : FollowsFixedMin G p τ) (n : ℕ) :
    p.cesaro n = profileCesaro G σ τ s n := by
  have hreward (k : ℕ) : p.rewardAt k = weight G σ τ (play G σ τ s k) := by
    simp only [Play.rewardAt, weight]
    rw [state_eq_play_of_followsBoth G σ τ p hmax hmin k,
      action_eq_profileAction_of_followsBoth G σ τ p hmax hmin k]
  have hsum : p.rewardSum n = rewardSum G σ τ s n := by
    unfold Play.rewardSum rewardSum SafeAgents.Others.EnergyGames.iterCum
    apply Finset.sum_congr rfl
    intro k _hk
    exact hreward k
  simp only [Play.cesaro, profileCesaro, hsum]

/-- Both optimal guarantees force the value of their joint profile to be the
common memoryless value. -/
theorem profileValue_eq_maxMinValue_of_optimal (G : Arena S A) (s : S)
    {σ τ : S → A} (hσ : σ ∈ maxStrategies G) (hτ : τ ∈ minStrategies G)
    (hlow : ∀ τ' ∈ minStrategies G,
      maxMinValue G s ≤ profileValue G σ τ' s)
    (hupp : ∀ σ' ∈ maxStrategies G,
      profileValue G σ' τ s ≤ maxMinValue G s) :
    profileValue G σ τ s = maxMinValue G s :=
  le_antisymm (hupp σ hσ) (hlow τ hτ)

/-- **Joint optimal memoryless profiles have the exact value as their Cesàro
limit.**  The strategies are obtained from finite memoryless determinacy.  Any
`Play` following both functions, however it is constructed, has Cesàro averages
converging to `maxMinValue G s`; in particular its liminf and limsup both equal
that value. -/
theorem exists_optimal_memoryless_profile_cesaro (G : Arena S A) (s : S) :
    ∃ σ τ : S → A, MaxValid G σ ∧ MinValid G τ ∧
      ∀ p : Play G s, FollowsFixedMax G p σ → FollowsFixedMin G p τ →
        Tendsto (fun n => p.cesaro n) atTop (𝓝 (maxMinValue G s)) ∧
        liminf (fun n => p.cesaro n) atTop = maxMinValue G s ∧
        limsup (fun n => p.cesaro n) atTop = maxMinValue G s := by
  obtain ⟨⟨σ, hσmem, hσlow⟩, ⟨τ, hτmem, hτupp⟩⟩ :=
    SafeAgents.Others.MeanPayoffDeterminacy.memorylessDetermined G s
  have hσ : MaxValid G σ := mem_maxStrategies.mp hσmem
  have hτ : MinValid G τ := mem_minStrategies.mp hτmem
  have hvalue : profileValue G σ τ s = maxMinValue G s :=
    profileValue_eq_maxMinValue_of_optimal G s hσmem hτmem hσlow hτupp
  refine ⟨σ, τ, hσ, hτ, ?_⟩
  intro p hmax hmin
  have hces : (fun n => p.cesaro n) = profileCesaro G σ τ s := by
    funext n
    exact cesaro_eq_profileCesaro_of_followsBoth G σ τ p hmax hmin n
  have ht : Tendsto (fun n => p.cesaro n) atTop (𝓝 (profileValue G σ τ s)) := by
    rw [hces]
    exact tendsto_profileCesaro G σ τ s
  rw [hvalue] at ht
  exact ⟨ht, ht.liminf_eq, ht.limsup_eq⟩

end Finite

/-! ## Total `Strategy` packaging -/

/-- Complete a Max-valid function to a strategy valid at every state.  At Min
states an arbitrary valid fallback is used; those choices do not affect any
play following this strategy at Max states. -/
noncomputable def toMaxStrategy (G : Arena S A) (σ : S → A)
    (hσ : MaxValid G σ) : Strategy G where
  choose s := if G.owner s = .max then σ s else Classical.choose (G.exists_valid s)
  valid s := by
    by_cases hs : G.owner s = .max
    · simpa [hs] using hσ s hs
    · simpa [hs] using Classical.choose_spec (G.exists_valid s)

/-- Complete a Min-valid function to a strategy valid at every state. -/
noncomputable def toMinStrategy (G : Arena S A) (τ : S → A)
    (hτ : MinValid G τ) : Strategy G where
  choose s := if G.owner s = .min then τ s else Classical.choose (G.exists_valid s)
  valid s := by
    by_cases hs : G.owner s = .min
    · simpa [hs] using hτ s hs
    · simpa [hs] using Classical.choose_spec (G.exists_valid s)

@[simp] theorem choose_toMaxStrategy_of_max (G : Arena S A) (σ : S → A)
    (hσ : MaxValid G σ) {s : S} (hs : G.owner s = .max) :
    (toMaxStrategy G σ hσ).choose s = σ s := by
  simp [toMaxStrategy, hs]

@[simp] theorem choose_toMinStrategy_of_min (G : Arena S A) (τ : S → A)
    (hτ : MinValid G τ) {s : S} (hs : G.owner s = .min) :
    (toMinStrategy G τ hτ).choose s = τ s := by
  simp [toMinStrategy, hs]

section FiniteStrategy

variable [Fintype S] [Fintype A]

omit [Fintype S] [Fintype A] in
/-- The uniqueness theorem also applies directly to total `Strategy` values. -/
theorem cesaro_eq_profileCesaro_of_followsBoth_strategy (G : Arena S A)
    (σ τ : Strategy G) {s : S} (p : Play G s)
    (hmax : FollowsMax G p σ) (hmin : FollowsMin G p τ) (n : ℕ) :
    p.cesaro n = profileCesaro G σ.choose τ.choose s n :=
  cesaro_eq_profileCesaro_of_followsBoth G σ.choose τ.choose p hmax hmin n

/-- **Packaged joint-profile corollary.**  There are total valid memoryless
`Strategy` values, obtained from finite memoryless determinacy, such that every
play following both has full Cesàro convergence to `maxMinValue G s`, with the
same value for its liminf and limsup. -/
theorem exists_optimal_memoryless_strategy_profile_cesaro (G : Arena S A) (s : S) :
    ∃ σ τ : Strategy G,
      ∀ p : Play G s, FollowsMax G p σ → FollowsMin G p τ →
        Tendsto (fun n => p.cesaro n) atTop (𝓝 (maxMinValue G s)) ∧
        liminf (fun n => p.cesaro n) atTop = maxMinValue G s ∧
        limsup (fun n => p.cesaro n) atTop = maxMinValue G s := by
  obtain ⟨σ, τ, hσ, hτ, h⟩ := exists_optimal_memoryless_profile_cesaro G s
  let σ' := toMaxStrategy G σ hσ
  let τ' := toMinStrategy G τ hτ
  refine ⟨σ', τ', ?_⟩
  intro p hmax hmin
  have hmax' : FollowsFixedMax G p σ := by
    intro n hs
    have h := hmax n hs
    change p.action n = (toMaxStrategy G σ hσ).choose (p.state n) at h
    rwa [choose_toMaxStrategy_of_max G σ hσ hs] at h
  have hmin' : FollowsFixedMin G p τ := by
    intro n hs
    have h := hmin n hs
    change p.action n = (toMinStrategy G τ hτ).choose (p.state n) at h
    rwa [choose_toMinStrategy_of_min G τ hτ hs] at h
  exact h p hmax' hmin'

end FiniteStrategy

end SafeAgents.Others.JointProfile
