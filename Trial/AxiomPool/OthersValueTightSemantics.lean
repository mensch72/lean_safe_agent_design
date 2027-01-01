import Trial.AxiomPool.OthersUniformPotential
import Trial.AxiomPool.OthersTwoStateGeneral

/-!
# Value-tight certificates: telescoping and a semantic obstruction

The state-dependent inequalities telescope with the sum of the values at the
visited states.  They do not, by themselves, telescope with the value at the
initial state.  The concrete two-state arena below gives matching value-tight
Max and Min certificates whose certified strategies are not optimal.
-/

namespace SafeAgents.Others.ValueTightSemantics

open Finset Filter
open scoped BigOperators Topology

open SafeAgents.Others.MeanPayoff
open SafeAgents.Others.PotentialMeanPayoff
open SafeAgents.Others.MemorylessProfileEnergy (MaxValid MinValid)
open SafeAgents.Others.MemorylessMeanPayoff

variable {S A : Type*} [Fintype S] [Fintype A]

/-- A global Max lower certificate whose mean at an edge source is that
state's own finite max-min value. -/
def ValueTightMaxCertificate (G : Arena S A) (V : S → ℝ) (σ : Strategy G) : Prop :=
  (∀ s, G.owner s = .max →
    maxMinValue G s + V s - V (G.step s (σ.choose s)) ≤ G.reward s (σ.choose s)) ∧
  (∀ s a, G.owner s = .min → G.valid s a →
    maxMinValue G s + V s - V (G.step s a) ≤ G.reward s a)

/-- A global Min upper certificate whose mean at an edge source is that
state's own finite max-min value. -/
def ValueTightMinCertificate (G : Arena S A) (W : S → ℝ) (τ : Strategy G) : Prop :=
  (∀ s, G.owner s = .min →
    G.reward s (τ.choose s) ≤
      maxMinValue G s + W s - W (G.step s (τ.choose s))) ∧
  (∀ s a, G.owner s = .max → G.valid s a →
    G.reward s a ≤ maxMinValue G s + W s - W (G.step s a))

/-- The sum of the state values along the first `n` states of a play. -/
noncomputable def stateValueSum (G : Arena S A) {s : S} (p : Play G s) (n : ℕ) : ℝ :=
  ∑ k ∈ range n, maxMinValue G (p.state k)

/-- One move of a play following a value-tight Max certificate. -/
theorem edge_lower_of_valueTightMaxCertificate {G : Arena S A} {s : S}
    (p : Play G s) {V : S → ℝ} {σ : Strategy G}
    (hV : ValueTightMaxCertificate G V σ) (hp : FollowsMax G p σ) (n : ℕ) :
    maxMinValue G (p.state n) + V (p.state n) - V (p.state (n + 1)) ≤ p.rewardAt n := by
  simp only [Play.rewardAt]
  rw [p.state_succ n]
  cases howner : G.owner (p.state n) with
  | max =>
      rw [hp n howner]
      exact hV.1 _ howner
  | min =>
      exact hV.2 _ _ howner (p.valid n)

/-- One move of a play following a value-tight Min certificate. -/
theorem edge_upper_of_valueTightMinCertificate {G : Arena S A} {s : S}
    (p : Play G s) {W : S → ℝ} {τ : Strategy G}
    (hV : ValueTightMinCertificate G W τ) (hp : FollowsMin G p τ) (n : ℕ) :
    p.rewardAt n ≤
      maxMinValue G (p.state n) + W (p.state n) - W (p.state (n + 1)) := by
  simp only [Play.rewardAt]
  rw [p.state_succ n]
  cases howner : G.owner (p.state n) with
  | max =>
      exact hV.2 _ _ howner (p.valid n)
  | min =>
      rw [hp n howner]
      exact hV.1 _ howner

/-- Value-tight Max inequalities telescope to the visited-state value sum. -/
theorem rewardSum_lower_of_valueTightMaxCertificate {G : Arena S A} {s : S}
    (p : Play G s) {V : S → ℝ} {σ : Strategy G}
    (hV : ValueTightMaxCertificate G V σ) (hp : FollowsMax G p σ) (n : ℕ) :
    stateValueSum G p n + V s - V (p.state n) ≤ p.rewardSum n := by
  induction n with
  | zero => simp [stateValueSum, p.state_zero]
  | succ n ih =>
      rw [p.rewardSum_succ]
      have h := edge_lower_of_valueTightMaxCertificate p hV hp n
      unfold stateValueSum at ih ⊢
      rw [Finset.sum_range_succ]
      linarith

/-- Value-tight Min inequalities telescope to the visited-state value sum. -/
theorem rewardSum_upper_of_valueTightMinCertificate {G : Arena S A} {s : S}
    (p : Play G s) {W : S → ℝ} {τ : Strategy G}
    (hV : ValueTightMinCertificate G W τ) (hp : FollowsMin G p τ) (n : ℕ) :
    p.rewardSum n ≤ stateValueSum G p n + W s - W (p.state n) := by
  induction n with
  | zero => simp [stateValueSum, p.state_zero]
  | succ n ih =>
      rw [p.rewardSum_succ]
      have h := edge_upper_of_valueTightMinCertificate p hV hp n
      unfold stateValueSum at ih ⊢
      rw [Finset.sum_range_succ]
      linarith

/-- The finite-horizon visited-value sum plus its potential correction. -/
noncomputable def valuePotentialAverage (G : Arena S A) {s : S}
    (p : Play G s) (V : S → ℝ) (n : ℕ) : ℝ :=
  (stateValueSum G p n + V s - V (p.state n)) / (n : ℝ)

/-- Finite-horizon Max lower bound, with the visited-state value average. -/
theorem cesaro_lower_of_valueTightMaxCertificate {G : Arena S A} {s : S}
    (p : Play G s) {V : S → ℝ} {σ : Strategy G}
    (hV : ValueTightMaxCertificate G V σ) (hp : FollowsMax G p σ)
    {n : ℕ} :
    valuePotentialAverage G p V n ≤ p.cesaro n := by
  have hden : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  rw [valuePotentialAverage, Play.cesaro]
  exact div_le_div_of_nonneg_right
    (rewardSum_lower_of_valueTightMaxCertificate p hV hp n) hden

/-- Finite-horizon Min upper bound, with the visited-state value average. -/
theorem cesaro_upper_of_valueTightMinCertificate {G : Arena S A} {s : S}
    (p : Play G s) {W : S → ℝ} {τ : Strategy G}
    (hV : ValueTightMinCertificate G W τ) (hp : FollowsMin G p τ)
    {n : ℕ} :
    p.cesaro n ≤ valuePotentialAverage G p W n := by
  have hden : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  rw [valuePotentialAverage, Play.cesaro]
  exact div_le_div_of_nonneg_right
    (rewardSum_upper_of_valueTightMinCertificate p hV hp n) hden

/-- On a subsingleton state type, a value-tight Max certificate is a constant
certificate and therefore does give the start-value liminf guarantee. -/
theorem liminf_cesaro_ge_of_valueTightMaxCertificate_of_subsingleton
    [Subsingleton S] {G : Arena S A} {s : S} (p : Play G s)
    {V : S → ℝ} {σ : Strategy G}
    (hV : ValueTightMaxCertificate G V σ) (hp : FollowsMax G p σ) :
    maxMinValue G s ≤ liminf (fun n => p.cesaro n) atTop := by
  have hconst : MaxLowerCertificate G (maxMinValue G s) V σ := by
    constructor
    · intro t ht
      have hts : t = s := Subsingleton.elim _ _
      subst t
      exact hV.1 s ht
    · intro t a ht ha
      have hts : t = s := Subsingleton.elim _ _
      subst t
      exact hV.2 s a ht ha
  exact liminf_cesaro_ge_of_maxCertificate p hconst hp

/-- On a subsingleton state type, a value-tight Min certificate is a constant
certificate and therefore does give the start-value limsup guarantee. -/
theorem limsup_cesaro_le_of_valueTightMinCertificate_of_subsingleton
    [Subsingleton S] {G : Arena S A} {s : S} (p : Play G s)
    {W : S → ℝ} {τ : Strategy G}
    (hV : ValueTightMinCertificate G W τ) (hp : FollowsMin G p τ) :
    limsup (fun n => p.cesaro n) atTop ≤ maxMinValue G s := by
  have hconst : MinUpperCertificate G (maxMinValue G s) W τ := by
    constructor
    · intro t ht
      have hts : t = s := Subsingleton.elim _ _
      subst t
      exact hV.1 s ht
    · intro t a ht ha
      have hts : t = s := Subsingleton.elim _ _
      subst t
      exact hV.2 s a ht ha
  exact limsup_cesaro_le_of_minCertificate p hconst hp

/-! ## A two-state arena with nonconstant values

At `false`, Max may take a reward-`10` self-loop or move to `true` for `0`.
At `true`, Min may return to `false` for `10` or take a reward-`0` self-loop.
The action alone determines both the successor and the reward. -/
def obstructionArena : Arena Bool Bool where
  owner s := cond s .min .max
  valid _ _ := True
  step _ a := a
  reward _ a := cond a 0 10
  exists_valid _ := ⟨false, trivial⟩

@[simp] theorem obstructionArena_owner_false :
    obstructionArena.owner false = .max := rfl

@[simp] theorem obstructionArena_owner_true :
    obstructionArena.owner true = .min := rfl

@[simp] theorem obstructionArena_valid (s a : Bool) :
    obstructionArena.valid s a = True := rfl

@[simp] theorem obstructionArena_step (s a : Bool) :
    obstructionArena.step s a = a := rfl

@[simp] theorem obstructionArena_reward (s a : Bool) :
    obstructionArena.reward s a = cond a 0 10 := rfl

/-- The exact finite max-min values: `10` at Max's state and `0` at Min's. -/
noncomputable def obstructionValue (s : Bool) : ℝ := cond s 0 10

/-- Max's optimal action is the reward-`10` self-loop. -/
def optimalMax : Bool → Bool := fun _ => false

/-- Min's optimal action is the reward-`0` self-loop. -/
def optimalMin : Bool → Bool := fun _ => true

/-- A nonoptimal Max action: move to Min's state. -/
def badMax : Bool → Bool := fun _ => true

/-- A nonoptimal Min action: return to Max's state. -/
def badMin : Bool → Bool := fun _ => false

/-- Every Boolean action function is valid in this arena. -/
def obstructionStrategy (f : Bool → Bool) : Strategy obstructionArena where
  choose := f
  valid _ := trivial

theorem mem_maxStrategies_obstruction (σ : Bool → Bool) :
    σ ∈ maxStrategies obstructionArena := by
  rw [mem_maxStrategies]
  intro s _hs
  trivial

theorem mem_minStrategies_obstruction (τ : Bool → Bool) :
    τ ∈ minStrategies obstructionArena := by
  rw [mem_minStrategies]
  intro s _hs
  trivial

theorem badMax_valid : MaxValid obstructionArena badMax := by
  intro s _hs
  trivial

theorem badMin_valid : MinValid obstructionArena badMin := by
  intro s _hs
  trivial

open SafeAgents.Others.TwoStateGeneral

/-- The optimal Max self-loop guarantees the exact value from either start. -/
theorem obstructionValue_le_profileValue_optimalMax (τ : Bool → Bool)
    (_hτ : τ ∈ minStrategies obstructionArena) (s : Bool) :
    obstructionValue s ≤ profileValue obstructionArena optimalMax τ s := by
  rw [profileValue_eq_cycleMeanOf (G := obstructionArena)
    obstructionArena_owner_false obstructionArena_owner_true]
  cases s <;> cases h : τ true <;>
    norm_num [cycleMeanOf, obstructionArena, obstructionValue, optimalMax, h]

/-- The optimal Min self-loop holds every Max response to the exact value. -/
theorem profileValue_optimalMin_le_obstructionValue (σ : Bool → Bool)
    (_hσ : σ ∈ maxStrategies obstructionArena) (s : Bool) :
    profileValue obstructionArena σ optimalMin s ≤ obstructionValue s := by
  rw [profileValue_eq_cycleMeanOf (G := obstructionArena)
    obstructionArena_owner_false obstructionArena_owner_true]
  cases s <;> cases h : σ false <;>
    norm_num [cycleMeanOf, obstructionArena, obstructionValue, optimalMin, h]

/-- Explicit memoryless determinacy at each start's own value. -/
theorem memorylessDetermined_obstruction (s : Bool) :
    MemorylessDeterminedAt obstructionArena s (obstructionValue s) := by
  constructor
  · exact ⟨optimalMax, mem_maxStrategies_obstruction optimalMax,
      fun τ hτ => obstructionValue_le_profileValue_optimalMax τ hτ s⟩
  · exact ⟨optimalMin, mem_minStrategies_obstruction optimalMin,
      fun σ hσ => profileValue_optimalMin_le_obstructionValue σ hσ s⟩

theorem maxMinValue_obstruction (s : Bool) :
    maxMinValue obstructionArena s = obstructionValue s :=
  (maxMinValue_eq_minMaxValue_of_determined obstructionArena s
    (memorylessDetermined_obstruction s)).1

@[simp] theorem maxMinValue_obstruction_false :
    maxMinValue obstructionArena false = 10 := by
  rw [maxMinValue_obstruction]
  norm_num [obstructionValue]

@[simp] theorem maxMinValue_obstruction_true :
    maxMinValue obstructionArena true = 0 := by
  rw [maxMinValue_obstruction]
  norm_num [obstructionValue]

/-- The optimal strategies also have value-tight certificates, now with zero
potential, on this genuinely nonconstant-value arena. -/
theorem optimalMax_valueTightMaxCertificate :
    ValueTightMaxCertificate obstructionArena (fun _ => 0)
      (obstructionStrategy optimalMax) := by
  constructor
  · intro s hs
    cases s <;> norm_num [obstructionStrategy, optimalMax] at *
  · intro s a hs ha
    cases s <;> cases a <;> norm_num [obstructionStrategy, optimalMax] at *

theorem optimalMin_valueTightMinCertificate :
    ValueTightMinCertificate obstructionArena (fun _ => 0)
      (obstructionStrategy optimalMin) := by
  constructor
  · intro s hs
    cases s <;> norm_num [obstructionStrategy, optimalMin] at *
  · intro s a hs ha
    cases s <;> cases a <;> norm_num [obstructionStrategy, optimalMin] at *

theorem obstructionValues_ne :
    maxMinValue obstructionArena false ≠ maxMinValue obstructionArena true := by
  norm_num

/-- Both target certificates exist on an explicit arena whose value is not
constant; the bad certificates below show that existence alone does not make
every certified strategy optimal. -/
theorem exists_valueTightCertificates_nonconstant_obstruction :
    ∃ (V W : Bool → ℝ) (σ τ : Strategy obstructionArena),
      ValueTightMaxCertificate obstructionArena V σ ∧
      ValueTightMinCertificate obstructionArena W τ ∧
      maxMinValue obstructionArena false ≠ maxMinValue obstructionArena true := by
  exact ⟨fun _ => 0, fun _ => 0, obstructionStrategy optimalMax,
    obstructionStrategy optimalMin, optimalMax_valueTightMaxCertificate,
    optimalMin_valueTightMinCertificate, obstructionValues_ne⟩

/-- The potential difference `10` makes both nonoptimal selected edges tight. -/
noncomputable def badPotential : Bool → ℝ := fun s => cond s 10 0

/-- A value-tight Max certificate can certify a nonoptimal Max action. -/
theorem badMax_valueTightMaxCertificate :
    ValueTightMaxCertificate obstructionArena badPotential
      (obstructionStrategy badMax) := by
  constructor
  · intro s hs
    cases s <;> norm_num [obstructionStrategy, badMax, badPotential] at *
  · intro s a hs ha
    cases s <;> cases a <;> norm_num [obstructionStrategy, badMax, badPotential] at *

/-- Dually, a value-tight Min certificate can certify a nonoptimal Min action. -/
theorem badMin_valueTightMinCertificate :
    ValueTightMinCertificate obstructionArena badPotential
      (obstructionStrategy badMin) := by
  constructor
  · intro s hs
    cases s <;> norm_num [obstructionStrategy, badMin, badPotential] at *
  · intro s a hs ha
    cases s <;> cases a <;> norm_num [obstructionStrategy, badMin, badPotential] at *

/-- The two bad strategies generate the two-cycle with rewards `0` and `10`. -/
theorem profileValue_badProfile (s : Bool) :
    profileValue obstructionArena badMax badMin s = 5 := by
  rw [profileValue_eq_cycleMeanOf (G := obstructionArena)
    obstructionArena_owner_false obstructionArena_owner_true]
  cases s <;> norm_num [cycleMeanOf, obstructionArena, badMax, badMin]

/-- The bad Max certificate does not imply its start-state lower value bound. -/
theorem badProfile_false_lt_maxMinValue :
    profileValue obstructionArena badMax badMin false <
      maxMinValue obstructionArena false := by
  rw [profileValue_badProfile, maxMinValue_obstruction_false]
  norm_num

/-- The bad Min certificate does not imply its start-state upper value bound. -/
theorem maxMinValue_true_lt_badProfile :
    maxMinValue obstructionArena true <
      profileValue obstructionArena badMax badMin true := by
  rw [profileValue_badProfile, maxMinValue_obstruction_true]
  norm_num

/-- The valid infinite play generated by the two nonoptimal strategies. -/
noncomputable def badProfilePlay (s : Bool) : Play obstructionArena s :=
  SafeAgents.Others.MemorylessMeanPayoff.profilePlay obstructionArena badMax badMin
    badMax_valid badMin_valid s

theorem followsMax_badProfilePlay (s : Bool) :
    FollowsMax obstructionArena (badProfilePlay s) (obstructionStrategy badMax) := by
  intro n hn
  have hn' : obstructionArena.owner
      (SafeAgents.Others.MemorylessProfileEnergy.play obstructionArena badMax badMin s n) =
        .max := hn
  change SafeAgents.Others.MemorylessProfileEnergy.action obstructionArena badMax badMin
    (SafeAgents.Others.MemorylessProfileEnergy.play obstructionArena badMax badMin s n) =
      badMax (SafeAgents.Others.MemorylessProfileEnergy.play obstructionArena badMax badMin s n)
  simp [SafeAgents.Others.MemorylessProfileEnergy.action, hn']

theorem followsMin_badProfilePlay (s : Bool) :
    FollowsMin obstructionArena (badProfilePlay s) (obstructionStrategy badMin) := by
  intro n hn
  have hn' : obstructionArena.owner
      (SafeAgents.Others.MemorylessProfileEnergy.play obstructionArena badMax badMin s n) =
        .min := hn
  change SafeAgents.Others.MemorylessProfileEnergy.action obstructionArena badMax badMin
    (SafeAgents.Others.MemorylessProfileEnergy.play obstructionArena badMax badMin s n) =
      badMin (SafeAgents.Others.MemorylessProfileEnergy.play obstructionArena badMax badMin s n)
  simp [SafeAgents.Others.MemorylessProfileEnergy.action, hn']

theorem liminf_cesaro_badProfilePlay (s : Bool) :
    liminf (fun n => (badProfilePlay s).cesaro n) atTop = 5 := by
  have hces : (fun n => (badProfilePlay s).cesaro n) =
      profileCesaro obstructionArena badMax badMin s := by
    funext n
    exact SafeAgents.Others.MemorylessMeanPayoff.profilePlay_cesaro obstructionArena
      badMax badMin badMax_valid badMin_valid s n
  rw [hces, (tendsto_profileCesaro obstructionArena badMax badMin s).liminf_eq]
  exact profileValue_badProfile s

theorem limsup_cesaro_badProfilePlay (s : Bool) :
    limsup (fun n => (badProfilePlay s).cesaro n) atTop = 5 := by
  have hces : (fun n => (badProfilePlay s).cesaro n) =
      profileCesaro obstructionArena badMax badMin s := by
    funext n
    exact SafeAgents.Others.MemorylessMeanPayoff.profilePlay_cesaro obstructionArena
      badMax badMin badMax_valid badMin_valid s n
  rw [hces, (tendsto_profileCesaro obstructionArena badMax badMin s).limsup_eq]
  exact profileValue_badProfile s

/-- **Max semantic obstruction.**  A value-tight certificate alone does not
imply the liminf guarantee at the initial state's own `maxMinValue`. -/
theorem exists_valueTightMaxCertificate_without_startValue_guarantee :
    ∃ (V : Bool → ℝ) (σ : Strategy obstructionArena),
      ValueTightMaxCertificate obstructionArena V σ ∧
      ∃ p : Play obstructionArena false, FollowsMax obstructionArena p σ ∧
        liminf (fun n => p.cesaro n) atTop < maxMinValue obstructionArena false := by
  refine ⟨badPotential, obstructionStrategy badMax, badMax_valueTightMaxCertificate,
    badProfilePlay false, followsMax_badProfilePlay false, ?_⟩
  rw [liminf_cesaro_badProfilePlay, maxMinValue_obstruction_false]
  norm_num

/-- **Min semantic obstruction.**  A value-tight certificate alone does not
imply the limsup guarantee at the initial state's own `maxMinValue`. -/
theorem exists_valueTightMinCertificate_without_startValue_guarantee :
    ∃ (W : Bool → ℝ) (τ : Strategy obstructionArena),
      ValueTightMinCertificate obstructionArena W τ ∧
      ∃ p : Play obstructionArena true, FollowsMin obstructionArena p τ ∧
        maxMinValue obstructionArena true < limsup (fun n => p.cesaro n) atTop := by
  refine ⟨badPotential, obstructionStrategy badMin, badMin_valueTightMinCertificate,
    badProfilePlay true, followsMin_badProfilePlay true, ?_⟩
  rw [limsup_cesaro_badProfilePlay, maxMinValue_obstruction_true]
  norm_num

end SafeAgents.Others.ValueTightSemantics
