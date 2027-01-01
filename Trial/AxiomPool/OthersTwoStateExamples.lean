import Trial.AxiomPool.OthersTwoStateGeneral

/-!
# Checked two-state examples with non-binary values

The main example has canonical ownership, two actions at Max's state, and an
alternating cycle of mean `7 / 2`.  It uses only the general profile-value
formula and the finite-memoryless minimax API.
-/

namespace SafeAgents.Others.TwoStateExamples

open Finset Filter
open scoped BigOperators Topology

open SafeAgents.Others.MeanPayoff
open SafeAgents.Others.MemorylessMeanPayoff
open SafeAgents.Others.TwoStateGeneral

/-- Max may either stay at `false` for reward `1` or move to `true` for reward
`2`.  Min's unique valid action returns to `false` for reward `5`. -/
def choiceArena : Arena Bool Bool where
  owner := fun s => match s with
    | false => .max
    | true => .min
  valid := fun s a => match s, a with
    | false, _ => True
    | true, a => a = false
  step := fun s a => match s, a with
    | false, a => a
    | true, _ => false
  reward := fun s a => match s, a with
    | false, false => 1
    | false, true => 2
    | true, false => 5
    | true, true => -7
  exists_valid := fun s => match s with
    | false => ⟨false, trivial⟩
    | true => ⟨false, rfl⟩

theorem choiceArena_owner_false : choiceArena.owner false = .max := rfl

theorem choiceArena_owner_true : choiceArena.owner true = .min := rfl

/-- The alternating Max strategy. -/
def maxOptimal : Bool → Bool := fun s => !s

/-- The unique relevant Min action, extended arbitrarily to `false`. -/
def minOptimal : Bool → Bool := fun _ => false

theorem maxOptimal_mem_maxStrategies :
    maxOptimal ∈ maxStrategies choiceArena := by
  rw [mem_maxStrategies]
  intro s _hs
  cases s <;> simp [maxOptimal, choiceArena]

theorem minOptimal_mem_minStrategies :
    minOptimal ∈ minStrategies choiceArena := by
  rw [mem_minStrategies]
  intro s _hs
  cases s <;> simp [minOptimal, choiceArena]

/-- Against every valid Min strategy, alternating Max gets exactly `7 / 2`. -/
theorem profileValue_maxOptimal (τ : Bool → Bool)
    (hτ : τ ∈ minStrategies choiceArena) (s : Bool) :
    profileValue choiceArena maxOptimal τ s = (7 : ℝ) / 2 := by
  have hτtrue : τ true = false := by
    have h := (mem_minStrategies.mp hτ) true choiceArena_owner_true
    simpa [choiceArena] using h
  rw [profileValue_eq_cycleMeanOf (G := choiceArena)
    choiceArena_owner_false choiceArena_owner_true]
  norm_num [cycleMeanOf, choiceArena, maxOptimal, hτtrue]

/-- The returning Min strategy holds every Max strategy to at most `7 / 2`:
the other Max action only gives the reward-`1` self-loop. -/
theorem profileValue_le_minOptimal (σ : Bool → Bool)
    (_hσ : σ ∈ maxStrategies choiceArena) (s : Bool) :
    profileValue choiceArena σ minOptimal s ≤ (7 : ℝ) / 2 := by
  rw [profileValue_eq_cycleMeanOf (G := choiceArena)
    choiceArena_owner_false choiceArena_owner_true]
  cases h : σ false <;>
    norm_num [cycleMeanOf, choiceArena, minOptimal, h]

/-- Explicit optimal memoryless strategies at the non-binary value `7 / 2`. -/
theorem memorylessDetermined (s : Bool) :
    MemorylessDeterminedAt choiceArena s ((7 : ℝ) / 2) := by
  constructor
  · exact ⟨maxOptimal, maxOptimal_mem_maxStrategies,
      fun τ hτ => (profileValue_maxOptimal τ hτ s).ge⟩
  · exact ⟨minOptimal, minOptimal_mem_minStrategies,
      fun σ hσ => profileValue_le_minOptimal σ hσ s⟩

theorem maxMinValue_eq_sevenHalves (s : Bool) :
    maxMinValue choiceArena s = (7 : ℝ) / 2 :=
  (maxMinValue_eq_minMaxValue_of_determined choiceArena s
    (memorylessDetermined s)).1

theorem minMaxValue_eq_sevenHalves (s : Bool) :
    minMaxValue choiceArena s = (7 : ℝ) / 2 :=
  (maxMinValue_eq_minMaxValue_of_determined choiceArena s
    (memorylessDetermined s)).2

/-- Finite memoryless minimax on the concrete arena, with its exact value. -/
theorem finite_memoryless_minimax (s : Bool) :
    maxMinValue choiceArena s = minMaxValue choiceArena s ∧
      maxMinValue choiceArena s = (7 : ℝ) / 2 := by
  exact ⟨(maxMinValue_eq_sevenHalves s).trans
    (minMaxValue_eq_sevenHalves s).symm, maxMinValue_eq_sevenHalves s⟩

/-! ## Start-dependent values with choices for both players -/

/-- Both states are absorbing.  Max's rewards at `false` are `1` and `3`;
Min's rewards at `true` are `4` and `-2`. -/
def absorbingArena : Arena Bool Bool where
  owner := fun s => match s with
    | false => .max
    | true => .min
  valid := fun _ _ => True
  step := fun s _ => s
  reward := fun s a => match s, a with
    | false, false => 1
    | false, true => 3
    | true, false => 4
    | true, true => -2
  exists_valid := fun _ => ⟨false, trivial⟩

theorem absorbingArena_owner_false : absorbingArena.owner false = .max := rfl

theorem absorbingArena_owner_true : absorbingArena.owner true = .min := rfl

/-- The value is `3` from Max's state and `-2` from Min's state. -/
noncomputable def absorbingValue (s : Bool) : ℝ :=
  if s then -2 else 3

/-- Max chooses the reward-`3` action; Min chooses the reward-`-2` action. -/
def absorbingMaxOptimal : Bool → Bool := fun _ => true

def absorbingMinOptimal : Bool → Bool := fun _ => true

theorem absorbingMaxOptimal_mem :
    absorbingMaxOptimal ∈ maxStrategies absorbingArena := by
  rw [mem_maxStrategies]
  intro s _hs
  simp [absorbingArena]

theorem absorbingMinOptimal_mem :
    absorbingMinOptimal ∈ minStrategies absorbingArena := by
  rw [mem_minStrategies]
  intro s _hs
  simp [absorbingArena]

theorem absorbingValue_le_profileValue_maxOptimal (τ : Bool → Bool)
    (_hτ : τ ∈ minStrategies absorbingArena) (s : Bool) :
    absorbingValue s ≤ profileValue absorbingArena absorbingMaxOptimal τ s := by
  rw [profileValue_eq_cycleMeanOf (G := absorbingArena)
    absorbingArena_owner_false absorbingArena_owner_true]
  cases s <;> cases h : τ true <;>
    norm_num [cycleMeanOf, absorbingArena, absorbingValue,
      absorbingMaxOptimal, h]

theorem profileValue_minOptimal_le_absorbingValue (σ : Bool → Bool)
    (_hσ : σ ∈ maxStrategies absorbingArena) (s : Bool) :
    profileValue absorbingArena σ absorbingMinOptimal s ≤ absorbingValue s := by
  rw [profileValue_eq_cycleMeanOf (G := absorbingArena)
    absorbingArena_owner_false absorbingArena_owner_true]
  cases s <;> cases h : σ false <;>
    norm_num [cycleMeanOf, absorbingArena, absorbingValue,
      absorbingMinOptimal, h]

/-- Both players have optimal memoryless strategies, with different values at
the two initial states. -/
theorem memorylessDetermined_absorbing (s : Bool) :
    MemorylessDeterminedAt absorbingArena s (absorbingValue s) := by
  constructor
  · exact ⟨absorbingMaxOptimal, absorbingMaxOptimal_mem,
      fun τ hτ => absorbingValue_le_profileValue_maxOptimal τ hτ s⟩
  · exact ⟨absorbingMinOptimal, absorbingMinOptimal_mem,
      fun σ hσ => profileValue_minOptimal_le_absorbingValue σ hσ s⟩

theorem maxMinValue_absorbing (s : Bool) :
    maxMinValue absorbingArena s = absorbingValue s :=
  (maxMinValue_eq_minMaxValue_of_determined absorbingArena s
    (memorylessDetermined_absorbing s)).1

theorem minMaxValue_absorbing (s : Bool) :
    minMaxValue absorbingArena s = absorbingValue s :=
  (maxMinValue_eq_minMaxValue_of_determined absorbingArena s
    (memorylessDetermined_absorbing s)).2

theorem finite_memoryless_minimax_absorbing (s : Bool) :
    maxMinValue absorbingArena s = minMaxValue absorbingArena s ∧
      maxMinValue absorbingArena s = absorbingValue s := by
  exact ⟨(maxMinValue_absorbing s).trans (minMaxValue_absorbing s).symm,
    maxMinValue_absorbing s⟩

/-- The two initial states genuinely have different, non-binary values. -/
theorem absorbingValue_false : absorbingValue false = 3 := by
  norm_num [absorbingValue]

theorem absorbingValue_true : absorbingValue true = -2 := by
  norm_num [absorbingValue]

end SafeAgents.Others.TwoStateExamples
