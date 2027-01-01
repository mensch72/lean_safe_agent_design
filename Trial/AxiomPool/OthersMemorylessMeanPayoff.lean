import Trial.AxiomPool.OthersOnePlayerMeanPayoff
import Trial.AxiomPool.OthersPotentialMeanPayoff
import Trial.AxiomPool.OthersProfileEnergy

/-!
# Finite memoryless enumeration for mean-payoff games

This file develops the finite-enumeration approach to mean-payoff games on a
finite deterministic turn-based arena.

Given a joint memoryless profile `(σ, τ)`, the induced self-map of the finite
state space is eventually periodic, so the Cesàro averages of its rewards
converge to the mean weight on a repeated-state cycle.  The long-run value
`profileValue` is therefore the cycle mean, and it is independent of the
chosen repeated-state pair.

We define the finite sets of valid memoryless Max and Min strategies, the
finite max-min and min-max values over joint profiles, and prove the general
minimax inequality `maxMinValue ≤ minMaxValue`.  Equality is characterised by
the existence of memoryless optimal strategies on both sides.
-/

namespace SafeAgents.Others.MemorylessMeanPayoff

open Finset Filter
open scoped BigOperators Topology

open SafeAgents.Others.MeanPayoff
open SafeAgents.Others.EnergyGames
open SafeAgents.Others.MemorylessProfileEnergy
  (MaxValid MinValid action step weight rewardSum play valid_action)
open SafeAgents.Others.PotentialMeanPayoff (Play)

variable {S A : Type*} [Fintype S] [Fintype A]

/-! ## Finite sets of memoryless strategies -/

/-- The finite set of valid memoryless Max strategies (regarded as total
functions `S → A`, valid at every Max-owned state). -/
noncomputable def maxStrategies (G : Arena S A) : Finset (S → A) := by
  classical
  exact Finset.univ.filter (MaxValid G)

theorem mem_maxStrategies {G : Arena S A} {σ : S → A} :
    σ ∈ maxStrategies G ↔ MaxValid G σ := by
  classical
  simp [maxStrategies]

/-- The finite set of valid memoryless Min strategies. -/
noncomputable def minStrategies (G : Arena S A) : Finset (S → A) := by
  classical
  exact Finset.univ.filter (MinValid G)

theorem mem_minStrategies {G : Arena S A} {τ : S → A} :
    τ ∈ minStrategies G ↔ MinValid G τ := by
  classical
  simp [minStrategies]

/-- An arbitrary valid action at a chosen state, used to fill in a memoryless
strategy at states owned by the other player. -/
noncomputable def fallbackAction (G : Arena S A) (s0 : S) : A :=
  Classical.choose (G.exists_valid s0)

theorem fallbackAction_valid (G : Arena S A) (s0 : S) :
    G.valid s0 (fallbackAction G s0) :=
  Classical.choose_spec (G.exists_valid s0)

noncomputable def defaultMaxStrategy (G : Arena S A) (s0 : S) : S → A :=
  fun s => if G.owner s = .max then Classical.choose (G.exists_valid s)
    else fallbackAction G s0

theorem defaultMaxStrategy_valid (G : Arena S A) (s0 : S) :
    MaxValid G (defaultMaxStrategy G s0) := by
  intro s hs
  unfold defaultMaxStrategy
  rw [if_pos hs]
  exact Classical.choose_spec (G.exists_valid s)

noncomputable def defaultMinStrategy (G : Arena S A) (s0 : S) : S → A :=
  fun s => if G.owner s = .min then Classical.choose (G.exists_valid s)
    else fallbackAction G s0

theorem defaultMinStrategy_valid (G : Arena S A) (s0 : S) :
    MinValid G (defaultMinStrategy G s0) := by
  intro s hs
  unfold defaultMinStrategy
  rw [if_pos hs]
  exact Classical.choose_spec (G.exists_valid s)

theorem maxStrategies_nonempty (G : Arena S A) (s0 : S) :
    (maxStrategies G).Nonempty :=
  ⟨defaultMaxStrategy G s0, mem_maxStrategies.mpr (defaultMaxStrategy_valid G s0)⟩

theorem minStrategies_nonempty (G : Arena S A) (s0 : S) :
    (minStrategies G).Nonempty :=
  ⟨defaultMinStrategy G s0, mem_minStrategies.mpr (defaultMinStrategy_valid G s0)⟩

/-! ## Exact value of a joint memoryless profile -/

/-- The first-`n` Cesàro average along a joint memoryless profile. -/
noncomputable def profileCesaro (G : Arena S A) (σ τ : S → A) (s : S) (n : ℕ) : ℝ :=
  rewardSum G σ τ s n / (n : ℝ)

theorem profileCesaro_eq_sum (G : Arena S A) (σ τ : S → A) (s : S) (n : ℕ) :
    profileCesaro G σ τ s n =
      (∑ k ∈ Finset.range n, weight G σ τ ((step G σ τ)^[k] s)) / (n : ℝ) := by
  simp [profileCesaro, rewardSum, iterCum]

/-- The long-run value of a joint memoryless profile, defined as the liminf of
its Cesàro averages (the next results identify it with the cycle mean and
show the Cesàro averages converge to it). -/
noncomputable def profileValue (G : Arena S A) (σ τ : S → A) (s : S) : ℝ :=
  Filter.liminf (profileCesaro G σ τ s) Filter.atTop

/-- The limsup form of the profile value. -/
noncomputable def profileLimsup (G : Arena S A) (σ τ : S → A) (s : S) : ℝ :=
  Filter.limsup (profileCesaro G σ τ s) Filter.atTop

/-- **Cesàro convergence to a repeated-state cycle mean.**  For a joint
memoryless profile, if the induced orbit repeats at `i < j`, then the Cesàro
averages converge to the mean weight on the cycle from `i` to `j`. -/
theorem tendsto_profileCesaro_of_repeat (G : Arena S A) (σ τ : S → A) (s : S)
    {i j : ℕ} (hij : i < j)
    (heq : (step G σ τ)^[i] s = (step G σ τ)^[j] s) :
    Tendsto (profileCesaro G σ τ s) Filter.atTop
      (𝓝 (cycleWeight (step G σ τ) (weight G σ τ) s i j /
        ((j - i : ℕ) : ℝ))) := by
  have h := SafeAgents.Others.OnePlayerMeanPayoff.tendsto_cesaro_iter_of_repeat
    (f := step G σ τ) (w := weight G σ τ) (s := s) hij heq
  have hfun : profileCesaro G σ τ s =
      fun n : ℕ => (∑ k ∈ Finset.range n,
        weight G σ τ ((step G σ τ)^[k] s)) / (n : ℝ) := by
    funext n
    exact profileCesaro_eq_sum G σ τ s n
  rw [hfun]
  exact h

/-- The liminf profile value equals the cycle mean for every repeated-state
pair. -/
theorem profileValue_eq_cycleWeight_of_repeat (G : Arena S A) (σ τ : S → A) (s : S)
    {i j : ℕ} (hij : i < j)
    (heq : (step G σ τ)^[i] s = (step G σ τ)^[j] s) :
    profileValue G σ τ s =
      cycleWeight (step G σ τ) (weight G σ τ) s i j /
        ((j - i : ℕ) : ℝ) := by
  have h := tendsto_profileCesaro_of_repeat G σ τ s hij heq
  simpa [profileValue] using h.liminf_eq

/-- The limsup profile value equals the same cycle mean. -/
theorem profileLimsup_eq_cycleWeight_of_repeat (G : Arena S A) (σ τ : S → A) (s : S)
    {i j : ℕ} (hij : i < j)
    (heq : (step G σ τ)^[i] s = (step G σ τ)^[j] s) :
    profileLimsup G σ τ s =
      cycleWeight (step G σ τ) (weight G σ τ) s i j /
        ((j - i : ℕ) : ℝ) := by
  have h := tendsto_profileCesaro_of_repeat G σ τ s hij heq
  simpa [profileLimsup] using h.limsup_eq

/-- The value of a joint memoryless profile is independent of the chosen
repeated-state pair: its liminf and limsup coincide. -/
theorem profileValue_eq_profileLimsup (G : Arena S A) (σ τ : S → A) (s : S) :
    profileValue G σ τ s = profileLimsup G σ τ s := by
  obtain ⟨i, j, hij, heq⟩ := exists_iterate_repeat (step G σ τ) s
  rw [profileValue_eq_cycleWeight_of_repeat G σ τ s hij heq,
    profileLimsup_eq_cycleWeight_of_repeat G σ τ s hij heq]

/-- For every joint memoryless profile, the Cesàro averages of the reward
sequence actually converge to its profile value. -/
theorem tendsto_profileCesaro (G : Arena S A) (σ τ : S → A) (s : S) :
    Tendsto (profileCesaro G σ τ s) Filter.atTop
      (𝓝 (profileValue G σ τ s)) := by
  obtain ⟨i, j, hij, heq⟩ := exists_iterate_repeat (step G σ τ) s
  have h := tendsto_profileCesaro_of_repeat G σ τ s hij heq
  have hv := profileValue_eq_cycleWeight_of_repeat G σ τ s hij heq
  rw [hv]
  exact h

/-- The infinite valid play generated by a joint memoryless profile. -/
noncomputable def profilePlay (G : Arena S A) (σ τ : S → A)
    (hσ : MaxValid G σ) (hτ : MinValid G τ) (s : S) : Play G s where
  state n := play G σ τ s n
  action n := action G σ τ (play G σ τ s n)
  state_zero := rfl
  valid n := valid_action G hσ hτ (play G σ τ s n)
  state_succ n := by
    simp [play, step, Function.iterate_succ_apply']

@[simp] theorem profilePlay_rewardAt (G : Arena S A) (σ τ : S → A)
    (hσ : MaxValid G σ) (hτ : MinValid G τ) (s : S) (n : ℕ) :
    (profilePlay G σ τ hσ hτ s).rewardAt n =
      weight G σ τ (play G σ τ s n) := by
  simp [Play.rewardAt, weight, profilePlay]

theorem profilePlay_rewardSum (G : Arena S A) (σ τ : S → A)
    (hσ : MaxValid G σ) (hτ : MinValid G τ) (s : S) (n : ℕ) :
    (profilePlay G σ τ hσ hτ s).rewardSum n = rewardSum G σ τ s n := by
  simp [Play.rewardSum, rewardSum, iterCum, play, profilePlay_rewardAt]

theorem profilePlay_cesaro (G : Arena S A) (σ τ : S → A)
    (hσ : MaxValid G σ) (hτ : MinValid G τ) (s : S) (n : ℕ) :
    (profilePlay G σ τ hσ hτ s).cesaro n = profileCesaro G σ τ s n := by
  simp [Play.cesaro, profileCesaro, profilePlay_rewardSum]

/-- A joint memoryless profile is a valid infinite play whose Cesàro averages
converge to its cycle-mean value. -/
theorem profilePlay_tendsto_cesaro (G : Arena S A) (σ τ : S → A)
    (hσ : MaxValid G σ) (hτ : MinValid G τ) (s : S) :
    Tendsto (fun n => (profilePlay G σ τ hσ hτ s).cesaro n) Filter.atTop
      (𝓝 (profileValue G σ τ s)) := by
  simpa [profilePlay_cesaro] using tendsto_profileCesaro G σ τ s

/-! ## Finite max-min and min-max over memoryless profiles -/

/-- The finite max-min value over joint memoryless profiles. -/
noncomputable def maxMinValue (G : Arena S A) (s : S) : ℝ :=
  (maxStrategies G).sup' (maxStrategies_nonempty G s)
    (fun σ => (minStrategies G).inf' (minStrategies_nonempty G s)
      (fun τ => profileValue G σ τ s))

/-- The finite min-max value over joint memoryless profiles. -/
noncomputable def minMaxValue (G : Arena S A) (s : S) : ℝ :=
  (minStrategies G).inf' (minStrategies_nonempty G s)
    (fun τ => (maxStrategies G).sup' (maxStrategies_nonempty G s)
      (fun σ => profileValue G σ τ s))

/-- General finite minimax inequality for the memoryless profile game:
`max-min ≤ min-max`. -/
theorem maxMinValue_le_minMaxValue (G : Arena S A) (s : S) :
    maxMinValue G s ≤ minMaxValue G s := by
  classical
  unfold maxMinValue minMaxValue
  apply Finset.sup'_le
  intro σ hσ
  apply Finset.le_inf'
  intro τ hτ
  calc
    (minStrategies G).inf' (minStrategies_nonempty G s)
        (fun τ' => profileValue G σ τ' s)
        ≤ profileValue G σ τ s := Finset.inf'_le _ hτ
    _ ≤ (maxStrategies G).sup' (maxStrategies_nonempty G s)
          (fun σ' => profileValue G σ' τ s) :=
      Finset.le_sup' (s := maxStrategies G)
        (f := fun σ' => profileValue G σ' τ s) hσ

/-- Memoryless determinacy at `s` with value `v`: some memoryless Max
strategy guarantees at least `v` against all memoryless Min strategies and
some memoryless Min strategy guarantees at most `v` against all memoryless
Max strategies. -/
def MemorylessDeterminedAt (G : Arena S A) (s : S) (v : ℝ) : Prop :=
  (∃ σ ∈ maxStrategies G, ∀ τ ∈ minStrategies G, v ≤ profileValue G σ τ s) ∧
    (∃ τ ∈ minStrategies G, ∀ σ ∈ maxStrategies G, profileValue G σ τ s ≤ v)

/-- If a memoryless Max strategy guarantees `v` and a memoryless Min strategy
guarantees `v`, then both finite minimax values equal `v`. -/
theorem maxMinValue_eq_minMaxValue_of_determined (G : Arena S A) (s : S) {v : ℝ}
    (h : MemorylessDeterminedAt G s v) :
    maxMinValue G s = v ∧ minMaxValue G s = v := by
  classical
  obtain ⟨⟨σ₀, hσ₀, hσ₀low⟩, ⟨τ₀, hτ₀, hτ₀up⟩⟩ := h
  have hA : v ≤ maxMinValue G s := by
    unfold maxMinValue
    have hinf : v ≤ (minStrategies G).inf' (minStrategies_nonempty G s)
        (fun τ => profileValue G σ₀ τ s) := by
      apply Finset.le_inf'
      intro τ hτ
      exact hσ₀low τ hτ
    exact hinf.trans (Finset.le_sup' (s := maxStrategies G)
      (f := fun σ => (minStrategies G).inf' (minStrategies_nonempty G s)
        (fun τ => profileValue G σ τ s)) hσ₀)
  have hB : minMaxValue G s ≤ v := by
    unfold minMaxValue
    calc
      (minStrategies G).inf' (minStrategies_nonempty G s)
          (fun τ => (maxStrategies G).sup' (maxStrategies_nonempty G s)
            (fun σ => profileValue G σ τ s))
          ≤ (maxStrategies G).sup' (maxStrategies_nonempty G s)
              (fun σ => profileValue G σ τ₀ s) :=
            Finset.inf'_le (s := minStrategies G)
              (f := fun τ => (maxStrategies G).sup' (maxStrategies_nonempty G s)
                (fun σ => profileValue G σ τ s)) hτ₀
      _ ≤ v := by
            apply Finset.sup'_le
            intro σ hσ
            exact hτ₀up σ hσ
  have hle := maxMinValue_le_minMaxValue G s
  constructor
  · exact le_antisymm (hle.trans hB) hA
  · exact le_antisymm hB (hA.trans hle)

/-- **Memoryless determinacy from finite minimax equality.**  If the finite
max-min and min-max values over memoryless profiles coincide, then both are
attained by memoryless strategies: there is a memoryless Max strategy
guaranteeing the value against every memoryless Min strategy and a memoryless
Min strategy holding every memoryless Max strategy to it. -/
theorem determined_of_maxMinValue_eq_minMaxValue (G : Arena S A) (s : S)
    (h : maxMinValue G s = minMaxValue G s) :
    MemorylessDeterminedAt G s (maxMinValue G s) := by
  classical
  constructor
  · obtain ⟨σ₀, hσ₀mem, hσ₀eq⟩ :=
      Finset.exists_mem_eq_sup' (s := maxStrategies G)
        (H := maxStrategies_nonempty G s)
        (f := fun σ => (minStrategies G).inf' (minStrategies_nonempty G s)
          (fun τ => profileValue G σ τ s))
    refine ⟨σ₀, hσ₀mem, ?_⟩
    have hinf_eq : (minStrategies G).inf' (minStrategies_nonempty G s)
        (fun τ => profileValue G σ₀ τ s) = maxMinValue G s := by
      rw [maxMinValue]
      exact hσ₀eq.symm
    intro τ hτ
    rw [← hinf_eq]
    exact Finset.inf'_le (s := minStrategies G)
      (f := fun τ' => profileValue G σ₀ τ' s) hτ
  · obtain ⟨τ₀, hτ₀mem, hτ₀eq⟩ :=
      Finset.exists_mem_eq_inf' (s := minStrategies G)
        (H := minStrategies_nonempty G s)
        (f := fun τ => (maxStrategies G).sup' (maxStrategies_nonempty G s)
          (fun σ => profileValue G σ τ s))
    refine ⟨τ₀, hτ₀mem, ?_⟩
    have hsup_eq : (maxStrategies G).sup' (maxStrategies_nonempty G s)
        (fun σ => profileValue G σ τ₀ s) = minMaxValue G s := by
      rw [minMaxValue]
      exact hτ₀eq.symm
    intro σ hσ
    rw [h, ← hsup_eq]
    exact Finset.le_sup' (s := maxStrategies G)
      (f := fun σ' => profileValue G σ' τ₀ s) hσ

end SafeAgents.Others.MemorylessMeanPayoff
