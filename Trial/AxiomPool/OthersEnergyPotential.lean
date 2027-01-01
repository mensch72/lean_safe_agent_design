import Trial.AxiomPool.OthersMeanPayoff
import Trial.AxiomPool.OthersEnergyGames

/-!
# Energy potential certificate for Max on finite turn-based arenas

This file defines strategy profiles on the finite `Arena`s of
`Trial/AxiomPool/OthersMeanPayoff.lean` and cumulative reward and energy safety
along a memoryless profile.

The main results are:

* `potential_telescope` and `upper_telescope`: along a profile whose potential
  satisfies `V s ≤ reward + V (next s)`, the cumulative reward is at least the
  drop in the potential (and the dual upper bound).
* `MaxPotential G V`: the local Bellman inequality for Max, with an existential
  choice at Max states and a universal condition at Min states.
* `maxStrategy` and `minStrategy`: generic memoryless choices of a valid
  witness at states of one owner, with validity and step lemmas.
* `exists_credit_energySafe_of_maxPotential`: every Max potential at a state
  `s0` yields a nonnegative finite credit and a valid memoryless Max strategy
  such that against every valid memoryless Min strategy all partial energy
  sums from `s0` stay nonnegative.
-/

namespace SafeAgents.Others.EnergyPotential

open Finset Filter
open scoped BigOperators Topology

open SafeAgents.Others.MeanPayoff
open SafeAgents.Others.EnergyGames

variable {S A : Type*} [Fintype S] [Fintype A]

/-! ## Strategies, plays, cumulative reward and energy safety -/

/-- The action selected by a strategy profile: Max uses `σ`, Min uses `τ`. -/
def profile (G : Arena S A) (σ τ : S → A) (s : S) : A :=
  if G.owner s = .max then σ s else τ s

/-- A strategy is valid when it selects a valid action at every state. -/
def ValidStrategy (G : Arena S A) (σ : S → A) : Prop :=
  ∀ s, G.valid s (σ s)

/-- One step of the arena under a strategy profile. -/
def next (G : Arena S A) (σ τ : S → A) (s : S) : S :=
  G.step s (profile G σ τ s)

/-- The reward earned in one step under a strategy profile. -/
def stepReward (G : Arena S A) (σ τ : S → A) (s : S) : ℝ :=
  G.reward s (profile G σ τ s)

@[simp] theorem profile_max (G : Arena S A) (σ τ : S → A) {s : S}
    (hs : G.owner s = .max) : profile G σ τ s = σ s := by
  simp [profile, hs]

@[simp] theorem profile_min (G : Arena S A) (σ τ : S → A) {s : S}
    (hs : G.owner s = .min) : profile G σ τ s = τ s := by
  have hne : G.owner s ≠ .max := by simp [hs]
  simp [profile, hne]

theorem profile_same (G : Arena S A) (σ : S → A) (s : S) :
    profile G σ σ s = σ s := by
  unfold profile
  split_ifs <;> rfl

theorem profile_valid (G : Arena S A) {σ τ : S → A}
    (hσ : ValidStrategy G σ) (hτ : ValidStrategy G τ) :
    ∀ s, G.valid s (profile G σ τ s) := by
  intro s
  unfold profile
  split_ifs with h
  · exact hσ s
  · exact hτ s

/-- Cumulative reward over the first `n` steps from `s` under the profile. -/
def cumReward (G : Arena S A) (σ τ : S → A) (s : S) (n : ℕ) : ℝ :=
  iterCum (next G σ τ) (stepReward G σ τ) s n

@[simp] theorem cumReward_zero (G : Arena S A) (σ τ : S → A) (s : S) :
    cumReward G σ τ s 0 = 0 := by
  simp [cumReward]

@[simp] theorem cumReward_succ (G : Arena S A) (σ τ : S → A) (s : S) (n : ℕ) :
    cumReward G σ τ s (n + 1) =
      cumReward G σ τ s n + stepReward G σ τ ((next G σ τ)^[n] s) := by
  simp [cumReward]

/-- Energy safety from `s` with initial credit `c`: every finite prefix sum of
rewards plus `c` stays nonnegative. -/
def EnergySafe (G : Arena S A) (σ τ : S → A) (s : S) (c : ℝ) : Prop :=
  ∀ n, 0 ≤ c + cumReward G σ τ s n

/-- The first-`n` Cesàro average of the reward along the play. -/
noncomputable def cesaro (G : Arena S A) (σ τ : S → A) (s : S) (n : ℕ) : ℝ :=
  cumReward G σ τ s n / (n : ℝ)

/-! ## Telescoping along a potential -/

/-- If a potential does not decrease along the profile in the sense
`V s ≤ reward + V (next s)`, then cumulative reward is at least the drop in the
potential. -/
theorem potential_telescope (G : Arena S A) (σ τ : S → A) (V : S → ℝ)
    (hstep : ∀ s, V s ≤ stepReward G σ τ s + V (next G σ τ s))
    (s : S) (n : ℕ) :
    V s - V ((next G σ τ)^[n] s) ≤ cumReward G σ τ s n := by
  induction n with
  | zero => simp
  | succ n ih =>
      have h := hstep ((next G σ τ)^[n] s)
      rw [show (next G σ τ)^[n + 1] s = next G σ τ ((next G σ τ)^[n] s) by
        rw [Function.iterate_succ_apply']]
      rw [show n + 1 = n.succ by rfl, cumReward_succ G]
      linarith

/-- If a potential does not increase along the profile in the sense
`reward + V (next s) ≤ V s`, then
`cumulative reward + V (after n steps) ≤ V s`. -/
theorem upper_telescope (G : Arena S A) (σ τ : S → A) (V : S → ℝ)
    (hstep : ∀ s, stepReward G σ τ s + V (next G σ τ s) ≤ V s)
    (s : S) (n : ℕ) :
    cumReward G σ τ s n + V ((next G σ τ)^[n] s) ≤ V s := by
  induction n with
  | zero => simp
  | succ n ih =>
      have h := hstep ((next G σ τ)^[n] s)
      rw [show (next G σ τ)^[n + 1] s = next G σ τ ((next G σ τ)^[n] s) by
        rw [Function.iterate_succ_apply']]
      rw [cumReward_succ G]
      linarith

/-! ## Max potentials and energy safety -/

/-- A Max potential satisfies the local energy Bellman inequality: at Max
states some valid action holds the inequality, at Min states every valid action
does. -/
def MaxPotential (G : Arena S A) (V : S → ℝ) : Prop :=
  ∀ s,
    (G.owner s = .max → ∃ a, G.valid s a ∧
      V s ≤ G.reward s a + V (G.step s a)) ∧
    (G.owner s = .min → ∀ a, G.valid s a →
      V s ≤ G.reward s a + V (G.step s a))

/-- A dual (non-strict) Min potential: at Min states some valid action makes
the potential inequality hold in the opposite direction, at Max states every
valid action does. -/
def MinPotential (G : Arena S A) (V : S → ℝ) : Prop :=
  ∀ s,
    (G.owner s = .min → ∃ a, G.valid s a ∧
      G.reward s a + V (G.step s a) ≤ V s) ∧
    (G.owner s = .max → ∀ a, G.valid s a →
      G.reward s a + V (G.step s a) ≤ V s)

/-- A strict Min potential: Min can force the potential inequality with a
uniform strict drop `ε > 0` at every state. -/
def StrictMinPotential (G : Arena S A) (V : S → ℝ) (ε : ℝ) : Prop :=
  0 < ε ∧ ∀ s,
    (G.owner s = .min → ∃ a, G.valid s a ∧
      G.reward s a + V (G.step s a) ≤ V s - ε) ∧
    (G.owner s = .max → ∀ a, G.valid s a →
      G.reward s a + V (G.step s a) ≤ V s - ε)

/-- Generic memoryless strategy choosing a witness at Max states and an
arbitrary valid action elsewhere. -/
noncomputable def maxStrategy (G : Arena S A) (P : S → A → Prop)
    (hex : ∀ s, G.owner s = .max → ∃ a, G.valid s a ∧ P s a) : S → A :=
  fun s =>
    if h : G.owner s = .max then Classical.choose (hex s h)
    else Classical.choose (G.exists_valid s)

theorem maxStrategy_valid (G : Arena S A) (P : S → A → Prop)
    (hex : ∀ s, G.owner s = .max → ∃ a, G.valid s a ∧ P s a) :
    ValidStrategy G (maxStrategy G P hex) := by
  intro s
  unfold maxStrategy
  split_ifs with h
  · exact (Classical.choose_spec (hex s h)).1
  · exact Classical.choose_spec (G.exists_valid s)

theorem maxStrategy_step (G : Arena S A) (P : S → A → Prop)
    (hex : ∀ s, G.owner s = .max → ∃ a, G.valid s a ∧ P s a)
    (hall : ∀ s, G.owner s = .min → ∀ a, G.valid s a → P s a)
    (τ : S → A) (hτ : ValidStrategy G τ) (s : S) :
    P s (profile G (maxStrategy G P hex) τ s) := by
  by_cases h : G.owner s = .max
  · rw [profile_max G _ τ h]
    unfold maxStrategy
    rw [dif_pos h]
    exact (Classical.choose_spec (hex s h)).2
  · have hmin : G.owner s = .min := by
      cases hown : G.owner s <;> simp_all
    rw [profile_min G _ τ hmin]
    exact hall s hmin (τ s) (hτ s)

/-- Generic memoryless strategy choosing a witness at Min states and an
arbitrary valid action elsewhere. -/
noncomputable def minStrategy (G : Arena S A) (P : S → A → Prop)
    (hex : ∀ s, G.owner s = .min → ∃ a, G.valid s a ∧ P s a) : S → A :=
  fun s =>
    if h : G.owner s = .min then Classical.choose (hex s h)
    else Classical.choose (G.exists_valid s)

theorem minStrategy_valid (G : Arena S A) (P : S → A → Prop)
    (hex : ∀ s, G.owner s = .min → ∃ a, G.valid s a ∧ P s a) :
    ValidStrategy G (minStrategy G P hex) := by
  intro s
  unfold minStrategy
  split_ifs with h
  · exact (Classical.choose_spec (hex s h)).1
  · exact Classical.choose_spec (G.exists_valid s)

theorem minStrategy_step (G : Arena S A) (P : S → A → Prop)
    (hex : ∀ s, G.owner s = .min → ∃ a, G.valid s a ∧ P s a)
    (hall : ∀ s, G.owner s = .max → ∀ a, G.valid s a → P s a)
    (σ : S → A) (hσ : ValidStrategy G σ) (s : S) :
    P s (profile G σ (minStrategy G P hex) s) := by
  by_cases h : G.owner s = .min
  · rw [profile_min G σ _ h]
    unfold minStrategy
    rw [dif_pos h]
    exact (Classical.choose_spec (hex s h)).2
  · have hmax : G.owner s = .max := by
      cases hown : G.owner s <;> simp_all
    rw [profile_max G σ _ hmax]
    exact hall s hmax (σ s) (hσ s)

/-- A finite set of states has a maximum value for any real-valued potential. -/
theorem exists_upper_bound_of_nonempty (V : S → ℝ) (s0 : S) :
    ∃ M : ℝ, V s0 ≤ M ∧ ∀ s, V s ≤ M := by
  classical
  let hne : (Finset.univ : Finset S).Nonempty := ⟨s0, Finset.mem_univ s0⟩
  refine ⟨Finset.univ.sup' hne V, ?_, ?_⟩
  · exact Finset.le_sup' V (Finset.mem_univ s0)
  · intro s
    exact Finset.le_sup' V (Finset.mem_univ s)

/-- A finite set of states has a minimum value for any real-valued potential. -/
theorem exists_lower_bound_of_nonempty (V : S → ℝ) (s0 : S) :
    ∃ m : ℝ, m ≤ V s0 ∧ ∀ s, m ≤ V s := by
  classical
  let hne : (Finset.univ : Finset S).Nonempty := ⟨s0, Finset.mem_univ s0⟩
  refine ⟨Finset.univ.inf' hne V, ?_, ?_⟩
  · exact Finset.inf'_le V (Finset.mem_univ s0)
  · intro s
    exact Finset.inf'_le V (Finset.mem_univ s)

/-- **Max potential gives a finite credit and a memoryless winning strategy.**

From every state there is a nonnegative initial credit `c` and a valid
memoryless Max strategy `σ` such that against every valid memoryless Min
strategy `τ`, all partial energy sums stay nonnegative. -/
theorem exists_credit_energySafe_of_maxPotential (G : Arena S A) (V : S → ℝ)
    (hV : MaxPotential G V) (s0 : S) :
    ∃ c : ℝ, 0 ≤ c ∧ ∃ σ : S → A, ValidStrategy G σ ∧
      ∀ τ : S → A, ValidStrategy G τ → EnergySafe G σ τ s0 c := by
  classical
  let P : S → A → Prop := fun s a =>
    V s ≤ G.reward s a + V (G.step s a)
  have hex : ∀ s, G.owner s = .max → ∃ a, G.valid s a ∧ P s a :=
    fun s hs => (hV s).1 hs
  have hall : ∀ s, G.owner s = .min → ∀ a, G.valid s a → P s a :=
    fun s hs a ha => (hV s).2 hs a ha
  let σ : S → A := maxStrategy G P hex
  have hσ : ValidStrategy G σ := maxStrategy_valid G P hex
  obtain ⟨M, hMs0, hM⟩ := exists_upper_bound_of_nonempty (S := S) V s0
  refine ⟨M - V s0, sub_nonneg.mpr hMs0, σ, hσ, ?_⟩
  intro τ hτ
  have hstep : ∀ s, V s ≤ stepReward G σ τ s + V (next G σ τ s) := by
    intro s
    exact maxStrategy_step G P hex hall τ hτ s
  intro n
  have htel := potential_telescope G σ τ V hstep s0 n
  have hMle := hM ((next G σ τ)^[n] s0)
  linarith
