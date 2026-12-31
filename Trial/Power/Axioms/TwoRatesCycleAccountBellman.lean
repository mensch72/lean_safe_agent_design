import Trial.Power.Axioms.TwoRatesAccountFinite

/-!
# Cyclic two-rate accounts: products and Bellman certificates

This file develops the finite-horizon/certificate side of the account on a finite
directed graph.  The potential theorem is deliberately independent of any
acyclicity assumption: a vertex-indexed bound satisfying the one-step Bellman
inequalities bounds plays of every length, including plays with cycles.
-/

namespace SafeAgents.TwoRates.CycleAccountBellman

open SafeAgents.TwoRates.FiniteHeightAccount

universe u

variable {σ : Type u}
variable {step : σ → σ → Prop}

/-! ### Factor products, cycles, and reachability -/

/-- The product of the edge factors along a finite play.  The empty play has
product one, and appending an edge multiplies on the left. -/
noncomputable def prod (ρ : σ → σ → ℝ) {s t : σ}
    (p : FinitePlay step s t) : ℝ :=
  FinitePlay.recOn p (motive := fun _ _ => ℝ) 1
    (fun {t v} _ _ ih => ρ t v * ih)

@[simp] theorem prod_start (ρ : σ → σ → ℝ) (s : σ) :
    prod (step := step) ρ (FinitePlay.start s) = 1 := rfl

@[simp] theorem prod_extend (ρ : σ → σ → ℝ) {s t v : σ}
    (p : FinitePlay step s t) (h : step t v) :
    prod ρ (p.extend h) = ρ t v * prod ρ p := rfl

theorem prod_nonneg (ρ : σ → σ → ℝ) (hρ : ∀ s t, 0 ≤ ρ s t) {s t : σ}
    (p : FinitePlay step s t) : 0 ≤ prod ρ p := by
  induction p with
  | start => simp
  | extend p h ih =>
    rw [prod_extend]
    exact mul_nonneg (hρ _ _) ih

/-- A cycle is a closed play with at least one edge. -/
def IsCycle (step : σ → σ → Prop) {v : σ} (p : FinitePlay step v v) : Prop :=
  0 < p.length

/-- Reachability includes the empty play, so every vertex reaches itself. -/
def Reachable (step : σ → σ → Prop) (s₀ v : σ) : Prop :=
  Nonempty (FinitePlay step s₀ v)

theorem reachable_self (s : σ) : Reachable step s s :=
  ⟨FinitePlay.start s⟩

theorem Reachable.extend {s₀ t v : σ} (h : Reachable step s₀ t) (hv : step t v) :
    Reachable step s₀ v := by
  obtain ⟨p⟩ := h
  exact ⟨p.extend hv⟩

/-! ### A Bellman potential gives a bound on every play -/

/-- A nonnegative vertex potential dominating all increments and satisfying the
one-step account inequality.  No condition on the length of a play is needed. -/
structure Potential (step : σ → σ → Prop) (u : σ → ℝ) (ρ : σ → σ → ℝ)
    (K : σ → ℝ) : Prop where
  nonneg : ∀ v, 0 ≤ K v
  increment_le : ∀ v, u v ≤ K v
  edge : ∀ {s t : σ}, step s t → u t + ρ s t * K s ≤ K t

/-- The one-step Bellman inequality propagates through an arbitrary finite play. -/
theorem account_le_of_potential (u : σ → ℝ) (ρ : σ → σ → ℝ) (K : σ → ℝ)
    (hρ : ∀ s t, 0 ≤ ρ s t) (hK : Potential step u ρ K) {s t : σ}
    (p : FinitePlay step s t) : p.account u ρ ≤ K t := by
  induction p with
  | start => exact hK.increment_le _
  | @extend t v p h ih =>
    rw [FinitePlay.account_extend]
    calc
      u v + ρ t v * p.account u ρ ≤ u v + ρ t v * K t :=
        add_le_add (le_refl (u v)) (mul_le_mul_of_nonneg_left ih (hρ t v))
      _ ≤ K v := hK.edge h

/-- A finite potential gives one uniform bound for all endpoints and all plays. -/
theorem account_bounded_of_potential [Fintype σ] (u : σ → ℝ) (ρ : σ → σ → ℝ)
    (K : σ → ℝ) (hρ : ∀ s t, 0 ≤ ρ s t) (hK : Potential step u ρ K) {s₀ : σ} :
    ∃ C : ℝ, ∀ t : σ, ∀ p : FinitePlay step s₀ t, p.account u ρ ≤ C := by
  classical
  refine ⟨∑ v : σ, K v, ?_⟩
  intro t p
  calc
    p.account u ρ ≤ K t := account_le_of_potential u ρ K hρ hK p
    _ ≤ ∑ v : σ, K v := by
      exact Finset.single_le_sum (fun v _ => hK.nonneg v) (Finset.mem_univ t)

/-! ### Finite-horizon dynamic programming -/

section Horizon

variable [Fintype σ] [DecidableRel step]

noncomputable local instance : DecidableEq σ := Classical.decEq σ

/-- The Bellman upper value for plays of exactly `n` edges from `s₀`.
At horizon zero only the start vertex is present.  At a successor horizon we
take the supremum over all possible predecessor vertices; a non-edge contributes
zero. -/
noncomputable def horizonValue (step : σ → σ → Prop) [DecidableRel step]
    (u : σ → ℝ) (ρ : σ → σ → ℝ) (s₀ : σ) : ℕ → σ → ℝ := by
  intro n
  induction n with
  | zero => exact fun v => if v = s₀ then u s₀ else 0
  | succ n ih =>
      exact fun v => u v + Finset.univ.sup' ⟨s₀, Finset.mem_univ s₀⟩ (fun t =>
        if step t v then ρ t v * ih t else 0)

@[simp] theorem horizonValue_zero_self (u : σ → ℝ) (ρ : σ → σ → ℝ) (s₀ : σ) :
    horizonValue step u ρ s₀ 0 s₀ = u s₀ := by
  simp [horizonValue]

@[simp] theorem horizonValue_zero_ne (u : σ → ℝ) (ρ : σ → σ → ℝ) {s₀ v : σ}
    (h : v ≠ s₀) : horizonValue step u ρ s₀ 0 v = 0 := by
  simp [horizonValue, h]

theorem horizonValue_succ (u : σ → ℝ) (ρ : σ → σ → ℝ) (s₀ : σ) (n : ℕ) (v : σ) :
    horizonValue step u ρ s₀ (n + 1) v =
      u v + Finset.univ.sup' ⟨s₀, Finset.mem_univ s₀⟩ (fun t =>
        if step t v then ρ t v * horizonValue step u ρ s₀ n t else 0) := by
  rfl

/-- Every play of length `n` is dominated by the horizon-`n` Bellman value at
its endpoint. -/
theorem account_le_horizonValue (u : σ → ℝ) (ρ : σ → σ → ℝ)
    (hρ : ∀ s t, 0 ≤ ρ s t) (s₀ : σ) {t : σ}
    (p : FinitePlay step s₀ t) :
    p.account u ρ ≤ horizonValue step u ρ s₀ p.length t := by
  induction p with
  | start => simp
  | @extend t v p h ih =>
    rw [FinitePlay.account_extend, FinitePlay.length_extend, horizonValue_succ]
    apply add_le_add (le_refl (u v))
    calc
      ρ t v * p.account u ρ ≤ ρ t v * horizonValue step u ρ s₀ p.length t :=
        mul_le_mul_of_nonneg_left ih (hρ t v)
      _ ≤ (if step t v then ρ t v * horizonValue step u ρ s₀ p.length t else 0) := by
        rw [if_pos h]
      _ ≤ Finset.univ.sup' ⟨s₀, Finset.mem_univ s₀⟩ (fun r =>
        if step r v then ρ r v * horizonValue step u ρ s₀ p.length r else 0) := by
        exact Finset.le_sup' (fun r =>
          if step r v then ρ r v * horizonValue step u ρ s₀ p.length r else 0)
          (Finset.mem_univ t)

/-- A potential also bounds every finite-horizon value. -/
theorem horizonValue_le_of_potential (u : σ → ℝ) (ρ : σ → σ → ℝ) (K : σ → ℝ)
    (hρ : ∀ s t, 0 ≤ ρ s t) (hK : Potential step u ρ K) (s₀ : σ) :
    ∀ n v, horizonValue step u ρ s₀ n v ≤ K v := by
  intro n
  induction n with
  | zero =>
      intro v
      by_cases h : v = s₀
      · subst v
        simpa using hK.increment_le s₀
      · rw [horizonValue_zero_ne u ρ h]
        exact hK.nonneg v
  | succ n ih =>
      intro v
      rw [horizonValue_succ]
      have hsup : Finset.univ.sup' ⟨s₀, Finset.mem_univ s₀⟩ (fun t =>
          if step t v then ρ t v * horizonValue step u ρ s₀ n t else 0) ≤
          K v - u v := by
        apply Finset.sup'_le
        intro t ht
        by_cases h : step t v
        · rw [if_pos h]
          calc
            ρ t v * horizonValue step u ρ s₀ n t ≤ ρ t v * K t :=
              mul_le_mul_of_nonneg_left (ih t) (hρ t v)
            _ ≤ K v - u v := by
              have he := hK.edge h
              linarith
        · rw [if_neg h]
          have hu := hK.increment_le v
          linarith
      linarith

end Horizon

end SafeAgents.TwoRates.CycleAccountBellman
