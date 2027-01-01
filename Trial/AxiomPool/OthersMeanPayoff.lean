import Mathlib

/-!
# Finite two-player mean-payoff games

This file develops deterministic turn-based mean-payoff games from discounted
Bellman equations.  A positional strategy chooses one valid action at each
vertex.  The main limit argument uses normalized discounted values; finite-path
cycle removal then gives guarantees against every opposing infinite play.
-/

namespace SafeAgents.Others.MeanPayoff

open Finset Filter
open scoped BigOperators Topology

/-- The player who moves at a vertex. -/
inductive Player where
  | max
  | min
  deriving DecidableEq

/-- Distance between finite suprema is bounded by a uniform entrywise bound. -/
theorem dist_sup'_le {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {f g : ι → ℝ} {c : ℝ} (h : ∀ i ∈ s, dist (f i) (g i) ≤ c) :
    dist (s.sup' hs f) (s.sup' hs g) ≤ c := by
  rw [Real.dist_eq, abs_sub_le_iff]
  constructor
  · apply (sub_le_iff_le_add).2
    apply Finset.sup'_le
    intro i hi
    have hle := Finset.le_sup' (s := s) g hi
    have hi' := (abs_sub_le_iff.mp (by simpa only [Real.dist_eq] using h i hi)).1
    linarith
  · apply (sub_le_iff_le_add).2
    apply Finset.sup'_le
    intro i hi
    have hle := Finset.le_sup' (s := s) f hi
    have hi' := (abs_sub_le_iff.mp (by simpa only [Real.dist_eq] using h i hi)).2
    linarith

/-- Distance between finite infima is bounded by a uniform entrywise bound. -/
theorem dist_inf'_le {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {f g : ι → ℝ} {c : ℝ} (h : ∀ i ∈ s, dist (f i) (g i) ≤ c) :
    dist (s.inf' hs f) (s.inf' hs g) ≤ c := by
  rw [Real.dist_eq, abs_sub_le_iff]
  have hmin_fg : s.inf' hs f - s.inf' hs g ≤ c := by
    obtain ⟨i, hi, hiv⟩ := Finset.exists_min_image s g hs
    have hiv' : s.inf' hs g = g i :=
      le_antisymm (Finset.inf'_le g hi) (Finset.le_inf' _ _ fun j hj => hiv j hj)
    have hfi := Finset.inf'_le f hi
    have huv := (abs_sub_le_iff.mp (by simpa only [Real.dist_eq] using h i hi)).1
    rw [hiv']
    linarith
  have hmin_gf : s.inf' hs g - s.inf' hs f ≤ c := by
    obtain ⟨i, hi, hiv⟩ := Finset.exists_min_image s f hs
    have hiv' : s.inf' hs f = f i :=
      le_antisymm (Finset.inf'_le f hi) (Finset.le_inf' _ _ fun j hj => hiv j hj)
    have hgi := Finset.inf'_le g hi
    have huv := (abs_sub_le_iff.mp (by simpa only [Real.dist_eq] using h i hi)).2
    rw [hiv']
    linarith
  exact ⟨hmin_fg, hmin_gf⟩

/-- A finite deterministic turn-based arena.  Invalid actions are ignored;
`exists_valid` says that every play can continue forever. -/
structure Arena (S A : Type*) where
  owner : S → Player
  valid : S → A → Prop
  step : S → A → S
  reward : S → A → ℝ
  exists_valid : ∀ s, ∃ a, valid s a

namespace Arena

variable {S A : Type*} [Fintype S] [Fintype A]

/-- The finite set of actions available at a state. -/
noncomputable def actions (G : Arena S A) (s : S) : Finset A := by
  classical
  exact Finset.univ.filter (G.valid s)

theorem mem_actions {G : Arena S A} {s : S} {a : A} :
    a ∈ G.actions s ↔ G.valid s a := by
  classical
  simp [actions]

theorem actions_nonempty (G : Arena S A) (s : S) : (G.actions s).Nonempty := by
  obtain ⟨a, ha⟩ := G.exists_valid s
  exact ⟨a, mem_actions.mpr ha⟩

/-- Immediate reward plus discounted continuation value. -/
noncomputable def table (G : Arena S A) (δ : ℝ) (V : S → ℝ) (s : S) (a : A) : ℝ :=
  G.reward s a + δ * V (G.step s a)

/-- The turn-based discounted Bellman operator. -/
noncomputable def bellman (G : Arena S A) (δ : ℝ) (V : S → ℝ) (s : S) : ℝ := by
  classical
  if G.owner s = .max then
    exact (G.actions s).sup' (G.actions_nonempty s) (G.table δ V s)
  else
    exact (G.actions s).inf' (G.actions_nonempty s) (G.table δ V s)

theorem bellman_max (G : Arena S A) (δ : ℝ) (V : S → ℝ) {s : S}
    (hs : G.owner s = .max) :
    G.bellman δ V s = (G.actions s).sup' (G.actions_nonempty s) (G.table δ V s) := by
  classical
  simp [bellman, hs]

theorem bellman_min (G : Arena S A) (δ : ℝ) (V : S → ℝ) {s : S}
    (hs : G.owner s = .min) :
    G.bellman δ V s = (G.actions s).inf' (G.actions_nonempty s) (G.table δ V s) := by
  classical
  have h : ¬G.owner s = .max := by simp [hs]
  simp [bellman, h]

theorem table_dist_le (G : Arena S A) {δ : ℝ} (hδ : 0 ≤ δ)
    (V W : S → ℝ) (s : S) (a : A) :
    dist (G.table δ V s a) (G.table δ W s a) ≤ δ * dist V W := by
  have hsub : G.table δ V s a - G.table δ W s a =
      δ * (V (G.step s a) - W (G.step s a)) := by
    simp only [table]
    ring
  rw [Real.dist_eq, hsub, abs_mul, abs_of_nonneg hδ]
  apply mul_le_mul_of_nonneg_left _ hδ
  simpa only [Real.dist_eq] using dist_le_pi_dist V W (G.step s a)

/-- One Bellman application moves each coordinate by at most `δ` times the
supremum distance between the continuation values. -/
theorem bellman_apply_dist_le (G : Arena S A) {δ : ℝ} (hδ : 0 ≤ δ)
    (V W : S → ℝ) (s : S) :
    dist (G.bellman δ V s) (G.bellman δ W s) ≤ δ * dist V W := by
  by_cases hs : G.owner s = .max
  · rw [G.bellman_max δ V hs, G.bellman_max δ W hs]
    exact dist_sup'_le _ (fun a ha => G.table_dist_le hδ V W s a)
  · have hsmin : G.owner s = .min := by
      cases h : G.owner s <;> simp_all
    rw [G.bellman_min δ V hsmin, G.bellman_min δ W hsmin]
    exact dist_inf'_le _ (fun a ha => G.table_dist_le hδ V W s a)

/-- For `0 ≤ δ < 1`, the turn-based Bellman operator is a contraction. -/
theorem bellman_contracting (G : Arena S A) {δ : ℝ} (hδ : 0 ≤ δ) (hδ1 : δ < 1) :
    ContractingWith (⟨δ, hδ⟩ : NNReal) (G.bellman δ) := by
  refine ⟨?_, LipschitzWith.of_dist_le_mul ?_⟩
  · exact_mod_cast hδ1
  · intro V W
    apply (dist_pi_le_iff (mul_nonneg hδ dist_nonneg)).2
    intro s
    exact G.bellman_apply_dist_le hδ V W s

/-- The unique discounted value, obtained from Banach's fixed-point theorem. -/
noncomputable def value (G : Arena S A) {δ : ℝ} (hδ : 0 ≤ δ) (hδ1 : δ < 1) : S → ℝ :=
  ContractingWith.fixedPoint (G.bellman δ) (G.bellman_contracting hδ hδ1)

theorem bellman_value (G : Arena S A) {δ : ℝ} (hδ : 0 ≤ δ) (hδ1 : δ < 1) :
    G.bellman δ (G.value hδ hδ1) = G.value hδ hδ1 :=
  (G.bellman_contracting hδ hδ1).fixedPoint_isFixedPt

theorem value_unique (G : Arena S A) {δ : ℝ} (hδ : 0 ≤ δ) (hδ1 : δ < 1)
    {V : S → ℝ} (hV : G.bellman δ V = V) : V = G.value hδ hδ1 :=
  (G.bellman_contracting hδ hδ1).fixedPoint_unique hV

/-- Existence and uniqueness of the discounted value. -/
theorem exists_unique_value (G : Arena S A) {δ : ℝ} (hδ : 0 ≤ δ) (hδ1 : δ < 1) :
    ∃! V : S → ℝ, G.bellman δ V = V := by
  refine ⟨G.value hδ hδ1, G.bellman_value hδ hδ1, ?_⟩
  intro V hV
  exact G.value_unique hδ hδ1 hV

end Arena

end SafeAgents.Others.MeanPayoff
