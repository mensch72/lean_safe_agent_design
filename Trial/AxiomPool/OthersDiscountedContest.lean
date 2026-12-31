import Mathlib.Topology.MetricSpace.Contracting
import Trial.AxiomPool.OthersValue

/-!
# Discounted contests that need not end

An `InfiniteContest` is a finite-state stochastic game.  At every state the person and the
others simultaneously choose from finite, nonempty, state-dependent option types.  The reward
and the law of the next state may depend on both choices.  The value is the unique fixed point
of the one-step Shapley operator when the discount is in `[0, 1)`.
-/

namespace SafeAgents.Others.Discounted

open Finset Filter
open scoped Topology

/-- A discounted stochastic game with finitely many states and finite option sets at each state.
The field `transition_law` says that chance chooses the next state according to a law. -/
structure InfiniteContest (S : Type) [Fintype S] (A B : S → Type) where
  reward : ∀ s, A s → B s → ℝ
  transition : ∀ s, A s → B s → S → ℝ
  discount : ℝ
  transition_law : ∀ s a b, SafeAgents.IsLaw (transition s a b)

namespace InfiniteContest

variable {S : Type} [Fintype S] {A B : S → Type}
  [∀ s, Fintype (A s)] [∀ s, Fintype (B s)]
  [∀ s, Nonempty (A s)] [∀ s, Nonempty (B s)]

/-- The one-move table whose entries are immediate reward plus discounted expected continuation. -/
noncomputable def table (G : InfiniteContest S A B) (V : S → ℝ) (s : S) : A s → B s → ℝ :=
  fun a b => G.reward s a b + G.discount * ∑ t, G.transition s a b t * V t

/-- The one-step Shapley operator: take the simultaneous-move minimax value in every state. -/
noncomputable def bellman (G : InfiniteContest S A B) (V : S → ℝ) : S → ℝ :=
  fun s => sureHidden (G.table V s)

/-- If every entry of `M` is at most the corresponding entry of `N` plus `c`, the same
inequality holds between their minimax values. -/
theorem sureHidden_le_add_of_entry_le {I J : Type} [Fintype I] [Fintype J]
    [Nonempty I] [Nonempty J] {M N : I → J → ℝ} {c : ℝ}
    (h : ∀ a b, M a b ≤ N a b + c) :
    sureHidden M ≤ sureHidden N + c := by
  obtain ⟨y, hy, hN⟩ := (sureHidden_spec N).2
  apply sureHidden_le hy
  intro a
  calc
    otherMix y M a ≤ ∑ b, y b * (N a b + c) :=
      sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (h a b) (hy.1 b)
    _ = otherMix y N a + c := by
      simp only [otherMix, mul_add, sum_add_distrib, ← sum_mul, hy.2, one_mul]
    _ ≤ sureHidden N + c := add_le_add (hN a) le_rfl

/-- The minimax value is nonexpansive for the sup distance between two tables. -/
theorem sureHidden_dist_le_of_entry_dist {I J : Type} [Fintype I] [Fintype J]
    [Nonempty I] [Nonempty J] {M N : I → J → ℝ} {c : ℝ}
    (h : ∀ a b, dist (M a b) (N a b) ≤ c) :
    dist (sureHidden M) (sureHidden N) ≤ c := by
  rw [Real.dist_eq, abs_sub_le_iff]
  constructor
  · have h' : ∀ a b, M a b ≤ N a b + c := by
      intro a b
      have hab := (abs_sub_le_iff.mp (by simpa only [Real.dist_eq] using h a b)).1
      linarith
    have := sureHidden_le_add_of_entry_le h'
    linarith
  · have h' : ∀ a b, N a b ≤ M a b + c := by
      intro a b
      have hab := (abs_sub_le_iff.mp (by simpa only [Real.dist_eq] using h a b)).2
      linarith
    have := sureHidden_le_add_of_entry_le h'
    linarith

/-- The minimax value of a constant table is that constant. -/
theorem sureHidden_const {I J : Type} [Fintype I] [Fintype J]
    [Nonempty I] [Nonempty J] (c : ℝ) :
    sureHidden (fun _ : I => fun _ : J => c) = c := by
  obtain ⟨⟨x, hx, h1⟩, y, hy, h2⟩ :=
    sureHidden_spec (fun _ : I => fun _ : J => c)
  have ex (b : J) : ownMix x (fun _ : I => fun _ : J => c) b = c := by
    simp only [ownMix, ← sum_mul, hx.2, one_mul]
  have ey (a : I) : otherMix y (fun _ : I => fun _ : J => c) a = c := by
    simp only [otherMix, ← sum_mul, hy.2, one_mul]
  apply le_antisymm
  · have h := h1 (Classical.arbitrary J)
    rwa [ex] at h
  · have h := h2 (Classical.arbitrary I)
    rwa [ey] at h

/-- A law takes expectations nonexpansively with respect to the sup distance. -/
theorem abs_expected_sub_le {p : S → ℝ} (hp : SafeAgents.IsLaw p) (V W : S → ℝ) :
    |(∑ t, p t * V t) - ∑ t, p t * W t| ≤ dist V W := by
  have upper : (∑ t, p t * V t) - (∑ t, p t * W t) ≤ dist V W := by
    have e : (∑ t, p t * V t) - (∑ t, p t * W t) =
        ∑ t, p t * (V t - W t) := by
      simp only [mul_sub, sum_sub_distrib]
    rw [e]
    apply mean_le hp
    intro t
    have ht := dist_le_pi_dist V W t
    exact (abs_sub_le_iff.mp (by simpa only [Real.dist_eq] using ht)).1
  rw [abs_sub_le_iff]
  refine ⟨upper, ?_⟩
  have e : (∑ t, p t * W t) - (∑ t, p t * V t) =
      ∑ t, p t * (W t - V t) := by
    simp only [mul_sub, sum_sub_distrib]
  rw [e]
  apply mean_le hp
  intro t
  have ht := dist_le_pi_dist W V t
  rw [dist_comm W V] at ht
  exact (abs_sub_le_iff.mp (by simpa only [Real.dist_eq] using ht)).1

/-- One application of the Shapley operator moves each coordinate by at most `δ` times the
sup distance between the old continuation values. -/
theorem bellman_apply_dist_le (G : InfiniteContest S A B) (hδ : 0 ≤ G.discount)
    (V W : S → ℝ) (s : S) :
    dist (G.bellman V s) (G.bellman W s) ≤ G.discount * dist V W := by
  apply sureHidden_dist_le_of_entry_dist
  intro a b
  have htable : G.table V s a b - G.table W s a b =
      G.discount * ((∑ t, G.transition s a b t * V t) -
        ∑ t, G.transition s a b t * W t) := by
    simp only [table]
    ring
  rw [Real.dist_eq, htable, abs_mul, abs_of_nonneg hδ]
  exact mul_le_mul_of_nonneg_left
    (abs_expected_sub_le (G.transition_law s a b) V W) hδ

/-- For `0 ≤ δ < 1`, the Shapley operator is a contraction with constant `δ`. -/
theorem bellman_contracting (G : InfiniteContest S A B) (hδ : 0 ≤ G.discount)
    (hδ1 : G.discount < 1) :
    ContractingWith (⟨G.discount, hδ⟩ : NNReal) G.bellman := by
  refine ⟨?_, LipschitzWith.of_dist_le_mul ?_⟩
  · exact_mod_cast hδ1
  · intro V W
    change dist (G.bellman V) (G.bellman W) ≤ G.discount * dist V W
    apply (dist_pi_le_iff (mul_nonneg hδ dist_nonneg)).2
    intro s
    exact G.bellman_apply_dist_le hδ V W s

/-- The value of a discounted infinite contest, obtained from Banach's fixed-point theorem. -/
noncomputable def value (G : InfiniteContest S A B) (hδ : 0 ≤ G.discount)
    (hδ1 : G.discount < 1) : S → ℝ :=
  ContractingWith.fixedPoint G.bellman (G.bellman_contracting hδ hδ1)

/-- The value satisfies the one-step Shapley recursion. -/
theorem bellman_value (G : InfiniteContest S A B) (hδ : 0 ≤ G.discount)
    (hδ1 : G.discount < 1) : G.bellman (G.value hδ hδ1) = G.value hδ hδ1 :=
  (G.bellman_contracting hδ hδ1).fixedPoint_isFixedPt

/-- No other continuation-value function satisfies the Shapley recursion. -/
theorem value_unique (G : InfiniteContest S A B) (hδ : 0 ≤ G.discount)
    (hδ1 : G.discount < 1) {V : S → ℝ} (hV : G.bellman V = V) :
    V = G.value hδ hδ1 :=
  (G.bellman_contracting hδ hδ1).fixedPoint_unique hV

/-- **Existence and uniqueness of the value of a discounted play that need not end.** -/
theorem exists_unique_value (G : InfiniteContest S A B) (hδ : 0 ≤ G.discount)
    (hδ1 : G.discount < 1) : ∃! V : S → ℝ, G.bellman V = V := by
  refine ⟨G.value hδ hδ1, G.bellman_value hδ hδ1, ?_⟩
  intro V hV
  exact G.value_unique hδ hδ1 hV

/-- Repeatedly applying the one-step recursion to any initial values converges to the value. -/
theorem tendsto_iterate_bellman (G : InfiniteContest S A B) (hδ : 0 ≤ G.discount)
    (hδ1 : G.discount < 1) (V₀ : S → ℝ) :
    Tendsto (fun n => G.bellman^[n] V₀) atTop (𝓝 (G.value hδ hδ1)) :=
  (G.bellman_contracting hδ hδ1).tendsto_iterate_fixedPoint V₀

/-- A one-state game with one option per side, constant reward `r`, and a certain self-loop. -/
def constantLoop (δ r : ℝ) : InfiniteContest Unit (fun _ => Unit) (fun _ => Unit) where
  reward := fun _ _ _ => r
  transition := fun _ _ _ _ => 1
  discount := δ
  transition_law := by
    intro s a b
    exact ⟨fun _ => zero_le_one, by simp⟩

/-- On constant continuation values, the self-loop's Shapley operator is `c ↦ r + δ * c`. -/
theorem bellman_constantLoop (δ r c : ℝ) :
    (constantLoop δ r).bellman (fun _ : Unit => c) = (fun _ : Unit => r + δ * c) := by
  funext s
  cases s
  change sureHidden ((constantLoop δ r).table (fun _ : Unit => c) ()) = r + δ * c
  have htable : (constantLoop δ r).table (fun _ : Unit => c) () =
      (fun _ : Unit => fun _ : Unit => r + δ * c) := by
    funext a b
    cases a
    cases b
    simp [table, constantLoop]
  rw [htable]
  exact sureHidden_const _

/-- **At discount one the value need not be unique.**  In the zero-reward self-loop every
constant function is a fixed point, so there cannot be exactly one fixed point. -/
theorem constantLoop_one_zero_not_unique :
    ¬ ∃! V : Unit → ℝ, (constantLoop 1 0).bellman V = V := by
  rintro ⟨V, hV, hunique⟩
  have fixed (c : ℝ) : (constantLoop 1 0).bellman (fun _ : Unit => c) =
      (fun _ : Unit => c) := by
    simpa using bellman_constantLoop 1 0 c
  have h01 : (fun _ : Unit => (0 : ℝ)) = (fun _ : Unit => (1 : ℝ)) :=
    (hunique _ (fixed 0)).trans (hunique _ (fixed 1)).symm
  have h := congrFun h01 ()
  norm_num at h

end InfiniteContest

end SafeAgents.Others.Discounted
