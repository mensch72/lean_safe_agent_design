import SafeAgents.Core.Dist
import Mathlib.Topology.UniformSpace.Dini
import Mathlib.Topology.UniformSpace.UniformApproximation
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Normed.Group.FunctionSeries

/-!
# Actions that form a continuum: the model, and one move ahead

In the library each state offers finitely many actions.  Here the actions form a compact metric
space `A`, and chances, rewards and discounts of each move are continuous in the action
(`CompactMenu`). States are any set with countable sums, so finitely or countably many matter;
rewards are bounded. The moves of others and of chance are a part of the chances.

This file looks one move ahead: what an action brings in the mean is continuous in the action
(`CompactMenu.continuous_ahead`), and it changes little if the later worth of a few states changes
little (`CompactMenu.abs_ahead_sub_le`).  The reason is that a few states carry nearly all chance,
for all actions at once (`CompactMenu.exists_carrier`, by Dini's theorem).  The results on best
behaviours and on finite menus are in `Trial/Measurable/VersionsCompact.lean`.
-/

namespace SafeAgents

open Filter Topology

/-- **A model whose actions form a continuum.**

* `[TopologicalSpace A]`: a topology on the actions
* `X`: the states
* `A`: the actions -/
structure CompactMenu (X A : Type) [TopologicalSpace A] where
  /-- The chance of the next state, for each state and action. -/
  chance : X → A → X → ℝ
  /-- What a move brings. -/
  reward : X → A → X → ℝ
  /-- The factor by which all that comes after the move counts. -/
  discount : X → A → X → ℝ
  /-- The value of a state when the play ends there. -/
  final : X → ℝ
  /-- A bound on rewards and end values. -/
  bound : ℝ
  /-- Chances are not negative. -/
  chance_nonneg : ∀ x a y, 0 ≤ chance x a y
  /-- Chances add up to 1. -/
  chance_sum : ∀ x a, HasSum (chance x a) 1
  /-- Chances are continuous in the action. -/
  chance_cont : ∀ x y, Continuous fun a => chance x a y
  /-- Rewards are continuous in the action. -/
  reward_cont : ∀ x y, Continuous fun a => reward x a y
  /-- Discounts are continuous in the action. -/
  discount_cont : ∀ x y, Continuous fun a => discount x a y
  /-- Rewards are bounded. -/
  reward_le : ∀ x a y, |reward x a y| ≤ bound
  /-- The factors are not negative. -/
  discount_nonneg : ∀ x a y, 0 ≤ discount x a y
  /-- The factors are at most 1. -/
  discount_le_one : ∀ x a y, discount x a y ≤ 1
  /-- End values are bounded. -/
  final_le : ∀ x, |final x| ≤ bound

namespace CompactMenu

variable {X A : Type} [MetricSpace A] (M : CompactMenu X A)

/-- The mean of what an action brings, if later states are worth `v`.

* `X`, `A`: the states and the actions
* `[MetricSpace A]`: distances between the actions
* `M`: the model
* `v`: what the states are worth afterwards
* `x`: the state
* `a`: the action

The result is the mean of reward plus discounted later worth. -/
noncomputable def ahead (v : X → ℝ) (x : X) (a : A) : ℝ :=
  ∑' y, M.chance x a y * (M.reward x a y + M.discount x a y * v y)

/-- The best value with `n` moves left, by looking ahead one move at a time.

* `X`, `A`: the states and the actions
* `[MetricSpace A]`: distances between the actions
* `M`: the model

The further arguments are the number of moves left and the state; the result is a number. -/
noncomputable def best : ℕ → X → ℝ
  | 0, x => M.final x
  | n + 1, x => ⨆ a, M.ahead (best n) x a

/-- The best value if only finitely many actions are on offer.

* `X`, `A`: the states and the actions
* `[MetricSpace A]`: distances between the actions
* `M`: the model
* `F`: the menu

The further arguments are the number of moves left and the state; the result is a number. -/
noncomputable def bestOn (F : Finset A) : ℕ → X → ℝ
  | 0, x => M.final x
  | n + 1, x => ⨆ a : F, M.ahead (bestOn F n) x a

/-- The value of a behaviour that draws lots and remembers all states and actions so far.

* `X`, `A`: the states and the actions
* `[MetricSpace A]`: distances between the actions
* `M`: the model
* `π`: the law of the action, for each past and state

The further arguments are the number of moves left, the past and the state; the result is a
number. -/
noncomputable def behave (π : List (X × A) → X → FinDist ℝ A) : ℕ → List (X × A) → X → ℝ
  | 0, _, x => M.final x
  | n + 1, h, x => (π h x).expect fun a => M.ahead (behave π n (h ++ [(x, a)])) x a

/-- The bound is not negative.

* `M`: the model
* `X`, `A`: the states and the actions
* `[MetricSpace A]`: distances between the actions
* `x`: a state

The result is `0 ≤ M.bound`. -/
theorem bound_nonneg (x : X) : 0 ≤ M.bound := (abs_nonneg _).trans (M.final_le x)

section Bounds

variable {B : ℝ} {v : X → ℝ} (hv : ∀ y, |v y| ≤ B)
include hv

/-- What one move brings is bounded.

* `M`: the model
* `X`, `A`: the states and the actions
* `[MetricSpace A]`: distances between the actions
* `v`: what the states are worth afterwards
* `B`: a bound on it
* `hv`: the hypothesis that it is one
* `x`, `a`, `y`: the state, the action and the next state

The result is the bound. -/
theorem term_le (x : X) (a : A) (y : X) :
    ‖M.chance x a y * (M.reward x a y + M.discount x a y * v y)‖
      ≤ M.chance x a y * (M.bound + B) := by
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (M.chance_nonneg x a y)]
  refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add (M.reward_le x a y) ?_))
    (M.chance_nonneg x a y)
  rw [abs_mul, abs_of_nonneg (M.discount_nonneg x a y)]
  exact (mul_le_of_le_one_left (abs_nonneg _) (M.discount_le_one x a y)).trans (hv y)

/-- The mean that defines `ahead` exists.

* `M`: the model
* `X`, `A`: the states and the actions
* `[MetricSpace A]`: distances between the actions
* `v`: what the states are worth afterwards
* `B`: a bound on it
* `hv`: the hypothesis that it is one
* `x`, `a`: the state and the action

The result is that the sum converges. -/
theorem summable_ahead (x : X) (a : A) :
    Summable fun y => M.chance x a y * (M.reward x a y + M.discount x a y * v y) :=
  .of_norm_bounded ((M.chance_sum x a).summable.mul_right _) (M.term_le hv x a)

/-- What an action brings in the mean is bounded.

* `M`: the model
* `X`, `A`: the states and the actions
* `[MetricSpace A]`: distances between the actions
* `v`: what the states are worth afterwards
* `B`: a bound on it
* `hv`: the hypothesis that it is one
* `x`, `a`: the state and the action

The result is the bound. -/
theorem abs_ahead_le (x : X) (a : A) : |M.ahead v x a| ≤ M.bound + B := by
  have h := tsum_of_norm_bounded ((M.chance_sum x a).mul_right (M.bound + B)) (M.term_le hv x a)
  rwa [one_mul] at h

omit hv in
/-- **Few states carry nearly all chance, for all actions at once.**

* `M`: the model
* `X`, `A`: the states and the actions
* `[MetricSpace A]`: distances between the actions
* `[CompactSpace A]`: the actions form a compact space
* `x`: the state
* `ε`: the tolerance
* `hε`: the hypothesis that it is positive

The result is a finite set of states outside of which every action has chance at most `ε`. -/
theorem exists_carrier [CompactSpace A] (x : X) {ε : ℝ} (hε : 0 < ε) :
    ∃ s : Finset X, ∀ a, 1 - ∑ y ∈ s, M.chance x a y ≤ ε := by
  have h := Monotone.tendstoUniformly_of_forall_tendsto
    (F := fun (s : Finset X) (a : A) => ∑ y ∈ s, M.chance x a y) (f := fun _ => (1 : ℝ))
    (fun s => continuous_finsetSum _ fun y _ => M.chance_cont x y)
    (fun s t hst a => Finset.sum_le_sum_of_subset_of_nonneg hst fun y _ _ => M.chance_nonneg x a y)
    continuous_const (fun a => M.chance_sum x a)
  obtain ⟨s, hs⟩ := (Metric.tendstoUniformly_iff.1 h ε hε).exists
  refine ⟨s, fun a => ?_⟩
  have := hs a
  rw [Real.dist_eq] at this
  exact (le_abs_self _).trans this.le

/-- The states outside a finite set add little.

* `M`: the model
* `X`, `A`: the states and the actions
* `[MetricSpace A]`: distances between the actions
* `v`: what the states are worth afterwards
* `B`: a bound on it
* `hv`: the hypothesis that it is one
* `x`, `a`: the state and the action
* `s`: the finite set

The result bounds the difference by the chance outside the set. -/
theorem abs_ahead_sub_sum_le (x : X) (a : A) (s : Finset X) :
    |M.ahead v x a - ∑ y ∈ s, M.chance x a y * (M.reward x a y + M.discount x a y * v y)|
      ≤ (1 - ∑ y ∈ s, M.chance x a y) * (M.bound + B) := by
  classical
  have h1 := (M.summable_ahead hv x a).hasSum.sub
    (hasSum_sum_of_ne_finset_zero (s := s) (f := fun y => if y ∈ s then
      M.chance x a y * (M.reward x a y + M.discount x a y * v y) else 0) fun y hy => by simp [hy])
  have h2 := ((M.chance_sum x a).sub (hasSum_sum_of_ne_finset_zero (s := s)
    (f := fun y => if y ∈ s then M.chance x a y else 0) fun y hy => by simp [hy])).mul_right
      (M.bound + B)
  rw [Finset.sum_congr rfl fun y hy => ite_eq_left hy] at h1 h2
  have h3 := tsum_of_norm_bounded h2 (f := fun y => M.chance x a y * (M.reward x a y
    + M.discount x a y * v y) - if y ∈ s then
      M.chance x a y * (M.reward x a y + M.discount x a y * v y) else 0) fun y => by
    by_cases hy : y ∈ s
    · simp [hy]
    · simpa [hy] using M.term_le hv x a y
  rwa [h1.tsum_eq] at h3

/-- **What an action brings is continuous in the action.**

* `M`: the model
* `X`, `A`: the states and the actions
* `[MetricSpace A]`: distances between the actions
* `[CompactSpace A]`: the actions form a compact space
* `v`: what the states are worth afterwards
* `B`: a bound on it
* `hv`: the hypothesis that it is one
* `x`: the state

The result is the continuity. -/
theorem continuous_ahead [CompactSpace A] (x : X) : Continuous (M.ahead v x) := by
  refine continuous_of_uniform_approx_of_continuous fun u hu => ?_
  obtain ⟨ε, hε, hu⟩ := Metric.mem_uniformity_dist.1 hu
  have hC : 0 < |M.bound + B| + 1 := by positivity
  obtain ⟨s, hs⟩ := M.exists_carrier x (ε := ε / 2 / (|M.bound + B| + 1)) (by positivity)
  refine ⟨fun a => ∑ y ∈ s, M.chance x a y * (M.reward x a y + M.discount x a y * v y),
    continuous_finsetSum _ fun y _ => (M.chance_cont x y).mul ((M.reward_cont x y).add
      ((M.discount_cont x y).mul continuous_const)), fun a => hu ?_⟩
  rw [Real.dist_eq]
  have h0 : 0 ≤ 1 - ∑ y ∈ s, M.chance x a y :=
    sub_nonneg.2 (sum_le_hasSum s (fun y _ => M.chance_nonneg x a y) (M.chance_sum x a))
  calc _ ≤ _ := M.abs_ahead_sub_sum_le hv x a s
    _ ≤ ε / 2 / (|M.bound + B| + 1) * (|M.bound + B| + 1) :=
        mul_le_mul (hs a) ((le_abs_self _).trans (by linarith)) (by
          exact (abs_nonneg _).trans ((M.reward_le x a x).trans (by
            linarith [(abs_nonneg _).trans (hv x)]))) (h0.trans (hs a))
    _ < ε := by rw [div_mul_cancel₀ _ hC.ne']; linarith

/-- Two later worths that nearly agree on few states give nearly the same for each action.

* `M`: the model
* `X`, `A`: the states and the actions
* `[MetricSpace A]`: distances between the actions
* `v`, `w`: what the states are worth afterwards
* `B`: a bound on both
* `hv`, `hw`: the hypotheses that it is one
* `x`, `a`: the state and the action
* `s`: a finite set of states

The result bounds the difference. -/
theorem abs_ahead_sub_le {w : X → ℝ} (hw : ∀ y, |w y| ≤ B) (x : X) (a : A) (s : Finset X) :
    |M.ahead w x a - M.ahead v x a| ≤ ∑ y ∈ s, |w y - v y|
      + 2 * ((1 - ∑ y ∈ s, M.chance x a y) * (M.bound + B)) := by
  have h1 := M.abs_ahead_sub_sum_le hv x a s
  have h2 := M.abs_ahead_sub_sum_le hw x a s
  have h3 : |∑ y ∈ s, M.chance x a y * (M.reward x a y + M.discount x a y * w y)
      - ∑ y ∈ s, M.chance x a y * (M.reward x a y + M.discount x a y * v y)|
        ≤ ∑ y ∈ s, |w y - v y| := by
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y _ => ?_)
    rw [show M.chance x a y * (M.reward x a y + M.discount x a y * w y)
      - M.chance x a y * (M.reward x a y + M.discount x a y * v y)
        = M.chance x a y * M.discount x a y * (w y - v y) by ring, abs_mul,
      abs_of_nonneg (mul_nonneg (M.chance_nonneg x a y) (M.discount_nonneg x a y))]
    exact mul_le_of_le_one_left (abs_nonneg _) ((mul_le_mul
      (le_hasSum (M.chance_sum x a) y fun z _ => M.chance_nonneg x a z)
      (M.discount_le_one x a y) (M.discount_nonneg x a y) zero_le_one).trans (one_mul _).le)
  rw [abs_le] at h1 h2 h3 ⊢
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]

end Bounds

end CompactMenu

end SafeAgents
