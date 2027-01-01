import Trial.Rules.EndlessWeightedCyclicMinimaxDynamics
import Trial.AxiomPool.OthersDiscountedContest
import Mathlib

set_option linter.deprecated false

/-!
# Shapley operators and stationary saddle policies for stochastic room games

`SafeAgents.Others.Discounted.InfiniteContest` already provides finite-room
stochastic games with state-dependent finite action sets.  This file identifies
its local security value with the mixed-strategy `lowerValue` and `upperValue`
from the cyclic minimax development.  The identification transports contraction
and finite-horizon convergence to explicitly lower/upper Shapley operators, and
adds stationary mixed saddle policies.  A two-room example with action-dependent
transitions and distinct nonzero room values closes the file.
-/

namespace SafeAgents.OpenHier.StochasticShapleyM9

open Set Filter Topology Function
open SafeAgents.OpenHier.MinimaxCyclic.M10
open SafeAgents.OpenHier.MinimaxDynamics.M8
open SafeAgents.Others.Discounted
open scoped BigOperators Matrix Matrix.Norms.Operator

noncomputable section

variable {ι κ : Type} [Fintype ι] [Fintype κ] [Nonempty ι] [Nonempty κ]

omit [Nonempty ι] [Nonempty κ] in
/-- The bilinear matrix payoff is the mixed average of the pure-row caps
 `otherMix`. -/
theorem gamePayoff_eq_sum_otherMix (M : Matrix ι κ ℝ) (x : ι → ℝ) (y : κ → ℝ) :
    gamePayoff M x y = ∑ a, x a * SafeAgents.Others.otherMix y M a := by
  simp only [gamePayoff, SafeAgents.Others.otherMix, dotProduct,
    Matrix.mulVec_apply_eq_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  ring

omit [Nonempty ι] [Nonempty κ] in
/-- The bilinear matrix payoff is the mixed average of the pure-column
 guarantees `ownMix`. -/
theorem gamePayoff_eq_sum_ownMix (M : Matrix ι κ ℝ) (x : ι → ℝ) (y : κ → ℝ) :
    gamePayoff M x y = ∑ b, y b * SafeAgents.Others.ownMix x M b := by
  rw [gamePayoff_eq_sum_otherMix]
  exact (SafeAgents.Others.mix_swap x y M).symm

/-- The two pure-reply security strategies supplied by `sureHidden_spec`
form a mixed saddle for the bilinear payoff on the standard simplices. -/
theorem exists_mixedSaddle_sureHidden (M : Matrix ι κ ℝ) :
    ∃ x : ι → ℝ, ∃ y : κ → ℝ,
      IsMixedSaddle M x y ∧ gamePayoff M x y = SafeAgents.Others.sureHidden M := by
  obtain ⟨⟨x, hx, hxv⟩, y, hy, hyv⟩ := SafeAgents.Others.sureHidden_spec M
  have hx' : x ∈ stdSimplex ℝ ι := hx
  have hy' : y ∈ stdSimplex ℝ κ := hy
  have hlower (y' : κ → ℝ) (hy'' : y' ∈ stdSimplex ℝ κ) :
      SafeAgents.Others.sureHidden M ≤ gamePayoff M x y' := by
    rw [gamePayoff_eq_sum_ownMix]
    exact SafeAgents.Others.le_mean hy'' hxv
  have hupper (x' : ι → ℝ) (hx'' : x' ∈ stdSimplex ℝ ι) :
      gamePayoff M x' y ≤ SafeAgents.Others.sureHidden M := by
    rw [gamePayoff_eq_sum_otherMix]
    exact SafeAgents.Others.mean_le hx'' hyv
  have hpay : gamePayoff M x y = SafeAgents.Others.sureHidden M :=
    le_antisymm (hupper x hx') (hlower y hy')
  refine ⟨x, y, ?_, hpay⟩
  refine ⟨hx', hy', ?_, ?_⟩
  · intro x' hx''
    rw [hpay]
    exact hupper x' hx''
  · intro y' hy''
    rw [hpay]
    exact hlower y' hy''

/-- The `sureHidden` security level and the supremum-based mixed lower value
are two presentations of the same finite matrix-game value. -/
theorem lowerValue_eq_sureHidden (M : Matrix ι κ ℝ) :
    lowerValue M = SafeAgents.Others.sureHidden M := by
  obtain ⟨x, y, hs, hpay⟩ := exists_mixedSaddle_sureHidden M
  exact (lowerValue_eq_payoff_of_saddle hs).trans hpay

/-- The `sureHidden` security level also equals the infimum-based upper value. -/
theorem upperValue_eq_sureHidden (M : Matrix ι κ ℝ) :
    upperValue M = SafeAgents.Others.sureHidden M := by
  obtain ⟨x, y, hs, hpay⟩ := exists_mixedSaddle_sureHidden M
  exact (upperValue_eq_payoff_of_saddle hs).trans hpay

/-! ### Lower and upper Shapley operators on arbitrary finite room types -/

variable {S : Type} [Fintype S] {A B : S → Type}
  [∀ s, Fintype (A s)] [∀ s, Fintype (B s)]
  [∀ s, Nonempty (A s)] [∀ s, Nonempty (B s)]

/-- The max player's one-step Shapley operator, using the explicit supremum
definition of the local matrix-game value. -/
noncomputable def lowerShapley (G : InfiniteContest S A B) (V : S → ℝ) : S → ℝ :=
  fun s => lowerValue (G.table V s)

/-- The min player's one-step Shapley operator, using the explicit infimum
definition of the local matrix-game value. -/
noncomputable def upperShapley (G : InfiniteContest S A B) (V : S → ℝ) : S → ℝ :=
  fun s => upperValue (G.table V s)

/-- The lower Shapley operator is exactly the existing `InfiniteContest.bellman`
operator. -/
theorem lowerShapley_eq_bellman (G : InfiniteContest S A B) (V : S → ℝ) :
    lowerShapley G V = G.bellman V := by
  funext s
  exact lowerValue_eq_sureHidden (G.table V s)

/-- The upper Shapley operator is exactly the existing `InfiniteContest.bellman`
operator. -/
theorem upperShapley_eq_bellman (G : InfiniteContest S A B) (V : S → ℝ) :
    upperShapley G V = G.bellman V := by
  funext s
  exact upperValue_eq_sureHidden (G.table V s)

theorem lowerShapley_eq_bellman_fun (G : InfiniteContest S A B) :
    lowerShapley G = G.bellman := by
  funext V
  exact lowerShapley_eq_bellman G V

theorem upperShapley_eq_bellman_fun (G : InfiniteContest S A B) :
    upperShapley G = G.bellman := by
  funext V
  exact upperShapley_eq_bellman G V

/-- Local finite-game determinacy gives determinacy of the two Shapley operators
at every continuation vector. -/
theorem lowerShapley_eq_upperShapley (G : InfiniteContest S A B) (V : S → ℝ) :
    lowerShapley G V = upperShapley G V := by
  funext s
  exact lowerValue_eq_upperValue_always (G.table V s)

/-- Discount contraction for the explicitly lower Shapley operator. -/
theorem lowerShapley_contracting (G : InfiniteContest S A B)
    (hδ : 0 ≤ G.discount) (hδ1 : G.discount < 1) :
    ContractingWith (⟨G.discount, hδ⟩ : NNReal) (lowerShapley G) := by
  rw [lowerShapley_eq_bellman_fun]
  exact G.bellman_contracting hδ hδ1

/-- Discount contraction for the explicitly upper Shapley operator. -/
theorem upperShapley_contracting (G : InfiniteContest S A B)
    (hδ : 0 ≤ G.discount) (hδ1 : G.discount < 1) :
    ContractingWith (⟨G.discount, hδ⟩ : NNReal) (upperShapley G) := by
  rw [upperShapley_eq_bellman_fun]
  exact G.bellman_contracting hδ hδ1

/-- The existing discounted value is a fixed point of the lower Shapley operator. -/
theorem lowerShapley_value (G : InfiniteContest S A B)
    (hδ : 0 ≤ G.discount) (hδ1 : G.discount < 1) :
    IsFixedPt (lowerShapley G) (G.value hδ hδ1) := by
  rw [lowerShapley_eq_bellman_fun]
  exact G.bellman_value hδ hδ1

/-- The existing discounted value is a fixed point of the upper Shapley operator. -/
theorem upperShapley_value (G : InfiniteContest S A B)
    (hδ : 0 ≤ G.discount) (hδ1 : G.discount < 1) :
    IsFixedPt (upperShapley G) (G.value hδ hδ1) := by
  rw [upperShapley_eq_bellman_fun]
  exact G.bellman_value hδ hδ1

/-- Every lower Shapley fixed point equals the discounted value. -/
theorem eq_value_of_lowerShapley_fixed (G : InfiniteContest S A B)
    (hδ : 0 ≤ G.discount) (hδ1 : G.discount < 1) {V : S → ℝ}
    (hV : IsFixedPt (lowerShapley G) V) : V = G.value hδ hδ1 := by
  apply G.value_unique hδ hδ1
  rw [← lowerShapley_eq_bellman_fun]
  exact hV

/-- Existence and uniqueness of the value of a discounted stochastic room game. -/
theorem exists_unique_lowerShapley_value (G : InfiniteContest S A B)
    (hδ : 0 ≤ G.discount) (hδ1 : G.discount < 1) :
    ∃! V : S → ℝ, IsFixedPt (lowerShapley G) V := by
  refine ⟨G.value hδ hδ1, lowerShapley_value G hδ hδ1, ?_⟩
  intro V hV
  exact eq_value_of_lowerShapley_fixed G hδ hδ1 hV

theorem lowerShapley_eq_upperShapley_fun (G : InfiniteContest S A B) :
    lowerShapley G = upperShapley G := by
  funext V
  exact lowerShapley_eq_upperShapley G V

/-! ### Finite-horizon values and geometric convergence -/

/-- The `k`-step lower finite-horizon value from terminal vector `z`. -/
noncomputable def lowerHorizon (G : InfiniteContest S A B) (z : S → ℝ) (k : ℕ) : S → ℝ :=
  (lowerShapley G)^[k] z

/-- The `k`-step upper finite-horizon value from terminal vector `z`. -/
noncomputable def upperHorizon (G : InfiniteContest S A B) (z : S → ℝ) (k : ℕ) : S → ℝ :=
  (upperShapley G)^[k] z

omit [∀ (s : S), Nonempty (A s)] [∀ (s : S), Nonempty (B s)] in
@[simp] theorem lowerHorizon_zero (G : InfiniteContest S A B) (z : S → ℝ) :
    lowerHorizon G z 0 = z := rfl

omit [∀ (s : S), Nonempty (A s)] [∀ (s : S), Nonempty (B s)] in
@[simp] theorem upperHorizon_zero (G : InfiniteContest S A B) (z : S → ℝ) :
    upperHorizon G z 0 = z := rfl

omit [∀ (s : S), Nonempty (A s)] [∀ (s : S), Nonempty (B s)] in
theorem lowerHorizon_succ (G : InfiniteContest S A B) (z : S → ℝ) (k : ℕ) :
    lowerHorizon G z (k + 1) = lowerShapley G (lowerHorizon G z k) := by
  exact iterate_succ_apply' (lowerShapley G) k z

omit [∀ (s : S), Nonempty (A s)] [∀ (s : S), Nonempty (B s)] in
theorem upperHorizon_succ (G : InfiniteContest S A B) (z : S → ℝ) (k : ℕ) :
    upperHorizon G z (k + 1) = upperShapley G (upperHorizon G z k) := by
  exact iterate_succ_apply' (upperShapley G) k z

/-- Finite-horizon determinacy follows from determinacy of the one-step operators. -/
theorem lowerHorizon_eq_upperHorizon (G : InfiniteContest S A B) (z : S → ℝ) (k : ℕ) :
    lowerHorizon G z k = upperHorizon G z k := by
  unfold lowerHorizon upperHorizon
  rw [lowerShapley_eq_upperShapley_fun]

/-- Lower finite-horizon values converge to the unique discounted value. -/
theorem tendsto_lowerHorizon (G : InfiniteContest S A B)
    (hδ : 0 ≤ G.discount) (hδ1 : G.discount < 1) (z : S → ℝ) :
    Tendsto (lowerHorizon G z) atTop (𝓝 (G.value hδ hδ1)) := by
  unfold lowerHorizon
  rw [lowerShapley_eq_bellman_fun]
  exact G.tendsto_iterate_bellman hδ hδ1 z

/-- Upper finite-horizon values converge to the same discounted value. -/
theorem tendsto_upperHorizon (G : InfiniteContest S A B)
    (hδ : 0 ≤ G.discount) (hδ1 : G.discount < 1) (z : S → ℝ) :
    Tendsto (upperHorizon G z) atTop (𝓝 (G.value hδ hδ1)) := by
  unfold upperHorizon
  rw [upperShapley_eq_bellman_fun]
  exact G.tendsto_iterate_bellman hδ hδ1 z

/-- An explicit a-priori geometric error bound for lower horizon values. -/
theorem dist_lowerHorizon_value_le (G : InfiniteContest S A B)
    (hδ : 0 ≤ G.discount) (hδ1 : G.discount < 1) (z : S → ℝ) (k : ℕ) :
    dist (lowerHorizon G z k) (G.value hδ hδ1) ≤
      dist z (lowerShapley G z) * G.discount ^ k / (1 - G.discount) := by
  have h := (G.bellman_contracting hδ hδ1).apriori_dist_iterate_fixedPoint_le z k
  change dist (G.bellman^[k] z) (G.value hδ hδ1) ≤
    dist z (G.bellman z) * G.discount ^ k / (1 - G.discount) at h
  simpa only [lowerHorizon, lowerShapley_eq_bellman_fun] using h

/-! ### Stationary mixed saddle policies -/

/-- The affine one-step operator obtained by fixing both players' stationary
mixed policies. -/
noncomputable def policyShapley (G : InfiniteContest S A B)
    (x : ∀ s, A s → ℝ) (y : ∀ s, B s → ℝ) (V : S → ℝ) : S → ℝ :=
  fun s => gamePayoff (G.table V s) (x s) (y s)

/-- Stationary mixed local saddle policies together with their fixed value. -/
def IsStationarySaddle (G : InfiniteContest S A B)
    (x : ∀ s, A s → ℝ) (y : ∀ s, B s → ℝ) (V : S → ℝ) : Prop :=
  (∀ s, IsMixedSaddle (G.table V s) (x s) (y s)) ∧
    IsFixedPt (policyShapley G x y) V

/-- A stationary saddle fixed point is a fixed point of the lower Shapley operator. -/
theorem IsStationarySaddle.fixed_lower {G : InfiniteContest S A B}
    {x : ∀ s, A s → ℝ} {y : ∀ s, B s → ℝ} {V : S → ℝ}
    (h : IsStationarySaddle G x y V) : IsFixedPt (lowerShapley G) V := by
  funext s
  change lowerValue (G.table V s) = V s
  rw [lowerValue_eq_payoff_of_saddle (h.1 s)]
  exact congrFun h.2 s

/-- A stationary saddle fixed point is a fixed point of the upper Shapley operator. -/
theorem IsStationarySaddle.fixed_upper {G : InfiniteContest S A B}
    {x : ∀ s, A s → ℝ} {y : ∀ s, B s → ℝ} {V : S → ℝ}
    (h : IsStationarySaddle G x y V) : IsFixedPt (upperShapley G) V := by
  funext s
  change upperValue (G.table V s) = V s
  rw [upperValue_eq_payoff_of_saddle (h.1 s)]
  exact congrFun h.2 s

/-- Every lower Shapley fixed value is realized by stationary mixed saddle policies. -/
theorem exists_stationarySaddle_of_lower_fixed (G : InfiniteContest S A B)
    {V : S → ℝ} (hV : IsFixedPt (lowerShapley G) V) :
    ∃ x : ∀ s, A s → ℝ, ∃ y : ∀ s, B s → ℝ, IsStationarySaddle G x y V := by
  have h : ∀ s, ∃ x : A s → ℝ, ∃ y : B s → ℝ,
      IsMixedSaddle (G.table V s) x y := fun s => exists_mixed_saddle _
  choose x y hs using h
  refine ⟨x, y, hs, ?_⟩
  funext s
  change gamePayoff (G.table V s) (x s) (y s) = V s
  rw [← lowerValue_eq_payoff_of_saddle (hs s)]
  exact congrFun hV s

/-- Under `0 ≤ δ < 1`, exactly one value supports a stationary mixed saddle
policy profile, and such a profile exists. -/
theorem exists_unique_stationarySaddle_value (G : InfiniteContest S A B)
    (hδ : 0 ≤ G.discount) (hδ1 : G.discount < 1) :
    ∃! V : S → ℝ, ∃ x : ∀ s, A s → ℝ, ∃ y : ∀ s, B s → ℝ,
      IsStationarySaddle G x y V := by
  refine ⟨G.value hδ hδ1, ?_, ?_⟩
  · exact exists_stationarySaddle_of_lower_fixed G (lowerShapley_value G hδ hδ1)
  · intro V hV
    obtain ⟨x, y, hs⟩ := hV
    exact eq_value_of_lowerShapley_fixed G hδ hδ1 hs.fixed_lower

/-! ### Order comparison -/

/-- Entrywise ordering of finite matrix games orders their lower values. -/
theorem lowerValue_le_lowerValue_of_entry_le {M N : Matrix ι κ ℝ}
    (h : ∀ a b, M a b ≤ N a b) : lowerValue M ≤ lowerValue N := by
  rw [lowerValue_eq_sureHidden M, lowerValue_eq_sureHidden N]
  have h' : ∀ a b, M a b ≤ N a b + 0 := by
    intro a b
    simpa using h a b
  simpa using
    (SafeAgents.Others.Discounted.InfiniteContest.sureHidden_le_add_of_entry_le h')

/-- The lower Shapley operator is monotone in the continuation vector. -/
theorem lowerShapley_mono (G : InfiniteContest S A B) (hδ : 0 ≤ G.discount)
    {V W : S → ℝ} (hVW : V ≤ W) : lowerShapley G V ≤ lowerShapley G W := by
  intro s
  apply lowerValue_le_lowerValue_of_entry_le
  intro a b
  change G.reward s a b + G.discount * (∑ t, G.transition s a b t * V t) ≤
    G.reward s a b + G.discount * (∑ t, G.transition s a b t * W t)
  apply add_le_add (le_refl _)
  apply mul_le_mul_of_nonneg_left _ hδ
  apply Finset.sum_le_sum
  intro t _
  exact mul_le_mul_of_nonneg_left (hVW t) ((G.transition_law s a b).1 t)

/-- Entrywise comparison of local tables gives comparison of Shapley operators. -/
theorem lowerShapley_le_lowerShapley_of_table_le {G H : InfiniteContest S A B}
    {V : S → ℝ} (h : ∀ s a b, G.table V s a b ≤ H.table V s a b) :
    lowerShapley G V ≤ lowerShapley H V := by
  intro s
  exact lowerValue_le_lowerValue_of_entry_le (h s)

/-! ### An explicit two-room game with action-dependent transitions -/

/-- The candidate values in the two rooms are the distinct nonzero numbers `2`
and `4`. -/
def twoRoomValueCandidate : Fin 2 → ℝ :=
  fun s => if s = 0 then 2 else 4

/-- If the two actions agree, the game stays in its current room; otherwise it
moves to the other room.  Thus the successor law depends on both actions. -/
def twoRoomTransition (s a b t : Fin 2) : ℝ :=
  if a = b then (if t = s then 1 else 0) else (if t = s then 0 else 1)

theorem twoRoomTransition_law (s a b : Fin 2) :
    SafeAgents.IsLaw (twoRoomTransition s a b) := by
  constructor
  · intro t
    fin_cases s <;> fin_cases a <;> fin_cases b <;> fin_cases t <;>
      norm_num [twoRoomTransition]
  · fin_cases s <;> fin_cases a <;> fin_cases b <;>
      norm_num [twoRoomTransition, Fin.sum_univ_two]

/-- Explicit immediate rewards.  Their constants cancel the discounted
continuation in such a way that the local game at the candidate value is
matching pennies plus the room's candidate value. -/
def twoRoomReward (s a b : Fin 2) : ℝ :=
  matchingPennies a b +
    if s = 0 then (if a = b then 1 else 0) else (if a = b then 2 else 3)

/-- A two-room stochastic game with two actions per player in each room and
constant discount `1 / 2`. -/
def twoRoomGame : InfiniteContest (Fin 2) (fun _ => Fin 2) (fun _ => Fin 2) where
  reward := twoRoomReward
  transition := twoRoomTransition
  discount := 1 / 2
  transition_law := twoRoomTransition_law

/-- Both players use the uniform mixed action in each room. -/
def twoRoomPolicy : Fin 2 → Fin 2 → ℝ := fun _ => half

theorem twoRoom_discount_nonneg : 0 ≤ twoRoomGame.discount := by
  norm_num [twoRoomGame]

theorem twoRoom_discount_lt_one : twoRoomGame.discount < 1 := by
  norm_num [twoRoomGame]

/-- Numeric transition checks: changing either player's action can change the
successor room. -/
theorem twoRoomTransition_numeric :
    twoRoomTransition 0 0 0 0 = 1 ∧
      twoRoomTransition 0 0 1 0 = 0 ∧
      twoRoomTransition 0 0 1 1 = 1 ∧
      twoRoomTransition 0 1 0 0 = 0 ∧
      twoRoomTransition 1 1 1 1 = 1 := by
  norm_num [twoRoomTransition]

/-- Numeric immediate-reward checks in both rooms. -/
theorem twoRoomReward_numeric :
    twoRoomReward 0 0 0 = 2 ∧
      twoRoomReward 0 0 1 = -1 ∧
      twoRoomReward 1 0 0 = 3 ∧
      twoRoomReward 1 0 1 = 2 := by
  norm_num [twoRoomReward, matchingPennies]

/-- At continuation values `(2, 4)`, every local table is matching pennies
plus a constant, namely `2` in room zero and `4` in room one. -/
theorem twoRoom_table_candidate (s : Fin 2) :
    twoRoomGame.table twoRoomValueCandidate s =
      (fun a b => matchingPennies a b + twoRoomValueCandidate s) := by
  funext a b
  fin_cases s <;> fin_cases a <;> fin_cases b <;>
    norm_num [SafeAgents.Others.Discounted.InfiniteContest.table, twoRoomGame,
      twoRoomReward, twoRoomTransition, twoRoomValueCandidate, matchingPennies,
      Fin.sum_univ_two] <;> ring

/-- The candidate vector is a fixed point of the lower Shapley operator. -/
theorem twoRoom_lowerShapley_candidate (s : Fin 2) :
    lowerShapley twoRoomGame twoRoomValueCandidate s = twoRoomValueCandidate s := by
  change lowerValue (twoRoomGame.table twoRoomValueCandidate s) = twoRoomValueCandidate s
  rw [twoRoom_table_candidate]
  exact lowerValue_matchingPennies_add_const (twoRoomValueCandidate s)

theorem twoRoom_lower_fixed :
    IsFixedPt (lowerShapley twoRoomGame) twoRoomValueCandidate := by
  funext s
  exact twoRoom_lowerShapley_candidate s

theorem twoRoom_bellman_candidate :
    twoRoomGame.bellman twoRoomValueCandidate = twoRoomValueCandidate := by
  rw [← lowerShapley_eq_bellman twoRoomGame twoRoomValueCandidate]
  exact twoRoom_lower_fixed

/-- The discounted value computed by Banach's fixed-point theorem is exactly
the explicit vector `(2, 4)`. -/
noncomputable def twoRoomDiscountedValue : Fin 2 → ℝ :=
  twoRoomGame.value twoRoom_discount_nonneg twoRoom_discount_lt_one

theorem twoRoomDiscountedValue_eq_candidate :
    twoRoomDiscountedValue = twoRoomValueCandidate := by
  unfold twoRoomDiscountedValue
  symm
  apply twoRoomGame.value_unique twoRoom_discount_nonneg twoRoom_discount_lt_one
  exact twoRoom_bellman_candidate

theorem twoRoomDiscountedValue_room_zero : twoRoomDiscountedValue 0 = 2 := by
  rw [twoRoomDiscountedValue_eq_candidate]
  norm_num [twoRoomValueCandidate]

theorem twoRoomDiscountedValue_room_one : twoRoomDiscountedValue 1 = 4 := by
  rw [twoRoomDiscountedValue_eq_candidate]
  norm_num [twoRoomValueCandidate]

/-- The uniform profile is a local saddle at every room's candidate table. -/
theorem twoRoom_saddle (s : Fin 2) :
    IsMixedSaddle (twoRoomGame.table twoRoomValueCandidate s)
      (twoRoomPolicy s) (twoRoomPolicy s) := by
  rw [twoRoom_table_candidate]
  simpa only [twoRoomPolicy] using
    (isMixedSaddle_add_const matchingPennies_saddle (twoRoomValueCandidate s))

/-- The uniform stationary profile realizes the candidate fixed value. -/
theorem twoRoom_policy_fixed :
    IsFixedPt (policyShapley twoRoomGame twoRoomPolicy twoRoomPolicy)
      twoRoomValueCandidate := by
  funext s
  change gamePayoff (twoRoomGame.table twoRoomValueCandidate s)
    (twoRoomPolicy s) (twoRoomPolicy s) = twoRoomValueCandidate s
  rw [twoRoom_table_candidate]
  change gamePayoff (fun a b => matchingPennies a b + twoRoomValueCandidate s)
    half half = twoRoomValueCandidate s
  rw [gamePayoff_add_const_matrix _ _ half_mem_stdSimplex half_mem_stdSimplex,
    gamePayoff_matchingPennies_half_left, zero_add]

/-- The explicit two-room stationary saddle fixed point. -/
theorem twoRoom_stationarySaddle :
    IsStationarySaddle twoRoomGame twoRoomPolicy twoRoomPolicy twoRoomValueCandidate :=
  ⟨twoRoom_saddle, twoRoom_policy_fixed⟩

/-- Starting at the value, every finite lower horizon remains exactly `(2, 4)`. -/
theorem twoRoom_lowerHorizon_candidate (k : ℕ) :
    lowerHorizon twoRoomGame twoRoomValueCandidate k = twoRoomValueCandidate := by
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [lowerHorizon_succ, ih]
      exact twoRoom_lower_fixed

end

end SafeAgents.OpenHier.StochasticShapleyM9
