import Mathlib
import Trial.AxiomPool.OthersDiscountedContest

/-!
# Discounted values at the undiscounted boundary

This file computes the value of the existing one-state `constantLoop` explicitly and
studies its limit along discounts tending to one.  It also defines finite-horizon
total reward and mean payoff for a deterministic reward sequence.  The positive
constant loop separates the normalized discounted limit (its mean payoff) from
undiscounted total reward (which diverges).  The zero loop shows that this limit
does not select every fixed point at discount one.  A two-state absorbing example
has total reward `r` but normalized discounted limit and mean payoff zero.
-/

namespace SafeAgents.Others.DiscountedLimit

open Finset Filter
open scoped BigOperators Topology
open SafeAgents.Others.Discounted
open SafeAgents.Others.Discounted.InfiniteContest

/-- The value of the one-state constant-reward self-loop is the geometric series. -/
theorem value_constantLoop_eq (δ r : ℝ) (hδ : 0 ≤ δ) (hδ1 : δ < 1) :
    (constantLoop δ r).value hδ hδ1 = (fun _ : Unit => r / (1 - δ)) := by
  symm
  apply value_unique (constantLoop δ r) hδ hδ1
  rw [bellman_constantLoop]
  have hden : 1 - δ ≠ 0 := by linarith
  funext s
  cases s
  field_simp [hden]
  ring

/-- An explicit sequence of discounts in `[0, 1)`, converging to one. -/
noncomputable def discountSeq (n : ℕ) : ℝ := 1 - (1 / 2 : ℝ) ^ n

theorem discountSeq_nonneg (n : ℕ) : 0 ≤ discountSeq n := by
  have h : (1 / 2 : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  dsimp [discountSeq]
  linarith

theorem discountSeq_lt_one (n : ℕ) : discountSeq n < 1 := by
  have h : 0 < (1 / 2 : ℝ) ^ n := pow_pos (by norm_num) _
  dsimp [discountSeq]
  linarith

/-- The explicit discount sequence tends to one. -/
theorem tendsto_discountSeq : Tendsto discountSeq atTop (𝓝 1) := by
  have h : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have h1 : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  change Tendsto (fun n : ℕ => 1 - (1 / 2 : ℝ) ^ n) atTop (𝓝 1)
  simpa only [sub_zero] using h1.sub h

/-- The normalization factor tends to zero along the same discounts. -/
theorem tendsto_one_sub_discountSeq :
    Tendsto (fun n => 1 - discountSeq n) atTop (𝓝 0) := by
  have h1 : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  simpa only [sub_self] using h1.sub tendsto_discountSeq

/-- The existing discounted value, evaluated at the sole state along `discountSeq`. -/
noncomputable def loopSeqValue (r : ℝ) (n : ℕ) : ℝ :=
  (constantLoop (discountSeq n) r).value
    (discountSeq_nonneg n) (discountSeq_lt_one n) ()

/-- Closed form for the discounted value along the explicit sequence. -/
theorem loopSeqValue_eq (r : ℝ) (n : ℕ) :
    loopSeqValue r n = r / (1 - discountSeq n) := by
  exact congrFun (value_constantLoop_eq (discountSeq n) r
    (discountSeq_nonneg n) (discountSeq_lt_one n)) ()

/-- Normalization removes the geometric divergence exactly at every finite discount. -/
theorem normalized_loopSeqValue (r : ℝ) (n : ℕ) :
    (1 - discountSeq n) * loopSeqValue r n = r := by
  rw [loopSeqValue_eq]
  have h : (1 / 2 : ℝ) ^ n ≠ 0 := pow_ne_zero _ (by norm_num)
  simp only [discountSeq]
  field_simp [h]

/-- The normalized discounted values converge to the constant reward. -/
theorem tendsto_normalized_loopSeqValue (r : ℝ) :
    Tendsto (fun n => (1 - discountSeq n) * loopSeqValue r n) atTop (𝓝 r) := by
  simpa only [normalized_loopSeqValue] using
    (tendsto_const_nhds : Tendsto (fun _ : ℕ => r) atTop (𝓝 r))

/-- For nonzero constant reward the unnormalized discounted values have no finite limit. -/
theorem not_exists_finite_limit_loopSeqValue {r : ℝ} (hr : r ≠ 0) :
    ¬ ∃ L : ℝ, Tendsto (loopSeqValue r) atTop (𝓝 L) := by
  rintro ⟨L, hL⟩
  have hpow : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have heq : (fun n => (1 - discountSeq n) * loopSeqValue r n) =
      (fun n => (1 / 2 : ℝ) ^ n * loopSeqValue r n) := by
    funext n
    simp [discountSeq]
  have hzero : Tendsto (fun n => (1 - discountSeq n) * loopSeqValue r n)
      atTop (𝓝 0) := by
    rw [heq]
    simpa using hpow.mul hL
  exact hr (tendsto_nhds_unique (tendsto_normalized_loopSeqValue r) hzero)

/-- Finite-horizon undiscounted total reward of a deterministic reward sequence. -/
noncomputable def totalReward (ρ : ℕ → ℝ) (n : ℕ) : ℝ := ∑ k ∈ range n, ρ k

/-- The average reward over the first `n + 1` stages. -/
noncomputable def meanAverage (ρ : ℕ → ℝ) (n : ℕ) : ℝ :=
  (∑ k ∈ range (n + 1), ρ k) / (n + 1)

theorem totalReward_const (r : ℝ) (n : ℕ) :
    totalReward (fun _ => r) n = (n : ℝ) * r := by
  simp [totalReward, nsmul_eq_mul]

theorem meanAverage_const (r : ℝ) (n : ℕ) :
    meanAverage (fun _ => r) n = r := by
  simp [meanAverage, nsmul_eq_mul]
  field_simp

/-- The mean payoff of a constant reward play exists and equals that reward. -/
theorem tendsto_meanAverage_const (r : ℝ) :
    Tendsto (meanAverage (fun _ => r)) atTop (𝓝 r) := by
  rw [show meanAverage (fun _ => r) = (fun _ : ℕ => r) from
    funext (meanAverage_const r)]
  exact tendsto_const_nhds

/-- The normalized discounted limit and the mean payoff agree on the constant loop. -/
theorem constantLoop_normalized_limit_eq_meanPayoff (r : ℝ) :
    Tendsto (fun n => (1 - discountSeq n) * loopSeqValue r n) atTop (𝓝 r) ∧
      Tendsto (meanAverage (fun _ => r)) atTop (𝓝 r) :=
  ⟨tendsto_normalized_loopSeqValue r, tendsto_meanAverage_const r⟩

/-- **The discounted limit does not select every undiscounted fixed point.**
For the zero-reward loop the normalized discounted values tend to zero, but the
constant value one is also a fixed point at discount one. -/
theorem zeroLoop_limit_differs_from_nonunique_fixedPoint :
    Tendsto (fun n => (1 - discountSeq n) * loopSeqValue 0 n) atTop (𝓝 0) ∧
      (constantLoop 1 0).bellman (fun _ : Unit => (1 : ℝ)) =
        (fun _ : Unit => (1 : ℝ)) ∧ (0 : ℝ) ≠ 1 := by
  refine ⟨tendsto_normalized_loopSeqValue 0, ?_, zero_ne_one⟩
  simpa using bellman_constantLoop 1 0 1

/-- For positive constant reward, undiscounted total reward diverges to `+∞`. -/
theorem tendsto_totalReward_const_of_pos {r : ℝ} (hr : 0 < r) :
    Tendsto (totalReward (fun _ => r)) atTop atTop := by
  have h : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  rw [show totalReward (fun _ => r) = (fun n : ℕ => (n : ℝ) * r) from
    funext (totalReward_const r)]
  exact h.atTop_mul_const hr

/-! ## A one-step absorbing contest

In `absorbingContest`, state `false` pays `r` and moves certainly to `true`;
state `true` pays zero and remains there.  Thus the total reward is `r`, the
mean payoff is zero, and the discounted value is independent of the discount. -/

/-- A two-state contest with one action per side and certain absorption after one step. -/
def absorbingContest (δ r : ℝ) : InfiniteContest Bool (fun _ => Unit) (fun _ => Unit) where
  reward s _ _ := if s then 0 else r
  transition _ _ _ t := if t then 1 else 0
  discount := δ
  transition_law := by
    intro s a b
    constructor
    · intro t
      cases t <;> norm_num
    · simp

/-- For unit action types, the Shapley operator is just the single table entry. -/
theorem bellman_unitActions {S : Type} [Fintype S]
    (G : InfiniteContest S (fun _ => Unit) (fun _ => Unit)) (V : S → ℝ) :
    G.bellman V = fun s => G.reward s () () +
      G.discount * ∑ t, G.transition s () () t * V t := by
  funext s
  change sureHidden (G.table V s) = _
  have htable : G.table V s = (fun _ : Unit => fun _ : Unit =>
      G.reward s () () + G.discount * ∑ t, G.transition s () () t * V t) := by
    funext a b
    cases a
    cases b
    rfl
  rw [htable]
  exact sureHidden_const _

/-- The candidate undiscounted values: `r` before absorption and zero afterwards. -/
def absorbingCandidate (r : ℝ) : Bool → ℝ := fun s => if s then 0 else r

/-- The candidate values are a fixed point at every discount. -/
theorem bellman_absorbingCandidate (δ r : ℝ) :
    (absorbingContest δ r).bellman (absorbingCandidate r) = absorbingCandidate r := by
  rw [bellman_unitActions]
  funext s
  cases s <;> simp [absorbingContest, absorbingCandidate]

/-- Uniqueness for `δ < 1` identifies the discounted value with the candidate. -/
theorem value_absorbingContest (δ r : ℝ) (hδ : 0 ≤ δ) (hδ1 : δ < 1) :
    (absorbingContest δ r).value hδ hδ1 = absorbingCandidate r := by
  symm
  apply value_unique (absorbingContest δ r) hδ hδ1
  exact bellman_absorbingCandidate δ r

/-- The discounted value at the transient state along `discountSeq`. -/
noncomputable def absorbingSeqValue (r : ℝ) (n : ℕ) : ℝ :=
  (absorbingContest (discountSeq n) r).value
    (discountSeq_nonneg n) (discountSeq_lt_one n) false

/-- Before absorption the discounted value is exactly the one-stage reward. -/
theorem absorbingSeqValue_eq (r : ℝ) (n : ℕ) : absorbingSeqValue r n = r := by
  simpa [absorbingSeqValue, absorbingCandidate] using
    (congrFun (value_absorbingContest (discountSeq n) r
      (discountSeq_nonneg n) (discountSeq_lt_one n)) false)

/-- The unnormalized discounted values converge to the finite total reward. -/
theorem tendsto_absorbingSeqValue (r : ℝ) :
    Tendsto (absorbingSeqValue r) atTop (𝓝 r) := by
  rw [show absorbingSeqValue r = (fun _ : ℕ => r) from funext (absorbingSeqValue_eq r)]
  exact tendsto_const_nhds

/-- Normalization instead sends the same values to zero. -/
theorem tendsto_normalized_absorbingSeqValue (r : ℝ) :
    Tendsto (fun n => (1 - discountSeq n) * absorbingSeqValue r n) atTop (𝓝 0) := by
  simpa only [absorbingSeqValue_eq, zero_mul] using tendsto_one_sub_discountSeq.mul_const r

/-- The reward stream of the absorbing play: one payment followed by zeros. -/
def absorbingReward (r : ℝ) : ℕ → ℝ := fun n => if n = 0 then r else 0

/-- Every positive finite horizon has total reward exactly `r`. -/
theorem totalReward_absorbingReward_succ (r : ℝ) (n : ℕ) :
    totalReward (absorbingReward r) (n + 1) = r := by
  rw [totalReward, Finset.sum_range_succ']
  simp [absorbingReward]

/-- Undiscounted total reward converges to the one-stage payment. -/
theorem tendsto_totalReward_absorbingReward (r : ℝ) :
    Tendsto (fun n => totalReward (absorbingReward r) (n + 1)) atTop (𝓝 r) := by
  rw [show (fun n => totalReward (absorbingReward r) (n + 1)) = (fun _ : ℕ => r) from
    funext (totalReward_absorbingReward_succ r)]
  exact tendsto_const_nhds

/-- The finite-horizon average is the one-stage payment divided by the horizon. -/
theorem meanAverage_absorbingReward (r : ℝ) (n : ℕ) :
    meanAverage (absorbingReward r) n = r / (n + 1) := by
  change totalReward (absorbingReward r) (n + 1) / (n + 1) = _
  rw [totalReward_absorbingReward_succ]

/-- The mean payoff after one-step absorption is zero. -/
theorem tendsto_meanAverage_absorbingReward (r : ℝ) :
    Tendsto (meanAverage (absorbingReward r)) atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => r / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 0) :=
    (tendsto_add_atTop_iff_nat (f := fun n : ℕ => r / (n : ℝ)) 1).2
      (tendsto_const_div_atTop_nhds_zero_nat r)
  rw [show meanAverage (absorbingReward r) = (fun n : ℕ => r / (n + 1)) from
    funext (meanAverage_absorbingReward r)]
  simpa only [Nat.cast_add, Nat.cast_one] using h

/-- **Absorption separates total reward from the normalized discounted limit.**
The unnormalized discounted values and total rewards both tend to `r`, while the
normalized discounted values tend to zero; for nonzero `r` these limits differ. -/
theorem absorbing_normalized_limit_ne_totalReward {r : ℝ} (hr : r ≠ 0) :
    Tendsto (absorbingSeqValue r) atTop (𝓝 r) ∧
      Tendsto (fun n => totalReward (absorbingReward r) (n + 1)) atTop (𝓝 r) ∧
      Tendsto (fun n => (1 - discountSeq n) * absorbingSeqValue r n) atTop (𝓝 0) ∧
      (0 : ℝ) ≠ r :=
  ⟨tendsto_absorbingSeqValue r, tendsto_totalReward_absorbingReward r,
    tendsto_normalized_absorbingSeqValue r, Ne.symm hr⟩

/-- The normalized discounted limit agrees with the zero mean payoff after absorption. -/
theorem absorbing_normalized_limit_eq_meanPayoff (r : ℝ) :
    Tendsto (fun n => (1 - discountSeq n) * absorbingSeqValue r n) atTop (𝓝 0) ∧
      Tendsto (meanAverage (absorbingReward r)) atTop (𝓝 0) :=
  ⟨tendsto_normalized_absorbingSeqValue r, tendsto_meanAverage_absorbingReward r⟩

end SafeAgents.Others.DiscountedLimit
