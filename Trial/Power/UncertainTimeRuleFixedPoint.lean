import Trial.Power.UncertainLearning
import Mathlib.Topology.MetricSpace.Contracting

/-!
# The discounted `TimeRule` as a finite fixed-point equation

In powerlessness coordinates `V s = lowOf η (L s)`, `TimeRule` is the affine equation
`V = b + A V`, where `b s = κ * (1 - a s) * lowOf η (P s)` and
`A s s' = a s * T s s'`.  If every transition row is a law and every discount is
strictly below one, the associated Bellman operator is a contraction in the sup
metric.  This file constructs its fixed point in the nonnegative cone, proves that
it is strictly positive, and hence obtains a unique real-valued long-term power `L`.
No acyclicity assumption is needed.

This is a result about the *factorized* `TimeRule` operator.  It does not by itself
identify that operator with a random-wait count recursion whose duration and next
situation are correlated.
-/

namespace SafeAgents.Uncertain.FixedPoint

open Finset WholeLow
open scoped Topology

variable {S : Type} [Fintype S]

/-- The one-step operator in powerlessness coordinates. -/
noncomputable def bellman (a : S → ℝ) (T : S → S → ℝ) (b V : S → ℝ) : S → ℝ :=
  fun s => b s + a s * ∑ s', T s s' * V s'

/-- A probability law is nonexpansive for the sup distance. -/
theorem abs_expected_sub_le {p : S → ℝ} (hp : IsLaw p) (V W : S → ℝ) :
    |(∑ s, p s * V s) - ∑ s, p s * W s| ≤ dist V W := by
  have hsum : (∑ s, p s * V s) - ∑ s, p s * W s = ∑ s, p s * (V s - W s) := by
    simp only [mul_sub, sum_sub_distrib]
  rw [hsum]
  calc
    |∑ s, p s * (V s - W s)| ≤ ∑ s, |p s * (V s - W s)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ = ∑ s, p s * |V s - W s| := by
      apply sum_congr rfl
      intro s _
      rw [abs_mul, abs_of_nonneg (hp.1 s)]
    _ ≤ ∑ s : S, p s * dist V W := by
      apply sum_le_sum
      intro s _
      apply mul_le_mul_of_nonneg_left _ (hp.1 s)
      calc
        |V s - W s| = dist (V s) (W s) := (Real.dist_eq _ _).symm
        _ ≤ dist V W := dist_le_pi_dist V W s
    _ = dist V W := by rw [← sum_mul, hp.2, one_mul]

/-- The one-step `TimeRule` operator is a contraction when all its discounts are
bounded by `q < 1`. -/
theorem bellman_contracting {a : S → ℝ} {T : S → S → ℝ} {b : S → ℝ} {q : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q < 1) (ha0 : ∀ s, 0 ≤ a s) (haq : ∀ s, a s ≤ q)
    (hT : ∀ s, IsLaw (T s)) :
    ContractingWith (⟨q, hq0⟩ : NNReal) (bellman a T b) := by
  refine ⟨?_, LipschitzWith.of_dist_le_mul ?_⟩
  · exact_mod_cast hq1
  · intro V W
    change dist (bellman a T b V) (bellman a T b W) ≤ q * dist V W
    apply (dist_pi_le_iff (mul_nonneg hq0 dist_nonneg)).2
    intro s
    have hstep : dist (bellman a T b V s) (bellman a T b W s) ≤ a s * dist V W := by
      simp only [bellman, Real.dist_eq]
      have hdiff : b s + a s * (∑ s', T s s' * V s') -
          (b s + a s * ∑ s', T s s' * W s') =
          a s * ((∑ s', T s s' * V s') - ∑ s', T s s' * W s') := by ring
      rw [hdiff, abs_mul, abs_of_nonneg (ha0 s)]
      exact mul_le_mul_of_nonneg_left (abs_expected_sub_le (hT s) V W) (ha0 s)
    exact hstep.trans (mul_le_mul_of_nonneg_right (haq s) dist_nonneg)

/-- A strictly positive immediate term and discounts below one give a strictly
positive fixed point.  Iteration from zero converges to it in the sup metric. -/
theorem exists_pos_bellman_fixedPoint [Nonempty S] {a : S → ℝ} {T : S → S → ℝ}
    {b : S → ℝ} (ha0 : ∀ s, 0 ≤ a s) (ha1 : ∀ s, a s < 1)
    (hT : ∀ s, IsLaw (T s)) (hb : ∀ s, 0 < b s) :
    ∃ V : S → ℝ, (∀ s, 0 < V s) ∧ Function.IsFixedPt (bellman a T b) V ∧
      Filter.Tendsto (fun n => (bellman a T b)^[n] 0) Filter.atTop (𝓝 V) := by
  obtain ⟨s₀, hs₀⟩ := Finite.exists_max a
  let q := a s₀
  have hq0 : 0 ≤ q := ha0 s₀
  have hq1 : q < 1 := ha1 s₀
  have hcontract : ContractingWith (⟨q, hq0⟩ : NNReal) (bellman a T b) :=
    bellman_contracting hq0 hq1 ha0 hs₀ hT
  let C : Set (S → ℝ) := {V | ∀ s, 0 ≤ V s}
  have hCclosed : IsClosed C := by
    have hset : C = ⋂ s, (fun V : S → ℝ => V s) ⁻¹' Set.Ici 0 := by
      ext V
      simp [C]
    rw [hset]
    exact isClosed_iInter fun s => isClosed_Ici.preimage (continuous_apply s)
  have hCcomplete : IsComplete C := hCclosed.isComplete
  have hmaps : Set.MapsTo (bellman a T b) C C := by
    intro V hV s
    change 0 ≤ b s + a s * ∑ s', T s s' * V s'
    have hV0 : ∀ s, 0 ≤ V s := hV
    have hsum : 0 ≤ ∑ s', T s s' * V s' :=
      sum_nonneg fun s' _ => mul_nonneg ((hT s).1 s') (hV0 s')
    exact add_nonneg (hb s).le (mul_nonneg (ha0 s) hsum)
  have hrestrict : ContractingWith (⟨q, hq0⟩ : NNReal) (hmaps.restrict (bellman a T b) C C) :=
    hcontract.restrict hmaps
  have hzero : (0 : S → ℝ) ∈ C := by simp [C]
  obtain ⟨V, hVC, hVfix, hVlim, _⟩ :=
    ContractingWith.exists_fixedPoint' hCcomplete hmaps hrestrict hzero (edist_ne_top _ _)
  have hV0 : ∀ s, 0 ≤ V s := hVC
  refine ⟨V, ?_, hVfix, hVlim⟩
  intro s
  have hsum : 0 ≤ ∑ s', T s s' * V s' :=
    sum_nonneg fun s' _ => mul_nonneg ((hT s).1 s') (hV0 s')
  have heq := congrFun hVfix s
  change b s + a s * (∑ s', T s s' * V s') = V s at heq
  have hcont : 0 ≤ a s * ∑ s', T s s' * V s' := mul_nonneg (ha0 s) hsum
  linarith [hb s]

/-- **Existence and uniqueness of long-term power for the factorized discounted
rule, including cyclic finite situation graphs.**  The assumption `a s < 1` is the
uniform contraction hypothesis; finiteness turns it into a single bound `q < 1`.
The constructed powerlessness values are strictly positive, so `levelL` converts
them back to real long-term powers. -/
theorem exists_unique_timeRule [Nonempty S] {η κ : ℝ} (hη : η ≠ 0) (hκ : 0 < κ)
    (a : S → ℝ) (T : S → S → ℝ) (P : S → ℝ) (ha0 : ∀ s, 0 ≤ a s)
    (ha1 : ∀ s, a s < 1) (hT : ∀ s, IsLaw (T s)) :
    ∃! L : S → ℝ, TimeRule η κ a T P L := by
  let b : S → ℝ := fun s => κ * (1 - a s) * lowOf η (P s)
  have hb : ∀ s, 0 < b s := by
    intro s
    exact mul_pos (mul_pos hκ (sub_pos.2 (ha1 s))) (lowOf_pos η (P s))
  obtain ⟨V, hVpos, hVfix, _⟩ := exists_pos_bellman_fixedPoint ha0 ha1 hT hb
  let L : S → ℝ := fun s => levelL η (V s)
  have hL : TimeRule η κ a T P L := by
    intro s
    have hlow : ∀ s, lowOf η (L s) = V s := fun s => lowOf_levelL hη (hVpos s)
    simp only [hlow]
    simpa only [bellman, b] using (congrFun hVfix s).symm
  refine ⟨L, hL, ?_⟩
  intro L' hL'
  obtain ⟨s₀, hs₀⟩ := Finite.exists_max a
  let q := a s₀
  have hq0 : 0 ≤ q := ha0 s₀
  have hq1 : q < 1 := ha1 s₀
  have hcontract : ContractingWith (⟨q, hq0⟩ : NNReal) (bellman a T b) :=
    bellman_contracting hq0 hq1 ha0 hs₀ hT
  have hL'fix : Function.IsFixedPt (bellman a T b) (fun s => lowOf η (L' s)) := by
    funext s
    simpa only [bellman, b] using (hL' s).symm
  have hVunique : (fun s => lowOf η (L' s)) = V :=
    hcontract.fixedPoint_unique' hL'fix hVfix
  funext s
  calc
    L' s = levelL η (lowOf η (L' s)) := (levelL_lowOf hη _).symm
    _ = levelL η (V s) := by rw [congrFun hVunique s]
    _ = L s := rfl

end SafeAgents.Uncertain.FixedPoint
