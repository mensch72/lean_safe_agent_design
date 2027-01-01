import Trial.Power.UncertainTimeRuleFixedPoint
import Mathlib.Topology.MetricSpace.Contracting

/-!
# A non-factorized mean-discount fixed point

For a general joint law of a random wait and its landing, the continuation
coefficient is the discount-weighted landing kernel, not necessarily the product
of the mean wait discount and the marginal landing kernel.  This file proves
that the resulting affine operator is still a contraction when its row sums are
uniformly below one.  It also gives existence and uniqueness for the associated
non-factorized time rule and a quantitative stability estimate.

No claim is made here that the old factorized `TimeRule` follows without an
additional factorization or residual hypothesis.
-/

namespace SafeAgents.Uncertain.GeneralizedWaitFixedPoint

open Finset WholeLow
open scoped Topology

variable {S : Type} [Fintype S]

/-- The affine Bellman operator for an arbitrary nonnegative continuation
kernel.  Unlike `FixedPoint.bellman`, this does not factor the kernel into a
situation discount times a probability row. -/
noncomputable def affineBellman (A : S → S → ℝ) (b V : S → ℝ) : S → ℝ :=
  fun s => b s + ∑ s', A s s' * V s'

/-- The mean-discount rule with a general discount-weighted continuation
kernel.  The intended hypothesis is `a s = ∑ s', A s s'`: `a` is the mean wait
discount and `A` records its correlation with the landing. -/
def JointTimeRule (η κ : ℝ) (a : S → ℝ) (A : S → S → ℝ) (P L : S → ℝ) : Prop :=
  ∀ s, lowOf η (L s) = κ * (1 - a s) * lowOf η (P s) +
    ∑ s', A s s' * lowOf η (L s')

/-- A nonnegative kernel whose row sums are at most `q` is nonexpansive up to
the factor `q` in the sup metric. -/
theorem abs_affine_sub_le {A : S → S → ℝ} {q : ℝ}
    (hA0 : ∀ s s', 0 ≤ A s s') (hAq : ∀ s, ∑ s', A s s' ≤ q)
    (V W : S → ℝ) (s : S) :
    |(∑ s', A s s' * V s') - ∑ s', A s s' * W s'| ≤ q * dist V W := by
  have hsum : (∑ s', A s s' * V s') - (∑ s', A s s' * W s') =
      ∑ s', A s s' * (V s' - W s') := by
    simp only [mul_sub, sum_sub_distrib]
  rw [hsum]
  calc
    |∑ s', A s s' * (V s' - W s')| ≤ ∑ s', |A s s' * (V s' - W s')| :=
      Finset.abs_sum_le_sum_abs _ _
    _ = ∑ s', A s s' * |V s' - W s'| := by
      apply sum_congr rfl
      intro s' _
      rw [abs_mul, abs_of_nonneg (hA0 s s')]
    _ ≤ ∑ _s' : S, A s _s' * dist V W := by
      apply sum_le_sum
      intro s' _
      apply mul_le_mul_of_nonneg_left _ (hA0 s s')
      calc
        |V s' - W s'| = dist (V s') (W s') := (Real.dist_eq _ _).symm
        _ ≤ dist V W := dist_le_pi_dist V W s'
    _ = (∑ s', A s s') * dist V W := by rw [Finset.sum_mul]
    _ ≤ q * dist V W := mul_le_mul_of_nonneg_right (hAq s) dist_nonneg

/-- The non-factorized affine operator is a contraction when all kernel entries
are nonnegative and all row sums have a uniform bound `q < 1`. -/
theorem affineBellman_contracting {A : S → S → ℝ} {b : S → ℝ} {q : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q < 1) (hA0 : ∀ s s', 0 ≤ A s s')
    (hAq : ∀ s, ∑ s', A s s' ≤ q) :
    ContractingWith (⟨q, hq0⟩ : NNReal) (affineBellman A b) := by
  refine ⟨?_, LipschitzWith.of_dist_le_mul ?_⟩
  · exact_mod_cast hq1
  · intro V W
    change dist (affineBellman A b V) (affineBellman A b W) ≤ q * dist V W
    apply (dist_pi_le_iff (mul_nonneg hq0 dist_nonneg)).2
    intro s
    simp only [affineBellman, Real.dist_eq]
    have hdiff : b s + (∑ s', A s s' * V s') -
        (b s + ∑ s', A s s' * W s') =
        (∑ s', A s s' * V s') - ∑ s', A s s' * W s' := by ring
    rw [hdiff]
    exact abs_affine_sub_le hA0 hAq V W s

/-- A strictly positive immediate term and row sums below one give a strictly
positive fixed point.  Iteration from zero converges to it in the sup metric. -/
theorem exists_pos_affineBellman_fixedPoint [Nonempty S]
    {A : S → S → ℝ} {b : S → ℝ} {q : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q < 1) (hA0 : ∀ s s', 0 ≤ A s s')
    (hAq : ∀ s, ∑ s', A s s' ≤ q) (hb : ∀ s, 0 < b s) :
    ∃ V : S → ℝ, (∀ s, 0 < V s) ∧ Function.IsFixedPt (affineBellman A b) V ∧
      Filter.Tendsto (fun n => (affineBellman A b)^[n] 0) Filter.atTop (𝓝 V) := by
  let hcontract : ContractingWith (⟨q, hq0⟩ : NNReal) (affineBellman A b) :=
    affineBellman_contracting hq0 hq1 hA0 hAq
  let C : Set (S → ℝ) := {V | ∀ s, 0 ≤ V s}
  have hCclosed : IsClosed C := by
    have hset : C = ⋂ s, (fun V : S → ℝ => V s) ⁻¹' Set.Ici 0 := by
      ext V
      simp [C]
    rw [hset]
    exact isClosed_iInter fun s => isClosed_Ici.preimage (continuous_apply s)
  have hCcomplete : IsComplete C := hCclosed.isComplete
  have hmaps : Set.MapsTo (affineBellman A b) C C := by
    intro V hV s
    change 0 ≤ b s + ∑ s', A s s' * V s'
    have hV0 : ∀ s, 0 ≤ V s := hV
    have hsum : 0 ≤ ∑ s', A s s' * V s' :=
      sum_nonneg fun s' _ => mul_nonneg (hA0 s s') (hV0 s')
    exact add_nonneg (hb s).le hsum
  have hrestrict : ContractingWith (⟨q, hq0⟩ : NNReal)
      (hmaps.restrict (affineBellman A b) C C) := hcontract.restrict hmaps
  have hzero : (0 : S → ℝ) ∈ C := by simp [C]
  obtain ⟨V, hVC, hVfix, hVlim, _⟩ :=
    ContractingWith.exists_fixedPoint' hCcomplete hmaps hrestrict hzero (edist_ne_top _ _)
  have hV0 : ∀ s, 0 ≤ V s := hVC
  refine ⟨V, ?_, hVfix, hVlim⟩
  intro s
  have hsum : 0 ≤ ∑ s', A s s' * V s' :=
    sum_nonneg fun s' _ => mul_nonneg (hA0 s s') (hV0 s')
  have heq := congrFun hVfix s
  change b s + (∑ s', A s s' * V s') = V s at heq
  linarith [hb s]

/-- **Existence and uniqueness for the non-factorized mean-discount rule.**
The row-sum identity says that `a` is precisely the mean discount; no
factorization of `A` into `a` times a marginal transition law is assumed. -/
theorem exists_unique_jointTimeRule [Nonempty S] {η κ : ℝ} {q : ℝ}
    (hη : η ≠ 0) (hκ : 0 < κ) (hq0 : 0 ≤ q) (hq1 : q < 1)
    (a : S → ℝ) (A : S → S → ℝ) (P : S → ℝ)
    (haq : ∀ s, a s ≤ q) (ha1 : ∀ s, a s < 1)
    (hA0 : ∀ s s', 0 ≤ A s s') (haA : ∀ s, ∑ s', A s s' = a s) :
    ∃! L : S → ℝ, JointTimeRule η κ a A P L := by
  let b : S → ℝ := fun s => κ * (1 - a s) * lowOf η (P s)
  have hAq : ∀ s, ∑ s', A s s' ≤ q := by
    intro s
    rw [haA s]
    exact haq s
  have hb : ∀ s, 0 < b s := by
    intro s
    exact mul_pos (mul_pos hκ (sub_pos.2 (ha1 s))) (lowOf_pos η (P s))
  obtain ⟨V, hVpos, hVfix, _⟩ :=
    exists_pos_affineBellman_fixedPoint hq0 hq1 hA0 hAq hb
  let hcontract : ContractingWith (⟨q, hq0⟩ : NNReal) (affineBellman A b) :=
    affineBellman_contracting hq0 hq1 hA0 hAq
  let L : S → ℝ := fun s => levelL η (V s)
  have hL : JointTimeRule η κ a A P L := by
    intro s
    have hlow : ∀ s, lowOf η (L s) = V s := fun s => lowOf_levelL hη (hVpos s)
    simp only [hlow]
    simpa only [affineBellman, b] using (congrFun hVfix s).symm
  refine ⟨L, hL, ?_⟩
  intro L' hL'
  have hL'fix : Function.IsFixedPt (affineBellman A b) (fun s => lowOf η (L' s)) := by
    funext s
    simpa only [affineBellman, b] using (hL' s).symm
  have hVunique : (fun s => lowOf η (L' s)) = V :=
    hcontract.fixedPoint_unique' hL'fix hVfix
  funext s
  calc
    L' s = levelL η (lowOf η (L' s)) := (levelL_lowOf hη _).symm
    _ = levelL η (V s) := by rw [congrFun hVunique s]
    _ = L s := rfl

/-- **Stability of non-factorized fixed points.**  If two affine operators are
uniformly `C`-close and the first has contraction bound `q`, any fixed points
`V` and `W` are at distance at most `C / (1 - q)`.  The second operator need not
factor either. -/
theorem dist_fixedPoint_fixedPoint_le {A A' : S → S → ℝ} {b b' : S → ℝ} {q C : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q < 1) (hA0 : ∀ s s', 0 ≤ A s s')
    (hAq : ∀ s, ∑ s', A s s' ≤ q) {V W : S → ℝ}
    (hV : Function.IsFixedPt (affineBellman A b) V)
    (hW : Function.IsFixedPt (affineBellman A' b') W)
    (hclose : ∀ Z, dist (affineBellman A b Z) (affineBellman A' b' Z) ≤ C) :
    dist V W ≤ C / (1 - q) := by
  let hcontract : ContractingWith (⟨q, hq0⟩ : NNReal) (affineBellman A b) :=
    affineBellman_contracting hq0 hq1 hA0 hAq
  have h := hcontract.dist_fixedPoint_fixedPoint_of_dist_le'
    (affineBellman A' b') hV hW hclose
  change dist V W ≤ C / (1 - q) at h
  exact h

end SafeAgents.Uncertain.GeneralizedWaitFixedPoint
