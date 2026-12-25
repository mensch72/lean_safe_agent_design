import Trial.Mind.HypothesesMean
import Trial.Power.TrajCountReal

/-!
# Model uncertainty in the aggregate: the count with a real exponent (trial, task 5.6 (c))

`count_mean_le` (`Trial/Mind/HypothesesMean.lean`) compares the count of the mean capabilities with
the mean of the counts for every natural ζ, over any ordered field.  Here ζ ≥ 1 is a real number and
the scalars are ℝ; the inequality is Jensen's (`ConvexOn.map_sum_le` and `convexOn_rpow`).
-/

namespace SafeAgents
namespace Mind

/-- **(c) for a real exponent ζ ≥ 1: the count of the mean capabilities is at most the mean of the
counts**, for listed goals with positive volumes and non-negative capabilities.  By `cap_hidden` the
mean capabilities are those at the root of the second model, in which ϑ is hidden from the humans
too; the right-hand side is the power under uncertainty.

* `X`, `Γ`: the states and the goal labels
* `b`, `hb`: the credence (implicit); it is a probability
* `gl`, `vol`, `hvol`: the listed goals and their volumes, which are positive
* `C`, `hC`: the capability `C x g` at the state `x` for the goal `g`; it is non-negative
* `ζ`, `hζ`: the exponent (implicit); it is at least 1

The result is the inequality between the sum of the contributions (`goalContributionReal`) of the
mean capabilities and `powerUnderCredence` of the sums. -/
theorem countReal_mean_le {X Γ : Type} {b : FinDist ℝ X} (hb : b.IsProb) (gl : List Γ)
    (vol : Γ → ℝ) (hvol : ∀ g ∈ gl, 0 < vol g) (C : X → Γ → ℝ) (hC : ∀ x g, 0 ≤ C x g) {ζ : ℝ}
    (hζ : 1 ≤ ζ) :
    (gl.map fun g => goalContributionReal ζ (vol g) (powerUnderCredence b fun x => C x g)).sum
      ≤ powerUnderCredence b fun x =>
          (gl.map fun g => goalContributionReal ζ (vol g) (C x g)).sum := by
  induction gl with
  | nil => simp [powerUnderCredence, FinDist.expect]
  | cons g gl ih =>
    simp only [List.map_cons, List.sum_cons, powerUnderCredence] at ih ⊢
    rw [FinDist.expect_add_fun]
    refine add_le_add ?_ (ih fun g' hg' => hvol g' (List.mem_cons_of_mem _ hg'))
    have hg := hvol g List.mem_cons_self
    have hj := (convexOn_rpow hζ).map_sum_le (t := b.toFinsupp.support) (w := b.toFinsupp)
      (p := fun x => C x g / vol g) (fun x _ => hb.toFinsupp.1 x) hb.toFinsupp.2
      fun x _ => div_nonneg (hC x g) hg.le
    unfold goalContributionReal
    rw [← FinDist.expect_toFinsupp b, ← FinDist.expect_toFinsupp b]
    have h1 : (Meas.expect b.toFinsupp fun x => C x g) / vol g
        = ∑ x ∈ b.toFinsupp.support, b.toFinsupp x • (C x g / vol g) := by
      simp only [Meas.expect, Finsupp.sum, Finset.sum_div, smul_eq_mul, mul_div_assoc]
    have h2 : (Meas.expect b.toFinsupp fun x => vol g * (C x g / vol g) ^ ζ)
        = vol g * ∑ x ∈ b.toFinsupp.support, b.toFinsupp x • (C x g / vol g) ^ ζ := by
      simp only [Meas.expect, Finsupp.sum, Finset.mul_sum, smul_eq_mul, mul_left_comm]
    rw [h1, h2]
    exact mul_le_mul_of_nonneg_left hj hg.le

end Mind
end SafeAgents
