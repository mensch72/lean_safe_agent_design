import Trial.Power.OwnReference.ParMonotonicity
import Trial.Power.OwnReference.ParOwnBranch
import Trial.Power.OwnReference.StockOwnContraction

/-!
# Variable-direction regularity of two-action constrained laws

A two-action constrained law is the sigmoid of its net-score gap.  Consequently
its sensitivity in an arbitrary parameter or reference direction is controlled
by the sensitivity of that gap, independently of any fixed strength ray.  The
explicit high-point family realizes the sigmoid itself, which also shows that
the global constant `1 / 4` cannot be lowered.
-/

namespace SafeAgents.Constrained.ParScoreSpaceRegularity

open SafeAgents.Constrained
open SafeAgents.Constrained.ParHomotopy
open SafeAgents.Constrained.ParMonotonicity
open SafeAgents.Constrained.ParOwnBranch
open SafeAgents.StockChain.OwnFixedPoint.Contraction
open SafeAgents.StockChain.OwnFixedPoint.NoDiscount
open scoped NNReal

variable {A : Type}

/-- The probability at a two-action menu changes by at most `1 / 4` times the
change in its net-score gap.  The two parameter tuples and references may vary
independently; no ray or monotonicity hypothesis is needed. -/
theorem abs_law_pair_sub_le_quarter_netGap
    {P₁ P₂ : Par} (hP₁ : 0 < P₁.beta) (hP₂ : 0 < P₂.beta)
    {c : ChoicePoint A} {a b : A} (hab : a ≠ b) (hm : c.menu = [a, b])
    (r₁ r₂ : ℝ) :
    |P₁.law c r₁ a - P₂.law c r₂ a| ≤
      (1 / 4 : ℝ) * |(P₁.net c r₁ a - P₁.net c r₁ b) -
        (P₂.net c r₂ a - P₂.net c r₂ b)| := by
  rw [law_pair_sigmoid hP₁ hab hm r₁, law_pair_sigmoid hP₂ hab hm r₂]
  simpa only [stockLogistic_eq_sigmoid] using
    (abs_stockLogistic_sub_le_quarter
      (P₁.net c r₁ a - P₁.net c r₁ b)
      (P₂.net c r₂ a - P₂.net c r₂ b))

/-- Along any differentiable reference path, the directional derivative of a
two-action law is the sigmoid derivative at the current net-score gap times the
directional derivative of that gap. -/
theorem hasDerivAt_law_pair_of_hasDerivAt_netGap
    {P : Par} (hP : 0 < P.beta) {c : ChoicePoint A} {a b : A}
    (hab : a ≠ b) (hm : c.menu = [a, b]) {r : ℝ → ℝ} {x d : ℝ}
    (hgap : HasDerivAt (fun t => P.net c (r t) a - P.net c (r t) b) d x) :
    HasDerivAt (fun t => P.law c (r t) a)
      (Real.sigmoid (P.net c (r x) a - P.net c (r x) b) *
        (1 - Real.sigmoid (P.net c (r x) a - P.net c (r x) b)) * d) x := by
  have hlaw : (fun t => P.law c (r t) a) =
      (fun t => Real.sigmoid (P.net c (r t) a - P.net c (r t) b)) := by
    funext t
    exact law_pair_sigmoid hP hab hm (r t)
  rw [hlaw]
  simpa only [Function.comp_def] using
    (HasDerivAt.comp (h₂ := Real.sigmoid)
      (h := fun t => P.net c (r t) a - P.net c (r t) b) x
      (Real.hasDerivAt_sigmoid (P.net c (r x) a - P.net c (r x) b)) hgap)

/-- The directional-derivative coefficient of a two-action law has absolute
value at most `1 / 4` times the absolute derivative of its net-score gap. -/
theorem abs_law_pair_directionalDeriv_le_quarter
    (P : Par) {c : ChoicePoint A} {a b : A} (r : ℝ → ℝ) (x d : ℝ) :
    |Real.sigmoid (P.net c (r x) a - P.net c (r x) b) *
      (1 - Real.sigmoid (P.net c (r x) a - P.net c (r x) b)) * d| ≤
        (1 / 4 : ℝ) * |d| := by
  have h := norm_deriv_sigmoid_le_quarter (P.net c (r x) a - P.net c (r x) b)
  rw [Real.deriv_sigmoid, Real.norm_eq_abs] at h
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right h (abs_nonneg d)

/-- Every global Lipschitz constant for the real sigmoid is at least `1 / 4`.
This is the optimality companion to the merged upper estimate; it follows by
evaluating the derivative bound at zero. -/
theorem quarter_le_of_lipschitzWith_sigmoid {K : ℝ≥0}
    (hK : LipschitzWith K Real.sigmoid) : (1 / 4 : ℝ) ≤ K := by
  have h := norm_deriv_le_of_lipschitz (𝕜 := ℝ) (x₀ := 0) hK
  norm_num [Real.deriv_sigmoid, Real.norm_eq_abs, Real.sigmoid_zero] at h
  exact h

/-- Real-valued form of the optimal sigmoid Lipschitz constant. -/
theorem quarter_le_of_abs_sigmoid_sub_le {K : ℝ} (hK : 0 ≤ K)
    (h : ∀ a b : ℝ, |Real.sigmoid a - Real.sigmoid b| ≤ K * |a - b|) :
    (1 / 4 : ℝ) ≤ K := by
  let K' : ℝ≥0 := Real.toNNReal K
  have hK' : (K' : ℝ) = K := by
    exact Real.coe_toNNReal K hK
  have hlip : LipschitzWith K' Real.sigmoid := by
    apply LipschitzWith.of_dist_le_mul
    intro a b
    simpa [Real.dist_eq, hK'] using h a b
  have hlower := quarter_le_of_lipschitzWith_sigmoid hlip
  rwa [hK'] at hlower

/-- On the explicit high-point Par family, varying the assistance strength
realizes the sigmoid with global constant `1 / 4`. -/
theorem abs_high_law_sub_le_quarter (s t : ℝ) :
    |(strengthPar.withStrengths s 1).law highPoint 1 true -
      (strengthPar.withStrengths t 1).law highPoint 1 true| ≤
        (1 / 4 : ℝ) * |s - t| := by
  rw [high_law_true s 1 1 le_rfl, high_law_true t 1 1 le_rfl]
  simpa only [stockLogistic_eq_sigmoid] using abs_stockLogistic_sub_le_quarter s t

/-- The high-point Par family also forces every global constant in its
strength-direction Lipschitz estimate to be at least `1 / 4`.  Together with
`abs_high_law_sub_le_quarter`, this proves that `1 / 4` is exactly optimal. -/
theorem quarter_le_of_abs_high_law_sub_le {K : ℝ} (hK : 0 ≤ K)
    (h : ∀ s t : ℝ,
      |(strengthPar.withStrengths s 1).law highPoint 1 true -
        (strengthPar.withStrengths t 1).law highPoint 1 true| ≤ K * |s - t|) :
    (1 / 4 : ℝ) ≤ K := by
  have hs (s : ℝ) :
      (strengthPar.withStrengths s 1).law highPoint 1 true = Real.sigmoid s :=
    high_law_true s 1 1 le_rfl
  apply quarter_le_of_abs_sigmoid_sub_le hK
  intro s t
  rw [← hs s, ← hs t]
  exact h s t

end SafeAgents.Constrained.ParScoreSpaceRegularity
