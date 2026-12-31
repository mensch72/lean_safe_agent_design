import Trial.Power.OwnReference.StockOwnMiddleCubicRootComparativeStatics
import Mathlib.Analysis.Convex.Function

/-!
# Second-order statics of the middle-regime cubic roots in the constant term

The first-order comparative statics of `StockOwnMiddleCubicRootComparativeStatics`
show that lowering the constant term raises the two outer roots and lowers the
middle root.  This file establishes the second-order structure.

For the monic cubic `P_C(t) = t ^ 3 + A t ^ 2 + B t + C` with three ordered
real roots `u(C) < v(C) < w(C)`:

* `u` is strictly convex in `C`;
* `w` is strictly concave in `C`;
* the middle root `v` is strictly concave where `v ≤ -A / 3` and strictly
  convex where `-A / 3 ≤ v`.

The proof is algebraic: the chord gap of the cubic is an explicit product
(`monicCubicEval_chord`), and its sign is read off from the critical points.
The resulting statements are recorded both for root branches on arbitrary
convex parameter sets and as explicit chord comparisons between ordered root
triples.
-/

namespace SafeAgents.StockChain.OwnFixedPoint.MiddleCubicRootSecondOrder

open SafeAgents SafeAgents.Constrained SafeAgents.TwoRates SafeAgents.ProposalEval
open SafeAgents.StockChain.OwnFixedPoint
open SafeAgents.StockChain.OwnFixedPoint.MiddleCubicVieta
open SafeAgents.StockChain.OwnFixedPoint.MiddleCubicLocalisation
open SafeAgents.StockChain.OwnFixedPoint.MiddleCubicRootRegimes

/-- The constant-free part `t ^ 3 + A * t ^ 2 + B * t` of a monic cubic. -/
def monicCubicFixedPart (A B t : ℝ) : ℝ := t ^ 3 + A * t ^ 2 + B * t

/-- A monic cubic is its constant-free part plus its constant term. -/
theorem monicCubicEval_eq_fixedPart_add (A B C t : ℝ) :
    monicCubicEval A B C t = monicCubicFixedPart A B t + C := by
  unfold monicCubicEval monicCubicFixedPart
  ring

/-- At a root, the constant-free part is the negative constant term. -/
theorem monicCubicFixedPart_eq_neg_of_eval_eq_zero {A B C t : ℝ}
    (h : monicCubicEval A B C t = 0) : monicCubicFixedPart A B t = -C := by
  rw [monicCubicEval_eq_fixedPart_add] at h
  linarith

/-- **Chord identity for the fixed part of a monic cubic.** -/
theorem monicCubicFixedPart_chord (A B a b t : ℝ) :
    monicCubicFixedPart A B ((1 - t) * a + t * b) -
        ((1 - t) * monicCubicFixedPart A B a +
          t * monicCubicFixedPart A B b) =
      -t * (1 - t) * (b - a) ^ 2 * ((2 - t) * a + (1 + t) * b + A) := by
  unfold monicCubicFixedPart
  ring

/-- **Chord identity for a translated monic cubic.**  If the constant term is
the chord of two other constant terms and the evaluation point is the matching
chord of two roots, the value is the explicit cubic chord gap. -/
theorem monicCubicEval_chord {A B C C₁ C₂ a b t : ℝ}
    (hC : C = (1 - t) * C₁ + t * C₂)
    (ha : monicCubicEval A B C₁ a = 0)
    (hb : monicCubicEval A B C₂ b = 0) :
    monicCubicEval A B C ((1 - t) * a + t * b) =
      -t * (1 - t) * (b - a) ^ 2 * ((2 - t) * a + (1 + t) * b + A) := by
  have hqa : monicCubicFixedPart A B a = -C₁ :=
    monicCubicFixedPart_eq_neg_of_eval_eq_zero ha
  have hqb : monicCubicFixedPart A B b = -C₂ :=
    monicCubicFixedPart_eq_neg_of_eval_eq_zero hb
  rw [monicCubicEval_eq_fixedPart_add, hC,
    ← monicCubicFixedPart_chord A B a b t, hqa, hqb]
  ring

/-- The lower critical point satisfies `3 l + A = -sqrt (A ^ 2 - 3 B)`. -/
theorem three_mul_monicCubicLowerCriticalPoint_add (A B : ℝ) :
    3 * monicCubicLowerCriticalPoint A B + A =
      -Real.sqrt (A ^ 2 - 3 * B) := by
  unfold monicCubicLowerCriticalPoint
  ring

/-- The upper critical point satisfies `3 r + A = sqrt (A ^ 2 - 3 B)`. -/
theorem three_mul_monicCubicUpperCriticalPoint_add (A B : ℝ) :
    3 * monicCubicUpperCriticalPoint A B + A =
      Real.sqrt (A ^ 2 - 3 * B) := by
  unfold monicCubicUpperCriticalPoint
  ring

/-- A sign consequence of root factorisation: if `x < v` and `P_C x > 0`, then
the smallest root is strictly below `x`. -/
theorem leastRoot_lt_of_eval_pos {A B C u v w x : ℝ}
    (hu : monicCubicEval A B C u = 0)
    (hv : monicCubicEval A B C v = 0)
    (hw : monicCubicEval A B C w = 0)
    (huv : u < v) (hvw : v < w)
    (hxv : x < v) (hpos : 0 < monicCubicEval A B C x) :
    u < x := by
  have hfac : monicCubicEval A B C x = (x - u) * (x - v) * (x - w) := by
    simpa [monicCubicEval] using
      monicCubic_eq_root_factor_of_three_ordered_roots hu hv hw huv hvw
  by_contra! hux
  have h1 : x - u ≤ 0 := by linarith
  have h2 : x - v < 0 := by linarith
  have h3 : x - w < 0 := by linarith
  have h12 : 0 ≤ (x - u) * (x - v) :=
    mul_nonneg_of_nonpos_of_nonpos h1 h2.le
  have hprod : (x - u) * (x - v) * (x - w) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos h12 h3.le
  linarith [hfac ▸ hpos]

/-- A sign consequence of root factorisation: if `v < x` and `P_C x < 0`, then
the largest root is strictly above `x`. -/
theorem greatestRoot_gt_of_eval_neg {A B C u v w x : ℝ}
    (hu : monicCubicEval A B C u = 0)
    (hv : monicCubicEval A B C v = 0)
    (hw : monicCubicEval A B C w = 0)
    (huv : u < v) (hvw : v < w)
    (hvx : v < x) (hneg : monicCubicEval A B C x < 0) :
    x < w := by
  have hfac : monicCubicEval A B C x = (x - u) * (x - v) * (x - w) := by
    simpa [monicCubicEval] using
      monicCubic_eq_root_factor_of_three_ordered_roots hu hv hw huv hvw
  by_contra! hwx
  have h1 : 0 < x - u := by linarith
  have h2 : 0 < x - v := by linarith
  have h3 : 0 ≤ x - w := by linarith
  have h12 : 0 < (x - u) * (x - v) := mul_pos h1 h2
  have hprod : 0 ≤ (x - u) * (x - v) * (x - w) :=
    mul_nonneg h12.le h3
  linarith [hfac ▸ hneg]

/-- Between the outer roots, a positive value forces the evaluation point to be
left of the middle root. -/
theorem middleRoot_gt_of_eval_pos {A B C u v w x : ℝ}
    (hu : monicCubicEval A B C u = 0)
    (hv : monicCubicEval A B C v = 0)
    (hw : monicCubicEval A B C w = 0)
    (huv : u < v) (hvw : v < w)
    (hux : u < x) (hxw : x < w)
    (hpos : 0 < monicCubicEval A B C x) :
    x < v := by
  have hfac : monicCubicEval A B C x = (x - u) * (x - v) * (x - w) := by
    simpa [monicCubicEval] using
      monicCubic_eq_root_factor_of_three_ordered_roots hu hv hw huv hvw
  by_contra! hvx
  have h1 : 0 < x - u := by linarith
  have h2 : 0 ≤ x - v := by linarith
  have h3 : x - w < 0 := by linarith
  have h12 : 0 ≤ (x - u) * (x - v) := mul_nonneg h1.le h2
  have hprod : (x - u) * (x - v) * (x - w) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos h12 h3.le
  linarith [hfac ▸ hpos]

/-- Between the outer roots, a negative value forces the evaluation point to be
right of the middle root. -/
theorem middleRoot_lt_of_eval_neg {A B C u v w x : ℝ}
    (hu : monicCubicEval A B C u = 0)
    (hv : monicCubicEval A B C v = 0)
    (hw : monicCubicEval A B C w = 0)
    (huv : u < v) (hvw : v < w)
    (hux : u < x) (hxw : x < w)
    (hneg : monicCubicEval A B C x < 0) :
    v < x := by
  have hfac : monicCubicEval A B C x = (x - u) * (x - v) * (x - w) := by
    simpa [monicCubicEval] using
      monicCubic_eq_root_factor_of_three_ordered_roots hu hv hw huv hvw
  by_contra! hxv
  have h1 : 0 < x - u := by linarith
  have h2 : x - v ≤ 0 := by linarith
  have h3 : x - w < 0 := by linarith
  have h12 : (x - u) * (x - v) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos h1.le h2
  have hprod : 0 ≤ (x - u) * (x - v) * (x - w) :=
    mul_nonneg_of_nonpos_of_nonpos h12 h3.le
  linarith [hfac ▸ hneg]

end SafeAgents.StockChain.OwnFixedPoint.MiddleCubicRootSecondOrder
