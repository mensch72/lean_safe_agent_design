import Trial.Rules.EndlessWeightedCyclicPositiveMaximum
import Mathlib.Analysis.Convex.Jensen

/-!
# Jensen gaps and convex propagation for weighted cyclic rooms

For a stochastic successor row, the Jensen gap is the expected value of `f`
minus `f` of the expected successor value.  Besides the convex, concave and
strict-convex forms of Jensen's inequality, this file gives the exact quadratic
gap as a weighted variance.  At zero durations, weighted cyclic fixed points
are harmonic, so convexity and concavity propagate to subharmonicity and
superharmonicity inequalities for the fixed-point vector.
-/

namespace SafeAgents.OpenHier.WeightedCyclicJensen

open Set Function
open SafeAgents
open SafeAgents.OpenHier.BranchingDynamics
open SafeAgents.OpenHier.WeightedCyclicCoupling
open SafeAgents.OpenHier.WeightedCyclicTheory
open SafeAgents.OpenHier.WeightedCyclicPositiveMaximum

/-- The Jensen gap of one stochastic successor row. -/
noncomputable def weightedJensenGap {n : ℕ} (f : ℝ → ℝ)
    (P : Fin n → Fin n → ℝ) (w : Fin n → ℝ) (i : Fin n) : ℝ :=
  (∑ j, P i j * f (w j)) - f (weightedOutside P w i)

/-- Convex functions have nonnegative Jensen gap on every stochastic row. -/
theorem weightedJensenGap_nonneg {n : ℕ} {f : ℝ → ℝ} {P : Fin n → Fin n → ℝ}
    {w : Fin n → ℝ} (hP : WeightedStochastic P)
    (hf : ConvexOn ℝ univ f) (i : Fin n) :
    0 ≤ weightedJensenGap f P w i := by
  have h := hf.map_sum_le (t := Finset.univ) (w := P i) (p := w)
    (fun j _ => hP.1 i j) (by simpa using hP.2 i)
    (fun j _ => mem_univ (w j))
  simp only [smul_eq_mul] at h
  exact sub_nonneg.mpr h

/-- Concave functions have nonpositive Jensen gap on every stochastic row. -/
theorem weightedJensenGap_nonpos {n : ℕ} {f : ℝ → ℝ} {P : Fin n → Fin n → ℝ}
    {w : Fin n → ℝ} (hP : WeightedStochastic P)
    (hf : ConcaveOn ℝ univ f) (i : Fin n) :
    weightedJensenGap f P w i ≤ 0 := by
  have h := hf.le_map_sum (t := Finset.univ) (w := P i) (p := w)
    (fun j _ => hP.1 i j) (by simpa using hP.2 i)
    (fun j _ => mem_univ (w j))
  simp only [smul_eq_mul] at h
  exact sub_nonpos.mpr h

/-- For strictly convex `f`, a row has zero Jensen gap exactly when all values
in the support of that row agree. -/
theorem weightedJensenGap_eq_zero_iff {n : ℕ} {f : ℝ → ℝ} {P : Fin n → Fin n → ℝ}
    {w : Fin n → ℝ} (hP : WeightedStochastic P)
    (hf : StrictConvexOn ℝ univ f) (i : Fin n) :
    weightedJensenGap f P w i = 0 ↔
      ∀ j k, P i j ≠ 0 → P i k ≠ 0 → w j = w k := by
  have h := hf.map_sum_eq_iff_of_nonneg (t := Finset.univ) (w := P i) (p := w)
    (fun j _ => hP.1 i j) (by simpa using hP.2 i)
    (fun j _ => mem_univ (w j))
  simp only [smul_eq_mul, Finset.mem_univ, forall_const] at h
  constructor
  · intro hgap j k hj hk
    dsimp [weightedJensenGap, weightedOutside] at hgap
    have heq : f (∑ j, P i j * w j) = ∑ j, P i j * f (w j) := by
      linarith
    exact h.mp heq hj hk
  · intro hsupport
    have heq : f (∑ j, P i j * w j) = ∑ j, P i j * f (w j) := h.mpr (by
      intro j hj k hk
      exact hsupport j k hj hk)
    dsimp [weightedJensenGap, weightedOutside]
    rw [heq]
    ring

/-- For strictly convex `f`, the Jensen gap is positive exactly when the row
support contains two distinct values. -/
theorem weightedJensenGap_pos_iff {n : ℕ} {f : ℝ → ℝ} {P : Fin n → Fin n → ℝ}
    {w : Fin n → ℝ} (hP : WeightedStochastic P)
    (hf : StrictConvexOn ℝ univ f) (i : Fin n) :
    0 < weightedJensenGap f P w i ↔
      ∃ j k, P i j ≠ 0 ∧ P i k ≠ 0 ∧ w j ≠ w k := by
  have h := hf.map_sum_lt_iff_of_nonneg (t := Finset.univ) (w := P i) (p := w)
    (fun j _ => hP.1 i j) (by simpa using hP.2 i)
    (fun j _ => mem_univ (w j))
  simp only [smul_eq_mul, Finset.mem_univ] at h
  rw [weightedJensenGap, sub_pos]
  simpa only [weightedOutside, true_and, and_true] using h

/-- The quadratic Jensen gap is exactly the weighted variance about the row
mean; no symmetry or independence assumption is needed. -/
theorem weightedJensenGap_sq_eq_weightedVariance {n : ℕ}
    {P : Fin n → Fin n → ℝ} (hP : WeightedStochastic P)
    (w : Fin n → ℝ) (i : Fin n) :
    weightedJensenGap (fun x : ℝ => x ^ 2) P w i =
      ∑ j, P i j * (w j - weightedOutside P w i) ^ 2 := by
  let m := weightedOutside P w i
  have hmean : (∑ j, P i j * w j) = m := rfl
  change (∑ j, P i j * w j ^ 2) - m ^ 2 =
    ∑ j, P i j * (w j - m) ^ 2
  symm
  calc
    (∑ j, P i j * (w j - m) ^ 2) =
        ∑ j, (P i j * w j ^ 2 - 2 * m * (P i j * w j) + P i j * m ^ 2) := by
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = (∑ j, P i j * w j ^ 2) - 2 * m * (∑ j, P i j * w j) +
        (∑ j, P i j) * m ^ 2 := by
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, ← Finset.sum_mul]
    _ = (∑ j, P i j * w j ^ 2) - m ^ 2 := by
      rw [hmean, hP.2 i]
      ring

/-- At affine slope one, weighted cyclic fixed points are exactly harmonic
vectors, independently of the duration data. -/
theorem weightedCyclicFixedPoints_affine_slope_one_iff_harmonic
    {n : ℕ} {φ : ℝ → ℝ} {d₁ d₂ d₀ : Fin n → ℝ}
    {P : Fin n → Fin n → ℝ} {w : Fin n → ℝ}
    (hAff : RoomMapAffine φ (fun i => expFactor 1 (d₀ i))
      (fun i => expFactor 1 (d₁ i)) (fun i => expFactor 1 (d₂ i)) (fun _ => 1)) :
    WeightedCyclicFixedPoints φ d₁ d₂ d₀ P w ↔
      ∀ i, weightedOutside P w i = w i := by
  constructor
  · intro hfix i
    have hi := hfix i
    rw [weightedCyclicRoomMap, hAff i] at hi
    linarith
  · intro hharmonic i
    rw [weightedCyclicRoomMap, hAff i, hharmonic i]
    ring

/-- Convex functions propagate to subharmonicity at every affine slope-one
weighted cyclic fixed point. -/
theorem convex_map_le_of_weightedCyclicFixedPoints_affine_slope_one
    {n : ℕ} {φ f : ℝ → ℝ} {d₁ d₂ d₀ : Fin n → ℝ}
    {P : Fin n → Fin n → ℝ} {w : Fin n → ℝ}
    (hP : WeightedStochastic P)
    (hAff : RoomMapAffine φ (fun i => expFactor 1 (d₀ i))
      (fun i => expFactor 1 (d₁ i)) (fun i => expFactor 1 (d₂ i)) (fun _ => 1))
    (hfix : WeightedCyclicFixedPoints φ d₁ d₂ d₀ P w)
    (hf : ConvexOn ℝ univ f) (i : Fin n) :
    f (w i) ≤ ∑ j, P i j * f (w j) := by
  have hharmonic := (weightedCyclicFixedPoints_affine_slope_one_iff_harmonic hAff).mp hfix
  have hgap := weightedJensenGap_nonneg (f := f) (w := w) hP hf i
  dsimp [weightedJensenGap] at hgap
  rw [hharmonic i] at hgap
  linarith

/-- Concave functions propagate to superharmonicity at every affine slope-one
weighted cyclic fixed point. -/
theorem sum_le_concave_map_of_weightedCyclicFixedPoints_affine_slope_one
    {n : ℕ} {φ f : ℝ → ℝ} {d₁ d₂ d₀ : Fin n → ℝ}
    {P : Fin n → Fin n → ℝ} {w : Fin n → ℝ}
    (hP : WeightedStochastic P)
    (hAff : RoomMapAffine φ (fun i => expFactor 1 (d₀ i))
      (fun i => expFactor 1 (d₁ i)) (fun i => expFactor 1 (d₂ i)) (fun _ => 1))
    (hfix : WeightedCyclicFixedPoints φ d₁ d₂ d₀ P w)
    (hf : ConcaveOn ℝ univ f) (i : Fin n) :
    (∑ j, P i j * f (w j)) ≤ f (w i) := by
  have hharmonic := (weightedCyclicFixedPoints_affine_slope_one_iff_harmonic hAff).mp hfix
  have hgap := weightedJensenGap_nonpos (f := f) (w := w) hP hf i
  dsimp [weightedJensenGap] at hgap
  rw [hharmonic i] at hgap
  linarith

/-- At a zero-duration weighted cyclic fixed point, a convex function of the
values is subharmonic for every stochastic successor row. -/
theorem convex_map_le_of_weightedCyclicFixedPoints_zero_durations
    {n : ℕ} {φ f : ℝ → ℝ} {P : Fin n → Fin n → ℝ} {w : Fin n → ℝ}
    (hP : WeightedStochastic P)
    (hfix : WeightedCyclicFixedPoints φ (fun _ => 0) (fun _ => 0) (fun _ => 0) P w)
    (hf : ConvexOn ℝ univ f) (i : Fin n) :
    f (w i) ≤ ∑ j, P i j * f (w j) := by
  have hi := hfix i
  rw [weightedCyclicRoomMap_zero_durations] at hi
  have hgap := weightedJensenGap_nonneg (f := f) (w := w) hP hf i
  dsimp [weightedJensenGap] at hgap
  rw [hi] at hgap
  linarith

/-- At a zero-duration weighted cyclic fixed point, a concave function of the
values is superharmonic for every stochastic successor row. -/
theorem sum_le_concave_map_of_weightedCyclicFixedPoints_zero_durations
    {n : ℕ} {φ f : ℝ → ℝ} {P : Fin n → Fin n → ℝ} {w : Fin n → ℝ}
    (hP : WeightedStochastic P)
    (hfix : WeightedCyclicFixedPoints φ (fun _ => 0) (fun _ => 0) (fun _ => 0) P w)
    (hf : ConcaveOn ℝ univ f) (i : Fin n) :
    (∑ j, P i j * f (w j)) ≤ f (w i) := by
  have hi := hfix i
  rw [weightedCyclicRoomMap_zero_durations] at hi
  have hgap := weightedJensenGap_nonpos (f := f) (w := w) hP hf i
  dsimp [weightedJensenGap] at hgap
  rw [hi] at hgap
  linarith

end SafeAgents.OpenHier.WeightedCyclicJensen
