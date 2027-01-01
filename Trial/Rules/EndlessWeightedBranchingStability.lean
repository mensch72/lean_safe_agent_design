import Trial.Rules.EndlessWeightedBranchingBanach
import Mathlib

/-!
# Quantitative stability of weighted branching fixed points

This module proves a perturbation bound for fixed points of two weighted
branching updates on a common branching box.  The stochastic-row identities
make the bound explicit in the variation of the successor and terminal weights.
We also record the edge-value Lipschitz bound for the homogeneous affine
solution.
-/

namespace SafeAgents.OpenHier.WeightedBranchingStability

open Set Filter Topology Function
open SafeAgents.OpenHier.SelfReferentialMoveLaws
open SafeAgents.OpenHier.WeightedBranchingKernel
open SafeAgents.OpenHier.WeightedBranchingBanach

/-! ### A general fixed-point perturbation estimate -/

/-- If `F` is `K`-contractive on `S`, `z` is fixed by `F`, and `z'` is fixed by
a perturbed map `G`, then the distance between the fixed points is at most the
residual of `F` at `z'` divided by `1 - K`. -/
theorem dist_fixedPoint_le_of_contraction_perturbation
    {α : Type*} [MetricSpace α] {F G : α → α} {S : Set α} {K δ : ℝ}
    (hK1 : K < 1)
    (hlip : ∀ x ∈ S, ∀ y ∈ S, dist (F x) (F y) ≤ K * dist x y)
    {z z' : α} (hz : z ∈ S) (hz' : z' ∈ S)
    (hzfix : IsFixedPt F z) (hz'fix : IsFixedPt G z')
    (hδ : dist (F z') (G z') ≤ δ) :
    dist z z' ≤ δ / (1 - K) := by
  have htriangle : dist z z' ≤ K * dist z z' + δ := by
    calc
      dist z z' = dist (F z) (G z') := by rw [hzfix.eq, hz'fix.eq]
      _ ≤ dist (F z) (F z') + dist (F z') (G z') := dist_triangle _ _ _
      _ ≤ K * dist z z' + δ := add_le_add (hlip z hz z' hz') hδ
  have hden : 0 < 1 - K := sub_pos.2 hK1
  apply (le_div_iff₀ hden).2
  nlinarith

/-- The factor `1 / (1 - K)` in the general perturbation estimate is sharp:
a scalar linear map and a constant additive perturbation attain equality. -/
theorem fixedPoint_perturbation_bound_sharp {K δ : ℝ}
    (hK0 : 0 ≤ K) (hK1 : K < 1) (hδ : 0 ≤ δ) :
    ∃ F G : ℝ → ℝ, ∃ z z' : ℝ,
      IsFixedPt F z ∧ IsFixedPt G z' ∧
      (∀ x y, dist (F x) (F y) ≤ K * dist x y) ∧
      dist (F z') (G z') = δ ∧
      dist z z' = δ / (1 - K) := by
  have hden : 1 - K ≠ 0 := by linarith
  refine ⟨fun x => K * x, fun x => K * x + δ, 0, δ / (1 - K), ?_, ?_, ?_, ?_, ?_⟩
  · show K * 0 = 0
    simp
  · show K * (δ / (1 - K)) + δ = δ / (1 - K)
    field_simp [hden]
    ring
  · intro x y
    simp only [Real.dist_eq]
    rw [show K * x - K * y = K * (x - y) by ring, abs_mul, abs_of_nonneg hK0]
  · rw [Real.dist_eq, show K * (δ / (1 - K)) -
      (K * (δ / (1 - K)) + δ) = -δ by ring, abs_neg, abs_of_nonneg hδ]
  · rw [Real.dist_eq, zero_sub, abs_neg,
      abs_of_nonneg (div_nonneg hδ (by linarith : 0 ≤ 1 - K))]

/-! ### Exact dependence of the outside value on stochastic rows -/

/-- A stochastic row expresses the outside value as one plus a weighted
distance from one. -/
theorem outside_eq_one_add_of_stochasticWeights
    {ι : Type*} [Fintype ι] {P : ι → ι → ℝ} {r : ι → ℝ}
    (hsw : StochasticWeights P r) (v : ℝ) (w : ι → ℝ) (i : ι) :
    outside P r v w i =
      1 + (∑ j, P i j * (w j - 1)) + r i * (v - 1) := by
  have hsum := hsw.2.2 i
  have hsplit : (∑ j, P i j * (w j - 1)) =
      (∑ j, P i j * w j) - ∑ j, P i j := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    ring
  unfold outside
  rw [hsplit]
  linear_combination hsum

/-- The difference of two outside values at the same room vector depends only
on distances from one, not on the absolute size of the room vector. -/
theorem outside_sub_outside_weights
    {ι : Type*} [Fintype ι] {P P' : ι → ι → ℝ} {r r' : ι → ℝ}
    (hsw : StochasticWeights P r) (hsw' : StochasticWeights P' r')
    (v : ℝ) (w : ι → ℝ) (i : ι) :
    outside P r v w i - outside P' r' v w i =
      (∑ j, (P i j - P' i j) * (w j - 1)) + (r i - r' i) * (v - 1) := by
  rw [outside_eq_one_add_of_stochasticWeights hsw,
    outside_eq_one_add_of_stochasticWeights hsw']
  have hsplit : (∑ j, P i j * (w j - 1)) - (∑ j, P' i j * (w j - 1)) =
      ∑ j, (P i j - P' i j) * (w j - 1) := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    ring
  linear_combination hsplit

/-- Explicit row-variation bound for the difference of outside values. -/
theorem abs_outside_sub_outside_weights_le
    {ι : Type*} [Fintype ι] {P P' : ι → ι → ℝ} {r r' : ι → ℝ} {v : ℝ}
    (hsw : StochasticWeights P r) (hsw' : StochasticWeights P' r')
    {w : ι → ℝ} (hw : w ∈ branchBox (ι := ι) v) (i : ι) :
    |outside P r v w i - outside P' r' v w i| ≤
      ((∑ j, |P i j - P' i j|) + |r i - r' i|) * |v - 1| := by
  rw [outside_sub_outside_weights hsw hsw']
  calc
    |(∑ j, (P i j - P' i j) * (w j - 1)) + (r i - r' i) * (v - 1)| ≤
        |∑ j, (P i j - P' i j) * (w j - 1)| + |(r i - r' i) * (v - 1)| :=
      abs_add_le _ _
    _ ≤ (∑ j, |(P i j - P' i j) * (w j - 1)|) + |(r i - r' i) * (v - 1)| :=
      add_le_add (Finset.abs_sum_le_sum_abs _ _) le_rfl
    _ = (∑ j, |P i j - P' i j| * |w j - 1|) + |r i - r' i| * |v - 1| := by
      simp only [abs_mul]
    _ ≤ (∑ j, |P i j - P' i j| * |v - 1|) + |r i - r' i| * |v - 1| := by
      apply add_le_add _ le_rfl
      apply Finset.sum_le_sum
      intro j _
      exact mul_le_mul_of_nonneg_left
        (abs_sub_one_le_of_mem_Icc_min_max ((mem_branchBox.1 hw) j)) (abs_nonneg _)
    _ = ((∑ j, |P i j - P' i j|) + |r i - r' i|) * |v - 1| := by
      have hsum : (∑ j, |P i j - P' i j| * |v - 1|) =
          (∑ j, |P i j - P' i j|) * |v - 1| := (Finset.sum_mul _ _ _).symm
      rw [hsum]
      ring

/-! ### Stability under changes of successor and terminal weights -/

/-- Pointwise dependence of the weighted branching update on its stochastic
rows. -/
theorem dist_branchMap_weights_apply_le
    {ι : Type*} [Fintype ι] {φ : ℝ → ℝ} {e₀ e₁ e₂ : ι → ℝ}
    {P P' : ι → ι → ℝ} {r r' : ι → ℝ} {v : ℝ}
    (hφ : ∀ x, φ x ∈ Icc (0 : ℝ) 1)
    (he₀0 : ∀ i, 0 < e₀ i) (he₁1 : ∀ i, e₁ i ≤ 1) (he₂1 : ∀ i, e₂ i ≤ 1)
    (hsw : StochasticWeights P r) (hsw' : StochasticWeights P' r')
    {w : ι → ℝ} (hw : w ∈ branchBox (ι := ι) v) (i : ι) :
    dist (branchMap φ e₀ e₁ e₂ P r v w i)
        (branchMap φ e₀ e₁ e₂ P' r' v w i) ≤
      e₀ i * (((∑ j, |P i j - P' i j|) + |r i - r' i|) * |v - 1|) := by
  rw [Real.dist_eq]
  change |selfRoomMap φ (e₀ i) (e₁ i) (e₂ i) (outside P r v w i) (w i) -
    selfRoomMap φ (e₀ i) (e₁ i) (e₂ i) (outside P' r' v w i) (w i)| ≤ _
  unfold selfRoomMap
  have hlev : levelDiscount φ (e₁ i) (e₂ i) (w i) ≤ 1 :=
    levelDiscount_le_one (w := w i) hφ (he₁1 i) (he₂1 i)
  have hbase := abs_roomValueMap_sub_le
    (e₀ := e₀ i) (v := outside P r v w i) (v' := outside P' r' v w i)
    (e := levelDiscount φ (e₁ i) (e₂ i) (w i))
    (e' := levelDiscount φ (e₁ i) (e₂ i) (w i)) (he₀0 i).le hlev hlev
  simp only [sub_self, abs_zero, mul_zero, add_zero] at hbase
  exact hbase.trans (mul_le_mul_of_nonneg_left
    (abs_outside_sub_outside_weights_le hsw hsw' hw i) (he₀0 i).le)

/-- Sup-norm dependence of the weighted branching update on its stochastic
rows, with `D` bounding every row's total variation. -/
theorem dist_branchMap_weights_le
    {ι : Type*} [Fintype ι] {φ : ℝ → ℝ} {e₀ e₁ e₂ : ι → ℝ}
    {P P' : ι → ι → ℝ} {r r' : ι → ℝ} {v D : ℝ}
    (hφ : ∀ x, φ x ∈ Icc (0 : ℝ) 1)
    (he₀0 : ∀ i, 0 < e₀ i) (he₀1 : ∀ i, e₀ i ≤ 1)
    (he₁1 : ∀ i, e₁ i ≤ 1) (he₂1 : ∀ i, e₂ i ≤ 1)
    (hsw : StochasticWeights P r) (hsw' : StochasticWeights P' r')
    (hD0 : 0 ≤ D)
    (hD : ∀ i, (∑ j, |P i j - P' i j|) + |r i - r' i| ≤ D)
    {w : ι → ℝ} (hw : w ∈ branchBox (ι := ι) v) :
    dist (branchMap φ e₀ e₁ e₂ P r v w)
        (branchMap φ e₀ e₁ e₂ P' r' v w) ≤ D * |v - 1| := by
  rw [dist_pi_le_iff (mul_nonneg hD0 (abs_nonneg _))]
  intro i
  calc
    dist (branchMap φ e₀ e₁ e₂ P r v w i)
        (branchMap φ e₀ e₁ e₂ P' r' v w i) ≤
        e₀ i * (((∑ j, |P i j - P' i j|) + |r i - r' i|) * |v - 1|) :=
      dist_branchMap_weights_apply_le hφ he₀0 he₁1 he₂1 hsw hsw' hw i
    _ ≤ 1 * (((∑ j, |P i j - P' i j|) + |r i - r' i|) * |v - 1|) := by
      apply mul_le_mul_of_nonneg_right (he₀1 i)
      positivity
    _ ≤ 1 * (D * |v - 1|) := by
      apply mul_le_mul_of_nonneg_left _ zero_le_one
      exact mul_le_mul_of_nonneg_right (hD i) (abs_nonneg _)
    _ = D * |v - 1| := one_mul _

/-- **Fixed-point stability under stochastic-row perturbations.**  Only the
first system needs to be contractive; the second fixed point may be any fixed
point in the same box. -/
theorem dist_branchMap_fixedPoint_weights_le
    {ι : Type*} [Fintype ι] {φ : ℝ → ℝ} {e₀ e₁ e₂ : ι → ℝ}
    {P P' : ι → ι → ℝ} {r r' : ι → ℝ} {v D K : ℝ}
    (hcont : WeightedBranchContraction φ e₀ e₁ e₂ P r v K)
    (hφ : ∀ x, φ x ∈ Icc (0 : ℝ) 1)
    (he₀0 : ∀ i, 0 < e₀ i) (he₀1 : ∀ i, e₀ i ≤ 1)
    (he₁1 : ∀ i, e₁ i ≤ 1) (he₂1 : ∀ i, e₂ i ≤ 1)
    (hsw : StochasticWeights P r) (hsw' : StochasticWeights P' r')
    (hD0 : 0 ≤ D)
    (hD : ∀ i, (∑ j, |P i j - P' i j|) + |r i - r' i| ≤ D)
    {z z' : ι → ℝ} (hz : z ∈ branchBox (ι := ι) v)
    (hz' : z' ∈ branchBox (ι := ι) v)
    (hzfix : IsFixedPt (branchMap φ e₀ e₁ e₂ P r v) z)
    (hz'fix : IsFixedPt (branchMap φ e₀ e₁ e₂ P' r' v) z') :
    dist z z' ≤ (D * |v - 1|) / (1 - K) := by
  apply dist_fixedPoint_le_of_contraction_perturbation
    (S := branchBox (ι := ι) v) hcont.lt_one
    (fun x hx y hy => hcont.lipschitz x y hx hy) hz hz' hzfix hz'fix
  exact dist_branchMap_weights_le hφ he₀0 he₀1 he₁1 he₂1 hsw hsw' hD0 hD hz'

/-- Room-local `BranchFixed` version of stochastic-row stability. -/
theorem dist_branchFixed_weights_le
    {ι : Type*} [Fintype ι] {φ : ℝ → ℝ} {e₀ e₁ e₂ : ι → ℝ}
    {P P' : ι → ι → ℝ} {r r' : ι → ℝ} {v D K : ℝ}
    (hcont : WeightedBranchContraction φ e₀ e₁ e₂ P r v K)
    (hφ : ∀ x, φ x ∈ Icc (0 : ℝ) 1)
    (he₀0 : ∀ i, 0 < e₀ i) (he₀1 : ∀ i, e₀ i ≤ 1)
    (he₁1 : ∀ i, e₁ i ≤ 1) (he₂1 : ∀ i, e₂ i ≤ 1)
    (hsw : StochasticWeights P r) (hsw' : StochasticWeights P' r')
    (hD0 : 0 ≤ D)
    (hD : ∀ i, (∑ j, |P i j - P' i j|) + |r i - r' i| ≤ D)
    {z z' : ι → ℝ} (hz : z ∈ branchBox (ι := ι) v)
    (hz' : z' ∈ branchBox (ι := ι) v)
    (hzfix : BranchFixed φ e₀ e₁ e₂ P r v z)
    (hz'fix : BranchFixed φ e₀ e₁ e₂ P' r' v z') :
    dist z z' ≤ (D * |v - 1|) / (1 - K) :=
  dist_branchMap_fixedPoint_weights_le hcont hφ he₀0 he₀1 he₁1 he₂1 hsw hsw'
    hD0 hD hz hz' (isFixedPt_branchMap_iff.2 hzfix) (isFixedPt_branchMap_iff.2 hz'fix)

/-- **Existence and stability for two contractive stochastic-row systems.**
Both fixed points exist by the existing weighted Banach theorem, and their
distance obeys the explicit row-variation bound. -/
theorem exists_branchFixed_pair_weights_stability
    {ι : Type*} [Fintype ι] {φ : ℝ → ℝ} {e₀ e₁ e₂ : ι → ℝ}
    {P P' : ι → ι → ℝ} {r r' : ι → ℝ} {v D K K' : ℝ}
    (hcont : WeightedBranchContraction φ e₀ e₁ e₂ P r v K)
    (hcont' : WeightedBranchContraction φ e₀ e₁ e₂ P' r' v K')
    (hφ : ∀ x, φ x ∈ Icc (0 : ℝ) 1)
    (he₀0 : ∀ i, 0 < e₀ i) (he₀1 : ∀ i, e₀ i ≤ 1)
    (he₁1 : ∀ i, e₁ i ≤ 1) (he₂1 : ∀ i, e₂ i ≤ 1)
    (hsw : StochasticWeights P r) (hsw' : StochasticWeights P' r')
    (hD0 : 0 ≤ D)
    (hD : ∀ i, (∑ j, |P i j - P' i j|) + |r i - r' i| ≤ D) :
    ∃ z z' : ι → ℝ,
      z ∈ branchBox (ι := ι) v ∧ z' ∈ branchBox (ι := ι) v ∧
      BranchFixed φ e₀ e₁ e₂ P r v z ∧
      BranchFixed φ e₀ e₁ e₂ P' r' v z' ∧
      dist z z' ≤ (D * |v - 1|) / (1 - K) := by
  obtain ⟨z, hz, _hzfix, hzbf⟩ := branchMap_fixedPoint_exists hcont
  obtain ⟨z', hz', _hz'fix, hz'bf⟩ := branchMap_fixedPoint_exists hcont'
  exact ⟨z, z', hz, hz', hzbf, hz'bf,
    dist_branchFixed_weights_le hcont hφ he₀0 he₀1 he₁1 he₂1 hsw hsw'
      hD0 hD hz hz' hzbf hz'bf⟩

/-! ### Edge-value dependence of the homogeneous affine solution -/

/-- The homogeneous affine value is affine in the edge value, with slope equal
to the homogeneous slope. -/
theorem abs_homogeneousValue_sub (a s v v' : ℝ) :
    |homogeneousValue a s v - homogeneousValue a s v'| =
      |homogeneousSlope a s| * |v - v'| := by
  unfold homogeneousValue
  rw [show 1 + homogeneousSlope a s * (v - 1) -
      (1 + homogeneousSlope a s * (v' - 1)) =
      homogeneousSlope a s * (v - v') by ring, abs_mul]

/-- In the contraction regime the homogeneous affine solution is nonexpansive
in the edge value. -/
theorem abs_homogeneousValue_sub_le {a s v v' : ℝ}
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hs1 : s ≤ 1) (hden : a * s < 1) :
    |homogeneousValue a s v - homogeneousValue a s v'| ≤ |v - v'| := by
  rw [abs_homogeneousValue_sub,
    abs_of_nonneg (homogeneousSlope_nonneg ha0 hs1 hden)]
  simpa using mul_le_mul_of_nonneg_right
    (homogeneousSlope_le_one ha1 hden) (abs_nonneg (v - v'))

/-- Sup-norm edge-value stability of the constant homogeneous affine solution. -/
theorem dist_homogeneousValue_const_le {ι : Type*} [Fintype ι]
    {a s v v' : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hs1 : s ≤ 1)
    (hden : a * s < 1) :
    dist (fun _ : ι => homogeneousValue a s v)
      (fun _ : ι => homogeneousValue a s v') ≤ |v - v'| := by
  rw [dist_pi_le_iff (abs_nonneg _)]
  intro i
  simpa only [Real.dist_eq] using
    (abs_homogeneousValue_sub_le (v := v) (v' := v') ha0 ha1 hs1 hden)

end SafeAgents.OpenHier.WeightedBranchingStability
