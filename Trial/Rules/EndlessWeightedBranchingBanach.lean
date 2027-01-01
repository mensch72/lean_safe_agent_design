import Trial.Rules.EndlessWeightedBranching
import Trial.Rules.EndlessChainProductContraction
import Trial.Rules.EndlessBranchingDynamics

/-!
# Banach fixed point for weighted multi-successor branching rooms

`EndlessWeightedBranching` introduces the weighted branching room kernel
`branchMap` on `ι → ℝ` with convex multi-successor weights `StochasticWeights P r`
and proves that `branchMap` maps `branchBox v` into itself and satisfies the
Lipschitz estimate `dist_branchMap_le` with constant `K`.  This file supplies the
fixed-point consequences when `K < 1`:

* existence and uniqueness of a fixed point in `branchBox v` (Banach contractive
  mapping theorem on the closed box);
* positivity of the fixed point and its equivalence with `BranchFixed`;
* Picard iteration convergence with the standard explicit a priori and a
  posteriori geometric error bounds;
* uniqueness of a `BranchFixed` point in the box by transfer from `IsFixedPt`;
* the homogeneous affine solution formula when the room maps are uniformly
  affine and the successor weight rows have a common sum `s`; in particular
  for constant leaving discount, equal staying discounts and constant weights.
-/

namespace SafeAgents.OpenHier.WeightedBranchingBanach

open Set Filter Topology Function
open SafeAgents.OpenHier.SelfReferentialMoveLaws
open SafeAgents.OpenHier.WeightedBranchingKernel
open SafeAgents.OpenHier.BranchingDynamics
open SafeAgents.OpenHier.ChainProductContraction

/-! ### Bundled contraction hypothesis and contraction from `branchLip` -/

/-- A sup-norm contraction of the weighted branching update map on the
branching box `branchBox v`. -/
structure WeightedBranchContraction {ι : Type*} [Fintype ι]
    (φ : ℝ → ℝ) (e₀ e₁ e₂ : ι → ℝ) (P : ι → ι → ℝ) (r : ι → ℝ)
    (v K : ℝ) : Prop where
  mapsTo : Set.MapsTo (branchMap φ e₀ e₁ e₂ P r v)
    (branchBox (ι := ι) v) (branchBox (ι := ι) v)
  lipschitz : ∀ (w w' : ι → ℝ),
    w ∈ branchBox (ι := ι) v → w' ∈ branchBox (ι := ι) v →
      dist (branchMap φ e₀ e₁ e₂ P r v w)
        (branchMap φ e₀ e₁ e₂ P r v w') ≤ K * dist w w'
  nonneg : 0 ≤ K
  lt_one : K < 1

/-- The local `branchLip` bound `K < 1` together with `LevelReadingLipschitzOn`
supplies a weighted branching contraction on the box. -/
theorem weightedBranchContraction_of_branchLip
    {ι : Type*} [Fintype ι] {φ : ℝ → ℝ} {e₀ e₁ e₂ : ι → ℝ}
    {P : ι → ι → ℝ} {r : ι → ℝ} {v L K : ℝ}
    (hφ : ∀ x, φ x ∈ Icc (0 : ℝ) 1)
    (he₀0 : ∀ i, 0 < e₀ i) (he₀1 : ∀ i, e₀ i ≤ 1)
    (he₁0 : ∀ i, 0 < e₁ i) (he₁1 : ∀ i, e₁ i ≤ 1)
    (he₂0 : ∀ i, 0 < e₂ i) (he₂1 : ∀ i, e₂ i ≤ 1)
    (hsw : StochasticWeights P r) (hv : 0 < v)
    (hL0 : 0 ≤ L) (hLall : LevelReadingLipschitzOn φ v L)
    (hbound : ∀ i, branchLip e₀ e₁ e₂ P v L i ≤ K)
    (hK0 : 0 ≤ K) (hK1 : K < 1) :
    WeightedBranchContraction φ e₀ e₁ e₂ P r v K where
  mapsTo := fun w hw =>
    branchMap_mem_branchBox hφ he₀0 he₀1 he₁0 he₁1 he₂0 he₂1 hsw hv hw
  lipschitz := fun w w' hw hw' =>
    dist_branchMap_le hφ he₀0 he₁1 he₂1 hsw hL0 hLall hbound hK0 hw hw'
  nonneg := hK0
  lt_one := hK1

/-! ### Fixed points: uniqueness and Banach existence -/

/-- A contraction on the branching box has at most one fixed point in the box. -/
theorem branchMap_fixedPoint_unique
    {ι : Type*} [Fintype ι] {φ : ℝ → ℝ} {e₀ e₁ e₂ : ι → ℝ}
    {P : ι → ι → ℝ} {r : ι → ℝ} {v K : ℝ}
    (hcont : WeightedBranchContraction φ e₀ e₁ e₂ P r v K)
    {z z' : ι → ℝ} (hz : z ∈ branchBox (ι := ι) v)
    (hz' : z' ∈ branchBox (ι := ι) v)
    (hfix : IsFixedPt (branchMap φ e₀ e₁ e₂ P r v) z)
    (hfix' : IsFixedPt (branchMap φ e₀ e₁ e₂ P r v) z') :
    z = z' := by
  have h := hcont.lipschitz z z' hz hz'
  rw [hfix.eq, hfix'.eq] at h
  by_contra hne
  have hdpos : 0 < dist z z' := dist_pos.2 hne
  have hlt : K * dist z z' < dist z z' := by
    calc
      K * dist z z' < 1 * dist z z' :=
        mul_lt_mul_of_pos_right hcont.lt_one hdpos
      _ = dist z z' := one_mul _
  exact lt_irrefl _ (h.trans_lt hlt)

/-- **Banach fixed point with Picard bounds.**  A weighted branching contraction
on `branchBox v` has a fixed point `z` in the box, the equivalent room-local
solution `BranchFixed`, convergence of Picard iteration from every point of the
box, and the standard a priori and a posteriori error estimates.  The fixed
point is unique in the box. -/
theorem branchMap_picard
    {ι : Type*} [Fintype ι] {φ : ℝ → ℝ} {e₀ e₁ e₂ : ι → ℝ}
    {P : ι → ι → ℝ} {r : ι → ℝ} {v K : ℝ}
    (hcont : WeightedBranchContraction φ e₀ e₁ e₂ P r v K)
    (z0 : ι → ℝ) (hz0 : z0 ∈ branchBox (ι := ι) v) :
    ∃ z ∈ branchBox (ι := ι) v,
      IsFixedPt (branchMap φ e₀ e₁ e₂ P r v) z ∧
      BranchFixed φ e₀ e₁ e₂ P r v z ∧
      Tendsto (fun n : ℕ =>
          (branchMap φ e₀ e₁ e₂ P r v)^[n] z0) atTop (𝓝 z) ∧
      (∀ n : ℕ, dist ((branchMap φ e₀ e₁ e₂ P r v)^[n] z0) z ≤
        dist z0 (branchMap φ e₀ e₁ e₂ P r v z0) * K ^ n / (1 - K)) ∧
      (∀ n : ℕ, dist ((branchMap φ e₀ e₁ e₂ P r v)^[n] z0) z ≤
        dist ((branchMap φ e₀ e₁ e₂ P r v)^[n] z0)
          ((branchMap φ e₀ e₁ e₂ P r v)^[n + 1] z0) / (1 - K)) ∧
      (∀ z' ∈ branchBox (ι := ι) v,
        IsFixedPt (branchMap φ e₀ e₁ e₂ P r v) z' → z' = z) := by
  let F := branchMap φ e₀ e₁ e₂ P r v
  let S := branchBox (ι := ι) v
  have hmaps : MapsTo F S S := hcont.mapsTo
  have hlip : ∀ w ∈ S, ∀ w' ∈ S, dist (F w) (F w') ≤ K * dist w w' :=
    fun w hw w' hw' => hcont.lipschitz w w' hw hw'
  have hKNN : (0 : ℝ) ≤ K := hcont.nonneg
  have hcontractRestr : ContractingWith ⟨K, hKNN⟩ (hmaps.restrict F S S) := by
    refine ⟨?_, LipschitzWith.of_dist_le_mul ?_⟩
    · exact_mod_cast hcont.lt_one
    · intro x y
      change dist (F x.1) (F y.1) ≤ K * dist x.1 y.1
      exact hcont.lipschitz x.1 y.1 x.2 y.2
  have hcomplete : IsComplete S := (branchBox_closed (ι := ι) v).isComplete
  obtain ⟨z, hzS, hzfix, htend, _⟩ :=
    ContractingWith.exists_fixedPoint' (f := F) (K := ⟨K, hKNN⟩)
      hcomplete hmaps hcontractRestr hz0 (edist_ne_top _ _)
  refine ⟨z, hzS, hzfix, (isFixedPt_branchMap_iff).1 hzfix, htend, ?_, ?_, ?_⟩
  · intro n
    have hiter := iterate_dist_fixedPoint_le hKNN hlip hmaps hz0 hzS hzfix n
    have hinit := dist_fixedPoint_le_of_contraction hKNN hcont.lt_one hlip hz0 hzS hzfix
    have hpow : 0 ≤ K ^ n := pow_nonneg hKNN n
    calc
      dist (F^[n] z0) z ≤ K ^ n * dist z0 z := hiter
      _ ≤ K ^ n * (dist z0 (F z0) / (1 - K)) :=
        mul_le_mul_of_nonneg_left hinit hpow
      _ = dist z0 (F z0) * K ^ n / (1 - K) := by ring
  · intro n
    have hxmem : F^[n] z0 ∈ S := hmaps.iterate n hz0
    have h := dist_fixedPoint_le_of_contraction hKNN hcont.lt_one hlip hxmem hzS hzfix
    rw [Function.iterate_succ_apply']
    exact h
  · intro z' hz' hz'fix
    exact branchMap_fixedPoint_unique hcont hz' hzS hz'fix hzfix

/-- Existence of a fixed point of a weighted branching contraction on the box,
without the Picard estimates. -/
theorem branchMap_fixedPoint_exists
    {ι : Type*} [Fintype ι] {φ : ℝ → ℝ} {e₀ e₁ e₂ : ι → ℝ}
    {P : ι → ι → ℝ} {r : ι → ℝ} {v K : ℝ}
    (hcont : WeightedBranchContraction φ e₀ e₁ e₂ P r v K) :
    ∃ z ∈ branchBox (ι := ι) v,
      IsFixedPt (branchMap φ e₀ e₁ e₂ P r v) z ∧
      BranchFixed φ e₀ e₁ e₂ P r v z := by
  obtain ⟨z, hz, hfix, hbf, _⟩ :=
    branchMap_picard hcont (fun _ : ι => 1) (one_mem_branchBox v)
  exact ⟨z, hz, hfix, hbf⟩

/-- Transfer of contraction uniqueness to the room-local `BranchFixed`
equations on the box. -/
theorem branchFixed_unique_in_box
    {ι : Type*} [Fintype ι] {φ : ℝ → ℝ} {e₀ e₁ e₂ : ι → ℝ}
    {P : ι → ι → ℝ} {r : ι → ℝ} {v K : ℝ}
    (hcont : WeightedBranchContraction φ e₀ e₁ e₂ P r v K)
    {w w' : ι → ℝ}
    (hw : w ∈ branchBox (ι := ι) v) (hw' : w' ∈ branchBox (ι := ι) v)
    (hfix : BranchFixed φ e₀ e₁ e₂ P r v w)
    (hfix' : BranchFixed φ e₀ e₁ e₂ P r v w') :
    w = w' :=
  branchMap_fixedPoint_unique hcont hw hw'
    ((isFixedPt_branchMap_iff).2 hfix) ((isFixedPt_branchMap_iff).2 hfix')

/-! ### Positivity -/

/-- Every point of the branching box at a positive edge value is strictly
positive in every room. -/
theorem mem_branchBox_pos {ι : Type*} {v : ℝ} (hv : 0 < v)
    {w : ι → ℝ} (hw : w ∈ branchBox (ι := ι) v) : ∀ i, 0 < w i := by
  intro i
  have hi := (mem_branchBox.1 hw) i
  exact (lt_min zero_lt_one hv).trans_le hi.1

/-- An iterate of the branching update stays in the box, hence is positive at a
positive edge value. -/
theorem iterate_branchMap_pos
    {ι : Type*} [Fintype ι] {φ : ℝ → ℝ} {e₀ e₁ e₂ : ι → ℝ}
    {P : ι → ι → ℝ} {r : ι → ℝ} {v K : ℝ}
    (hcont : WeightedBranchContraction φ e₀ e₁ e₂ P r v K)
    (hv : 0 < v) {w : ι → ℝ} (hw : w ∈ branchBox (ι := ι) v) (n : ℕ) :
    ∀ i, 0 < (branchMap φ e₀ e₁ e₂ P r v)^[n] w i :=
  mem_branchBox_pos hv (hcont.mapsTo.iterate n hw)

/-- **Banach fixed point for weighted multi-successor branching rooms**, with
positivity and the equivalent `BranchFixed` formulation, from the local
`branchLip` bound. -/
theorem weightedBranching_banach
    {ι : Type*} [Fintype ι] {φ : ℝ → ℝ} {e₀ e₁ e₂ : ι → ℝ}
    {P : ι → ι → ℝ} {r : ι → ℝ} {v L K : ℝ}
    (hφ : ∀ x, φ x ∈ Icc (0 : ℝ) 1)
    (he₀0 : ∀ i, 0 < e₀ i) (he₀1 : ∀ i, e₀ i ≤ 1)
    (he₁0 : ∀ i, 0 < e₁ i) (he₁1 : ∀ i, e₁ i ≤ 1)
    (he₂0 : ∀ i, 0 < e₂ i) (he₂1 : ∀ i, e₂ i ≤ 1)
    (hsw : StochasticWeights P r) (hv : 0 < v)
    (hL0 : 0 ≤ L) (hLall : LevelReadingLipschitzOn φ v L)
    (hbound : ∀ i, branchLip e₀ e₁ e₂ P v L i ≤ K)
    (hK0 : 0 ≤ K) (hK1 : K < 1) :
    ∃ z ∈ branchBox (ι := ι) v,
      (∀ i, 0 < z i) ∧
      BranchFixed φ e₀ e₁ e₂ P r v z ∧
      IsFixedPt (branchMap φ e₀ e₁ e₂ P r v) z ∧
      Tendsto (fun n : ℕ =>
          (branchMap φ e₀ e₁ e₂ P r v)^[n] (fun _ : ι => 1))
        atTop (𝓝 z) ∧
      (∀ n : ℕ, dist ((branchMap φ e₀ e₁ e₂ P r v)^[n] (fun _ : ι => 1)) z ≤
        dist (fun _ : ι => 1)
          (branchMap φ e₀ e₁ e₂ P r v (fun _ : ι => 1)) * K ^ n / (1 - K)) ∧
      (∀ n : ℕ, dist ((branchMap φ e₀ e₁ e₂ P r v)^[n] (fun _ : ι => 1)) z ≤
        dist ((branchMap φ e₀ e₁ e₂ P r v)^[n] (fun _ : ι => 1))
          ((branchMap φ e₀ e₁ e₂ P r v)^[n + 1] (fun _ : ι => 1)) / (1 - K)) ∧
      (∀ z' ∈ branchBox (ι := ι) v,
        BranchFixed φ e₀ e₁ e₂ P r v z' → z' = z) := by
  have hcont := weightedBranchContraction_of_branchLip hφ he₀0 he₀1 he₁0 he₁1
    he₂0 he₂1 hsw hv hL0 hLall hbound hK0 hK1
  obtain ⟨z, hz, hfix, hbf, htend, ha, hb, huniq⟩ :=
    branchMap_picard hcont (fun _ : ι => 1) (one_mem_branchBox v)
  have hpos : ∀ i, 0 < z i := mem_branchBox_pos hv hz
  refine ⟨z, hz, hpos, hbf, hfix, htend, ha, hb, ?_⟩
  intro z' hz' hbf'
  exact huniq z' hz' ((isFixedPt_branchMap_iff).2 hbf')

/-! ### Homogeneous affine solution formula -/

/-- Homogeneous successor weights: every room has the same total weight `s` on
successor rooms and hence the same terminal weight `1 - s`; this is exactly
what makes a constant room vector have a room-independent outside value. -/
def HomogeneousWeights {ι : Type*} [Fintype ι]
    (P : ι → ι → ℝ) (r : ι → ℝ) (s : ℝ) : Prop :=
  ∀ i, (∑ j, P i j) = s ∧ r i = 1 - s

/-- `StochasticWeights` with a common successor row sum gives homogeneous
weights. -/
theorem homogeneousWeights_of_stochasticWeights
    {ι : Type*} [Fintype ι] {P : ι → ι → ℝ} {r : ι → ℝ} {s : ℝ}
    (hsw : StochasticWeights P r) (hs : ∀ i, (∑ j, P i j) = s) :
    HomogeneousWeights P r s := by
  intro i
  refine ⟨hs i, ?_⟩
  have h := hsw.2.2 i
  rw [hs i] at h
  linarith

/-- The effective homogeneous affine slope
`a * (1 - s) / (1 - a * s)`. -/
noncomputable def homogeneousSlope (a s : ℝ) : ℝ :=
  a * (1 - s) / (1 - a * s)

/-- The explicit homogeneous affine room value
`1 + (a * (1 - s) / (1 - a * s)) * (v - 1)`. -/
noncomputable def homogeneousValue (a s v : ℝ) : ℝ :=
  1 + homogeneousSlope a s * (v - 1)

theorem homogeneousValue_eq (a s v : ℝ) :
    homogeneousValue a s v = 1 + (a * (1 - s) / (1 - a * s)) * (v - 1) := rfl

theorem homogeneousSlope_nonneg {a s : ℝ} (ha0 : 0 ≤ a)
    (hs1 : s ≤ 1) (hden : a * s < 1) :
    0 ≤ homogeneousSlope a s := by
  unfold homogeneousSlope
  apply div_nonneg
  · exact mul_nonneg ha0 (sub_nonneg.2 hs1)
  · linarith

theorem homogeneousSlope_le_one {a s : ℝ} (ha1 : a ≤ 1)
    (hden : a * s < 1) :
    homogeneousSlope a s ≤ 1 := by
  unfold homogeneousSlope
  rw [div_le_one (sub_pos.2 hden)]
  have h : a * (1 - s) = a - a * s := by ring
  rw [h]
  linarith

/-- The explicit homogeneous affine value lies between `1` and the edge value. -/
theorem homogeneousValue_mem_Icc {a s v : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hs1 : s ≤ 1) (hden : a * s < 1) :
    homogeneousValue a s v ∈ Icc (min 1 v) (max 1 v) := by
  have hβ0 := homogeneousSlope_nonneg ha0 hs1 hden
  have hβ1 := homogeneousSlope_le_one ha1 hden
  unfold homogeneousValue
  rcases le_total 1 v with hv1 | hv1
  · rw [min_eq_left hv1, max_eq_right hv1]
    constructor <;> nlinarith
  · rw [min_eq_right hv1, max_eq_left hv1]
    constructor <;> nlinarith

theorem homogeneousValue_pos {a s v : ℝ} (hv : 0 < v)
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hs1 : s ≤ 1)
    (hden : a * s < 1) :
    0 < homogeneousValue a s v :=
  (lt_min zero_lt_one hv).trans_le
    (homogeneousValue_mem_Icc ha0 ha1 hs1 hden).1

/-- **Homogeneous affine fixed-point formula.**  If the room map is uniformly
affine in the outside value with slope `a`, and every room has the same total
successor weight `s` (hence terminal weight `1 - s`), then the constant vector
with value `1 + (a * (1 - s) / (1 - a * s)) * (v - 1)` satisfies the weighted
branching room equations. -/
theorem homogeneousValue_branchFixed
    {ι : Type*} [Fintype ι] {φ : ℝ → ℝ} {e₀ e₁ e₂ : ι → ℝ}
    {P : ι → ι → ℝ} {r : ι → ℝ} {a s v : ℝ}
    (hAff : RoomMapAffine φ e₀ e₁ e₂ (fun _ => a))
    (hwt : HomogeneousWeights P r s)
    (hden : 1 - a * s ≠ 0) :
    BranchFixed φ e₀ e₁ e₂ P r v (fun _ : ι => homogeneousValue a s v) := by
  intro i
  have hout : outside P r v (fun _ : ι => homogeneousValue a s v) i =
      s * homogeneousValue a s v + (1 - s) * v := by
    unfold outside
    rw [← Finset.sum_mul, (hwt i).1, (hwt i).2]
  change selfRoomMap φ (e₀ i) (e₁ i) (e₂ i)
      (outside P r v (fun _ : ι => homogeneousValue a s v) i)
      (homogeneousValue a s v) = homogeneousValue a s v
  rw [hAff i, hout]
  unfold homogeneousValue homogeneousSlope
  field_simp [hden]
  ring

/-- The explicit homogeneous affine fixed point inside the branching box. -/
theorem homogeneousValue_mem_branchBox
    {ι : Type*} [Fintype ι] {a s v : ℝ}
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hs1 : s ≤ 1)
    (hden : a * s < 1) :
    (fun _ : ι => homogeneousValue a s v) ∈ branchBox (ι := ι) v := by
  rw [mem_branchBox]
  intro i
  exact homogeneousValue_mem_Icc ha0 ha1 hs1 hden

/-- Under a weighted branching contraction, any `BranchFixed` point in the box
is the explicit homogeneous affine value whenever the room map is uniformly
affine and the weights are homogeneous. -/
theorem eq_homogeneousValue_of_branchFixed
    {ι : Type*} [Fintype ι] {φ : ℝ → ℝ} {e₀ e₁ e₂ : ι → ℝ}
    {P : ι → ι → ℝ} {r : ι → ℝ} {a s v K : ℝ}
    (hcont : WeightedBranchContraction φ e₀ e₁ e₂ P r v K)
    (hAff : RoomMapAffine φ e₀ e₁ e₂ (fun _ => a))
    (hwt : HomogeneousWeights P r s)
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hs1 : s ≤ 1)
    (hden : a * s < 1)
    {w : ι → ℝ} (hw : w ∈ branchBox (ι := ι) v)
    (hfix : BranchFixed φ e₀ e₁ e₂ P r v w) :
    w = fun _ : ι => homogeneousValue a s v := by
  have hne : 1 - a * s ≠ 0 := by linarith
  have hhomfix : BranchFixed φ e₀ e₁ e₂ P r v
      (fun _ : ι => homogeneousValue a s v) :=
    homogeneousValue_branchFixed (v := v) hAff hwt hne
  have hhommem : (fun _ : ι => homogeneousValue a s v) ∈ branchBox (ι := ι) v :=
    homogeneousValue_mem_branchBox ha0 ha1 hs1 hden
  exact branchMap_fixedPoint_unique hcont hw hhommem
    ((isFixedPt_branchMap_iff).2 hfix)
    ((isFixedPt_branchMap_iff).2 hhomfix)

/-- Uniform affine room map from a constant leaving discount `δ` and equal
staying discounts `e₁ = e₂ = e` in every room. -/
theorem roomMapAffine_of_constant_equalDiscounts
    {ι : Type*} {φ : ℝ → ℝ} {δ e : ℝ} {e₀ e₁ e₂ : ι → ℝ}
    (h0 : ∀ i, e₀ i = δ) (h1 : ∀ i, e₁ i = e) (h2 : ∀ i, e₂ i = e) :
    RoomMapAffine φ e₀ e₁ e₂ (fun _ : ι => δ / (2 - e)) := by
  have h12 : ∀ i, e₁ i = e₂ i := fun i => by rw [h1 i, h2 i]
  have h := roomMapAffine_of_staying_eq φ e₀ e₁ e₂ h12
  intro i outside own
  have hi := h i outside own
  simpa [h0 i, h1 i] using hi

/-- Uniform affine room map from a constant reading weight `q` and constant
discounts. -/
theorem roomMapAffine_of_constantWeight_constantDiscounts
    {ι : Type*} (q δ e₁ e₂ : ℝ) {f₀ f₁ f₂ : ι → ℝ}
    (h0 : ∀ i, f₀ i = δ) (h1 : ∀ i, f₁ i = e₁) (h2 : ∀ i, f₂ i = e₂) :
    RoomMapAffine (fun _ => q) f₀ f₁ f₂
      (fun _ : ι => δ / (2 - mixedDiscount q e₁ e₂)) := by
  have h := roomMapAffine_of_constantWeight q f₀ f₁ f₂
  intro i outside own
  have hi := h i outside own
  simpa [h0 i, h1 i, h2 i] using hi

/-- Equal-discount simplification of the effective homogeneous slope. -/
theorem homogeneousSlope_eq_equalDiscounts {δ e s : ℝ} (h2 : 2 - e ≠ 0) :
    homogeneousSlope (δ / (2 - e)) s =
      δ * (1 - s) / (2 - e - δ * s) := by
  unfold homogeneousSlope
  by_cases hden' : 2 - e - δ * s = 0
  · have hden : 1 - δ / (2 - e) * s = 0 := by
      field_simp [h2]
      linarith
    rw [hden, hden']
    simp
  · have hden : 1 - δ / (2 - e) * s ≠ 0 := by
      intro h
      apply hden'
      field_simp [h2] at h
      linarith
    field_simp [h2, hden, hden']

/-- **Homogeneous affine formula for constant discounts.**  With constant
leaving discount `δ`, equal constant staying discounts `e₁ = e₂ = e`, and
common successor row sum `s`, the constant value
`1 + (δ * (1 - s) / (2 - e - δ * s)) * (v - 1)`
is a `BranchFixed` point of the weighted branching system. -/
theorem homogeneousValue_branchFixed_of_equalDiscounts
    {ι : Type*} [Fintype ι] {φ : ℝ → ℝ} {e₀ e₁ e₂ : ι → ℝ}
    {P : ι → ι → ℝ} {r : ι → ℝ} {δ e s v : ℝ}
    (h0 : ∀ i, e₀ i = δ) (h1 : ∀ i, e₁ i = e) (h2 : ∀ i, e₂ i = e)
    (hwt : HomogeneousWeights P r s)
    (h2e : 2 - e ≠ 0) (hden : 2 - e - δ * s ≠ 0) :
    BranchFixed φ e₀ e₁ e₂ P r v
      (fun _ : ι => 1 + (δ * (1 - s) / (2 - e - δ * s)) * (v - 1)) := by
  have hAff := roomMapAffine_of_constant_equalDiscounts (φ := φ) h0 h1 h2
  have hdene : 1 - (δ / (2 - e)) * s ≠ 0 := by
    intro h
    apply hden
    field_simp [h2e] at h
    linarith
  have hfix : BranchFixed φ e₀ e₁ e₂ P r v
      (fun _ : ι => homogeneousValue (δ / (2 - e)) s v) :=
    homogeneousValue_branchFixed (v := v) hAff hwt hdene
  have hslope := homogeneousSlope_eq_equalDiscounts (δ := δ) (e := e) (s := s) h2e
  simpa [homogeneousValue, hslope] using hfix

end SafeAgents.OpenHier.WeightedBranchingBanach
