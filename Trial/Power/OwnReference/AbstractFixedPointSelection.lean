import Mathlib

/-!
# Continuous selections of unique fixed points

For a jointly continuous family on a compact Hausdorff fibre, uniqueness of the
fixed point in every parameter fibre gives a continuous selection.  The proof is
a closed-graph argument: compactness of the fibre makes the first projection a
closed map.  The graph then inherits connectedness and path-connectedness from
the parameter space, and its first projection is surjective.
-/

namespace SafeAgents.AbstractParameterHomotopy

open Set Filter
open scoped Topology

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- A function with closed graph into a compact space is continuous. -/
theorem continuous_of_isClosed_graphOn [CompactSpace Y] {f : X → Y}
    (hf : IsClosed (univ.graphOn f)) : Continuous f := by
  rw [continuous_iff_isClosed]
  intro s hs
  have hinter : univ.graphOn f ∩ (univ ×ˢ s) = (f ⁻¹' s).graphOn f := by
    ext p
    simp only [mem_inter_iff, mem_graphOn, mem_univ, true_and, mem_prod, mem_preimage]
    aesop
  rw [← Set.image_fst_graphOn f (f ⁻¹' s), ← hinter]
  exact isClosedMap_fst_of_compactSpace _ (hf.inter (isClosed_univ.prod hs))

/-- The graph of the fixed-point relation of a parameterized family. -/
def fixedPointGraph (F : X → Y → Y) : Set (X × Y) :=
  {p | F p.1 p.2 = p.2}

/-- The fixed-point relation of a jointly continuous family is closed when the
fibre is Hausdorff. -/
theorem isClosed_fixedPointGraph [T2Space Y] {F : X → Y → Y}
    (hF : Continuous (fun p : X × Y => F p.1 p.2)) :
    IsClosed (fixedPointGraph F) := by
  simpa [fixedPointGraph, diagonal] using
    (continuous_iff_isClosed.mp (hF.prodMk continuous_snd) (diagonal Y) isClosed_diagonal)

/-- The choice of the unique fixed point in each fibre. -/
noncomputable def uniqueFixedPointSelection (F : X → Y → Y)
    (h : ∀ x, ∃! y, F x y = y) (x : X) : Y :=
  Classical.choose (h x)

omit [TopologicalSpace X] [TopologicalSpace Y] in
/-- The selected point is fixed. -/
theorem uniqueFixedPointSelection_isFixed {F : X → Y → Y}
    (h : ∀ x, ∃! y, F x y = y) (x : X) :
    F x (uniqueFixedPointSelection F h x) = uniqueFixedPointSelection F h x := by
  exact (Classical.choose_spec (h x)).1

omit [TopologicalSpace X] [TopologicalSpace Y] in
/-- Every fixed point equals the selected point. -/
theorem eq_uniqueFixedPointSelection_of_isFixed {F : X → Y → Y}
    (h : ∀ x, ∃! y, F x y = y) {x : X} {y : Y} (hy : F x y = y) :
    y = uniqueFixedPointSelection F h x := by
  exact (Classical.choose_spec (h x)).2 y hy

omit [TopologicalSpace X] [TopologicalSpace Y] in
/-- Under fibre-wise existence and uniqueness, the fixed-point relation is
exactly the graph of the selection. -/
theorem fixedPointGraph_eq_graphOn_uniqueFixedPointSelection {F : X → Y → Y}
    (h : ∀ x, ∃! y, F x y = y) :
    fixedPointGraph F = univ.graphOn (uniqueFixedPointSelection F h) := by
  ext p
  simp only [fixedPointGraph, Set.mem_ofPred_eq, mem_graphOn, mem_univ, true_and]
  constructor
  · intro hp
    exact (eq_uniqueFixedPointSelection_of_isFixed h hp).symm
  · intro hp
    rw [← hp]
    exact uniqueFixedPointSelection_isFixed h p.1

/-- The unique fixed-point selection is continuous.  No metric, contractivity,
or local uniqueness hypothesis is needed. -/
theorem continuous_uniqueFixedPointSelection [CompactSpace Y] [T2Space Y]
    {F : X → Y → Y} (hF : Continuous (fun p : X × Y => F p.1 p.2))
    (h : ∀ x, ∃! y, F x y = y) :
    Continuous (uniqueFixedPointSelection F h) := by
  apply continuous_of_isClosed_graphOn
  rw [← fixedPointGraph_eq_graphOn_uniqueFixedPointSelection h]
  exact isClosed_fixedPointGraph hF

omit [TopologicalSpace X] [TopologicalSpace Y] in
/-- The selected point belongs to the fixed-point graph. -/
theorem self_mem_fixedPointGraph {F : X → Y → Y}
    (h : ∀ x, ∃! y, F x y = y) (x : X) :
    (x, uniqueFixedPointSelection F h x) ∈ fixedPointGraph F := by
  exact uniqueFixedPointSelection_isFixed h x

omit [TopologicalSpace X] [TopologicalSpace Y] in
/-- Fibre-wise existence makes the first projection of the fixed-point graph
surjective. -/
theorem fst_fixedPointGraph {F : X → Y → Y} (h : ∀ x, ∃! y, F x y = y) :
    Prod.fst '' fixedPointGraph F = univ := by
  rw [fixedPointGraph_eq_graphOn_uniqueFixedPointSelection h, Set.image_fst_graphOn]

/-- The unique-fixed-point graph is connected when the parameter space is
connected. -/
theorem isConnected_fixedPointGraph [CompactSpace Y] [T2Space Y] [ConnectedSpace X]
    {F : X → Y → Y} (hF : Continuous (fun p : X × Y => F p.1 p.2))
    (h : ∀ x, ∃! y, F x y = y) :
    IsConnected (fixedPointGraph F) := by
  rw [fixedPointGraph_eq_graphOn_uniqueFixedPointSelection h, Set.graphOn_univ_eq_range]
  exact isConnected_range
    (continuous_id.prodMk (continuous_uniqueFixedPointSelection hF h))

/-- The unique-fixed-point graph is path-connected when the parameter space is
path-connected. -/
theorem isPathConnected_fixedPointGraph [CompactSpace Y] [T2Space Y]
    [PathConnectedSpace X] {F : X → Y → Y}
    (hF : Continuous (fun p : X × Y => F p.1 p.2))
    (h : ∀ x, ∃! y, F x y = y) :
    IsPathConnected (fixedPointGraph F) := by
  rw [fixedPointGraph_eq_graphOn_uniqueFixedPointSelection h, Set.graphOn_univ_eq_range]
  exact isPathConnected_range
    (continuous_id.prodMk (continuous_uniqueFixedPointSelection hF h))

/-- The connected component through a selected point is the whole graph. -/
theorem connectedComponentIn_fixedPointGraph [CompactSpace Y] [T2Space Y]
    [ConnectedSpace X] {F : X → Y → Y}
    (hF : Continuous (fun p : X × Y => F p.1 p.2))
    (h : ∀ x, ∃! y, F x y = y) (x : X) :
    connectedComponentIn (fixedPointGraph F)
      (x, uniqueFixedPointSelection F h x) = fixedPointGraph F := by
  exact (isConnected_fixedPointGraph hF h).2.connectedComponentIn
    (self_mem_fixedPointGraph h x)

/-- The connected component through a selected point projects onto every
parameter. -/
theorem fst_connectedComponentIn_fixedPointGraph [CompactSpace Y] [T2Space Y]
    [ConnectedSpace X] {F : X → Y → Y}
    (hF : Continuous (fun p : X × Y => F p.1 p.2))
    (h : ∀ x, ∃! y, F x y = y) (x : X) :
    Prod.fst '' connectedComponentIn (fixedPointGraph F)
      (x, uniqueFixedPointSelection F h x) = univ := by
  rw [connectedComponentIn_fixedPointGraph hF h x, fst_fixedPointGraph h]

/-- The path component through a selected point is the whole graph. -/
theorem pathComponentIn_fixedPointGraph [CompactSpace Y] [T2Space Y]
    [PathConnectedSpace X] {F : X → Y → Y}
    (hF : Continuous (fun p : X × Y => F p.1 p.2))
    (h : ∀ x, ∃! y, F x y = y) (x : X) :
    pathComponentIn (fixedPointGraph F)
      (x, uniqueFixedPointSelection F h x) = fixedPointGraph F := by
  apply pathComponentIn_subset.antisymm
  exact (isPathConnected_fixedPointGraph hF h).subset_pathComponentIn
    (self_mem_fixedPointGraph h x) Subset.rfl

/-- The path component through a selected point projects onto every parameter. -/
theorem fst_pathComponentIn_fixedPointGraph [CompactSpace Y] [T2Space Y]
    [PathConnectedSpace X] {F : X → Y → Y}
    (hF : Continuous (fun p : X × Y => F p.1 p.2))
    (h : ∀ x, ∃! y, F x y = y) (x : X) :
    Prod.fst '' pathComponentIn (fixedPointGraph F)
      (x, uniqueFixedPointSelection F h x) = univ := by
  rw [pathComponentIn_fixedPointGraph hF h x, fst_fixedPointGraph h]

/-- Packaged form of the continuous unique-fixed-point selection theorem. -/
theorem exists_continuous_fixedPointSelection [CompactSpace Y] [T2Space Y]
    {F : X → Y → Y} (hF : Continuous (fun p : X × Y => F p.1 p.2))
    (h : ∀ x, ∃! y, F x y = y) :
    ∃ f : X → Y, Continuous f ∧ (∀ x, F x (f x) = f x) ∧
      ∀ x y, F x y = y → y = f x := by
  refine ⟨uniqueFixedPointSelection F h, continuous_uniqueFixedPointSelection hF h,
    uniqueFixedPointSelection_isFixed h, ?_⟩
  intro x y hy
  exact eq_uniqueFixedPointSelection_of_isFixed h hy

/-- Relative-domain form of the selection theorem.  Here the parameter space is
the subtype `s`, which is particularly useful for domains such as `Ici 0`. -/
theorem exists_continuous_fixedPointSelectionOn [CompactSpace Y] [T2Space Y]
    {s : Set X} {F : X → Y → Y}
    (hF : ContinuousOn (fun p : X × Y => F p.1 p.2) (s ×ˢ univ))
    (h : ∀ x : s, ∃! y, F x.1 y = y) :
    ∃ f : s → Y, Continuous f ∧ (∀ x, F x.1 (f x) = f x) ∧
      ∀ x y, F x.1 y = y → y = f x := by
  let F' : s → Y → Y := fun x => F x.1
  have hmap : Continuous (fun p : s × Y => ((p.1 : X), p.2)) :=
    (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
  have hF' : Continuous (fun p : s × Y => F' p.1 p.2) := by
    simpa only [F', Function.comp_def] using
      hF.comp_continuous hmap (fun p => ⟨p.1.property, mem_univ p.2⟩)
  have h' : ∀ x : s, ∃! y, F' x y = y := h
  simpa only [F'] using exists_continuous_fixedPointSelection hF' h'

end SafeAgents.AbstractParameterHomotopy

/-!
## Sharpness when fibre-wise uniqueness fails

The following jointly continuous self-map of the unit interval has fixed point
`0` for every negative parameter, fixed point `1` for every positive parameter,
and every point fixed at parameter zero.  Its fixed-point graph is closed and
projects onto `ℝ`, but no fixed-point selection is continuous at zero.
-/

namespace SafeAgents.AbstractParameterHomotopy.Counterexample

open Set Filter
open scoped Topology

/-- The compact Hausdorff fibre used in the counterexample. -/
abbrev SelectionFibre := Set.Icc (0 : ℝ) 1

/-- A nonnegative coefficient, strictly positive away from parameter zero. -/
noncomputable def jumpA (x : ℝ) : ℝ := x ^ 2 / (1 + x ^ 2)

/-- An odd coefficient agreeing with `jumpA` on the right and with `-jumpA` on
the left. -/
noncomputable def jumpB (x : ℝ) : ℝ := x * |x| / (1 + x ^ 2)

/-- The underlying real value of the counterexample map. -/
noncomputable def jumpValue (x y : ℝ) : ℝ :=
  y + jumpA x * (1 / 2 - y) + jumpB x * (1 / 2 - y + y ^ 2)

lemma jumpA_nonneg (x : ℝ) : 0 ≤ jumpA x := by
  unfold jumpA
  positivity

lemma jumpA_le_one (x : ℝ) : jumpA x ≤ 1 := by
  unfold jumpA
  rw [div_le_one (by positivity : (0 : ℝ) < 1 + x ^ 2)]
  nlinarith [sq_nonneg x]

lemma jumpA_pos {x : ℝ} (hx : x ≠ 0) : 0 < jumpA x := by
  unfold jumpA
  exact div_pos (sq_pos_of_ne_zero hx) (by positivity)

lemma jumpB_eq_jumpA_of_nonneg {x : ℝ} (hx : 0 ≤ x) : jumpB x = jumpA x := by
  unfold jumpB jumpA
  rw [abs_of_nonneg hx]
  ring

lemma jumpB_eq_neg_jumpA_of_nonpos {x : ℝ} (hx : x ≤ 0) : jumpB x = -jumpA x := by
  unfold jumpB jumpA
  rw [abs_of_nonpos hx]
  ring

/-- On the right, the map is `y + jumpA x * (1-y)^2`. -/
lemma jumpValue_eq_of_nonneg {x : ℝ} (hx : 0 ≤ x) (y : ℝ) :
    jumpValue x y = y + jumpA x * (1 - y) ^ 2 := by
  unfold jumpValue
  rw [jumpB_eq_jumpA_of_nonneg hx]
  ring

/-- On the left, the map is `y - jumpA x * y^2`. -/
lemma jumpValue_eq_of_nonpos {x : ℝ} (hx : x ≤ 0) (y : ℝ) :
    jumpValue x y = y - jumpA x * y ^ 2 := by
  unfold jumpValue
  rw [jumpB_eq_neg_jumpA_of_nonpos hx]
  ring

/-- The underlying value preserves the closed unit interval. -/
lemma jumpValue_mem_Icc {x y : ℝ} (hy : y ∈ Icc 0 1) :
    jumpValue x y ∈ Icc 0 1 := by
  rcases hy with ⟨hy0, hy1⟩
  rcases le_total 0 x with hx | hx
  · rw [jumpValue_eq_of_nonneg hx]
    constructor
    · exact add_nonneg hy0 (mul_nonneg (jumpA_nonneg x) (sq_nonneg _))
    · have hprod : jumpA x * (1 - y) ^ 2 ≤ (1 - y) ^ 2 := by
        simpa using mul_le_mul_of_nonneg_right (jumpA_le_one x) (sq_nonneg (1 - y))
      nlinarith [mul_nonneg hy0 (sub_nonneg.mpr hy1)]
  · rw [jumpValue_eq_of_nonpos hx]
    have ha_y : jumpA x * y ≤ 1 := by
      calc
        jumpA x * y ≤ 1 * 1 := mul_le_mul (jumpA_le_one x) hy1 hy0 zero_le_one
        _ = 1 := one_mul 1
    have hterm : jumpA x * y ^ 2 ≤ y := by
      have h := mul_le_mul_of_nonneg_right ha_y hy0
      simpa [pow_two, mul_assoc] using h
    constructor
    · linarith
    · have hnonneg : 0 ≤ jumpA x * y ^ 2 :=
        mul_nonneg (jumpA_nonneg x) (sq_nonneg y)
      linarith

/-- The jointly continuous counterexample family on the unit interval. -/
noncomputable def jumpMap (x : ℝ) (y : SelectionFibre) : SelectionFibre :=
  ⟨jumpValue x y, jumpValue_mem_Icc y.property⟩

/-- The bottom endpoint as a point of the fibre. -/
def jumpZero : SelectionFibre := ⟨0, by norm_num⟩

/-- The top endpoint as a point of the fibre. -/
def jumpOne : SelectionFibre := ⟨1, by norm_num⟩

@[simp] lemma jumpMap_apply_val (x : ℝ) (y : SelectionFibre) :
    (jumpMap x y : ℝ) = jumpValue x y := rfl

@[simp] lemma jumpA_zero : jumpA 0 = 0 := by norm_num [jumpA]

@[simp] lemma jumpB_zero : jumpB 0 = 0 := by norm_num [jumpB]

@[simp] lemma jumpValue_zero (y : ℝ) : jumpValue 0 y = y := by simp [jumpValue]

@[simp] lemma jumpMap_zero (y : SelectionFibre) : jumpMap 0 y = y := by
  apply Subtype.ext
  simp

lemma continuous_jumpA : Continuous jumpA := by
  unfold jumpA
  exact (continuous_id.pow 2).div (continuous_const.add (continuous_id.pow 2))
    (fun x => ne_of_gt (by positivity : (0 : ℝ) < 1 + x ^ 2))

lemma continuous_jumpB : Continuous jumpB := by
  unfold jumpB
  exact (continuous_id.mul continuous_abs).div
    (continuous_const.add (continuous_id.pow 2))
    (fun x => ne_of_gt (by positivity : (0 : ℝ) < 1 + x ^ 2))

lemma continuous_jumpValue_pair :
    Continuous (fun p : ℝ × SelectionFibre => jumpValue p.1 p.2) := by
  have hy : Continuous (fun p : ℝ × SelectionFibre => (p.2 : ℝ)) :=
    continuous_subtype_val.comp continuous_snd
  have ha : Continuous (fun p : ℝ × SelectionFibre => jumpA p.1) :=
    continuous_jumpA.comp continuous_fst
  have hb : Continuous (fun p : ℝ × SelectionFibre => jumpB p.1) :=
    continuous_jumpB.comp continuous_fst
  unfold jumpValue
  exact (hy.add (ha.mul (continuous_const.sub hy))).add
    (hb.mul ((continuous_const.sub hy).add (hy.pow 2)))

/-- Joint continuity in the parameter and the fibre point. -/
lemma continuous_jumpMap_pair :
    Continuous (fun p : ℝ × SelectionFibre => jumpMap p.1 p.2) := by
  unfold jumpMap
  exact Continuous.subtype_mk continuous_jumpValue_pair
    (fun p => jumpValue_mem_Icc p.2.property)

/-- The bottom endpoint is the unique fixed point at a negative parameter. -/
lemma jumpMap_fixed_zero_of_neg {x : ℝ} (hx : x < 0) :
    jumpMap x jumpZero = jumpZero := by
  apply Subtype.ext
  rw [jumpMap_apply_val, jumpValue_eq_of_nonpos hx.le]
  simp [jumpZero]

/-- The top endpoint is the unique fixed point at a positive parameter. -/
lemma jumpMap_fixed_one_of_pos {x : ℝ} (hx : 0 < x) :
    jumpMap x jumpOne = jumpOne := by
  apply Subtype.ext
  rw [jumpMap_apply_val, jumpValue_eq_of_nonneg hx.le]
  simp [jumpOne]

/-- A fixed point at a negative parameter must have value zero. -/
lemma eq_zero_of_jumpMap_fixed_of_neg {x : ℝ} (hx : x < 0) {y : SelectionFibre}
    (h : jumpMap x y = y) : (y : ℝ) = 0 := by
  have hval := congrArg Subtype.val h
  rw [jumpMap_apply_val, jumpValue_eq_of_nonpos hx.le] at hval
  have ha : 0 < jumpA x := jumpA_pos hx.ne
  have hprod : jumpA x * (y : ℝ) ^ 2 = 0 := by linarith
  rcases mul_eq_zero.mp hprod with ha0 | hy0
  · exact (ha.ne' ha0).elim
  · exact sq_eq_zero_iff.mp hy0

/-- A fixed point at a positive parameter must have value one. -/
lemma eq_one_of_jumpMap_fixed_of_pos {x : ℝ} (hx : 0 < x) {y : SelectionFibre}
    (h : jumpMap x y = y) : (y : ℝ) = 1 := by
  have hval := congrArg Subtype.val h
  rw [jumpMap_apply_val, jumpValue_eq_of_nonneg hx.le] at hval
  have ha : 0 < jumpA x := jumpA_pos hx.ne'
  have hprod : jumpA x * (1 - (y : ℝ)) ^ 2 = 0 := by linarith
  rcases mul_eq_zero.mp hprod with ha0 | hy0
  · exact (ha.ne' ha0).elim
  · have hs : 1 - (y : ℝ) = 0 := sq_eq_zero_iff.mp hy0
    linarith

/-- The fixed-point graph is closed, by joint continuity and Hausdorffness of
the fibre. -/
theorem isClosed_fixedPointGraph_jumpMap :
    IsClosed (fixedPointGraph jumpMap) :=
  isClosed_fixedPointGraph continuous_jumpMap_pair

/-- Every parameter has a fixed point, so the first projection is surjective. -/
theorem fst_fixedPointGraph_jumpMap :
    Prod.fst '' fixedPointGraph jumpMap = univ := by
  apply eq_univ_of_forall
  intro x
  by_cases hx : x = 0
  · subst x
    exact ⟨(0, jumpZero), jumpMap_zero jumpZero, rfl⟩
  · rcases lt_or_gt_of_ne hx with hneg | hpos
    · exact ⟨(x, jumpZero), jumpMap_fixed_zero_of_neg hneg, rfl⟩
    · exact ⟨(x, jumpOne), jumpMap_fixed_one_of_pos hpos, rfl⟩

/-- Fibre-wise uniqueness already fails at parameter zero. -/
theorem not_unique_fixedPoint_jumpMap_zero :
    ¬ ∃! y, jumpMap 0 y = y := by
  rintro ⟨y, -, hu⟩
  have h0 : jumpZero = y := hu jumpZero (jumpMap_zero jumpZero)
  have h1 : jumpOne = y := hu jumpOne (jumpMap_zero jumpOne)
  have heq : jumpZero = jumpOne := h0.trans h1.symm
  have hval := congrArg Subtype.val heq
  norm_num [jumpZero, jumpOne] at hval

/-- There is no continuous fixed-point selection.  Any selection is forced to
be zero on the left and one on the right, contradicting continuity at zero. -/
theorem not_exists_continuous_jumpMap_selection :
    ¬ ∃ f : ℝ → SelectionFibre, Continuous f ∧ ∀ x, jumpMap x (f x) = f x := by
  rintro ⟨f, hf, hfix⟩
  have hcont : Continuous (fun x => (f x : ℝ)) := hf.subtype_val
  have hleft : Tendsto (fun x => (f x : ℝ)) (𝓝[<] 0) (𝓝 (f 0 : ℝ)) :=
    (hcont.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  have hleft_event : (fun x => (f x : ℝ)) =ᶠ[𝓝[<] 0] (fun _ => 0) := by
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact eq_zero_of_jumpMap_fixed_of_neg hx (hfix x)
  have hleft0 : Tendsto (fun x => (f x : ℝ)) (𝓝[<] 0) (𝓝 0) :=
    (tendsto_congr' hleft_event).mpr tendsto_const_nhds
  have hzero : (f 0 : ℝ) = 0 := tendsto_nhds_unique hleft hleft0
  have hright : Tendsto (fun x => (f x : ℝ)) (𝓝[>] 0) (𝓝 (f 0 : ℝ)) :=
    (hcont.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  have hright_event : (fun x => (f x : ℝ)) =ᶠ[𝓝[>] 0] (fun _ => 1) := by
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact eq_one_of_jumpMap_fixed_of_pos hx (hfix x)
  have hright1 : Tendsto (fun x => (f x : ℝ)) (𝓝[>] 0) (𝓝 1) :=
    (tendsto_congr' hright_event).mpr tendsto_const_nhds
  have hone : (f 0 : ℝ) = 1 := tendsto_nhds_unique hright hright1
  linarith

end SafeAgents.AbstractParameterHomotopy.Counterexample
