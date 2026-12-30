import Trial.Power.OwnReference.ParGeneralOwnProjection

/-!
# Connected branches and selection obstructions for general own-reference graphs

Fibre-wise uniqueness turns the continuous selected reference into a connected
branch of the original planar graph.  The explicit jump family shows that this
conclusion cannot in general be extended through a multiple zero-scale fibre.
-/

namespace SafeAgents.Constrained.ParGeneralOwnSelection

open Set Filter Topology
open scoped Topology
open SafeAgents.Constrained
open SafeAgents.Constrained.ParGeneralOwnHomotopy
open SafeAgents.Constrained.ParGeneralOwnProjection

variable {A : Type}

/-- The planar branch determined by the unique own reference in each nonnegative
scale fibre. -/
noncomputable def parOwnUniqueBranch (P : Par) (c : ChoicePoint A)
    (h : ∀ t : Set.Ici (0 : ℝ), ∃! r, own (parScale P t.1) c r)
    (t : Set.Ici (0 : ℝ)) : ℝ × ℝ :=
  (t.1, parOwnUniqueSelection P c h t)

/-- The unique-reference branch is continuous in the scale. -/
theorem continuous_parOwnUniqueBranch {P : Par} (hP : P.Ok)
    {c : ChoicePoint A} (hc : c.Ok)
    (h : ∀ t : Set.Ici (0 : ℝ), ∃! r, own (parScale P t.1) c r) :
    Continuous (parOwnUniqueBranch P c h) := by
  unfold parOwnUniqueBranch
  exact continuous_subtype_val.prodMk (continuous_parOwnUniqueSelection hP hc h)

/-- Under fibre-wise uniqueness, the selected branch is exactly the complete
nonnegative-scale own-reference graph. -/
theorem range_parOwnUniqueBranch (P : Par) (c : ChoicePoint A)
    (h : ∀ t : Set.Ici (0 : ℝ), ∃! r, own (parScale P t.1) c r) :
    Set.range (parOwnUniqueBranch P c h) = parOwnGraph P c := by
  ext p
  constructor
  · rintro ⟨t, rfl⟩
    change 0 ≤ t.1 ∧ own (parScale P t.1) c (parOwnUniqueSelection P c h t)
    exact ⟨t.2, parOwnUniqueSelection_isOwn P c h t⟩
  · intro hp
    have hEq := eq_parOwnUniqueSelection_of_isOwn P c h
      (t := ⟨p.1, hp.1⟩) (r := p.2) hp.2
    exact ⟨⟨p.1, hp.1⟩, Prod.ext rfl hEq.symm⟩

/-- Fibre-wise uniqueness makes the complete own-reference graph connected. -/
theorem isConnected_parOwnGraph_of_unique {P : Par} (hP : P.Ok)
    {c : ChoicePoint A} (hc : c.Ok)
    (h : ∀ t : Set.Ici (0 : ℝ), ∃! r, own (parScale P t.1) c r) :
    IsConnected (parOwnGraph P c) := by
  have : ConnectedSpace (Set.Ici (0 : ℝ)) :=
    isConnected_iff_connectedSpace.mp isConnected_Ici
  rw [← range_parOwnUniqueBranch P c h]
  exact isConnected_range (continuous_parOwnUniqueBranch hP hc h)

/-- Fibre-wise uniqueness makes the complete own-reference graph path-connected. -/
theorem isPathConnected_parOwnGraph_of_unique {P : Par} (hP : P.Ok)
    {c : ChoicePoint A} (hc : c.Ok)
    (h : ∀ t : Set.Ici (0 : ℝ), ∃! r, own (parScale P t.1) c r) :
    IsPathConnected (parOwnGraph P c) := by
  have : PathConnectedSpace (Set.Ici (0 : ℝ)) :=
    isPathConnected_iff_pathConnectedSpace.mp
      ((convex_Ici (0 : ℝ)).isPathConnected ⟨0, by simp⟩)
  rw [← range_parOwnUniqueBranch P c h]
  exact isPathConnected_range (continuous_parOwnUniqueBranch hP hc h)

/-- Under fibre-wise uniqueness there is only one connected component, namely
the complete graph. -/
theorem connectedComponentIn_parOwnGraph_of_unique {P : Par} (hP : P.Ok)
    {c : ChoicePoint A} (hc : c.Ok)
    (h : ∀ t : Set.Ici (0 : ℝ), ∃! r, own (parScale P t.1) c r)
    {p : ℝ × ℝ} (hp : p ∈ parOwnGraph P c) :
    connectedComponentIn (parOwnGraph P c) p = parOwnGraph P c :=
  (isConnected_parOwnGraph_of_unique hP hc h).2.connectedComponentIn hp

/-- Under fibre-wise uniqueness, the component through any graph point projects
onto every nonnegative scale. -/
theorem fst_connectedComponentIn_parOwnGraph_of_unique {P : Par} (hP : P.Ok)
    {c : ChoicePoint A} (hc : c.Ok)
    (h : ∀ t : Set.Ici (0 : ℝ), ∃! r, own (parScale P t.1) c r)
    {p : ℝ × ℝ} (hp : p ∈ parOwnGraph P c) :
    Prod.fst '' connectedComponentIn (parOwnGraph P c) p = Set.Ici 0 := by
  rw [connectedComponentIn_parOwnGraph_of_unique hP hc h hp, fst_parOwnGraph hP hc]

/-- Under fibre-wise uniqueness there is only one path component, namely the
complete graph. -/
theorem pathComponentIn_parOwnGraph_of_unique {P : Par} (hP : P.Ok)
    {c : ChoicePoint A} (hc : c.Ok)
    (h : ∀ t : Set.Ici (0 : ℝ), ∃! r, own (parScale P t.1) c r)
    {p : ℝ × ℝ} (hp : p ∈ parOwnGraph P c) :
    pathComponentIn (parOwnGraph P c) p = parOwnGraph P c := by
  apply pathComponentIn_subset.antisymm
  exact (isPathConnected_parOwnGraph_of_unique hP hc h).subset_pathComponentIn hp Subset.rfl

/-- Under fibre-wise uniqueness, the path component through any graph point
projects onto every nonnegative scale. -/
theorem fst_pathComponentIn_parOwnGraph_of_unique {P : Par} (hP : P.Ok)
    {c : ChoicePoint A} (hc : c.Ok)
    (h : ∀ t : Set.Ici (0 : ℝ), ∃! r, own (parScale P t.1) c r)
    {p : ℝ × ℝ} (hp : p ∈ parOwnGraph P c) :
    Prod.fst '' pathComponentIn (parOwnGraph P c) p = Set.Ici 0 := by
  rw [pathComponentIn_parOwnGraph_of_unique hP hc h hp, fst_parOwnGraph hP hc]

/-- The isolated zero-scale point in the jump example is its least own reference. -/
theorem jump_zero_ownLeast : ownLeast (jumpFamily 0) jumpPoint (-8) := by
  refine ⟨jump_zero_own, ?_⟩
  intro r hr
  exact (jump_own_bounds (t := 0) le_rfl hr).1

/-- The least zero-scale branch of the explicit jump family admits no continuous
own-reference selection on the nonnegative scale half-line.  Indeed, the graph
of such a selection would be connected and contained in the component through
`(0, -8)`, but that component is a singleton while every nonnegative scale has
an own reference. -/
theorem not_exists_continuous_jumpSelection_through_zero :
    ¬ ∃ f : Set.Ici (0 : ℝ) → ℝ, Continuous f ∧
      (∀ t, own (jumpFamily t.1) jumpPoint (f t)) ∧
      f ⟨0, by simp⟩ = -8 := by
  rintro ⟨f, hf, hfix, hfzero⟩
  let g : Set.Ici (0 : ℝ) → ℝ × ℝ := fun t => (t.1, f t)
  have hg : Continuous g := continuous_subtype_val.prodMk hf
  have hgsub : Set.range g ⊆ jumpGraph := by
    rintro p ⟨t, rfl⟩
    exact ⟨t.2, hfix t⟩
  have hpzero : (0, -8) ∈ Set.range g := by
    refine ⟨⟨0, by simp⟩, ?_⟩
    apply Prod.ext
    · rfl
    · exact hfzero
  have : ConnectedSpace (Set.Ici (0 : ℝ)) :=
    isConnected_iff_connectedSpace.mp isConnected_Ici
  have hsubcomp : Set.range g ⊆ connectedComponentIn jumpGraph (0, -8) :=
    (isConnected_range hg).isPreconnected.subset_connectedComponentIn hpzero hgsub
  let t₁ : Set.Ici (0 : ℝ) := ⟨1, by norm_num⟩
  have hone : g t₁ ∈ Set.range g := ⟨t₁, rfl⟩
  have hmem := hsubcomp hone
  rw [connectedComponentIn_jumpGraph, Set.mem_singleton_iff] at hmem
  have hfirst := congrArg Prod.fst hmem
  norm_num [g, t₁] at hfirst

end SafeAgents.Constrained.ParGeneralOwnSelection
