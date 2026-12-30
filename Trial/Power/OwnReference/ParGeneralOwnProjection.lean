import Trial.Power.OwnReference.ParGeneralOwnCompactness

/-!
# Closed projections for general own-reference graphs

The nonnegative-scale `Par` graph is not compact, but its reference coordinate
lies in a fixed compact interval.  We use that boundedness to prove that its
first projection is closed and to classify component projections.
-/

namespace SafeAgents.Constrained.ParGeneralOwnProjection

open Set Filter Topology
open scoped Topology
open SafeAgents.Constrained SafeAgents.Constrained.ParGeneralOwnHomotopy

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- The first projection from a closed subset of `X × Y` is a closed map when
the subset is contained in `X × K` for a compact `K`.  No compactness of `X` is
needed. -/
theorem isClosedMap_fst_subtype_of_isClosed_of_subset_prod_compact
    {S : Set (X × Y)} {K : Set Y} (hS : IsClosed S) (hK : IsCompact K)
    (hsub : S ⊆ univ ×ˢ K) :
    IsClosedMap (fun p : S => (p.1.1 : X)) := by
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp hK
  intro U hU
  have hV : IsClosed (Subtype.val '' U) :=
    hS.isClosedMap_subtype_val U hU
  let e : X × K → X × Y := fun p => (p.1, (p.2 : Y))
  have he : Continuous e :=
    continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)
  have hpre : IsClosed (e ⁻¹' (Subtype.val '' U)) := hV.preimage he
  have hclosed := isClosedMap_fst_of_compactSpace (X := X) (Y := K)
    (e ⁻¹' (Subtype.val '' U)) hpre
  convert hclosed using 1
  ext x
  constructor
  · rintro ⟨p, hpU, rfl⟩
    have hpK : (p.1.2 : Y) ∈ K := (hsub p.property).2
    let q : X × K := (p.1.1, ⟨p.1.2, hpK⟩)
    have hq : q ∈ e ⁻¹' (Subtype.val '' U) := by
      change e q ∈ Subtype.val '' U
      exact ⟨p, hpU, rfl⟩
    exact ⟨q, hq, rfl⟩
  · rintro ⟨q, hq, rfl⟩
    change e q ∈ Subtype.val '' U at hq
    rcases hq with ⟨p, hpU, hpEq⟩
    refine ⟨p, hpU, ?_⟩
    simpa only [e, Prod.fst] using congrArg Prod.fst hpEq

/-- The first projection of a closed set bounded in the second coordinate by a
compact set is closed. -/
theorem isClosed_fst_image_of_isClosed_of_subset_prod_compact
    {V : Set (X × Y)} {K : Set Y} (hV : IsClosed V) (hK : IsCompact K)
    (hsub : V ⊆ univ ×ˢ K) : IsClosed (Prod.fst '' V) := by
  have hmap := isClosedMap_fst_subtype_of_isClosed_of_subset_prod_compact hV hK hsub
  have hclosed := hmap univ isClosed_univ
  convert hclosed using 1
  ext x
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨⟨p, hp⟩, mem_univ _, rfl⟩
  · rintro ⟨p, -, rfl⟩
    exact ⟨p.1, p.property, rfl⟩

/-- A function with closed graph and range contained in a compact set is
continuous.  This removes the compact-ambient-fibre hypothesis from the usual
closed-graph selection theorem. -/
theorem continuous_of_isClosed_graphOn_of_subset_prod_compact
    {f : X → Y} {K : Set Y} (hK : IsCompact K)
    (hf : IsClosed (univ.graphOn f)) (hsub : univ.graphOn f ⊆ univ ×ˢ K) :
    Continuous f := by
  rw [continuous_iff_isClosed]
  intro s hs
  have hinter : univ.graphOn f ∩ (univ ×ˢ s) = (f ⁻¹' s).graphOn f := by
    ext p
    simp only [mem_inter_iff, mem_graphOn, mem_univ, true_and, mem_prod, mem_preimage]
    aesop
  rw [← Set.image_fst_graphOn f (f ⁻¹' s), ← hinter]
  exact isClosed_fst_image_of_isClosed_of_subset_prod_compact
    (hf.inter (isClosed_univ.prod hs)) hK (fun _ hp => hsub (inter_subset_left hp))

/-- All references in the complete nonnegative-scale graph lie in one compact
interval, uniformly in the scale. -/
theorem parOwnGraph_subset_prod_Icc {A : Type} {P : Par} (hP : P.Ok)
    {c : ChoicePoint A} (hc : c.Ok) :
    ∃ m M : ℝ, parOwnGraph P c ⊆ univ ×ˢ Icc m M := by
  obtain ⟨m, M, hbound⟩ := present_bounded hc
  refine ⟨m, M, ?_⟩
  rintro ⟨t, r⟩ hp
  refine ⟨mem_univ _, ?_⟩
  have hbeta : 0 < (parScale P t).beta := by
    simpa only [parScale, Par.withStrengths] using hP.beta_pos
  have hmem := law_mem hbeta hc.ne_nil hc.nodup r
  have hb := hbound _ hmem
  have hown : own (parScale P t) c r := hp.2
  change c.present ((parScale P t).law c r) = r at hown
  rw [hown] at hb
  exact hb

/-- The first projection from the complete nonnegative-scale own-reference
graph is closed, despite the graph itself not being compact. -/
theorem isClosedMap_fst_parOwnGraph {A : Type} {P : Par} (hP : P.Ok)
    {c : ChoicePoint A} (hc : c.Ok) :
    IsClosedMap (fun p : parOwnGraph P c => (p.1.1 : ℝ)) := by
  obtain ⟨m, M, hsub⟩ := parOwnGraph_subset_prod_Icc hP hc
  exact isClosedMap_fst_subtype_of_isClosed_of_subset_prod_compact
    (isClosed_parOwnGraph hP hc) isCompact_Icc hsub

/-- The scale projection of every component of the complete graph is closed. -/
theorem isClosed_fst_connectedComponentIn_parOwnGraph {A : Type} {P : Par}
    (hP : P.Ok) {c : ChoicePoint A} (hc : c.Ok) {p : ℝ × ℝ}
    (hp : p ∈ parOwnGraph P c) :
    IsClosed (Prod.fst '' connectedComponentIn (parOwnGraph P c) p) := by
  let p₀ : parOwnGraph P c := ⟨p, hp⟩
  rw [connectedComponentIn_eq_image hp]
  change IsClosed (Prod.fst '' (Subtype.val '' connectedComponent p₀))
  have hclosed := (isClosedMap_fst_parOwnGraph hP hc)
    (connectedComponent p₀) isClosed_connectedComponent
  simpa only [Set.image_image, Function.comp_def] using hclosed

/-- The scale projection of every component is preconnected. -/
theorem isPreconnected_fst_connectedComponentIn_parOwnGraph {A : Type}
    {P : Par} {c : ChoicePoint A} (p : ℝ × ℝ) :
    IsPreconnected (Prod.fst '' connectedComponentIn (parOwnGraph P c) p) := by
  apply isPreconnected_connectedComponentIn.image
  exact continuous_fst.continuousOn.mono (connectedComponentIn_subset _ _)

/-- A nonempty closed preconnected subset of `ℝ` with a lower bound is either
a closed bounded interval or a closed upper ray. -/
theorem eq_Icc_or_Ici_of_isPreconnected_of_isClosed {s : Set ℝ}
    (hne : s.Nonempty) (hpre : IsPreconnected s) (hcl : IsClosed s)
    (hb : BddBelow s) :
    s = Icc (sInf s) (sSup s) ∨ s = Ici (sInf s) := by
  by_cases ha : BddAbove s
  · exact Or.inl (eq_Icc_csInf_csSup_of_connected_bdd_closed ⟨hne, hpre⟩ hb ha hcl)
  · refine Or.inr (Subset.antisymm ?_ ?_)
    · intro x hx
      exact csInf_le hb hx
    · intro x hx
      have hinf : sInf s ∈ s := hcl.csInf_mem hne hb
      obtain ⟨z, hz, hxz⟩ : ∃ z ∈ s, x < z := not_bddAbove_iff.1 ha x
      exact hpre.Icc_subset hinf hz ⟨hx, hxz.le⟩

/-- For a component based at scale zero, its scale projection is either a
closed bounded interval `[0,b]` or the whole nonnegative half-line.  In
particular, unboundedness of the component implies full projection. -/
theorem fst_connectedComponentIn_parOwnGraph_zero_eq_Icc_or_Ici {A : Type}
    {P : Par} (hP : P.Ok) {c : ChoicePoint A} (hc : c.Ok) {x₀ : ℝ}
    (hx₀ : (0, x₀) ∈ parOwnGraph P c) :
    (∃ b : ℝ, Prod.fst '' connectedComponentIn (parOwnGraph P c) (0, x₀) =
      Icc 0 b) ∨
    Prod.fst '' connectedComponentIn (parOwnGraph P c) (0, x₀) = Ici 0 := by
  let s : Set ℝ := Prod.fst '' connectedComponentIn (parOwnGraph P c) (0, x₀)
  change (∃ b : ℝ, s = Icc 0 b) ∨ s = Ici 0
  have h0 : (0 : ℝ) ∈ s := by
    exact ⟨(0, x₀), mem_connectedComponentIn hx₀, rfl⟩
  have hne : s.Nonempty := ⟨0, h0⟩
  have hsub : s ⊆ Ici 0 := by
    intro t ht
    rcases ht with ⟨q, hq, rfl⟩
    exact (connectedComponentIn_subset (parOwnGraph P c) (0, x₀) hq).1
  have hb : BddBelow s := ⟨0, fun _ ht => hsub ht⟩
  have hpre : IsPreconnected s :=
    isPreconnected_fst_connectedComponentIn_parOwnGraph (0, x₀)
  have hcl : IsClosed s :=
    isClosed_fst_connectedComponentIn_parOwnGraph hP hc hx₀
  have hinf : sInf s = 0 := by
    apply le_antisymm
    · exact csInf_le hb h0
    · exact le_csInf hne (fun _ ht => hsub ht)
  rcases eq_Icc_or_Ici_of_isPreconnected_of_isClosed hne hpre hcl hb with h | h
  · refine Or.inl ⟨sSup s, h.trans ?_⟩
    exact congrArg (fun a : ℝ => Icc a (sSup s)) hinf
  · exact Or.inr (h.trans (congrArg Ici hinf))

/-- The own-reference graph with nonnegative scale packaged as a subtype. -/
def parOwnGraphOn {A : Type} (P : Par) (c : ChoicePoint A) :
    Set (Set.Ici (0 : ℝ) × ℝ) :=
  {p | own (parScale P p.1.1) c p.2}

/-- The packaged nonnegative-scale graph is closed. -/
theorem isClosed_parOwnGraphOn {A : Type} {P : Par} (hP : P.Ok)
    {c : ChoicePoint A} (hc : c.Ok) : IsClosed (parOwnGraphOn P c) := by
  let e : Set.Ici (0 : ℝ) × ℝ → ℝ × ℝ := fun p => (p.1.1, p.2)
  have he : Continuous e :=
    (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
  have heq : parOwnGraphOn P c = e ⁻¹' parOwnGraph P c := by
    ext p
    simp [parOwnGraphOn, parOwnGraph, e]
    exact fun _ => p.1.property
  rw [heq]
  exact (isClosed_parOwnGraph hP hc).preimage he

/-- The packaged graph has the same uniform compact reference bounds. -/
theorem parOwnGraphOn_subset_prod_Icc {A : Type} {P : Par} (hP : P.Ok)
    {c : ChoicePoint A} (hc : c.Ok) :
    ∃ m M : ℝ, parOwnGraphOn P c ⊆ univ ×ˢ Icc m M := by
  obtain ⟨m, M, hsub⟩ := parOwnGraph_subset_prod_Icc hP hc
  refine ⟨m, M, ?_⟩
  intro p hp
  refine ⟨mem_univ _, ?_⟩
  exact (hsub (show ((p.1.1 : ℝ), p.2) ∈ parOwnGraph P c from
    ⟨p.1.property, hp⟩)).2

/-- The unique own reference selected in each nonnegative-scale fibre. -/
noncomputable def parOwnUniqueSelection {A : Type} (P : Par) (c : ChoicePoint A)
    (h : ∀ t : Set.Ici (0 : ℝ), ∃! r, own (parScale P t.1) c r)
    (t : Set.Ici (0 : ℝ)) : ℝ :=
  Classical.choose (h t)

/-- The selected reference is an own reference. -/
theorem parOwnUniqueSelection_isOwn {A : Type} (P : Par) (c : ChoicePoint A)
    (h : ∀ t : Set.Ici (0 : ℝ), ∃! r, own (parScale P t.1) c r)
    (t : Set.Ici (0 : ℝ)) :
    own (parScale P t.1) c (parOwnUniqueSelection P c h t) :=
  (Classical.choose_spec (h t)).1

/-- Every own reference equals the unique selection in its fibre. -/
theorem eq_parOwnUniqueSelection_of_isOwn {A : Type} (P : Par) (c : ChoicePoint A)
    (h : ∀ t : Set.Ici (0 : ℝ), ∃! r, own (parScale P t.1) c r)
    {t : Set.Ici (0 : ℝ)} {r : ℝ} (hr : own (parScale P t.1) c r) :
    r = parOwnUniqueSelection P c h t :=
  (Classical.choose_spec (h t)).2 r hr

/-- Under fibre-wise uniqueness, the packaged own-reference graph is exactly
the graph of the selection. -/
theorem parOwnGraphOn_eq_graphOn_parOwnUniqueSelection {A : Type}
    (P : Par) (c : ChoicePoint A)
    (h : ∀ t : Set.Ici (0 : ℝ), ∃! r, own (parScale P t.1) c r) :
    parOwnGraphOn P c = univ.graphOn (parOwnUniqueSelection P c h) := by
  ext p
  simp only [parOwnGraphOn, mem_ofPred_eq, mem_graphOn, mem_univ, true_and]
  constructor
  · intro hp
    exact (eq_parOwnUniqueSelection_of_isOwn P c h hp).symm
  · intro hp
    rw [← hp]
    exact parOwnUniqueSelection_isOwn P c h p.1

/-- Fibre-wise uniqueness gives a continuous own-reference selection on the
nonnegative scale half-line.  The proof uses uniform reference boundedness,
not compactness of the ambient real fibre. -/
theorem continuous_parOwnUniqueSelection {A : Type} {P : Par} (hP : P.Ok)
    {c : ChoicePoint A} (hc : c.Ok)
    (h : ∀ t : Set.Ici (0 : ℝ), ∃! r, own (parScale P t.1) c r) :
    Continuous (parOwnUniqueSelection P c h) := by
  obtain ⟨m, M, hsub⟩ := parOwnGraphOn_subset_prod_Icc hP hc
  apply continuous_of_isClosed_graphOn_of_subset_prod_compact (K := Icc m M) isCompact_Icc
  · rw [← parOwnGraphOn_eq_graphOn_parOwnUniqueSelection P c h]
    exact isClosed_parOwnGraphOn hP hc
  · rw [← parOwnGraphOn_eq_graphOn_parOwnUniqueSelection P c h]
    exact hsub

/-- If the scale projection of a zero-based component is unbounded above, it
is the whole nonnegative half-line. -/
theorem fst_connectedComponentIn_parOwnGraph_zero_of_not_bddAbove {A : Type}
    {P : Par} (hP : P.Ok) {c : ChoicePoint A} (hc : c.Ok) {x₀ : ℝ}
    (hx₀ : (0, x₀) ∈ parOwnGraph P c)
    (hunbounded : ¬ BddAbove
      (Prod.fst '' connectedComponentIn (parOwnGraph P c) (0, x₀))) :
    Prod.fst '' connectedComponentIn (parOwnGraph P c) (0, x₀) = Ici 0 := by
  rcases fst_connectedComponentIn_parOwnGraph_zero_eq_Icc_or_Ici hP hc hx₀ with
    ⟨b, hb⟩ | h
  · exfalso
    apply hunbounded
    rw [hb]
    exact bddAbove_Icc
  · exact h

end SafeAgents.Constrained.ParGeneralOwnProjection
