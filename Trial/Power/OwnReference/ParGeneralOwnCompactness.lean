import Trial.Power.OwnReference.ParGeneralOwnHomotopy

/-!
# Compact bounded own-reference graphs and the completed `jumpPar` component

The explicit example in `ParGeneralOwnHomotopy` is completed: its zero-scale
point is a connected component, although every nonnegative scale occurs somewhere
in the complete graph.  We also prove closedness and compactness for the general
own-reference graph restricted to an arbitrary compact common-strength interval,
together with its fibre and connected-component projection consequences.
-/

namespace SafeAgents.Constrained.ParGeneralOwnHomotopy

open Set Filter Topology
open SafeAgents.Constrained

variable {A : Type}

/-- The complete graph in the explicit jump example projects onto all nonnegative scales. -/
theorem fst_jumpGraph : Prod.fst '' jumpGraph = Ici 0 := by
  exact fst_parOwnGraph jumpPar_ok jumpPoint_ok

/-- The isolated zero-scale point is its entire connected component in `jumpGraph`. -/
theorem connectedComponentIn_jumpGraph :
    connectedComponentIn jumpGraph (0, -8) = {(0, -8)} := by
  let p₀ : jumpGraph := ⟨(0, -8), jump_zero_mem⟩
  let U : Set jumpGraph :=
    Subtype.val ⁻¹' (Iio (1 : ℝ) ×ˢ Ioo (-9) (-7))
  have hUopen : IsOpen U :=
    (isOpen_Iio.prod isOpen_Ioo).preimage continuous_subtype_val
  have hUeq : U = {p₀} := by
    ext q
    constructor
    · intro hq
      have hmem : (q : ℝ × ℝ) ∈
          (Iio (1 : ℝ) ×ˢ Ioo (-9) (-7)) ∩ jumpGraph := ⟨hq, q.property⟩
      rw [jumpGraph_isolation] at hmem
      apply Subtype.ext
      simpa only [mem_singleton_iff] using hmem
    · intro hq
      rw [mem_singleton_iff] at hq
      subst q
      exact ⟨by norm_num, by norm_num, by norm_num⟩
  have hUclosed : IsClosed U := by
    rw [hUeq]
    exact isClosed_singleton
  have hmemU : p₀ ∈ U := by
    rw [hUeq]
    exact mem_singleton p₀
  have hUclopen : IsClopen U := ⟨hUclosed, hUopen⟩
  have hsub : connectedComponent p₀ ⊆ {p₀} := by
    rw [← hUeq]
    exact hUclopen.connectedComponent_subset hmemU
  rw [connectedComponentIn_eq_image jump_zero_mem]
  change Subtype.val '' connectedComponent p₀ = {(0, -8)}
  apply Subset.antisymm
  · exact (image_mono hsub).trans (by simp [p₀])
  · exact singleton_subset_iff.mpr ⟨p₀, mem_connectedComponent, rfl⟩

/-- The zero-scale component sees only scale zero. -/
theorem fst_connectedComponentIn_jumpGraph :
    Prod.fst '' connectedComponentIn jumpGraph (0, -8) = {0} := by
  rw [connectedComponentIn_jumpGraph]
  simp

/-- Thus the component projection is strictly smaller than the whole-graph projection. -/
theorem fst_connectedComponentIn_jumpGraph_ne :
    Prod.fst '' connectedComponentIn jumpGraph (0, -8) ≠ Prod.fst '' jumpGraph := by
  rw [fst_connectedComponentIn_jumpGraph, fst_jumpGraph]
  intro h
  have h1 : (1 : ℝ) ∈ ({0} : Set ℝ) := by
    rw [h]
    norm_num
  norm_num at h1

/-- The own-reference graph over a compact common-strength interval. -/
def parOwnGraphIcc (P : Par) (c : ChoicePoint A) (a b : ℝ) : Set (ℝ × ℝ) :=
  {p | p.1 ∈ Icc a b ∧ own (parScale P p.1) c p.2}

/-- The bounded own-reference graph is closed, without any uniqueness assumption. -/
theorem isClosed_parOwnGraphIcc {P : Par} (hP : P.Ok)
    {c : ChoicePoint A} (hc : c.Ok) (a b : ℝ) :
    IsClosed (parOwnGraphIcc P c a b) := by
  have hscale : IsClosed {p : ℝ × ℝ | p.1 ∈ Icc a b} :=
    isClosed_Icc.preimage continuous_fst
  have heq : IsClosed {p : ℝ × ℝ |
      c.present ((parScale P p.1).law c p.2) = p.2} :=
    isClosed_eq (continuous_present_parScale_law hP.beta_pos hP.floor_pos hc) continuous_snd
  exact hscale.inter heq

/-- The bounded own-reference graph is compact.  The reference bounds come from
compactness of the law simplex, so they are uniform in the scale. -/
theorem isCompact_parOwnGraphIcc {P : Par} (hP : P.Ok)
    {c : ChoicePoint A} (hc : c.Ok) (a b : ℝ) :
    IsCompact (parOwnGraphIcc P c a b) := by
  obtain ⟨m, M, hbound⟩ := present_bounded hc
  apply IsCompact.of_isClosed_subset (isCompact_Icc.prod isCompact_Icc)
    (isClosed_parOwnGraphIcc hP hc a b)
  rintro ⟨t, r⟩ hp
  refine ⟨hp.1, ?_⟩
  have hbeta : 0 < (parScale P t).beta := by
    simpa only [parScale, Par.withStrengths] using hP.beta_pos
  have hmem := law_mem hbeta hc.ne_nil hc.nodup r
  have hb := hbound _ hmem
  have hown : own (parScale P t) c r := hp.2
  change c.present ((parScale P t).law c r) = r at hown
  rw [hown] at hb
  exact hb

/-- Every scale in the compact interval occurs in the bounded graph. -/
theorem fst_parOwnGraphIcc {P : Par} (hP : P.Ok)
    {c : ChoicePoint A} (hc : c.Ok) (a b : ℝ) :
    Prod.fst '' parOwnGraphIcc P c a b = Icc a b := by
  apply Subset.antisymm
  · rintro t ⟨p, hp, rfl⟩
    exact hp.1
  · intro t ht
    obtain ⟨r, hr⟩ := parScale_own_exists (P := P) (c := c) hP hc t
    exact ⟨(t, r), ⟨ht, hr⟩, rfl⟩

/-- Every scale fibre of the bounded graph is compact. -/
theorem isCompact_parOwnGraphIcc_fibre {P : Par} (hP : P.Ok)
    {c : ChoicePoint A} (hc : c.Ok) (a b t : ℝ) :
    IsCompact {r | (t, r) ∈ parOwnGraphIcc P c a b} := by
  apply IsCompact.of_isClosed_subset (isCompact_parScale_own hP hc t)
  · exact (isClosed_parOwnGraphIcc hP hc a b).preimage
      (continuous_const.prodMk continuous_id)
  · intro r hr
    exact hr.2

/-- Every fibre over the scale interval is nonempty and compact. -/
theorem nonempty_isCompact_parOwnGraphIcc_fibre {P : Par} (hP : P.Ok)
    {c : ChoicePoint A} (hc : c.Ok) {a b t : ℝ} (ht : t ∈ Icc a b) :
    ({r | (t, r) ∈ parOwnGraphIcc P c a b}).Nonempty ∧
      IsCompact {r | (t, r) ∈ parOwnGraphIcc P c a b} := by
  constructor
  · obtain ⟨r, hr⟩ := parScale_own_exists (P := P) (c := c) hP hc t
    exact ⟨r, ⟨ht, hr⟩⟩
  · exact isCompact_parOwnGraphIcc_fibre hP hc a b t

/-- A connected component of the bounded graph is compact. -/
theorem isCompact_connectedComponentIn_parOwnGraphIcc {P : Par} (hP : P.Ok)
    {c : ChoicePoint A} (hc : c.Ok) {a b : ℝ} {p : ℝ × ℝ}
    (hp : p ∈ parOwnGraphIcc P c a b) :
    IsCompact (connectedComponentIn (parOwnGraphIcc P c a b) p) := by
  let _ : CompactSpace (parOwnGraphIcc P c a b) :=
    isCompact_iff_compactSpace.mp (isCompact_parOwnGraphIcc hP hc a b)
  rw [connectedComponentIn_eq_image hp]
  exact isClosed_connectedComponent.isCompact.image continuous_subtype_val

/-- The first projection of a component of the bounded graph is compact. -/
theorem isCompact_fst_connectedComponentIn_parOwnGraphIcc {P : Par} (hP : P.Ok)
    {c : ChoicePoint A} (hc : c.Ok) {a b : ℝ} {p : ℝ × ℝ}
    (hp : p ∈ parOwnGraphIcc P c a b) :
    IsCompact (Prod.fst '' connectedComponentIn (parOwnGraphIcc P c a b) p) :=
  (isCompact_connectedComponentIn_parOwnGraphIcc hP hc hp).image continuous_fst

/-- The first projection of a component is preconnected. -/
theorem isPreconnected_fst_connectedComponentIn_parOwnGraphIcc
    {P : Par} {c : ChoicePoint A} {a b : ℝ} (p : ℝ × ℝ) :
    IsPreconnected (Prod.fst '' connectedComponentIn (parOwnGraphIcc P c a b) p) := by
  apply isPreconnected_connectedComponentIn.image
  exact continuous_fst.continuousOn.mono (connectedComponentIn_subset _ _)

/-- Every component of the bounded graph projects to a closed bounded interval. -/
theorem fst_connectedComponentIn_parOwnGraphIcc_eq_Icc {P : Par} (hP : P.Ok)
    {c : ChoicePoint A} (hc : c.Ok) {a b : ℝ} {p : ℝ × ℝ}
    (hp : p ∈ parOwnGraphIcc P c a b) :
    Prod.fst '' connectedComponentIn (parOwnGraphIcc P c a b) p =
      Icc (sInf (Prod.fst '' connectedComponentIn (parOwnGraphIcc P c a b) p))
        (sSup (Prod.fst '' connectedComponentIn (parOwnGraphIcc P c a b) p)) := by
  apply eq_Icc_of_connected_compact
  · refine ⟨⟨p.1, ⟨p, mem_connectedComponentIn hp, rfl⟩⟩, ?_⟩
    exact isPreconnected_fst_connectedComponentIn_parOwnGraphIcc p
  · exact isCompact_fst_connectedComponentIn_parOwnGraphIcc hP hc hp

/-- A component meeting both endpoint fibres projects onto the whole scale interval. -/
theorem fst_connectedComponentIn_parOwnGraphIcc_of_endpoints
    {P : Par} {c : ChoicePoint A} {a b x₀ x₁ : ℝ}
    (hp₀ : (a, x₀) ∈ parOwnGraphIcc P c a b)
    (hp₁ : (b, x₁) ∈ connectedComponentIn (parOwnGraphIcc P c a b) (a, x₀)) :
    Prod.fst '' connectedComponentIn (parOwnGraphIcc P c a b) (a, x₀) = Icc a b := by
  apply Subset.antisymm
  · rintro t ⟨q, hq, rfl⟩
    exact (connectedComponentIn_subset (parOwnGraphIcc P c a b) (a, x₀) hq).1
  · apply (isPreconnected_fst_connectedComponentIn_parOwnGraphIcc (a, x₀)).Icc_subset
    · exact ⟨(a, x₀), mem_connectedComponentIn hp₀, rfl⟩
    · exact ⟨(b, x₁), hp₁, rfl⟩

end SafeAgents.Constrained.ParGeneralOwnHomotopy
