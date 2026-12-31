import Trial.Power.OwnReference.ParGeneralOwnProjection

/-!
# Continuity of own references under independent strength variation

The common-scale selection theorem is specialised to a one-parameter family.  Here the
assistance and long-term-power strengths vary independently.  Fibre-wise uniqueness gives a
continuous selection on the whole strength plane; the proof again uses only closedness of the
own-reference graph and uniform compact bounds on the reference coordinate.
-/

namespace SafeAgents.Constrained.ParStrengthOwnContinuity

open Set Filter Topology
open scoped Topology
open SafeAgents.Constrained
open SafeAgents.Constrained.ParHomotopy
open SafeAgents.Constrained.ParGeneralOwnProjection

variable {A : Type}

/-- The own-reference graph over independent assistance and power strengths. -/
def parStrengthOwnGraph (P : Par) (c : ChoicePoint A) : Set ((ℝ × ℝ) × ℝ) :=
  {p | own (P.withStrengths p.1.1 p.1.2) c p.2}

/-- Joint continuity of the present level in both strengths and the reference. -/
theorem continuous_present_parStrength_law {P : Par} (hβ : 0 < P.beta)
    (hfloor : 0 < P.floor) {c : ChoicePoint A} (hc : c.Ok) :
    Continuous fun p : (ℝ × ℝ) × ℝ =>
      c.present ((P.withStrengths p.1.1 p.1.2).law c p.2) := by
  have hmap : Continuous fun p : (ℝ × ℝ) × ℝ => (p.2, p.1.1, p.1.2) :=
    continuous_snd.prodMk
      ((continuous_fst.comp continuous_fst).prodMk (continuous_snd.comp continuous_fst))
  have hlaw₀ := (continuous_law_strengths hβ hfloor c hc.ne_nil hc.nodup).comp hmap
  have hlaw : Continuous fun p : (ℝ × ℝ) × ℝ =>
      fun a => (P.withStrengths p.1.1 p.1.2).law c p.2 a :=
    hlaw₀.congr fun p => by funext a; rfl
  apply hc.cont.comp_continuous hlaw
  intro p
  apply law_mem (P := P.withStrengths p.1.1 p.1.2) ?_ hc.ne_nil hc.nodup p.2
  simpa only [Par.withStrengths] using hβ

/-- The independent-strength own-reference graph is closed. -/
theorem isClosed_parStrengthOwnGraph {P : Par} (hβ : 0 < P.beta)
    (hfloor : 0 < P.floor) {c : ChoicePoint A} (hc : c.Ok) :
    IsClosed (parStrengthOwnGraph P c) := by
  have heq : parStrengthOwnGraph P c =
      {p : (ℝ × ℝ) × ℝ |
        c.present ((P.withStrengths p.1.1 p.1.2).law c p.2) = p.2} := by
    ext p
    simp only [parStrengthOwnGraph, own, mem_ofPred_eq]
  rw [heq]
  exact isClosed_eq (continuous_present_parStrength_law hβ hfloor hc) continuous_snd

/-- All own references lie in one compact interval, uniformly in both strengths. -/
theorem parStrengthOwnGraph_subset_prod_Icc {P : Par} (hβ : 0 < P.beta)
    {c : ChoicePoint A} (hc : c.Ok) :
    ∃ m M : ℝ, parStrengthOwnGraph P c ⊆ univ ×ˢ Icc m M := by
  obtain ⟨m, M, hbound⟩ := present_bounded hc
  refine ⟨m, M, ?_⟩
  rintro ⟨s, r⟩ hp
  refine ⟨mem_univ _, ?_⟩
  have hβ' : 0 < (P.withStrengths s.1 s.2).beta := by
    simpa only [Par.withStrengths] using hβ
  have hmem := law_mem hβ' hc.ne_nil hc.nodup r
  have hb := hbound _ hmem
  have hown : own (P.withStrengths s.1 s.2) c r := hp
  change c.present ((P.withStrengths s.1 s.2).law c r) = r at hown
  rw [hown] at hb
  exact hb

/-- The unique own reference selected at each independent strength pair. -/
noncomputable def parStrengthOwnUniqueSelection (P : Par) (c : ChoicePoint A)
    (h : ∀ s : ℝ × ℝ, ∃! r, own (P.withStrengths s.1 s.2) c r)
    (s : ℝ × ℝ) : ℝ :=
  Classical.choose (h s)

/-- The selected reference satisfies the own-reference equation. -/
theorem parStrengthOwnUniqueSelection_isOwn (P : Par) (c : ChoicePoint A)
    (h : ∀ s : ℝ × ℝ, ∃! r, own (P.withStrengths s.1 s.2) c r)
    (s : ℝ × ℝ) :
    own (P.withStrengths s.1 s.2) c (parStrengthOwnUniqueSelection P c h s) :=
  (Classical.choose_spec (h s)).1

/-- Every own reference agrees with the unique selection in its fibre. -/
theorem eq_parStrengthOwnUniqueSelection_of_isOwn (P : Par) (c : ChoicePoint A)
    (h : ∀ s : ℝ × ℝ, ∃! r, own (P.withStrengths s.1 s.2) c r)
    {s : ℝ × ℝ} {r : ℝ} (hr : own (P.withStrengths s.1 s.2) c r) :
    r = parStrengthOwnUniqueSelection P c h s :=
  (Classical.choose_spec (h s)).2 r hr

/-- Under fibre-wise uniqueness the own-reference graph is the selection graph. -/
theorem parStrengthOwnGraph_eq_graphOn_parStrengthOwnUniqueSelection
    (P : Par) (c : ChoicePoint A)
    (h : ∀ s : ℝ × ℝ, ∃! r, own (P.withStrengths s.1 s.2) c r) :
    parStrengthOwnGraph P c =
      univ.graphOn (parStrengthOwnUniqueSelection P c h) := by
  ext p
  simp only [parStrengthOwnGraph, mem_ofPred_eq, mem_graphOn, mem_univ, true_and]
  constructor
  · intro hp
    exact (eq_parStrengthOwnUniqueSelection_of_isOwn P c h hp).symm
  · intro hp
    rw [← hp]
    exact parStrengthOwnUniqueSelection_isOwn P c h p.1

/-- **Continuity of the unique own reference in both strengths.**  No compactness or
boundedness assumption on the strength plane is needed. -/
theorem continuous_parStrengthOwnUniqueSelection {P : Par} (hβ : 0 < P.beta)
    (hfloor : 0 < P.floor) {c : ChoicePoint A} (hc : c.Ok)
    (h : ∀ s : ℝ × ℝ, ∃! r, own (P.withStrengths s.1 s.2) c r) :
    Continuous (parStrengthOwnUniqueSelection P c h) := by
  obtain ⟨m, M, hsub⟩ := parStrengthOwnGraph_subset_prod_Icc hβ hc
  apply continuous_of_isClosed_graphOn_of_subset_prod_compact (K := Icc m M) isCompact_Icc
  · rw [← parStrengthOwnGraph_eq_graphOn_parStrengthOwnUniqueSelection P c h]
    exact isClosed_parStrengthOwnGraph hβ hfloor hc
  · rw [← parStrengthOwnGraph_eq_graphOn_parStrengthOwnUniqueSelection P c h]
    exact hsub

/-- The finite law evaluated at the selected own reference is jointly continuous in the
two independent strengths. -/
theorem continuous_parStrengthOwnUniqueLaw {P : Par} (hβ : 0 < P.beta)
    (hfloor : 0 < P.floor) {c : ChoicePoint A} (hc : c.Ok)
    (h : ∀ s : ℝ × ℝ, ∃! r, own (P.withStrengths s.1 s.2) c r) :
    Continuous fun s : ℝ × ℝ => fun a =>
      (P.withStrengths s.1 s.2).law c (parStrengthOwnUniqueSelection P c h s) a := by
  have hmap : Continuous fun s : ℝ × ℝ =>
      (parStrengthOwnUniqueSelection P c h s, s.1, s.2) :=
    (continuous_parStrengthOwnUniqueSelection hβ hfloor hc h).prodMk
      (continuous_fst.prodMk continuous_snd)
  have hlaw := (continuous_law_strengths hβ hfloor c hc.ne_nil hc.nodup).comp hmap
  exact hlaw.congr fun s => by funext a; rfl

end SafeAgents.Constrained.ParStrengthOwnContinuity
