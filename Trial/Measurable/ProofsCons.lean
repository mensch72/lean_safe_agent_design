import Trial.Measurable.Form

/-!
# Histories of the measurable layer: adding a move is measurable (task 2.11)

Proof of `measurable_cons` of `Trial/Measurable/Stated.lean` (specification
`notes/measurable-layer.md`, Section 6.5), under its name: for the σ-algebra of lists by their
lengths (`List.instMeasurableSpaceLengths`), the map `(a, l) ↦ a :: l` is measurable. With it
`KernelForm.pathLaw` is not the junk value 0.

The auxiliary lemmas are about Mathlib's σ-algebra on a `Sigma` type: the injection of a
component is a measurable embedding, and a function on `α × Σ n, β n` is measurable if it is
measurable on every component, for countably many components.
-/

namespace SafeAgents

open MeasureTheory

/-- the injection of a component into a `Sigma` type is measurable

* `[(i : ι) → MeasurableSpace (β i)]`: the measurable sets of each `β i`
* `ι`: the indices
* `β`: the components, measurable spaces
* `[∀ i, MeasurableSpace (β i)]`: the σ-algebras on the components
* `i`: the index of the component

The result is `Measurable (Sigma.mk i)`. -/
theorem measurable_sigmaMk {ι : Type} {β : ι → Type} [∀ i, MeasurableSpace (β i)] (i : ι) :
    Measurable (Sigma.mk i : β i → Sigma β) := fun _ hs =>
  (MeasurableSpace.measurableSet_iInf.1 hs) i

/-- the injection of a component into a `Sigma` type is a measurable embedding

* `[(i : ι) → MeasurableSpace (β i)]`: the measurable sets of each `β i`
* `ι`: the indices
* `β`: the components, measurable spaces
* `[∀ i, MeasurableSpace (β i)]`: the σ-algebras on the components
* `i`: the index of the component

The result is `MeasurableEmbedding (Sigma.mk i)`. -/
theorem measurableEmbedding_sigmaMk {ι : Type} {β : ι → Type} [∀ i, MeasurableSpace (β i)]
    (i : ι) : MeasurableEmbedding (Sigma.mk i : β i → Sigma β) where
  injective := sigma_mk_injective
  measurable := measurable_sigmaMk i
  measurableSet_image' := fun {s} hs => by
    refine MeasurableSpace.measurableSet_iInf.2 fun j => ?_
    show MeasurableSet (Sigma.mk j ⁻¹' (Sigma.mk i '' s))
    by_cases hji : j = i
    · subst hji
      rwa [Set.preimage_image_eq _ sigma_mk_injective]
    · have : Sigma.mk j ⁻¹' (Sigma.mk i '' s) = ∅ := by
        ext v
        simp only [Set.mem_preimage, Set.mem_image, Set.mem_empty_iff_false, iff_false]
        rintro ⟨u, -, hu⟩
        exact hji (congrArg Sigma.fst hu).symm
      rw [this]
      exact MeasurableSet.empty

/-- a function on the product of a space with a `Sigma` type of countably many components is
measurable if it is measurable on every component

* `[(i : ι) → MeasurableSpace (β i)]`: the measurable sets of each `β i`
* `α`: the first factor
* `ι`: the indices
* `γ`: the values
* `β`: the components
* `[MeasurableSpace α]`: the σ-algebra on the first factor
* `[∀ i, MeasurableSpace (β i)]`: the σ-algebras on the components
* `[MeasurableSpace γ]`: the σ-algebra on the values
* `[Countable ι]`: the indices are countable
* `f`: the function
* `hf`: `f` is measurable on `α × β i`, for every `i`

The result is `Measurable f`. -/
theorem measurable_of_prod_sigma {α ι γ : Type} {β : ι → Type} [MeasurableSpace α]
    [∀ i, MeasurableSpace (β i)] [MeasurableSpace γ] [Countable ι] {f : α × Sigma β → γ}
    (hf : ∀ i, Measurable fun p : α × β i => f (p.1, ⟨i, p.2⟩)) : Measurable f := fun s hs => by
  have h : f ⁻¹' s
      = ⋃ i, Prod.map id (Sigma.mk i) '' ((fun p : α × β i => f (p.1, ⟨i, p.2⟩)) ⁻¹' s) := by
    ext ⟨a, ⟨i, v⟩⟩
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_image, Prod.exists, Prod.map_apply,
      id_eq, Prod.mk.injEq]
    constructor
    · intro h
      exact ⟨i, a, v, h, rfl, rfl⟩
    · rintro ⟨j, b, u, h, rfl, hu⟩
      rwa [hu] at h
  rw [h]
  exact MeasurableSet.iUnion fun i =>
    (MeasurableEmbedding.id.prodMap (measurableEmbedding_sigmaMk i)).measurableSet_image.2
      (hf i hs)

/-- putting an entry before a tuple is measurable

* `α`: the entries
* `[MeasurableSpace α]`: the σ-algebra on the entries
* `n`: the length of the tuple

The result is the measurability of `(a, v) ↦ Fin.cons a v`. -/
theorem measurable_finCons {α : Type} [MeasurableSpace α] (n : ℕ) :
    Measurable fun p : α × (Fin n → α) => (Fin.cons p.1 p.2 : Fin (n + 1) → α) := by
  refine measurable_pi_iff.2 fun i => ?_
  refine Fin.cases ?_ (fun j => ?_) i
  · simpa using measurable_fst
  · simp only [Fin.cons_succ]
    exact (measurable_pi_apply j).comp measurable_snd

/-- **adding a move to a history is measurable** for the σ-algebra of lists by their lengths

* `α`: the entries of the lists (the moves)
* `[MeasurableSpace α]`: the σ-algebra on the entries

The result is the measurability of `(a, l) ↦ a :: l`. -/
theorem measurable_cons {α : Type} [MeasurableSpace α] :
    Measurable fun p : α × List α => p.1 :: p.2 := by
  let φ : List α → Σ n, Fin n → α := fun l => ⟨l.length, l.get⟩
  have hφ : Measurable φ := comap_measurable φ
  let h : α × (Σ n, Fin n → α) → Σ n, Fin n → α := fun q => ⟨q.2.1 + 1, Fin.cons q.1 q.2.2⟩
  have hh : Measurable h :=
    measurable_of_prod_sigma fun n => (measurable_sigmaMk (n + 1)).comp (measurable_finCons n)
  have hcomp : (φ ∘ fun p : α × List α => p.1 :: p.2) = h ∘ Prod.map id φ := by
    funext ⟨a, l⟩
    show (⟨l.length + 1, (a :: l).get⟩ : Σ n, Fin n → α) = ⟨l.length + 1, Fin.cons a l.get⟩
    congr 1
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    · rfl
  refine measurable_comap_iff.2 ?_
  show Measurable (φ ∘ fun p : α × List α => p.1 :: p.2)
  rw [hcomp]
  exact hh.comp (measurable_id.prodMap hφ)

end SafeAgents

section
open SafeAgents
#print axioms measurable_cons
end
