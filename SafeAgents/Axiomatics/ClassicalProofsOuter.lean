import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.MonotoneContinuity
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# The outer function of a representation (tools for the proofs of Q1)

Three facts on real functions, used by the proofs of the two forms of Q1
(`ClassicalProofsLottery.lean`, `ClassicalProofsSeq*.lean`):

* `strictMonoOn_continuousOn_of_image`: a strictly increasing function from an interval onto an
  interval is continuous;
* `ordConnected_image_of_path`: the image of a set is an interval when any two of its values are
  joined by a continuous path of values;
* `exists_outer_of_le_iff`: if `Φ` and `u` order a set alike and both have an interval as image,
  then `Φ = F ∘ u` with `F` continuous and strictly increasing on the values of `u`.

**Status**: proved in Lean, with the standard axioms only.
-/

namespace SafeAgents
open Set

/-- A strictly increasing function from an interval onto an interval is continuous.

* `S`, `f`: the interval and the function (implicit)
* `hS`: `S` is an interval
* `hf`: `f` is strictly increasing on `S`
* `hT`: the image of `S` is an interval

The result is the continuity of `f` on `S`. -/
theorem strictMonoOn_continuousOn_of_image {S : Set ℝ} {f : ℝ → ℝ} (hS : S.OrdConnected)
    (hf : StrictMonoOn f S) (hT : (f '' S).OrdConnected) : ContinuousOn f S := by
  rw [continuousOn_iff_continuous_domRestrict]
  have := hS
  have := hT
  exact continuous_subtype_val.comp (hf.orderIso f S).continuous

/-- The image of a set is an interval when any two of its values are joined by a continuous path
of values.

* `X`, `A`, `g`: a type, a set in it and a real function (implicit)
* `h`: for `x, y ∈ A` there is `γ`, continuous on `[0, 1]`, from `g x` to `g y`, with values in
  the image of `A`

The result: the image of `A` is an interval. -/
theorem ordConnected_image_of_path {X : Type*} {A : Set X} {g : X → ℝ}
    (h : ∀ x ∈ A, ∀ y ∈ A, ∃ γ : ℝ → ℝ, ContinuousOn γ (Icc 0 1) ∧ γ 0 = g x ∧ γ 1 = g y ∧
      ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ g '' A) : (g '' A).OrdConnected := by
  rw [Set.ordConnected_iff]
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ _
  obtain ⟨γ, hγ, h0, h1, hm⟩ := h x hx y hy
  rw [← h0, ← h1]
  refine (intermediate_value_Icc zero_le_one hγ).trans ?_
  rintro _ ⟨t, ht, rfl⟩
  exact hm t ht

/-- **The outer function**: two functions that order a set alike, with intervals as images,
differ by a continuous strictly increasing function.

* `X`, `A`, `Φ`, `u`: a type, a set in it and two real functions (implicit)
* `h`: `Φ` and `u` order the points of `A` alike
* `hu`, `hΦ`: the images of `A` under `u` and under `Φ` are intervals

The result: some `F`, continuous and strictly increasing on the values of `u`, has `Φ = F ∘ u`
on `A`. -/
theorem exists_outer_of_le_iff {X : Type*} {A : Set X} {Φ u : X → ℝ}
    (h : ∀ x ∈ A, ∀ y ∈ A, (Φ x ≤ Φ y ↔ u x ≤ u y)) (hu : (u '' A).OrdConnected)
    (hΦ : (Φ '' A).OrdConnected) :
    ∃ F : ℝ → ℝ, ContinuousOn F (u '' A) ∧ StrictMonoOn F (u '' A) ∧ ∀ x ∈ A, Φ x = F (u x) := by
  classical
  let F : ℝ → ℝ := fun e => if he : ∃ x ∈ A, u x = e then Φ he.choose else 0
  have hF : ∀ x ∈ A, Φ x = F (u x) := by
    intro x hx
    have he : ∃ y ∈ A, u y = u x := ⟨x, hx, rfl⟩
    have hc := he.choose_spec
    change _ = dite _ _ _
    rw [dite_eq_left he]
    exact le_antisymm ((h x hx _ hc.1).2 hc.2.ge) ((h _ hc.1 x hx).2 hc.2.le)
  have hs : StrictMonoOn F (u '' A) := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hxy
    rw [← hF x hx, ← hF y hy]
    exact lt_of_not_ge fun hle => absurd ((h y hy x hx).1 hle) hxy.not_ge
  refine ⟨F, strictMonoOn_continuousOn_of_image hu hs ?_, hs, hF⟩
  have : F '' (u '' A) = Φ '' A := by
    rw [image_image]
    exact image_congr fun x hx => (hF x hx).symm
  rwa [this]

end SafeAgents
