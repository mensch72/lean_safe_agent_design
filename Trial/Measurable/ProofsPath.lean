import Trial.Measurable.ProofsCons
import Trial.Measurable.Embed

/-!
# E6: the path law of the embedded form (task 2.11)

Proof of `EventGameForm.pathLaw_toKernelForm` of `Trial/Measurable/Stated.lean` (specification
`notes/measurable-layer.md`, Section 6.5), under its name: for countable states the path law of
the embedded form is the sum of the point masses of the finite path law, for every fuel. By
induction on the fuel, with E4 (`moveLaw_toKernelForm`) and `measurable_cons`.

The auxiliary instance `List.instMeasurableSingletonClassLengths` says that the points of the
σ-algebra of lists by their lengths are measurable when the points of the entries are.
-/

namespace SafeAgents

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

/-- the points of the lists are measurable, for the σ-algebra of lists by their lengths, when the
points of the entries are

* `α`: the entries of the lists
* `[MeasurableSpace α]`: the σ-algebra on the entries
* `[MeasurableSingletonClass α]`: the points of `α` are measurable

The result is the instance `MeasurableSingletonClass (List α)`. -/
instance List.instMeasurableSingletonClassLengths {α : Type} [MeasurableSpace α]
    [MeasurableSingletonClass α] : MeasurableSingletonClass (List α) := by
  refine ⟨fun l => ?_⟩
  let φ : List α → Σ n, Fin n → α := fun l => ⟨l.length, l.get⟩
  have hφ : Measurable φ := comap_measurable φ
  have hinj : Function.Injective φ := fun l₁ l₂ h => by
    have h' := congrArg (fun s : Σ n, Fin n → α => List.ofFn s.2) h
    simpa [φ] using h'
  have hpt : MeasurableSet ({φ l} : Set (Σ n, Fin n → α)) := by
    have h := (measurableEmbedding_sigmaMk (β := fun n => Fin n → α) l.length).measurableSet_image.2
      (measurableSet_singleton l.get)
    rwa [Set.image_singleton] at h
  have hset : ({l} : Set (List α)) = φ ⁻¹' {φ l} := by
    ext l'
    simp only [Set.mem_singleton_iff, Set.mem_preimage]
    exact ⟨fun h => h ▸ rfl, fun h => hinj h⟩
  rw [hset]
  exact hφ hpt

namespace EventGameForm

variable {S : GameSig} {X D : Type} [MeasurableSpace X] [DiscreteMeasurableSpace X]
  [Countable S.A] [Countable S.E] [WaitWF D]

/-- **E6: the path law** of the embedded form is the sum of the point masses of the finite one,
for countable states and every fuel

* `S`, `X`, `D`: the signature, the states and the laws of waiting times
* `[MeasurableSpace X]`, `[DiscreteMeasurableSpace X]`: the discrete σ-algebra on the states
* `[Countable S.A]`, `[Countable S.E]`: countable actions and event types
* `[WaitWF D]`: the well-formedness of the laws of waiting times
* `[Countable X]`: countable states
* `G`: the finite form over ℝ
* `hG`: `G` is well formed
* `σ`: the state policy
* `hσ`: `σ` is a policy at the draws of `G`
* `n`: the fuel
* `x`: the start state

The result is `G.toKernelForm.pathLaw σ n x = (G.pathLaw σ n x).toFinsupp.toMeasure`. -/
theorem pathLaw_toKernelForm [Countable X] {G : EventGameForm S X ℝ D} (hG : G.WF)
    {σ : StatePolicy S X ℝ} (hσ : σ.IsPolicyAtDraws G) (n : ℕ) (x : X) :
    G.toKernelForm.pathLaw σ n x = (G.pathLaw σ n x).toFinsupp.toMeasure := by
  induction n generalizing x with
  | zero =>
    refine Measure.ext_of_lintegral _ fun f hf => ?_
    rw [KernelForm.pathLaw, Kernel.const_apply, lintegral_dirac' _ hf, pathLaw,
      FinDist.toFinsupp_pure, Meas.lintegral_toMeasure_pure]
  | succ n ih =>
    classical
    rw [KernelForm.pathLaw, Kernel.piecewise_apply, pathLaw]
    by_cases hx : G.isTerminal x = true
    · rw [ite_eq_left (show x ∈ {x | G.toKernelForm.IsTerminal x} from
        (toKernelForm_isTerminal hG x).2 hx), ite_eq_left hx]
      refine Measure.ext_of_lintegral _ fun f hf => ?_
      rw [Kernel.const_apply, lintegral_dirac' _ hf, FinDist.toFinsupp_pure,
        Meas.lintegral_toMeasure_pure]
    · rw [ite_eq_right (show x ∉ {x | G.toKernelForm.IsTerminal x} from
        fun h => hx ((toKernelForm_isTerminal hG x).1 h)), ite_eq_right hx]
      refine Measure.ext_of_lintegral _ fun f hf => ?_
      have hs : IsSFiniteKernel (G.toKernelForm.pathLaw σ n) :=
        isSFiniteKernel_of_discrete _ fun y => by rw [ih y]; infer_instance
      have hmove := G.moveLaw_isProb hG hσ (x := x) (by simpa using hx)
      have hpath := fun y => G.pathLaw_isProb hG σ hσ n y
      rw [Kernel.map_apply _ measurable_cons, lintegral_map hf measurable_cons,
        Kernel.lintegral_compProd _ _ _
          (f := fun p : Move S X × List (Move S X) => f (p.1 :: p.2)) (hf.comp measurable_cons)]
      simp only [Kernel.comap_apply, ih]
      rw [moveLaw_toKernelForm hG hσ, Meas.lintegral_toMeasure, FinDist.toFinsupp_bind,
        Meas.lintegral_toMeasure_bind hmove.toFinsupp.1 fun m _ =>
          ((hpath m.dst).map _).toFinsupp.1]
      refine tsum_congr fun m => ?_
      congr 1
      rw [FinDist.toFinsupp_map, Meas.lintegral_toMeasure_map _ (hpath m.dst).toFinsupp.1,
        Meas.lintegral_toMeasure]

end EventGameForm

end SafeAgents

section
open SafeAgents
#print axioms EventGameForm.pathLaw_toKernelForm
end
