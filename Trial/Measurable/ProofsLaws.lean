import Trial.Measurable.ProofsCons
import Trial.Measurable.Embed

/-!
# Laws of probability of the measurable layer (task 2.11)

Proofs of three statements of `Trial/Measurable/Stated.lean` (specification
`notes/measurable-layer.md`, Section 6.5), under their names:

* `KernelForm.isProbabilityMeasure_moveLaw`: the law of one move from a state that is not
  terminal is a probability;
* `KernelForm.stepAt_le_one`: with a unit weight the weighted step law is a sub-probability;
* `KernelForm.pathLaw_isProb`: the path law is a probability, for every fuel.

The auxiliary `KernelForm.moveLaw_univ` says that the mass of the law of one move is the mass of
the pre-event kernel, and `KernelForm.isMarkovKernel_pathLaw` is the path law as a Markov kernel.
-/

namespace SafeAgents

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace KernelForm

variable {S : GameSig} {X D : Type} [MeasurableSpace X] (G : KernelForm S X D)
  [Countable S.E] [Countable S.A]

/-- the mass of the law of one move is the mass of the pre-event kernel

* `S`, `X`, `D`: the signature, the states and the laws of waiting times
* `[MeasurableSpace X]`: the σ-algebra on the states
* `G`: the measurable form
* `[Countable S.E]`, `[Countable S.A]`: countable event types and actions
* `[WaitWF D]`: the well-formedness of the laws of waiting times
* `[IsSFiniteKernel G.landKernel]`: the landing kernel is s-finite
* `hG`: `G` is well formed
* `σ`: the state policy
* `hσm`: the weights of `σ` are measurable in the pre-event state
* `hσ`: `σ` is a policy at almost every draw of `G`
* `x`: the source state

The result is `G.moveLaw σ x univ = G.pre x univ`. -/
theorem moveLaw_univ [WaitWF D] [IsSFiniteKernel G.landKernel] (hG : G.WF)
    {σ : StatePolicy S X ℝ} (hσm : σ.MeasurableIn) (hσ : G.IsPolicyAtDraws σ) (x : X) :
    G.moveLaw σ x Set.univ = G.pre x Set.univ := by
  have := hG.isFiniteKernel_pre
  have h := G.lintegral_moveLaw σ x (f := fun _ => 1) measurable_const
  rw [lintegral_one] at h
  have hae : ∀ᵐ p ∂(G.pre x),
      ∫⁻ a, ∫⁻ _, (1 : ℝ≥0∞) ∂(G.land p.1 (p.2, a)) ∂(σ.toKernel p) = 1 := by
    filter_upwards [hG.menu_ok x, hG.land_prob x, hσ.prob x] with p hm hl hp
    have h1 : ∀ᵐ a ∂(σ.toKernel p), ∫⁻ _, (1 : ℝ≥0∞) ∂(G.land p.1 (p.2, a)) = 1 := by
      filter_upwards [G.ae_toKernel_menu hσ.onMenu p] with a ha
      have := hl a ha
      rw [lintegral_one, measure_univ]
    rw [lintegral_congr_ae h1, lintegral_one, StatePolicy.toKernel_apply hσm p]
    have := Meas.isProbabilityMeasure_toMeasure (hp hm.1).toFinsupp
    exact measure_univ
  rw [h, lintegral_congr_ae hae, lintegral_one]

/-- the law of one move from a state that is not terminal is a probability

* `S`, `X`, `D`: the signature, the states and the laws of waiting times
* `[MeasurableSpace X]`: the σ-algebra on the states
* `G`: the measurable form
* `[Countable S.E]`, `[Countable S.A]`: countable event types and actions (for the kernels of
  the policy and of the landing)
* `[WaitWF D]`: the well-formedness of the laws of waiting times
* `[IsSFiniteKernel G.landKernel]`: the landing kernel is s-finite
* `hG`: `G` is well formed
* `σ`: the state policy
* `hσm`: the weights of `σ` are measurable in the pre-event state
* `hσ`: `σ` is a policy at almost every draw of `G`
* `x`: the source state
* `hx`: `x` is not terminal

The result is that `G.moveLaw σ x` is a probability measure. -/
theorem isProbabilityMeasure_moveLaw [WaitWF D] [IsSFiniteKernel G.landKernel] (hG : G.WF)
    {σ : StatePolicy S X ℝ} (hσm : σ.MeasurableIn) (hσ : G.IsPolicyAtDraws σ) {x : X}
    (hx : ¬G.IsTerminal x) : IsProbabilityMeasure (G.moveLaw σ x) := by
  refine ⟨?_⟩
  rw [G.moveLaw_univ hG hσm hσ x]
  have := hG.pre_mass x
  rcases IsZeroOrProbabilityMeasure.measure_univ (μ := G.pre x) with h | h
  · exact absurd (Measure.measure_univ_eq_zero.1 h) hx
  · exact h

/-- with a unit weight the weighted step law is a sub-probability

* `S`, `X`, `D`: the signature, the states and the laws of waiting times
* `[MeasurableSpace X]`: the σ-algebra on the states
* `G`: the measurable form
* `[Countable S.E]`, `[Countable S.A]`: countable event types and actions
* `[WaitWF D]`: the well-formedness of the laws of waiting times
* `[IsSFiniteKernel G.landKernel]`: the landing kernel is s-finite
* `hG`: `G` is well formed
* `σ`: the state policy
* `hσm`: the weights of `σ` are measurable
* `hσ`: `σ` is a policy at almost every draw of `G`
* `w`: the weight of each move
* `hw`: `w` is measurable
* `hw1`: `w` lies in `[0, 1]` at almost every move
* `x`: the source state

The result is `G.stepAt w σ x (univ) ≤ 1`. -/
theorem stepAt_le_one [WaitWF D] [IsSFiniteKernel G.landKernel] (hG : G.WF)
    {σ : StatePolicy S X ℝ} (hσm : σ.MeasurableIn) (hσ : G.IsPolicyAtDraws σ)
    {w : Move S X → ℝ} (hw : Measurable w) (hw1 : G.UnitWeight w) (x : X) :
    G.stepAt w σ x Set.univ ≤ 1 := by
  have hm : Measurable (Function.uncurry fun (_ : X) (m : Move S X) =>
      ((w m).toNNReal : ℝ≥0∞)) := (hw.real_toNNReal.coe_nnreal_ennreal).comp measurable_snd
  have hset : MeasurableSet {m : Move S X | 0 ≤ w m ∧ w m ≤ 1} :=
    (measurableSet_le measurable_const hw).inter (measurableSet_le hw measurable_const)
  have hle : ∀ᵐ m ∂(G.moveLaw σ x), ((w m).toNNReal : ℝ≥0∞) ≤ 1 := by
    filter_upwards [G.ae_moveLaw_of_forAEMove hσ.onMenu hw1 hset x] with m hm1
    exact_mod_cast Real.toNNReal_le_one.2 hm1.2
  have hpre : G.pre x Set.univ ≤ 1 := by
    have := hG.pre_mass x
    exact prob_le_one
  rw [stepAt, Kernel.map_apply' _ Move.measurable_dst _ MeasurableSet.univ, Set.preimage_univ,
    moveLawAt, Kernel.withDensity_apply' _ hm, Measure.restrict_univ]
  calc ∫⁻ m, ((w m).toNNReal : ℝ≥0∞) ∂(G.moveLaw σ x)
      ≤ ∫⁻ _, 1 ∂(G.moveLaw σ x) := lintegral_mono_ae hle
    _ = G.pre x Set.univ := by rw [lintegral_one, G.moveLaw_univ hG hσm hσ x]
    _ ≤ 1 := hpre

/-- the path law is a Markov kernel, for every fuel

* `S`, `X`, `D`: the signature, the states and the laws of waiting times
* `[MeasurableSpace X]`: the σ-algebra on the states
* `G`: the measurable form
* `[Countable S.E]`, `[Countable S.A]`: countable event types and actions
* `[WaitWF D]`: the well-formedness of the laws of waiting times
* `[IsSFiniteKernel G.landKernel]`: the landing kernel is s-finite
* `hG`: `G` is well formed
* `σ`: the state policy
* `hσm`: the weights of `σ` are measurable
* `hσ`: `σ` is a policy at almost every draw of `G`
* `n`: the fuel, the largest number of moves

The result is `IsMarkovKernel (G.pathLaw σ n)`. -/
theorem isMarkovKernel_pathLaw [WaitWF D] [IsSFiniteKernel G.landKernel] (hG : G.WF)
    {σ : StatePolicy S X ℝ} (hσm : σ.MeasurableIn) (hσ : G.IsPolicyAtDraws σ) (n : ℕ) :
    IsMarkovKernel (G.pathLaw σ n) := by
  induction n with
  | zero =>
    rw [pathLaw]
    infer_instance
  | succ n ih =>
    refine ⟨fun x => ⟨?_⟩⟩
    classical
    rw [pathLaw, Kernel.piecewise_apply]
    split_ifs with hx
    · rw [Kernel.const_apply]
      exact measure_univ
    · have := G.isProbabilityMeasure_moveLaw hG hσm hσ hx
      rw [Kernel.map_apply' _ measurable_cons _ MeasurableSet.univ, Set.preimage_univ,
        Kernel.compProd_apply MeasurableSet.univ]
      simp

/-- the path law is a probability, for every fuel

* `S`, `X`, `D`: the signature, the states and the laws of waiting times
* `[MeasurableSpace X]`: the σ-algebra on the states
* `G`: the measurable form
* `[Countable S.E]`, `[Countable S.A]`: countable event types and actions
* `[WaitWF D]`: the well-formedness of the laws of waiting times
* `[IsSFiniteKernel G.landKernel]`: the landing kernel is s-finite
* `hG`: `G` is well formed
* `σ`: the state policy
* `hσm`: the weights of `σ` are measurable
* `hσ`: `σ` is a policy at almost every draw of `G`
* `n`: the fuel, the largest number of moves
* `x`: the start state

The result is that `G.pathLaw σ n x` is a probability measure. -/
theorem pathLaw_isProb [WaitWF D] [IsSFiniteKernel G.landKernel] (hG : G.WF)
    {σ : StatePolicy S X ℝ} (hσm : σ.MeasurableIn) (hσ : G.IsPolicyAtDraws σ) (n : ℕ) (x : X) :
    IsProbabilityMeasure (G.pathLaw σ n x) :=
  have := G.isMarkovKernel_pathLaw hG hσm hσ n
  inferInstance

end KernelForm

end SafeAgents

section
open SafeAgents
#print axioms KernelForm.isProbabilityMeasure_moveLaw
#print axioms KernelForm.stepAt_le_one
#print axioms KernelForm.pathLaw_isProb
end
