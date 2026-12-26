import SafeAgents.Measurable.Form

/-!
# The finite layer embeds in the measurable layer (task 2.11)

Specification `notes/measurable-layer.md`, Section 3. With the discrete σ-algebra on the states, a
finite form over ℝ is a `KernelForm` with the same type of laws, every weighted list the sum of
the point masses of its denotation (`Meas.toMeasure`).

* `lintegral_toMeasure`, `integral_toMeasure`, `ae_toMeasure_iff`: integrals against a sum of
  point masses are the finite sums (signs: the weights are not negative);
* `EventGameForm.toKernelForm`, and E1 to E5 and E7 to E10 of Section 3.2: well-formedness,
  terminal states, the laws at almost every move against `IsMove`, the law of one move, the
  weighted step law, every linear value and GAC, the measurability of the data and of the lifts;
* `KernelForm.mapLaw`: the change of the type of laws.

E6 (the path law) is stated in `SafeAgents/Measurable/Stated.lean`.
-/

namespace SafeAgents

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

/-! ### Sums of point masses -/

namespace Meas

variable {α β : Type} [MeasurableSpace α] [MeasurableSpace β]

/-- the measure of the zero finite measure is zero

* `α`: the points of the finite measure, a measurable space
* `[MeasurableSpace α]`: the σ-algebra on `α`

The result is the equation `(0 : Meas ℝ α).toMeasure = 0`. -/
@[simp] theorem toMeasure_zero : (0 : Meas ℝ α).toMeasure = 0 := by
  simp [toMeasure, Measure.sum_zero]

/-- the measure of a measurable set is the sum of the weights of its points, a negative weight cut
to 0

* `α`: the points of the finite measure, a measurable space
* `[MeasurableSpace α]`: the σ-algebra on `α`
* `d`: the finite measure of the reference layer, a finitely supported weight on the points
  (`Meas ℝ α`)
* `s`: the set
* `hs`: `s` is measurable

The result is the equation `d.toMeasure s = ∑' a, ENNReal.ofReal (d a) * Measure.dirac a s`. -/
theorem toMeasure_apply (d : Meas ℝ α) {s : Set α} (hs : MeasurableSet s) :
    d.toMeasure s = ∑' a, ENNReal.ofReal (d a) * Measure.dirac a s := by
  simp [toMeasure, Measure.sum_apply _ hs]

omit [MeasurableSpace α] in
/-- a sum over the points weighted by a finite measure is the sum over its support

* `α`: the points of the finite measure, a measurable space
* `d`: the finite measure of the reference layer, a finitely supported weight on the points
  (`Meas ℝ α`)
* `f`: the function summed, with values in `ℝ≥0∞`

The result is the equation `∑' a, ofReal (d a) * f a = ∑ a ∈ d.support, ofReal (d a) * f a`. -/
theorem tsum_ofReal_mul (d : Meas ℝ α) (f : α → ℝ≥0∞) :
    ∑' a, ENNReal.ofReal (d a) * f a = ∑ a ∈ d.support, ENNReal.ofReal (d a) * f a :=
  tsum_eq_sum fun a ha => by simp [Finsupp.notMem_support_iff.1 ha]

/-- the measure of a finite measure of the reference layer is a finite measure

* `α`: the points of the finite measure, a measurable space
* `[MeasurableSpace α]`: the σ-algebra on `α`
* `d`: the finite measure of the reference layer, a finitely supported weight on the points
  (`Meas ℝ α`)

The result is the instance `IsFiniteMeasure d.toMeasure`. -/
instance isFiniteMeasure_toMeasure (d : Meas ℝ α) : IsFiniteMeasure d.toMeasure := by
  refine ⟨?_⟩
  rw [toMeasure_apply _ MeasurableSet.univ]
  simp only [Measure.dirac_apply_of_mem (Set.mem_univ _), mul_one]
  rw [tsum_eq_sum (s := d.support) fun a ha => by simp [Finsupp.notMem_support_iff.1 ha]]
  exact ENNReal.sum_lt_top.2 fun _ _ => ENNReal.ofReal_lt_top

/-- the total mass, for weights that are not negative

* `α`: the points of the finite measure, a measurable space
* `[MeasurableSpace α]`: the σ-algebra on `α`
* `d`: the finite measure of the reference layer, a finitely supported weight on the points
  (`Meas ℝ α`)
* `hd`: the weights of `d` are not negative (`NonNeg d`)

The result is the equation `d.toMeasure Set.univ = ENNReal.ofReal (mass d)`. -/
theorem toMeasure_univ {d : Meas ℝ α} (hd : NonNeg d) :
    d.toMeasure Set.univ = ENNReal.ofReal (mass d) := by
  rw [toMeasure_apply _ MeasurableSet.univ]
  simp only [Measure.dirac_apply_of_mem (Set.mem_univ _), mul_one]
  rw [tsum_eq_sum (s := d.support) fun a ha => by simp [Finsupp.notMem_support_iff.1 ha],
    mass_eq_sum, ENNReal.ofReal_sum_of_nonneg fun a _ => (nonNeg_iff d).1 hd a]

/-- the measure of a probability of the reference layer is a probability measure

* `α`: the points of the finite measure, a measurable space
* `[MeasurableSpace α]`: the σ-algebra on `α`
* `d`: the finite measure of the reference layer, a finitely supported weight on the points
  (`Meas ℝ α`)
* `hd`: `d` is a probability (`IsProb d`: weights not negative, mass 1)

The result is `IsProbabilityMeasure d.toMeasure`. -/
theorem isProbabilityMeasure_toMeasure {d : Meas ℝ α} (hd : IsProb d) :
    IsProbabilityMeasure d.toMeasure :=
  ⟨by rw [toMeasure_univ hd.1, hd.2, ENNReal.ofReal_one]⟩

/-- **integration against a sum of point masses** is the sum over the support

* `α`: the points of the finite measure, a measurable space
* `[MeasurableSpace α]`: the σ-algebra on `α`
* `[MeasurableSingletonClass α]`: the points of `α` are measurable sets
* `d`: the finite measure of the reference layer, a finitely supported weight on the points
  (`Meas ℝ α`)
* `f`: the function integrated, with values in `ℝ≥0∞`

The result is the equation `∫⁻ a, f a ∂d.toMeasure = ∑' a, ENNReal.ofReal (d a) * f a`. -/
theorem lintegral_toMeasure [MeasurableSingletonClass α] (d : Meas ℝ α) (f : α → ℝ≥0∞) :
    ∫⁻ a, f a ∂d.toMeasure = ∑' a, ENNReal.ofReal (d a) * f a := by
  simp only [toMeasure, lintegral_sum_measure, lintegral_smul_measure, lintegral_dirac, smul_eq_mul]

/-- a sum of point masses is the finite sum over the support

* `α`: the points of the finite measure, a measurable space
* `[MeasurableSpace α]`: the σ-algebra on `α`
* `d`: the finite measure of the reference layer, a finitely supported weight on the points
  (`Meas ℝ α`)

The result is the equation
`d.toMeasure = ∑ a ∈ d.support, ENNReal.ofReal (d a) • Measure.dirac a`. -/
theorem toMeasure_eq_sum (d : Meas ℝ α) :
    d.toMeasure = ∑ a ∈ d.support, ENNReal.ofReal (d a) • Measure.dirac a := by
  ext s hs
  rw [toMeasure_apply _ hs, tsum_ofReal_mul]
  simp

/-- the Bochner integral against a sum of point masses with weights that are not negative is the
expectation of the reference layer, for every function

* `α`: the points of the finite measure, a measurable space
* `[MeasurableSpace α]`: the σ-algebra on `α`
* `[MeasurableSingletonClass α]`: the points of `α` are measurable sets
* `V`: the values of the integrand, a real Banach space
* `[NormedAddCommGroup V]`, `[NormedSpace ℝ V]`, `[CompleteSpace V]`: `V` is a real Banach space
* `d`: the finite measure of the reference layer, a finitely supported weight on the points
  (`Meas ℝ α`)
* `hd`: the weights of `d` are not negative (`NonNeg d`)
* `f`: the function integrated

The result is the equation `∫ a, f a ∂d.toMeasure = expect d f`. -/
theorem integral_toMeasure [MeasurableSingletonClass α] {V : Type} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [CompleteSpace V] {d : Meas ℝ α} (hd : NonNeg d) (f : α → V) :
    ∫ a, f a ∂d.toMeasure = expect d f := by
  rw [toMeasure_eq_sum, integral_finsetSum_measure fun a _ =>
    (integrable_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top]
  simp only [integral_smul_measure, integral_dirac, expect, Finsupp.sum]
  exact Finset.sum_congr rfl fun a _ => by rw [ENNReal.toReal_ofReal ((nonNeg_iff d).1 hd a)]

/-- almost everywhere under a sum of point masses with weights that are not negative, on a discrete
space: on the support

* `α`: the points of the finite measure, a measurable space
* `[MeasurableSpace α]`: the σ-algebra on `α`
* `[DiscreteMeasurableSpace α]`: every set of points of `α` is measurable
* `d`: the finite measure of the reference layer, a finitely supported weight on the points
  (`Meas ℝ α`)
* `hd`: the weights of `d` are not negative (`NonNeg d`)
* `P`: the property of the points

The result is the equivalence of `∀ᵐ a ∂d.toMeasure, P a` and `∀ a ∈ d.support, P a`. -/
theorem ae_toMeasure_iff [DiscreteMeasurableSpace α] {d : Meas ℝ α} (hd : NonNeg d)
    {P : α → Prop} : (∀ᵐ a ∂d.toMeasure, P a) ↔ ∀ a ∈ d.support, P a := by
  rw [ae_iff, toMeasure_apply _ MeasurableSet.of_discrete, tsum_eq_zero_iff]
  refine forall_congr' fun a => ?_
  rw [Measure.dirac_apply' _ MeasurableSet.of_discrete, mul_eq_zero, ENNReal.ofReal_eq_zero,
    Finsupp.mem_support_iff]
  have h := (nonNeg_iff d).1 hd a
  by_cases hP : P a
  · rw [Set.indicator_of_notMem (show a ∉ {x | ¬P x} from fun h' => h' hP)]
    simp [hP]
  · rw [Set.indicator_of_mem (show a ∈ {x | ¬P x} from hP), Pi.one_apply]
    simp only [one_ne_zero, or_false, hP, imp_false, not_not]
    exact ⟨fun h' => le_antisymm h' h, fun h' => h'.le⟩

/-- integration against the measure of a point mass is evaluation at the point

* `α`: the points of the finite measure, a measurable space
* `[MeasurableSpace α]`: the σ-algebra on `α`
* `[MeasurableSingletonClass α]`: the points of `α` are measurable sets
* `a`: the point of the point mass
* `f`: the function integrated, with values in `ℝ≥0∞`

The result is the equation `∫⁻ b, f b ∂(pure a).toMeasure = f a`. -/
theorem lintegral_toMeasure_pure [MeasurableSingletonClass α] (a : α) (f : α → ℝ≥0∞) :
    ∫⁻ b, f b ∂(pure a : Meas ℝ α).toMeasure = f a := by
  rw [lintegral_toMeasure, tsum_eq_single a fun b hb => by simp [pure, Ne.symm hb]]
  simp [pure]

/-- **composition**: integration against the sum of point masses of a composition, for weights that
are not negative

* `α`: the points of the finite measure, a measurable space
* `β`: the points of the second measure
* `[MeasurableSpace α]`: the σ-algebra on `α`
* `[MeasurableSpace β]`: the σ-algebra on `β`
* `[MeasurableSingletonClass α]`: the points of `α` are measurable sets
* `[MeasurableSingletonClass β]`: the points of `β` are measurable sets
* `d`: the finite measure of the reference layer, a finitely supported weight on the points
  (`Meas ℝ α`)
* `k`: the finite measure on `β` of each point of `α`
* `hd`: the weights of `d` are not negative (`NonNeg d`)
* `hk`: the weights of `k a` are not negative at every point `a` of the support of `d`
* `f`: the function integrated, with values in `ℝ≥0∞`

The result is the equation
`∫⁻ b, f b ∂(bind d k).toMeasure = ∑' a, ofReal (d a) * ∫⁻ b, f b ∂(k a).toMeasure`. -/
theorem lintegral_toMeasure_bind [MeasurableSingletonClass α] [MeasurableSingletonClass β]
    {d : Meas ℝ α} {k : α → Meas ℝ β} (hd : NonNeg d) (hk : ∀ a ∈ d.support, NonNeg (k a))
    (f : β → ℝ≥0∞) :
    ∫⁻ b, f b ∂(bind d k).toMeasure = ∑' a, ENNReal.ofReal (d a) * ∫⁻ b, f b ∂(k a).toMeasure := by
  simp only [lintegral_toMeasure]
  have h1 : ∀ b, ENNReal.ofReal (bind d k b)
      = ∑ a ∈ d.support, ENNReal.ofReal (d a) * ENNReal.ofReal (k a b) := by
    intro b
    rw [bind_apply, expect, Finsupp.sum, ENNReal.ofReal_sum_of_nonneg]
    · exact Finset.sum_congr rfl fun a _ => by
        rw [smul_eq_mul, ENNReal.ofReal_mul ((nonNeg_iff d).1 hd a)]
    · intro a ha
      exact mul_nonneg ((nonNeg_iff d).1 hd a) ((nonNeg_iff _).1 (hk a ha) b)
  simp_rw [h1, Finset.sum_mul]
  rw [Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable, tsum_ofReal_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← ENNReal.tsum_mul_left]
  exact tsum_congr fun b => by ring

/-- **the image**: integration against the sum of point masses of an image measure, for weights that
are not negative

* `α`: the points of the finite measure, a measurable space
* `β`: the points of the second measure
* `[MeasurableSpace α]`: the σ-algebra on `α`
* `[MeasurableSpace β]`: the σ-algebra on `β`
* `[MeasurableSingletonClass α]`: the points of `α` are measurable sets
* `[MeasurableSingletonClass β]`: the points of `β` are measurable sets
* `g`: the map of the points
* `d`: the finite measure of the reference layer, a finitely supported weight on the points
  (`Meas ℝ α`)
* `hd`: the weights of `d` are not negative (`NonNeg d`)
* `f`: the function integrated, with values in `ℝ≥0∞`

The result is the equation `∫⁻ b, f b ∂(map g d).toMeasure = ∑' a, ofReal (d a) * f (g a)`. -/
theorem lintegral_toMeasure_map [MeasurableSingletonClass α] [MeasurableSingletonClass β]
    (g : α → β) {d : Meas ℝ α} (hd : NonNeg d) (f : β → ℝ≥0∞) :
    ∫⁻ b, f b ∂(map g d).toMeasure = ∑' a, ENNReal.ofReal (d a) * f (g a) := by
  rw [map_eq_bind, lintegral_toMeasure_bind hd fun a _ => (isProb_pure (g a)).1]
  exact tsum_congr fun a => by rw [lintegral_toMeasure_pure]

omit [MeasurableSpace α] in
/-- the weight of a point in a reweighted finite measure is its weight times the factor

* `α`: the points of the finite measure, a measurable space
* `g`: the factor of each point
* `d`: the finite measure of the reference layer, a finitely supported weight on the points
  (`Meas ℝ α`)
* `a`: the point

The result is the equation `reweight g d a = d a * g a`. -/
theorem reweight_apply (g : α → ℝ) (d : Meas ℝ α) (a : α) : reweight g d a = d a * g a := by
  classical
  rw [reweight, bind_apply, expect, Finsupp.sum]
  simp only [Finsupp.single_apply, smul_eq_mul, mul_ite, mul_zero]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [Finsupp.notMem_support_iff.1 h, zero_mul]

omit [MeasurableSpace α] in
/-- reweighting with factors that are not negative keeps the weights not negative

* `α`: the points of the finite measure, a measurable space
* `d`: the finite measure of the reference layer, a finitely supported weight on the points
  (`Meas ℝ α`)
* `hd`: the weights of `d` are not negative (`NonNeg d`)
* `g`: the factor of each point
* `hg`: every factor is not negative

The result is `NonNeg (Meas.reweight g d)`. -/
theorem NonNeg.reweight {d : Meas ℝ α} (hd : NonNeg d) {g : α → ℝ} (hg : ∀ a, 0 ≤ g a) :
    NonNeg (Meas.reweight g d) :=
  (nonNeg_iff _).2 fun a => by rw [reweight_apply]; exact mul_nonneg ((nonNeg_iff d).1 hd a) (hg a)

end Meas

/-- a kernel from a discrete space whose measures are finite is s-finite

* `α`: the source of the kernel, a discrete measurable space
* `β`: the target of the kernel
* `[MeasurableSpace α]`: the σ-algebra on `α`
* `[MeasurableSpace β]`: the σ-algebra on `β`
* `[DiscreteMeasurableSpace α]`: every set of points of `α` is measurable
* `κ`: the kernel
* `h`: every measure `κ a` is finite

The result is `IsSFiniteKernel κ`. -/
theorem isSFiniteKernel_of_discrete {α β : Type} [MeasurableSpace α] [MeasurableSpace β]
    [DiscreteMeasurableSpace α] (κ : Kernel α β) (h : ∀ a, IsFiniteMeasure (κ a)) :
    IsSFiniteKernel κ := by
  let c : α → ℝ≥0∞ := fun a => κ a Set.univ
  let κ₁ : Kernel α β := ⟨fun a => (c a)⁻¹ • κ a, Measurable.of_discrete⟩
  have h1 : IsFiniteKernel κ₁ := by
    refine ⟨⟨1, ENNReal.one_lt_top, fun a => ?_⟩⟩
    show (c a)⁻¹ * κ a Set.univ ≤ 1
    exact ENNReal.inv_mul_le_one _
  have hc : Measurable (Function.uncurry fun (a : α) (_ : β) => c a) :=
    Measurable.of_discrete.comp measurable_fst
  have heq : κ = κ₁.withDensity fun a _ => c a := by
    refine Kernel.ext fun a => ?_
    rw [Kernel.withDensity_apply _ hc, withDensity_const]
    show κ a = c a • (c a)⁻¹ • κ a
    rw [smul_smul]
    by_cases h0 : c a = 0
    · rw [Measure.measure_univ_eq_zero.1 h0, smul_zero]
    · rw [ENNReal.mul_inv_cancel h0 (measure_ne_top _ _), one_smul]
  rw [heq]
  exact Kernel.IsSFiniteKernel.withDensity κ₁ fun a _ => measure_ne_top _ _

/-! ### The embedding -/

namespace EventGameForm

variable {S : GameSig} {X D : Type} [MeasurableSpace X] [DiscreteMeasurableSpace X]
  [Countable S.A]

/-- **the measurable form of a finite form over ℝ**, on the discrete σ-algebra: the same fields,
with the pre-event and landing laws replaced by the sums of the point masses of their denotations
(`Meas.toMeasure`)

* `S`: the signature
* `X`: the states
* `D`: the laws of waiting times
* `[MeasurableSpace X]`: the σ-algebra on the states
* `[DiscreteMeasurableSpace X]`: every set of states is measurable (the discrete σ-algebra)
* `[Countable S.A]`: the actions are countable, so that `X × S.A` is discrete (the landing kernels)
* `G`: the finite form over ℝ to embed

The result is a `KernelForm S X D`. -/
noncomputable def toKernelForm (G : EventGameForm S X ℝ D) : KernelForm S X D where
  info := G.info
  pre := ⟨fun x => (G.pre x).toFinsupp.toMeasure, Measurable.of_discrete⟩
  land e := ⟨fun p => (G.land e p.1 p.2).toFinsupp.toMeasure, Measurable.of_discrete⟩
  hold := G.hold
  wp := G.wp
  rank := G.rank

variable (G : EventGameForm S X ℝ D)

/-- the pre-event kernel of the embedded form is the sum of the point masses of the finite law

* `S`: the signature
* `X`: the states
* `D`: the laws of waiting times
* `[MeasurableSpace X]`: the σ-algebra on the states
* `[DiscreteMeasurableSpace X]`: every set of states is measurable (the discrete σ-algebra)
* `[Countable S.A]`: the actions are countable, so that `X × S.A` is discrete (the landing kernels)
* `G`: the finite form over ℝ
* `x`: the state

The result is the equation `G.toKernelForm.pre x = (G.pre x).toFinsupp.toMeasure`, by definition. -/
@[simp] theorem toKernelForm_pre (x : X) : G.toKernelForm.pre x = (G.pre x).toFinsupp.toMeasure :=
  rfl

/-- the landing kernel of the embedded form is the sum of the point masses of the finite law

* `S`: the signature
* `X`: the states
* `D`: the laws of waiting times
* `[MeasurableSpace X]`: the σ-algebra on the states
* `[DiscreteMeasurableSpace X]`: every set of states is measurable (the discrete σ-algebra)
* `[Countable S.A]`: the actions are countable, so that `X × S.A` is discrete (the landing kernels)
* `G`: the finite form over ℝ
* `e`: the event type
* `y`: the pre-event state
* `a`: the action

The result is the equation `G.toKernelForm.land e (y, a) = (G.land e y a).toFinsupp.toMeasure`, by
definition. -/
@[simp] theorem toKernelForm_land (e : S.E) (y : X) (a : S.A) :
    G.toKernelForm.land e (y, a) = (G.land e y a).toFinsupp.toMeasure := rfl

/-- the menus of the embedded form are those of the finite form

* `S`: the signature
* `X`: the states
* `D`: the laws of waiting times
* `[MeasurableSpace X]`: the σ-algebra on the states
* `[DiscreteMeasurableSpace X]`: every set of states is measurable (the discrete σ-algebra)
* `[Countable S.A]`: the actions are countable, so that `X × S.A` is discrete (the landing kernels)
* `G`: the finite form over ℝ

The result is the equation `G.toKernelForm.menuAt = G.menuAt`, by definition. -/
@[simp] theorem toKernelForm_menuAt : G.toKernelForm.menuAt = G.menuAt := rfl

/-- the pre-event kernel of the embedded form is s-finite

* `S`: the signature
* `X`: the states
* `D`: the laws of waiting times
* `[MeasurableSpace X]`: the σ-algebra on the states
* `[DiscreteMeasurableSpace X]`: every set of states is measurable (the discrete σ-algebra)
* `[Countable S.A]`: the actions are countable, so that `X × S.A` is discrete (the landing kernels)
* `G`: the finite form over ℝ

The result is the instance `IsSFiniteKernel G.toKernelForm.pre`. -/
instance : IsSFiniteKernel G.toKernelForm.pre :=
  isSFiniteKernel_of_discrete _ fun _ => Meas.isFiniteMeasure_toMeasure _

/-- every landing kernel of the embedded form is s-finite

* `S`: the signature
* `X`: the states
* `D`: the laws of waiting times
* `[MeasurableSpace X]`: the σ-algebra on the states
* `[DiscreteMeasurableSpace X]`: every set of states is measurable (the discrete σ-algebra)
* `[Countable S.A]`: the actions are countable, so that `X × S.A` is discrete (the landing kernels)
* `G`: the finite form over ℝ
* `e`: the event type

The result is the instance `IsSFiniteKernel (G.toKernelForm.land e)`. -/
instance (e : S.E) : IsSFiniteKernel (G.toKernelForm.land e) :=
  isSFiniteKernel_of_discrete _ fun _ => Meas.isFiniteMeasure_toMeasure _

omit [MeasurableSpace X] [DiscreteMeasurableSpace X] [Countable S.A] in
/-- at a terminal state the denotation of the pre-event law is zero

* `S`: the signature
* `X`: the states
* `D`: the laws of waiting times
* `G`: the finite form over ℝ
* `x`: the state
* `h`: `x` is terminal in `G`

The result is the equation `(G.pre x).toFinsupp = 0`. -/
theorem toFinsupp_eq_zero_of_isTerminal {x : X} (h : G.isTerminal x = true) :
    (G.pre x).toFinsupp = 0 := by
  have he : (G.pre x).entries = [] := List.isEmpty_iff.1 h
  simp [FinDist.toFinsupp, FinDist.expect, he]

variable [WaitWF D] {G}

/-- **E2: the terminal states agree**

* `S`: the signature
* `X`: the states
* `D`: the laws of waiting times
* `[MeasurableSpace X]`: the σ-algebra on the states
* `[DiscreteMeasurableSpace X]`: every set of states is measurable (the discrete σ-algebra)
* `[Countable S.A]`: the actions are countable, so that `X × S.A` is discrete (the landing kernels)
* `G`: the finite form over ℝ
* `[WaitWF D]`: the well-formedness of the laws of waiting times
* `hG`: `G` is well formed (`G.WF`)
* `x`: the state

The result is the equivalence of `G.toKernelForm.IsTerminal x` and `G.isTerminal x = true`. -/
theorem toKernelForm_isTerminal (hG : G.WF) (x : X) :
    G.toKernelForm.IsTerminal x ↔ G.isTerminal x = true := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rcases hG.pre_mass x with ht | hm
    · exact ht
    · exfalso
      have h1 := Meas.toMeasure_univ (hG.pre_nonneg x).toFinsupp
      rw [FinDist.mass_toFinsupp, hm, ENNReal.ofReal_one] at h1
      have h2 : G.toKernelForm.pre x Set.univ = 0 := by rw [h]; rfl
      rw [toKernelForm_pre, h1] at h2
      exact one_ne_zero h2
  · show (G.pre x).toFinsupp.toMeasure = 0
    rw [G.toFinsupp_eq_zero_of_isTerminal h, Meas.toMeasure_zero]

omit [MeasurableSpace X] [DiscreteMeasurableSpace X] [Countable S.A] in
/-- for a well-formed form, the support of the denotation of a pre-event law is the set of its
charged draws

* `S`: the signature
* `X`: the states
* `D`: the laws of waiting times
* `G`: the finite form over ℝ
* `[WaitWF D]`: the well-formedness of the laws of waiting times
* `hG`: `G` is well formed (`G.WF`)
* `x`: the state
* `p`: the draw, an event type and a pre-event state

The result is the equivalence of `p ∈ (G.pre x).toFinsupp.support` and `(G.pre x).Charges p`. -/
theorem mem_support_pre_iff (hG : G.WF) (x : X) (p : S.E × X) :
    p ∈ (G.pre x).toFinsupp.support ↔ (G.pre x).Charges p :=
  FinDist.mem_support_toFinsupp_iff _ (hG.pre_nonneg x) p

variable [Countable S.E]

/-- **E3: the laws at almost every move are the laws at every move**

* `S`: the signature
* `X`: the states
* `D`: the laws of waiting times
* `[MeasurableSpace X]`: the σ-algebra on the states
* `[DiscreteMeasurableSpace X]`: every set of states is measurable (the discrete σ-algebra)
* `[Countable S.A]`: the actions are countable, so that `X × S.A` is discrete (the landing kernels)
* `G`: the finite form over ℝ
* `[WaitWF D]`: the well-formedness of the laws of waiting times
* `[Countable S.E]`: the event types are countable (the law of one move of the measurable form)
* `hG`: `G` is well formed (`G.WF`)
* `P`: the property of moves

The result is the equivalence of `G.toKernelForm.ForAEMove P` and `∀ m, G.IsMove m → P m`. -/
theorem forAEMove_toKernelForm_iff (hG : G.WF) {P : Move S X → Prop} :
    G.toKernelForm.ForAEMove P ↔ ∀ m, G.IsMove m → P m := by
  have hland : ∀ x p, (G.pre x).Charges p → ∀ a ∈ G.menuAt p.1 p.2,
      (G.land p.1 p.2 a).IsProb := fun x p hp a ha => hG.land_prob x p hp a ha
  constructor
  · intro h m hm
    obtain ⟨hp, ha, hx'⟩ := hm
    have h1 := (Meas.ae_toMeasure_iff (hG.pre_nonneg m.src).toFinsupp).1 (h m.src) (m.e, m.y)
      ((mem_support_pre_iff hG _ _).2 hp) m.a ha
    have hl := hland m.src (m.e, m.y) hp m.a ha
    exact (Meas.ae_toMeasure_iff hl.1.toFinsupp).1 h1 m.dst
      ((FinDist.mem_support_toFinsupp_iff _ hl.1 _).2 hx')
  · intro h x
    show ∀ᵐ p ∂(G.pre x).toFinsupp.toMeasure, _
    rw [Meas.ae_toMeasure_iff (hG.pre_nonneg x).toFinsupp]
    intro p hp a ha
    have hch := (mem_support_pre_iff hG x p).1 hp
    have hl := hland x p hch a ha
    show ∀ᵐ x' ∂(G.land p.1 p.2 a).toFinsupp.toMeasure, _
    rw [Meas.ae_toMeasure_iff hl.1.toFinsupp]
    intro x' hx'
    exact h ⟨x, p.1, p.2, a, x'⟩ ⟨hch, ha, (FinDist.mem_support_toFinsupp_iff _ hl.1 _).1 hx'⟩

/-- **E1: well-formedness carries over**

* `S`: the signature
* `X`: the states
* `D`: the laws of waiting times
* `[MeasurableSpace X]`: the σ-algebra on the states
* `[DiscreteMeasurableSpace X]`: every set of states is measurable (the discrete σ-algebra)
* `[Countable S.A]`: the actions are countable, so that `X × S.A` is discrete (the landing kernels)
* `G`: the finite form over ℝ
* `[WaitWF D]`: the well-formedness of the laws of waiting times
* `[Countable S.E]`: the event types are countable (the law of one move of the measurable form)
* `hG`: `G` is well formed (`G.WF`)

The result is `G.toKernelForm.WF`. -/
theorem toKernelForm_wf (hG : G.WF) : G.toKernelForm.WF := by
  refine ⟨fun x => ?_, fun x => ?_, fun x => ?_, fun x => ?_, ?_, ?_⟩
  · rcases hG.pre_mass x with ht | hm
    · rw [toKernelForm_pre, G.toFinsupp_eq_zero_of_isTerminal ht, Meas.toMeasure_zero]
      infer_instance
    · have := Meas.isProbabilityMeasure_toMeasure
        (FinDist.IsProb.toFinsupp (d := G.pre x) ⟨hG.pre_nonneg x, hm⟩)
      rw [toKernelForm_pre]
      infer_instance
  · rw [toKernelForm_pre, Meas.ae_toMeasure_iff (hG.pre_nonneg x).toFinsupp]
    exact fun p hp => hG.menu_ok x p (FinDist.charges_of_mem_support hp)
  · rw [toKernelForm_pre, Meas.ae_toMeasure_iff (hG.pre_nonneg x).toFinsupp]
    exact fun p hp => hG.chance_forced x p (FinDist.charges_of_mem_support hp)
  · rw [toKernelForm_pre, Meas.ae_toMeasure_iff (hG.pre_nonneg x).toFinsupp]
    intro p hp a ha
    exact Meas.isProbabilityMeasure_toMeasure
      (hG.land_prob x p (FinDist.charges_of_mem_support hp) a ha).toFinsupp
  · exact (forAEMove_toKernelForm_iff hG).2 hG.rank_lt
  · exact (forAEMove_toKernelForm_iff hG).2 hG.hold_wf

omit [Countable S.A] [Countable S.E] in
/-- every state policy is measurable on a discrete space

* `S`: the signature
* `X`: the states
* `[MeasurableSpace X]`: the σ-algebra on the states
* `[DiscreteMeasurableSpace X]`: every set of states is measurable (the discrete σ-algebra)
* `σ`: the state policy

The result is `σ.MeasurableIn`. -/
theorem measurableIn_of_discrete (σ : StatePolicy S X ℝ) : σ.MeasurableIn :=
  fun _ _ => Measurable.of_discrete

/-- **E4: the law of one move** is the sum of the point masses of the finite law

* `S`: the signature
* `X`: the states
* `D`: the laws of waiting times
* `[MeasurableSpace X]`: the σ-algebra on the states
* `[DiscreteMeasurableSpace X]`: every set of states is measurable (the discrete σ-algebra)
* `[Countable S.A]`: the actions are countable, so that `X × S.A` is discrete (the landing kernels)
* `G`: the finite form over ℝ
* `[WaitWF D]`: the well-formedness of the laws of waiting times
* `[Countable S.E]`: the event types are countable (the law of one move of the measurable form)
* `hG`: `G` is well formed (`G.WF`)
* `σ`: the state policy under which the moves are drawn
* `hσ`: `σ` is a policy at the draws of `G` (`StatePolicy.IsPolicyAtDraws`)
* `x`: the state

The result is the equation `G.toKernelForm.moveLaw σ x = (G.moveLaw σ x).toFinsupp.toMeasure`. -/
theorem moveLaw_toKernelForm (hG : G.WF) {σ : StatePolicy S X ℝ} (hσ : σ.IsPolicyAtDraws G)
    (x : X) : G.toKernelForm.moveLaw σ x = (G.moveLaw σ x).toFinsupp.toMeasure := by
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  rw [KernelForm.lintegral_moveLaw _ σ x hf, moveLaw, FinDist.toFinsupp_bind,
    Meas.lintegral_toMeasure_bind (hG.pre_nonneg x).toFinsupp fun p hp =>
      (G.moveInner_isProb hG hσ (FinDist.charges_of_mem_support hp)).toFinsupp.1,
    toKernelForm_pre, Meas.lintegral_toMeasure]
  refine tsum_congr fun p => ?_
  by_cases hp : p ∈ (G.pre x).toFinsupp.support
  · have hch := FinDist.charges_of_mem_support hp
    have hσp := hσ.prob x p hch (hG.menu_ok x p hch).1
    congr 1
    rw [StatePolicy.toKernel_apply (measurableIn_of_discrete σ), FinDist.toFinsupp_bind,
      Meas.lintegral_toMeasure_bind hσp.toFinsupp.1 fun a ha =>
        ((hG.land_prob x p hch a (hσ.onMenu _ _ a (FinDist.charges_of_mem_support ha))).map
          _).toFinsupp.1,
      Meas.lintegral_toMeasure]
    refine tsum_congr fun a => ?_
    by_cases ha : a ∈ (σ p.1 p.2).toFinsupp.support
    · have hl := hG.land_prob x p hch a (hσ.onMenu _ _ a (FinDist.charges_of_mem_support ha))
      rw [FinDist.toFinsupp_map, Meas.lintegral_toMeasure_map _ hl.toFinsupp.1,
        toKernelForm_land, Meas.lintegral_toMeasure]
    · simp [Finsupp.notMem_support_iff.1 ha]
  · simp [Finsupp.notMem_support_iff.1 hp]

/-- **E5: the weighted step law**, for measurable weights that are not negative

* `S`: the signature
* `X`: the states
* `D`: the laws of waiting times
* `[MeasurableSpace X]`: the σ-algebra on the states
* `[DiscreteMeasurableSpace X]`: every set of states is measurable (the discrete σ-algebra)
* `[Countable S.A]`: the actions are countable, so that `X × S.A` is discrete (the landing kernels)
* `G`: the finite form over ℝ
* `[WaitWF D]`: the well-formedness of the laws of waiting times
* `[Countable S.E]`: the event types are countable (the law of one move of the measurable form)
* `hG`: `G` is well formed (`G.WF`)
* `σ`: the state policy under which the moves are drawn
* `hσ`: `σ` is a policy at the draws of `G` (`StatePolicy.IsPolicyAtDraws`)
* `w`: the weight of every move (the discounting)
* `hw`: `w` is measurable
* `hw0`: every weight is not negative
* `x`: the state

The result is the equation `G.toKernelForm.stepAt w σ x = (G.stepAt w σ x).toFinsupp.toMeasure`. -/
theorem stepAt_toKernelForm (hG : G.WF) {σ : StatePolicy S X ℝ} (hσ : σ.IsPolicyAtDraws G)
    {w : Move S X → ℝ} (hw : Measurable w) (hw0 : ∀ m, 0 ≤ w m) (x : X) :
    G.toKernelForm.stepAt w σ x = (G.stepAt w σ x).toFinsupp.toMeasure := by
  have hm : Measurable (Function.uncurry fun (_ : X) (m : Move S X) => ((w m).toNNReal : ℝ≥0∞)) :=
    (hw.real_toNNReal.coe_nnreal_ennreal).comp measurable_snd
  have hd := (G.moveLaw_isSubProb hG hσ x).1.toFinsupp
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  rw [KernelForm.stepAt, Kernel.map_apply _ Move.measurable_dst,
    lintegral_map hf Move.measurable_dst, KernelForm.moveLawAt, Kernel.withDensity_apply _ hm,
    lintegral_withDensity_eq_lintegral_mul _ hw.real_toNNReal.coe_nnreal_ennreal
      (show Measurable fun m : Move S X => f m.dst from hf.comp Move.measurable_dst),
    moveLaw_toKernelForm hG hσ x, Meas.lintegral_toMeasure, EventGameForm.stepAt, moveLawAt,
    FinDist.toFinsupp_map, FinDist.toFinsupp_reweight,
    Meas.lintegral_toMeasure_map _ (hd.reweight hw0)]
  refine tsum_congr fun m => ?_
  rw [Meas.reweight_apply, ENNReal.ofReal_mul ((Meas.nonNeg_iff _).1 hd m), mul_assoc]
  rfl

open Classical in
/-- **E7: every linear metric agrees**, for every real Banach space of values and all real weights,
contributions, factors and continuation values

* `S`: the signature
* `X`: the states
* `D`: the laws of waiting times
* `[MeasurableSpace X]`: the σ-algebra on the states
* `[DiscreteMeasurableSpace X]`: every set of states is measurable (the discrete σ-algebra)
* `[Countable S.A]`: the actions are countable, so that `X × S.A` is discrete (the landing kernels)
* `G`: the finite form over ℝ
* `[WaitWF D]`: the well-formedness of the laws of waiting times
* `[Countable S.E]`: the event types are countable (the law of one move of the measurable form)
* `hG`: `G` is well formed (`G.WF`)
* `σ`: the state policy under which the moves are drawn
* `hσ`: `σ` is a policy at the draws of `G` (`StatePolicy.IsPolicyAtDraws`)
* `V`: the values, a real Banach space
* `[NormedAddCommGroup V]`, `[NormedSpace ℝ V]`, `[CompleteSpace V]`: `V` is a real Banach space
* `w`: the weight of every move (the discounting)
* `cm`: the contribution of every move, a value
* `κ`: the factor with which a move passes on the value of its landing state
* `cont`: the continuation value at terminal states

The result is the equation `G.toKernelForm.linValue w σ cm κ cont = G.linValue w σ cm κ cont`. -/
theorem linValue_toKernelForm (hG : G.WF) {σ : StatePolicy S X ℝ} (hσ : σ.IsPolicyAtDraws G)
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] (w : Move S X → ℝ)
    (cm : Move S X → V) (κ : Move S X → ℝ) (cont : X → V) :
    G.toKernelForm.linValue w σ cm κ cont = G.linValue w σ cm κ cont := by
  have hop : G.toKernelForm.linOp w σ cm κ cont
      = linStep (G.linConst σ (fun m => w m • cm m) cont)
          (G.linKernel σ fun m => w m * κ m).toKern := by
    funext x v
    have hT : (if G.toKernelForm.IsTerminal x then cont x else 0)
        = if G.isTerminal x then cont x else 0 := by
      by_cases h : G.isTerminal x = true
      · simp [(toKernelForm_isTerminal hG x).2 h, h]
      · simp [mt (toKernelForm_isTerminal hG x).1 h, h]
    rw [KernelForm.linOp, hT, moveLaw_toKernelForm hG hσ x,
      Meas.integral_toMeasure (G.moveLaw_isSubProb hG hσ x).1.toFinsupp, FinDist.expect_toFinsupp,
      linStep, linConst, FinKernel.toKern, FinDist.expect_toFinsupp, linKernel,
      FinDist.expect_map, FinDist.expect_reweight]
    simp only [smul_add, FinDist.expect_add_fun, mul_smul, add_assoc]
  unfold KernelForm.linValue EventGameForm.linValue linSolve
  rw [hop]
  rfl

/-- **E8: GAC agrees**, below the start state

* `S`: the signature
* `X`: the states
* `D`: the laws of waiting times
* `[MeasurableSpace X]`: the σ-algebra on the states
* `[DiscreteMeasurableSpace X]`: every set of states is measurable (the discrete σ-algebra)
* `[Countable S.A]`: the actions are countable, so that `X × S.A` is discrete (the landing kernels)
* `G`: the finite form over ℝ
* `[WaitWF D]`: the well-formedness of the laws of waiting times
* `[Countable S.E]`: the event types are countable (the law of one move of the measurable form)
* `hG`: `G` is well formed (`G.WF`)
* `σ`: the state policy under which the moves are drawn
* `hσ`: `σ` is a policy at the draws of `G` (`StatePolicy.IsPolicyAtDraws`)
* `w`: the weight of every move (the discounting)
* `g`: the reach goal, the indicator of its set of states
* `cont`: the continuation value at terminal states

The result is the equation `G.toKernelForm.gacBelow w σ g cont = G.gacBelow w σ g cont`. -/
theorem gacBelow_toKernelForm (hG : G.WF) {σ : StatePolicy S X ℝ} (hσ : σ.IsPolicyAtDraws G)
    (w : Move S X → ℝ) (g : X → Bool) (cont : X → ℝ) :
    G.toKernelForm.gacBelow w σ g cont = G.gacBelow w σ g cont :=
  linValue_toKernelForm hG hσ _ _ _ _

/-- **E8: GAC agrees**

* `S`: the signature
* `X`: the states
* `D`: the laws of waiting times
* `[MeasurableSpace X]`: the σ-algebra on the states
* `[DiscreteMeasurableSpace X]`: every set of states is measurable (the discrete σ-algebra)
* `[Countable S.A]`: the actions are countable, so that `X × S.A` is discrete (the landing kernels)
* `G`: the finite form over ℝ
* `[WaitWF D]`: the well-formedness of the laws of waiting times
* `[Countable S.E]`: the event types are countable (the law of one move of the measurable form)
* `hG`: `G` is well formed (`G.WF`)
* `σ`: the state policy under which the moves are drawn
* `hσ`: `σ` is a policy at the draws of `G` (`StatePolicy.IsPolicyAtDraws`)
* `w`: the weight of every move (the discounting)
* `g`: the reach goal, the indicator of its set of states
* `cont`: the continuation value at terminal states

The result is the equation `G.toKernelForm.gac w σ g cont = G.gac w σ g cont`. -/
theorem gac_toKernelForm (hG : G.WF) {σ : StatePolicy S X ℝ} (hσ : σ.IsPolicyAtDraws G)
    (w : Move S X → ℝ) (g : X → Bool) (cont : X → ℝ) :
    G.toKernelForm.gac w σ g cont = G.gac w σ g cont := by
  funext x
  simp only [KernelForm.gac, EventGameForm.gac, gacBelow_toKernelForm hG hσ]

omit [WaitWF D] [Countable S.E] in
/-- **E9: the data are measurable**, for countable states, events and actions and every σ-algebra on
the laws

* `S`: the signature
* `X`: the states
* `D`: the laws of waiting times
* `[MeasurableSpace X]`: the σ-algebra on the states
* `[DiscreteMeasurableSpace X]`: every set of states is measurable (the discrete σ-algebra)
* `[Countable S.A]`: the actions are countable, so that `X × S.A` is discrete (the landing kernels)
* `[Countable X]`: the states are countable
* `[Countable S.E]`: the event types are countable
* `[MeasurableSpace D]`: any σ-algebra on the laws
* `G`: the finite form over ℝ

The result is `G.toKernelForm.MeasurableData`. -/
theorem toKernelForm_measurableData [Countable X] [Countable S.E] [MeasurableSpace D]
    (G : EventGameForm S X ℝ D) : G.toKernelForm.MeasurableData :=
  ⟨fun _ => Measurable.of_discrete, Measurable.of_discrete, fun _ => Measurable.of_discrete,
    Measurable.of_discrete⟩

omit [WaitWF D] [Countable S.E] in
/-- **E10: every lifted profile is measurable**

* `S`: the signature
* `X`: the states
* `D`: the laws of waiting times
* `[MeasurableSpace X]`: the σ-algebra on the states
* `[DiscreteMeasurableSpace X]`: every set of states is measurable (the discrete σ-algebra)
* `[Countable S.A]`: the actions are countable, so that `X × S.A` is discrete (the landing kernels)
* `G`: the finite form over ℝ
* `π`: the profile

The result is `(G.toKernelForm.lift π).MeasurableIn`. -/
theorem lift_toKernelForm_measurableIn (π : Profile S ℝ) :
    (G.toKernelForm.lift π).MeasurableIn :=
  measurableIn_of_discrete _

end EventGameForm

/-! ### The change of the law type -/

namespace KernelForm

variable {S : GameSig} {X D D' : Type} [MeasurableSpace X]

/-- the form with the laws of the waits mapped by `f`

* `S`: the signature
* `X`: the states
* `D`: the laws of waiting times of `G`
* `D'`: the new type of laws
* `[MeasurableSpace X]`: the σ-algebra on the states
* `G`: the measurable form
* `f`: the map of the laws

The result is the `KernelForm S X D'` with `hold := f ∘ G.hold` and the other fields of `G`. -/
def mapLaw (G : KernelForm S X D) (f : D → D') : KernelForm S X D' := { G with hold := f ∘ G.hold }

/-- the weights of the mapped form are the weights of the composed weighting

* `S`: the signature
* `X`: the states
* `D`: the laws of waiting times of `G`
* `D'`: the new type of laws
* `[MeasurableSpace X]`: the σ-algebra on the states
* `G`: the measurable form
* `f`: the map of the laws
* `δ`: the weight of each new law

The result is the equation `(G.mapLaw f).weight δ = G.weight (δ ∘ f)`, by definition. -/
theorem weight_mapLaw (G : KernelForm S X D) (f : D → D') (δ : D' → ℝ) :
    (G.mapLaw f).weight δ = G.weight (δ ∘ f) := rfl

end KernelForm

end SafeAgents
