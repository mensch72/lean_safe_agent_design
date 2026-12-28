import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Function.SimpleFuncDense
import Mathlib.Topology.UniformSpace.UniformConvergenceTopology

/-!
# Integrals as limits of sums over the cells of a grid

Tools for `WideGrid.lean`, `WideGridLimit.lean` and `WideGridLow.lean`. A *grid* on a space `S` is a
measurable map `r : S → S` with finitely many values: it sends each point to a point that stands for
its cell.
Grids become *finer* if `r_n(z)` tends to `z` uniformly.

* `Tame N u`: `u` is bounded, measurable and continuous at each point outside of `N`.
* `sum_grid`, `sum_grid_mul`: sums over the cells are integrals.
* `tendsto_integral_grid`: if `N` has the volume 0, `u_n` tends to `u` uniformly and the weights
  `k_n(x, z)` tend to `K(x, z)` uniformly, then `∫ k_n(x, z) u_n(r_n(z)) dz` tends to
  `∫ K(x, z) u(z) dz` uniformly in `x`.
* `continuous_integral_mul`: `∫ K(x, z) u(z) dz` is continuous in `x`.
* `tendstoUniformly_iterate`: if one step carries uniform limits over, so do `k` steps.
* `comp_compact`, `tendsto_comp_continuous`, `tendsto_comp_ge`, `tendstoUniformlyOn_comp_ge`:
  continuous functions carry uniform limits over.
* `exists_grids`: on a compact metric space there are ever finer grids.
-/

namespace SafeAgents

open MeasureTheory Filter Set
open scoped Topology

namespace WideGrid

variable {S : Type*} [MeasurableSpace S]

/-- **Bounded, measurable, and continuous outside of a set of exceptions.**

* `S`: the points (implicit)
* `[MeasurableSpace S]`, `[TopologicalSpace S]`: the measurable and the open sets of points
* `N`: the exceptions
* `u`: the function

The result is a proposition, the conjunction of the fields. -/
structure Tame [TopologicalSpace S] (N : Set S) (u : S → ℝ) : Prop where
  /-- it is bounded -/
  bdd : ∃ M, ∀ x, |u x| ≤ M
  /-- it is measurable -/
  meas : Measurable u
  /-- it is continuous at each point outside of `N` -/
  cont : ∀ x ∉ N, ContinuousAt u x

/-- A function that is continuous on a compact space is tame.

* `S`, `[MeasurableSpace S]`, `[TopologicalSpace S]`: as in `Tame` (`S` implicit)
* `[CompactSpace S]`: the space of the states is compact
* `[OpensMeasurableSpace S]`: open sets of states are measurable
* `u`: the function (implicit)
* `hu`: it is continuous
* `N`: the exceptional set

The result is a tame function. -/
theorem Tame.of_continuous [TopologicalSpace S] [CompactSpace S] [OpensMeasurableSpace S]
    {u : S → ℝ} (hu : Continuous u) (N : Set S) : Tame N u := by
  obtain ⟨M, hM⟩ := (isCompact_univ (X := S)).exists_bound_of_continuousOn hu.continuousOn
  exact ⟨⟨M, fun x => hM x (mem_univ x)⟩, hu.measurable, fun x _ => hu.continuousAt⟩

/-- Two tame functions, one on a set and the other one outside of it, are together tame, with the
frontier of the set as exceptions.

* `S`, `[MeasurableSpace S]`, `[TopologicalSpace S]`: as in `Tame` (`S` implicit)
* `T`, `hT`: the set on which the first function counts; it is measurable
* `[DecidablePred fun x ↦ x ∈ T]`: membership in `T` is decidable
* `f`, `g`: the two functions (implicit)
* `hf`, `hg`: they are tame outside of the frontier of `T`

The result is a tame function. -/
theorem Tame.ite [TopologicalSpace S] {T : Set S} (hT : MeasurableSet T)
    [DecidablePred (· ∈ T)] {f g : S → ℝ} (hf : Tame (frontier T) f) (hg : Tame (frontier T) g) :
    Tame (frontier T) fun x => if x ∈ T then f x else g x := by
  obtain ⟨M, hM⟩ := hf.bdd
  obtain ⟨M', hM'⟩ := hg.bdd
  refine ⟨⟨max M M', fun x => ?_⟩, Measurable.ite hT hf.meas hg.meas, fun x hx => ?_⟩
  · by_cases h : x ∈ T
    · simpa only [h, ite_true] using (hM x).trans (le_max_left _ _)
    · simpa only [h, ite_false] using (hM' x).trans (le_max_right _ _)
  · have hx' := hx
    rw [frontier_eq_closure_inter_closure, mem_inter_iff, not_and_or] at hx'
    rcases hx' with hx' | hx'
    · refine (hg.cont x hx).congr (Eventually.mono (isClosed_closure.isOpen_compl.mem_nhds hx')
        fun y hy => (ite_eq_right fun h => hy (subset_closure h)).symm)
    · refine (hf.cont x hx).congr (Eventually.mono (isClosed_closure.isOpen_compl.mem_nhds hx')
        fun y hy => (ite_eq_left (not_not.1 fun h => hy (subset_closure h))).symm)

/-- **An integral of a function that reads its second factor at the cells' points is a sum over the
cells.**

* `S`: the states (implicit)
* `[MeasurableSpace S]`: the sets that have a measure
* `vol`: the measure (implicit)
* `[MeasurableSingletonClass S]`: single states are measurable
* `r`: the grid
* `g`, `hg`: the density; it is integrable
* `φ`: a function of the points of the grid

The result is an equality. -/
theorem sum_grid_mul {vol : Measure S} [MeasurableSingletonClass S] (r : SimpleFunc S S)
    {g : S → ℝ} (hg : Integrable g vol) (φ : S → ℝ) :
    ∫ z, g z * φ (r z) ∂vol = ∑ y ∈ r.range, (∫ z in r ⁻¹' {y}, g z ∂vol) * φ y := by
  have e : ∀ z, g z * φ (r z) =
      ∑ y ∈ r.range, (r ⁻¹' {y}).indicator (fun z => g z * φ y) z := fun z => by
    rw [Finset.sum_eq_single (r z)]
    · exact (indicator_of_mem (show z ∈ r ⁻¹' {r z} from rfl) (fun z' => g z' * φ (r z))).symm
    · exact fun y _ hy => indicator_of_notMem (fun h => hy (by simpa using h.symm)) _
    · exact fun h => absurd (r.mem_range_self z) h
  simp_rw [e]
  rw [integral_finsetSum _ fun y _ => (hg.mul_const (φ y)).indicator (r.measurableSet_fiber y)]
  exact Finset.sum_congr rfl fun y _ => by
    rw [integral_indicator (r.measurableSet_fiber y), integral_mul_const]

/-- **A sum over the cells, weighted by their volumes, is an integral.**

* `S`, `[MeasurableSpace S]`, `vol`, `[MeasurableSingletonClass S]`, `r`, `g`: as in `sum_grid_mul`
* `[MeasureTheory.IsFiniteMeasure vol]`: the measure is finite

The result is an equality. -/
theorem sum_grid {vol : Measure S} [IsFiniteMeasure vol] [MeasurableSingletonClass S]
    (r : SimpleFunc S S) (g : S → ℝ) :
    ∫ z, g (r z) ∂vol = ∑ y ∈ r.range, vol.real (r ⁻¹' {y}) * g y := by
  have e := sum_grid_mul (vol := vol) r (integrable_const (1 : ℝ)) g
  simp only [one_mul, setIntegral_const, smul_eq_mul, mul_one] at e
  exact e

section Limit

variable [TopologicalSpace S] {ι X : Type*} {l : Filter ι}

/-- On ever finer grids the values at the cells' points tend to the function, in the mean.

* `S`, `[MeasurableSpace S]`, `[TopologicalSpace S]`: as in `Tame` (`S` implicit)
* `ι`, `l`: the index and how it runs (implicit)
* `[l.IsCountablyGenerated]`: it runs as in a sequence
* `vol`: the measure (implicit)
* `[MeasureTheory.IsFiniteMeasure vol]`: the measure is finite
* `N`: the exceptional set (implicit)
* `hN`: it has the measure 0
* `r`: the grids (implicit)
* `hr`: the point that stands for a state tends to that state
* `u`, `un`: the function in the limit, and at each index (implicit)
* `hu`, `hun`: `u` is tame, and `un` tends to it uniformly

The result is a limit. -/
theorem tendsto_mean_grid [l.IsCountablyGenerated] {vol : Measure S} [IsFiniteMeasure vol]
    {N : Set S} (hN : vol N = 0) {r : ι → SimpleFunc S S}
    (hr : ∀ z, Tendsto (fun n => r n z) l (𝓝 z)) {u : S → ℝ} (hu : Tame N u) {un : ι → S → ℝ}
    (hun : TendstoUniformly un u l) :
    Tendsto (fun n => ∫ z, |un n (r n z) - u z| ∂vol) l (𝓝 0) := by
  obtain ⟨M, hM⟩ := hu.bdd
  have h0 : ∫ _, (0 : ℝ) ∂vol = 0 := integral_zero _ _
  rw [← h0]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => 1 + M + M)
    (Eventually.of_forall fun n => ?_) ?_ (integrable_const _) ?_
  · exact (((r n).map (un n)).measurable.aestronglyMeasurable.sub
      hu.meas.aestronglyMeasurable).norm
  · refine (Metric.tendstoUniformly_iff.1 hun 1 one_pos).mono fun n hn =>
      Eventually.of_forall fun z => ?_
    have h1 := hn (r n z)
    rw [Real.dist_eq, abs_sub_comm] at h1
    have h2 := hM (r n z)
    have h3 := hM z
    have h4 := abs_sub_abs_le_abs_sub (un n (r n z)) (u (r n z))
    rw [Real.norm_eq_abs, abs_abs]
    exact (abs_sub _ _).trans (by linarith)
  · have hN' : ∀ᵐ z ∂vol, z ∉ N := measure_eq_zero_iff_ae_notMem.1 hN
    filter_upwards [hN'] with z hz
    have h1 : Tendsto (fun n => un n (r n z)) l (𝓝 (u z)) := hun.tendsto_comp (hu.cont z hz) (hr z)
    simpa using (h1.sub_const (u z)).abs

/-- **Integrals as limits of sums over cells, uniformly.**

* `S`, `[MeasurableSpace S]`, `[TopologicalSpace S]`, `ι`, `l`, `[l.IsCountablyGenerated]`, `vol`,
  `[MeasureTheory.IsFiniteMeasure vol]`, `N`, `hN`, `r`, `hr`, `u`, `hu`, `un`, `hun`: as in
  `tendsto_mean_grid`
* `X`: the parameters (implicit)
* `k`, `K`: the densities on the grids and the limit density (implicit)
* `hkm`, `hKm`: they are measurable
* `B`, `hB`: a bound of the density `K`
* `hk`: the densities on the grids tend to `K`, uniformly in the parameter and almost everywhere

The result is a uniform limit. -/
theorem tendsto_integral_grid [l.IsCountablyGenerated] {vol : Measure S} [IsFiniteMeasure vol]
    {N : Set S} (hN : vol N = 0) {r : ι → SimpleFunc S S}
    (hr : ∀ z, Tendsto (fun n => r n z) l (𝓝 z)) {k : ι → X → S → ℝ} {K : X → S → ℝ}
    (hkm : ∀ n x, AEStronglyMeasurable (k n x) vol) (hKm : ∀ x, AEStronglyMeasurable (K x) vol)
    {B : ℝ} (hB : ∀ x z, |K x z| ≤ B)
    (hk : ∀ ε > 0, ∀ᶠ n in l, ∀ x, ∀ᵐ z ∂vol, |k n x z - K x z| ≤ ε) {u : S → ℝ} (hu : Tame N u)
    {un : ι → S → ℝ} (hun : TendstoUniformly un u l) :
    TendstoUniformly (fun n x => ∫ z, k n x z * un n (r n z) ∂vol)
      (fun x => ∫ z, K x z * u z ∂vol) l := by
  obtain ⟨M, hM⟩ := hu.bdd
  rcases isEmpty_or_nonempty S with hS | ⟨⟨z₀⟩⟩
  · have e : ∀ f : S → ℝ, ∫ z, f z ∂vol = 0 := fun f => by
      rw [show f = fun _ => 0 from funext fun z => (hS.false z).elim, integral_zero]
    simp_rw [e]
    exact Metric.tendstoUniformly_iff.2 fun ε hε => Eventually.of_forall fun n x => by
      simpa using hε
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM z₀)
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  have hv : 0 ≤ vol.real univ := measureReal_nonneg
  set e₁ : ℝ := ε / (2 * ((M + 1) * vol.real univ + 1)) with he₁
  have hden : 0 < 2 * ((M + 1) * vol.real univ + 1) := by positivity
  have he₁0 : 0 < e₁ := div_pos hε hden
  have h1 : e₁ * ((M + 1) * vol.real univ) < ε / 2 := by
    have : e₁ * (2 * ((M + 1) * vol.real univ + 1)) = ε := div_mul_cancel₀ _ hden.ne'
    nlinarith
  have hδ := (tendsto_mean_grid hN hr hu hun).const_mul |B|
  rw [mul_zero] at hδ
  filter_upwards [hk e₁ he₁0, Metric.tendstoUniformly_iff.1 hun 1 one_pos,
    hδ.eventually (gt_mem_nhds (half_pos hε))] with n hkn hn hδn x
  have hun' : ∀ z, |un n (r n z)| ≤ M + 1 := fun z => by
    have h2 := hn (r n z)
    rw [Real.dist_eq, abs_sub_comm] at h2
    have h3 := abs_sub_abs_le_abs_sub (un n (r n z)) (u (r n z))
    have h4 := hM (r n z)
    linarith
  have hum : AEStronglyMeasurable (fun z => un n (r n z)) vol :=
    ((r n).map (un n)).measurable.aestronglyMeasurable
  have i1 : Integrable (fun z => k n x z * un n (r n z)) vol := by
    refine Integrable.of_bound ((hkm n x).mul hum) ((|B| + e₁) * (M + 1)) ?_
    filter_upwards [hkn x] with z hz
    rw [Real.norm_eq_abs, abs_mul]
    have h2 := abs_sub_abs_le_abs_sub (k n x z) (K x z)
    have h3 := (hB x z).trans (le_abs_self B)
    exact mul_le_mul (by linarith) (hun' z) (abs_nonneg _) (by positivity)
  have i2 : Integrable (fun z => K x z * u z) vol :=
    Integrable.of_bound ((hKm x).mul hu.meas.aestronglyMeasurable) (|B| * M)
      (Eventually.of_forall fun z => by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul ((hB x z).trans (le_abs_self B)) (hM z) (abs_nonneg _) (abs_nonneg _))
  have i3 : Integrable (fun z => |un n (r n z) - u z|) vol :=
    Integrable.of_bound ((hum.sub hu.meas.aestronglyMeasurable).norm) (M + 1 + M)
      (Eventually.of_forall fun z => by
        rw [Real.norm_eq_abs, abs_abs]
        exact (abs_sub _ _).trans (add_le_add (hun' z) (hM z)))
  rw [dist_comm, Real.dist_eq, ← integral_sub i1 i2]
  have h5 : ‖∫ z, (k n x z * un n (r n z) - K x z * u z) ∂vol‖ ≤
      ∫ z, (e₁ * (M + 1) + |B| * |un n (r n z) - u z|) ∂vol := by
    refine norm_integral_le_of_norm_le ((integrable_const _).add (i3.const_mul _)) ?_
    filter_upwards [hkn x] with z hz
    rw [Real.norm_eq_abs, show k n x z * un n (r n z) - K x z * u z =
      (k n x z - K x z) * un n (r n z) + K x z * (un n (r n z) - u z) from by ring]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul]
      exact mul_le_mul hz (hun' z) (abs_nonneg _) he₁0.le
    · rw [abs_mul]
      exact mul_le_mul_of_nonneg_right ((hB x z).trans (le_abs_self B)) (abs_nonneg _)
  rw [Real.norm_eq_abs, integral_add (integrable_const _) (i3.const_mul _), integral_const,
    integral_const_mul, smul_eq_mul] at h5
  have h6 : vol.real univ * (e₁ * (M + 1)) = e₁ * ((M + 1) * vol.real univ) := by ring
  rw [h6] at h5
  linarith

end Limit

/-- **An integral depends continuously on a parameter.**

* `S`: the states (implicit)
* `[MeasurableSpace S]`: the sets that have a measure
* `X`, `[TopologicalSpace X]`, `[FirstCountableTopology X]`: the space of the parameters
* `vol`: the measure (implicit)
* `[MeasureTheory.IsFiniteMeasure vol]`: the measure is finite
* `K`: the density (implicit)
* `hKm`: it is measurable
* `B`, `hB`: a bound of the density `K`
* `hKc`: it is continuous in the parameter
* `u`, `hu`: the function; it is measurable
* `M`, `hM`: a bound of `u`

The result is a continuity. -/
theorem continuous_integral_mul {X : Type*} [TopologicalSpace X] [FirstCountableTopology X]
    {vol : Measure S} [IsFiniteMeasure vol] {K : X → S → ℝ}
    (hKm : ∀ x, AEStronglyMeasurable (K x) vol) {B : ℝ} (hB : ∀ x z, |K x z| ≤ B)
    (hKc : ∀ z, Continuous fun x => K x z) {u : S → ℝ} (hu : Measurable u) {M : ℝ}
    (hM : ∀ z, |u z| ≤ M) : Continuous fun x => ∫ z, K x z * u z ∂vol := by
  refine continuous_of_dominated (fun x => (hKm x).mul hu.aestronglyMeasurable)
    (bound := fun _ => |B| * M) (fun x => Eventually.of_forall fun z => ?_) (integrable_const _)
    (Eventually.of_forall fun z => (hKc z).mul continuous_const)
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul ((hB x z).trans (le_abs_self B)) (hM z) (abs_nonneg _) (abs_nonneg _)

/-- **If one step carries uniform limits over, so do `k` steps.**

* `X`: the states (implicit)
* `ι`, `l`: the index and how it runs (implicit)
* `F`, `Fn`: one step in the limit, and one step at each index (implicit)
* `C`, `hC`: a class of functions; the step in the limit does not lead out of it
* `hF`: one step carries uniform limits over
* `u`, `hu`: the start; it lies in the class
* `k`: the number of steps

The result says that the iterate lies in the class, and gives a uniform limit. -/
theorem tendstoUniformly_iterate {X ι : Type*} {l : Filter ι} {F : (X → ℝ) → X → ℝ}
    {Fn : ι → (X → ℝ) → X → ℝ} {C : (X → ℝ) → Prop} (hC : ∀ u, C u → C (F u))
    (hF : ∀ u (un : ι → X → ℝ), C u → TendstoUniformly un u l →
      TendstoUniformly (fun n => Fn n (un n)) (F u) l)
    {u : X → ℝ} (hu : C u) (k : ℕ) :
    C (F^[k] u) ∧ TendstoUniformly (fun n => (Fn n)^[k] u) (F^[k] u) l := by
  induction k with
  | zero =>
    exact ⟨hu, Metric.tendstoUniformly_iff.2 fun ε hε => Eventually.of_forall fun n x => by
      simpa using hε⟩
  | succ k ih =>
    simp only [Function.iterate_succ_apply']
    exact ⟨hC _ ih.1, hF _ _ ih.1 ih.2⟩

/-- **A function that is continuous on a compact set carries uniform limits over.**

* `X`: the domain of the functions (implicit)
* `ι`, `l`: the index and how it runs (implicit)
* `E`, `[PseudoMetricSpace E]`: the space of their values
* `g`: the outer function (implicit)
* `s`, `hs`: a set; it is compact
* `hg`: `g` is continuous on it
* `F`, `f`: the functions and their limit (implicit)
* `hF`, `hf`: the values lie in `s`, from some index on
* `h`: the uniform limit

The result is a uniform limit. -/
theorem comp_compact {X ι E : Type*} {l : Filter ι} [PseudoMetricSpace E] {g : E → ℝ}
    {s : Set E} (hs : IsCompact s) (hg : ContinuousOn g s) {F : ι → X → E} {f : X → E}
    (hF : ∀ᶠ n in l, ∀ x, F n x ∈ s) (hf : ∀ x, f x ∈ s) (h : TendstoUniformly F f l) :
    TendstoUniformly (fun n x => g (F n x)) (fun x => g (f x)) l :=
  (hs.uniformContinuousOn_of_continuous hg).comp_tendstoUniformly_eventually hF hf h

/-- Finitely many uniform limits are one uniform limit.

* `X`: the domain of the functions (implicit)
* `ι`, `l`: the index and how it runs (implicit)
* `κ`, `[Fintype κ]`: finitely many components
* `F`, `f`: the functions and their limit (implicit)
* `h`: each component tends uniformly

The result is a uniform limit. -/
theorem tendstoUniformly_pi_real {X ι κ : Type*} [Fintype κ] {l : Filter ι} {F : ι → X → κ → ℝ}
    {f : X → κ → ℝ} (h : ∀ i, TendstoUniformly (fun n x => F n x i) (fun x => f x i) l) :
    TendstoUniformly F f l := by
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  have h1 := eventually_all.2 fun i => Metric.tendstoUniformly_iff.1 (h i) ε hε
  exact h1.mono fun n hn x => (dist_pi_lt_iff hε).2 fun i => hn i x

/-- Functions that are equal in the end have the same uniform limit.

* `X`, `ι`, `l`, `h`: as in `comp_compact`
* `F`, `f`: the functions and their limit (implicit)
* `F'`: other functions (implicit)
* `he`: `F` and `F'` agree from some index on

The result is a uniform limit. -/
theorem tendstoUniformly_congr_real {X ι : Type*} {l : Filter ι} {F F' : ι → X → ℝ} {f : X → ℝ}
    (h : TendstoUniformly F f l) (he : ∀ᶠ n in l, ∀ x, F n x = F' n x) :
    TendstoUniformly F' f l := by
  rw [Metric.tendstoUniformly_iff] at h ⊢
  intro ε hε
  filter_upwards [h ε hε, he] with n h1 h2 x
  rw [← h2 x]
  exact h1 x

/-- **A continuous function of finitely many uniform limits is the uniform limit**, if the limits
are bounded.

* `S`, `[MeasurableSpace S]`, `[TopologicalSpace S]`: as in `Tame` (`S` implicit)
* `ι`, `l`: the index and how it runs (implicit)
* `κ`, `[Fintype κ]`: finitely many components
* `g`, `hg`: the outer function; it is continuous
* `N`: the exceptional set (implicit)
* `f`, `fn`: the components in the limit, and at each index (implicit)
* `hf`: the limits are tame
* `hfn`: each component tends uniformly

The result says that the limit is tame, and gives a uniform limit. -/
theorem tendsto_comp_continuous [TopologicalSpace S] {ι κ : Type*} [Fintype κ] {l : Filter ι}
    {g : (κ → ℝ) → ℝ} (hg : Continuous g) {N : Set S} {f : κ → S → ℝ} {fn : ι → κ → S → ℝ}
    (hf : ∀ i, Tame N (f i)) (hfn : ∀ i, TendstoUniformly (fun n => fn n i) (f i) l) :
    Tame N (fun x => g fun i => f i x) ∧
      TendstoUniformly (fun n x => g fun i => fn n i x) (fun x => g fun i => f i x) l := by
  choose M hM using fun i => (hf i).bdd
  have hbox : IsCompact (Set.pi univ fun i : κ => Icc (-(M i + 1)) (M i + 1)) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  have hin : ∀ x, (fun i => f i x) ∈ Set.pi univ fun i : κ => Icc (-(M i + 1)) (M i + 1) :=
    fun x i _ => by
      have h2 := abs_le.1 (hM i x)
      exact ⟨by linarith, by linarith⟩
  refine ⟨?_, comp_compact hbox hg.continuousOn (F := fun n x i => fn n i x)
    (f := fun x i => f i x) (l := l) ?_ hin (tendstoUniformly_pi_real hfn)⟩
  · obtain ⟨B, hB⟩ := hbox.exists_bound_of_continuousOn hg.continuousOn
    exact ⟨⟨B, fun x => hB _ (hin x)⟩,
      hg.measurable.comp (Measurable.of_eval fun i => (hf i).meas),
      fun x hx => hg.continuousAt.comp (f := fun x i => f i x)
        (continuousAt_pi.2 fun i => (hf i).cont x hx)⟩
  · filter_upwards [eventually_all.2 fun i =>
      Metric.tendstoUniformly_iff.1 (hfn i) 1 one_pos] with n hn x i _
    have h2 := hn i x
    rw [Real.dist_eq] at h2
    have h3 := abs_lt.1 h2
    have h4 := abs_le.1 (hM i x)
    exact ⟨by linarith, by linarith⟩

/-- The same for a function that is continuous where every argument is at least `c`, if all values
are at least `c`.

* `S`, `[MeasurableSpace S]`, `[TopologicalSpace S]`: as in `Tame` (`S` implicit)
* `ι`, `l`: the index and how it runs (implicit)
* `κ`, `[Fintype κ]`: finitely many components
* `c`: a lower bound (implicit)
* `g`, `hg`: the outer function; it is continuous where all components are at least `c`
* `N`: the exceptional set (implicit)
* `f`, `fn`: the components in the limit, and at each index (implicit)
* `hf`: the limits are tame
* `hfn`: each component tends uniformly
* `hc`, `hcn`: all values are at least `c`, from some index on

The result says that the limit is tame, and gives a uniform limit. -/
theorem tendsto_comp_ge [TopologicalSpace S] {ι κ : Type*} [Fintype κ] {l : Filter ι} {c : ℝ}
    {g : (κ → ℝ) → ℝ} (hg : ContinuousOn g {v | ∀ i, c ≤ v i}) {N : Set S} {f : κ → S → ℝ}
    {fn : ι → κ → S → ℝ} (hf : ∀ i, Tame N (f i))
    (hfn : ∀ i, TendstoUniformly (fun n => fn n i) (f i) l) (hc : ∀ i x, c ≤ f i x)
    (hcn : ∀ᶠ n in l, ∀ i x, c ≤ fn n i x) :
    Tame N (fun x => g fun i => f i x) ∧
      TendstoUniformly (fun n x => g fun i => fn n i x) (fun x => g fun i => f i x) l := by
  have hg' : Continuous fun v : κ → ℝ => g fun i => max c (v i) :=
    hg.comp_continuous (continuous_pi fun i => continuous_const.max (continuous_apply i))
      fun v i => le_max_left _ _
  have e : ∀ x, (g fun i => max c (f i x)) = g fun i => f i x := fun x => by
    congr 1
    exact funext fun i => max_eq_right (hc i x)
  obtain ⟨h1, h2⟩ := tendsto_comp_continuous hg' hf hfn
  simp only [e] at h1 h2
  refine ⟨h1, tendstoUniformly_congr_real h2 (hcn.mono fun n hn x => ?_)⟩
  congr 1
  exact funext fun i => max_eq_right (hn i x)

omit [MeasurableSpace S] in
/-- A uniform limit outside of a set, and the same function on it.

* `S`: the states (implicit)
* `ι`, `l`: the index and how it runs (implicit)
* `T`: the set on which `f` counts (implicit)
* `[DecidablePred fun x ↦ x ∈ T]`: membership in `T` is decidable
* `f`: the values on `T`
* `g`, `gn`: the function elsewhere, and those that tend to it (implicit)
* `h`: the uniform limit

The result is a uniform limit. -/
theorem tendstoUniformly_ite {ι : Type*} {l : Filter ι} {T : Set S} [DecidablePred (· ∈ T)]
    (f : S → ℝ) {g : S → ℝ} {gn : ι → S → ℝ} (h : TendstoUniformly gn g l) :
    TendstoUniformly (fun n x => if x ∈ T then f x else gn n x)
      (fun x => if x ∈ T then f x else g x) l := by
  rw [Metric.tendstoUniformly_iff] at h ⊢
  intro ε hε
  filter_upwards [h ε hε] with n hn x
  split_ifs
  · rwa [dist_self]
  · exact hn x

/-- The same outside of a set, for functions that are at least `c` there.

* `S`, `[MeasurableSpace S]`, `[TopologicalSpace S]`, `ι`, `κ`, `[Fintype κ]`, `l`, `c`, `g`, `hg`,
  `f`, `fn`, `hfn`: as in `tendsto_comp_ge`
* `T`, `hT`: the set that is left out; it is measurable
* `hf`: the limits are tame outside of the frontier of `T`
* `hc`, `hcn`: the values outside of `T` are at least `c`, from some index on

The result is a uniform limit outside of `T`. -/
theorem tendstoUniformlyOn_comp_ge [TopologicalSpace S] {ι κ : Type*} [Fintype κ] {l : Filter ι}
    {c : ℝ} {g : (κ → ℝ) → ℝ} (hg : ContinuousOn g {v | ∀ i, c ≤ v i}) {T : Set S}
    (hT : MeasurableSet T) {f : κ → S → ℝ} {fn : ι → κ → S → ℝ}
    (hf : ∀ i, Tame (frontier T) (f i)) (hfn : ∀ i, TendstoUniformly (fun n => fn n i) (f i) l)
    (hc : ∀ i, ∀ x ∉ T, c ≤ f i x) (hcn : ∀ᶠ n in l, ∀ i, ∀ x ∉ T, c ≤ fn n i x) :
    TendstoUniformlyOn (fun n x => g fun i => fn n i x) (fun x => g fun i => f i x) l Tᶜ := by
  classical
  have hconst : Tame (frontier T) fun _ : S => c :=
    ⟨⟨|c|, fun _ => le_rfl⟩, measurable_const, fun _ _ => continuousAt_const⟩
  have h1 := (tendsto_comp_ge hg (f := fun i x => if x ∈ T then c else f i x)
    (fn := fun n i x => if x ∈ T then c else fn n i x) (fun i => Tame.ite hT hconst (hf i))
    (fun i => tendstoUniformly_ite (fun _ => c) (hfn i)) (fun i x => ?_)
    (hcn.mono fun n hn i x => ?_)).2
  · rw [Metric.tendstoUniformly_iff] at h1
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [h1 ε hε] with n hn x hx
    have h2 := hn x
    simpa only [ite_eq_right (show x ∉ T from hx)] using h2
  · split_ifs with hx
    · exact le_rfl
    · exact hc i x hx
  · split_ifs with hx
    · exact le_rfl
    · exact hn i x hx

omit [MeasurableSpace S] in
/-- A positive continuous function on a compact space stays away from 0.

* `S`: the space (implicit)
* `[TopologicalSpace S]`, `[CompactSpace S]`: it is compact
* `f`, `hf`, `h0`: the function (implicit); it is continuous and positive

The result is an existence. -/
theorem exists_pos_le [TopologicalSpace S] [CompactSpace S] {f : S → ℝ} (hf : Continuous f)
    (h0 : ∀ x, 0 < f x) : ∃ c, 0 < c ∧ ∀ x, c ≤ f x := by
  rcases isEmpty_or_nonempty S with hS | hS
  · exact ⟨1, one_pos, fun x => (hS.false x).elim⟩
  · obtain ⟨x₀, -, hx₀⟩ := isCompact_univ.exists_isMinOn univ_nonempty hf.continuousOn
    exact ⟨f x₀, h0 x₀, fun x => hx₀ (mem_univ x)⟩

/-- **On a compact metric space there are ever finer grids.**

* `[PseudoMetricSpace S]`, `[CompactSpace S]`: the states form a compact metric space
* `S`, `[MeasurableSpace S]`, `[OpensMeasurableSpace S]`, `[Nonempty S]`: the states, at least one;
  open sets of states are measurable

The result is a sequence of grids. -/
theorem exists_grids [PseudoMetricSpace S] [CompactSpace S] [OpensMeasurableSpace S]
    [Nonempty S] : ∃ r : ℕ → SimpleFunc S S, TendstoUniformly (fun n z => r n z) id atTop := by
  refine ⟨SimpleFunc.nearestPt (TopologicalSpace.denseSeq S), ?_⟩
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  have hcov : (univ : Set S) ⊆ ⋃ n, Metric.ball (TopologicalSpace.denseSeq S n) ε := fun x _ => by
    obtain ⟨n, hn⟩ := (TopologicalSpace.denseRange_denseSeq S).exists_mem_open
      Metric.isOpen_ball ⟨x, Metric.mem_ball_self hε⟩
    exact mem_iUnion.2 ⟨n, Metric.mem_ball_comm.1 hn⟩
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover _ (fun _ => Metric.isOpen_ball) hcov
  filter_upwards [eventually_ge_atTop (t.sup id)] with n hn x
  obtain ⟨i, hi⟩ := mem_iUnion.1 (ht (mem_univ x))
  obtain ⟨hit, hxi⟩ := mem_iUnion.1 hi
  have h1 := SimpleFunc.edist_nearestPt_le (TopologicalSpace.denseSeq S) x
    ((Finset.le_sup (f := id) hit).trans hn)
  rw [id, dist_comm]
  rw [edist_dist, edist_dist, ENNReal.ofReal_le_ofReal_iff dist_nonneg] at h1
  exact h1.trans_lt (Metric.mem_ball'.1 hxi)

end WideGrid

end SafeAgents
