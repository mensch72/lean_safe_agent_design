import Mathlib.Probability.Kernel.Composition.Prod
import Trial.GoalFree.WideForm

/-!
# Power without goals: a change of the outcome that nobody steers, for any number of outcomes
(trial, for review)

`Wide.lean` asks for the five axioms where there are finitely many outcomes. The first of them
speaks of a change of the outcome that nobody steers: noise, a coarser description, a loss. Here it
is shown for the metric on all wide prospects.

* `WideProspect.noise`: after the outcome `y` the new outcome has the law `κ y`, and it comes at the
  same time.
* `WideProspect.Ok.power_noise_le`: this does not raise power, for `ζ ≥ 1` and `r ≥ 0`.

**Status**: definitions for review; no `sorry`.
-/

namespace SafeAgents

open MeasureTheory Set ProbabilityTheory

open scoped ENNReal

namespace GoalFree

/-- **The law of a new outcome and the time**: after the old outcome `y` the new one has the law
`κ y`, and the time stays the same.

* `[MeasurableSpace Ω₀]`, `[MeasurableSpace Ω]`: the measurable sets of `Ω₀`; the measurable sets of
  `Ω`
* `Ω₀`, `Ω`: the old and the new outcomes (implicit)
* `κ`: for each old outcome the law of the new one
* `m`: the law of the old outcome and the time

The result is a measure on the pairs of a new outcome and a time. -/
noncomputable def noiseLaw {Ω₀ Ω : Type} [MeasurableSpace Ω₀] [MeasurableSpace Ω]
    (κ : Kernel Ω₀ Ω) (m : Measure (Ω₀ × ℝ)) : Measure (Ω × ℝ) :=
  m.bind (κ.comap Prod.fst measurable_fst ×ₖ Kernel.deterministic Prod.snd measurable_snd)

/-- **A change of the outcome that nobody steers**: after the outcome `y` the new outcome has the
law `κ y`, and it comes at the same time. The volume goes through this change as the chances do.

* `[MeasurableSpace Ω]`: the measurable sets of `Ω`
* `S`: the wide prospect
* `Ω`: the new outcomes (implicit)
* `κ`: for each old outcome the law of the new one

The result is a wide prospect with the same plans. -/
noncomputable def WideProspect.noise (S : WideProspect) {Ω : Type} [MeasurableSpace Ω]
    (κ : Kernel S.Out Ω) : WideProspect where
  Out := Ω
  Opt := S.Opt
  law := fun a => noiseLaw κ (S.law a)
  vol := S.vol.bind κ

section law

variable {Ω₀ Ω : Type} [MeasurableSpace Ω₀] [MeasurableSpace Ω] {κ : Kernel Ω₀ Ω}
  [IsMarkovKernel κ] {m : Measure (Ω₀ × ℝ)}

/-- the integral over the law of the new outcome and the time.

* `Ω₀`, `Ω`: the outcomes before the change, the new outcomes (implicit)
* `[MeasurableSpace Ω₀]`, `[MeasurableSpace Ω]`, `[ProbabilityTheory.IsMarkovKernel κ]`: the
  measurable sets of `Ω₀`; the measurable sets of `Ω`; the laws are probabilities
* `hg`: `Measurable g`
* `κ`: for each old outcome the law of the new one, of mass 1 (implicit)
* `m`: the law of the old outcome and the time (implicit)
* `g`: the integrand (implicit), with `hg`: it is measurable

The result is the equation. -/
theorem lintegral_noiseLaw {g : Ω × ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ p, g p ∂noiseLaw κ m = ∫⁻ p, ∫⁻ z, g (z, p.2) ∂κ p.1 ∂m := by
  unfold noiseLaw
  rw [Measure.lintegral_bind (Kernel.aemeasurable _) hg.aemeasurable]
  refine lintegral_congr fun p => ?_
  rw [Kernel.prod_apply, lintegral_prod _ hg.aemeasurable, Kernel.comap_apply]
  refine lintegral_congr fun z => ?_
  rw [Kernel.deterministic_apply]
  exact lintegral_dirac' _ (hg.comp measurable_prodMk_left)

/-- the chance that the new outcome is in a set and the time in another one.

* `Ω₀`, `Ω`: the outcomes before the change, the new outcomes (implicit)
* `[MeasurableSpace Ω₀]`, `[MeasurableSpace Ω]`, `[ProbabilityTheory.IsMarkovKernel κ]`: the
  measurable sets of `Ω₀`; the measurable sets of `Ω`; the laws are probabilities
* `hB`, `hD`: `MeasurableSet B`; `MeasurableSet D`
* `κ`: for each old outcome the law of the new one, of mass 1 (implicit)
* `m`: the law of the old outcome and the time (implicit)
* `B`: a set of new outcomes (implicit), with `hB`: it is measurable
* `D`: a set of times (implicit), with `hD`: it is measurable

The result is the equation. -/
theorem noiseLaw_prod {B : Set Ω} (hB : MeasurableSet B) {D : Set ℝ} (hD : MeasurableSet D) :
    noiseLaw κ m (B ×ˢ D) = ∫⁻ p in univ ×ˢ D, κ p.1 B ∂m := by
  have hBD : MeasurableSet (B ×ˢ D) := hB.prod hD
  rw [← lintegral_indicator_one hBD, lintegral_noiseLaw (measurable_one.indicator hBD),
    ← lintegral_indicator (MeasurableSet.univ.prod hD)]
  refine lintegral_congr fun p => ?_
  by_cases h : p.2 ∈ D
  · rw [indicator_of_mem (show p ∈ univ ×ˢ D from ⟨mem_univ _, h⟩), ← lintegral_indicator_one hB]
    refine lintegral_congr fun z => ?_
    by_cases hz : z ∈ B <;> simp [h, hz]
  · rw [indicator_of_notMem fun h' : p ∈ univ ×ˢ D => h h'.2]
    simp [h]

/-- the discounted chance of a set of new outcomes.

* `Ω₀`, `Ω`: the outcomes before the change, the new outcomes (implicit)
* `[MeasurableSpace Ω₀]`, `[MeasurableSpace Ω]`, `[ProbabilityTheory.IsMarkovKernel κ]`: the
  measurable sets of `Ω₀`; the measurable sets of `Ω`; the laws are probabilities
* `hB`: `MeasurableSet B`
* `κ`: for each old outcome the law of the new one, of mass 1 (implicit)
* `m`: the law of the old outcome and the time (implicit)
* `r`: the rate
* `B`: a set of new outcomes (implicit), with `hB`: it is measurable

The result is the equation: it is the mean of the chance to come into the set, over the discounted
law of the old outcome. -/
theorem noiseLaw_disc (r : ℝ) {B : Set Ω} (hB : MeasurableSet B) :
    ((noiseLaw κ m).withDensity fun p => ENNReal.ofReal (Real.exp (-(r * p.2)))).map Prod.fst B =
      ∫⁻ y, κ y B ∂(m.withDensity fun p => ENNReal.ofReal (Real.exp (-(r * p.2)))).map
        Prod.fst := by
  have hg : Measurable fun p : Ω₀ × ℝ => ENNReal.ofReal (Real.exp (-(r * p.2))) := by fun_prop
  have hg' : Measurable fun p : Ω × ℝ => ENNReal.ofReal (Real.exp (-(r * p.2))) := by fun_prop
  have hB' : MeasurableSet ((Prod.fst : Ω × ℝ → Ω) ⁻¹' B) := measurable_fst hB
  have hκ : Measurable fun y => κ y B := κ.measurable_coe hB
  have hκ' : Measurable fun p : Ω₀ × ℝ => κ p.1 B := hκ.comp measurable_fst
  rw [Measure.map_apply measurable_fst hB, withDensity_apply _ hB', ← lintegral_indicator hB',
    lintegral_noiseLaw (hg'.indicator hB'), lintegral_map hκ measurable_fst,
    lintegral_withDensity_eq_lintegral_mul _ hg hκ']
  refine lintegral_congr fun p => ?_
  show _ = _ * κ p.1 B
  rw [← setLIntegral_const, ← lintegral_indicator hB]
  refine lintegral_congr fun z => ?_
  by_cases hz : z ∈ B <;> simp [hz]

/-- a set of new outcomes with the volume 0 has the chance 0.

* `Ω₀`, `Ω`: the outcomes before the change, the new outcomes (implicit)
* `[MeasurableSpace Ω₀]`, `[MeasurableSpace Ω]`, `[ProbabilityTheory.IsMarkovKernel κ]`: the
  measurable sets of `Ω₀`; the measurable sets of `Ω`; the laws are probabilities
* `hB`, `h0`: `MeasurableSet B`; `(v.bind ⇑κ) B = 0`
* `hm`: `∀ (B : Set Ω₀), MeasurableSet B → v B = 0 → m (B ×ˢ Set.univ) = 0`
* `κ`: for each old outcome the law of the new one, of mass 1 (implicit)
* `m`: the law of the old outcome and the time (implicit)
* `v`: the volume of the old outcomes (implicit), with `hm`: sets of volume 0 have the chance 0
* `B`: the set of new outcomes (implicit), with `hB`: it is measurable, and `h0`: its volume is 0

The result is the equation. -/
theorem noiseLaw_null {v : Measure Ω₀}
    (hm : ∀ B, MeasurableSet B → v B = 0 → m (B ×ˢ univ) = 0) {B : Set Ω} (hB : MeasurableSet B)
    (h0 : v.bind κ B = 0) : noiseLaw κ m (B ×ˢ univ) = 0 := by
  have hκ : Measurable fun y => κ y B := κ.measurable_coe hB
  have hκ' : Measurable fun p : Ω₀ × ℝ => κ p.1 B := hκ.comp measurable_fst
  rw [Measure.bind_apply hB κ.aemeasurable] at h0
  have h2 : v {y | κ y B ≠ 0} = 0 := (lintegral_eq_zero_iff hκ).1 h0
  have h3 := hm _ (measurableSet_eq_fun hκ measurable_const).compl h2
  rw [noiseLaw_prod hB MeasurableSet.univ, univ_prod_univ, Measure.restrict_univ,
    lintegral_eq_zero_iff hκ', Filter.EventuallyEq, ae_iff]
  refine measure_mono_null (fun p hp => ?_) h3
  exact ⟨hp, mem_univ _⟩

/-- no finite description of the new outcomes gives more than the integral over the old ones.

* `Ω₀`, `Ω`, `ι`: the outcomes before the change, the new outcomes, the cells (implicit)
* `[MeasurableSpace Ω₀]`, `[MeasurableSpace Ω]`, `[ProbabilityTheory.IsMarkovKernel κ]`: the
  measurable sets of `Ω₀`; the measurable sets of `Ω`; the laws are probabilities
* `hζ`, `hF`, `hq`, `hT`: `1 ≤ ζ`; `Measurable F`; `∀ (a : ι), q a ≤ v.withDensity F`;
  `GoalFree.IsCells (v.bind ⇑κ) T`
* `hq'`: `∀ (a : ι) (B : Set Ω), MeasurableSet B → (q' a) B = ∫⁻ (y : Ω₀), (κ y) B ∂q a`
* `ζ`: the exponent (implicit), with `hζ`: it is at least 1
* `κ`: for each old outcome the law of the new one, of mass 1 (implicit)
* `v`: the volume of the old outcomes (implicit)
* `F`: a function on the old outcomes (implicit), with `hF`: it is measurable
* `q`: for each plan the measure of the old outcome (implicit), with `hq`: its density is at most
  `F`
* `q'`: for each plan the measure of the new outcome (implicit), with `hq'`: it comes from `q`
  through `κ`
* `T`: the sets of new outcomes (implicit), with `hT`: they are a finite description

The result is the inequality. -/
theorem sum_cellTerm_noise_le {ζ : ℝ} (hζ : 1 ≤ ζ) {v : Measure Ω₀} {F : Ω₀ → ℝ≥0∞}
    (hF : Measurable F) {ι : Type*} {q : ι → Measure Ω₀} (hq : ∀ a, q a ≤ v.withDensity F)
    {q' : ι → Measure Ω} (hq' : ∀ a B, MeasurableSet B → q' a B = ∫⁻ y, κ y B ∂q a)
    {T : Finset (Set Ω)} (hT : IsCells (v.bind κ) T) :
    ∑ B ∈ T, cellTerm ζ (v.bind κ) q' B ≤ ∫⁻ y, F y ^ ζ ∂v := by
  have hζ0 : 0 < ζ := one_pos.trans_le hζ
  have hκ : ∀ B ∈ T, Measurable fun y => κ y B := fun B hB => κ.measurable_coe (hT.meas B hB)
  -- each set, with the chance to reach it as a weight
  have h1 : ∀ B ∈ T, cellTerm ζ (v.bind κ) q' B ≤ ∫⁻ y, κ y B * F y ^ ζ ∂v := by
    intro B hB
    have hw : v.withDensity (fun y => κ y B) univ = v.bind κ B := by
      rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
        Measure.bind_apply (hT.meas B hB) κ.aemeasurable]
    have h2 : ⨆ a, q' a B ≤ ∫⁻ y, F y ∂v.withDensity (fun y => κ y B) := by
      refine iSup_le fun a => ?_
      rw [lintegral_withDensity_eq_lintegral_mul _ (hκ B hB) hF, hq' a B (hT.meas B hB)]
      refine (lintegral_mono' (hq a) le_rfl).trans ?_
      rw [lintegral_withDensity_eq_lintegral_mul _ hF (hκ B hB)]
      exact le_of_eq (lintegral_congr fun y => mul_comm _ _)
    have h3 := rpow_lintegral_le hζ (w := v.withDensity fun y => κ y B) hF.aemeasurable
      (by rw [hw]; exact hT.pos B hB) (by rw [hw]; exact hT.fin B hB)
    rw [hw, lintegral_withDensity_eq_lintegral_mul _ (hκ B hB) (hF.pow_const ζ)] at h3
    exact (mul_le_mul' le_rfl (ENNReal.rpow_le_rpow h2 hζ0.le)).trans h3
  refine (Finset.sum_le_sum h1).trans ?_
  rw [← lintegral_finsetSum (f := fun B y => κ y B * F y ^ ζ) T
    fun B hB => (hκ B hB).mul (hF.pow_const ζ)]
  refine lintegral_mono fun y => ?_
  rw [← Finset.sum_mul]
  refine (mul_le_mul' (?_ : ∑ B ∈ T, κ y B ≤ 1) le_rfl).trans (le_of_eq (one_mul _))
  rw [← measure_biUnion_finset (f := fun B : Set Ω => B) hT.apart hT.meas]
  exact prob_le_one

end law

namespace WideProspect

variable {S : WideProspect} {ζ r : ℝ} {Ω : Type} [MeasurableSpace Ω] {κ : Kernel S.Out Ω}
  [IsMarkovKernel κ]

/-- after such a change a wide prospect still has the laws, if the new volume can be covered by
countably many sets of finite volume.

* `Ω`: the new outcomes (implicit)
* `[MeasurableSpace Ω]`, `[ProbabilityTheory.IsMarkovKernel κ]`: the measurable sets of `Ω`; the
  laws are probabilities
* `hS`: `S.Ok`
* `S`: the wide prospect (implicit), with `hS`: its laws
* `κ`: for each old outcome the law of the new one, of mass 1 (implicit)
* `h`: countably many sets of finite volume cover the new outcomes

The result is the conjunction of the laws. -/
theorem Ok.noise (hS : S.Ok) (h : SigmaFinite (S.vol.bind κ)) : (S.noise κ).Ok where
  mass := fun a => by
    show noiseLaw κ (S.law a) univ ≤ 1
    rw [← univ_prod_univ, noiseLaw_prod MeasurableSet.univ MeasurableSet.univ]
    simpa using hS.mass a
  later := fun a => by
    show noiseLaw κ (S.law a) (univ ×ˢ Iio 0) = 0
    rw [noiseLaw_prod MeasurableSet.univ measurableSet_Iio,
      Measure.restrict_eq_zero.2 (hS.later a), lintegral_zero_measure]
  sigma := h
  null := fun a B hB h0 => noiseLaw_null (hS.null a) hB h0
  some := by
    obtain ⟨a, ha⟩ := hS.some
    refine ⟨a, fun h0 => ha (Measure.measure_univ_eq_zero.1 ?_)⟩
    have h1 : noiseLaw κ (S.law a) (univ ×ˢ univ) = 0 := by
      have := congrArg (fun μ : Measure (Ω × ℝ) => μ (univ ×ˢ univ)) h0
      exact this
    rw [noiseLaw_prod MeasurableSet.univ MeasurableSet.univ] at h1
    simpa using h1

/-- such a change does not raise the count.

* `Ω`: the new outcomes (implicit)
* `[MeasurableSpace Ω]`, `[ProbabilityTheory.IsMarkovKernel κ]`: the measurable sets of `Ω`; the
  laws are probabilities
* `hS`, `hζ`, `hr`: `S.Ok`; `1 ≤ ζ`; `0 ≤ r`
* `S`: the wide prospect (implicit), with `hS`: its laws
* `κ`: for each old outcome the law of the new one, of mass 1 (implicit)
* `h`: countably many sets of finite volume cover the new outcomes
* `ζ`: the exponent (implicit), with `hζ`: it is at least 1
* `r`: the rate (implicit), with `hr`: it is not negative

The result is the inequality. -/
theorem Ok.value_noise_le (hS : S.Ok) (h : SigmaFinite (S.vol.bind κ)) (hζ : 1 ≤ ζ)
    (hr : 0 ≤ r) : wideValue ζ r (S.noise κ) ≤ wideValue ζ r S := by
  have := hS.sigma
  obtain ⟨f, e, hf, hd, ht⟩ := hS.exists_density hr
  have hF : Measurable fun y => ⨆ n, f (e n) y := Measurable.iSup fun n => hf (e n)
  have hval : wideValue ζ r S = ∫⁻ y, (⨆ n, f (e n) y) ^ ζ ∂S.vol := by
    unfold wideValue
    rw [ht]
    refine lintegral_congr_ae ?_
    filter_upwards [Measure.rnDeriv_withDensity S.vol hF] with y hy
    rw [hy]
  rw [(hS.noise h).value_eq_cells hζ hr, hval]
  have key : ∀ T : Finset (Set Ω), IsCells (S.vol.bind κ) T →
      ∑ B ∈ T, cellTerm ζ (S.vol.bind κ) (fun a => ((noiseLaw κ (S.law a)).withDensity
        fun p => ENNReal.ofReal (Real.exp (-(r * p.2)))).map Prod.fst) B ≤
          ∫⁻ y, (⨆ n, f (e n) y) ^ ζ ∂S.vol := fun T hT =>
    sum_cellTerm_noise_le hζ hF (q := S.disc r)
      (fun a => (le_iSup (fun a => S.disc r a) a).trans (le_of_eq ht))
      (fun a B hB => noiseLaw_disc r hB) hT
  exact iSup₂_le key

/-- **A change of the outcome that nobody steers does not raise power**, for any number of outcomes.

* `Ω`: the new outcomes (implicit)
* `[MeasurableSpace Ω]`, `[ProbabilityTheory.IsMarkovKernel κ]`: the measurable sets of `Ω`; the
  laws are probabilities
* `hS`, `hζ`, `hr`: `S.Ok`; `1 ≤ ζ`; `0 ≤ r`
* `S`: the wide prospect (implicit), with `hS`: its laws
* `κ`: for each old outcome the law of the new one, of mass 1 (implicit)
* `h`: countably many sets of finite volume cover the new outcomes
* `ζ`: the exponent (implicit), with `hζ`: it is at least 1
* `r`: the rate (implicit), with `hr`: it is not negative

The result is the inequality between extended reals. -/
theorem Ok.power_noise_le (hS : S.Ok) (h : SigmaFinite (S.vol.bind κ)) (hζ : 1 ≤ ζ)
    (hr : 0 ≤ r) : widePower ζ r (S.noise κ) ≤ widePower ζ r S := by
  have hc : 0 ≤ 1 / (ζ * Real.log 2) :=
    (one_div_pos.2 (mul_pos (one_pos.trans_le hζ) (Real.log_pos one_lt_two))).le
  unfold widePower
  exact mul_le_mul_of_nonneg_left (ENNReal.log_monotone (hS.value_noise_le h hζ hr))
    (EReal.coe_nonneg.2 hc)

end WideProspect

end GoalFree

end SafeAgents
