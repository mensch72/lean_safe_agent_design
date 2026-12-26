import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import Trial.GoalFree.WideNoise

/-!
# Power without goals: the constructions for any number of outcomes (trial, for review)

`Prospects.lean` has four constructions on prospects with finitely many outcomes: two unrelated
prospects one after the other, a lot that is seen, a choice between two prospects, and a fair lot in
the place of this choice. Here they are for wide prospects (`Wide.lean`), so with any set of
outcomes, together with their laws and with the best discounted chance after each of them.

* `WideProspect.andThen`, `.lot`, `.choice`, `.coin`: the constructions.
* `discLaw`: the discounted law of the outcome, for any joint law of the outcome and the time.
* `WideProspect.Ok.top_andThen`, `.top_lot`, `.top_choice`, `.top_coin`: the best discounted chance.

**Status**: definitions for review; no `sorry`.
-/

namespace SafeAgents

open MeasureTheory Set ProbabilityTheory

open scoped ENNReal

namespace GoalFree

/-! ### The constructions -/

/-- **The joint law of two outcomes, one after the other, and of the sum of their times.**

* `[MeasurableSpace Ω]`, `[MeasurableSpace Ω']`: the measurable sets of `Ω`; the measurable sets of
  `Ω'`
* `Ω`, `Ω'`: the first and the second outcomes (implicit)
* `μ`: the law of the first outcome and its time
* `κ`: for each first outcome and time the law of the second outcome and of the time that it takes

The result is a measure on the pairs of outcomes and the times. -/
noncomputable def thenLaw {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (μ : Measure (Ω × ℝ)) (κ : Kernel (Ω × ℝ) (Ω' × ℝ)) : Measure ((Ω × Ω') × ℝ) :=
  (μ ⊗ₘ κ).map fun x => ((x.1.1, x.2.1), x.1.2 + x.2.2)

namespace WideProspect

/-- **Two unrelated prospects, one after the other.** The second one begins when the outcome of the
first has come, and the plan for it may depend on this outcome. If nothing comes of one of them,
then nothing comes of the whole.

* `S`: the first wide prospect
* `T`: the second one

The result is a wide prospect: its outcomes are pairs, whose volume is the product of the volumes;
the time is the sum of the two times; a plan is one for `S` together with one for `T` after each
outcome of `S`, such that the law of the second outcome depends measurably on the first one. -/
noncomputable def andThen (S T : WideProspect) : WideProspect where
  Out := S.Out × T.Out
  Opt := S.Opt × {f : S.Out → T.Opt // Measurable fun y => T.law (f y)}
  ne := ⟨(Classical.arbitrary _, ⟨fun _ => Classical.arbitrary _, measurable_const⟩)⟩
  law := fun a => thenLaw (S.law a.1) ⟨fun p => T.law (a.2.1 p.1), a.2.2.comp measurable_fst⟩
  vol := S.vol.prod T.vol

/-- **A lot decides which of several wide prospects arises, and the human sees its result** before
the plan is made. The result of the lot is a part of the outcome; the results share the volumes in
proportion to their chances.

* `[Fintype C]`: `C` is finite
* `C`: the results of the lot, finitely many (implicit)
* `γ`: the chance of each result
* `S`: the wide prospect after each result

The result is a wide prospect; a plan is one for each result. -/
noncomputable def lot {C : Type} [Fintype C] (γ : C → ℝ) (S : C → WideProspect) :
    WideProspect where
  Out := Σ c, (S c).Out
  Opt := ∀ c, (S c).Opt
  law := fun f => ∑ c, ENNReal.ofReal (γ c) • ((S c).law (f c)).map fun p => (⟨c, p.1⟩, p.2)
  vol := ∑ c, ENNReal.ofReal (γ c) • (S c).vol.map (Sigma.mk c)

/-- **The choice between two separate wide prospects**: the human picks one of them, and a plan in
it.

* `S`, `T`: the two wide prospects

The result is a wide prospect; its outcomes are those of the first and those of the second. -/
noncomputable def choice (S T : WideProspect) : WideProspect where
  Out := S.Out ⊕ T.Out
  Opt := S.Opt ⊕ T.Opt
  law := Sum.elim (fun a => (S.law a).map fun p => (Sum.inl p.1, p.2))
    fun b => (T.law b).map fun p => (Sum.inr p.1, p.2)
  vol := S.vol.map Sum.inl + T.vol.map Sum.inr

/-- **A fair lot in the place of this choice**: it decides which of the two wide prospects arises,
and the human sees the result before the plan is made. The outcomes and their volume are those of
the choice.

* `S`, `T`: the two wide prospects

The result is a wide prospect; a plan is one for each of the two. -/
noncomputable def coin (S T : WideProspect) : WideProspect where
  Out := S.Out ⊕ T.Out
  Opt := S.Opt × T.Opt
  law := fun a => ENNReal.ofReal (1 / 2) • ((S.law a.1).map fun p => (Sum.inl p.1, p.2)) +
    ENNReal.ofReal (1 / 2) • ((T.law a.2).map fun p => (Sum.inr p.1, p.2))
  vol := S.vol.map Sum.inl + T.vol.map Sum.inr

end WideProspect

/-! ### The discounted law of the outcome -/

section disc

variable {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']

/-- **The discounted law of the outcome**: a set of outcomes has the mean of `e^(−r D)` on the event
that the outcome is in the set, where `D` is the time.

* `Ω`: the outcomes, finitely many (implicit)
* `[MeasurableSpace Ω]`: the measurable sets of `Ω`
* `r`: the rate at which later outcomes count less
* `μ`: the joint law of the outcome and the time

The result is a measure on the outcomes; for the law of a plan it is `WideProspect.disc`. -/
noncomputable def discLaw (r : ℝ) (μ : Measure (Ω × ℝ)) : Measure Ω :=
  (μ.withDensity fun p => ENNReal.ofReal (Real.exp (-(r * p.2)))).map Prod.fst

/-- The integral over the discounted law: each time `t` counts `exp (-(r * t))`.

* `Ω`: the outcomes, finitely many (implicit)
* `[MeasurableSpace Ω]`: the measurable sets of `Ω`
* `hg`: `Measurable g`
* `r`: the rate
* `μ`: the measure of the outcome and the time
* `g`: the integrand (implicit), with `hg`: it is measurable

The result is the equation. -/
theorem lintegral_discLaw (r : ℝ) (μ : Measure (Ω × ℝ)) {g : Ω → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ y, g y ∂discLaw r μ = ∫⁻ p, ENNReal.ofReal (Real.exp (-(r * p.2))) * g p.1 ∂μ := by
  have he : Measurable fun p : Ω × ℝ => ENNReal.ofReal (Real.exp (-(r * p.2))) := by fun_prop
  have hg' : Measurable fun p : Ω × ℝ => g p.1 := hg.comp measurable_fst
  unfold discLaw
  rw [lintegral_map hg measurable_fst, lintegral_withDensity_eq_lintegral_mul _ he hg']
  rfl

/-- The discounted chance of a set of outcomes, as one integral.

* `Ω`: the outcomes, finitely many (implicit)
* `[MeasurableSpace Ω]`: the measurable sets of `Ω`
* `hB`: `MeasurableSet B`
* `r`: the rate
* `μ`: the measure of the outcome and the time
* `B`: the set of outcomes (implicit), with `hB`: it is measurable

The result is the equation. -/
theorem discLaw_apply (r : ℝ) (μ : Measure (Ω × ℝ)) {B : Set Ω} (hB : MeasurableSet B) :
    discLaw r μ B = ∫⁻ p, ENNReal.ofReal (Real.exp (-(r * p.2))) * B.indicator 1 p.1 ∂μ := by
  rw [← lintegral_indicator_one hB, lintegral_discLaw r μ (measurable_one.indicator hB)]

/-- Without a discount this is the chance of the set at any time.

* `Ω`: the outcomes, finitely many (implicit)
* `[MeasurableSpace Ω]`: the measurable sets of `Ω`
* `hB`: `MeasurableSet B`
* `μ`: the measure of the outcome and the time
* `B`: the set of outcomes (implicit), with `hB`: it is measurable

The result is the equation. -/
theorem discLaw_zero (μ : Measure (Ω × ℝ)) {B : Set Ω} (hB : MeasurableSet B) :
    discLaw 0 μ B = μ (B ×ˢ univ) := by
  rw [discLaw_apply 0 μ hB, ← lintegral_indicator_one (hB.prod MeasurableSet.univ)]
  refine lintegral_congr fun p => ?_
  rw [zero_mul, neg_zero, Real.exp_zero, ENNReal.ofReal_one, one_mul]
  by_cases h : p.1 ∈ B <;> simp [h]

/-- Other names for the outcomes change nothing else.

* `Ω`, `Ω'`: the outcomes, finitely many; the new outcomes (implicit)
* `[MeasurableSpace Ω]`, `[MeasurableSpace Ω']`: the measurable sets of `Ω`; the measurable sets of
  `Ω'`
* `hi`: `Measurable i`
* `r`: the rate
* `μ`: the measure of the outcome and the time
* `i`: the new name of each outcome (implicit), with `hi`: this map is measurable

The result is the equation. -/
theorem discLaw_map (r : ℝ) (μ : Measure (Ω × ℝ)) {i : Ω → Ω'} (hi : Measurable i) :
    discLaw r (μ.map fun p => (i p.1, p.2)) = (discLaw r μ).map i := by
  have hG : Measurable fun p : Ω × ℝ => (i p.1, p.2) :=
    (hi.comp measurable_fst).prodMk measurable_snd
  refine Measure.ext_of_lintegral _ fun g hg => ?_
  have he : Measurable fun p : Ω' × ℝ => ENNReal.ofReal (Real.exp (-(r * p.2))) * g p.1 := by
    fun_prop
  have hg' : Measurable fun y => g (i y) := hg.comp hi
  rw [lintegral_discLaw r _ hg, lintegral_map he hG, lintegral_map hg hi,
    lintegral_discLaw r μ hg']

/-- The discounted laws of a sum add up.

* `Ω`: the outcomes, finitely many (implicit)
* `[MeasurableSpace Ω]`: the measurable sets of `Ω`
* `r`: the rate
* `μ`, `ν`: the measures of the outcome and the time

The result is the equation. -/
theorem discLaw_add (r : ℝ) (μ ν : Measure (Ω × ℝ)) :
    discLaw r (μ + ν) = discLaw r μ + discLaw r ν := by
  unfold discLaw
  rw [withDensity_add_measure, Measure.map_add _ _ measurable_fst]

/-- A factor stays a factor.

* `Ω`: the outcomes, finitely many (implicit)
* `[MeasurableSpace Ω]`: the measurable sets of `Ω`
* `r`: the rate
* `c`: the factor
* `μ`: the measure of the outcome and the time

The result is the equation. -/
theorem discLaw_smul (r : ℝ) (c : ℝ≥0∞) (μ : Measure (Ω × ℝ)) :
    discLaw r (c • μ) = c • discLaw r μ := by
  unfold discLaw
  rw [withDensity_smul_measure, Measure.map_smul _ measurable_fst.aemeasurable]

/-- The discounted laws of a finite sum add up.

* `Ω`, `ι`: the outcomes, finitely many; the indices (implicit)
* `[MeasurableSpace Ω]`: the measurable sets of `Ω`
* `r`: the rate
* `s`: the finite set of indices
* `μ`: for each index the measure of the outcome and the time

The result is the equation. -/
theorem discLaw_sum (r : ℝ) {ι : Type} (s : Finset ι) (μ : ι → Measure (Ω × ℝ)) :
    discLaw r (∑ i ∈ s, μ i) = ∑ i ∈ s, discLaw r (μ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [discLaw]
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, discLaw_add, ih]

/-- **Sooner and surer is no less, also after the discount.**

* `Ω`: the outcomes, finitely many (implicit)
* `[MeasurableSpace Ω]`: the measurable sets of `Ω`
* `hr`: `0 ≤ r`
* `h`: `∀ (B : Set Ω), MeasurableSet B → ∀ (t : ℝ), μ (B ×ˢ Set.Iic t) ≤ ν (B ×ˢ Set.Iic t)`
* `r`: the rate (implicit), with `hr`: it is not negative
* `μ`, `ν`: the two measures (implicit), with `h`: the second gives every set of outcomes at least
  the chance of the first by each time

The result is the inequality. -/
theorem discLaw_mono {r : ℝ} (hr : 0 ≤ r) {μ ν : Measure (Ω × ℝ)}
    (h : ∀ B, MeasurableSet B → ∀ t, μ (B ×ˢ Iic t) ≤ ν (B ×ˢ Iic t)) :
    discLaw r μ ≤ discLaw r ν := by
  refine Measure.le_iff.2 fun B hB => ?_
  have e : ∀ m : Measure (Ω × ℝ),
      discLaw r m B = meanDisc r ((m.restrict (B ×ˢ univ)).map Prod.snd) := fun m => by
    unfold discLaw
    rw [Measure.map_apply measurable_fst hB, withDensity_apply _ (measurable_fst hB), ← prod_univ]
    unfold meanDisc
    rw [lintegral_map (measurable_disc r) measurable_snd]
  have e' : ∀ (m : Measure (Ω × ℝ)) (t : ℝ),
      (m.restrict (B ×ˢ univ)).map Prod.snd (Iic t) = m (B ×ˢ Iic t) := fun m t => by
    rw [Measure.map_apply measurable_snd measurableSet_Iic,
      Measure.restrict_apply (measurable_snd measurableSet_Iic)]
    congr 1
    ext p
    simp [and_comm]
  rw [e, e]
  exact meanDisc_mono hr fun t => by rw [e', e']; exact h B hB t

/-- What is not reached at any time is not reached under a discount.

* `Ω`: the outcomes, finitely many (implicit)
* `[MeasurableSpace Ω]`: the measurable sets of `Ω`
* `r`: the rate
* `μ`: the measure of the outcome and the time

The result is that the discounted law has every null set of the law without a discount. -/
theorem discLaw_ac (r : ℝ) (μ : Measure (Ω × ℝ)) : discLaw r μ ≪ discLaw 0 μ := by
  refine Measure.AbsolutelyContinuous.mk fun B hB h0 => ?_
  rw [discLaw_zero μ hB] at h0
  unfold discLaw
  rw [Measure.map_apply measurable_fst hB, withDensity_apply _ (measurable_fst hB), ← prod_univ,
    Measure.restrict_eq_zero.2 h0, lintegral_zero_measure]

/-- **The integral over two outcomes, one after the other**: the times add up, so the discounts
multiply.

* `Ω`, `Ω'`: the outcomes, finitely many; the new outcomes (implicit)
* `[MeasurableSpace Ω]`, `[MeasurableSpace Ω']`, `[MeasureTheory.SFinite μ]`,
  `[ProbabilityTheory.IsSFiniteKernel κ]`: the measurable sets of `Ω`; the measurable sets of `Ω'`;
  the measure is a sum of finite ones; the kernel is a sum of finite ones
* `hg`: `Measurable g`
* `μ`: the measure of the outcome and the time
* `κ`: for each outcome and time the measure of the next outcome and its time
* `r`: the rate
* `g`: the integrand (implicit), with `hg`: it is measurable

The result is the equation. -/
theorem lintegral_discLaw_then (μ : Measure (Ω × ℝ)) [SFinite μ] (κ : Kernel (Ω × ℝ) (Ω' × ℝ))
    [IsSFiniteKernel κ] (r : ℝ) {g : Ω × Ω' → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ z, g z ∂discLaw r (thenLaw μ κ) = ∫⁻ p, ENNReal.ofReal (Real.exp (-(r * p.2))) *
      ∫⁻ z, g (p.1, z) ∂discLaw r (κ p) ∂μ := by
  have hG : Measurable fun x : (Ω × ℝ) × Ω' × ℝ => ((x.1.1, x.2.1), x.1.2 + x.2.2) := by
    fun_prop
  have he : Measurable fun x : (Ω × Ω') × ℝ =>
      ENNReal.ofReal (Real.exp (-(r * x.2))) * g x.1 := by fun_prop
  have he' : Measurable fun x : (Ω × ℝ) × Ω' × ℝ =>
      ENNReal.ofReal (Real.exp (-(r * (x.1.2 + x.2.2)))) * g (x.1.1, x.2.1) := by fun_prop
  unfold thenLaw
  rw [lintegral_discLaw r _ hg, lintegral_map he hG, Measure.lintegral_compProd he']
  refine lintegral_congr fun p => ?_
  have h1 : Measurable fun z => g (p.1, z) := hg.comp measurable_prodMk_left
  have h2 : Measurable fun q : Ω' × ℝ =>
      ENNReal.ofReal (Real.exp (-(r * q.2))) * g (p.1, q.1) := by fun_prop
  rw [lintegral_discLaw r _ h1, ← lintegral_const_mul _ h2]
  refine lintegral_congr fun q => ?_
  rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  congr 4
  ring

/-- Bounds of the two parts give a bound of the whole.

* `Ω`, `Ω'`: the outcomes, finitely many; the new outcomes (implicit)
* `[MeasurableSpace Ω]`, `[MeasurableSpace Ω']`, `[MeasureTheory.SFinite μ]`,
  `[ProbabilityTheory.IsSFiniteKernel κ]`, `[MeasureTheory.SFinite n]`: the measurable sets of `Ω`;
  the measurable sets of `Ω'`; the measure is a sum of finite ones; the kernel is a sum of finite
  ones; the measure is a sum of finite ones
* `hm`, `hn`: `GoalFree.discLaw r μ ≤ m`; `∀ (p : Ω × ℝ), GoalFree.discLaw r (κ p) ≤ n`
* `μ`: the measure of the outcome and the time
* `κ`: for each outcome and time the measure of the next outcome and its time
* `r`: the rate
* `m`, `n`: the bounds of the two parts (implicit), with `hm`, `hn`: they are bounds

The result is the inequality. -/
theorem discLaw_then_le (μ : Measure (Ω × ℝ)) [SFinite μ] (κ : Kernel (Ω × ℝ) (Ω' × ℝ))
    [IsSFiniteKernel κ] (r : ℝ) {m : Measure Ω} {n : Measure Ω'} [SFinite n]
    (hm : discLaw r μ ≤ m) (hn : ∀ p, discLaw r (κ p) ≤ n) :
    discLaw r (thenLaw μ κ) ≤ m.prod n := by
  refine Measure.le_iff.2 fun E hE => ?_
  have h1 : Measurable fun y => n (Prod.mk y ⁻¹' E) := measurable_measure_prodMk_left hE
  rw [← lintegral_indicator_one hE, lintegral_discLaw_then μ κ r (measurable_one.indicator hE)]
  calc _ ≤ ∫⁻ p, ENNReal.ofReal (Real.exp (-(r * p.2))) * n (Prod.mk p.1 ⁻¹' E) ∂μ := by
        refine lintegral_mono fun p => ?_
        change _ * _ ≤ _ * _
        gcongr
        have e1 : ∀ z, E.indicator (1 : Ω × Ω' → ℝ≥0∞) (p.1, z) =
            (Prod.mk p.1 ⁻¹' E).indicator 1 z := fun z => rfl
        rw [lintegral_congr e1, lintegral_indicator_one (measurable_prodMk_left hE)]
        exact hn p _
    _ = ∫⁻ y, n (Prod.mk y ⁻¹' E) ∂discLaw r μ := (lintegral_discLaw r _ h1).symm
    _ ≤ ∫⁻ y, n (Prod.mk y ⁻¹' E) ∂m := lintegral_mono' hm le_rfl
    _ = m.prod n E := (Measure.prod_apply hE).symm

/-- If the second part does not read the first one, the discounted law is the product.

* `Ω`, `Ω'`: the outcomes, finitely many; the new outcomes (implicit)
* `[MeasurableSpace Ω]`, `[MeasurableSpace Ω']`, `[MeasureTheory.SFinite μ]`,
  `[ProbabilityTheory.IsSFiniteKernel κ]`, `[MeasureTheory.SFinite (GoalFree.discLaw r ν)]`,
  `[MeasureTheory.SFinite (GoalFree.discLaw r μ)]`: the measurable sets of `Ω`; the measurable sets
  of `Ω'`; the measure is a sum of finite ones; the kernel is a sum of finite ones; the measure is a
  sum of finite ones; the measure is a sum of finite ones
* `h`: `∀ (p : Ω × ℝ), κ p = ν`
* `μ`: the measure of the outcome and the time
* `κ`: for each outcome and time the measure of the next outcome and its time
* `r`: the rate
* `ν`: the measure of the second part (implicit), with `h`: it is always the same

The result is the equation. -/
theorem discLaw_then_const (μ : Measure (Ω × ℝ)) [SFinite μ] (κ : Kernel (Ω × ℝ) (Ω' × ℝ))
    [IsSFiniteKernel κ] (r : ℝ) {ν : Measure (Ω' × ℝ)} (h : ∀ p, κ p = ν)
    [SFinite (discLaw r ν)] [SFinite (discLaw r μ)] :
    discLaw r (thenLaw μ κ) = (discLaw r μ).prod (discLaw r ν) := by
  refine Measure.ext_of_lintegral _ fun g hg => ?_
  rw [lintegral_discLaw_then μ κ r hg, lintegral_prod _ hg.aemeasurable,
    lintegral_discLaw r _ hg.lintegral_prod_right']
  simp only [h]

end disc

/-! ### Pieces of the outcomes -/

section pieces

variable {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']

/-- A bound of all plans on one part is a bound of the best plans on this part.

* `Ω`, `Ω'`, `ι`: the outcomes, finitely many; the new outcomes; the indices (implicit)
* `[MeasurableSpace Ω]`, `[MeasurableSpace Ω']`: the measurable sets of `Ω`; the measurable sets of
  `Ω'`
* `hi`, `h0`, `h1`, `h`: `MeasurableEmbedding i`; `c ≠ 0`; `c ≠ ⊤`; `∀ (a : ι), c •
  MeasureTheory.Measure.map i (μ a) ≤ m`
* `i`: the part (implicit), with `hi`: it is embedded
* `μ`: for each plan a measure
* `c`: a factor (implicit), with `h0`, `h1`: it is neither 0 nor infinite
* `m`: the bound (implicit), with `h`: it holds for every plan

The result is the inequality. -/
theorem piece_le {ι : Type} {i : Ω → Ω'} (hi : MeasurableEmbedding i) (μ : ι → Measure Ω)
    {c : ℝ≥0∞} (h0 : c ≠ 0) (h1 : c ≠ ∞) {m : Measure Ω'} (h : ∀ a, c • (μ a).map i ≤ m) :
    c • (⨆ a, μ a).map i ≤ m.restrict (range i) := by
  have h2 : ⨆ a, μ a ≤ c⁻¹ • m.comap i := iSup_le fun a => by
    refine Measure.le_iff.2 fun B hB => ?_
    have h3 := h a (i '' B)
    rw [_root_.smul_apply, hi.map_apply, preimage_image_eq _ hi.injective, smul_eq_mul] at h3
    rw [_root_.smul_apply, hi.comap_apply, smul_eq_mul]
    calc μ a B = c⁻¹ * (c * μ a B) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel h0 h1, one_mul]
      _ ≤ c⁻¹ * m (i '' B) := by gcongr
  calc c • (⨆ a, μ a).map i ≤ c • (c⁻¹ • m.comap i).map i := by
        refine Measure.le_iff.2 fun B hB => ?_
        rw [_root_.smul_apply, _root_.smul_apply, smul_eq_mul, smul_eq_mul]
        gcongr
        exact hi.measurable
    _ = m.restrict (range i) := by
        rw [Measure.map_smul _ hi.measurable.aemeasurable, hi.map_comap, smul_smul,
          ENNReal.mul_inv_cancel h0 h1, one_smul]

/-- Sums of measures keep the order.

* `Ω`, `ι`: the outcomes, finitely many; the indices (implicit)
* `[MeasurableSpace Ω]`: the measurable sets of `Ω`
* `h`: `∀ (i : ι), μ i ≤ ν i`
* `s`: the finite set of indices
* `μ`, `ν`: the measures (implicit), with `h`: the first is never larger

The result is the inequality. -/
theorem sum_le_sum' {ι : Type} (s : Finset ι) {μ ν : ι → Measure Ω} (h : ∀ i, μ i ≤ ν i) :
    ∑ i ∈ s, μ i ≤ ∑ i ∈ s, ν i := by
  refine Measure.le_iff.2 fun B _ => ?_
  rw [_root_.sum_apply, _root_.sum_apply]
  exact Finset.sum_le_sum fun i _ => h i B

/-- The outcomes of the first part lie in the sum.

* `[MeasurableSpace Ω]`, `[MeasurableSpace Ω']`: the measurable sets of `Ω`; the measurable sets of
  `Ω'`
* `Ω`, `Ω'`: the outcomes (implicit)

The result is that this map is an embedding. -/
theorem embedding_inl : MeasurableEmbedding (Sum.inl : Ω → Ω ⊕ Ω') :=
  ⟨Sum.inl_injective, measurable_inl, fun _ => measurableSet_inl_image.2⟩

/-- The outcomes of the second part lie in the sum.

* `[MeasurableSpace Ω]`, `[MeasurableSpace Ω']`: the measurable sets of `Ω`; the measurable sets of
  `Ω'`
* `Ω`, `Ω'`: the outcomes (implicit)

The result is that this map is an embedding. -/
theorem embedding_inr : MeasurableEmbedding (Sum.inr : Ω' → Ω ⊕ Ω') :=
  ⟨Sum.inr_injective, measurable_inr, fun _ => measurableSet_inr_image.2⟩

/-- A measure on a sum is the sum of its two parts.

* `Ω`, `Ω'`: the outcomes, finitely many; the new outcomes (implicit)
* `[MeasurableSpace Ω]`, `[MeasurableSpace Ω']`: the measurable sets of `Ω`; the measurable sets of
  `Ω'`
* `m`: the measure

The result is the equation. -/
theorem restrict_inl_add_inr (m : Measure (Ω ⊕ Ω')) :
    m.restrict (range Sum.inl) + m.restrict (range Sum.inr) = m := by
  rw [← compl_range_inl]
  exact Measure.restrict_add_restrict_compl measurableSet_range_inl

/-- A density on a sum is one density on each part.

* `Ω`, `Ω'`: the outcomes, finitely many; the new outcomes (implicit)
* `[MeasurableSpace Ω]`, `[MeasurableSpace Ω']`: the measurable sets of `Ω`; the measurable sets of
  `Ω'`
* `hm`, `hn`: `Measurable m`; `Measurable n`
* `v`, `w`: the volumes
* `m`, `n`: the densities (implicit), with `hm`, `hn`: they are measurable

The result is the equation. -/
theorem withDensity_sumElim (v : Measure Ω) (w : Measure Ω') {m : Ω → ℝ≥0∞} {n : Ω' → ℝ≥0∞}
    (hm : Measurable m) (hn : Measurable n) :
    (v.map Sum.inl + w.map Sum.inr).withDensity (Sum.elim m n) =
      (v.withDensity m).map Sum.inl + (w.withDensity n).map Sum.inr := by
  refine Measure.ext_of_lintegral _ fun g hg => ?_
  have he : Measurable (Sum.elim m n) := hm.sumElim hn
  have h1 : Measurable fun y : Ω => g (Sum.inl y) := hg.comp measurable_inl
  have h2 : Measurable fun y : Ω' => g (Sum.inr y) := hg.comp measurable_inr
  rw [lintegral_withDensity_eq_lintegral_mul _ he hg, lintegral_add_measure,
    lintegral_map (he.mul hg) measurable_inl, lintegral_map (he.mul hg) measurable_inr,
    lintegral_add_measure, lintegral_map hg measurable_inl, lintegral_map hg measurable_inr,
    lintegral_withDensity_eq_lintegral_mul _ hm h1, lintegral_withDensity_eq_lintegral_mul _ hn h2]
  rfl

/-- The best plans of a choice are the best plans of each part, side by side.

* `Ω`, `Ω'`, `ι`, `κ`: the outcomes, finitely many; the new outcomes; the indices; the indices of
  the second family (implicit)
* `[MeasurableSpace Ω]`, `[MeasurableSpace Ω']`: the measurable sets of `Ω`; the measurable sets of
  `Ω'`
* `μ`, `ν`: for each plan of the first and of the second part a measure

The result is the equation. -/
theorem iSup_sumElim {ι κ : Type} (μ : ι → Measure Ω) (ν : κ → Measure Ω') :
    ⨆ x : ι ⊕ κ, Sum.elim (fun a => (μ a).map Sum.inl) (fun b => (ν b).map Sum.inr) x =
      (⨆ a, μ a).map Sum.inl + (⨆ b, ν b).map Sum.inr := by
  refine le_antisymm (iSup_le ?_) ?_
  · rintro (a | b)
    · exact (Measure.map_mono (le_iSup μ a) measurable_inl).trans (Measure.le_add_right le_rfl)
    · exact (Measure.map_mono (le_iSup ν b) measurable_inr).trans (Measure.le_add_left le_rfl)
  · let F : ι ⊕ κ → Measure (Ω ⊕ Ω') :=
      Sum.elim (fun a => (μ a).map Sum.inl) fun b => (ν b).map Sum.inr
    have h1 := piece_le (m := ⨆ x, F x) embedding_inl μ one_ne_zero ENNReal.one_ne_top fun a => by
      rw [one_smul]; exact le_iSup F (Sum.inl a)
    have h2 := piece_le (m := ⨆ x, F x) embedding_inr ν one_ne_zero ENNReal.one_ne_top fun b => by
      rw [one_smul]; exact le_iSup F (Sum.inr b)
    rw [one_smul] at h1 h2
    exact (add_le_add h1 h2).trans (restrict_inl_add_inr _).le

/-- The discounted law of two parts with the same factor.

* `Ω`, `Ω'`: the outcomes, finitely many; the new outcomes (implicit)
* `[MeasurableSpace Ω]`, `[MeasurableSpace Ω']`: the measurable sets of `Ω`; the measurable sets of
  `Ω'`
* `r`: the rate
* `c`: the factor
* `μ`, `ν`: the measures of the outcome and the time in the two parts

The result is the equation. -/
theorem discLaw_pair (r : ℝ) (c : ℝ≥0∞) (μ : Measure (Ω × ℝ)) (ν : Measure (Ω' × ℝ)) :
    discLaw r (c • (μ.map fun p => ((Sum.inl p.1 : Ω ⊕ Ω'), p.2)) +
      c • (ν.map fun p => ((Sum.inr p.1 : Ω ⊕ Ω'), p.2))) =
      c • (discLaw r μ).map Sum.inl + c • (discLaw r ν).map Sum.inr := by
  rw [discLaw_add, discLaw_smul, discLaw_smul, discLaw_map r _ measurable_inl,
    discLaw_map r _ measurable_inr]

/-- If a plan names a plan for each part, the best plans of both parts are reached side by side.

* `Ω`, `Ω'`, `ι`, `κ`: the outcomes, finitely many; the new outcomes; the indices; the indices of
  the second family (implicit)
* `[MeasurableSpace Ω]`, `[MeasurableSpace Ω']`, `[Nonempty ι]`, `[Nonempty κ]`: the measurable sets
  of `Ω`; the measurable sets of `Ω'`; `ι` is not empty; `κ` is not empty
* `h0`, `h1`: `c ≠ 0`; `c ≠ ⊤`
* `μ`, `ν`: for each plan of the first and of the second part a measure
* `c`: the factor (implicit), with `h0`, `h1`: it is neither 0 nor infinite

The result is the equation. -/
theorem iSup_pair {ι κ : Type} [Nonempty ι] [Nonempty κ] (μ : ι → Measure Ω) (ν : κ → Measure Ω')
    {c : ℝ≥0∞} (h0 : c ≠ 0) (h1 : c ≠ ∞) :
    ⨆ x : ι × κ, (c • (μ x.1).map Sum.inl + c • (ν x.2).map Sum.inr) =
      c • ((⨆ a, μ a).map Sum.inl + (⨆ b, ν b).map Sum.inr) := by
  have hc : ∀ {m m' : Measure (Ω ⊕ Ω')}, m ≤ m' → c • m ≤ c • m' := fun h =>
    Measure.le_iff.2 fun B _ => by
      rw [_root_.smul_apply, _root_.smul_apply, smul_eq_mul, smul_eq_mul]
      exact mul_le_mul_right (h B) _
  refine le_antisymm (iSup_le fun x => ?_) ?_
  · rw [← smul_add]
    exact hc (add_le_add (Measure.map_mono (le_iSup μ x.1) measurable_inl)
      (Measure.map_mono (le_iSup ν x.2) measurable_inr))
  · let F : ι × κ → Measure (Ω ⊕ Ω') := fun x =>
      c • (μ x.1).map Sum.inl + c • (ν x.2).map Sum.inr
    have h2 := piece_le (m := ⨆ x, F x) embedding_inl μ h0 h1 fun a =>
      (Measure.le_add_right le_rfl).trans (le_iSup F (a, Classical.arbitrary κ))
    have h3 := piece_le (m := ⨆ x, F x) embedding_inr ν h0 h1 fun b =>
      (Measure.le_add_left le_rfl).trans (le_iSup F (Classical.arbitrary ι, b))
    rw [smul_add]
    exact (add_le_add h2 h3).trans (restrict_inl_add_inr _).le

variable {C : Type} {Ψ : C → Type} [∀ c, MeasurableSpace (Ψ c)]

/-- A set in a disjoint union is measurable exactly if each of its parts is.

* `C`, `Ψ`: the results of the lot, finitely many; the outcomes for each result of the lot
  (implicit)
* `[(c : C) → MeasurableSpace (Ψ c)]`: the measurable sets of each `Ψ c`
* `B`: the set (implicit)

The result is the equivalence. -/
theorem measurableSet_sigma {B : Set (Σ c, Ψ c)} :
    MeasurableSet B ↔ ∀ c, MeasurableSet (Sigma.mk c ⁻¹' B) := MeasurableSpace.measurableSet_iInf

/-- A map on a disjoint union is measurable if it is so on each part.

* `Ω`, `C`, `Ψ`: the outcomes, finitely many; the results of the lot, finitely many; the outcomes
  for each result of the lot (implicit)
* `[MeasurableSpace Ω]`, `[(c : C) → MeasurableSpace (Ψ c)]`: the measurable sets of `Ω`; the
  measurable sets of each `Ψ c`
* `h`: `∀ (c : C), Measurable fun y ↦ g ⟨c, y⟩`
* `g`: the map (implicit), with `h`: it is measurable on each part

The result is that the map is measurable. -/
theorem measurable_sigma {g : (Σ c, Ψ c) → Ω} (h : ∀ c, Measurable fun y => g ⟨c, y⟩) :
    Measurable g := fun _ hB => measurableSet_sigma.2 fun c => h c hB

/-- Each part lies in the disjoint union.

* `C`, `Ψ`: the results of the lot, finitely many; the outcomes for each result of the lot
  (implicit)
* `[(c : C) → MeasurableSpace (Ψ c)]`: the measurable sets of each `Ψ c`
* `c`: the part

The result is that this map is an embedding. -/
theorem embedding_sigma (c : C) : MeasurableEmbedding (Sigma.mk c : Ψ c → Σ c, Ψ c) where
  injective := sigma_mk_injective
  measurable := fun _ hB => measurableSet_sigma.1 hB c
  measurableSet_image' := fun B hB => measurableSet_sigma.2 fun c' => by
    by_cases h : c = c'
    · subst h
      rwa [preimage_image_eq _ sigma_mk_injective]
    · convert MeasurableSet.empty
      ext y
      simp only [mem_preimage, mem_image, mem_empty_iff_false, iff_false, not_exists, not_and]
      intro z _ hz
      exact h (congrArg Sigma.fst hz)

/-- A measure on a disjoint union is the sum of its parts.

* `C`, `Ψ`: the results of the lot, finitely many; the outcomes for each result of the lot
  (implicit)
* `[(c : C) → MeasurableSpace (Ψ c)]`, `[Fintype C]`: the measurable sets of each `Ψ c`; `C` is
  finite
* `m`: the measure

The result is the equation. -/
theorem sum_restrict_sigma [Fintype C] (m : Measure (Σ c, Ψ c)) :
    ∑ c, m.restrict (range (Sigma.mk c)) = m := by
  have h1 : Pairwise
      (Function.onFun Disjoint fun c : C => range (Sigma.mk c : Ψ c → Σ c, Ψ c)) := by
    intro c c' h
    rw [Function.onFun, disjoint_left]
    rintro _ ⟨y, rfl⟩ ⟨z, hz⟩
    exact h (congrArg Sigma.fst hz).symm
  have h2 : ⋃ c, range (Sigma.mk c : Ψ c → Σ c, Ψ c) = univ :=
    eq_univ_of_forall fun x => mem_iUnion.2 ⟨x.1, x.2, rfl⟩
  have h3 := Measure.restrict_iUnion (μ := m) h1 fun c => (embedding_sigma c).measurableSet_range
  rw [h2, Measure.restrict_univ, Measure.sum_fintype] at h3
  exact h3.symm

/-- A density on a disjoint union is one density on each part.

* `C`, `Ψ`: the results of the lot, finitely many; the outcomes for each result of the lot
  (implicit)
* `[(c : C) → MeasurableSpace (Ψ c)]`, `[Fintype C]`: the measurable sets of each `Ψ c`; `C` is
  finite
* `hm`: `∀ (c : C), Measurable (m c)`
* `v`: the volume of each part
* `m`: the density on each part (implicit), with `hm`: it is measurable
* `γ`: the factor of each part

The result is the equation. -/
theorem withDensity_sigma [Fintype C] (v : ∀ c, Measure (Ψ c)) {m : ∀ c, Ψ c → ℝ≥0∞}
    (hm : ∀ c, Measurable (m c)) (γ : C → ℝ≥0∞) :
    (∑ c, γ c • (v c).map (Sigma.mk c)).withDensity (fun x => m x.1 x.2) =
      ∑ c, γ c • ((v c).withDensity (m c)).map (Sigma.mk c) := by
  refine Measure.ext_of_lintegral _ fun g hg => ?_
  have he : Measurable fun x : Σ c, Ψ c => m x.1 x.2 := measurable_sigma hm
  rw [lintegral_withDensity_eq_lintegral_mul _ he hg, lintegral_finsetSum_measure,
    lintegral_finsetSum_measure]
  refine Finset.sum_congr rfl fun c _ => ?_
  have h1 : Measurable fun y : Ψ c => g ⟨c, y⟩ := hg.comp (embedding_sigma c).measurable
  rw [lintegral_smul_measure, lintegral_smul_measure,
    lintegral_map (he.mul hg) (embedding_sigma c).measurable,
    lintegral_map hg (embedding_sigma c).measurable,
    lintegral_withDensity_eq_lintegral_mul _ (hm c) h1]
  rfl

/-- If a plan names a plan for each part, the best plans of all parts are reached side by side.

* `C`, `Ψ`, `ι`: the results of the lot, finitely many; the outcomes for each result of the lot; the
  indices (implicit)
* `[(c : C) → MeasurableSpace (Ψ c)]`, `[Fintype C]`, `[∀ (c : C), Nonempty (ι c)]`: the measurable
  sets of each `Ψ c`; `C` is finite; each `ι c` is not empty
* `h0`, `h1`: `∀ (c : C), γ c ≠ 0`; `∀ (c : C), γ c ≠ ⊤`
* `μ`: for each part and each of its plans a measure
* `γ`: the factor of each part (implicit), with `h0`, `h1`: it is neither 0 nor infinite

The result is the equation. -/
theorem iSup_sigma' [Fintype C] {ι : C → Type} [∀ c, Nonempty (ι c)]
    (μ : ∀ c, ι c → Measure (Ψ c)) {γ : C → ℝ≥0∞} (h0 : ∀ c, γ c ≠ 0) (h1 : ∀ c, γ c ≠ ∞) :
    ⨆ f : ∀ c, ι c, ∑ c, γ c • (μ c (f c)).map (Sigma.mk c) =
      ∑ c, γ c • (⨆ a, μ c a).map (Sigma.mk c) := by
  classical
  refine le_antisymm (iSup_le fun f => sum_le_sum' _ fun c => ?_) ?_
  · refine Measure.le_iff.2 fun B _ => ?_
    rw [_root_.smul_apply, _root_.smul_apply, smul_eq_mul, smul_eq_mul]
    exact mul_le_mul_right (Measure.map_mono (le_iSup (μ c) (f c))
      (embedding_sigma c).measurable B) _
  · let F : (∀ c, ι c) → Measure (Σ c, Ψ c) := fun f => ∑ c, γ c • (μ c (f c)).map (Sigma.mk c)
    refine (sum_le_sum' Finset.univ fun c => ?_).trans (sum_restrict_sigma (⨆ f, F f)).le
    refine piece_le (embedding_sigma c) (μ c) (h0 c) (h1 c) fun a => ?_
    have hf : Function.update (fun c => Classical.arbitrary (ι c)) c a c = a :=
      Function.update_self _ _ _
    refine le_trans ?_ (le_iSup F (Function.update (fun c => Classical.arbitrary (ι c)) c a))
    refine Measure.le_iff.2 fun B _ => ?_
    change _ ≤ (∑ c', γ c' • (μ c' _).map (Sigma.mk c')) B
    rw [_root_.sum_apply]
    refine le_trans (le_of_eq ?_) (Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ c))
    rw [hf]

end pieces

/-! ### The best discounted chance after each construction -/

namespace WideProspect

variable {S T : WideProspect} {r : ℝ}

/-- The law of a plan is a finite measure.

* `hS`: `S.Ok`
* `S`: the wide prospect (implicit), with `hS`: its laws
* `a`: the plan

The result is this fact. -/
theorem Ok.finite (hS : S.Ok) (a : S.Opt) : IsFiniteMeasure (S.law a) :=
  ⟨(hS.mass a).trans_lt ENNReal.one_lt_top⟩

/-- **What follows in the second prospect** after an outcome of the first one, for a plan that names
a plan of the second prospect for each outcome of the first.

* `S`, `T`: the wide prospects
* `a`: the plan

The result is a kernel: for each outcome and time of the first prospect the law of the second one.
-/
noncomputable def follow (S T : WideProspect) (a : (S.andThen T).Opt) :
    Kernel (S.Out × ℝ) (T.Out × ℝ) :=
  ⟨fun p => T.law (a.2.1 p.1), a.2.2.comp measurable_fst⟩

/-- What follows has a mass of at most 1.

* `hT`: `T.Ok`
* `S`, `T`: the wide prospects (implicit), with `hT`: the laws of the second one
* `a`: the plan

The result is that this kernel is finite. -/
theorem Ok.finite_follow (hT : T.Ok) (a : (S.andThen T).Opt) : IsFiniteKernel (follow S T a) :=
  ⟨1, ENNReal.one_lt_top, fun p => hT.mass (a.2.1 p.1)⟩

/-- **The best discounted chance after two prospects** has the product of the densities.

* `hS`, `hT`, `hr`: `S.Ok`; `T.Ok`; `0 ≤ r`
* `S`, `T`: the wide prospects (implicit), with `hS`, `hT`: their laws
* `r`: the rate (implicit), with `hr`: it is not negative

The result is one density for each of the two prospects, and their product for both together. -/
theorem Ok.top_andThen (hS : S.Ok) (hT : T.Ok) (hr : 0 ≤ r) :
    ∃ m n, Measurable m ∧ Measurable n ∧ S.top r = S.vol.withDensity m ∧
      T.top r = T.vol.withDensity n ∧
      (S.andThen T).top r = (S.vol.prod T.vol).withDensity fun z => m z.1 * n z.2 := by
  have := hS.sigma
  have := hT.sigma
  obtain ⟨f, e, hf, hfd, hS1⟩ := hS.exists_density hr
  obtain ⟨g, d, hg, hgd, hT1⟩ := hT.exists_density hr
  have hm : Measurable fun y => ⨆ n, f (e n) y := Measurable.iSup fun n => hf _
  have hn : Measurable fun y => ⨆ n, g (d n) y := Measurable.iSup fun n => hg _
  refine ⟨_, _, hm, hn, hS1, hT1, le_antisymm (iSup_le fun a => ?_) ?_⟩
  · have := hS.finite a.1
    have := hT.finite_follow a
    have : SFinite (T.top r) := by rw [hT1]; infer_instance
    rw [← prod_withDensity hm hn, ← hS1, ← hT1]
    exact discLaw_then_le (S.law a.1) (follow S T a) r (le_iSup (S.disc r) a.1)
      fun p => le_iSup (T.disc r) (a.2.1 p.1)
  · have e1 : (fun z : S.Out × T.Out => (⨆ n, f (e n) z.1) * ⨆ n, g (d n) z.2) =
        fun z => ⨆ n : ℕ, f (e n.unpair.1) z.1 * g (d n.unpair.2) z.2 := by
      funext z
      rw [Nat.surjective_unpair.iSup_comp (g := fun k : ℕ × ℕ => f (e k.1) z.1 * g (d k.2) z.2),
        iSup_prod, ENNReal.iSup_mul]
      exact iSup_congr fun n => ENNReal.mul_iSup _ _
    rw [e1]
    refine withDensity_iSup_le (fun n => ((hf _).comp measurable_fst).mul
      ((hg _).comp measurable_snd)) fun n => ?_
    refine le_trans (le_of_eq ?_) (le_iSup ((S.andThen T).disc r)
      (e n.unpair.1, ⟨fun _ => d n.unpair.2, measurable_const⟩))
    have := hS.finite (e n.unpair.1)
    have := hT.finite_follow (S := S) (e n.unpair.1, ⟨fun _ => d n.unpair.2, measurable_const⟩)
    have : SFinite (discLaw r (T.law (d n.unpair.2))) := by
      change SFinite (T.disc r _); rw [hgd]; infer_instance
    have : SFinite (discLaw r (S.law (e n.unpair.1))) := by
      change SFinite (S.disc r _); rw [hfd]; infer_instance
    refine (prod_withDensity (hf _) (hg _)).symm.trans ?_
    rw [← hfd, ← hgd]
    exact (discLaw_then_const (S.law (e n.unpair.1)) (follow S T _) r fun _ => rfl).symm

/-- The discounted law of a plan after a lot that is seen.

* `C`: the results of the lot, finitely many (implicit)
* `[Fintype C]`: `C` is finite
* `γ`: the chances of the lot
* `U`: for each result of the lot what follows
* `r`: the rate
* `f`: for each result of the lot a plan

The result is the equation. -/
theorem disc_lot {C : Type} [Fintype C] (γ : C → ℝ) (U : C → WideProspect) (r : ℝ)
    (f : (lot γ U).Opt) : (lot γ U).disc r f =
      ∑ c, ENNReal.ofReal (γ c) • ((U c).disc r (f c)).map (Sigma.mk c) := by
  refine (discLaw_sum r Finset.univ fun c => ENNReal.ofReal (γ c) •
    ((U c).law (f c)).map fun p => ((⟨c, p.1⟩ : Σ c, (U c).Out), p.2)).trans ?_
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [discLaw_smul, discLaw_map r _ (embedding_sigma (Ψ := fun c => (U c).Out) c).measurable]
  rfl

/-- The best discounted chance after a lot that is seen.

* `C`: the results of the lot, finitely many (implicit)
* `[Fintype C]`: `C` is finite
* `hγ`: `∀ (c : C), 0 < γ c`
* `γ`: the chances of the lot (implicit), with `hγ`: they are positive
* `U`: for each result of the lot what follows
* `r`: the rate

The result is the equation. -/
theorem top_lot {C : Type} [Fintype C] {γ : C → ℝ} (hγ : ∀ c, 0 < γ c) (U : C → WideProspect)
    (r : ℝ) : (lot γ U).top r =
      ∑ c, ENNReal.ofReal (γ c) • ((U c).top r).map (Sigma.mk c) :=
  (iSup_congr (disc_lot γ U r)).trans (iSup_sigma' (Ψ := fun c => (U c).Out)
    (fun c => (U c).disc r) (fun c => (ENNReal.ofReal_pos.2 (hγ c)).ne')
    fun _ => ENNReal.ofReal_ne_top)

/-- The discounted law of a plan that takes the first prospect.

* `S`, `T`: the wide prospects
* `r`: the rate
* `a`: the plan

The result is the equation. -/
theorem disc_choice_inl (S T : WideProspect) (r : ℝ) (a : S.Opt) :
    (S.choice T).disc r (Sum.inl a) = (S.disc r a).map (Sum.inl : _ → S.Out ⊕ T.Out) :=
  discLaw_map r _ (embedding_inl (Ω := S.Out) (Ω' := T.Out)).measurable

/-- The discounted law of a plan that takes the second prospect.

* `S`, `T`: the wide prospects
* `r`: the rate
* `b`: the plan

The result is the equation. -/
theorem disc_choice_inr (S T : WideProspect) (r : ℝ) (b : T.Opt) :
    (S.choice T).disc r (Sum.inr b) = (T.disc r b).map (Sum.inr : _ → S.Out ⊕ T.Out) :=
  discLaw_map r _ (embedding_inr (Ω := S.Out) (Ω' := T.Out)).measurable

/-- The best discounted chance of a choice between two prospects.

* `S`, `T`: the wide prospects
* `r`: the rate

The result is the equation. -/
theorem top_choice (S T : WideProspect) (r : ℝ) :
    (S.choice T).top r = (S.top r).map (Sum.inl : _ → S.Out ⊕ T.Out) +
      (T.top r).map (Sum.inr : _ → S.Out ⊕ T.Out) := by
  refine Eq.trans (iSup_congr ?_) (iSup_sumElim (S.disc r) (T.disc r))
  rintro (a | b)
  · exact disc_choice_inl S T r a
  · exact disc_choice_inr S T r b

/-- The discounted law of a plan after a fair lot in the place of the choice.

* `S`, `T`: the wide prospects
* `r`: the rate
* `a`: a plan for each of the two prospects

The result is the equation. -/
theorem disc_coin (S T : WideProspect) (r : ℝ) (a : (S.coin T).Opt) :
    (S.coin T).disc r a =
      ENNReal.ofReal (1 / 2) • (S.disc r a.1).map (Sum.inl : _ → S.Out ⊕ T.Out) +
        ENNReal.ofReal (1 / 2) • (T.disc r a.2).map (Sum.inr : _ → S.Out ⊕ T.Out) :=
  discLaw_pair r _ _ _

/-- The best discounted chance after a fair lot in the place of the choice.

* `S`, `T`: the wide prospects
* `r`: the rate

The result is the equation. -/
theorem top_coin (S T : WideProspect) (r : ℝ) :
    (S.coin T).top r = ENNReal.ofReal (1 / 2) • ((S.top r).map (Sum.inl : _ → S.Out ⊕ T.Out) +
      (T.top r).map (Sum.inr : _ → S.Out ⊕ T.Out)) :=
  (iSup_congr (disc_coin S T r)).trans (iSup_pair (S.disc r) (T.disc r)
    (ENNReal.ofReal_pos.2 (by norm_num)).ne' ENNReal.ofReal_ne_top)

end WideProspect

end GoalFree

end SafeAgents
