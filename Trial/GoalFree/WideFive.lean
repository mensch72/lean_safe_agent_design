import Trial.GoalFree.WideOps

/-!
# Trial: Power without goals for any set of outcomes: the note's metric meets the five axioms

`Wide.lean` asks for the five axioms where there are finitely many outcomes, and for a sixth one:
power is what finite descriptions show. Here the five axioms are asked of wide prospects directly.

* `WideProspect.Ok.value_andThen`, `.value_choice`, `.value_coin`, `WideProspect.value_lot`: what
  the metric does with the constructions of `WideOps.lean`.
* `WideProspect.Ok.andThen`, `.choice`, `.coin`, `WideProspect.ok_lot`: the constructions keep the
  laws of a wide prospect.
* `FiveOn D Y`: the five axioms, asked of all wide prospects of a class `D`, and a real number as
  the value where there are finitely many outcomes.
* `widePower_five`: the metric meets them, for `ζ ≥ 1` and `r ≥ 0`, on every class of wide
  prospects.

`WideIff.lean` shows for which class nothing else meets them.

**Status**: definitions for review; no `sorry`.
-/

namespace SafeAgents

open MeasureTheory Set ProbabilityTheory

open scoped ENNReal NNReal

namespace GoalFree

namespace WideProspect

variable {S T : WideProspect} {ζ r : ℝ}

/-! ### What the metric does with the constructions -/

/-- **The value, from any density of the best discounted chance.**

* `h`, `hm`, `ht`: `MeasureTheory.SigmaFinite S.vol`; `Measurable m`; `S.top r = S.vol.withDensity
  m`
* `S`: the wide prospect (implicit), with `h`: its volume is σ-finite
* `m`: the density (implicit), with `hm`: it is measurable, and `ht`: it belongs to the best
  discounted chance
* `r`: the rate (implicit)
* `ζ`: the exponent

The result is the equation. -/
theorem value_of_density (h : SigmaFinite S.vol) {m : S.Out → ℝ≥0∞} (hm : Measurable m)
    (ht : S.top r = S.vol.withDensity m) (ζ : ℝ) :
    wideValue ζ r S = ∫⁻ y, m y ^ ζ ∂S.vol := by
  unfold wideValue
  rw [ht]
  refine lintegral_congr_ae ?_
  filter_upwards [Measure.rnDeriv_withDensity S.vol hm] with y hy
  rw [hy]

/-- The best discounted chance has a density.

* `hS`, `hr`: `S.Ok`; `0 ≤ r`
* `S`: the wide prospect (implicit), with `hS`: its laws
* `r`: the rate (implicit), with `hr`: it is not negative

The result is such a density. -/
theorem Ok.exists_top (hS : S.Ok) (hr : 0 ≤ r) :
    ∃ m, Measurable m ∧ S.top r = S.vol.withDensity m := by
  obtain ⟨f, e, hf, -, h⟩ := hS.exists_density hr
  exact ⟨_, Measurable.iSup fun n => hf _, h⟩

/-- **Values of unrelated prospects multiply.**

* `hS`, `hT`, `hζ`, `hr`: `S.Ok`; `T.Ok`; `0 ≤ ζ`; `0 ≤ r`
* `S`, `T`: the wide prospects (implicit), with `hS`, `hT`: their laws
* `ζ`: the exponent (implicit), with `hζ`: it is not negative
* `r`: the rate (implicit), with `hr`: it is not negative

The result is the equation. -/
theorem Ok.value_andThen (hS : S.Ok) (hT : T.Ok) (hζ : 0 ≤ ζ) (hr : 0 ≤ r) :
    wideValue ζ r (S.andThen T) = wideValue ζ r S * wideValue ζ r T := by
  have := hS.sigma
  have := hT.sigma
  obtain ⟨m, n, hm, hn, h1, h2, h3⟩ := hS.top_andThen hT hr
  have h4 : SigmaFinite (S.andThen T).vol :=
    (inferInstance : SigmaFinite (S.vol.prod T.vol))
  have h5 : Measurable fun z : S.Out × T.Out => m z.1 * n z.2 :=
    (hm.comp measurable_fst).mul (hn.comp measurable_snd)
  rw [value_of_density h4 h5 h3, value_of_density hS.sigma hm h1, value_of_density hT.sigma hn h2]
  rw [← lintegral_prod_mul (hm.pow_const ζ).aemeasurable (hn.pow_const ζ).aemeasurable]
  exact lintegral_congr fun z => ENNReal.mul_rpow_of_nonneg _ _ hζ

/-- The volume of a choice is σ-finite.

* `hS`, `hT`: `S.Ok`; `T.Ok`
* `S`, `T`: the wide prospects (implicit), with `hS`, `hT`: their laws

The result is this fact. -/
theorem Ok.sigma_sum (hS : S.Ok) (hT : T.Ok) : SigmaFinite (S.choice T).vol := by
  have := hS.sigma
  have := hT.sigma
  have h1 : SigmaFinite (S.vol.map (Sum.inl : _ → S.Out ⊕ T.Out)) :=
    embedding_inl.sigmaFinite_map
  have h2 : SigmaFinite (T.vol.map (Sum.inr : _ → S.Out ⊕ T.Out)) :=
    embedding_inr.sigmaFinite_map
  exact (inferInstance : SigmaFinite (S.vol.map (Sum.inl : _ → S.Out ⊕ T.Out) +
    T.vol.map (Sum.inr : _ → S.Out ⊕ T.Out)))

/-- **Values of a choice add up.**

* `hS`, `hT`, `hr`: `S.Ok`; `T.Ok`; `0 ≤ r`
* `S`, `T`: the wide prospects (implicit), with `hS`, `hT`: their laws
* `r`: the rate (implicit), with `hr`: it is not negative
* `ζ`: the exponent (implicit)

The result is the equation. -/
theorem Ok.value_choice (hS : S.Ok) (hT : T.Ok) (hr : 0 ≤ r) :
    wideValue ζ r (S.choice T) = wideValue ζ r S + wideValue ζ r T := by
  obtain ⟨m, hm, h1⟩ := hS.exists_top hr
  obtain ⟨n, hn, h2⟩ := hT.exists_top hr
  have h3 : (S.choice T).top r = (S.choice T).vol.withDensity (Sum.elim m n) := by
    rw [top_choice, h1, h2]
    exact (withDensity_sumElim S.vol T.vol hm hn).symm
  have h4 : Measurable fun x : S.Out ⊕ T.Out => Sum.elim m n x ^ ζ :=
    (hm.sumElim hn).pow_const ζ
  rw [value_of_density (hS.sigma_sum hT) (hm.sumElim hn) h3, value_of_density hS.sigma hm h1,
    value_of_density hT.sigma hn h2]
  refine (lintegral_add_measure _ (S.vol.map (Sum.inl : _ → S.Out ⊕ T.Out))
    (T.vol.map (Sum.inr : _ → S.Out ⊕ T.Out))).trans ?_
  rw [lintegral_map h4 measurable_inl, lintegral_map h4 measurable_inr]
  rfl

/-- A fair lot in the place of the choice halves all chances.

* `hS`, `hT`, `hζ`, `hr`: `S.Ok`; `T.Ok`; `0 ≤ ζ`; `0 ≤ r`
* `S`, `T`: the wide prospects (implicit), with `hS`, `hT`: their laws
* `ζ`: the exponent (implicit), with `hζ`: it is not negative
* `r`: the rate (implicit), with `hr`: it is not negative

The result is the equation. -/
theorem Ok.value_coin (hS : S.Ok) (hT : T.Ok) (hζ : 0 ≤ ζ) (hr : 0 ≤ r) :
    wideValue ζ r (S.coin T) = ENNReal.ofReal (1 / 2) ^ ζ * wideValue ζ r (S.choice T) := by
  obtain ⟨m, hm, h1⟩ := hS.exists_top hr
  obtain ⟨n, hn, h2⟩ := hT.exists_top hr
  have hmn : Measurable (Sum.elim m n) := hm.sumElim hn
  have h3 : (S.choice T).top r = (S.choice T).vol.withDensity (Sum.elim m n) := by
    rw [top_choice, h1, h2]
    exact (withDensity_sumElim S.vol T.vol hm hn).symm
  have h5 : (S.coin T).top r = (S.coin T).vol.withDensity
      (ENNReal.ofReal (1 / 2) • Sum.elim m n) := by
    refine (top_coin S T r).trans ?_
    rw [← top_choice, h3]
    exact (withDensity_smul _ hmn).symm
  rw [value_of_density (S := S.coin T) (hS.sigma_sum hT) (hmn.const_smul _) h5,
    value_of_density (hS.sigma_sum hT) hmn h3]
  refine Eq.trans ?_ (lintegral_const_mul _ (hmn.pow_const ζ))
  exact lintegral_congr fun x => ENNReal.mul_rpow_of_nonneg _ _ hζ

/-- The volume after a lot is σ-finite.

* `C`: the results of the lot, finitely many (implicit)
* `[Fintype C]`: `C` is finite
* `hU`: `∀ (c : C), (U c).Ok`
* `γ`: the chances of the lot
* `U`: for each result of the lot what follows (implicit), with `hU`: the laws of each

The result is this fact. -/
theorem sigma_lot {C : Type} [Fintype C] (γ : C → ℝ) {U : C → WideProspect} (hU : ∀ c, (U c).Ok) :
    SigmaFinite (lot γ U).vol := by
  have h1 : ∀ c, SigmaFinite (ENNReal.ofReal (γ c) •
      (U c).vol.map (Sigma.mk c : _ → Σ c, (U c).Out)) := fun c => by
    have := (hU c).sigma
    have := (embedding_sigma (Ψ := fun c => (U c).Out) c).sigmaFinite_map (μ := (U c).vol)
    exact MeasureTheory.SMul.sigmaFinite (γ c).toNNReal
  have h2 := MeasureTheory.sum.sigmaFinite fun c => ENNReal.ofReal (γ c) •
    (U c).vol.map (Sigma.mk c : _ → Σ c, (U c).Out)
  rw [Measure.sum_fintype] at h2
  exact h2

/-- **The value of a lot that is seen is the mean of the values.**

* `C`: the results of the lot, finitely many (implicit)
* `[Fintype C]`: `C` is finite
* `hγ`, `hU`, `hr`: `∀ (c : C), 0 < γ c`; `∀ (c : C), (U c).Ok`; `0 ≤ r`
* `γ`: the chances of the lot (implicit), with `hγ`: they are positive
* `U`: for each result of the lot what follows (implicit), with `hU`: the laws of each
* `r`: the rate (implicit), with `hr`: it is not negative
* `ζ`: the exponent

The result is the equation. -/
theorem value_lot {C : Type} [Fintype C] {γ : C → ℝ} (hγ : ∀ c, 0 < γ c) {U : C → WideProspect}
    (hU : ∀ c, (U c).Ok) (hr : 0 ≤ r) (ζ : ℝ) :
    wideValue ζ r (lot γ U) = ∑ c, ENNReal.ofReal (γ c) * wideValue ζ r (U c) := by
  choose m hm h1 using fun c => (hU c).exists_top hr
  have h2 : Measurable fun x : Σ c, (U c).Out => m x.1 x.2 := measurable_sigma hm
  have h3 : (lot γ U).top r = (lot γ U).vol.withDensity fun x => m x.1 x.2 := by
    rw [top_lot hγ]
    simp only [h1]
    exact (withDensity_sigma (fun c => (U c).vol) hm fun c => ENNReal.ofReal (γ c)).symm
  rw [value_of_density (sigma_lot γ hU) h2 h3]
  refine (lintegral_finsetSum_measure Finset.univ _ fun c => ENNReal.ofReal (γ c) •
    (U c).vol.map (Sigma.mk c : _ → Σ c, (U c).Out)).trans ?_
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [lintegral_smul_measure, lintegral_map (h2.pow_const ζ)
    (embedding_sigma (Ψ := fun c => (U c).Out) c).measurable,
    value_of_density (hU c).sigma (hm c) (h1 c)]
  rfl

/-! ### The laws of the constructions -/

/-- The laws of a wide prospect, from a density of the best chance without a discount.

* `top`: `S.top 0 = S.vol.withDensity m`
* `S`: the wide prospect (implicit)
* `mass`: a plan has a chance of at most 1
* `later`: nothing comes before the time 0
* `sigma`: the volume is σ-finite
* `m`: the density (implicit), with `top`: it belongs to the best chance
* `some`: some plan reaches something

The result is the laws of a wide prospect. -/
theorem ok_of {S : WideProspect} (mass : ∀ a, S.law a univ ≤ 1)
    (later : ∀ a, S.law a (univ ×ˢ Iio 0) = 0) (sigma : SigmaFinite S.vol) {m : S.Out → ℝ≥0∞}
    (top : S.top 0 = S.vol.withDensity m) (some : ∃ a, S.law a ≠ 0) : S.Ok where
  mass := mass
  later := later
  sigma := sigma
  null := fun a B hB h0 => by
    have h1 : S.disc 0 a B ≤ S.top 0 B := le_iSup (S.disc 0) a B
    rw [top, withDensity_apply _ hB, Measure.restrict_eq_zero.2 h0, lintegral_zero_measure] at h1
    exact le_antisymm ((discLaw_zero (S.law a) hB).symm.trans_le h1) zero_le
  some := some

/-- Other names for the outcomes do not change the law of the time.

* `Ω`, `Ω'`: the outcomes, finitely many; the new outcomes (implicit)
* `[MeasurableSpace Ω]`, `[MeasurableSpace Ω']`: the measurable sets of `Ω`; the measurable sets of
  `Ω'`
* `hi`, `hD`: `Measurable i`; `MeasurableSet D`
* `μ`: the measure of the outcome and the time
* `i`: the new name of each outcome (implicit), with `hi`: this map is measurable
* `D`: the set of times (implicit), with `hD`: it is measurable

The result is the equation. -/
theorem map_univ_prod {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] (μ : Measure (Ω × ℝ))
    {i : Ω → Ω'} (hi : Measurable i) {D : Set ℝ} (hD : MeasurableSet D) :
    (μ.map fun p => (i p.1, p.2)) (univ ×ˢ D) = μ (univ ×ˢ D) := by
  have hG : Measurable fun p : Ω × ℝ => (i p.1, p.2) :=
    (hi.comp measurable_fst).prodMk measurable_snd
  rw [Measure.map_apply hG (MeasurableSet.univ.prod hD)]
  rfl

/-- Two prospects one after the other keep the laws.

* `hS`, `hT`: `S.Ok`; `T.Ok`
* `S`, `T`: the wide prospects (implicit), with `hS`, `hT`: their laws

The result is the laws of a wide prospect. -/
theorem Ok.andThen (hS : S.Ok) (hT : T.Ok) : (S.andThen T).Ok := by
  obtain ⟨m, n, -, -, -, -, h⟩ := hS.top_andThen hT le_rfl
  have hG : Measurable fun x : (S.Out × ℝ) × T.Out × ℝ => ((x.1.1, x.2.1), x.1.2 + x.2.2) := by
    fun_prop
  have := hS.sigma
  have := hT.sigma
  have e : ∀ (a : (S.andThen T).Opt) (D : Set ((S.Out × T.Out) × ℝ)), MeasurableSet D →
      (S.andThen T).law a D =
        ∫⁻ p, T.law (a.2.1 p.1) {q | ((p.1, q.1), p.2 + q.2) ∈ D} ∂S.law a.1 := fun a D hD => by
    have := hS.finite a.1
    have := hT.finite_follow a
    change thenLaw (S.law a.1) (follow S T a) D = _
    unfold thenLaw
    rw [Measure.map_apply hG hD, Measure.compProd_apply (hG hD)]
    rfl
  refine ok_of (fun a => ?_) (fun a => ?_) (inferInstance : SigmaFinite (S.vol.prod T.vol)) h ?_
  · refine (e a univ MeasurableSet.univ).trans_le ((lintegral_mono fun p =>
      (measure_mono (subset_univ _)).trans (hT.mass _)).trans ?_)
    rw [lintegral_one]
    exact hS.mass a.1
  · refine (e a _ (MeasurableSet.univ.prod measurableSet_Iio)).trans ?_
    refine (lintegral_congr_ae ?_).trans lintegral_zero
    have h0 : ∀ᵐ p ∂S.law a.1, p ∉ (univ : Set S.Out) ×ˢ Iio (0 : ℝ) :=
      measure_eq_zero_iff_ae_notMem.1 (hS.later a.1)
    filter_upwards [h0] with p hp
    refine measure_mono_null ?_ (hT.later (a.2.1 p.1))
    intro q hq
    refine ⟨mem_univ _, ?_⟩
    have h1 : p.2 + q.2 < 0 := hq.2
    have h2 : 0 ≤ p.2 := not_lt.1 fun h' => hp ⟨mem_univ _, h'⟩
    change q.2 < 0
    linarith
  · obtain ⟨a, ha⟩ := hS.some
    obtain ⟨b, hb⟩ := hT.some
    refine ⟨(a, ⟨fun _ => b, measurable_const⟩), fun h0 => ?_⟩
    have h1 := e (a, ⟨fun _ => b, measurable_const⟩) univ MeasurableSet.univ
    rw [h0] at h1
    have h2 : ∫⁻ _, T.law b univ ∂S.law a = 0 := h1.symm
    rw [lintegral_const, mul_eq_zero, Measure.measure_univ_eq_zero,
      Measure.measure_univ_eq_zero] at h2
    exact h2.elim hb ha

/-- A choice keeps the laws.

* `hS`, `hT`: `S.Ok`; `T.Ok`
* `S`, `T`: the wide prospects (implicit), with `hS`, `hT`: their laws

The result is the laws of a wide prospect. -/
theorem Ok.choice (hS : S.Ok) (hT : T.Ok) : (S.choice T).Ok := by
  obtain ⟨m, hm, h1⟩ := hS.exists_top le_rfl
  obtain ⟨n, hn, h2⟩ := hT.exists_top le_rfl
  have h3 : (S.choice T).top 0 = (S.choice T).vol.withDensity (Sum.elim m n) := by
    rw [top_choice, h1, h2]
    exact (withDensity_sumElim S.vol T.vol hm hn).symm
  have hl : Measurable (Sum.inl : S.Out → S.Out ⊕ T.Out) := measurable_inl
  have hr : Measurable (Sum.inr : T.Out → S.Out ⊕ T.Out) := measurable_inr
  refine ok_of ?_ ?_ (hS.sigma_sum hT) h3 ?_
  · rintro (a | b)
    · rw [← univ_prod_univ]
      refine (map_univ_prod (S.law a) hl MeasurableSet.univ).trans_le ?_
      rw [univ_prod_univ]
      exact hS.mass a
    · rw [← univ_prod_univ]
      refine (map_univ_prod (T.law b) hr MeasurableSet.univ).trans_le ?_
      rw [univ_prod_univ]
      exact hT.mass b
  · rintro (a | b)
    · exact (map_univ_prod (S.law a) hl measurableSet_Iio).trans (hS.later a)
    · exact (map_univ_prod (T.law b) hr measurableSet_Iio).trans (hT.later b)
  · obtain ⟨a, ha⟩ := hS.some
    refine ⟨Sum.inl a, fun h0 => ha ?_⟩
    rw [← Measure.measure_univ_eq_zero, ← univ_prod_univ, ← map_univ_prod (S.law a) hl
      MeasurableSet.univ]
    exact (congrArg (fun μ : Measure ((S.Out ⊕ T.Out) × ℝ) => μ (univ ×ˢ univ)) h0)

/-- A fair lot in the place of the choice keeps the laws.

* `hS`, `hT`: `S.Ok`; `T.Ok`
* `S`, `T`: the wide prospects (implicit), with `hS`, `hT`: their laws

The result is the laws of a wide prospect. -/
theorem Ok.coin (hS : S.Ok) (hT : T.Ok) : (S.coin T).Ok := by
  obtain ⟨m, hm, h1⟩ := hS.exists_top le_rfl
  obtain ⟨n, hn, h2⟩ := hT.exists_top le_rfl
  have h3 : (S.coin T).top 0 = (S.coin T).vol.withDensity
      (ENNReal.ofReal (1 / 2) • Sum.elim m n) := by
    refine (top_coin S T 0).trans ?_
    rw [h1, h2, ← withDensity_sumElim S.vol T.vol hm hn]
    exact (withDensity_smul _ (hm.sumElim hn)).symm
  have e : ∀ (a : (S.coin T).Opt) {D : Set ℝ}, MeasurableSet D → (S.coin T).law a (univ ×ˢ D) =
      ENNReal.ofReal (1 / 2) * S.law a.1 (univ ×ˢ D) +
        ENNReal.ofReal (1 / 2) * T.law a.2 (univ ×ˢ D) := fun a D hD => by
    rw [← map_univ_prod (S.law a.1) (measurable_inl (β := T.Out)) hD,
      ← map_univ_prod (T.law a.2) (measurable_inr (α := S.Out)) hD]
    rfl
  have h4 : ENNReal.ofReal (1 / 2) + ENNReal.ofReal (1 / 2) = 1 := by
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  refine ok_of (fun a => ?_) (fun a => ?_) (hS.sigma_sum hT) h3 ?_
  · rw [← univ_prod_univ, e a MeasurableSet.univ, univ_prod_univ, univ_prod_univ]
    calc _ ≤ ENNReal.ofReal (1 / 2) * 1 + ENNReal.ofReal (1 / 2) * 1 := by
          gcongr
          · exact hS.mass a.1
          · exact hT.mass a.2
      _ = 1 := by rw [mul_one, h4]
  · rw [e a measurableSet_Iio, hS.later, hT.later, mul_zero, add_zero]
  · obtain ⟨a, ha⟩ := hS.some
    refine ⟨(a, Classical.arbitrary T.Opt), fun h0 => ha ?_⟩
    have h5 := e (a, Classical.arbitrary T.Opt) MeasurableSet.univ
    rw [h0] at h5
    have h6 := (add_eq_zero.1 h5.symm).1
    rw [univ_prod_univ, mul_eq_zero, Measure.measure_univ_eq_zero] at h6
    exact h6.resolve_left (ENNReal.ofReal_pos.2 (by norm_num)).ne'

/-- A lot that is seen keeps the laws.

* `C`: the results of the lot, finitely many (implicit)
* `[Fintype C]`: `C` is finite
* `hγ`, `h1`, `hU`: `∀ (c : C), 0 < γ c`; `∑ c, γ c = 1`; `∀ (c : C), (U c).Ok`
* `γ`: the chances of the lot (implicit), with `hγ`: they are positive, and `h1`: they add up to 1
* `U`: for each result of the lot what follows (implicit), with `hU`: the laws of each

The result is the laws of a wide prospect. -/
theorem ok_lot {C : Type} [Fintype C] {γ : C → ℝ} (hγ : ∀ c, 0 < γ c) (h1 : ∑ c, γ c = 1)
    {U : C → WideProspect} (hU : ∀ c, (U c).Ok) : (lot γ U).Ok := by
  choose m hm h2 using fun c => (hU c).exists_top le_rfl
  have h3 : (lot γ U).top 0 = (lot γ U).vol.withDensity fun x => m x.1 x.2 := by
    rw [top_lot hγ]
    simp only [h2]
    exact (withDensity_sigma (fun c => (U c).vol) hm fun c => ENNReal.ofReal (γ c)).symm
  have e : ∀ (f : (lot γ U).Opt) {D : Set ℝ}, MeasurableSet D → (lot γ U).law f (univ ×ˢ D) =
      ∑ c, ENNReal.ofReal (γ c) * (U c).law (f c) (univ ×ˢ D) := fun f D hD => by
    refine (_root_.sum_apply Finset.univ (fun c => ENNReal.ofReal (γ c) •
      ((U c).law (f c)).map fun p => ((⟨c, p.1⟩ : Σ c, (U c).Out), p.2)) _).trans ?_
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [← map_univ_prod ((U c).law (f c))
      (embedding_sigma (Ψ := fun c => (U c).Out) c).measurable hD]
    rfl
  refine ok_of (fun f => ?_) (fun f => ?_) (sigma_lot γ hU) h3 ?_
  · rw [← univ_prod_univ, e f MeasurableSet.univ]
    calc _ ≤ ∑ c, ENNReal.ofReal (γ c) * 1 := by
          refine Finset.sum_le_sum fun c _ => ?_
          gcongr
          rw [univ_prod_univ]
          exact (hU c).mass (f c)
      _ = 1 := by
          simp only [mul_one]
          rw [← ENNReal.ofReal_sum_of_nonneg fun c _ => (hγ c).le, h1, ENNReal.ofReal_one]
  · rw [e f measurableSet_Iio]
    exact Finset.sum_eq_zero fun c _ => by rw [(hU c).later, mul_zero]
  · choose a ha using fun c => (hU c).some
    have hC : Nonempty C := by
      by_contra h
      rw [not_nonempty_iff] at h
      simp at h1
    obtain ⟨c⟩ := hC
    refine ⟨a, fun h0 => ha c ?_⟩
    have h5 := e a MeasurableSet.univ
    rw [h0] at h5
    have h6 := (Finset.sum_eq_zero_iff.1 h5.symm) c (Finset.mem_univ c)
    rw [univ_prod_univ, mul_eq_zero, Measure.measure_univ_eq_zero] at h6
    exact h6.resolve_left (ENNReal.ofReal_pos.2 (hγ c)).ne'

end WideProspect

/-! ### The axioms -/

/-- **The five axioms, asked of all wide prospects of a class.** They are the axioms of
`Prospects.lean`, with sets of outcomes in the place of single outcomes; the first field says only
that the power in a prospect with finitely many outcomes is a real number. An axiom speaks of a
construction only where its parts belong to the class, and the first two also ask this of the
result.

* `D`: the class of wide prospects in which the axioms are asked for
* `Y`: the metric, an extended real number for each wide prospect

The result is the statement that the metric meets the axioms on this class. -/
structure FiveOn (D : WideProspect → Prop) (Y : WideProspect → EReal) : Prop where
  /-- the power in a prospect with finitely many outcomes is a real number -/
  real : ∀ S : Prospect, S.Ok → Y S.wide ≠ ⊥ ∧ Y S.wide ≠ ⊤
  /-- a change of the outcome that nobody steers does not raise power -/
  unsteered : ∀ (S : WideProspect) (Ω : Type) [MeasurableSpace Ω] (κ : Kernel S.Out Ω)
    [IsMarkovKernel κ], D S → D (S.noise κ) → Y (S.noise κ) ≤ Y S
  /-- further plans do not lower power, and what is no sooner and no surer adds nothing -/
  morePlans : ∀ (Ω : Type) [MeasurableSpace Ω] (v : Measure Ω) (A B : Type) [Nonempty A]
    [Nonempty B] (P : A → Measure (Ω × ℝ)) (Q : B → Measure (Ω × ℝ)),
      D ⟨Ω, A, P, v⟩ → D ⟨Ω, B, Q, v⟩ → (∀ a, ∃ q : PMF B, ∀ E, MeasurableSet E → ∀ t,
        P a (E ×ˢ Iic t) ≤ ∑' b, q b * Q b (E ×ˢ Iic t)) → Y ⟨Ω, A, P, v⟩ ≤ Y ⟨Ω, B, Q, v⟩
  /-- of two unrelated prospects, one after the other, the powers add up -/
  oneAfterOther : ∀ S T : WideProspect, D S → D T → Y (S.andThen T) = Y S + Y T
  /-- after a lot that is seen, power is the mean of the powers on one increasing scale -/
  seenLot : ∃ φ : EReal → EReal, StrictMono φ ∧ ∀ (C : Type) [Fintype C] (γ : C → ℝ)
    (U : C → WideProspect), (∀ c, 0 < γ c) → ∑ c, γ c = 1 → (∀ c, D (U c)) →
      φ (Y (WideProspect.lot γ U)) = ∑ c, ((γ c : ℝ) : EReal) * φ (Y (U c))
  /-- a fair lot in the place of a choice costs one bit -/
  lotForChoice : ∀ S T : WideProspect, D S → D T → Y (S.coin T) = Y (S.choice T) - 1

/-! ### The metric meets them -/

/-- **From values to bits**: `x ↦ (1/ζ) log₂ x`, with `⊥` for `0` and `⊤` for `∞`.

* `hζ`: `0 < ζ`
* `ζ`: the exponent (implicit), with `hζ`: it is positive

The result is a map that keeps the order, with its inverse. -/
noncomputable def bitsIso {ζ : ℝ} (hζ : 0 < ζ) : ℝ≥0∞ ≃o EReal :=
  (ENNReal.orderIsoRpow (1 / (ζ * Real.log 2))
    (one_div_pos.2 (mul_pos hζ (Real.log_pos one_lt_two)))).trans ENNReal.logOrderIso

/-- The metric is the value in bits.

* `hζ`: `0 < ζ`
* `ζ`: the exponent (implicit), with `hζ`: it is positive
* `r`: the rate
* `S`: the wide prospect

The result is the equation. -/
theorem widePower_eq_bitsIso {ζ : ℝ} (hζ : 0 < ζ) (r : ℝ) (S : WideProspect) :
    widePower ζ r S = bitsIso hζ (wideValue ζ r S) := by
  unfold widePower
  rw [← ENNReal.log_rpow]
  rfl

/-- Factors of the value are summands in bits.

* `hζ`: `0 < ζ`
* `ζ`: the exponent (implicit), with `hζ`: it is positive
* `x`, `y`: the two values

The result is the equation. -/
theorem bitsIso_mul {ζ : ℝ} (hζ : 0 < ζ) (x y : ℝ≥0∞) :
    bitsIso hζ (x * y) = bitsIso hζ x + bitsIso hζ y := by
  have hc : 0 ≤ 1 / (ζ * Real.log 2) :=
    (one_div_pos.2 (mul_pos hζ (Real.log_pos one_lt_two))).le
  change ENNReal.log ((x * y) ^ (1 / (ζ * Real.log 2))) =
    ENNReal.log (x ^ (1 / (ζ * Real.log 2))) + ENNReal.log (y ^ (1 / (ζ * Real.log 2)))
  rw [ENNReal.mul_rpow_of_nonneg _ _ hc, ENNReal.log_mul_add]

/-- Half the chances are one bit less.

* `hζ`: `0 < ζ`
* `ζ`: the exponent (implicit), with `hζ`: it is positive

The result is the equation. -/
theorem bitsIso_half {ζ : ℝ} (hζ : 0 < ζ) : bitsIso hζ (ENNReal.ofReal (1 / 2) ^ ζ) = -1 := by
  change ENNReal.log ((ENNReal.ofReal (1 / 2) ^ ζ) ^ (1 / (ζ * Real.log 2))) = -1
  have h2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  rw [← ENNReal.rpow_mul, ENNReal.log_rpow, ENNReal.log_ofReal_of_pos (by norm_num),
    ← EReal.coe_mul]
  have e : ζ * (1 / (ζ * Real.log 2)) * Real.log (1 / 2) = -1 := by
    rw [one_div 2, Real.log_inv]
    field_simp
  rw [e]
  rfl

/-- What is no sooner and no surer than a mixture of plans has at most the best discounted chance of
these plans.

* `Ω`, `B`: the outcomes, finitely many; the outcomes (implicit)
* `[MeasurableSpace Ω]`: the measurable sets of `Ω`
* `hr`, `hE`: `0 ≤ r`; `MeasurableSet E`
* `h`: `∀ (E : Set Ω), MeasurableSet E → ∀ (t : ℝ), μ (E ×ˢ Set.Iic t) ≤ ∑' (b : B), q b * (Q b) (E
  ×ˢ Set.Iic t)`
* `r`: the rate (implicit), with `hr`: it is not negative
* `μ`: the measure of the outcome and the time (implicit)
* `Q`: for each plan of the mixture the measure of the outcome and the time (implicit)
* `q`: the mixture, with `h`: it does at least as well for each set of outcomes and each time
* `E`: the set of outcomes (implicit), with `hE`: it is measurable

The result is the inequality. -/
theorem disc_le_iSup {r : ℝ} (hr : 0 ≤ r) {Ω B : Type} [MeasurableSpace Ω] {μ : Measure (Ω × ℝ)}
    {Q : B → Measure (Ω × ℝ)} (q : PMF B) (h : ∀ E, MeasurableSet E → ∀ t,
      μ (E ×ˢ Iic t) ≤ ∑' b, q b * Q b (E ×ˢ Iic t)) {E : Set Ω} (hE : MeasurableSet E) :
    discLaw r μ E ≤ ⨆ b, discLaw r (Q b) E := by
  have h1 : discLaw r μ ≤ discLaw r (Measure.sum fun b => q b • Q b) :=
    discLaw_mono hr fun E hE t => by
      rw [Measure.sum_apply _ (hE.prod measurableSet_Iic)]
      exact h E hE t
  refine (h1 E).trans ?_
  have h2 : discLaw r (Measure.sum fun b => q b • Q b) E = ∑' b, q b * discLaw r (Q b) E := by
    rw [discLaw_apply r _ hE, lintegral_sum_measure]
    refine tsum_congr fun b => ?_
    rw [lintegral_smul_measure, discLaw_apply r _ hE, smul_eq_mul]
  rw [h2]
  calc ∑' b, q b * discLaw r (Q b) E ≤ ∑' b, q b * ⨆ b, discLaw r (Q b) E :=
        tsum_le_tsum fun b => mul_le_mul_right (le_iSup (fun b => discLaw r (Q b) E) b) _
    _ = ⨆ b, discLaw r (Q b) E := by rw [ENNReal.tsum_mul_right, q.tsum_coe, one_mul]

/-- A mean of values, read as a sum of extended real numbers.

* `C`: the results of the lot, finitely many (implicit)
* `[Fintype C]`: `C` is finite
* `hγ`: `∀ (c : C), 0 < γ c`
* `γ`: the chances of the lot (implicit), with `hγ`: they are positive
* `v`: for each result of the lot the value

The result is the equation. -/
theorem coe_mean {C : Type} [Fintype C] {γ : C → ℝ} (hγ : ∀ c, 0 < γ c) (v : C → ℝ≥0∞) :
    ((∑ c, ENNReal.ofReal (γ c) * v c : ℝ≥0∞) : EReal) =
      ∑ c, ((γ c : ℝ) : EReal) * ((v c : ℝ≥0∞) : EReal) := by
  classical
  have e : ∀ s : Finset C, ((∑ c ∈ s, ENNReal.ofReal (γ c) * v c : ℝ≥0∞) : EReal) =
      ∑ c ∈ s, ((γ c : ℝ) : EReal) * ((v c : ℝ≥0∞) : EReal) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert c s hc ih =>
      rw [Finset.sum_insert hc, Finset.sum_insert hc, EReal.coe_ennreal_add, ih,
        EReal.coe_ennreal_mul, EReal.coe_ennreal_ofReal, max_eq_left (hγ c).le]
  exact e _

/-- **After a lot that is seen, the metric is the mean of the powers on the scale of the values.**

* `C`: the results of the lot, finitely many (implicit)
* `[Fintype C]`: `C` is finite
* `hζ`, `hr`, `hγ`, `hU`: `0 < ζ`; `0 ≤ r`; `∀ (c : C), 0 < γ c`; `∀ (c : C), (U c).Ok`
* `ζ`: the exponent (implicit), with `hζ`: it is positive
* `r`: the rate (implicit), with `hr`: it is not negative
* `γ`: the chances of the lot (implicit), with `hγ`: they are positive
* `U`: for each result of the lot what follows (implicit), with `hU`: the laws of each

The result is the equation. -/
theorem widePower_lot {ζ r : ℝ} (hζ : 0 < ζ) (hr : 0 ≤ r) {C : Type} [Fintype C] {γ : C → ℝ}
    (hγ : ∀ c, 0 < γ c) {U : C → WideProspect} (hU : ∀ c, (U c).Ok) :
    (((bitsIso hζ).symm (widePower ζ r (WideProspect.lot γ U)) : ℝ≥0∞) : EReal) =
      ∑ c, ((γ c : ℝ) : EReal) *
        (((bitsIso hζ).symm (widePower ζ r (U c)) : ℝ≥0∞) : EReal) := by
  simp only [widePower_eq_bitsIso hζ, OrderIso.symm_apply_apply]
  rw [WideProspect.value_lot hγ hU hr]
  exact coe_mean hγ _

/-- **The metric meets the five axioms on every class of wide prospects.**

* `hζ`, `hr`, `hD`: `1 ≤ ζ`; `0 ≤ r`; `∀ (S : GoalFree.WideProspect), D S → S.Ok`
* `ζ`: the exponent (implicit), with `hζ`: it is at least 1
* `r`: the rate (implicit), with `hr`: it is not negative
* `D`: the class of wide prospects (implicit), with `hD`: the laws hold in it

The result is the five axioms on this class. -/
theorem widePower_five {ζ r : ℝ} (hζ : 1 ≤ ζ) (hr : 0 ≤ r) {D : WideProspect → Prop}
    (hD : ∀ S, D S → S.Ok) : FiveOn D (widePower ζ r) := by
  have h0 : 0 < ζ := one_pos.trans_le hζ
  refine ⟨(wide_axioms hζ hr).real, ?_, ?_, ?_, ?_, ?_⟩
  · intro S Ω _ κ _ hS hN
    exact (hD S hS).power_noise_le (hD _ hN).sigma hζ hr
  · intro Ω _ v A B _ _ P Q hP hQ h
    rw [widePower_eq_bitsIso h0, widePower_eq_bitsIso h0]
    refine (bitsIso h0).monotone ?_
    rw [(hD _ hP).value_eq_cells hζ hr, (hD _ hQ).value_eq_cells hζ hr]
    refine iSup_mono fun K => iSup_mono fun hK => Finset.sum_le_sum fun B hB => ?_
    unfold cellTerm
    gcongr
    refine iSup_le fun a => ?_
    obtain ⟨q, hq⟩ := h a
    exact disc_le_iSup hr q hq (hK.meas B hB)
  · intro S T hS hT
    rw [widePower_eq_bitsIso h0, widePower_eq_bitsIso h0, widePower_eq_bitsIso h0,
      (hD S hS).value_andThen (hD T hT) h0.le hr, bitsIso_mul]
  · refine ⟨fun x => (((bitsIso h0).symm x : ℝ≥0∞) : EReal), fun x y hxy =>
      EReal.coe_ennreal_strictMono ((bitsIso h0).symm.strictMono hxy), ?_⟩
    exact fun C _ γ U hγ _ hU => widePower_lot h0 hr hγ fun c => hD _ (hU c)
  · intro S T hS hT
    rw [widePower_eq_bitsIso h0, widePower_eq_bitsIso h0,
      (hD S hS).value_coin (hD T hT) h0.le hr, bitsIso_mul, bitsIso_half, add_comm,
      sub_eq_add_neg]

end GoalFree

end SafeAgents
