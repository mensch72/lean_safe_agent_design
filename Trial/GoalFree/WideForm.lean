import Trial.GoalFree.Wide

/-!
# Power without goals: the axioms for any number of outcomes force the formula (trial, for review)

* `WideProspect.Ok.value_eq`: for `ζ ≥ 1` the count `∫ m^ζ dv` of a wide prospect (`wideValue`) is
  the supremum of the counts of all its finite descriptions.
* `widePower_wide`: for finitely many outcomes the metric is the one of prospects.
* `wideAxioms_iff`: a metric for wide prospects meets the axioms exactly if it is `widePower ζ r`
  with some `1 ≤ ζ` and `0 ≤ r`; `wideAxioms_existsUnique`: for one pair of numbers only.

**Status**: no `sorry`.
-/

namespace SafeAgents

open MeasureTheory Set

open scoped ENNReal

namespace GoalFree

variable {ζ r : ℝ}

/-! ### Discounted laws and their densities -/

namespace WideProspect

variable {S : WideProspect}

/-- the discounted law of a set of outcomes is the mean of `e^(−r D)` on the event that the outcome
is in it.

* `hB`: `MeasurableSet B`
* `S`: the wide prospect
* `r`: the rate
* `a`: the plan
* `B`: the set (implicit), with `hB`: it is measurable

The result is the equation. -/
theorem disc_apply (S : WideProspect) (r : ℝ) (a : S.Opt) {B : Set S.Out} (hB : MeasurableSet B) :
    S.disc r a B = ∫⁻ p in B ×ˢ univ, ENNReal.ofReal (Real.exp (-(r * p.2))) ∂S.law a := by
  unfold disc
  rw [Measure.map_apply measurable_fst hB, withDensity_apply _ (measurable_fst hB), ← prod_univ]

/-- the discounted chance of a set in a finite description.

* `hB`: `MeasurableSet ↑B`
* `S`: the wide prospect
* `r`: the rate
* `T`: the sets of the description (implicit)
* `a`: the plan
* `B`: one of the sets, with `hB`: it is measurable

The result is the equation. -/
theorem meanDisc_seen (S : WideProspect) (r : ℝ) {T : Finset (Set S.Out)} (a : S.Opt) (B : T)
    (hB : MeasurableSet (B : Set S.Out)) :
    meanDisc r ((S.seen T).law a B) = S.disc r a B := by
  rw [S.disc_apply r a hB]
  show ∫⁻ d, _ ∂(((S.law a).restrict _).map Prod.snd) = _
  rw [lintegral_map (measurable_disc r) measurable_snd]

/-- the discounted law gives no chance to a set of volume 0.

* `hS`: `S.Ok`
* `S`: the wide prospect (implicit), with `hS`: its laws
* `r`: the rate
* `a`: the plan

The result is absolute continuity with respect to the volume. -/
theorem Ok.disc_ac (hS : S.Ok) (r : ℝ) (a : S.Opt) : S.disc r a ≪ S.vol :=
  Measure.AbsolutelyContinuous.mk fun B hB h0 => by
    rw [S.disc_apply r a hB, Measure.restrict_eq_zero.2 (hS.null a B hB h0),
      lintegral_zero_measure]

/-- a discounted chance is at most 1.

* `hS`, `hr`: `S.Ok`; `0 ≤ r`
* `S`: the wide prospect (implicit), with `hS`: its laws
* `r`: the rate (implicit), with `hr`: it is not negative
* `a`: the plan
* `B`: the set of outcomes

The result is the inequality. -/
theorem Ok.disc_le_one (hS : S.Ok) (hr : 0 ≤ r) (a : S.Opt) (B : Set S.Out) :
    S.disc r a B ≤ 1 := by
  refine (measure_mono (subset_univ B)).trans ?_
  rw [S.disc_apply r a MeasurableSet.univ, univ_prod_univ, Measure.restrict_univ]
  refine le_trans ?_ (hS.mass a)
  rw [← lintegral_one]
  refine lintegral_mono_ae ?_
  have h' : ∀ᵐ p ∂S.law a, p ∉ (univ : Set S.Out) ×ˢ Iio (0 : ℝ) :=
    measure_eq_zero_iff_ae_notMem.1 (hS.later a)
  filter_upwards [h'] with p hp
  have h0 : 0 ≤ p.2 := not_lt.1 fun h => hp ⟨mem_univ _, h⟩
  rw [← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal (Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hr h0)))

/-- the discounted laws have densities, and the least measure above all of them has the supremum of
countably many of these densities as its density.

* `hS`, `hr`: `S.Ok`; `0 ≤ r`
* `S`: the wide prospect (implicit), with `hS`: its laws
* `r`: the rate (implicit), with `hr`: it is not negative

The result is the existence of the densities `f a` and of a sequence `e` of plans. -/
theorem Ok.exists_density (hS : S.Ok) (hr : 0 ≤ r) :
    ∃ (f : S.Opt → S.Out → ℝ≥0∞) (e : ℕ → S.Opt), (∀ a, Measurable (f a)) ∧
      (∀ a, S.disc r a = S.vol.withDensity (f a)) ∧
      S.top r = S.vol.withDensity fun y => ⨆ n, f (e n) y := by
  have := hS.sigma
  have : ∀ a, IsFiniteMeasure (S.disc r a) := fun a =>
    ⟨(hS.disc_le_one hr a univ).trans_lt ENNReal.one_lt_top⟩
  have hf : ∀ a, Measurable ((S.disc r a).rnDeriv S.vol) := fun a =>
    Measure.measurable_rnDeriv _ _
  have hd : ∀ a, S.disc r a = S.vol.withDensity ((S.disc r a).rnDeriv S.vol) := fun a =>
    (Measure.withDensity_rnDeriv_eq _ _ (hS.disc_ac r a)).symm
  obtain ⟨e, he⟩ := exists_iSup_withDensity (v := S.vol) hf
  exact ⟨fun a => (S.disc r a).rnDeriv S.vol, e, hf, hd, (iSup_congr hd).trans he⟩

/-! ### The count and the finite descriptions -/

/-- **The count is the supremum over all finite descriptions**, in terms of what each set adds
(`cellTerm`).

* `hS`, `hζ`, `hr`: `S.Ok`; `1 ≤ ζ`; `0 ≤ r`
* `S`: the wide prospect (implicit), with `hS`: its laws
* `ζ`: the exponent (implicit), with `hζ`: it is at least 1
* `r`: the rate (implicit), with `hr`: it is not negative

The result is the equation. -/
theorem Ok.value_eq_cells (hS : S.Ok) (hζ : 1 ≤ ζ) (hr : 0 ≤ r) :
    wideValue ζ r S = ⨆ (T : Finset (Set S.Out)) (_ : IsCells S.vol T),
      ∑ B ∈ T, cellTerm ζ S.vol (S.disc r) B := by
  have := hS.sigma
  obtain ⟨f, e, hf, hd, ht⟩ := hS.exists_density hr
  have h1 : wideValue ζ r S = ∫⁻ y, (⨆ n, f (e n) y) ^ ζ ∂S.vol := by
    unfold wideValue
    rw [ht]
    refine lintegral_congr_ae ?_
    filter_upwards [Measure.rnDeriv_withDensity S.vol (Measurable.iSup fun n => hf (e n))]
      with y hy
    rw [hy]
  refine le_antisymm ?_ (iSup₂_le fun T hT => ?_)
  · rw [h1, lintegral_iSup_rpow_eq (q := fun n => S.disc r (e n)) hζ (fun n => hf (e n))
      fun n B hB => by rw [hd, withDensity_apply _ hB]]
    refine iSup₂_mono fun T _ => Finset.sum_le_sum fun B _ => ?_
    unfold cellTerm
    refine mul_le_mul' le_rfl (ENNReal.rpow_le_rpow ?_ (one_pos.le.trans hζ))
    exact iSup_le fun n => le_iSup (fun a => S.disc r a B) (e n)
  · rw [h1]
    refine sum_cellTerm_le hζ (Measurable.iSup fun n => hf (e n)).aemeasurable
      (fun a B hB => ?_) hT
    rw [← withDensity_apply _ hB, ← ht]
    exact (le_iSup (fun a => S.disc r a) a) B

/-- a finite description of which something can be reached is a prospect with its laws.

* `hS`, `hT`: `S.Ok`; `S.Cells T`
* `S`: the wide prospect (implicit), with `hS`: its laws
* `T`: the sets (implicit), with `hT`: they are a finite description of which something can be
  reached

The result is the conjunction of the laws. -/
theorem Ok.seen (hS : S.Ok) {T : Finset (Set S.Out)} (hT : S.Cells T) : (S.seen T).Ok where
  mass := fun a => by
    have h : ∀ B : T, (S.seen T).law a B univ = S.law a ((B : Set S.Out) ×ˢ univ) := fun B => by
      show ((S.law a).restrict _).map Prod.snd univ = _
      rw [Measure.map_apply measurable_snd MeasurableSet.univ, preimage_univ,
        Measure.restrict_apply_univ]
    calc ∑ B : T, (S.seen T).law a B univ
        = ∑ B : T, S.law a ((B : Set S.Out) ×ˢ univ) := Finset.sum_congr rfl fun B _ => h B
      _ = ∑ B ∈ T, S.law a (B ×ˢ univ) :=
          Finset.sum_coe_sort T fun B : Set S.Out => S.law a (B ×ˢ univ)
      _ = S.law a (⋃ B ∈ T, B ×ˢ univ) := by
          refine (measure_biUnion_finset (fun B hB B' hB' hne => ?_)
            fun B hB => (hT.meas B hB).prod MeasurableSet.univ).symm
          exact Set.disjoint_left.2 fun p h1 h2 =>
            (Set.disjoint_left.1 (hT.apart hB hB' hne)) h1.1 h2.1
      _ ≤ S.law a univ := measure_mono (subset_univ _)
      _ ≤ 1 := hS.mass a
  later := fun a B => by
    show ((S.law a).restrict _).map Prod.snd (Iio 0) = 0
    rw [Measure.map_apply measurable_snd measurableSet_Iio, ← univ_prod]
    exact Measure.restrict_le_self.absolutelyContinuous (hS.later a)
  vol := fun B : T => ENNReal.toReal_pos (hT.pos B.1 B.2) (hT.fin B.1 B.2)
  some := by
    obtain ⟨a, B, hB, h⟩ := hT.some
    refine ⟨a, ⟨B, hB⟩, fun h0 => h ?_⟩
    have h1 : ((S.law a).restrict (B ×ˢ univ)).map Prod.snd univ = 0 := by
      have := congrArg (fun μ : Measure ℝ => μ univ) h0
      exact this
    rwa [Measure.map_apply measurable_snd MeasurableSet.univ, preimage_univ,
      Measure.restrict_apply_univ] at h1

/-- the count of a finite description is the sum of what its sets add.

* `hS`, `hT`, `hζ`, `hr`: `S.Ok`; `S.Cells T`; `0 < ζ`; `0 ≤ r`
* `S`: the wide prospect (implicit), with `hS`: its laws
* `T`: the sets (implicit), with `hT`: they are a finite description of which something can be
  reached
* `ζ`: the exponent (implicit), with `hζ`: it is positive
* `r`: the rate (implicit), with `hr`: it is not negative

The result is the equation. -/
theorem Ok.ofReal_value_seen (hS : S.Ok) {T : Finset (Set S.Out)} (hT : S.Cells T) (hζ : 0 < ζ)
    (hr : 0 ≤ r) : ENNReal.ofReal (prospectValue ζ r (S.seen T)) =
      ∑ B ∈ T, cellTerm ζ S.vol (S.disc r) B := by
  have hO := hS.seen hT
  unfold prospectValue
  rw [ENNReal.ofReal_sum_of_nonneg fun B _ => mul_nonneg (Real.rpow_nonneg (hO.vol B).le _)
    (Real.rpow_nonneg (Prospect.best_nonneg _ _ _) _), ← Finset.sum_coe_sort T]
  refine Finset.sum_congr rfl fun B _ => ?_
  have hv : ENNReal.ofReal ((S.seen T).vol B) = S.vol (B : T).1 :=
    ENNReal.ofReal_toReal (hT.fin (B : T).1 (B : T).2)
  rw [ENNReal.ofReal_mul (Real.rpow_nonneg (hO.vol B).le _),
    ← ENNReal.ofReal_rpow_of_pos (hO.vol B), hv,
    ← ENNReal.ofReal_rpow_of_nonneg (Prospect.best_nonneg _ _ _) hζ.le, hO.ofReal_best hr B]
  unfold cellTerm
  congr 2
  exact iSup_congr fun a => S.meanDisc_seen r a B (hT.meas (B : T).1 (B : T).2)

/-- every wide prospect has a finite description of which something can be reached.

* `hS`: `S.Ok`
* `S`: the wide prospect (implicit), with `hS`: its laws

The result is the existence of the sets. -/
theorem Ok.exists_cells (hS : S.Ok) : ∃ T, S.Cells T := by
  have := hS.sigma
  obtain ⟨a, ha⟩ := hS.some
  by_contra! h
  refine ha (Measure.measure_univ_eq_zero.1 ?_)
  have hU : (univ : Set (S.Out × ℝ)) = ⋃ n, spanningSets S.vol n ×ˢ univ := by
    rw [← iUnion_prod_const, iUnion_spanningSets, univ_prod_univ]
  rw [hU]
  refine measure_iUnion_null fun n => ?_
  by_contra hn
  refine h {spanningSets S.vol n} ⟨⟨?_, ?_, ?_, ?_⟩, a, _, Finset.mem_singleton_self _, hn⟩
  · intro B hB
    rw [Finset.mem_singleton.1 hB]
    exact measurableSet_spanningSets _ _
  · rw [Finset.coe_singleton]
    exact pairwiseDisjoint_singleton _ _
  · intro B hB h0
    rw [Finset.mem_singleton.1 hB] at h0
    exact hn (hS.null a _ (measurableSet_spanningSets _ _) h0)
  · intro B hB
    rw [Finset.mem_singleton.1 hB]
    exact (measure_spanningSets_lt_top _ _).ne

/-- **The count of a wide prospect is the supremum of the counts of its finite descriptions.**

* `hS`, `hζ`, `hr`: `S.Ok`; `1 ≤ ζ`; `0 ≤ r`
* `S`: the wide prospect (implicit), with `hS`: its laws
* `ζ`: the exponent (implicit), with `hζ`: it is at least 1
* `r`: the rate (implicit), with `hr`: it is not negative

The result is the equation between extended nonnegative reals. -/
theorem Ok.value_eq (hS : S.Ok) (hζ : 1 ≤ ζ) (hr : 0 ≤ r) :
    wideValue ζ r S = ⨆ (T : Finset (Set S.Out)) (_ : S.Cells T),
      ENNReal.ofReal (prospectValue ζ r (S.seen T)) := by
  have hζ0 : 0 < ζ := one_pos.trans_le hζ
  rw [hS.value_eq_cells hζ hr]
  refine le_antisymm (iSup₂_le fun T hT => ?_) (iSup₂_le fun T hT => ?_)
  · by_cases h : ∃ a, ∃ B ∈ T, S.law a (B ×ˢ univ) ≠ 0
    · exact le_iSup₂_of_le T ⟨hT, h⟩ (hS.ofReal_value_seen ⟨hT, h⟩ hζ0 hr).ge
    · push Not at h
      rw [Finset.sum_eq_zero]
      · exact zero_le
      intro B hB
      have h0 : ⨆ a, S.disc r a B = 0 := by
        refine le_antisymm (iSup_le fun a => ?_) zero_le
        rw [S.disc_apply r a (hT.meas B hB), Measure.restrict_eq_zero.2 (h a B hB),
          lintegral_zero_measure]
      unfold cellTerm
      rw [h0, ENNReal.zero_rpow_of_pos hζ0, mul_zero]
  · exact le_iSup₂_of_le T hT.toIsCells (hS.ofReal_value_seen hT hζ0 hr).le

/-! ### The metric and the finite descriptions -/

/-- the power in a prospect, written with the logarithm for extended reals.

* `hζ`, `hr`, `hP`: `0 < ζ`; `0 ≤ r`; `P.Ok`
* `ζ`: the exponent (implicit), with `hζ`: it is positive
* `r`: the rate (implicit), with `hr`: it is not negative
* `P`: the prospect (implicit), with `hP`: its laws

The result is the equation. -/
theorem coe_prospectPower (hζ : 0 < ζ) (hr : 0 ≤ r) {P : Prospect} (hP : P.Ok) :
    ((prospectPower ζ r P : ℝ) : EReal) =
      ((1 / (ζ * Real.log 2) : ℝ) : EReal) *
        ENNReal.log (ENNReal.ofReal (prospectValue ζ r P)) := by
  rw [ENNReal.log_ofReal_of_pos (prospectValue_pos ζ hr hP), ← EReal.coe_mul]
  congr 1
  unfold prospectPower Real.logb
  have : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  field_simp

/-- **The power in a wide prospect is the supremum of the powers in its finite descriptions.**

* `hS`, `hζ`, `hr`: `S.Ok`; `1 ≤ ζ`; `0 ≤ r`
* `S`: the wide prospect (implicit), with `hS`: its laws
* `ζ`: the exponent (implicit), with `hζ`: it is at least 1
* `r`: the rate (implicit), with `hr`: it is not negative

The result is the equation between extended reals. -/
theorem Ok.power_eq (hS : S.Ok) (hζ : 1 ≤ ζ) (hr : 0 ≤ r) :
    widePower ζ r S = ⨆ (T : Finset (Set S.Out)) (_ : S.Cells T),
      ((prospectPower ζ r (S.seen T) : ℝ) : EReal) := by
  have hζ0 : 0 < ζ := one_pos.trans_le hζ
  have hc : 0 < 1 / (ζ * Real.log 2) := one_div_pos.2 (mul_pos hζ0 (Real.log_pos one_lt_two))
  have hiso : ∀ x : ℝ≥0∞, ((1 / (ζ * Real.log 2) : ℝ) : EReal) * ENNReal.log x =
      ((ENNReal.orderIsoRpow _ hc).trans ENNReal.logOrderIso) x := fun x => by
    rw [← ENNReal.log_rpow]; rfl
  unfold widePower
  rw [hS.value_eq hζ hr, hiso, OrderIso.map_iSup]
  refine iSup_congr fun T => ?_
  rw [OrderIso.map_iSup]
  refine iSup_congr fun hT => ?_
  rw [← hiso, coe_prospectPower hζ0 hr (hS.seen hT)]

end WideProspect

/-! ### Finitely many outcomes -/

namespace Prospect

variable {S : Prospect}

/-- the outcomes of a prospect, read as a wide prospect, are finitely many

* `S`: a prospect -/
instance (S : Prospect) : Fintype S.wide.Out := S.fin

/-- all sets of them can be told apart

* `S`: a prospect -/
instance (S : Prospect) : DiscreteMeasurableSpace S.wide.Out := ⟨fun _ => trivial⟩

/-- the integral over the volume of finitely many outcomes is a sum.

* `S`: the prospect
* `g`: the integrand

The result is the equation. -/
theorem lintegral_wide_vol (S : Prospect) (g : S.wide.Out → ℝ≥0∞) :
    ∫⁻ y, g y ∂S.wide.vol = ∑ y : S.wide.Out, ENNReal.ofReal (S.vol y) * g y := by
  show ∫⁻ y, g y ∂(∑ y : S.wide.Out, ENNReal.ofReal (S.vol y) • Measure.dirac y) = _
  rw [lintegral_finsetSum_measure]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [lintegral_smul_measure, lintegral_dirac, smul_eq_mul]

/-- the integral over the law of a plan with finitely many outcomes is a sum of integrals over the
time.

* `hg`: `Measurable g`
* `S`: the prospect
* `a`: the plan
* `g`: the integrand, with `hg`: it is measurable

The result is the equation. -/
theorem lintegral_wide_law (S : Prospect) (a : S.Opt) (g : S.wide.Out × ℝ → ℝ≥0∞)
    (hg : Measurable g) :
    ∫⁻ p, g p ∂S.wide.law a = ∑ y : S.wide.Out, ∫⁻ d, g (y, d) ∂S.law a y := by
  show ∫⁻ p, g p ∂(∑ y : S.wide.Out, (S.law a y).map (Prod.mk y)) = _
  rw [lintegral_finsetSum_measure]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [lintegral_map hg measurable_prodMk_left]

/-- the volume of a set of finitely many outcomes.

* `S`: the prospect
* `B`: the set

The result is the equation; the sum runs over the members of `B`. -/
theorem wide_vol_apply (S : Prospect) (B : Set S.wide.Out) :
    S.wide.vol B = ∑ y : S.wide.Out, B.indicator (fun y => ENNReal.ofReal (S.vol y)) y := by
  rw [← lintegral_indicator_one (MeasurableSet.of_discrete (s := B)), S.lintegral_wide_vol]
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases h : y ∈ B <;> simp [h]

/-- the chance that the outcome is in a set and the time in another one.

* `hD`: `MeasurableSet D`
* `S`: the prospect
* `a`: the plan
* `B`: the set of outcomes
* `D`: the set of times (implicit), with `hD`: it is measurable

The result is the equation; the sum runs over the members of `B`. -/
theorem wide_law_apply (S : Prospect) (a : S.Opt) (B : Set S.wide.Out) {D : Set ℝ}
    (hD : MeasurableSet D) : S.wide.law a (B ×ˢ D) =
      ∑ y : S.wide.Out, B.indicator (fun y => S.law a y D) y := by
  have hBD : MeasurableSet (B ×ˢ D) := (MeasurableSet.of_discrete (s := B)).prod hD
  rw [← lintegral_indicator_one hBD, S.lintegral_wide_law a _ (measurable_one.indicator hBD)]
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases h : y ∈ B
  · rw [indicator_of_mem h, ← lintegral_indicator_one hD]
    refine lintegral_congr fun d => ?_
    by_cases h' : d ∈ D <;> simp [h, h']
  · rw [indicator_of_notMem h]
    simp [h]

/-- the discounted chance of a set of finitely many outcomes.

* `S`: the prospect
* `r`: the rate
* `a`: the plan
* `B`: the set

The result is the equation; the sum runs over the members of `B`. -/
theorem disc_wide (S : Prospect) (r : ℝ) (a : S.Opt) (B : Set S.wide.Out) :
    S.wide.disc r a B =
      ∑ y : S.wide.Out, B.indicator (fun y => meanDisc r (S.law a y)) y := by
  have hB : MeasurableSet B := MeasurableSet.of_discrete
  have hg : Measurable fun p : S.wide.Out × ℝ => ENNReal.ofReal (Real.exp (-(r * p.2))) := by
    fun_prop
  have hBu : MeasurableSet (B ×ˢ (univ : Set ℝ)) := hB.prod MeasurableSet.univ
  rw [S.wide.disc_apply r a hB, ← lintegral_indicator hBu,
    S.lintegral_wide_law a _ (hg.indicator hBu)]
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases h : y ∈ B
  · rw [indicator_of_mem h]
    refine lintegral_congr fun d => ?_
    simp [h]
  · rw [indicator_of_notMem h]
    simp [h]

/-- **A prospect with its laws is a wide prospect with its laws.**

* `hS`: `S.Ok`
* `S`: the prospect (implicit), with `hS`: its laws

The result is the conjunction of the laws. -/
theorem Ok.wide (hS : S.Ok) : S.wide.Ok where
  mass := fun a => by
    rw [← univ_prod_univ, S.wide_law_apply a _ MeasurableSet.univ]
    simp only [indicator_univ]
    exact hS.mass a
  later := fun a => by
    rw [S.wide_law_apply a _ measurableSet_Iio]
    simp only [indicator_univ]
    exact Finset.sum_eq_zero fun y _ => hS.later a y
  sigma := by
    have : IsFiniteMeasure S.wide.vol := ⟨by
      rw [S.wide_vol_apply]
      simp only [indicator_univ]
      exact ENNReal.sum_lt_top.2 fun y _ => ENNReal.ofReal_lt_top⟩
    infer_instance
  null := fun a B _ h0 => by
    rw [S.wide_vol_apply, Finset.sum_eq_zero_iff] at h0
    rw [S.wide_law_apply a _ MeasurableSet.univ]
    refine Finset.sum_eq_zero fun y hy => ?_
    by_cases h : y ∈ B
    · have := h0 y hy
      rw [indicator_of_mem h] at this
      exact absurd this (ENNReal.ofReal_pos.2 (hS.vol y)).ne'
    · exact indicator_of_notMem h _
  some := by
    obtain ⟨a, y, h⟩ := hS.some
    refine ⟨a, fun h0 => h ?_⟩
    have h1 : S.wide.law a (({y} : Set S.wide.Out) ×ˢ univ) = 0 := by
      rw [h0]; rfl
    rw [S.wide_law_apply a _ MeasurableSet.univ, Finset.sum_eq_zero_iff] at h1
    have h2 : ({y} : Set S.wide.Out).indicator (fun y => S.law a y univ) y = S.law a y univ :=
      indicator_of_mem (show y ∈ ({y} : Set S.wide.Out) from mem_singleton y) _
    exact Measure.measure_univ_eq_zero.1 (h2.symm.trans (h1 y (Finset.mem_univ _)))

/-- for finitely many outcomes the least measure above the discounted laws of all plans has the best
discounted chance of each outcome, divided by its volume, as the density.

* `hS`: `S.Ok`
* `S`: the prospect (implicit), with `hS`: its laws
* `r`: the rate

The result is the equation between measures. -/
theorem Ok.top_wide (hS : S.Ok) (r : ℝ) : S.wide.top r =
    S.wide.vol.withDensity fun y : S.wide.Out =>
      (⨆ a, meanDisc r (S.law a y)) / ENNReal.ofReal (S.vol y) := by
  have hv : ∀ y : S.wide.Out, ENNReal.ofReal (S.vol y) ≠ 0 := fun y =>
    (ENNReal.ofReal_pos.2 (hS.vol y)).ne'
  have happ : ∀ B : Set S.wide.Out, (S.wide.vol.withDensity fun y : S.wide.Out =>
      (⨆ a, meanDisc r (S.law a y)) / ENNReal.ofReal (S.vol y)) B =
        ∑ y : S.wide.Out, B.indicator (fun y => ⨆ a, meanDisc r (S.law a y)) y := by
    intro B
    have hB : MeasurableSet B := MeasurableSet.of_discrete
    rw [withDensity_apply _ hB, ← lintegral_indicator hB, S.lintegral_wide_vol]
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases h : y ∈ B
    · rw [indicator_of_mem h, indicator_of_mem h,
        ENNReal.mul_div_cancel (hv y) ENNReal.ofReal_ne_top]
    · rw [indicator_of_notMem h, indicator_of_notMem h, mul_zero]
  refine le_antisymm (iSup_le fun a => Measure.le_iff.2 fun B _ => ?_)
    (Measure.le_iff.2 fun B _ => ?_)
  · refine (le_of_eq (S.disc_wide r a B)).trans ?_
    rw [happ]
    refine Finset.sum_le_sum fun y _ => indicator_le_indicator ?_
    exact le_iSup (fun a => meanDisc r (S.law a y)) a
  · rw [happ]
    have h1 : ∀ y : S.wide.Out, ⨆ a, meanDisc r (S.law a y) ≤ S.wide.top r {y} := fun y => by
      refine iSup_le fun a => le_trans (le_of_eq ?_) (le_iSup (fun a => S.wide.disc r a) a {y})
      refine Eq.trans ?_ (S.disc_wide r a {y}).symm
      rw [Finset.sum_eq_single y]
      · exact (indicator_of_mem (show y ∈ ({y} : Set S.wide.Out) from mem_singleton y)
          fun y => meanDisc r (S.law a y)).symm
      · exact fun z _ hz => indicator_of_notMem hz _
      · exact fun h => absurd (Finset.mem_univ y) h
    classical
    calc ∑ y : S.wide.Out, B.indicator (fun y => ⨆ a, meanDisc r (S.law a y)) y
        ≤ ∑ y : S.wide.Out, B.indicator (fun y => S.wide.top r {y}) y :=
          Finset.sum_le_sum fun y _ => indicator_le_indicator (h1 y)
      _ = ∑ y ∈ Finset.univ.filter (· ∈ B), S.wide.top r {y} := by
          rw [Finset.sum_filter]
          exact Finset.sum_congr rfl fun y _ => by simp [indicator_apply]
      _ = S.wide.top r (Finset.univ.filter (· ∈ B) : Finset S.wide.Out) :=
          sum_measure_singleton
      _ ≤ S.wide.top r B := measure_mono fun y hy => by simpa using hy

/-- **For finitely many outcomes the count is the one of prospects.**

* `hS`, `hζ`, `hr`: `S.Ok`; `0 < ζ`; `0 ≤ r`
* `S`: the prospect (implicit), with `hS`: its laws
* `ζ`: the exponent (implicit), with `hζ`: it is positive
* `r`: the rate (implicit), with `hr`: it is not negative

The result is the equation. -/
theorem Ok.wideValue_wide (hS : S.Ok) (hζ : 0 < ζ) (hr : 0 ≤ r) :
    wideValue ζ r S.wide = ENNReal.ofReal (prospectValue ζ r S) := by
  have := hS.wide.sigma
  unfold wideValue
  rw [hS.top_wide r]
  have h1 := Measure.rnDeriv_withDensity S.wide.vol
    (Measurable.of_discrete (f := fun y : S.wide.Out =>
      (⨆ a, meanDisc r (S.law a y)) / ENNReal.ofReal (S.vol y)))
  rw [lintegral_congr_ae (h1.mono fun y hy => by rw [hy]), S.lintegral_wide_vol]
  unfold prospectValue
  rw [ENNReal.ofReal_sum_of_nonneg fun y _ => mul_nonneg (Real.rpow_nonneg (hS.vol y).le _)
    (Real.rpow_nonneg (best_nonneg _ _ _) _)]
  refine Finset.sum_congr rfl fun y _ => ?_
  have hv : ENNReal.ofReal (S.vol y) ≠ 0 := (ENNReal.ofReal_pos.2 (hS.vol y)).ne'
  rw [ENNReal.ofReal_mul (Real.rpow_nonneg (hS.vol y).le _),
    ← ENNReal.ofReal_rpow_of_pos (hS.vol y),
    ← ENNReal.ofReal_rpow_of_nonneg (S.best_nonneg r y) hζ.le, hS.ofReal_best hr y,
    ENNReal.div_rpow_of_nonneg _ _ hζ.le, ENNReal.rpow_sub _ _ hv ENNReal.ofReal_ne_top,
    ENNReal.rpow_one, div_eq_mul_inv, div_eq_mul_inv]
  ring

end Prospect

/-- **For finitely many outcomes the metric is the one of prospects.**

* `hζ`, `hr`, `hS`: `0 < ζ`; `0 ≤ r`; `S.Ok`
* `ζ`: the exponent (implicit), with `hζ`: it is positive
* `r`: the rate (implicit), with `hr`: it is not negative
* `S`: the prospect (implicit), with `hS`: its laws

The result is the equation. -/
theorem widePower_wide (hζ : 0 < ζ) (hr : 0 ≤ r) {S : Prospect} (hS : S.Ok) :
    widePower ζ r S.wide = ((prospectPower ζ r S : ℝ) : EReal) := by
  rw [WideProspect.coe_prospectPower hζ hr hS]
  unfold widePower
  rw [hS.wideValue_wide hζ hr]

/-! ### The characterisation -/

/-- **The metric meets the axioms.**

* `hζ`, `hr`: `1 ≤ ζ`; `0 ≤ r`
* `ζ`: the exponent (implicit), with `hζ`: it is at least 1
* `r`: the rate (implicit), with `hr`: it is not negative

The result is the conjunction of the axioms. -/
theorem wide_axioms (hζ : 1 ≤ ζ) (hr : 0 ≤ r) : WideAxioms (widePower ζ r) := by
  have hζ0 : 0 < ζ := one_pos.trans_le hζ
  refine ⟨fun S hS => ?_, (prospect_axioms hζ hr).congr fun S hS => ?_, fun S hS => ?_⟩
  · rw [widePower_wide hζ0 hr hS]
    exact ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _⟩
  · rw [widePower_wide hζ0 hr hS, EReal.toReal_coe]
  · rw [hS.power_eq hζ hr]
    exact iSup_congr fun T => iSup_congr fun hT => (widePower_wide hζ0 hr (hS.seen hT)).symm

/-- a metric that meets the axioms, on a prospect with finitely many outcomes, from its real value.

* `hY`, `h`, `hS`: `GoalFree.WideAxioms Y`; `∀ (S : GoalFree.Prospect), S.Ok → (Y S.wide).toReal = X
  S`; `S.Ok`
* `Y`: the metric (implicit), with `hY`: the axioms
* `X`: the real values on prospects (implicit), with `h`: they are those of `Y`
* `S`: the prospect (implicit), with `hS`: its laws

The result is the equation between extended reals. -/
theorem WideAxioms.wide_eq {Y : WideProspect → EReal} (hY : WideAxioms Y) {X : Prospect → ℝ}
    (h : ∀ S : Prospect, S.Ok → (Y S.wide).toReal = X S) {S : Prospect} (hS : S.Ok) :
    Y S.wide = ((X S : ℝ) : EReal) := by
  rw [← h S hS, EReal.coe_toReal (hY.real S hS).2 (hY.real S hS).1]

/-- **The axioms for any number of outcomes hold exactly for the metric of the published note.**

* `Y`: the metric

The result is the equivalence: the axioms hold if and only if there are `1 ≤ ζ` and `0 ≤ r` with
which `Y` is `widePower ζ r` on all wide prospects with their laws. -/
theorem wideAxioms_iff (Y : WideProspect → EReal) : WideAxioms Y ↔
    ∃ ζ r : ℝ, 1 ≤ ζ ∧ 0 ≤ r ∧ ∀ S : WideProspect, S.Ok → Y S = widePower ζ r S := by
  constructor
  · intro hY
    obtain ⟨ζ, r, hζ, hr, h⟩ := hY.five.unique
    refine ⟨ζ, r, hζ, hr, fun S hS => ?_⟩
    rw [hY.seen S hS, hS.power_eq hζ hr]
    exact iSup_congr fun T => iSup_congr fun hT => hY.wide_eq h (hS.seen hT)
  · rintro ⟨ζ, r, hζ, hr, h⟩
    have hW := wide_axioms hζ hr
    refine ⟨fun S hS => ?_, hW.five.congr fun S hS => ?_, fun S hS => ?_⟩
    · rw [h _ hS.wide]; exact hW.real S hS
    · rw [h _ hS.wide]
    · rw [h S hS, hW.seen S hS]
      exact iSup_congr fun T => iSup_congr fun hT => (h _ (hS.seen hT).wide).symm

/-- **And for one pair of numbers only.**

* `Y`: the metric

The result is the equivalence: the axioms hold if and only if there is exactly one such pair `(ζ,
r)`. -/
theorem wideAxioms_existsUnique (Y : WideProspect → EReal) : WideAxioms Y ↔
    ∃! p : ℝ × ℝ, 1 ≤ p.1 ∧ 0 ≤ p.2 ∧ ∀ S : WideProspect, S.Ok → Y S = widePower p.1 p.2 S := by
  rw [wideAxioms_iff]
  constructor
  · rintro ⟨ζ, r, hζ, hr, h⟩
    refine ⟨(ζ, r), ⟨hζ, hr, h⟩, ?_⟩
    rintro ⟨ζ', r'⟩ ⟨hζ', hr', h'⟩
    have h1 : ∀ S : Prospect, S.Ok → prospectPower ζ r S = prospectPower ζ' r' S := by
      intro S hS
      have e := (h _ hS.wide).symm.trans (h' _ hS.wide)
      rw [widePower_wide (one_pos.trans_le hζ) hr hS,
        widePower_wide (one_pos.trans_le hζ') hr' hS] at e
      exact EReal.coe_injective e
    have h2 := (prospectAxioms_existsUnique (prospectPower ζ r)).1 (prospect_axioms hζ hr)
    exact h2.unique ⟨hζ', hr', h1⟩ ⟨hζ, hr, fun _ _ => rfl⟩
  · rintro ⟨p, ⟨h1, h2, h3⟩, -⟩
    exact ⟨p.1, p.2, h1, h2, h3⟩

end GoalFree

end SafeAgents
