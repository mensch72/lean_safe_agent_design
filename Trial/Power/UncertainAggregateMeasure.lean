import Trial.Power.UncertainMeasureMetric

/-!
# The models-last time rule on an arbitrary measure space

`aggregateLevel` averages powerlessness over the model space and then converts the
result back to a level.  With a common discount and transition matrix, integration of
the per-model `TimeRule` gives the same rule for these aggregate levels.  Integrability
is explicit: measurability alone does not bound the possibly unbounded values of
`lowOf`.  On a probability space, strict positivity of every `lowOf` value supplies
the positive-integral hypotheses needed to undo `levelL`.
-/

noncomputable section

open MeasureTheory Filter Set
open scoped BigOperators ENNReal NNReal
open Finset SafeAgents.WholeLow SafeAgents.WholeAgg SafeAgents.Uncertain.MeasureMetric

namespace SafeAgents.Uncertain.AggregateMeasure

variable {M : Type*} [MeasurableSpace M]

/-- The models-last aggregate of a model- and situation-dependent level.  At each
situation `s`, average `lowOf η (X m s)` over `m`, then apply `levelL η`. -/
noncomputable def aggregateLevel {S : Type*} (η : ℝ) (μ : Measure M)
    (X : M → S → ℝ) : S → ℝ :=
  fun s => levelPMeasure η μ (fun m => X m s)

/-- On a probability space, an integrable family of powerlessness values has a
strictly positive integral. -/
theorem integral_lowOf_pos {μ : Measure M} [IsProbabilityMeasure μ]
    {η : ℝ} (f : M → ℝ) (hf : Integrable (fun m => lowOf η (f m)) μ) :
    0 < ∫ m, lowOf η (f m) ∂μ := by
  refine lt_of_le_of_ne (integral_nonneg fun m => (lowOf_pos η (f m)).le) fun h => ?_
  have hzero : (fun m => lowOf η (f m)) =ᵐ[μ] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun m => (lowOf_pos η (f m)).le) hf).1 h.symm
  obtain ⟨m, hm, hm0⟩ :=
    ((Eventually.of_forall fun m => lowOf_pos η (f m)).and hzero).exists
  exact hm.ne' hm0

/-- Powerlessness of an aggregate level is its model integral.  This version keeps
the positive-integral hypothesis explicit, so it applies to an arbitrary measure. -/
theorem lowOf_aggregateLevel_of_pos {S : Type*} {μ : Measure M} {η : ℝ}
    (hη : η ≠ 0) (X : M → S → ℝ) (s : S)
    (hpos : 0 < ∫ m, lowOf η (X m s) ∂μ) :
    lowOf η (aggregateLevel η μ X s) = ∫ m, lowOf η (X m s) ∂μ := by
  exact lowOf_levelPMeasure hη hpos

/-- On a probability space, integrability alone implies the powerlessness formula
for an aggregate level. -/
theorem lowOf_aggregateLevel {S : Type*} {μ : Measure M} [IsProbabilityMeasure μ]
    {η : ℝ} (hη : η ≠ 0) (X : M → S → ℝ)
    (hX : ∀ s, Integrable (fun m => lowOf η (X m s)) μ) (s : S) :
    lowOf η (aggregateLevel η μ X s) = ∫ m, lowOf η (X m s) ∂μ := by
  exact lowOf_aggregateLevel_of_pos hη X s
    (integral_lowOf_pos (fun m => X m s) (hX s))

/-- Integrate a per-model time rule almost everywhere.  All integrability needed for
addition, finite sums, and scalar multiplication is derived from `hP` and `hL`. -/
theorem integral_timeRule_of_ae {S : Type} [Fintype S] {μ : Measure M} {η κ : ℝ}
    (a : S → ℝ) (T : S → S → ℝ) (P L : M → S → ℝ)
    (hP : ∀ s, Integrable (fun m => lowOf η (P m s)) μ)
    (hL : ∀ s, Integrable (fun m => lowOf η (L m s)) μ)
    (h : ∀ᵐ m ∂μ, TimeRule η κ a T (P m) (L m)) (s : S) :
    (∫ m, lowOf η (L m s) ∂μ) =
      κ * (1 - a s) * (∫ m, lowOf η (P m s) ∂μ) +
        a s * ∑ s', T s s' * (∫ m, lowOf η (L m s') ∂μ) := by
  have hterm (s' : S) : Integrable (fun m => T s s' * lowOf η (L m s')) μ :=
    (hL s').const_mul _
  have hsum : Integrable (fun m => ∑ s', T s s' * lowOf η (L m s')) μ := by
    simpa using (integrable_finsetSum (μ := μ) Finset.univ
      (f := fun s' m => T s s' * lowOf η (L m s')) (fun s' _ => hterm s'))
  have hpresent : Integrable (fun m => κ * (1 - a s) * lowOf η (P m s)) μ :=
    (hP s).const_mul _
  have hwait : Integrable (fun m => a s * ∑ s', T s s' * lowOf η (L m s')) μ :=
    hsum.const_mul _
  have hpresent_integral :
      (∫ m, κ * (1 - a s) * lowOf η (P m s) ∂μ) =
        κ * (1 - a s) * (∫ m, lowOf η (P m s) ∂μ) :=
    integral_const_mul _ _
  have hsum_integral :
      (∫ m, ∑ s', T s s' * lowOf η (L m s') ∂μ) =
        ∑ s', T s s' * (∫ m, lowOf η (L m s') ∂μ) := by
    calc
      (∫ m, ∑ s', T s s' * lowOf η (L m s') ∂μ) =
          ∑ s', ∫ m, T s s' * lowOf η (L m s') ∂μ := by
        simpa using (integral_finsetSum (μ := μ) Finset.univ
          (f := fun s' m => T s s' * lowOf η (L m s')) (fun s' _ => hterm s'))
      _ = _ := by
        apply Finset.sum_congr rfl
        intro s' _
        exact integral_const_mul _ _
  calc
    (∫ m, lowOf η (L m s) ∂μ) =
        ∫ m, (κ * (1 - a s) * lowOf η (P m s) +
          a s * ∑ s', T s s' * lowOf η (L m s')) ∂μ := by
      apply integral_congr_ae
      filter_upwards [h] with m hm
      exact hm s
    _ = (∫ m, κ * (1 - a s) * lowOf η (P m s) ∂μ) +
        ∫ m, a s * ∑ s', T s s' * lowOf η (L m s') ∂μ :=
      integral_add hpresent hwait
    _ = _ := by
      rw [hpresent_integral, integral_const_mul, hsum_integral]

/-- **Aggregate models-last time rule for an arbitrary measure.**  The present and
long-term aggregates are `aggregateLevel η μ P` and `aggregateLevel η μ L`; positive
integrals make `lowOf (levelL …)` reduce to those integrals. -/
theorem timeRule_aggregateLevel_of_ae_of_pos {S : Type} [Fintype S]
    {μ : Measure M} {η κ : ℝ} (hη : η ≠ 0) (a : S → ℝ) (T : S → S → ℝ)
    (P L : M → S → ℝ)
    (hP : ∀ s, Integrable (fun m => lowOf η (P m s)) μ)
    (hL : ∀ s, Integrable (fun m => lowOf η (L m s)) μ)
    (hPpos : ∀ s, 0 < ∫ m, lowOf η (P m s) ∂μ)
    (hLpos : ∀ s, 0 < ∫ m, lowOf η (L m s) ∂μ)
    (h : ∀ᵐ m ∂μ, TimeRule η κ a T (P m) (L m)) :
    TimeRule η κ a T (aggregateLevel η μ P) (aggregateLevel η μ L) := by
  intro s
  have hlowP (s : S) : lowOf η (aggregateLevel η μ P s) =
      ∫ m, lowOf η (P m s) ∂μ :=
    lowOf_aggregateLevel_of_pos hη P s (hPpos s)
  have hlowL (s : S) : lowOf η (aggregateLevel η μ L s) =
      ∫ m, lowOf η (L m s) ∂μ :=
    lowOf_aggregateLevel_of_pos hη L s (hLpos s)
  simp only [hlowP, hlowL]
  exact integral_timeRule_of_ae a T P L hP hL h s

/-- **Aggregate models-last time rule on a probability space.**  The per-model rule
may hold only almost everywhere.  Integrability of all present and long-term
powerlessness functions is assumed; positivity of their integrals is proved from
`lowOf_pos`. -/
theorem timeRule_aggregateLevel_of_ae {S : Type} [Fintype S]
    {μ : Measure M} [IsProbabilityMeasure μ] {η κ : ℝ} (hη : η ≠ 0)
    (a : S → ℝ) (T : S → S → ℝ) (P L : M → S → ℝ)
    (hP : ∀ s, Integrable (fun m => lowOf η (P m s)) μ)
    (hL : ∀ s, Integrable (fun m => lowOf η (L m s)) μ)
    (h : ∀ᵐ m ∂μ, TimeRule η κ a T (P m) (L m)) :
    TimeRule η κ a T (aggregateLevel η μ P) (aggregateLevel η μ L) := by
  refine timeRule_aggregateLevel_of_ae_of_pos hη a T P L hP hL ?_ ?_ h
  · intro s
    exact integral_lowOf_pos (fun m => P m s) (hP s)
  · intro s
    exact integral_lowOf_pos (fun m => L m s) (hL s)

/-- The everywhere version of `timeRule_aggregateLevel_of_ae`. -/
theorem timeRule_aggregateLevel_of_forall {S : Type} [Fintype S]
    {μ : Measure M} [IsProbabilityMeasure μ] {η κ : ℝ} (hη : η ≠ 0)
    (a : S → ℝ) (T : S → S → ℝ) (P L : M → S → ℝ)
    (hP : ∀ s, Integrable (fun m => lowOf η (P m s)) μ)
    (hL : ∀ s, Integrable (fun m => lowOf η (L m s)) μ)
    (h : ∀ m, TimeRule η κ a T (P m) (L m)) :
    TimeRule η κ a T (aggregateLevel η μ P) (aggregateLevel η μ L) := by
  exact timeRule_aggregateLevel_of_ae hη a T P L hP hL (Eventually.of_forall h)

end SafeAgents.Uncertain.AggregateMeasure
