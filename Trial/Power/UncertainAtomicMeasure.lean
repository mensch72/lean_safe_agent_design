import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Trial.Power.UncertainCountableTime

/-!
# Countable-support priors on a general measurable model space

The model type `M` need not be countable.  A prior carried by a countable set
`S₀` is represented by a countable sum of Dirac measures.  The integral with
respect to this measure is exactly the corresponding real `tsum`, so the
countable Bayesian and time-rule theorems apply without changing their
summability hypotheses.
-/

namespace SafeAgents.Uncertain.MeasureBridge

open MeasureTheory
open scoped BigOperators ENNReal
open SafeAgents.Uncertain.Countable
open WholeLow WholeAgg

variable {M O : Type} [MeasurableSpace M] [MeasurableSingletonClass M]

/-- The measure on `M` obtained by putting mass `p m` at each point of the
countable-support indexing set `S₀`.  Points outside `S₀` carry no mass. -/
noncomputable def atomicMeasure (S₀ : Set M) (p : M → ℝ) : Measure M :=
  Measure.sum fun m : S₀ => ENNReal.ofReal (p m.1) • Measure.dirac m.1

/-- The seen chance as a real Bochner integral. -/
noncomputable def seenChanceMeasure (μ : Measure M) (l : M → O → ℝ) (o : O) : ℝ :=
  ∫ m, l m o ∂μ

/-- The order-`η` mean of a real-valued model family under a measure. -/
noncomputable def levelPMeasure (η : ℝ) (μ : Measure M) (f : M → ℝ) : ℝ :=
  levelL η (∫ m, lowOf η (f m) ∂μ)

/-- The support of a product is contained in the support of its first factor. -/
theorem support_mul_subset (p f : M → ℝ) :
    Function.support (fun m => p m * f m) ⊆ Function.support p :=
  Function.support_mul_subset_left p f

/-- The support of the countable posterior is contained in the prior support,
including when the seen chance is zero. -/
theorem support_beliefAfterTsum_subset (p : M → ℝ) (l : M → O → ℝ) (o : O) :
    Function.support (beliefAfterTsum p l o) ⊆ Function.support p := by
  intro m hm
  change p m ≠ 0
  intro hp
  apply hm
  simp [beliefAfterTsum, hp]

/-- Nonnegative data have nonnegative seen chance, with no summability assumption. -/
theorem seenChanceTsum_nonneg_of_nonneg {p : M → ℝ} {l : M → O → ℝ} (o : O)
    (hp : ∀ m, 0 ≤ p m) (hl : ∀ m, 0 ≤ l m o) : 0 ≤ seenChanceTsum p l o :=
  tsum_nonneg fun m => mul_nonneg (hp m) (hl m)

/-- The countable posterior weights are nonnegative, including at zero seen chance. -/
theorem beliefAfterTsum_nonneg_of_nonneg {p : M → ℝ} {l : M → O → ℝ} (o : O)
    (hp : ∀ m, 0 ≤ p m) (hl : ∀ m, 0 ≤ l m o) (m : M) :
    0 ≤ beliefAfterTsum p l o m :=
  div_nonneg (mul_nonneg (hp m) (hl m)) (seenChanceTsum_nonneg_of_nonneg o hp hl)

/-- Integral against a countable Dirac-sum prior is the weighted `tsum`.
No integrability hypothesis is needed: Mathlib's integral and `tsum` have the
same zero convention for undefined/non-summable cases. -/
theorem integral_atomicMeasure {S₀ : Set M} (hS₀ : S₀.Countable) {p : M → ℝ}
    (hp : ∀ m, 0 ≤ p m) (hpS : Function.support p ⊆ S₀) (f : M → ℝ) :
    ∫ m, f m ∂atomicMeasure S₀ p = ∑' m, p m * f m := by
  letI : Countable S₀ := hS₀.to_subtype
  rw [atomicMeasure, integral_sum_dirac (fun _ => ENNReal.ofReal_ne_top)]
  simp_rw [ENNReal.toReal_ofReal (hp _), smul_eq_mul]
  exact tsum_subtype_eq_of_support_subset (f := fun m => p m * f m)
    ((support_mul_subset p f).trans hpS)

/-- A summable probability law carried by `S₀` gives a probability measure on `M`. -/
theorem isProbabilityMeasure_atomicMeasure {S₀ : Set M} (hS₀ : S₀.Countable)
    {p : M → ℝ} (hp : IsLawTsum p) (hpS : Function.support p ⊆ S₀) :
    IsProbabilityMeasure (atomicMeasure S₀ p) := by
  unfold atomicMeasure
  refine HasSum.isProbabilityMeasure_sum_dirac (c := fun m : S₀ => p m.1)
    (d := fun m : S₀ => m.1) (fun m => hp.1 m.1) ?_
  have hsummable : Summable (fun m : S₀ => p m.1) := by
    have hiff := Function.Injective.summable_iff (f := p) (g := fun m : S₀ => m.1)
      Subtype.coe_injective (by
        intro x hx
        have hxS : x ∉ S₀ := fun hxS => hx ⟨⟨x, hxS⟩, rfl⟩
        by_contra hne
        exact hxS (hpS hne))
    exact hiff.2 hp.2.1
  have hsub : (∑' m : S₀, p m.1) = 1 := by
    calc
      (∑' m : S₀, p m.1) = ∑' m, p m :=
        tsum_subtype_eq_of_support_subset (f := p) hpS
      _ = 1 := hp.2.2
  have hsum := hsummable.hasSum
  rwa [hsub] at hsum

/-- The integral seen chance of an atomic prior is `seenChanceTsum`. -/
theorem seenChanceMeasure_atomicMeasure {S₀ : Set M} (hS₀ : S₀.Countable)
    {p : M → ℝ} (hp : ∀ m, 0 ≤ p m) (hpS : Function.support p ⊆ S₀)
    (l : M → O → ℝ) (o : O) :
    seenChanceMeasure (atomicMeasure S₀ p) l o = seenChanceTsum p l o := by
  exact integral_atomicMeasure hS₀ hp hpS (fun m => l m o)

/-- The integral order-`η` mean of an atomic prior is `levelPCount`. -/
theorem levelPMeasure_atomicMeasure {S₀ : Set M} (hS₀ : S₀.Countable)
    {p : M → ℝ} (hp : ∀ m, 0 ≤ p m) (hpS : Function.support p ⊆ S₀)
    (η : ℝ) (f : M → ℝ) :
    levelPMeasure η (atomicMeasure S₀ p) f = levelPCount η p f := by
  unfold levelPMeasure levelPCount
  rw [integral_atomicMeasure hS₀ hp hpS]

/-- Positive-evidence atomic updating gives a probability measure on the
ambient, possibly uncountable, model space. -/
theorem isProbabilityMeasure_atomicPosterior {S₀ : Set M} (hS₀ : S₀.Countable)
    {p : M → ℝ} (hp : IsLawTsum p) (hpS : Function.support p ⊆ S₀)
    {l : M → O → ℝ} (hl : ∀ m o, 0 ≤ l m o) {o : O}
    (ho : 0 < seenChanceTsum p l o) :
    IsProbabilityMeasure (atomicMeasure S₀ (beliefAfterTsum p l o)) := by
  apply isProbabilityMeasure_atomicMeasure hS₀ (beliefAfterTsum_law hp hl ho)
  exact (support_beliefAfterTsum_subset p l o).trans hpS

/-- **Bayes' integral identity for an atomic prior on an arbitrary measurable
model type.**  The weighted summability hypothesis is exactly the one in the
countable theorem. -/
theorem seenChanceMeasure_mul_integral_atomicPosterior {S₀ : Set M}
    (hS₀ : S₀.Countable) {p : M → ℝ} (hp : IsLawTsum p)
    (hpS : Function.support p ⊆ S₀) {l : M → O → ℝ}
    (hl : ∀ m o, 0 ≤ l m o) (f : M → ℝ) (o : O)
    (hf : Summable fun m => p m * l m o * f m)
    (ho : 0 < seenChanceTsum p l o) :
    seenChanceMeasure (atomicMeasure S₀ p) l o *
        (∫ m, f m ∂atomicMeasure S₀ (beliefAfterTsum p l o)) =
      ∫ m, l m o * f m ∂atomicMeasure S₀ p := by
  have hq := beliefAfterTsum_law hp hl ho
  have hqS : Function.support (beliefAfterTsum p l o) ⊆ S₀ :=
    (support_beliefAfterTsum_subset p l o).trans hpS
  rw [seenChanceMeasure_atomicMeasure hS₀ hp.1 hpS,
    integral_atomicMeasure hS₀ hq.1 hqS,
    integral_atomicMeasure hS₀ hp.1 hpS]
  simpa only [mul_assoc] using seen_mul_afterTsum_of_pos f o hf ho

end SafeAgents.Uncertain.MeasureBridge
