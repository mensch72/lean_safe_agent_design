import Trial.Power.UncertainAtomicMeasure
import Trial.Power.UncertainMeasureMetric

/-!
# Aggregate time rules for atomic priors on an arbitrary model space

The model type need not be countable.  A countable-support prior is represented by
`MeasureBridge.atomicMeasure`; its integral models-last levels are the corresponding
`levelPCount` levels.  This file proves the common-discount, common-transition aggregate
`TimeRule` in that setting, together with its atomic Bayesian posterior form.
-/

noncomputable section

open MeasureTheory
open scoped BigOperators ENNReal NNReal
open Finset SafeAgents.WholeLow SafeAgents.WholeAgg
open SafeAgents.Uncertain.Countable
open SafeAgents.Uncertain.MeasureBridge

namespace SafeAgents.Uncertain.AtomicTimeRule

variable {M S : Type}

/-- **Common-discount aggregate time rule for a countable real probability law.**
The present and long-term levels are aggregated models last.  The transition-weighted
summability needed to interchange the finite situation sum and the model `tsum` follows
from the assumption that every transition row is a law. -/
theorem timeRule_levelPCount_common [Fintype S] {η κ : ℝ} (hη : η ≠ 0)
    (a : S → ℝ) {T : S → S → ℝ} (hT : ∀ s, IsLaw (T s))
    (P L : M → S → ℝ) (h : ∀ m, TimeRule η κ a T (P m) (L m))
    {p : M → ℝ} (hp : IsLawTsum p)
    (hP : ∀ s, Summable fun m => p m * lowOf η (P m s))
    (hL : ∀ s, Summable fun m => p m * lowOf η (L m s)) :
    TimeRule η κ a T
      (fun s => levelPCount η p (fun m => P m s))
      (fun s => levelPCount η p (fun m => L m s)) := by
  classical
  intro s
  have hlowP (t : S) : lowOf η (levelPCount η p (fun m => P m t)) =
      ∑' m, p m * lowOf η (P m t) :=
    lowOf_levelPCount hη hp _ (hP t)
  have hlowL (t : S) : lowOf η (levelPCount η p (fun m => L m t)) =
      ∑' m, p m * lowOf η (L m t) :=
    lowOf_levelPCount hη hp _ (hL t)
  simp_rw [hlowP, hlowL]
  have hT0 (t t' : S) : 0 ≤ T t t' := (hT t).1 t'
  have hT1 (t t' : S) : T t t' ≤ 1 := isLaw_apply_le_one (hT t) t'
  have hTL (t' : S) : Summable (fun m => T s t' * (p m * lowOf η (L m t'))) := by
    apply Summable.of_nonneg_of_le (f := fun m => p m * lowOf η (L m t'))
    · intro m
      exact mul_nonneg (hT0 s t') (mul_nonneg (hp.1 m) (lowOf_pos η _).le)
    · intro m
      calc
        T s t' * (p m * lowOf η (L m t')) =
            (p m * lowOf η (L m t')) * T s t' := by ring
        _ ≤ p m * lowOf η (L m t') :=
          mul_le_of_le_one_right (mul_nonneg (hp.1 m) (lowOf_pos η _).le) (hT1 s t')
    · exact hL t'
  have hrule (m : M) : p m * lowOf η (L m s) =
      κ * (1 - a s) * (p m * lowOf η (P m s)) +
        a s * ∑ s', T s s' * (p m * lowOf η (L m s')) := by
    have hsum : p m * (a s * ∑ s', T s s' * lowOf η (L m s')) =
        a s * ∑ s', T s s' * (p m * lowOf η (L m s')) := by
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro s' _
      ring
    calc
      p m * lowOf η (L m s) = p m * (κ * (1 - a s) * lowOf η (P m s) +
          a s * ∑ s', T s s' * lowOf η (L m s')) := by rw [h m s]
      _ = κ * (1 - a s) * (p m * lowOf η (P m s)) +
          p m * (a s * ∑ s', T s s' * lowOf η (L m s')) := by ring
      _ = _ := by rw [hsum]
  have hpresent : Summable (fun m =>
      κ * (1 - a s) * (p m * lowOf η (P m s))) := (hP s).mul_left _
  have hfinite : ∀ u : Finset S, Summable (fun m =>
      ∑ s' ∈ u, T s s' * (p m * lowOf η (L m s'))) := by
    intro u
    induction u using Finset.induction_on with
    | empty => simp
    | @insert s' u hs' ih =>
      simp only [Finset.sum_insert hs']
      exact (hTL s').add ih
  have hwait0 : Summable (fun m => ∑ s', T s s' * (p m * lowOf η (L m s'))) := by
    simpa using hfinite Finset.univ
  have hwait : Summable (fun m => a s * ∑ s', T s s' * (p m * lowOf η (L m s'))) :=
    hwait0.mul_left _
  have hswap : (∑' m, ∑ s', T s s' * (p m * lowOf η (L m s'))) =
      ∑ s', ∑' m, T s s' * (p m * lowOf η (L m s')) := by
    simpa using (Summable.tsum_finsetSum (s := Finset.univ)
      (f := fun s' m => T s s' * (p m * lowOf η (L m s')))
      (fun s' _ => hTL s'))
  have hfactor (s' : S) : (∑' m, T s s' * (p m * lowOf η (L m s'))) =
      T s s' * (∑' m, p m * lowOf η (L m s')) :=
    Summable.tsum_mul_left (T s s') (hL s')
  calc
    (∑' m, p m * lowOf η (L m s)) = ∑' m,
        (κ * (1 - a s) * (p m * lowOf η (P m s)) +
          a s * ∑ s', T s s' * (p m * lowOf η (L m s'))) := tsum_congr hrule
    _ = (∑' m, κ * (1 - a s) * (p m * lowOf η (P m s))) +
        (∑' m, a s * ∑ s', T s s' * (p m * lowOf η (L m s'))) :=
      hpresent.tsum_add hwait
    _ = κ * (1 - a s) * (∑' m, p m * lowOf η (P m s)) +
        a s * (∑' m, ∑ s', T s s' * (p m * lowOf η (L m s'))) := by
      rw [Summable.tsum_mul_left (κ * (1 - a s)) (hP s),
        Summable.tsum_mul_left (a s) hwait0]
    _ = κ * (1 - a s) * (∑' m, p m * lowOf η (P m s)) +
        a s * ∑ s', ∑' m, T s s' * (p m * lowOf η (L m s')) := by rw [hswap]
    _ = _ := by simp only [hfactor]

variable [MeasurableSpace M] [MeasurableSingletonClass M]

/-- The metric-namespace integral level on an atomic prior is the countable level.
This is definitionally the same integral as `MeasureBridge.levelPMeasure`, but stating
the bridge for `MeasureMetric.levelPMeasure` avoids mixing the two namespaces in the
main theorems. -/
theorem levelPMeasure_metric_atomicMeasure {S₀ : Set M} (hS₀ : S₀.Countable)
    {p : M → ℝ} (hp : IsLawTsum p) (hpS : Function.support p ⊆ S₀)
    (η : ℝ) (f : M → ℝ) :
    SafeAgents.Uncertain.MeasureMetric.levelPMeasure η (atomicMeasure S₀ p) f =
      levelPCount η p f := by
  exact levelPMeasure_atomicMeasure hS₀ hp.1 hpS η f

/-- **Aggregate `TimeRule` for a countable-support atomic prior on an arbitrary
measurable model space.**  In particular, the ambient model type can be uncountable.
The two aggregate families are precisely the integral models-last levels under
`atomicMeasure S₀ p`. -/
theorem timeRule_levelPMeasure_atomicMeasure_common [Fintype S]
    {S₀ : Set M} (hS₀ : S₀.Countable) {η κ : ℝ} (hη : η ≠ 0)
    (a : S → ℝ) {T : S → S → ℝ} (hT : ∀ s, IsLaw (T s))
    (P L : M → S → ℝ) (h : ∀ m, TimeRule η κ a T (P m) (L m))
    {p : M → ℝ} (hp : IsLawTsum p) (hpS : Function.support p ⊆ S₀)
    (hP : ∀ s, Summable fun m => p m * lowOf η (P m s))
    (hL : ∀ s, Summable fun m => p m * lowOf η (L m s)) :
    TimeRule η κ a T
      (fun s => SafeAgents.Uncertain.MeasureMetric.levelPMeasure η
        (atomicMeasure S₀ p) (fun m => P m s))
      (fun s => SafeAgents.Uncertain.MeasureMetric.levelPMeasure η
        (atomicMeasure S₀ p) (fun m => L m s)) := by
  simpa only [levelPMeasure_metric_atomicMeasure hS₀ hp hpS] using
    (timeRule_levelPCount_common hη a hT P L h hp hP hL)

/-- The powerlessness integral of an atomic probability law is strictly positive
whenever its weighted series is summable. -/
theorem integral_lowOf_atomicMeasure_pos {S₀ : Set M} (hS₀ : S₀.Countable)
    {η : ℝ} {p : M → ℝ} (hp : IsLawTsum p) (hpS : Function.support p ⊆ S₀)
    (f : M → ℝ) (hf : Summable fun m => p m * lowOf η (f m)) :
    0 < ∫ m, lowOf η (f m) ∂atomicMeasure S₀ p := by
  rw [integral_atomicMeasure hS₀ hp.1 hpS]
  obtain ⟨m, hm⟩ := exists_pos_of_isLawTsum hp
  exact hf.tsum_pos (fun k => mul_nonneg (hp.1 k) (lowOf_pos η (f k)).le) m
    (mul_pos hm (lowOf_pos η (f m)))

/-- The powerlessness of an atomic integral models-last level is its integral. -/
theorem lowOf_levelPMeasure_atomicMeasure {S₀ : Set M} (hS₀ : S₀.Countable)
    {η : ℝ} (hη : η ≠ 0) {p : M → ℝ} (hp : IsLawTsum p)
    (hpS : Function.support p ⊆ S₀) (f : M → ℝ)
    (hf : Summable fun m => p m * lowOf η (f m)) :
    lowOf η (SafeAgents.Uncertain.MeasureMetric.levelPMeasure η
      (atomicMeasure S₀ p) f) = ∫ m, lowOf η (f m) ∂atomicMeasure S₀ p :=
  SafeAgents.Uncertain.MeasureMetric.lowOf_levelPMeasure hη
    (integral_lowOf_atomicMeasure_pos hS₀ hp hpS f hf)

variable {O : Type}

/-- **Aggregate `TimeRule` after an atomic Bayesian observation.**  The posterior
summability hypotheses follow from summability of the unnormalised likelihood-weighted
series; no separate normalized-series assumptions are needed. -/
theorem timeRule_levelPMeasure_atomicPosterior_common [Fintype S]
    {S₀ : Set M} (hS₀ : S₀.Countable) {η κ : ℝ} (hη : η ≠ 0)
    (a : S → ℝ) {T : S → S → ℝ} (hT : ∀ s, IsLaw (T s))
    (P L : M → S → ℝ) (h : ∀ m, TimeRule η κ a T (P m) (L m))
    {p : M → ℝ} (hp : IsLawTsum p) (hpS : Function.support p ⊆ S₀)
    {l : M → O → ℝ} (hl : ∀ m o, 0 ≤ l m o) {o : O}
    (ho : 0 < seenChanceTsum p l o)
    (hP : ∀ s, Summable fun m => p m * l m o * lowOf η (P m s))
    (hL : ∀ s, Summable fun m => p m * l m o * lowOf η (L m s)) :
    TimeRule η κ a T
      (fun s => SafeAgents.Uncertain.MeasureMetric.levelPMeasure η
        (atomicMeasure S₀ (beliefAfterTsum p l o)) (fun m => P m s))
      (fun s => SafeAgents.Uncertain.MeasureMetric.levelPMeasure η
        (atomicMeasure S₀ (beliefAfterTsum p l o)) (fun m => L m s)) := by
  have hq : IsLawTsum (beliefAfterTsum p l o) := beliefAfterTsum_law hp hl ho
  have hqS : Function.support (beliefAfterTsum p l o) ⊆ S₀ :=
    (support_beliefAfterTsum_subset p l o).trans hpS
  have hpostP : ∀ s, Summable fun m =>
      beliefAfterTsum p l o m * lowOf η (P m s) := by
    intro s
    apply ((hP s).div_const (seenChanceTsum p l o)).congr
    intro m
    unfold beliefAfterTsum
    ring
  have hpostL : ∀ s, Summable fun m =>
      beliefAfterTsum p l o m * lowOf η (L m s) := by
    intro s
    apply ((hL s).div_const (seenChanceTsum p l o)).congr
    intro m
    unfold beliefAfterTsum
    ring
  exact timeRule_levelPMeasure_atomicMeasure_common hS₀ hη a hT P L h hq hqS hpostP hpostL

/-- **Bayes-weighted form of an atomic aggregate level.**  Multiplying the
powerlessness after the observation by the seen chance gives the prior integral of
the likelihood-weighted powerlessness. -/
theorem seenChanceMeasure_mul_lowOf_levelPMeasure_atomicPosterior
    {S₀ : Set M} (hS₀ : S₀.Countable) {η : ℝ} (hη : η ≠ 0)
    {p : M → ℝ} (hp : IsLawTsum p) (hpS : Function.support p ⊆ S₀)
    {l : M → O → ℝ} (hl : ∀ m o, 0 ≤ l m o) (f : M → ℝ) {o : O}
    (hf : Summable fun m => p m * l m o * lowOf η (f m))
    (ho : 0 < seenChanceTsum p l o) :
    seenChanceMeasure (atomicMeasure S₀ p) l o *
        lowOf η (SafeAgents.Uncertain.MeasureMetric.levelPMeasure η
          (atomicMeasure S₀ (beliefAfterTsum p l o)) f) =
      ∫ m, l m o * lowOf η (f m) ∂atomicMeasure S₀ p := by
  have hq : IsLawTsum (beliefAfterTsum p l o) := beliefAfterTsum_law hp hl ho
  have hqS : Function.support (beliefAfterTsum p l o) ⊆ S₀ :=
    (support_beliefAfterTsum_subset p l o).trans hpS
  have hqsum : Summable fun m => beliefAfterTsum p l o m * lowOf η (f m) := by
    apply (hf.div_const (seenChanceTsum p l o)).congr
    intro m
    unfold beliefAfterTsum
    ring
  rw [lowOf_levelPMeasure_atomicMeasure hS₀ hη hq hqS f hqsum]
  exact seenChanceMeasure_mul_integral_atomicPosterior hS₀ hp hpS hl
    (fun m => lowOf η (f m)) o hf ho

end SafeAgents.Uncertain.AtomicTimeRule
