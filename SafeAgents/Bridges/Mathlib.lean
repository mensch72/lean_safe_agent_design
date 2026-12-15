import SafeAgents.Core.Fin

/-!
# Bridges to Mathlib's `StdSimplex` and `PMF` (C13), above the core

A probability measure of the reference layer *is* a point of `Convexity.StdSimplex`: the laws
`Meas.NonNeg` and `Meas.mass` were chosen in the form of `StdSimplex.nonneg` and `.total`.  A
weighted list reaches both targets through its denotation.  Neither bridge needs a `Fintype` or
decidable equality on the carrier.  The bridges to `PMF` are for weights in `ℝ≥0` and in `ℝ`; they
stay outside the core, which is over a generic ordered field (F1).  A real sub-probability measure
becomes a `PMF` on `Option α` with the missing mass at the absorbing state `none`; composition
agrees with `PMF.bind` (`Meas.toPMFOption_bind`), and the weighted closed kernel of a real game
form, with weights in `[0, 1]`, becomes a `PMF` kernel (`EventGameForm.stepAtPMF`).  Count and
occupation kernels have no image (question A2).
-/

namespace SafeAgents

open scoped NNReal ENNReal
open Convexity

variable {K α β : Type}

/-- A probability measure of the reference layer is a point of Mathlib's standard simplex
(`StdSimplex K α`, the finitely supported weights `≥ 0` of total 1), with the same weights.

* `K`, `α`: the scalars and the outcomes
* `[Semiring K]`, `[LE K]`: the sums of weights and the order of non-negativity
* `d`: the finite measure
* `h`: the hypothesis that `d` is a probability (`IsProb`)

The result is the point of the standard simplex with the weights `d`. -/
def Meas.toStdSimplex [Semiring K] [LE K] (d : Meas K α) (h : Meas.IsProb d) : StdSimplex K α :=
  ⟨d, h.1, h.2⟩

/-- The weights of a point of the standard simplex form a probability measure.

* `K`, `α`: the scalars and the outcomes
* `[Semiring K]`, `[LE K]`: the sums of weights and the order
* `s`: the point of the standard simplex

The result is `Meas.IsProb s.weights`. -/
theorem Meas.isProb_weights [Semiring K] [LE K] (s : StdSimplex K α) : Meas.IsProb s.weights :=
  ⟨s.nonneg, s.total⟩

/-- The weights of the point made from `d` are `d`.

* `K`, `α`: the scalars and the outcomes
* `[Semiring K]`, `[LE K]`: the sums of weights and the order
* `d`: the finite measure
* `h`: the hypothesis that `d` is a probability

The result is `(d.toStdSimplex h).weights = d`. -/
@[simp] theorem Meas.toStdSimplex_weights [Semiring K] [LE K] (d : Meas K α) (h : Meas.IsProb d) :
    (d.toStdSimplex h).weights = d := rfl

/-- The image in the standard simplex is the image measure.

* `K`, `α`, `β`: the scalars, the old and the new outcomes
* `[Semiring K]`, `[PartialOrder K]`, `[IsStrictOrderedRing K]`: the ordered semiring of
  Mathlib's `StdSimplex.map`
* `g`: the map of outcomes
* `s`: the point of the standard simplex

The result is `(s.map g).weights = Meas.map g s.weights`. -/
theorem Meas.map_weights [Semiring K] [PartialOrder K] [IsStrictOrderedRing K] (g : α → β)
    (s : StdSimplex K α) : (s.map g).weights = Meas.map g s.weights := rfl

/-- A weighted list with the probability law gives a point of the standard simplex, through its
denotation `toFinsupp`.

* `K`, `α`: the scalars and the outcomes
* `[Semiring K]`, `[PartialOrder K]`, `[IsOrderedRing K]`: an ordered semiring
* `d`: the weighted list
* `h`: the hypothesis that `d` is a probability

The result is a point of `StdSimplex K α`. -/
noncomputable def FinDist.toStdSimplex [Semiring K] [PartialOrder K] [IsOrderedRing K]
    (d : FinDist K α) (h : d.IsProb) : StdSimplex K α :=
  d.toFinsupp.toStdSimplex h.toFinsupp

/-- A measure with weights in `ℝ≥0` and mass one is a `PMF` (Mathlib's probability mass function),
with the same weights.

* `α`: the outcomes
* `d`: the finite measure with weights in `ℝ≥0`
* `h`: the hypothesis that its mass is 1

The result is a `PMF α`. -/
noncomputable def Meas.toPMF (d : Meas ℝ≥0 α) (h : Meas.mass d = 1) : PMF α :=
  PMF.ofFinset (fun a => (d a : ℝ≥0∞)) d.support
    (by exact_mod_cast congrArg (fun r : ℝ≥0 => (r : ℝ≥0∞)) h)
    (fun a ha => by simpa using ha)

/-- The `PMF` gives each outcome its weight.

* `α`: the outcomes
* `d`: the finite measure with weights in `ℝ≥0`
* `h`: the hypothesis that its mass is 1
* `a`: an outcome

The result is `d.toPMF h a = d a` (cast to `ℝ≥0∞`). -/
@[simp] theorem Meas.toPMF_apply (d : Meas ℝ≥0 α) (h : Meas.mass d = 1) (a : α) :
    d.toPMF h a = d a := rfl

/-! ### Real scalars (task 1.11)

A probability measure with real weights is a `PMF`.  A sub-probability measure on `α` is a `PMF`
on `Option α`: the missing mass goes to `none`, an added absorbing state.  Composition of
sub-probability kernels is `PMF.bind` of the extended kernels, which keep `none` fixed. -/

section Real

/-- A sum over `Option`, split at `none`: `∑' o, f o = f none + ∑' a, f (some a)`.

* `γ`: the type under `Option`
* `f`: the function summed, with values in `ℝ≥0∞`

The result is the equality. -/
theorem tsum_option_ennreal {γ : Type} (f : Option γ → ℝ≥0∞) :
    ∑' o, f o = f none + ∑' a, f (some a) := by
  rw [tsum_eq_add_tsum_ite none]
  congr 1
  have hs :
      Function.support (fun x : Option γ => if x = none then 0 else f x) ⊆ Set.range some := by
    intro o ho
    cases o with
    | none => simp at ho
    | some a => exact ⟨a, rfl⟩
  have e := Function.Injective.tsum_eq (Option.some_injective γ) hs
  beta_reduce at e
  convert e.symm using 1
  · exact tsum_congr fun x => by split_ifs <;> rfl
  · simp

/-- Two `PMF`s on `Option γ` that agree on `some` agree (the mass at `none` is what remains).

* `γ`: the type under `Option`
* `p`, `q`: the two `PMF`s
* `h`: the hypothesis `p (some b) = q (some b)` for every `b`

The result is `p = q`. -/
theorem pmf_option_ext {γ : Type} (p q : PMF (Option γ)) (h : ∀ b, p (some b) = q (some b)) :
    p = q := by
  have hp := p.tsum_coe
  have hq := q.tsum_coe
  rw [tsum_option_ennreal] at hp hq
  rw [tsum_congr h] at hp
  have hfin : ∑' b, q (some b) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (le_add_self.trans_eq hq)
  have hn : p none = q none := (ENNReal.add_left_inj hfin).1 (hp.trans hq.symm)
  ext o
  cases o with
  | none => exact hn
  | some b => exact h b

/-- The mass of a finite measure is the sum of its weights over its support.

* `K`, `α`: the scalars and the outcomes
* `[Semiring K]`: the sums of weights
* `d`: the finite measure

The result is `Meas.mass d = ∑ a ∈ d.support, d a`. -/
theorem Meas.mass_eq_sum [Semiring K] (d : Meas K α) : Meas.mass d = ∑ a ∈ d.support, d a :=
  rfl

/-- A real probability measure is a `PMF`, with the weights cast to `ℝ≥0∞`.

* `α`: the outcomes
* `d`: the finite measure with real weights
* `h`: the hypothesis that `d` is a probability

The result is a `PMF α`. -/
noncomputable def Meas.toPMFReal (d : Meas ℝ α) (h : Meas.IsProb d) : PMF α :=
  PMF.ofFinset (fun a => ENNReal.ofReal (d a)) d.support
    (by
      rw [← ENNReal.ofReal_sum_of_nonneg fun a _ => (Meas.nonNeg_iff d).1 h.1 a,
        ← Meas.mass_eq_sum, h.2, ENNReal.ofReal_one])
    (fun a ha => by simp [Finsupp.notMem_support_iff.1 ha])

/-- The `PMF` of a real probability measure gives each outcome its weight.

* `α`: the outcomes
* `d`: the real finite measure
* `h`: the hypothesis that `d` is a probability
* `a`: an outcome

The result is `d.toPMFReal h a = ENNReal.ofReal (d a)`. -/
@[simp] theorem Meas.toPMFReal_apply (d : Meas ℝ α) (h : Meas.IsProb d) (a : α) :
    d.toPMFReal h a = ENNReal.ofReal (d a) := rfl

/-- A real sub-probability measure is a `PMF` on `Option α`, with the missing mass at `none`:
`P(some a) = d(a)` and `P(none) = 1 − mass d`.

* `α`: the outcomes
* `d`: the real finite measure
* `h`: the hypothesis that `d` is a sub-probability (`IsSubProb`)

The result is a `PMF (Option α)`. -/
noncomputable def Meas.toPMFOption (d : Meas ℝ α) (h : Meas.IsSubProb d) : PMF (Option α) :=
  PMF.ofFinset (fun o => o.elim (ENNReal.ofReal (1 - Meas.mass d)) fun a => ENNReal.ofReal (d a))
    (Finset.cons none (d.support.map Function.Embedding.some) (by simp))
    (by
      rw [Finset.sum_cons, Finset.sum_map]
      simp only [Option.elim, Function.Embedding.some_apply]
      rw [← ENNReal.ofReal_sum_of_nonneg fun a _ => (Meas.nonNeg_iff d).1 h.1 a,
        ← ENNReal.ofReal_add (sub_nonneg.2 h.2)
          (Finset.sum_nonneg fun a _ => (Meas.nonNeg_iff d).1 h.1 a), ← Meas.mass_eq_sum,
        sub_add_cancel, ENNReal.ofReal_one])
    (fun o ho => by
      cases o with
      | none => simp at ho
      | some a =>
        simp only [Finset.mem_cons, reduceCtorEq, Finset.mem_map, Function.Embedding.some_apply,
          Option.some.injEq, exists_eq_right, false_or, Finsupp.mem_support_iff, not_not] at ho
        simp [ho])

/-- The extension gives `some b` the weight of `b`.

* `α`: the outcomes
* `d`: the real finite measure
* `h`: the hypothesis that `d` is a sub-probability
* `b`: an outcome

The result is `d.toPMFOption h (some b) = ENNReal.ofReal (d b)`. -/
@[simp] theorem Meas.toPMFOption_some (d : Meas ℝ α) (h : Meas.IsSubProb d) (b : α) :
    d.toPMFOption h (some b) = ENNReal.ofReal (d b) := rfl

/-- The extension gives `none` the missing mass.

* `α`: the outcomes
* `d`: the real finite measure
* `h`: the hypothesis that `d` is a sub-probability

The result is `d.toPMFOption h none = ENNReal.ofReal (1 - Meas.mass d)`. -/
@[simp] theorem Meas.toPMFOption_none (d : Meas ℝ α) (h : Meas.IsSubProb d) :
    d.toPMFOption h none = ENNReal.ofReal (1 - Meas.mass d) := rfl

/-- For a probability measure the extension charges `none` with zero: it is the image of the
`PMF` under `some`.

* `α`: the outcomes
* `d`: the real finite measure
* `h`: the hypothesis that `d` is a probability

The result is the equality of the extension with `(d.toPMFReal h).map some`. -/
theorem Meas.toPMFOption_of_isProb (d : Meas ℝ α) (h : Meas.IsProb d) :
    d.toPMFOption ⟨h.1, h.2.le⟩ = (d.toPMFReal h).map some := by
  apply pmf_option_ext
  intro b
  show ENNReal.ofReal (d b) = _
  rw [PMF.map_apply]
  rw [tsum_eq_single b fun a ha => by simp [Ne.symm ha]]
  simp

/-- A real sub-probability kernel, extended by the absorbing state `none`: `none` goes to `none`
for sure, `some a` to the extension of `k a`.

* `α`, `β`: the inputs and the outcomes
* `k`: the kernel with real weights
* `hk`: the hypothesis that every `k a` is a sub-probability

The result is a `PMF` kernel from `Option α` to `Option β`. -/
noncomputable def Meas.toPMFKernel (k : α → Meas ℝ β) (hk : ∀ a, Meas.IsSubProb (k a)) :
    Option α → PMF (Option β)
  | none => PMF.pure none
  | some a => (k a).toPMFOption (hk a)

/-- **Composition agrees**: the extension of a composition is `PMF.bind` of the extensions.

* `α`, `β`: the outcomes of the first draw and of the second
* `d`: the first real sub-probability measure
* `k`: the real sub-probability kernel
* `hd`: the hypothesis that `d` is a sub-probability
* `hk`: the hypothesis that every `k a` is a sub-probability

The result is the equality of the extension of `Meas.bind d k` with
`(d.toPMFOption hd).bind (Meas.toPMFKernel k hk)`. -/
theorem Meas.toPMFOption_bind (d : Meas ℝ α) (k : α → Meas ℝ β) (hd : Meas.IsSubProb d)
    (hk : ∀ a, Meas.IsSubProb (k a)) :
    (Meas.bind d k).toPMFOption (hd.bind fun a _ => hk a)
      = (d.toPMFOption hd).bind (Meas.toPMFKernel k hk) := by
  apply pmf_option_ext
  intro b
  rw [PMF.bind_apply, tsum_option_ennreal]
  simp only [Meas.toPMFKernel, Meas.toPMFOption_some, PMF.pure_apply, reduceCtorEq, ↓reduceIte,
    mul_zero, zero_add]
  rw [tsum_eq_sum (s := d.support) fun a ha => by simp [Finsupp.notMem_support_iff.1 ha],
    Meas.bind_apply, Meas.expect, Finsupp.sum]
  simp only [smul_eq_mul]
  rw [ENNReal.ofReal_sum_of_nonneg fun a _ => mul_nonneg ((Meas.nonNeg_iff d).1 hd.1 a)
      ((Meas.nonNeg_iff (k a)).1 (hk a).1 b)]
  exact Finset.sum_congr rfl fun a _ => by
    rw [ENNReal.ofReal_mul ((Meas.nonNeg_iff d).1 hd.1 a)]

/-- A weighted list with real weights and the sub-probability law, as a `PMF` on `Option α`,
through its denotation.

* `α`: the outcomes
* `d`: the weighted list
* `h`: the hypothesis that `d` is a sub-probability

The result is a `PMF (Option α)`. -/
noncomputable def FinDist.toPMFOption (d : FinDist ℝ α) (h : d.IsSubProb) : PMF (Option α) :=
  d.toFinsupp.toPMFOption h.toFinsupp

/-- **The weighted closed kernel of a real game form, as a `PMF` kernel** with an added absorbing
state (well-formed game form, a state policy that is a policy at the draws, weights in `[0, 1]`).

* `S`, `X`, `D`: the signature, the states and the laws of waiting times
* `[WaitWF D]`: the well-formedness of laws
* `G`: the event game form over ℝ
* `hG`: the hypothesis `G.WF`
* `σ`: the state policy
* `hσ`: the hypothesis that `σ` is a policy at the draws of `G`
* `w`: the weight of each move
* `hw`: the hypothesis that every weight lies in `[0, 1]` (`UnitWeight`)

The result is the kernel `Option X → PMF (Option X)` of `G.stepAt w σ`, extended by `none`. -/
noncomputable def EventGameForm.stepAtPMF {S : GameSig} {X D : Type} [WaitWF D]
    (G : EventGameForm S X ℝ D) (hG : G.WF) {σ : StatePolicy S X ℝ} (hσ : σ.IsPolicyAtDraws G)
    {w : Move S X → ℝ} (hw : G.UnitWeight w) : Option X → PMF (Option X) :=
  Meas.toPMFKernel (fun x => (G.stepAt w σ x).toFinsupp) (G.stepAt_toFinsupp_isSubProb hG hσ hw)

end Real

/-! ### Laws of waiting times as probability measures (ruling 48)

Over the real numbers every law of a waiting time is a probability measure on `[0, ∞)`, and
`ProbabilityMeasure ℝ≥0` is an instance of the general type of laws of the event game form: no
wait is the point mass at 0, and every law is well-formed.  The standard weight of a metric with
the rate `ω` is the Laplace transform `∫ e^(−ω t) dμ(t)`. -/

section Laws

open MeasureTheory

/-- No wait: the point mass at 0.  The result is the instance `NoWait (ProbabilityMeasure ℝ≥0)`,
which makes the probability measures on `[0, ∞)` a type of laws of waiting times with a law of no
wait. -/
noncomputable instance : NoWait (ProbabilityMeasure ℝ≥0) :=
  ⟨⟨Measure.dirac 0, inferInstance⟩⟩

/-- Every probability measure on `[0, ∞)` is a well-formed law.  The result is the instance
`WaitWF (ProbabilityMeasure ℝ≥0)` whose predicate is always true. -/
instance : WaitWF (ProbabilityMeasure ℝ≥0) := ⟨fun _ => True⟩

/-- The fixed duration `d`: the point mass at `d`.

* `d`: the duration

The result is a probability measure on `ℝ≥0`. -/
noncomputable def ProbabilityMeasure.fixedWait (d : ℝ≥0) : ProbabilityMeasure ℝ≥0 :=
  ⟨Measure.dirac d, inferInstance⟩

/-- **The standard weight of a law** at the rate `ω`: the Laplace transform
`∫ e^(−ω t) dμ(t)`.

* `ω`: the rate of the metric
* `μ`: the law of the waiting time

The result is a real number. -/
noncomputable def laplaceWeight (ω : ℝ) (μ : ProbabilityMeasure ℝ≥0) : ℝ :=
  ∫ t, Real.exp (-(ω * t)) ∂(μ : Measure ℝ≥0)

/-- The weight of a fixed duration is its factor `e^(−ω d)`.

* `ω`: the rate
* `d`: the duration

The result is `laplaceWeight ω (fixedWait d) = Real.exp (-(ω * d))`. -/
theorem laplaceWeight_fixedWait (ω : ℝ) (d : ℝ≥0) :
    laplaceWeight ω (ProbabilityMeasure.fixedWait d) = Real.exp (-(ω * d)) := by
  simp [laplaceWeight, ProbabilityMeasure.fixedWait]

/-- No wait has the weight 1.

* `ω`: the rate

The result is `laplaceWeight ω NoWait.noWait = 1`. -/
theorem laplaceWeight_noWait (ω : ℝ) : laplaceWeight ω NoWait.noWait = 1 := by
  simp [laplaceWeight, NoWait.noWait]

/-- The weight is not negative.

* `ω`: the rate
* `μ`: the law

The result is `0 ≤ laplaceWeight ω μ`. -/
theorem laplaceWeight_nonneg (ω : ℝ) (μ : ProbabilityMeasure ℝ≥0) : 0 ≤ laplaceWeight ω μ :=
  integral_nonneg fun _ => (Real.exp_pos _).le

/-- At a rate that is not negative, the weight is at most 1.

* `ω`: the rate
* `hω`: the hypothesis `0 ≤ ω`
* `μ`: the law

The result is `laplaceWeight ω μ ≤ 1`. -/
theorem laplaceWeight_le_one {ω : ℝ} (hω : 0 ≤ ω) (μ : ProbabilityMeasure ℝ≥0) :
    laplaceWeight ω μ ≤ 1 := by
  have h : ∀ t : ℝ≥0, Real.exp (-(ω * t)) ≤ 1 := fun t =>
    Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hω t.2))
  calc laplaceWeight ω μ ≤ ∫ _t, (1 : ℝ) ∂(μ : Measure ℝ≥0) :=
        integral_mono_of_nonneg (ae_of_all _ fun _ => (Real.exp_pos _).le) (integrable_const 1)
          (ae_of_all _ h)
    _ = 1 := by simp

/-- At the rate 0 every law has the weight 1.

* `μ`: the law

The result is `laplaceWeight 0 μ = 1`. -/
theorem laplaceWeight_zero (μ : ProbabilityMeasure ℝ≥0) : laplaceWeight 0 μ = 1 := by
  simp [laplaceWeight]

/-- At a rate that is not negative, the Laplace weight of every move is a unit weight.

* `S`, `X`: the signature and the states
* `G`: the event game form over ℝ with probability measures on `ℝ≥0` as laws of waiting times
* `ω`: the rate
* `hω`: the hypothesis `0 ≤ ω`

The result is `G.UnitWeight (G.weight (laplaceWeight ω))`: every move weight lies in `[0, 1]`. -/
theorem EventGameForm.laplaceWeight_unitWeight {S : GameSig} {X : Type}
    (G : EventGameForm S X ℝ (ProbabilityMeasure ℝ≥0)) {ω : ℝ} (hω : 0 ≤ ω) :
    G.UnitWeight (G.weight (laplaceWeight ω)) :=
  fun _ _ => ⟨laplaceWeight_nonneg ω _, laplaceWeight_le_one hω _⟩

end Laws

end SafeAgents
