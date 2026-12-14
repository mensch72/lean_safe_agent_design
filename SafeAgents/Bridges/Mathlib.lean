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

/-- a probability measure of the reference layer is a point of Mathlib's standard simplex -/
def Meas.toStdSimplex [Semiring K] [LE K] (d : Meas K α) (h : Meas.IsProb d) : StdSimplex K α :=
  ⟨d, h.1, h.2⟩

theorem Meas.isProb_weights [Semiring K] [LE K] (s : StdSimplex K α) : Meas.IsProb s.weights :=
  ⟨s.nonneg, s.total⟩

@[simp] theorem Meas.toStdSimplex_weights [Semiring K] [LE K] (d : Meas K α) (h : Meas.IsProb d) :
    (d.toStdSimplex h).weights = d := rfl

/-- the image in the standard simplex is the image measure -/
theorem Meas.map_weights [Semiring K] [PartialOrder K] [IsStrictOrderedRing K] (g : α → β)
    (s : StdSimplex K α) : (s.map g).weights = Meas.map g s.weights := rfl

/-- a weighted list with the probability law gives a point of the standard simplex -/
noncomputable def FinDist.toStdSimplex [Semiring K] [PartialOrder K] [IsOrderedRing K]
    (d : FinDist K α) (h : d.IsProb) : StdSimplex K α :=
  d.toFinsupp.toStdSimplex h.toFinsupp

/-- a measure with weights in `ℝ≥0` and mass one is a `PMF` -/
noncomputable def Meas.toPMF (d : Meas ℝ≥0 α) (h : Meas.mass d = 1) : PMF α :=
  PMF.ofFinset (fun a => (d a : ℝ≥0∞)) d.support
    (by exact_mod_cast congrArg (fun r : ℝ≥0 => (r : ℝ≥0∞)) h)
    (fun a ha => by simpa using ha)

@[simp] theorem Meas.toPMF_apply (d : Meas ℝ≥0 α) (h : Meas.mass d = 1) (a : α) :
    d.toPMF h a = d a := rfl

/-! ### Real scalars (task 1.11)

A probability measure with real weights is a `PMF`.  A sub-probability measure on `α` is a `PMF`
on `Option α`: the missing mass goes to `none`, an added absorbing state.  Composition of
sub-probability kernels is `PMF.bind` of the extended kernels, which keep `none` fixed. -/

section Real

/-- a sum over `Option`, split at `none` -/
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

/-- two `PMF`s on `Option γ` that agree on `some` agree -/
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

theorem Meas.mass_eq_sum [Semiring K] (d : Meas K α) : Meas.mass d = ∑ a ∈ d.support, d a :=
  rfl

/-- a real probability measure is a `PMF` -/
noncomputable def Meas.toPMFReal (d : Meas ℝ α) (h : Meas.IsProb d) : PMF α :=
  PMF.ofFinset (fun a => ENNReal.ofReal (d a)) d.support
    (by
      rw [← ENNReal.ofReal_sum_of_nonneg fun a _ => (Meas.nonNeg_iff d).1 h.1 a,
        ← Meas.mass_eq_sum, h.2, ENNReal.ofReal_one])
    (fun a ha => by simp [Finsupp.notMem_support_iff.1 ha])

@[simp] theorem Meas.toPMFReal_apply (d : Meas ℝ α) (h : Meas.IsProb d) (a : α) :
    d.toPMFReal h a = ENNReal.ofReal (d a) := rfl

/-- a real sub-probability measure is a `PMF` on `Option α`, with the missing mass at `none` -/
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

@[simp] theorem Meas.toPMFOption_some (d : Meas ℝ α) (h : Meas.IsSubProb d) (b : α) :
    d.toPMFOption h (some b) = ENNReal.ofReal (d b) := rfl

@[simp] theorem Meas.toPMFOption_none (d : Meas ℝ α) (h : Meas.IsSubProb d) :
    d.toPMFOption h none = ENNReal.ofReal (1 - Meas.mass d) := rfl

/-- for a probability measure the extension charges `none` with zero: it is the image of the
`PMF` under `some` -/
theorem Meas.toPMFOption_of_isProb (d : Meas ℝ α) (h : Meas.IsProb d) :
    d.toPMFOption ⟨h.1, h.2.le⟩ = (d.toPMFReal h).map some := by
  apply pmf_option_ext
  intro b
  show ENNReal.ofReal (d b) = _
  rw [PMF.map_apply]
  rw [tsum_eq_single b fun a ha => by simp [Ne.symm ha]]
  simp

/-- a real sub-probability kernel, extended by the absorbing state `none` -/
noncomputable def Meas.toPMFKernel (k : α → Meas ℝ β) (hk : ∀ a, Meas.IsSubProb (k a)) :
    Option α → PMF (Option β)
  | none => PMF.pure none
  | some a => (k a).toPMFOption (hk a)

/-- **composition agrees**: the extension of a composition is `PMF.bind` of the extensions -/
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

/-- a weighted list with real weights and the sub-probability law, as a `PMF` on `Option α` -/
noncomputable def FinDist.toPMFOption (d : FinDist ℝ α) (h : d.IsSubProb) : PMF (Option α) :=
  d.toFinsupp.toPMFOption h.toFinsupp

/-- **the weighted closed kernel of a real game form, as a `PMF` kernel** with an added absorbing
state (well-formed game form, a state policy that is a policy at the draws, weights in `[0, 1]`) -/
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

/-- no wait: the point mass at 0 -/
noncomputable instance : NoWait (ProbabilityMeasure ℝ≥0) :=
  ⟨⟨Measure.dirac 0, inferInstance⟩⟩

/-- every probability measure on `[0, ∞)` is a well-formed law -/
instance : WaitWF (ProbabilityMeasure ℝ≥0) := ⟨fun _ => True⟩

/-- the fixed duration `d`: the point mass at `d` -/
noncomputable def ProbabilityMeasure.fixedWait (d : ℝ≥0) : ProbabilityMeasure ℝ≥0 :=
  ⟨Measure.dirac d, inferInstance⟩

/-- **the standard weight of a law** at the rate `ω`: the Laplace transform -/
noncomputable def laplaceWeight (ω : ℝ) (μ : ProbabilityMeasure ℝ≥0) : ℝ :=
  ∫ t, Real.exp (-(ω * t)) ∂(μ : Measure ℝ≥0)

/-- the weight of a fixed duration is its factor `e^(−ω d)` -/
theorem laplaceWeight_fixedWait (ω : ℝ) (d : ℝ≥0) :
    laplaceWeight ω (ProbabilityMeasure.fixedWait d) = Real.exp (-(ω * d)) := by
  simp [laplaceWeight, ProbabilityMeasure.fixedWait]

/-- no wait has the weight 1 -/
theorem laplaceWeight_noWait (ω : ℝ) : laplaceWeight ω NoWait.noWait = 1 := by
  simp [laplaceWeight, NoWait.noWait]

/-- the weight is not negative -/
theorem laplaceWeight_nonneg (ω : ℝ) (μ : ProbabilityMeasure ℝ≥0) : 0 ≤ laplaceWeight ω μ :=
  integral_nonneg fun _ => (Real.exp_pos _).le

/-- at a rate that is not negative, the weight is at most 1 -/
theorem laplaceWeight_le_one {ω : ℝ} (hω : 0 ≤ ω) (μ : ProbabilityMeasure ℝ≥0) :
    laplaceWeight ω μ ≤ 1 := by
  have h : ∀ t : ℝ≥0, Real.exp (-(ω * t)) ≤ 1 := fun t =>
    Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hω t.2))
  calc laplaceWeight ω μ ≤ ∫ _t, (1 : ℝ) ∂(μ : Measure ℝ≥0) :=
        integral_mono_of_nonneg (ae_of_all _ fun _ => (Real.exp_pos _).le) (integrable_const 1)
          (ae_of_all _ h)
    _ = 1 := by simp

/-- at the rate 0 every law has the weight 1 -/
theorem laplaceWeight_zero (μ : ProbabilityMeasure ℝ≥0) : laplaceWeight 0 μ = 1 := by
  simp [laplaceWeight]

/-- at a rate that is not negative, the Laplace weight of every move is a unit weight -/
theorem EventGameForm.laplaceWeight_unitWeight {S : GameSig} {X : Type}
    (G : EventGameForm S X ℝ (ProbabilityMeasure ℝ≥0)) {ω : ℝ} (hω : 0 ≤ ω) :
    G.UnitWeight (G.weight (laplaceWeight ω)) :=
  fun _ _ => ⟨laplaceWeight_nonneg ω _, laplaceWeight_le_one hω _⟩

end Laws

end SafeAgents
