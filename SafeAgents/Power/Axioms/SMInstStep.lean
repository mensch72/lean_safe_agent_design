import SafeAgents.Power.Axioms.SMLevelsT
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# The instant and the per-event readings of T on step paths

`notes/phase-a-g-semimarkov.md`, Section 3.6. The instant readings of (T1) to (T7) are
`AxiomT1Inst` to `AxiomT7Inst` (`SafeAgents/Power/Axioms/SMLevelsT.lean`), against the path of P
along a play (`InstPath`); the compositions of (T8) are statements on the values of T and serve
both readings. This file states and proves the agreement of the two sums on step paths that the
note gives by hand.

A step path (`stepPath`) has the value `z_k` on a segment of length `d_k ≥ 0`, one segment after
the other, and then the value `y` for ever; it is the path of P along a play whose state is
constant between events, with the event pairs `(z_k, d_k)` and the last pair `(y, 1)`. The claim
`SMInstStepAgreement` (proved, `smInstStepAgreement`): for `0 < γ < 1`,

`∫_0^∞ γ^u 2^(−η p(u)) du = (1 − γ)/ln(1/γ) · Σ_k γ^(t_k) [d_k] 2^(−η z_k)`
`+ γ^(t_n)/ln(1/γ) · 2^(−η y)`,

that is `(1 − γ)/ln(1/γ)` times the sum per event `evDiscSum` with the weights `[d_k]`, the last
value counted with the weight `1/(1 − γ)` in place of 1. So the two readings agree on step paths
up to the factor and the weight of the end state, and not without the second
(`not_smInstStepAgreementPlain`).
-/

namespace SafeAgents

open Set MeasureTheory

/-- **the step path of a list of segments**: the value `z_k` on a segment of length `d_k`, one
segment after the other (`prefixPath`), then the value `y` for ever; `0` before the start.

* `qs`: the segments (value, length)
* `y`: the last value

The result is the path, a function of the age. -/
noncomputable def stepPath : List (ℝ × ℝ) → ℝ → ℝ → ℝ
  | [], y => fun u => if u < 0 then 0 else y
  | p :: qs, y => prefixPath p.1 p.2 (stepPath qs y)

/-- **The instant and the per-event sums agree on step paths** (`notes/phase-a-g-semimarkov.md`,
Section 3.6, by hand there). **Status**: [proved] (`smInstStepAgreement`).

The claim has no parameters. Inside it: for `0 < γ < 1`, every `η`, segments `qs` of lengths
`≥ 0` and a last value `y`, the integral `∫_0^∞ γ^u 2^(−η p(u)) du` along the step path `p` is
`(1 − γ)/ln(1/γ)` times the sum per event of the pairs `(2^(−η z_k), d_k)` and
`(2^(−η y)/(1 − γ), 1)`.

The result is that proposition. -/
def SMInstStepAgreement : Prop :=
  ∀ (γ η : ℝ), 0 < γ → γ < 1 → ∀ (qs : List (ℝ × ℝ)) (y : ℝ), (∀ p ∈ qs, 0 ≤ p.2) →
    ∫ u in Ioi (0 : ℝ), γ ^ u * (2 : ℝ) ^ (-(η * stepPath qs y u)) =
      (1 - γ) / Real.log (1 / γ) * evDiscSum γ
        (qs.map (fun p => ((2 : ℝ) ^ (-(η * p.1)), p.2)) ++
          [((2 : ℝ) ^ (-(η * y)) / (1 - γ), 1)])

/-- **The agreement with the end state of weight 1** (the variant that the note leaves aside):
as `SMInstStepAgreement`, with the last pair `(2^(−η y), 1)` of the sum per event of a play.
**Status**: [disproved] (`not_smInstStepAgreementPlain`).

The claim has no parameters; the result is that proposition. -/
def SMInstStepAgreementPlain : Prop :=
  ∀ (γ η : ℝ), 0 < γ → γ < 1 → ∀ (qs : List (ℝ × ℝ)) (y : ℝ), (∀ p ∈ qs, 0 ≤ p.2) →
    ∫ u in Ioi (0 : ℝ), γ ^ u * (2 : ℝ) ^ (-(η * stepPath qs y u)) =
      (1 - γ) / Real.log (1 / γ) * evDiscSum γ
        (qs.map (fun p => ((2 : ℝ) ^ (-(η * p.1)), p.2)) ++ [((2 : ℝ) ^ (-(η * y)), 1)])

section Proof

variable {γ : ℝ} (f : ℝ → ℝ)

/-- **A step path with a first segment, under the discount**: with `d ≥ 0`, the discounted
values of the path from the start on are those of the first segment on `[0, d)` plus `γ^d` times
those of the rest, delayed by `d`.

* `γ`: the discount factor (implicit)
* `f`: the function of the values
* `hγ`: `0 < γ`
* `z`, `d`: the value and the length of the first segment
* `qs`: the other segments
* `y`: the last value
* `hd`: `0 ≤ d`
* `u`: the age

The result is that equation at `u`. -/
theorem stepPath_cons_indicator (hγ : 0 < γ) (z d : ℝ) (qs : List (ℝ × ℝ)) (y : ℝ) (hd : 0 ≤ d)
    (u : ℝ) :
    (Ici 0).indicator (fun u => γ ^ u * f (stepPath ((z, d) :: qs) y u)) u
      = (Ico 0 d).indicator (fun u => γ ^ u * f z) u
        + γ ^ d * (Ici 0).indicator (fun u => γ ^ u * f (stepPath qs y u)) (u - d) := by
  simp only [indicator, mem_Ici, mem_Ico, stepPath, prefixPath]
  by_cases h0 : 0 ≤ u
  · by_cases h1 : u < d
    · have : ¬ 0 ≤ u - d := by linarith
      simp [h0, h1, not_lt.2 h0, this]
    · have : 0 ≤ u - d := by linarith
      simp only [h0, h1, this, not_lt.2 h0, and_false, ↓reduceIte]
      rw [zero_add, ← mul_assoc, ← Real.rpow_add hγ, add_sub_cancel]
  · have : ¬ 0 ≤ u - d := by linarith
    simp [h0, this]

/-- **The discounted values of a step path are integrable and sum to the scaled sum per
event**, by induction on the segments: the last value `y` from the start on gives
`f(y) / ln(1/γ)` (`integral_exp_mul_Ioi`), and a first segment `(z, d)` gives
`f(z) (1 − γ^d)/ln(1/γ)` plus `γ^d` times the rest (`stepPath_cons_indicator`).

* `γ`: the discount factor (implicit)
* `f`: the function of the values
* `hγ`: `0 < γ`
* `hγ1`: `γ < 1`
* `y`: the last value
* `qs`: the segments

The result is: if the lengths are `≥ 0`, the discounted values from the start on are integrable
and their integral is `(1 − γ)/ln(1/γ)` times `evDiscSum γ` of the pairs `(f z_k, d_k)` and
`(f y/(1 − γ), 1)`. -/
theorem stepPath_integral (hγ : 0 < γ) (hγ1 : γ < 1) (y : ℝ) :
    ∀ qs : List (ℝ × ℝ), (∀ p ∈ qs, 0 ≤ p.2) →
      Integrable ((Ici 0).indicator (fun u => γ ^ u * f (stepPath qs y u))) ∧
      ∫ u, (Ici 0).indicator (fun u => γ ^ u * f (stepPath qs y u)) u
        = (1 - γ) / Real.log (1 / γ) * evDiscSum γ
          (qs.map (fun p => (f p.1, p.2)) ++ [(f y / (1 - γ), 1)]) := by
  have hlog : Real.log γ < 0 := Real.log_neg hγ hγ1
  have hl0 : Real.log γ ≠ 0 := hlog.ne
  have hl1 : Real.log (1 / γ) = -Real.log γ := by rw [one_div, Real.log_inv]
  have h1γ : 1 - γ ≠ 0 := by linarith
  have hpow : Continuous fun u : ℝ => γ ^ u :=
    continuous_const.rpow continuous_id fun _ => Or.inl hγ.ne'
  intro qs
  induction qs with
  | nil =>
    intro _
    have e : (Ici 0).indicator (fun u => γ ^ u * f (stepPath [] y u))
        = (Ici 0).indicator (fun u => f y * Real.exp (Real.log γ * u)) := by
      funext u
      simp only [indicator, mem_Ici, stepPath]
      by_cases h0 : 0 ≤ u
      · simp only [h0, not_lt.2 h0, ↓reduceIte]
        rw [Real.rpow_def_of_pos hγ, mul_comm]
      · simp only [h0, ↓reduceIte]
    have hint : IntegrableOn (fun u => f y * Real.exp (Real.log γ * u)) (Ici 0) :=
      ((integrableOn_exp_mul_Ioi hlog (-1)).mono_set
        (Ici_subset_Ioi.2 (by norm_num))).const_mul _
    refine ⟨e ▸ hint.integrable_indicator measurableSet_Ici, ?_⟩
    rw [e, integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi,
      integral_const_mul, integral_exp_mul_Ioi hlog 0, mul_zero, Real.exp_zero, List.map_nil,
      List.nil_append, hl1]
    simp only [evDiscSum, Real.rpow_one, mul_zero, add_zero]
    field_simp
  | cons p qs ih =>
    intro hqs
    obtain ⟨z, d⟩ := p
    have hd : 0 ≤ d := hqs (z, d) List.mem_cons_self
    obtain ⟨ih1, ih2⟩ := ih fun q hq => hqs q (List.mem_cons_of_mem _ hq)
    have e := funext (stepPath_cons_indicator f hγ z d qs y hd)
    have hA : Integrable ((Ico 0 d).indicator (fun u => γ ^ u * f z)) :=
      ((hpow.mul continuous_const).integrableOn_Icc.mono_set
        Ico_subset_Icc_self).integrable_indicator measurableSet_Ico
    have hB : Integrable fun u =>
        γ ^ d * (Ici 0).indicator (fun u => γ ^ u * f (stepPath qs y u)) (u - d) :=
      (ih1.comp_sub_right d).const_mul _
    refine ⟨e ▸ hA.add hB, ?_⟩
    rw [e, integral_add hA hB, integral_const_mul, integral_sub_right_eq_self
      (fun u => (Ici 0).indicator (fun u => γ ^ u * f (stepPath qs y u)) u) d, ih2,
      integral_indicator measurableSet_Ico, integral_Ico_eq_integral_Ioo,
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hd,
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun u => γ ^ u * f z / Real.log γ) (f' := fun u => γ ^ u * f z) (fun x _ =>
          (((Real.hasStrictDerivAt_const_rpow hγ x).hasDerivAt.mul_const (f z)).div_const
            (Real.log γ)).congr_deriv (by field_simp))
        ((hpow.mul continuous_const).intervalIntegrable _ _)]
    simp only [List.map_cons, List.cons_append, evDiscSum, Real.rpow_zero, hl1]
    field_simp
    ring

end Proof

/-- **`SMInstStepAgreement` holds** [proved]: `stepPath_integral` with `f = 2^(−η ·)`, the
integral over `(0, ∞)` being that over `[0, ∞)`.

It has no parameters; the result is the claim `SMInstStepAgreement`. -/
theorem smInstStepAgreement : SMInstStepAgreement := by
  intro γ η hγ hγ1 qs y hqs
  rw [← integral_Ici_eq_integral_Ioi, ← integral_indicator measurableSet_Ici]
  exact (stepPath_integral (fun v => (2 : ℝ) ^ (-(η * v))) hγ hγ1 y qs hqs).2

/-- **`SMInstStepAgreementPlain` fails** [disproved]: for the step path of the one value `y = 0`
with `γ = 1/2` the integral is `1/ln 2` (`smInstStepAgreement`), and the scaled sum per event
with the weight 1 at the end is `(1/2)/ln 2`.

It has no parameters; the result is `¬ SMInstStepAgreementPlain`. -/
theorem not_smInstStepAgreementPlain : ¬ SMInstStepAgreementPlain := by
  intro h
  have e₁ := h (1 / 2) 0 (by norm_num) (by norm_num) [] 0 (by simp)
  rw [smInstStepAgreement (1 / 2) 0 (by norm_num) (by norm_num) [] 0 (by simp)] at e₁
  have hl : 0 < Real.log (1 / (1 / 2 : ℝ)) := Real.log_pos (by norm_num)
  simp only [List.map_nil, List.nil_append, evDiscSum, Real.rpow_one, mul_zero, add_zero,
    zero_mul, neg_zero, Real.rpow_zero] at e₁
  field_simp at e₁
  norm_num at e₁
