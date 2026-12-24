import Trial.Measurable.ProofsFamily

/-!
# The finite family as measures: the Laplace weight is the standard weight (task 2.11)

Proof of `WaitLaw.laplaceWeight_toMeasure` of `Trial/Measurable/Stated.lean` (specification
`notes/measurable-layer.md`, Sections 3.3 and 6.5), under its name: for a well-formed law whose
cut pieces carry the exact survival probability, `∫ e^(−ω t) d(l.toMeasure)(t)` is
`l.discount ω (d ↦ e^(−ω d))`.

The steps: the pieces (`WaitPiece.integral_toMeasure`; the cut clock through memorylessness,
`setIntegral_Ici_expWait`), the sequences (`WaitPiece.integral_seqMeasure`: the weight of a sum
of independent waits is the product of the weights) and the mixture
(`WaitPiece.mixture_integral`).
-/

namespace SafeAgents

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

/-- the discount factor is measurable in the time

* `ω`: the discount rate

The result is the measurability of `t ↦ e^(−ω t)` on `ℝ≥0`. -/
theorem measurable_expNeg (ω : ℝ) : Measurable fun t : ℝ≥0 => Real.exp (-(ω * (t : ℝ))) := by
  fun_prop

/-- the discount factor is at most 1 at a rate that is not negative

* `ω`: the discount rate
* `hω`: the rate is `≥ 0`
* `t`: the time

The result is `‖e^(−ω t)‖ ≤ 1`. -/
theorem norm_expNeg_le_one {ω : ℝ} (hω : 0 ≤ ω) (t : ℝ≥0) :
    ‖Real.exp (-(ω * (t : ℝ)))‖ ≤ 1 := by
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hω t.2))

/-- a measurable function bounded by 1 is integrable for a finite measure

* `μ`: the measure
* `[IsFiniteMeasure μ]`: `μ` is finite
* `f`: the function
* `hf`: `f` is measurable
* `hb`: `‖f t‖ ≤ 1` at every `t`

The result is `Integrable f μ`. -/
theorem integrable_of_le_one (μ : Measure ℝ≥0) [IsFiniteMeasure μ] {f : ℝ≥0 → ℝ}
    (hf : Measurable f) (hb : ∀ t, ‖f t‖ ≤ 1) : Integrable f μ :=
  Integrable.of_bound hf.aestronglyMeasurable 1 (ae_of_all _ hb)

/-- the Laplace weight of the exponential wait, as an integral

* `Λ`: the rate of the clock
* `ω`: the discount rate
* `hΛ`: `Λ` is positive
* `hω`: `ω` is `≥ 0`

The result is `∫ e^(−ω t) d(expWait Λ)(t) = Λ / (Λ + ω)`. -/
theorem integral_expWait {Λ ω : ℝ} (hΛ : 0 < Λ) (hω : 0 ≤ ω) :
    ∫ t, Real.exp (-(ω * (t : ℝ))) ∂(expWait Λ) = Λ / (Λ + ω) :=
  laplaceWeight_expWait hΛ hω

/-- the discounted tail of the exponential wait, by memorylessness:
`∫_{t ≥ c} e^(−ω t) = e^(−Λ c) e^(−ω c) Λ/(Λ + ω)`

* `Λ`: the rate of the clock
* `ω`: the discount rate
* `hΛ`: `Λ` is positive
* `hω`: `ω` is `≥ 0`
* `c`: the start of the tail

The result is the equation of the integral on `[c, ∞)` with
`e^(−Λ c) · e^(−ω c) · (Λ / (Λ + ω))`. -/
theorem setIntegral_Ici_expWait {Λ ω : ℝ} (hΛ : 0 < Λ) (hω : 0 ≤ ω) (c : ℝ≥0) :
    ∫ t in Set.Ici c, Real.exp (-(ω * (t : ℝ))) ∂(expWait Λ)
      = Real.exp (-(Λ * (c : ℝ))) * Real.exp (-(ω * (c : ℝ))) * (Λ / (Λ + ω)) := by
  have := isProbabilityMeasure_expWait hΛ
  have hm : Measurable fun u : ℝ≥0 => u - c := by fun_prop
  have h1 : ∫ t, Real.exp (-(ω * (t : ℝ))) ∂(restLaw (expWait Λ) c) = Λ / (Λ + ω) := by
    rw [restLaw_expWait hΛ]
    exact integral_expWait hΛ hω
  rw [restLaw, integral_map hm.aemeasurable (measurable_expNeg ω).aestronglyMeasurable,
    ProbabilityTheory.cond, integral_smul_measure, expWait_Ici hΛ, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal (Real.exp_nonneg _), smul_eq_mul] at h1
  have h2 : ∫ t in Set.Ici c, Real.exp (-(ω * (t : ℝ))) ∂(expWait Λ)
      = Real.exp (-(ω * (c : ℝ)))
        * ∫ t in Set.Ici c, Real.exp (-(ω * ((t - c : ℝ≥0) : ℝ))) ∂(expWait Λ) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ici fun t ht => ?_
    show Real.exp (-(ω * (t : ℝ)))
      = Real.exp (-(ω * (c : ℝ))) * Real.exp (-(ω * ((t - c : ℝ≥0) : ℝ)))
    rw [← Real.exp_add, NNReal.coe_sub (Set.mem_Ici.1 ht)]
    congr 1
    ring
  have he : Real.exp (-(Λ * (c : ℝ))) ≠ 0 := (Real.exp_pos _).ne'
  rw [h2, ← h1]
  field_simp

/-- **the Laplace weight of a piece** is its standard weight with the factor e^(−ωd), for a
well-formed piece; a cut piece is to carry the exact survival probability

* `ω`: the discount rate
* `hω`: the rate is `≥ 0`
* `p`: the piece
* `hp`: `p` is well formed
* `hcut`: if `p` is `cut Λ d s` then `s = e^(−Λ d)`

The result is `∫ e^(−ω t) d(p.toMeasure)(t) = p.discount ω (d ↦ e^(−ω d))`. -/
theorem WaitPiece.integral_toMeasure {ω : ℝ} (hω : 0 ≤ ω) {p : WaitPiece ℝ} (hp : p.WF)
    (hcut : ∀ Λ d s, p = WaitPiece.cut Λ d s → s = Real.exp (-(Λ * d))) :
    ∫ t, Real.exp (-(ω * (t : ℝ))) ∂p.toMeasure
      = WaitPiece.discount ω (fun d => Real.exp (-(ω * d))) p := by
  cases p with
  | fixed d =>
    have hd : 0 ≤ d := hp
    show ∫ t, Real.exp (-(ω * (t : ℝ))) ∂(Measure.dirac d.toNNReal) = Real.exp (-(ω * d))
    rw [integral_dirac, Real.coe_toNNReal d hd]
  | clock Λ => exact integral_expWait hp hω
  | cut Λ d s =>
    obtain ⟨hΛ, hd, -, -⟩ := hp
    have hs : s = Real.exp (-(Λ * d)) := hcut Λ d s rfl
    have := isProbabilityMeasure_expWait hΛ
    have hc : ((d.toNNReal : ℝ≥0) : ℝ) = d := Real.coe_toNNReal d hd.le
    have hs1 : Real.exp (-(Λ * d)) ≤ 1 :=
      Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hΛ.le hd.le))
    have hmass : (expWait Λ (Set.Iio d.toNNReal))⁻¹.toReal = (1 - s)⁻¹ := by
      rw [← Set.compl_Ici, prob_compl_eq_one_sub measurableSet_Ici, expWait_Ici hΛ, hc,
        ENNReal.toReal_inv, ENNReal.toReal_sub_of_le (ENNReal.ofReal_le_one.2 hs1)
          ENNReal.one_ne_top, ENNReal.toReal_one, ENNReal.toReal_ofReal (Real.exp_nonneg _), hs]
    have hsplit := integral_add_compl (μ := expWait Λ) (s := Set.Ici d.toNNReal)
      measurableSet_Ici (integrable_of_le_one _ (measurable_expNeg ω) (norm_expNeg_le_one hω))
    rw [Set.compl_Ici, setIntegral_Ici_expWait hΛ hω, integral_expWait hΛ hω, hc, ← hs]
      at hsplit
    show ∫ t, Real.exp (-(ω * (t : ℝ))) ∂((expWait Λ)[|Set.Iio d.toNNReal])
      = Λ / (Λ + ω) * ((1 - s * Real.exp (-(ω * d))) / (1 - s))
    rw [ProbabilityTheory.cond, integral_smul_measure, hmass, smul_eq_mul,
      eq_sub_of_add_eq' hsplit]
    ring

/-- **the Laplace weight of a sequence of pieces** is the product of the standard weights of
its pieces: the weight of a sum of independent waits is the product of the weights

* `ω`: the discount rate
* `hω`: the rate is `≥ 0`
* `ps`: the sequence of pieces
* `h`: every piece of `ps` is well formed
* `hcut`: every cut piece `cut Λ d s` of `ps` has `s = e^(−Λ d)`

The result is the equation of `∫ e^(−ω t) d(seqMeasure ps)(t)` with the product over `ps` of
`WaitPiece.discount ω (d ↦ e^(−ω d))`. -/
theorem WaitPiece.integral_seqMeasure {ω : ℝ} (hω : 0 ≤ ω) {ps : List (WaitPiece ℝ)}
    (h : ∀ p ∈ ps, p.WF)
    (hcut : ∀ Λ d s, WaitPiece.cut Λ d s ∈ ps → s = Real.exp (-(Λ * d))) :
    ∫ t, Real.exp (-(ω * (t : ℝ))) ∂(WaitPiece.seqMeasure ps)
      = (ps.map (WaitPiece.discount ω fun d => Real.exp (-(ω * d)))).prod := by
  induction ps with
  | nil =>
    show ∫ t, Real.exp (-(ω * (t : ℝ))) ∂(Measure.dirac (0 : ℝ≥0)) = 1
    rw [integral_dirac]
    simp
  | cons p ps ih =>
    have := WaitPiece.isProbabilityMeasure_toMeasure (h p List.mem_cons_self)
    have := WaitPiece.isProbabilityMeasure_seqMeasure fun q hq => h q (List.mem_cons_of_mem _ hq)
    have hadd : Measurable fun q : ℝ≥0 × ℝ≥0 => q.1 + q.2 := by fun_prop
    have hmul : ∀ q : ℝ≥0 × ℝ≥0, Real.exp (-(ω * ((q.1 + q.2 : ℝ≥0) : ℝ)))
        = Real.exp (-(ω * (q.1 : ℝ))) * Real.exp (-(ω * (q.2 : ℝ))) := by
      intro q
      rw [← Real.exp_add, NNReal.coe_add]
      congr 1
      ring
    rw [WaitPiece.seqMeasure,
      integral_map hadd.aemeasurable (measurable_expNeg ω).aestronglyMeasurable]
    simp_rw [hmul]
    rw [integral_prod_mul (fun t : ℝ≥0 => Real.exp (-(ω * (t : ℝ))))
        (fun t : ℝ≥0 => Real.exp (-(ω * (t : ℝ)))),
      WaitPiece.integral_toMeasure hω (h p List.mem_cons_self)
        (fun Λ d s hp => hcut Λ d s (hp ▸ List.mem_cons_self)),
      ih (fun q hq => h q (List.mem_cons_of_mem _ hq))
        (fun Λ d s hm => hcut Λ d s (List.mem_cons_of_mem _ hm)),
      List.map_cons, List.prod_cons]

/-- the integral against a mixture of sequences is the weighted sum of the integrals, for a
measurable function bounded by 1

* `f`: the function integrated
* `hf`: `f` is measurable
* `hb`: `‖f t‖ ≤ 1` at every `t`
* `L`: the weighted list of sequences of pieces
* `h0`: every weight is `≥ 0`
* `h1`: the measure of every sequence of non-zero weight is a probability

The result is the equation of the integral against the mixture with the sum over the entries
`(ps, w)` of `w · ∫ f d(seqMeasure ps)`. -/
theorem WaitPiece.mixture_integral {f : ℝ≥0 → ℝ} (hf : Measurable f) (hb : ∀ t, ‖f t‖ ≤ 1)
    (L : List (List (WaitPiece ℝ) × ℝ)) (h0 : ∀ q ∈ L, 0 ≤ q.2)
    (h1 : ∀ q ∈ L, q.2 ≠ 0 → IsProbabilityMeasure (WaitPiece.seqMeasure q.1)) :
    ∫ t, f t ∂(L.map fun q => ENNReal.ofReal q.2 • WaitPiece.seqMeasure q.1).sum
      = (L.map fun q => q.2 * ∫ t, f t ∂(WaitPiece.seqMeasure q.1)).sum := by
  induction L with
  | nil => simp
  | cons q L ih =>
    have h0' : ∀ r ∈ L, 0 ≤ r.2 := fun r hr => h0 r (List.mem_cons_of_mem _ hr)
    have h1' : ∀ r ∈ L, r.2 ≠ 0 → IsProbabilityMeasure (WaitPiece.seqMeasure r.1) :=
      fun r hr => h1 r (List.mem_cons_of_mem _ hr)
    have hfin : IsFiniteMeasure
        (L.map fun q => ENNReal.ofReal q.2 • WaitPiece.seqMeasure q.1).sum :=
      ⟨by rw [WaitPiece.mixture_univ L h0' h1']; exact ENNReal.ofReal_lt_top⟩
    have hfinq : IsFiniteMeasure (ENNReal.ofReal q.2 • WaitPiece.seqMeasure q.1) := by
      by_cases hz : q.2 = 0
      · rw [hz, ENNReal.ofReal_zero, zero_smul]
        infer_instance
      · have := h1 q List.mem_cons_self hz
        exact ⟨by
          rw [smul_apply, measure_univ, smul_eq_mul, mul_one]
          exact ENNReal.ofReal_lt_top⟩
    rw [List.map_cons, List.sum_cons,
      integral_add_measure (integrable_of_le_one _ hf hb) (integrable_of_le_one _ hf hb),
      integral_smul_measure, ih h0' h1', List.map_cons, List.sum_cons,
      ENNReal.toReal_ofReal (h0 q List.mem_cons_self), smul_eq_mul]

/-- **the Laplace weight of a law of the finite family** is its standard weight with the factor
e^(−ωd), for a well-formed law whose cut pieces carry the exact survival probability

* `l`: the law
* `hl`: `l` is well formed
* `hcut`: every cut piece `cut Λ d s` of a charged sequence has `s = e^(−Λ d)`
* `ω`: the discount rate
* `hω`: the rate is `≥ 0`

The result is `∫ e^(−ω t) d(l.toMeasure)(t) = l.discount ω (d ↦ e^(−ω d))`. -/
theorem WaitLaw.laplaceWeight_toMeasure {l : WaitLaw ℝ} (hl : l.WF)
    (hcut : ∀ ps, l.Charges ps → ∀ Λ d s, WaitPiece.cut Λ d s ∈ ps → s = Real.exp (-(Λ * d)))
    {ω : ℝ} (hω : 0 ≤ ω) :
    ∫ t, Real.exp (-(ω * t)) ∂l.toMeasure = l.discount ω fun d => Real.exp (-(ω * d)) := by
  rw [WaitLaw.toMeasure, WaitPiece.mixture_integral (measurable_expNeg ω)
    (norm_expNeg_le_one hω) l.entries hl.1.1 fun q hq hz =>
      WaitPiece.isProbabilityMeasure_seqMeasure (hl.2 q.1 ⟨q.2, hq, hz⟩)]
  show _ = (l.entries.map fun p => p.2 • (p.1.map
    (WaitPiece.discount ω fun d => Real.exp (-(ω * d)))).prod).sum
  congr 1
  refine List.map_congr_left fun q hq => ?_
  by_cases hz : q.2 = 0
  · simp [hz]
  · rw [WaitPiece.integral_seqMeasure hω (hl.2 q.1 ⟨q.2, hq, hz⟩) (hcut q.1 ⟨q.2, hq, hz⟩),
      smul_eq_mul]

end SafeAgents

section
open SafeAgents
#print axioms WaitLaw.laplaceWeight_toMeasure
end
