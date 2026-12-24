import Trial.Measurable.ProofsClock
import Trial.Measurable.Stated

/-!
# The finite family as measures: a well-formed law is a probability (task 2.11)

Proof of `WaitLaw.isProbabilityMeasure_toMeasure` of `Trial/Measurable/Stated.lean`
(specification `notes/measurable-layer.md`, Sections 3.3 and 6.5), under its name, through the
pieces (`WaitPiece.isProbabilityMeasure_toMeasure`) and the sequences
(`WaitPiece.isProbabilityMeasure_seqMeasure`).
-/

namespace SafeAgents

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

/-- the exponential wait charges every interval `[0, c)` with `c > 0`

* `Λ`: the rate of the clock
* `hΛ`: the rate is positive
* `c`: the end of the interval
* `hc`: `c` is positive

The result is `expWait Λ (Iio c) ≠ 0`. -/
theorem expWait_Iio_ne_zero {Λ : ℝ} (hΛ : 0 < Λ) {c : ℝ≥0} (hc : 0 < c) :
    expWait Λ (Set.Iio c) ≠ 0 := by
  have := isProbabilityMeasure_expWait hΛ
  rw [← Set.compl_Ici, Ne, prob_compl_eq_zero_iff measurableSet_Ici, expWait_Ici hΛ,
    ENNReal.ofReal_eq_one, Real.exp_eq_one_iff, neg_eq_zero]
  have hc' : (0 : ℝ) < c := by exact_mod_cast hc
  exact (mul_pos hΛ hc').ne'

/-- a well-formed piece is a probability measure

* `p`: the piece
* `hp`: `p` is well formed

The result is that `p.toMeasure` is a probability measure. -/
theorem WaitPiece.isProbabilityMeasure_toMeasure {p : WaitPiece ℝ} (hp : p.WF) :
    IsProbabilityMeasure p.toMeasure := by
  cases p with
  | fixed d => exact Measure.dirac.isProbabilityMeasure
  | clock Λ => exact isProbabilityMeasure_expWait hp
  | cut Λ d s =>
    obtain ⟨hΛ, hd, -, -⟩ := hp
    have := isProbabilityMeasure_expWait hΛ
    exact cond_isProbabilityMeasure (expWait_Iio_ne_zero hΛ (Real.toNNReal_pos.2 hd))

/-- a sequence of well-formed pieces is a probability measure

* `ps`: the sequence of pieces
* `h`: every piece of `ps` is well formed

The result is that `WaitPiece.seqMeasure ps` is a probability measure. -/
theorem WaitPiece.isProbabilityMeasure_seqMeasure {ps : List (WaitPiece ℝ)}
    (h : ∀ p ∈ ps, p.WF) : IsProbabilityMeasure (WaitPiece.seqMeasure ps) := by
  induction ps with
  | nil => exact Measure.dirac.isProbabilityMeasure
  | cons p ps ih =>
    have := WaitPiece.isProbabilityMeasure_toMeasure (h p List.mem_cons_self)
    have := ih fun q hq => h q (List.mem_cons_of_mem _ hq)
    exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance

/-- the mass of a mixture of sequences is the sum of its weights, if the weights are not
negative and the sequences of non-zero weight are probabilities

* `L`: the weighted list of sequences of pieces
* `h0`: every weight is `≥ 0`
* `h1`: the measure of every sequence of non-zero weight is a probability

The result is the equation of the mass of the mixture with `ofReal` of the sum of the weights. -/
theorem WaitPiece.mixture_univ (L : List (List (WaitPiece ℝ) × ℝ)) (h0 : ∀ q ∈ L, 0 ≤ q.2)
    (h1 : ∀ q ∈ L, q.2 ≠ 0 → IsProbabilityMeasure (WaitPiece.seqMeasure q.1)) :
    (L.map fun q => ENNReal.ofReal q.2 • WaitPiece.seqMeasure q.1).sum Set.univ
      = ENNReal.ofReal (L.map Prod.snd).sum := by
  induction L with
  | nil => simp
  | cons q L ih =>
    have hq := h0 q List.mem_cons_self
    have hL : 0 ≤ (L.map Prod.snd).sum :=
      List.sum_nonneg fun x hx => by
        obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hx
        exact h0 r (List.mem_cons_of_mem _ hr)
    rw [List.map_cons, List.sum_cons, add_apply, smul_apply,
      ih (fun r hr => h0 r (List.mem_cons_of_mem _ hr))
        (fun r hr => h1 r (List.mem_cons_of_mem _ hr)),
      List.map_cons, List.sum_cons, ENNReal.ofReal_add hq hL]
    congr 1
    by_cases hz : q.2 = 0
    · simp [hz]
    · have := h1 q List.mem_cons_self hz
      simp

/-- a well-formed law is a probability measure

* `l`: the law
* `hl`: `l` is well formed

The result is that `l.toMeasure` is a probability measure. -/
theorem WaitLaw.isProbabilityMeasure_toMeasure {l : WaitLaw ℝ} (hl : l.WF) :
    IsProbabilityMeasure l.toMeasure := by
  refine ⟨?_⟩
  rw [WaitLaw.toMeasure, WaitPiece.mixture_univ l.entries hl.1.1 fun q hq hz =>
    WaitPiece.isProbabilityMeasure_seqMeasure (hl.2 q.1 ⟨q.2, hq, hz⟩)]
  have h : (l.entries.map Prod.snd).sum = 1 := hl.1.2
  rw [h, ENNReal.ofReal_one]

end SafeAgents

section
open SafeAgents
#print axioms WaitLaw.isProbabilityMeasure_toMeasure
end
