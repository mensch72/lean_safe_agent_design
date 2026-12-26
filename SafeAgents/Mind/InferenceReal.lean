import SafeAgents.Mind.Inference
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# The expected free energy with the real logarithm, 1: the risk term (plan task 9.1)

The definitions `riskWith` and `entWith` of `SafeAgents/Mind/Inference.lean` hold for any function
in the place of the logarithm.  Here the logarithm is `Real.log`.

* **Gibbs' inequality.**  `riskWith_ge`, `riskWith_nonneg`, `riskWith_eq_zero_iff`: the risk of a
  probability against preference weights with sum at most 1 is not negative, and 0 exactly if the
  probability agrees with the weights on the outcomes that it charges.
* **Convexity and continuity.**  `riskWith_convexOn`: `q ↦ ∑ q ln (q / p̃)` is convex on the
  non-negative measures; `riskWith_continuous`: continuous, for finitely many outcomes;
  `riskWith_continuous_segment`: continuous along every segment, for any type of outcomes.
* **The expected free energy as a function of totals.**  `efeOf`: the sum over the steps of the
  risks plus the ambiguity, as a function of a vector `v` of expected totals; `efeOf_convexOn`,
  `efeSublevel_convex`, `efeOf_continuous_segment`.

`SafeAgents/Mind/SatisficeTotals.lean` shows that `classicalEFE` is `efeOf` of the vector of the
expected totals of linear metrics.
-/

namespace SafeAgents
namespace Mind

variable {O Ω K : Type}

/-! ### One term -/

/-- the term `t ln (t / p)` is a convex function of `t ≥ 0`.

* `p`: the preference weight of the outcome (any number; a positive one gives the term its meaning,
  question C39)

The result is `ConvexOn ℝ (Set.Ici 0) fun t => t * (Real.log t - Real.log p)`. -/
theorem riskTerm_convexOn (p : ℝ) :
    ConvexOn ℝ (Set.Ici (0 : ℝ)) fun t => t * (Real.log t - Real.log p) := by
  refine ⟨convex_Ici 0, fun x hx y hy a b ha hb hab => ?_⟩
  have h := Real.convexOn_mul_log.2 hx hy ha hb hab
  simp only [smul_eq_mul] at h ⊢
  linarith

/-- the term `t ln (t / p)` is a continuous function of `t`.

* `p`: the preference weight of the outcome

The result is `Continuous fun t => t * (Real.log t - Real.log p)`. -/
theorem riskTerm_continuous (p : ℝ) :
    Continuous fun t : ℝ => t * (Real.log t - Real.log p) := by
  simp only [mul_sub]
  exact Real.continuous_mul_log.sub (continuous_id.mul continuous_const)

/-- the term `t ln (t / p)` is at least `t - p`.

* `ht`, `hp`: `0 < t`; `0 < p`
* `t`: the weight of the outcome, with `ht`: it is positive
* `p`: its preference weight, with `hp`: it is positive

The result is `t - p ≤ t * (Real.log t - Real.log p)`. -/
theorem riskTerm_ge {t p : ℝ} (ht : 0 < t) (hp : 0 < p) :
    t - p ≤ t * (Real.log t - Real.log p) := by
  have h := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hp ht)) ht.le
  rw [Real.log_div hp.ne' ht.ne', mul_sub t (p / t), mul_div_cancel₀ p ht.ne'] at h
  linarith

/-- the term `t ln (t / p)` is more than `t - p` if `t ≠ p`.

* `ht`, `hp`: `0 < t`; `0 < p`
* `t`: the weight of the outcome, with `ht`: it is positive
* `p`: its preference weight, with `hp`: it is positive
* `h`: the two differ

The result is `t - p < t * (Real.log t - Real.log p)`. -/
theorem riskTerm_gt {t p : ℝ} (ht : 0 < t) (hp : 0 < p) (h : t ≠ p) :
    t - p < t * (Real.log t - Real.log p) := by
  have h1 : p / t ≠ 1 := fun h1 => h ((div_eq_one_iff_eq ht.ne').1 h1).symm
  have h2 := mul_lt_mul_of_pos_left (Real.log_lt_sub_one_of_pos (div_pos hp ht) h1) ht
  rw [Real.log_div hp.ne' ht.ne', mul_sub t (p / t), mul_div_cancel₀ p ht.ne'] at h2
  linarith

/-! ### Gibbs' inequality -/

/-- the risk as a sum over any finite set that contains the support.

* `K`: the scalars (implicit)
* `[Ring K]`: `K` is a ring
* `h`: `q.support ⊆ s`
* `O`: the outcomes
* `K`, with `[Ring K]`: the scalars
* `lg`: the logarithm
* `pref`: the preference weights
* `q`: the law of the outcome
* `s`: a finite set of outcomes, with `h`: it contains the support of `q`

The result is `riskWith lg pref q = ∑ o ∈ s, q o * (lg (q o) - lg (pref o))`. -/
theorem riskWith_eq_sum [Ring K] (lg : K → K) (pref : O → K) (q : Meas K O) (s : Finset O)
    (h : q.support ⊆ s) : riskWith lg pref q = ∑ o ∈ s, q o * (lg (q o) - lg (pref o)) :=
  Finsupp.sum_of_support_subset q h _ fun _ _ => zero_mul _

/-- **Gibbs' inequality** for a measure of any mass.

* `hq`: `q.NonNeg`
* `O`: the outcomes
* `pref`: the preference weights
* `q`: the measure, with `hq`: it is non-negative
* `hp`: the preference weights are positive on the support of `q`

The result is `Meas.mass q - ∑ o ∈ q.support, pref o ≤ riskWith Real.log pref q`. -/
theorem riskWith_ge (pref : O → ℝ) (q : Meas ℝ O) (hq : Meas.NonNeg q)
    (hp : ∀ o ∈ q.support, 0 < pref o) :
    Meas.mass q - ∑ o ∈ q.support, pref o ≤ riskWith Real.log pref q := by
  have hm : Meas.mass q = ∑ o ∈ q.support, q o := rfl
  rw [hm, ← Finset.sum_sub_distrib]
  exact Finset.sum_le_sum fun o ho =>
    riskTerm_ge (lt_of_le_of_ne (hq o) (Finsupp.mem_support_iff.1 ho).symm) (hp o ho)

/-- **the risk of a probability is not negative**, against preference weights whose sum over the
outcomes that it charges is at most 1.

* `hq`: `q.IsProb`
* `O`: the outcomes
* `pref`: the preference weights
* `q`: the law of the outcome, with `hq`: it is a probability
* `hp`: the preference weights are positive on the support of `q`
* `h1`: their sum over the support of `q` is at most 1

The result is `0 ≤ riskWith Real.log pref q`. -/
theorem riskWith_nonneg (pref : O → ℝ) (q : Meas ℝ O) (hq : Meas.IsProb q)
    (hp : ∀ o ∈ q.support, 0 < pref o) (h1 : ∑ o ∈ q.support, pref o ≤ 1) :
    0 ≤ riskWith Real.log pref q := by
  have h := riskWith_ge pref q hq.1 hp
  rw [hq.2] at h
  linarith

/-- **the risk is 0 exactly if the probability is the preferred one** on the outcomes that it
charges.

* `hq`: `q.IsProb`
* `O`: the outcomes
* `pref`: the preference weights
* `q`: the law of the outcome, with `hq`: it is a probability
* `hp`: the preference weights are positive on the support of `q`
* `h1`: their sum over the support of `q` is at most 1

The result is `riskWith Real.log pref q = 0 ↔ ∀ o ∈ q.support, q o = pref o`. -/
theorem riskWith_eq_zero_iff (pref : O → ℝ) (q : Meas ℝ O) (hq : Meas.IsProb q)
    (hp : ∀ o ∈ q.support, 0 < pref o) (h1 : ∑ o ∈ q.support, pref o ≤ 1) :
    riskWith Real.log pref q = 0 ↔ ∀ o ∈ q.support, q o = pref o := by
  have hpos : ∀ o ∈ q.support, 0 < q o := fun o ho =>
    lt_of_le_of_ne (hq.1 o) (Finsupp.mem_support_iff.1 ho).symm
  refine ⟨fun h0 => ?_, fun h => Finset.sum_eq_zero fun o ho => ?_⟩
  · by_contra hne
    push Not at hne
    obtain ⟨o, ho, hne⟩ := hne
    have hlt : ∑ o ∈ q.support, (q o - pref o) < riskWith Real.log pref q :=
      Finset.sum_lt_sum (fun o ho => riskTerm_ge (hpos o ho) (hp o ho))
        ⟨o, ho, riskTerm_gt (hpos o ho) (hp o ho) hne⟩
    have hm : ∑ o ∈ q.support, q o = 1 := hq.2
    rw [Finset.sum_sub_distrib, hm, h0] at hlt
    linarith
  · show q o * (Real.log (q o) - Real.log (pref o)) = 0
    rw [h o ho, sub_self, mul_zero]

/-! ### Convexity and continuity of the risk -/

/-- **the risk is a convex function of the law of the outcome**: `q ↦ ∑ q ln (q / p̃)` on the
non-negative measures (in particular on the probabilities), for any type of outcomes.

* `O`: the outcomes
* `pref`: the preference weights (positive weights give the term its meaning, question C39; the
  convexity does not use it)

The result is `ConvexOn ℝ {q | Meas.NonNeg q} (riskWith Real.log pref)`. -/
theorem riskWith_convexOn (pref : O → ℝ) :
    ConvexOn ℝ {q : Meas ℝ O | Meas.NonNeg q} (riskWith Real.log pref) := by
  classical
  refine ⟨fun q hq q' hq' a b ha hb _ o => ?_, fun q hq q' hq' a b ha hb hab => ?_⟩
  · exact add_nonneg (mul_nonneg ha (hq o)) (mul_nonneg hb (hq' o))
  · have hs : (a • q + b • q').support ⊆ q.support ∪ q'.support :=
      Finsupp.support_add.trans (Finset.union_subset_union Finsupp.support_smul
        Finsupp.support_smul)
    rw [riskWith_eq_sum _ _ _ _ hs, riskWith_eq_sum _ _ q _ Finset.subset_union_left,
      riskWith_eq_sum _ _ q' _ Finset.subset_union_right, Finset.smul_sum, Finset.smul_sum,
      ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun o _ => (riskTerm_convexOn (pref o)).2 (hq o) (hq' o) ha hb hab

/-- **the risk is continuous**, for finitely many outcomes.

* `O`: the outcomes (implicit)
* `[Finite O]`: `O` is finite
* `O`, with `[Finite O]`: the outcomes
* `pref`: the preference weights

The result is the continuity of `q ↦ riskWith Real.log pref q` on the functions `O → ℝ`. -/
theorem riskWith_continuous [Finite O] (pref : O → ℝ) :
    Continuous fun q : O → ℝ => riskWith Real.log pref (Finsupp.equivFunOnFinite.symm q) := by
  have := Fintype.ofFinite O
  simp only [fun q : O → ℝ => riskWith_eq_sum Real.log pref (Finsupp.equivFunOnFinite.symm q)
    Finset.univ (Finset.subset_univ _)]
  exact continuous_finsetSum _ fun o _ => (riskTerm_continuous (pref o)).comp (continuous_apply o)

/-- **the risk is continuous along every segment** of measures, for any type of outcomes.

* `O`: the outcomes
* `pref`: the preference weights
* `q`, `q'`: the ends of the segment

The result is the continuity of `t ↦ riskWith Real.log pref ((1 - t) • q + t • q')`. -/
theorem riskWith_continuous_segment (pref : O → ℝ) (q q' : Meas ℝ O) :
    Continuous fun t : ℝ => riskWith Real.log pref ((1 - t) • q + t • q') := by
  classical
  have hs : ∀ t : ℝ, ((1 - t) • q + t • q').support ⊆ q.support ∪ q'.support := fun t =>
    Finsupp.support_add.trans (Finset.union_subset_union Finsupp.support_smul Finsupp.support_smul)
  simp only [fun t : ℝ => riskWith_eq_sum Real.log pref _ _ (hs t)]
  exact continuous_finsetSum _ fun o _ => (riskTerm_continuous (pref o)).comp
    (((continuous_const.sub continuous_id).mul continuous_const).add
      (continuous_id.mul continuous_const))

/-! ### The expected free energy as a function of the vector of totals -/

/-- **the classical expected free energy as a function of expected totals**: for a vector `v` whose
part `v.1 τ` is the measure of the readings at step τ and whose part `v.2` is the total ambiguity,
the sum of the risks over the steps plus `v.2`.  It is this function of the totals that the plan's
bridge (Section 5.11) calls G; the vector is made of the totals of linear metrics
(`SafeAgents/Mind/SatisficeTotals.lean`).

* `K`: the scalars (implicit)
* `[Ring K]`: `K` is a ring
* `Ω`: the readings
* `K`, with `[Ring K]`: the scalars
* `lg`: the logarithm
* `T`: the number of steps
* `pref`: the preference weights of each step
* `v`: the vector of expected totals

The result is `(∑ τ, riskWith lg (pref τ) (v.1 τ)) + v.2`. -/
noncomputable def efeOf [Ring K] (lg : K → K) {T : ℕ} (pref : Fin T → Ω → K)
    (v : (Fin T → Meas K Ω) × K) : K :=
  (∑ τ, riskWith lg (pref τ) (v.1 τ)) + v.2

/-- **the classical expected free energy is a convex function of the vector of totals**, on the
vectors whose measures of readings are non-negative.

* `Ω`: the readings
* `T`: the number of steps
* `pref`: the preference weights of each step

The result is `ConvexOn ℝ {v | ∀ τ, Meas.NonNeg (v.1 τ)} (efeOf Real.log pref)`. -/
theorem efeOf_convexOn {T : ℕ} (pref : Fin T → Ω → ℝ) :
    ConvexOn ℝ {v : (Fin T → Meas ℝ Ω) × ℝ | ∀ τ, Meas.NonNeg (v.1 τ)}
      (efeOf Real.log pref) := by
  refine ⟨fun v hv w hw a b ha hb hab τ =>
    (riskWith_convexOn (pref τ)).1 (hv τ) (hw τ) ha hb hab, fun v hv w hw a b ha hb hab => ?_⟩
  have h : ∑ τ, riskWith Real.log (pref τ) ((a • v + b • w).1 τ)
      ≤ ∑ τ, (a • riskWith Real.log (pref τ) (v.1 τ) + b • riskWith Real.log (pref τ) (w.1 τ)) :=
    Finset.sum_le_sum fun τ _ => (riskWith_convexOn (pref τ)).2 (hv τ) (hw τ) ha hb hab
  rw [Finset.sum_add_distrib, ← Finset.smul_sum, ← Finset.smul_sum] at h
  have h2 : (a • v + b • w).2 = a • v.2 + b • w.2 := rfl
  unfold efeOf
  rw [h2]
  simp only [smul_eq_mul] at h ⊢
  linarith

/-- **the aspiration set {G ≤ G₀}** of satisficing active inference: the vectors of totals with
non-negative measures of readings and an expected free energy of at most `G₀`.

* `Ω`: the readings
* `T`: the number of steps
* `pref`: the preference weights of each step
* `G₀`: the threshold

The result is a set of vectors of totals. -/
def efeSublevel {T : ℕ} (pref : Fin T → Ω → ℝ) (G₀ : ℝ) : Set ((Fin T → Meas ℝ Ω) × ℝ) :=
  {v | (∀ τ, Meas.NonNeg (v.1 τ)) ∧ efeOf Real.log pref v ≤ G₀}

/-- the sublevel sets of the classical expected free energy are convex, for every threshold.

* `Ω`: the readings
* `T`: the number of steps
* `pref`: the preference weights of each step
* `G₀`: the threshold

The result is `Convex ℝ (efeSublevel pref G₀)`. -/
theorem efeSublevel_convex {T : ℕ} (pref : Fin T → Ω → ℝ) (G₀ : ℝ) :
    Convex ℝ (efeSublevel pref G₀) :=
  (efeOf_convexOn pref).convex_le G₀

/-- the classical expected free energy is continuous along every segment of vectors of totals.

* `Ω`: the readings
* `T`: the number of steps
* `pref`: the preference weights of each step
* `v`, `w`: the ends of the segment

The result is the continuity of `t ↦ efeOf Real.log pref ((1 - t) • v + t • w)`. -/
theorem efeOf_continuous_segment {T : ℕ} (pref : Fin T → Ω → ℝ)
    (v w : (Fin T → Meas ℝ Ω) × ℝ) :
    Continuous fun t : ℝ => efeOf Real.log pref ((1 - t) • v + t • w) :=
  (continuous_finsetSum _ fun τ _ => riskWith_continuous_segment (pref τ) (v.1 τ) (w.1 τ)).add
    (((continuous_const.sub continuous_id).mul continuous_const).add
      (continuous_id.mul continuous_const))

end Mind
end SafeAgents
