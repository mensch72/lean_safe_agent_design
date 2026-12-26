import SafeAgents.Mind.InferenceReal

/-!
# Active inference with preferences about states in the place of perceptions

In `Mind.efeCostAt` each possible perception has a weight, and the risk of an action is the relative
entropy from the predicted law of the perception to these weights.  Another version gives a weight
to each state and takes the relative entropy from the predicted law of the state.  If the weights of
the perceptions are the ones that the weights of the states induce, and every state that can occur
has a positive weight, the two compare as follows.

* `riskStates_eq`: **the risk on states is the risk on perceptions plus the mean, over the
  perceptions, of the relative entropy of the predicted and the preferred law of the state given the
  perception**.  The sensor may make errors of its own; the preferred weights need not sum to 1.
* `riskObs_le_riskStates`: so the risk on states is never smaller; `riskObs_eq_riskStates_iff`: the
  two are equal exactly if after every possible perception the predicted and the preferred law of
  the state agree.

The cost of an action in this version, and an example where the two risks rank two predicted laws in
opposite orders, are in `VersionsRiskStatesCost.lean`.
-/

namespace SafeAgents

namespace Mind

variable {S : GameSig} {X K D Ω T O : Type}

/-! ### The law of the state given a perception -/

/-- **The law of the state given the perception `o`**, by Bayes' rule, for a law `q` of the state
and a sensor that shows `o` in the state `t` with the probability `L t o`.

* `T`: the states
* `O`: the perceptions
* `q`: the law of the state, or weights of the states
* `L`: the law of the perception in each state
* `o`: the perception

The result gives `t` the weight `q t · L t o / ∑ t', q t' · L t' o`. -/
noncomputable def givenObs (q : Meas ℝ T) (L : T → Meas ℝ O) (o : O) : Meas ℝ T :=
  Meas.reweight (fun t => L t o / Meas.bind q L o) q

/-- The weight of a state given a perception, written out.

* `T`: the states
* `O`: the perceptions
* `q`: the law of the state
* `L`: the law of the perception in each state
* `o`: the perception
* `t`: the state

The result is the equation `givenObs q L o t = q t * L t o / Meas.bind q L o`. -/
theorem givenObs_apply (q : Meas ℝ T) (L : T → Meas ℝ O) (o : O) (t : T) :
    givenObs q L o t = q t * L t o / Meas.bind q L o := by
  classical
  rw [givenObs, Meas.reweight, Meas.bind_apply, Meas.expect, Finsupp.sum,
    Finset.sum_eq_single t]
  · simp [mul_div_assoc]
  · intro b _ hb
    simp [hb]
  · intro ht
    simp [Finsupp.notMem_support_iff.1 ht]

/-- A mean as a sum over any finite set that contains the support.

* `T`: the outcomes
* `d`: the law
* `f`: the function
* `s`: the finite set
* `h`: the hypothesis that `s` contains the support of `d`

The result is `Meas.expect d f = ∑ t ∈ s, d t * f t`. -/
theorem expect_eq_sum_subset (d : Meas ℝ T) (f : T → ℝ) (s : Finset T) (h : d.support ⊆ s) :
    Meas.expect d f = ∑ t ∈ s, d t * f t :=
  Finsupp.sum_of_support_subset d h _ fun t _ => by simp

/-- If a state is possible and shows the perception `o` with a positive probability, `o` has a
positive probability.

* `T`: the states
* `O`: the perceptions
* `q`: the law of the state
* `hq`: the hypothesis that `q` has no negative weights
* `L`: the law of the perception in each state
* `hL`: the hypothesis that these laws have no negative weights
* `t`: the state
* `o`: the perception
* `ht`: the hypothesis `0 < q t`
* `ho`: the hypothesis `0 < L t o`

The result is `0 < Meas.bind q L o`. -/
theorem bind_pos {q : Meas ℝ T} (hq : Meas.NonNeg q) {L : T → Meas ℝ O}
    (hL : ∀ t, Meas.NonNeg (L t)) {t : T} {o : O} (ht : 0 < q t) (ho : 0 < L t o) :
    0 < Meas.bind q L o := by
  rw [Meas.bind_apply, expect_eq_sum_subset q _ _ subset_rfl]
  exact lt_of_lt_of_le (mul_pos ht ho) (Finset.single_le_sum
    (f := fun t => q t * L t o) (fun s _ => mul_nonneg (hq s) (hL s o))
    (Finsupp.mem_support_iff.2 ht.ne'))

/-- **First the perception, then the state given it, is the same as first the state, then the
perception.**

* `T`: the states
* `O`: the perceptions
* `q`: the law of the state
* `hq`: the hypothesis that `q` has no negative weights
* `L`: the law of the perception in each state
* `hL`: the hypothesis that these laws have no negative weights
* `f`: a function of the state and the perception

The result is the equation of the two means of `f`. -/
theorem expect_givenObs {q : Meas ℝ T} (hq : Meas.NonNeg q) {L : T → Meas ℝ O}
    (hL : ∀ t, Meas.NonNeg (L t)) (f : T → O → ℝ) :
    (Meas.expect (Meas.bind q L) fun o => Meas.expect (givenObs q L o) fun t => f t o)
      = Meas.expect q fun t => Meas.expect (L t) fun o => f t o := by
  classical
  set A := q.support with hA
  set B := A.biUnion fun t => (L t).support with hB
  have hsub : ∀ t ∈ A, (L t).support ⊆ B := fun t ht =>
    Finset.subset_biUnion_of_mem (fun t => (L t).support) ht
  have hbind : ∀ o, Meas.bind q L o = ∑ t ∈ A, q t * L t o := fun o => by
    rw [Meas.bind_apply, expect_eq_sum_subset q _ _ subset_rfl]
  have hbs : (Meas.bind q L).support ⊆ B := by
    intro o ho
    by_contra hB'
    refine Finsupp.mem_support_iff.1 ho ?_
    rw [hbind]
    refine Finset.sum_eq_zero fun t ht => ?_
    rw [Finsupp.notMem_support_iff.1 fun h => hB' (hsub t ht h), mul_zero]
  have hl : ∀ o, (Meas.expect (givenObs q L o) fun t => f t o)
      = ∑ t ∈ A, q t * (L t o / Meas.bind q L o * f t o) := fun o => by
    rw [givenObs, Meas.expect_reweight, expect_eq_sum_subset q _ _ subset_rfl]
    rfl
  rw [expect_eq_sum_subset _ _ B hbs, expect_eq_sum_subset q _ A subset_rfl]
  have hr : ∀ t ∈ A, q t * Meas.expect (L t) (fun o => f t o)
      = ∑ o ∈ B, q t * (L t o * f t o) := fun t ht => by
    rw [expect_eq_sum_subset (L t) _ B (hsub t ht), Finset.mul_sum]
  rw [Finset.sum_congr rfl hr, Finset.sum_comm]
  refine Finset.sum_congr rfl fun o _ => ?_
  rw [hl, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t ht => ?_
  by_cases h0 : Meas.bind q L o = 0
  · have h1 : q t * L t o = 0 := by
      rw [hbind] at h0
      exact (Finset.sum_eq_zero_iff_of_nonneg fun s _ => mul_nonneg (hq s) (hL s o)).1 h0 t ht
    rw [h0, zero_mul, ← mul_assoc, h1, zero_mul]
  · field_simp

/-! ### The two risks -/

/-- The risk as a mean.

* `T`: the outcomes
* `p`: the weights
* `q`: the law

The result is `riskWith Real.log p q = E_q (log (q t) − log (p t))`. -/
theorem riskWith_eq_expect (p : T → ℝ) (q : Meas ℝ T) :
    riskWith Real.log p q = Meas.expect q fun t => Real.log (q t) - Real.log (p t) := rfl

/-- **The risk on states is the risk on perceptions plus the mean distance of the predicted and the
preferred law of the state given the perception.**

* `T`: the states
* `O`: the perceptions
* `p`: the preferred weights of the states; their sum may be any number
* `hp`: the hypothesis that they are not negative
* `q`: the predicted law of the state
* `hq`: the hypothesis that it has no negative weights
* `L`: the law of the perception in each state
* `hL`: the hypothesis that these laws are probabilities
* `hpq`: the hypothesis that each state that is predicted to be possible has a positive weight

The result is the equation; the weights of the perceptions are those that the weights of the states
induce, `Meas.bind p L`. -/
theorem riskStates_eq {p q : Meas ℝ T} (hp : Meas.NonNeg p) (hq : Meas.NonNeg q)
    {L : T → Meas ℝ O} (hL : ∀ t, Meas.IsProb (L t)) (hpq : ∀ t ∈ q.support, 0 < p t) :
    riskWith Real.log p q = riskWith Real.log (Meas.bind p L) (Meas.bind q L) +
      Meas.expect (Meas.bind q L) fun o => riskWith Real.log (givenObs p L o) (givenObs q L o) := by
  have hL0 := fun t => (hL t).1
  simp only [riskWith_eq_expect]
  rw [expect_givenObs hq hL0 fun t o => Real.log (givenObs q L o t) - Real.log (givenObs p L o t),
    Meas.expect_bind, ← Meas.expect_add_fun]
  refine Meas.expect_congr fun t ht => ?_
  have hqt : 0 < q t := lt_of_le_of_ne (hq t) (Ne.symm (Finsupp.mem_support_iff.1 ht))
  have hpt := hpq t ht
  have hconst : (Meas.expect (L t) fun _ => Real.log (q t) - Real.log (p t))
      = Real.log (q t) - Real.log (p t) := by
    have hm : (L t).sum (fun _ w => w) = 1 := (hL t).2
    simp only [Meas.expect, smul_eq_mul, Finsupp.sum] at hm ⊢
    rw [← Finset.sum_mul, hm, one_mul]
  rw [← Meas.expect_add_fun, ← hconst]
  refine Meas.expect_congr fun o ho => ?_
  have hLo : 0 < L t o := lt_of_le_of_ne (hL0 t o) (Ne.symm (Finsupp.mem_support_iff.1 ho))
  have hqo := bind_pos hq hL0 hqt hLo
  have hpo := bind_pos hp hL0 hpt hLo
  rw [givenObs_apply, givenObs_apply, Real.log_div (mul_pos hqt hLo).ne' hqo.ne',
    Real.log_div (mul_pos hpt hLo).ne' hpo.ne', Real.log_mul hqt.ne' hLo.ne',
    Real.log_mul hpt.ne' hLo.ne']
  ring

/-- The law of the state given a perception of positive probability is a probability.

* `T`: the states
* `O`: the perceptions
* `q`: the law of the state, or weights of the states
* `hq`: the hypothesis that `q` has no negative weights
* `L`: the law of the perception in each state
* `hL`: the hypothesis that these laws have no negative weights
* `o`: the perception
* `ho`: the hypothesis `0 < Meas.bind q L o`

The result is `Meas.IsProb (givenObs q L o)`. -/
theorem givenObs_isProb {q : Meas ℝ T} (hq : Meas.NonNeg q) {L : T → Meas ℝ O}
    (hL : ∀ t, Meas.NonNeg (L t)) {o : O} (ho : 0 < Meas.bind q L o) :
    Meas.IsProb (givenObs q L o) := by
  refine ⟨(Meas.nonNeg_iff _).2 fun t => ?_, ?_⟩
  · rw [givenObs_apply]
    exact div_nonneg (mul_nonneg (hq t) (hL t o)) ho.le
  · rw [Meas.mass_eq_expect, givenObs, Meas.expect_reweight,
      expect_eq_sum_subset q _ _ subset_rfl]
    have h := Meas.bind_apply q L o
    rw [expect_eq_sum_subset q _ _ subset_rfl] at h
    simp only [smul_eq_mul, mul_one, ← mul_div_assoc]
    rw [← Finset.sum_div, ← h, div_self ho.ne']

/-- The conditions under which the relative entropy of the two laws of the state given a perception
is at least 0.

* `T`: the states
* `O`: the perceptions
* `p`: the preferred weights of the states
* `hp`: the hypothesis that they are not negative
* `q`: the predicted law of the state
* `hq`: the hypothesis that it has no negative weights
* `L`: the law of the perception in each state
* `hL`: the hypothesis that these laws are probabilities
* `hpq`: the hypothesis that each state that is predicted to be possible has a positive weight
* `o`: the perception
* `ho`: the hypothesis that `o` is predicted to be possible

The result: the predicted law given `o` is a probability, the preferred weights given `o` are
positive where it is, and there they sum to at most 1. -/
theorem givenObs_conditions {p q : Meas ℝ T} (hp : Meas.NonNeg p) (hq : Meas.NonNeg q)
    {L : T → Meas ℝ O} (hL : ∀ t, Meas.IsProb (L t)) (hpq : ∀ t ∈ q.support, 0 < p t) {o : O}
    (ho : o ∈ (Meas.bind q L).support) :
    Meas.IsProb (givenObs q L o) ∧ (∀ t ∈ (givenObs q L o).support, 0 < givenObs p L o t) ∧
      ∑ t ∈ (givenObs q L o).support, givenObs p L o t ≤ 1 := by
  classical
  have hL0 := fun t => (hL t).1
  have hqo : 0 < Meas.bind q L o :=
    lt_of_le_of_ne (hq.bind (fun t _ => hL0 t) o) (Ne.symm (Finsupp.mem_support_iff.1 ho))
  have hprob := givenObs_isProb hq hL0 hqo
  have hpos : ∀ t ∈ (givenObs q L o).support, 0 < p t ∧ 0 < L t o := by
    intro t ht
    have h := Finsupp.mem_support_iff.1 ht
    rw [givenObs_apply] at h
    have h1 : q t ≠ 0 := fun h0 => h (by rw [h0, zero_mul, zero_div])
    have h2 : L t o ≠ 0 := fun h0 => h (by rw [h0, mul_zero, zero_div])
    exact ⟨hpq t (Finsupp.mem_support_iff.2 h1), lt_of_le_of_ne (hL0 t o) (Ne.symm h2)⟩
  obtain ⟨t₀, ht₀⟩ : (givenObs q L o).support.Nonempty := by
    rw [Finsupp.support_nonempty_iff]
    intro h0
    have := hprob.2
    rw [h0] at this
    simp [Meas.mass] at this
  have hpo : 0 < Meas.bind p L o := bind_pos hp hL0 (hpos t₀ ht₀).1 (hpos t₀ ht₀).2
  have hp' := givenObs_isProb hp hL0 hpo
  refine ⟨hprob, fun t ht => ?_, ?_⟩
  · rw [givenObs_apply]
    exact div_pos (mul_pos (hpos t ht).1 (hpos t ht).2) hpo
  · have hm : ∑ t ∈ (givenObs q L o).support ∪ (givenObs p L o).support, givenObs p L o t = 1 := by
      have h := hp'.2
      rw [Meas.mass_eq_expect, expect_eq_sum_subset _ _ _ Finset.subset_union_right] at h
      simpa using h
    rw [← hm]
    exact Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left fun t _ _ => hp'.1 t

/-- **The risk on states is never smaller than the risk on perceptions.**

* `T`: the states
* `O`: the perceptions
* `p`: the preferred weights of the states
* `hp`: the hypothesis that they are not negative
* `q`: the predicted law of the state
* `hq`: the hypothesis that it has no negative weights
* `L`: the law of the perception in each state
* `hL`: the hypothesis that these laws are probabilities
* `hpq`: the hypothesis that each state that is predicted to be possible has a positive weight

The result is the inequality of the two risks. -/
theorem riskObs_le_riskStates {p q : Meas ℝ T} (hp : Meas.NonNeg p) (hq : Meas.NonNeg q)
    {L : T → Meas ℝ O} (hL : ∀ t, Meas.IsProb (L t)) (hpq : ∀ t ∈ q.support, 0 < p t) :
    riskWith Real.log (Meas.bind p L) (Meas.bind q L) ≤ riskWith Real.log p q := by
  rw [riskStates_eq hp hq hL hpq, le_add_iff_nonneg_right,
    expect_eq_sum_subset _ _ _ subset_rfl]
  refine Finset.sum_nonneg fun o ho => mul_nonneg (hq.bind (fun t _ => (hL t).1) o) ?_
  obtain ⟨h1, h2, h3⟩ := givenObs_conditions hp hq hL hpq ho
  exact riskWith_nonneg _ _ h1 h2 h3

/-- **When the two risks are equal**: exactly if after every possible perception the predicted and
the preferred law of the state agree on the states that are still possible.

* `T`: the states
* `O`: the perceptions
* `p`: the preferred weights of the states
* `hp`: the hypothesis that they are not negative
* `q`: the predicted law of the state
* `hq`: the hypothesis that it has no negative weights
* `L`: the law of the perception in each state
* `hL`: the hypothesis that these laws are probabilities
* `hpq`: the hypothesis that each state that is predicted to be possible has a positive weight

The result is the equivalence. -/
theorem riskObs_eq_riskStates_iff {p q : Meas ℝ T} (hp : Meas.NonNeg p) (hq : Meas.NonNeg q)
    {L : T → Meas ℝ O} (hL : ∀ t, Meas.IsProb (L t)) (hpq : ∀ t ∈ q.support, 0 < p t) :
    riskWith Real.log (Meas.bind p L) (Meas.bind q L) = riskWith Real.log p q ↔
      ∀ o ∈ (Meas.bind q L).support, ∀ t ∈ (givenObs q L o).support,
        givenObs q L o t = givenObs p L o t := by
  rw [riskStates_eq hp hq hL hpq, left_eq_add, expect_eq_sum_subset _ _ _ subset_rfl,
    Finset.sum_eq_zero_iff_of_nonneg]
  · refine forall₂_congr fun o ho => ?_
    obtain ⟨h1, h2, h3⟩ := givenObs_conditions hp hq hL hpq ho
    rw [mul_eq_zero, or_iff_right (Finsupp.mem_support_iff.1 ho),
      riskWith_eq_zero_iff _ _ h1 h2 h3]
  · intro o ho
    obtain ⟨h1, h2, h3⟩ := givenObs_conditions hp hq hL hpq ho
    exact mul_nonneg (hq.bind (fun t _ => (hL t).1) o) (riskWith_nonneg _ _ h1 h2 h3)

end Mind

end SafeAgents
