import SafeAgents.Mind.ShareAgree
import Trial.Mind.VersionsAgreeLaw

/-!
# In the long run a belief learns the law of the readings, and nothing else

Two AI players see the same independent readings and explain them in the same way, but start from
different beliefs `p` and `q` about finitely many hypotheses.  `SafeAgents/Mind/ShareAgree.lean`
asks when they agree after each record.  Here they are asked to agree *in the long run* only
(`ReadingLaws.Merge`).

This file has the limit of one belief:

* `ReadingLaws.tendsto_after`: **if the readings come from a hypothesis whose law the belief holds
  possible, then almost surely the belief tends to the first belief, given the law of the
  readings** (`ReadingLaws.limit`).  So hypotheses with other laws are given up, and between those
  with the same law nothing is learnt.
* `ReadingLaws.merge_iff_limit_eq`: two beliefs that both hold the law possible merge almost surely
  exactly if their limits agree.

When the limits agree is in `VersionsAgreeIff.lean`.
-/

open MeasureTheory Filter Topology

namespace SafeAgents.Mind

/-! ### Bayes' rule as a quotient of sums -/

section Quotient

variable {Θ R : Type}

/-- The probability of a record under a first belief, as a finite sum.

* `Θ`, `R`: the hypotheses and the records
* `p`: the first belief
* `lik`: the likelihood of each record under each hypothesis
* `r`: the record

The result is the sum over the hypotheses that `p` holds possible. -/
theorem jointGiven_mass_eq_sum (p : FinDist ℝ Θ) (lik : Θ → R → ℝ) (r : R) :
    (jointGiven p lik r).mass
      = ∑ θ ∈ p.toFinsupp.support, p.toFinsupp θ * lik θ r := by
  have h1 : (jointGiven p lik r).mass = p.expect fun θ => lik θ r := by
    rw [jointGiven, FinDist.mass_eq_expect, FinDist.expect_reweight]
    simp only [smul_eq_mul, mul_one]
  rw [h1, ← FinDist.expect_toFinsupp]
  rfl

/-- The belief in one hypothesis after a record.

* `Θ`, `R`: the hypotheses and the records
* `p`: the first belief
* `lik`: the likelihood of each record under each hypothesis
* `r`: the record
* `θ`: the hypothesis

The result is the quotient of its joint weight and the probability of the record. -/
theorem postGiven_apply (p : FinDist ℝ Θ) (lik : Θ → R → ℝ) (r : R) (θ : Θ) :
    (postGiven p lik r).toFinsupp θ
      = (∑ θ' ∈ p.toFinsupp.support, p.toFinsupp θ' * lik θ' r)⁻¹
        * (p.toFinsupp θ * lik θ r) := by
  rw [postGiven, normalise_toFinsupp, Finsupp.smul_apply, smul_eq_mul, jointGiven_mass_eq_sum,
    jointGiven, reweight_toFinsupp_apply]

/-- A factor that is common to all likelihoods does not matter.

* `Θ`, `R`: the hypotheses and the records
* `p`: the first belief
* `lik`: the likelihood of each record under each hypothesis
* `r`: the record
* `W`: the factor
* `hW`: the hypothesis that it is not 0
* `Λ`: the rest of the likelihoods
* `h`: the hypothesis that each likelihood is the product
* `θ`: a hypothesis

The result is the belief in it, computed without the factor. -/
theorem postGiven_apply_of_factor (p : FinDist ℝ Θ) (lik : Θ → R → ℝ) (r : R) {W : ℝ} (hW : W ≠ 0)
    {Λ : Θ → ℝ} (h : ∀ θ, lik θ r = W * Λ θ) (θ : Θ) :
    (postGiven p lik r).toFinsupp θ
      = (∑ θ' ∈ p.toFinsupp.support, p.toFinsupp θ' * Λ θ')⁻¹ * (p.toFinsupp θ * Λ θ) := by
  rw [postGiven_apply]
  have h1 : ∀ θ', p.toFinsupp θ' * lik θ' r = W * (p.toFinsupp θ' * Λ θ') := fun θ' => by
    rw [h]; ring
  simp only [h1, ← Finset.mul_sum]
  rw [mul_inv, mul_mul_mul_comm, inv_mul_cancel₀ hW, one_mul]

end Quotient

namespace ReadingLaws

variable {Θ Ω : Type} [MeasurableSpace Ω] (𝓛 : ReadingLaws Θ Ω)

/-! ### Beliefs after a record of independent readings -/

/-- **The likelihood of a record of independent readings**: the product of the densities of the
readings.  The record `(n, ω)` consists of the first `n` readings of the sequence `ω`.

* `Θ`, `Ω`: the hypotheses and the readings
* `[MeasurableSpace Ω]`: which sets of readings have a probability
* `𝓛`: the family of the laws
* `θ`: the hypothesis
* `r`: the record

The result is a real number. -/
def firstLik (θ : Θ) (r : ℕ × (ℕ → Ω)) : ℝ := ∏ i ∈ Finset.range r.1, 𝓛.dens θ (r.2 i)

/-- **The belief after the first readings**: Bayes' rule with these likelihoods.

* `Θ`, `Ω`: the hypotheses and the readings
* `[MeasurableSpace Ω]`: which sets of readings have a probability
* `𝓛`: the family of the laws
* `p`: the first belief
* `ω`: the sequence of the readings
* `n`: how many of them have been seen

The result is the measure `Mind.postGiven` on the hypotheses. -/
noncomputable def after (p : FinDist ℝ Θ) (ω : ℕ → Ω) (n : ℕ) : Meas ℝ Θ :=
  (postGiven p 𝓛.firstLik (n, ω)).toFinsupp

/-- **A belief holds the law of a hypothesis possible**: it gives some hypothesis with this law a
weight other than 0.

* `Θ`, `Ω`: the hypotheses and the readings
* `[MeasurableSpace Ω]`: which sets of readings have a probability
* `𝓛`: the family of the laws
* `p`: the belief
* `θ₀`: the hypothesis

The result is a proposition; it does not ask that `θ₀` itself has a weight. -/
def Possible (p : FinDist ℝ Θ) (θ₀ : Θ) : Prop :=
  ∃ θ, p.toFinsupp θ ≠ 0 ∧ 𝓛.law θ = 𝓛.law θ₀

open Classical in
/-- **The first belief, given the law of the readings**: what is left of the belief if one is told
which law the readings have.

* `Θ`, `Ω`: the hypotheses and the readings
* `[MeasurableSpace Ω]`: which sets of readings have a probability
* `𝓛`: the family of the laws
* `p`: the first belief
* `θ₀`: a hypothesis with the law that is told

The result is `Mind.postGiven` for the record that shows the cell of the hypothesis, where a cell
consists of the hypotheses with the same law. -/
noncomputable def limit (p : FinDist ℝ Θ) (θ₀ : Θ) : Meas ℝ Θ :=
  (postGiven p (cellLik 𝓛.law) (𝓛.law θ₀)).toFinsupp

/-- **Two beliefs merge** along a sequence of readings: for each hypothesis the difference of the
two weights tends to 0.  As the beliefs have finitely many hypotheses, this is the same as to say
that their total distance tends to 0 (`Merge.tendsto_sum`).

* `Θ`, `Ω`: the hypotheses and the readings
* `[MeasurableSpace Ω]`: which sets of readings have a probability
* `𝓛`: the family of the laws
* `p`, `q`: the two first beliefs
* `ω`: the sequence of the readings

The result is a proposition. -/
def Merge (p q : FinDist ℝ Θ) (ω : ℕ → Ω) : Prop :=
  ∀ θ, Tendsto (fun n => 𝓛.after p ω n θ - 𝓛.after q ω n θ) atTop (𝓝 0)

variable {𝓛} {p q : FinDist ℝ Θ}

/-- Beliefs that merge have a total distance that tends to 0.

* `Θ`, `Ω`: the hypotheses and the readings
* `[MeasurableSpace Ω]`: which sets of readings have a probability
* `𝓛`: the family of the laws
* `p`, `q`: the two first beliefs
* `ω`: the sequence of the readings
* `h`: the hypothesis that the beliefs merge
* `s`: a finite set of hypotheses, for example all that one of the two holds possible

The result is that the sum of the distances over the set tends to 0. -/
theorem Merge.tendsto_sum {ω : ℕ → Ω} (h : 𝓛.Merge p q ω) (s : Finset Θ) :
    Tendsto (fun n => ∑ θ ∈ s, |𝓛.after p ω n θ - 𝓛.after q ω n θ|) atTop (𝓝 0) := by
  have h1 := tendsto_finsetSum s fun θ _ => (h θ).abs
  simpa using h1

/-- The weight that a belief gives to the hypotheses with the law of `θ₀` is positive if it holds
this law possible.

* `Θ`, `Ω`: the hypotheses and the readings
* `[MeasurableSpace Ω]`: which sets of readings have a probability
* `𝓛`: the family of the laws
* `p`: the belief
* `[DecidableEq (Measure Ω)]`: laws are compared
* `hp`: the hypothesis that no weight is negative
* `θ₀`: the hypothesis
* `h`: the hypothesis that the belief holds its law possible

The result is that the sum of these weights is positive. -/
theorem Possible.sum_pos [DecidableEq (Measure Ω)] (hp : p.NonNeg) {θ₀ : Θ}
    (h : 𝓛.Possible p θ₀) :
    0 < ∑ θ ∈ p.toFinsupp.support, p.toFinsupp θ * cellLik 𝓛.law θ (𝓛.law θ₀) := by
  obtain ⟨θ, h1, h2⟩ := h
  have h0 := (Meas.nonNeg_iff _).1 (FinDist.NonNeg.toFinsupp hp)
  refine Finset.sum_pos' (fun θ' _ => mul_nonneg (h0 θ') ?_)
    ⟨θ, Finsupp.mem_support_iff.2 h1, ?_⟩
  · unfold cellLik; split_ifs <;> simp
  · rw [cellLik, ite_eq_left h2, mul_one]
    exact lt_of_le_of_ne (h0 θ) h1.symm

/-- **In the long run a belief learns the law of the readings, and nothing else.**  If the readings
come from a hypothesis whose law the belief holds possible, then almost surely the belief tends to
the first belief, given the law of the readings.

* `Θ`, `Ω`: the hypotheses and the readings
* `[MeasurableSpace Ω]`: which sets of readings have a probability
* `𝓛`: the family of the laws
* `p`: the first belief
* `hp`: the hypothesis that no weight is negative
* `θ₀`: the hypothesis from which the readings come
* `h`: the hypothesis that the belief holds its law possible

The result is that for almost all sequences the weight of each hypothesis tends to the one under
`𝓛.limit p θ₀`. -/
theorem tendsto_after (hp : p.NonNeg) {θ₀ : Θ} (h : 𝓛.Possible p θ₀) :
    ∀ᵐ ω ∂𝓛.seqLaw θ₀, ∀ θ,
      Tendsto (fun n => 𝓛.after p ω n θ) atTop (𝓝 (𝓛.limit p θ₀ θ)) := by
  classical
  -- each ratio of likelihoods tends to 1 or to 0
  have h1 : ∀ θ ∈ p.toFinsupp.support, ∀ᵐ ω ∂𝓛.seqLaw θ₀, Tendsto
      (fun n => ∏ i ∈ Finset.range n, 𝓛.dens θ (ω i) / 𝓛.dens θ₀ (ω i)) atTop
        (𝓝 (cellLik 𝓛.law θ (𝓛.law θ₀))) := by
    intro θ _
    by_cases hl : 𝓛.law θ = 𝓛.law θ₀
    · filter_upwards [𝓛.ae_forall (𝓛.ae_dens_eq hl), 𝓛.ae_forall (𝓛.ae_dens_pos θ₀)] with ω h2 h3
      have h4 : ∀ n, ∏ i ∈ Finset.range n, 𝓛.dens θ (ω i) / 𝓛.dens θ₀ (ω i) = 1 := fun n =>
        Finset.prod_eq_one fun i _ => by rw [h2 i, div_self (h3 i).ne']
      simp only [h4, cellLik, ite_eq_left hl]
      exact tendsto_const_nhds
    · simp only [cellLik, ite_eq_right hl]
      exact 𝓛.tendsto_ratio_zero hl
  filter_upwards [(Filter.eventually_all_finset _).2 h1, 𝓛.ae_forall (𝓛.ae_dens_pos θ₀)]
    with ω h2 h3 θ
  have h4 : ∀ n, 𝓛.after p ω n θ = (∑ θ' ∈ p.toFinsupp.support, p.toFinsupp θ'
        * ∏ i ∈ Finset.range n, 𝓛.dens θ' (ω i) / 𝓛.dens θ₀ (ω i))⁻¹
      * (p.toFinsupp θ * ∏ i ∈ Finset.range n, 𝓛.dens θ (ω i) / 𝓛.dens θ₀ (ω i)) := by
    intro n
    refine postGiven_apply_of_factor p 𝓛.firstLik (n, ω)
      (W := ∏ i ∈ Finset.range n, 𝓛.dens θ₀ (ω i))
      (Λ := fun θ => ∏ i ∈ Finset.range n, 𝓛.dens θ (ω i) / 𝓛.dens θ₀ (ω i))
      (Finset.prod_ne_zero_iff.2 fun i _ => (h3 i).ne') (fun θ' => ?_) θ
    rw [firstLik, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => (mul_div_cancel₀ _ (h3 i).ne').symm
  simp only [h4]
  rw [limit, postGiven_apply]
  refine Tendsto.mul (Tendsto.inv₀ (tendsto_finsetSum _ fun θ' hθ' =>
    tendsto_const_nhds.mul (h2 θ' hθ')) (h.sum_pos hp).ne') ?_
  by_cases hθ : p.toFinsupp θ = 0
  · simp only [hθ, zero_mul]
    exact tendsto_const_nhds
  · exact tendsto_const_nhds.mul (h2 θ (Finsupp.mem_support_iff.2 hθ))

/-- **Two beliefs that both hold the law of the readings possible merge almost surely exactly if
their limits agree.**

* `Θ`, `Ω`: the hypotheses and the readings
* `[MeasurableSpace Ω]`: which sets of readings have a probability
* `𝓛`: the family of the laws
* `p`, `q`: the two first beliefs
* `hp`, `hq`: the hypotheses that no weight is negative
* `θ₀`: the hypothesis from which the readings come
* `h`, `h'`: the hypotheses that both beliefs hold its law possible

The result is the equivalence. -/
theorem merge_iff_limit_eq (hp : p.NonNeg) (hq : q.NonNeg) {θ₀ : Θ} (h : 𝓛.Possible p θ₀)
    (h' : 𝓛.Possible q θ₀) :
    (∀ᵐ ω ∂𝓛.seqLaw θ₀, 𝓛.Merge p q ω) ↔ 𝓛.limit p θ₀ = 𝓛.limit q θ₀ := by
  constructor
  · intro hm
    obtain ⟨ω, h1, h2, h3⟩ := (hm.and ((tendsto_after hp h).and (tendsto_after hq h'))).exists
    ext θ
    exact sub_eq_zero.1 (tendsto_nhds_unique ((h2 θ).sub (h3 θ)) (h1 θ))
  · intro he
    filter_upwards [tendsto_after hp h, tendsto_after hq h'] with ω h2 h3 θ
    have h4 := (h2 θ).sub (h3 θ)
    rwa [he, sub_self] at h4

end ReadingLaws
end SafeAgents.Mind
