import SafeAgents.Mind.InferenceReal

/-!
# The expected free energy with the real logarithm, 2: the reading by information
(plan task 9.1)

For the cost of one step (`efeCostAt`, `SafeAgents/Mind/Inference.lean`), with the real logarithm:

`cost = − E ln p̃(o) − I`, where `I = infoWith Real.log d κ` is the entropy of the predicted reading
minus the expected entropy of the reading given the state.

* For every function in the place of the logarithm: `efeCostAt_eq_info` (the equation above),
  `expect_riskWith` (the mean risk of the laws given the state is the risk of the mean law plus `I`)
  and `infoWith_eq_expect_risk` (`I` is the mean risk of the law given the state against the
  predicted law).
* `infoWith_nonneg`: `I ≥ 0` (Gibbs).
* `infoWith_eq_zero_iff`, `infoWith_eq_zero_iff_indep`: `I = 0` exactly if the reading is
  independent of the state under the predicted joint law.
* `infoWith_eq_expect_post`: `I` is the expected change of the belief by the reading, measured by
  the divergence of the posterior from the belief.
* `infoWith_le_ent`: `I` is at most the entropy of the predicted reading.
-/

namespace SafeAgents
namespace Mind

variable {S : GameSig} {X K D Ω : Type}

/-! ### For any function in the place of the logarithm -/

/-- **the expected information** of a reading about the state: the entropy of the predicted reading
minus the expected entropy of the reading given the state (the mutual information of the state and
the reading for `lg = Real.log`; the term that `efeCost_split` subtracts).

* `K`: the scalars (implicit)
* `[Ring K]`: `K` is a ring
* `X`: the states
* `Ω`: the readings
* `K`, with `[Ring K]`: the scalars
* `lg`: the logarithm
* `d`: the belief on the states
* `κ`: the law of the reading given the state

The result is a scalar. -/
noncomputable def infoWith [Ring K] (lg : K → K) (d : FinDist K X) (κ : X → FinDist K Ω) : K :=
  entWith lg (d.bind κ).toFinsupp - d.expect fun y => entWith lg (κ y).toFinsupp

/-- **the cost of one step, read by information**: minus the expected logarithm of the preference
weight of the reading, minus the expected information of the reading about the pre-event state
(plan Section 5.11, "Cautions").  For every function in the place of the logarithm.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of
  the form
* `Ω`: the readings
* `[Ring K]`: differences of weights
* `G`: the form
* `see`: the sensor
* `lg`: the logarithm
* `pref`: the preference weights
* `e`: the event type
* `d`: the belief on the pre-event states
* `a`: the action

The result is `efeCostAt G see lg pref e d a = -(∑ q · lg p̃) - infoWith lg d Ω(·∣·, a)`, with `q`
the predicted law of the reading. -/
theorem efeCostAt_eq_info [Ring K] (G : EventGameForm S X K D) (see : Sensor S X Ω) (lg : K → K)
    (pref : Ω → K) (e : S.E) (d : FinDist K X) (a : S.A) :
    efeCostAt G see lg pref e d a
      = -((d.bind fun y => ownObs G see e y a).toFinsupp.sum fun ω w => w * lg (pref ω))
        - infoWith lg d fun y => ownObs G see e y a :=
  efeCost_split G see lg pref e d a

variable [CommRing K]

/-- risk, entropy and the expected logarithm of the preference weight add up to 0.

* `K`: the scalars (implicit)
* `[CommRing K]`: `K` is a commutative ring
* `Ω`: the readings
* `K`, with `[CommRing K]`: the scalars
* `lg`: the logarithm
* `pref`: the preference weights
* `q`: the law of the reading

The result is `riskWith lg pref q + (entWith lg q + Meas.expect q fun o => lg (pref o)) = 0`. -/
theorem riskWith_add_entWith (lg : K → K) (pref : Ω → K) (q : Meas K Ω) :
    riskWith lg pref q + (entWith lg q + Meas.expect q fun o => lg (pref o)) = 0 := by
  have h : (q.sum fun o w => w * (lg w - lg (pref o)))
      = (q.sum fun _ w => w * lg w) - q.sum fun o w => w * lg (pref o) := by
    simp only [mul_sub]
    exact Finsupp.sum_sub
  unfold riskWith entWith Meas.expect
  simp only [smul_eq_mul]
  rw [h]
  ring

/-- **the mean of the risks is the risk of the mean plus the expected information**, for every
function in the place of the logarithm (the exact form of Jensen's inequality for the risk).

* `K`: the scalars (implicit)
* `[CommRing K]`: `K` is a commutative ring
* `X`: the states (or any index of the laws)
* `Ω`: the readings
* `K`, with `[CommRing K]`: the scalars
* `lg`: the logarithm
* `pref`: the preference weights
* `d`: the law of the state
* `κ`: the law of the reading given the state

The result is `d.expect (risk of κ y) = risk of d.bind κ + infoWith lg d κ`. -/
theorem expect_riskWith (lg : K → K) (pref : Ω → K) (d : FinDist K X) (κ : X → FinDist K Ω) :
    (d.expect fun y => riskWith lg pref (κ y).toFinsupp)
      = riskWith lg pref (d.bind κ).toFinsupp + infoWith lg d κ := by
  have h1 : (d.expect fun y => riskWith lg pref (κ y).toFinsupp)
      + ((d.expect fun y => entWith lg (κ y).toFinsupp)
        + d.expect fun y => Meas.expect (κ y).toFinsupp fun o => lg (pref o)) = 0 := by
    rw [← FinDist.expect_add_fun, ← FinDist.expect_add_fun]
    simp only [riskWith_add_entWith]
    simp [FinDist.expect]
  have h2 := riskWith_add_entWith lg pref (d.bind κ).toFinsupp
  have h3 : (Meas.expect (d.bind κ).toFinsupp fun o => lg (pref o))
      = d.expect fun y => Meas.expect (κ y).toFinsupp fun o => lg (pref o) := by
    rw [FinDist.expect_toFinsupp, FinDist.expect_bind]
    simp only [FinDist.expect_toFinsupp]
  rw [h3] at h2
  unfold infoWith
  linear_combination h1 - h2

/-- **the expected information is the mean risk of the law given the state against the predicted
law**, for every function in the place of the logarithm.

* `K`: the scalars (implicit)
* `[CommRing K]`: `K` is a commutative ring
* `X`: the states
* `Ω`: the readings
* `K`, with `[CommRing K]`: the scalars
* `lg`: the logarithm
* `d`: the belief on the states
* `κ`: the law of the reading given the state

The result is `infoWith lg d κ = d.expect fun y => riskWith lg q (κ y).toFinsupp`, with `q` the
weights of `d.bind κ`. -/
theorem infoWith_eq_expect_risk (lg : K → K) (d : FinDist K X) (κ : X → FinDist K Ω) :
    infoWith lg d κ
      = d.expect fun y => riskWith lg (⇑(d.bind κ).toFinsupp) (κ y).toFinsupp := by
  have h0 : riskWith lg (⇑(d.bind κ).toFinsupp) (d.bind κ).toFinsupp = 0 :=
    Finset.sum_eq_zero fun o _ => by simp only [sub_self, mul_zero]
  rw [expect_riskWith, h0, zero_add]

/-! ### With the real logarithm -/

/-- the predicted law dominates the law given a state that the belief charges.

* `hd`, `hκ`, `hy`: `d.IsProb`; `∀ (y : X), d.Charges y → (κ y).IsProb`; `y ∈ d.toFinsupp.support`
* `X`: the states
* `Ω`: the readings
* `d`: the belief, with `hd`: it is a probability
* `κ`: the law of the reading given the state, with `hκ`: a probability at the charged states
* `y`: a state, with `hy`: its weight under `d` is not 0

The result: the predicted law is a probability, the law given `y` is one, the predicted law is
positive on the support of the law given `y`, and its sum over this support is at most 1. -/
theorem mix_facts (d : FinDist ℝ X) (hd : d.IsProb) (κ : X → FinDist ℝ Ω)
    (hκ : ∀ y, d.Charges y → (κ y).IsProb) (y : X) (hy : y ∈ d.toFinsupp.support) :
    Meas.IsProb (d.bind κ).toFinsupp ∧ Meas.IsProb (κ y).toFinsupp ∧
      (∀ o ∈ (κ y).toFinsupp.support, 0 < (d.bind κ).toFinsupp o) ∧
      ∑ o ∈ (κ y).toFinsupp.support, (d.bind κ).toFinsupp o ≤ 1 := by
  have hq : Meas.IsProb (d.bind κ).toFinsupp :=
    (FinDist.IsProb.bind hd fun p hp hp0 => hκ p.1 ⟨p.2, hp, hp0⟩).toFinsupp
  have hpos : ∀ o ∈ (κ y).toFinsupp.support, 0 < (d.bind κ).toFinsupp o := by
    intro o ho
    have hk := (hκ y (FinDist.charges_of_mem_support hy)).toFinsupp.1 o
    have hyo : 0 < d.toFinsupp y * (κ y).toFinsupp o :=
      mul_pos (lt_of_le_of_ne (hd.toFinsupp.1 y) (Finsupp.mem_support_iff.1 hy).symm)
        (lt_of_le_of_ne hk (Finsupp.mem_support_iff.1 ho).symm)
    rw [FinDist.toFinsupp_bind, Meas.bind_apply]
    refine lt_of_lt_of_le hyo (Finset.single_le_sum
      (f := fun z => d.toFinsupp z * (κ z).toFinsupp o) (fun z hz => mul_nonneg (hd.toFinsupp.1 z)
        ((hκ z (FinDist.charges_of_mem_support hz)).toFinsupp.1 o)) hy)
  refine ⟨hq, (hκ y (FinDist.charges_of_mem_support hy)).toFinsupp, hpos, ?_⟩
  rw [← hq.2]
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (fun o ho => Finsupp.mem_support_iff.2 (hpos o ho).ne') fun o _ _ => hq.1 o

/-- **the expected information is not negative.**

* `hd`, `hκ`: `d.IsProb`; `∀ (y : X), d.Charges y → (κ y).IsProb`
* `X`: the states
* `Ω`: the readings
* `d`: the belief, with `hd`: it is a probability
* `κ`: the law of the reading given the state, with `hκ`: a probability at the charged states

The result is `0 ≤ infoWith Real.log d κ`. -/
theorem infoWith_nonneg (d : FinDist ℝ X) (hd : d.IsProb) (κ : X → FinDist ℝ Ω)
    (hκ : ∀ y, d.Charges y → (κ y).IsProb) : 0 ≤ infoWith Real.log d κ := by
  rw [infoWith_eq_expect_risk, ← FinDist.expect_toFinsupp]
  refine Finset.sum_nonneg fun y hy => mul_nonneg (hd.toFinsupp.1 y) ?_
  obtain ⟨-, h1, h2, h3⟩ := mix_facts d hd κ hκ y hy
  exact riskWith_nonneg _ _ h1 h2 h3

/-- **the expected information is 0 exactly if the law of the reading does not depend on the
state**, at the states of weight other than 0.

* `hd`, `hκ`: `d.IsProb`; `∀ (y : X), d.Charges y → (κ y).IsProb`
* `X`: the states
* `Ω`: the readings
* `d`: the belief, with `hd`: it is a probability
* `κ`: the law of the reading given the state, with `hκ`: a probability at the charged states

The result is `infoWith Real.log d κ = 0 ↔ ∀ y, d.toFinsupp y ≠ 0 → κ y = d.bind κ` (as
measures). -/
theorem infoWith_eq_zero_iff (d : FinDist ℝ X) (hd : d.IsProb) (κ : X → FinDist ℝ Ω)
    (hκ : ∀ y, d.Charges y → (κ y).IsProb) :
    infoWith Real.log d κ = 0
      ↔ ∀ y, d.toFinsupp y ≠ 0 → (κ y).toFinsupp = (d.bind κ).toFinsupp := by
  classical
  rw [infoWith_eq_expect_risk, ← FinDist.expect_toFinsupp]
  have hnn : ∀ y ∈ d.toFinsupp.support, 0 ≤ d.toFinsupp y *
      riskWith Real.log (⇑(d.bind κ).toFinsupp) (κ y).toFinsupp := fun y hy =>
    mul_nonneg (hd.toFinsupp.1 y) (by
      obtain ⟨-, h1, h2, h3⟩ := mix_facts d hd κ hκ y hy
      exact riskWith_nonneg _ _ h1 h2 h3)
  refine (Finset.sum_eq_zero_iff_of_nonneg hnn).trans ⟨fun h y hy => ?_, fun h y hy => ?_⟩
  · have hy' := Finsupp.mem_support_iff.2 hy
    obtain ⟨hq, h1, h2, h3⟩ := mix_facts d hd κ hκ y hy'
    have he := (riskWith_eq_zero_iff _ _ h1 h2 h3).1 ((mul_eq_zero.1 (h y hy')).resolve_left hy)
    ext o
    by_cases ho : o ∈ (κ y).toFinsupp.support
    · exact he o ho
    · rw [Finsupp.notMem_support_iff.1 ho]
      by_contra hne
      have hlt : 0 < (d.bind κ).toFinsupp o := lt_of_le_of_ne (hq.1 o) hne
      have hsum : ∑ o ∈ (κ y).toFinsupp.support, (d.bind κ).toFinsupp o = 1 :=
        (Finset.sum_congr rfl fun o ho => (he o ho).symm).trans h1.2
      have hle : ∑ o ∈ insert o (κ y).toFinsupp.support, (d.bind κ).toFinsupp o ≤ 1 := by
        rw [← hq.2]
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun o' ho' => ?_) fun o _ _ => hq.1 o
        rcases Finset.mem_insert.1 ho' with rfl | ho'
        · exact Finsupp.mem_support_iff.2 hlt.ne'
        · exact Finsupp.mem_support_iff.2 (h2 o' ho').ne'
      rw [Finset.sum_insert ho, hsum] at hle
      linarith
  · obtain ⟨-, h1, h2, h3⟩ := mix_facts d hd κ hκ y hy
    rw [(riskWith_eq_zero_iff _ _ h1 h2 h3).2 fun o _ => by
      rw [h y (Finsupp.mem_support_iff.1 hy)], mul_zero]

/-- **the expected information is 0 exactly if the reading is independent of the state** under the
predicted joint law `(y, o) ↦ d(y) κ(o∣y)`: the joint law is the product of its marginals.

* `hd`, `hκ`: `d.IsProb`; `∀ (y : X), d.Charges y → (κ y).IsProb`
* `X`: the states
* `Ω`: the readings
* `d`: the belief, with `hd`: it is a probability
* `κ`: the law of the reading given the state, with `hκ`: a probability at the charged states

The result is `infoWith Real.log d κ = 0 ↔ ∀ y o, d(y) κ(o∣y) = d(y) q(o)`, with `q` the predicted
law `d.bind κ`. -/
theorem infoWith_eq_zero_iff_indep (d : FinDist ℝ X) (hd : d.IsProb) (κ : X → FinDist ℝ Ω)
    (hκ : ∀ y, d.Charges y → (κ y).IsProb) :
    infoWith Real.log d κ = 0 ↔ ∀ y o, d.toFinsupp y * (κ y).toFinsupp o
      = d.toFinsupp y * (d.bind κ).toFinsupp o := by
  rw [infoWith_eq_zero_iff d hd κ hκ]
  refine ⟨fun h y o => ?_, fun h y hy => Finsupp.ext fun o => mul_left_cancel₀ hy (h y o)⟩
  by_cases hy : d.toFinsupp y = 0
  · rw [hy, zero_mul, zero_mul]
  · rw [h y hy]

/-- the entropy of a probability is not negative.

* `hq`: `q.IsProb`
* `Ω`: the readings
* `q`: the law, with `hq`: it is a probability

The result is `0 ≤ entWith Real.log q`. -/
theorem entWith_nonneg (q : Meas ℝ Ω) (hq : Meas.IsProb q) : 0 ≤ entWith Real.log q := by
  refine neg_nonneg.2 (Finset.sum_nonpos fun o ho => mul_nonpos_of_nonneg_of_nonpos (hq.1 o)
    (Real.log_nonpos (hq.1 o) ?_))
  rw [← hq.2]
  exact Finset.single_le_sum (f := fun o => q o) (fun o _ => hq.1 o) ho

/-- **the expected information is at most the entropy of the predicted reading.**

* `hd`, `hκ`: `d.IsProb`; `∀ (y : X), d.Charges y → (κ y).IsProb`
* `X`: the states
* `Ω`: the readings
* `d`: the belief, with `hd`: it is a probability
* `κ`: the law of the reading given the state, with `hκ`: a probability at the charged states

The result is `infoWith Real.log d κ ≤ entWith Real.log (d.bind κ).toFinsupp`. -/
theorem infoWith_le_ent (d : FinDist ℝ X) (hd : d.IsProb) (κ : X → FinDist ℝ Ω)
    (hκ : ∀ y, d.Charges y → (κ y).IsProb) :
    infoWith Real.log d κ ≤ entWith Real.log (d.bind κ).toFinsupp := by
  refine sub_le_self _ ?_
  rw [← FinDist.expect_toFinsupp]
  exact Finset.sum_nonneg fun y hy => mul_nonneg (hd.toFinsupp.1 y)
    (entWith_nonneg _ (hκ y (FinDist.charges_of_mem_support hy)).toFinsupp)

/-- **the belief after a reading** (Bayes): the belief on the states, each weighted by the
probability of the reading there, normalised.

* `X`: the states
* `Ω`: the readings
* `d`: the belief on the states
* `κ`: the law of the reading given the state
* `o`: the reading

The result is a weighted list of states. -/
noncomputable def postBelief (d : FinDist ℝ X) (κ : X → FinDist ℝ Ω) (o : Ω) : FinDist ℝ X :=
  normalise (d.reweight fun y => (κ y).toFinsupp o)

/-- the weights of the belief after a reading.

* `X`: the states
* `Ω`: the readings
* `d`: the belief on the states
* `κ`: the law of the reading given the state
* `o`: the reading
* `y`: a state

The result is `(postBelief d κ o)(y) = d(y) κ(o∣y) / q(o)`, with `q` the predicted law. -/
theorem postBelief_apply (d : FinDist ℝ X) (κ : X → FinDist ℝ Ω) (o : Ω) (y : X) :
    (postBelief d κ o).toFinsupp y
      = d.toFinsupp y * (κ y).toFinsupp o * ((d.bind κ).toFinsupp o)⁻¹ := by
  classical
  have hw : ∀ (g : X → ℝ) (d : FinDist ℝ X), (d.reweight g).toFinsupp y = d.toFinsupp y * g y := by
    intro g d
    rw [FinDist.toFinsupp_reweight, Meas.reweight, Meas.bind_apply]
    simp only [Finsupp.single_apply, Meas.expect, smul_eq_mul, mul_ite, mul_zero]
    rw [Finsupp.sum_ite_eq']
    split_ifs with h
    · rfl
    · rw [Finsupp.notMem_support_iff.1 h, zero_mul]
  have hm : (d.reweight fun y => (κ y).toFinsupp o).mass = (d.bind κ).toFinsupp o := by
    rw [FinDist.mass_eq_expect, FinDist.expect_reweight, FinDist.toFinsupp_bind, Meas.bind_apply,
      FinDist.expect_toFinsupp]
    simp only [smul_eq_mul, mul_one]
  rw [postBelief, normalise, hw, hw, hm]

/-- **the expected information is the expected change of the belief by the reading**: the mean, over
the predicted readings, of the divergence of the belief after the reading from the belief before.

* `hd`, `hκ`: `d.IsProb`; `∀ (y : X), d.Charges y → (κ y).IsProb`
* `X`: the states
* `Ω`: the readings
* `d`: the belief, with `hd`: it is a probability
* `κ`: the law of the reading given the state, with `hκ`: a probability at the charged states

The result is `infoWith Real.log d κ = ∑ o, q(o) KL[postBelief d κ o ‖ d]`, with `q` the predicted
law `d.bind κ`. -/
theorem infoWith_eq_expect_post (d : FinDist ℝ X) (hd : d.IsProb) (κ : X → FinDist ℝ Ω)
    (hκ : ∀ y, d.Charges y → (κ y).IsProb) :
    infoWith Real.log d κ = Meas.expect (d.bind κ).toFinsupp fun o =>
      riskWith Real.log (⇑d.toFinsupp) (postBelief d κ o).toFinsupp := by
  have hL : ∀ y ∈ d.toFinsupp.support, riskWith Real.log (⇑(d.bind κ).toFinsupp) (κ y).toFinsupp
      = ∑ o ∈ (d.bind κ).toFinsupp.support, (κ y).toFinsupp o * (Real.log ((κ y).toFinsupp o)
        - Real.log ((d.bind κ).toFinsupp o)) := fun y hy =>
    riskWith_eq_sum _ _ _ _ fun o ho =>
      Finsupp.mem_support_iff.2 ((mix_facts d hd κ hκ y hy).2.2.1 o ho).ne'
  have hR : ∀ o, riskWith Real.log (⇑d.toFinsupp) (postBelief d κ o).toFinsupp
      = ∑ y ∈ d.toFinsupp.support, (postBelief d κ o).toFinsupp y *
        (Real.log ((postBelief d κ o).toFinsupp y) - Real.log (d.toFinsupp y)) := fun o =>
    riskWith_eq_sum _ _ _ _ fun y hy => Finsupp.mem_support_iff.2 fun h0 =>
      Finsupp.mem_support_iff.1 hy (by rw [postBelief_apply, h0, zero_mul, zero_mul])
  rw [infoWith_eq_expect_risk, ← FinDist.expect_toFinsupp]
  simp only [Meas.expect, Finsupp.sum, smul_eq_mul]
  rw [Finset.sum_congr rfl fun y hy => by rw [hL y hy, Finset.mul_sum]]
  simp only [hR, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun o ho => Finset.sum_congr rfl fun y hy => ?_
  have ho' := Finsupp.mem_support_iff.1 ho
  have hy' := Finsupp.mem_support_iff.1 hy
  rw [postBelief_apply]
  by_cases hk : (κ y).toFinsupp o = 0
  · simp [hk]
  · rw [Real.log_mul (mul_ne_zero hy' hk) (inv_ne_zero ho'), Real.log_mul hy' hk, Real.log_inv]
    field_simp
    ring

end Mind
end SafeAgents
