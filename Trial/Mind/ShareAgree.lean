import Trial.Mind.BeliefOcc

/-!
# Two AI players that share all data: when their posteriors agree (trial, task 5.5)

Two AI players hold priors `p` and `q` on a list of hypotheses ϑ and use one likelihood
`lik ϑ r` of the shared record `r`.  Sharing is verifiable and complete here: both condition on
the same record.  No cost and no truthfulness of messages is assumed (question C20 stays open).

"The same posterior after every record of positive probability iff the priors are proportional on
each set of hypotheses that some record leaves possible" has two exact readings, both proved over
every ordered field, and a mixed one that is false:

* `agree_iff_propOn`: the record has positive probability under *both* priors; proportional means
  `p ϑ · q ϑ' = p ϑ' · q ϑ` on the set (no division);
* `agree_iff_scaledOn`: positive probability under *at least one* of the priors; proportional
  means `p = c · q` on the set with `c ≠ 0`;
* `AgreeScaledClaim` (refuted by `not_AgreeScaledClaim`): both priors on the left, `c ≠ 0` on the
  right.  Two priors with no common hypothesis never meet a record that both hold possible.

Corollaries: a common prior is enough (`agree_of_common`); if some record leaves every hypothesis
possible, agreement after every record forces equal priors (`eq_of_agree_of_full`); for records
that show the cell of a partition the condition is read cell by cell (`agree_iff_cells`).  Over ℚ:
two priors, one partition and different posteriors after everything is shared
(`ShareAgreeEx.disagree`); different priors with equal posteriors (`ShareAgreeEx.agree_cells`).

Contrast: the agreement theorem of Aumann (1976), formalised in the GameTheory library (not
imported), assumes a common prior and concludes equal posteriors from common knowledge of them;
here the data are shared and the priors are free.
-/

namespace SafeAgents
namespace Mind

variable {K Θ R : Type}

/-! ### The belief after a record -/

/-- **the joint weights of hypothesis and record**: `ϑ ↦ p ϑ · lik ϑ r`.

* `K`, `Θ`, `R`: the scalars, the hypotheses ϑ and the records
* `[Mul K]`: the product of prior and likelihood
* `p`: the prior, a weighted list of hypotheses
* `lik`: the likelihood `lik ϑ r` of the record `r` under ϑ
* `r`: the record

The result is a weighted list; its mass is the probability of `r` under the prior `p`. -/
def jointGiven [Mul K] (p : FinDist K Θ) (lik : Θ → R → K) (r : R) : FinDist K Θ :=
  p.reweight fun θ => lik θ r

/-- **the posterior of ϑ after the record**: the joint weights divided by their mass; the zero
measure if the record has probability zero (`normalise`).

* `K`, `Θ`, `R`: the scalars, the hypotheses and the records
* `[DivisionRing K]`: the inverse of the mass
* `p`: the prior
* `lik`: the likelihood of each record under each hypothesis
* `r`: the record

The result is a weighted list of hypotheses. -/
def postGiven [DivisionRing K] (p : FinDist K Θ) (lik : Θ → R → K) (r : R) : FinDist K Θ :=
  normalise (jointGiven p lik r)

/-- **the hypotheses that the record leaves possible**: those under which it has non-zero
likelihood; the priors are not read.

* `K`, `Θ`, `R`: the scalars, the hypotheses and the records
* `[Zero K]`: the 0 of the likelihoods
* `lik`: the likelihood of each record under each hypothesis
* `r`: the record

The result is a set of hypotheses. -/
def leftBy [Zero K] (lik : Θ → R → K) (r : R) : Set Θ := {θ | lik θ r ≠ 0}

/-- **proportional on a set, without division**: `p ϑ · q ϑ' = p ϑ' · q ϑ` for all ϑ, ϑ' in `A`.
It holds also where `p` or `q` vanishes on `A`.

* `K`, `Θ`: the scalars and the hypotheses
* `[Mul K]`: the products
* `p`, `q`: two weight functions, the priors of the two AI players
* `A`: the set of hypotheses

The result is a proposition. -/
def PropOn [Mul K] (p q : Θ → K) (A : Set Θ) : Prop :=
  ∀ θ ∈ A, ∀ θ' ∈ A, p θ * q θ' = p θ' * q θ

/-- **proportional on a set with a non-zero factor**: `p ϑ = c · q ϑ` on `A` for one `c ≠ 0`.

* `K`, `Θ`: the scalars and the hypotheses
* `[Mul K]`, `[Zero K]`: the product and the 0
* `p`, `q`: two weight functions, the priors of the two AI players
* `A`: the set of hypotheses

The result is a proposition; over a commutative ring it implies `PropOn p q A`
(`ScaledOn.propOn`). -/
def ScaledOn [Mul K] [Zero K] (p q : Θ → K) (A : Set Θ) : Prop :=
  ∃ c : K, c ≠ 0 ∧ ∀ θ ∈ A, p θ = c * q θ

/-- a non-zero factor gives the cross-multiplied form.

* `K`, `Θ`: the scalars and the hypotheses
* `[CommSemiring K]`: commutative products
* `p`, `q`, `A`: the two weight functions and the set (implicit)
* `h`: they are proportional on `A` with a non-zero factor

The result is `PropOn p q A`. -/
theorem ScaledOn.propOn [CommSemiring K] {p q : Θ → K} {A : Set Θ} (h : ScaledOn p q A) :
    PropOn p q A := by
  obtain ⟨c, -, hc⟩ := h
  intro θ hθ θ' hθ'
  rw [hc θ hθ, hc θ' hθ']
  ring

/-! ### One record -/

/-- the weights of a reweighted list are the products.

* `K`, `Θ`: the scalars and the points
* `[Semiring K]`: sums and products
* `g`: the factor of each point
* `d`: the weighted list
* `θ`: the point

The result is `(d.reweight g).toFinsupp θ = d.toFinsupp θ * g θ`. -/
theorem reweight_toFinsupp_apply [Semiring K] (g : Θ → K) (d : FinDist K Θ) (θ : Θ) :
    (d.reweight g).toFinsupp θ = d.toFinsupp θ * g θ := by
  classical
  rw [FinDist.toFinsupp_reweight]
  show (d.toFinsupp.sum fun a w => w • Finsupp.single a (g a)) θ = _
  rw [Finsupp.sum_apply]
  simp only [Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul, mul_ite, mul_zero]
  rw [Finsupp.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [Finsupp.notMem_support_iff.1 h, zero_mul]

section OneRecord

variable [Field K] (p q : FinDist K Θ) (lik : Θ → R → K) (r : R)

/-- priors that are proportional with factor `c` on the hypotheses left by `r` have joint weights
proportional with the same factor.

* `K`, `Θ`, `R`: the scalars, the hypotheses and the records
* `[Field K]`: the arithmetic
* `p`, `q`: the two priors
* `lik`: the likelihood
* `r`: the record
* `c`: the factor (implicit)
* `h`: `p = c · q` on the hypotheses left by `r`

The result is the equation of the two measures. -/
theorem jointGiven_smul {c : K} (h : ∀ θ ∈ leftBy lik r, p.toFinsupp θ = c * q.toFinsupp θ) :
    (jointGiven p lik r).toFinsupp = c • (jointGiven q lik r).toFinsupp := by
  ext θ
  rw [Finsupp.smul_apply, jointGiven, jointGiven, reweight_toFinsupp_apply,
    reweight_toFinsupp_apply, smul_eq_mul]
  by_cases hθ : lik θ r = 0
  · simp [hθ]
  · rw [h θ hθ, mul_assoc]

/-- the same factor for the probabilities of the record.

* `K`, `Θ`, `R`, `[Field K]`, `p`, `q`, `lik`, `r`, `c`, `h`: as for `jointGiven_smul`

The result is `(jointGiven p lik r).mass = c * (jointGiven q lik r).mass`. -/
theorem jointGiven_mass_smul {c : K}
    (h : ∀ θ ∈ leftBy lik r, p.toFinsupp θ = c * q.toFinsupp θ) :
    (jointGiven p lik r).mass = c * (jointGiven q lik r).mass := by
  rw [← FinDist.mass_toFinsupp, jointGiven_smul p q lik r h, mass_smul, FinDist.mass_toFinsupp]

/-- **sufficiency, one record**: priors proportional with a non-zero factor on the hypotheses
left by `r` have the same posterior after `r`, also when `r` has probability zero under both (then
both are the zero measure).

* `K`, `Θ`, `R`, `[Field K]`: the scalars, the hypotheses, the records and the arithmetic
* `p`, `q`: the two priors
* `lik`: the likelihood that both AI players use
* `r`: the shared record
* `h`: the priors are proportional on the hypotheses left by `r`, with a non-zero factor

The result is the equation of the two posteriors. -/
theorem postGiven_eq_of_scaledOn (h : ScaledOn p.toFinsupp q.toFinsupp (leftBy lik r)) :
    (postGiven p lik r).toFinsupp = (postGiven q lik r).toFinsupp := by
  obtain ⟨c, hc, h⟩ := h
  rw [postGiven, postGiven, normalise_toFinsupp, normalise_toFinsupp,
    jointGiven_mass_smul p q lik r h, jointGiven_smul p q lik r h, smul_smul, mul_inv, mul_comm c⁻¹,
    mul_assoc, inv_mul_cancel₀ hc, mul_one]

/-- **necessity, one record**: if `r` has non-zero probability under both priors and the two
posteriors agree, then the priors are proportional on the hypotheses left by `r`, with the ratio of
the two probabilities of `r` as the factor.

* `K`, `Θ`, `R`, `[Field K]`, `p`, `q`, `lik`, `r`: as for `postGiven_eq_of_scaledOn`
* `hp`, `hq`: the record has non-zero probability under `p` and under `q`
* `h`: the posteriors agree

The result is `ScaledOn p q` on the hypotheses left by `r`. -/
theorem scaledOn_of_postGiven_eq (hp : (jointGiven p lik r).mass ≠ 0)
    (hq : (jointGiven q lik r).mass ≠ 0)
    (h : (postGiven p lik r).toFinsupp = (postGiven q lik r).toFinsupp) :
    ScaledOn p.toFinsupp q.toFinsupp (leftBy lik r) := by
  refine ⟨(jointGiven p lik r).mass * (jointGiven q lik r).mass⁻¹,
    mul_ne_zero hp (inv_ne_zero hq), fun θ hθ => ?_⟩
  have h1 := DFunLike.congr_fun h θ
  rw [postGiven, postGiven, normalise_toFinsupp, normalise_toFinsupp, Finsupp.smul_apply,
    Finsupp.smul_apply, smul_eq_mul, smul_eq_mul, jointGiven, jointGiven,
    reweight_toFinsupp_apply, reweight_toFinsupp_apply] at h1
  have hl : lik θ r ≠ 0 := hθ
  change (jointGiven p lik r).mass⁻¹ * _ = (jointGiven q lik r).mass⁻¹ * _ at h1
  rw [← mul_assoc, ← mul_assoc] at h1
  have h2 := mul_right_cancel₀ hl h1
  rw [mul_assoc, ← h2, ← mul_assoc, mul_inv_cancel₀ hp, one_mul]

/-- the cross-multiplied form gives a non-zero factor when the record has non-zero probability
under both priors.

* `K`, `Θ`, `R`, `[Field K]`, `p`, `q`, `lik`, `r`, `hp`, `hq`: as for
  `scaledOn_of_postGiven_eq`
* `h`: the priors are proportional on the hypotheses left by `r`, without division

The result is `ScaledOn p q` on the hypotheses left by `r`. -/
theorem PropOn.scaledOn (hp : (jointGiven p lik r).mass ≠ 0) (hq : (jointGiven q lik r).mass ≠ 0)
    (h : PropOn p.toFinsupp q.toFinsupp (leftBy lik r)) :
    ScaledOn p.toFinsupp q.toFinsupp (leftBy lik r) := by
  have hex : ∀ d : FinDist K Θ, (jointGiven d lik r).mass ≠ 0 →
      ∃ θ ∈ leftBy lik r, d.toFinsupp θ ≠ 0 := by
    intro d hd
    by_contra hne
    push Not at hne
    refine hd ?_
    have h0 := jointGiven_mass_smul d d lik r (c := 0) fun θ hθ => by rw [hne θ hθ, mul_zero]
    rw [h0, zero_mul]
  obtain ⟨θ₀, hθ₀, hp₀⟩ := hex p hp
  obtain ⟨θ₁, hθ₁, hq₁⟩ := hex q hq
  have hq₀ : q.toFinsupp θ₀ ≠ 0 := by
    intro h0
    have := h θ₀ hθ₀ θ₁ hθ₁
    rw [h0, mul_zero] at this
    exact mul_ne_zero hp₀ hq₁ this
  refine ⟨p.toFinsupp θ₀ / q.toFinsupp θ₀, div_ne_zero hp₀ hq₀, fun θ hθ => ?_⟩
  rw [div_mul_eq_mul_div, h θ₀ hθ₀ θ hθ, mul_div_assoc, div_self hq₀, mul_one]

end OneRecord

/-! ### Every record: the characterisation -/

section Agree

variable [Field K] [LinearOrder K] [IsStrictOrderedRing K] {p q : FinDist K Θ} {lik : Θ → R → K}

/-- with non-negative data, a record of probability zero leaves only hypotheses of prior weight
zero.

* `K`, `Θ`, `R`: the scalars, the hypotheses and the records
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: an ordered field
* `p`, `lik`: the prior and the likelihood (implicit)
* `hp`, `hl`: both are non-negative
* `r`: the record (implicit)
* `h0`: it has probability zero under `p`
* `θ`: a hypothesis (implicit)
* `hθ`: the record leaves it possible

The result is `p.toFinsupp θ = 0`. -/
theorem prior_zero_of_mass_zero (hp : p.NonNeg) (hl : ∀ θ r, 0 ≤ lik θ r) {r : R}
    (h0 : (jointGiven p lik r).mass = 0) {θ : Θ} (hθ : θ ∈ leftBy lik r) : p.toFinsupp θ = 0 := by
  have hnn : (jointGiven p lik r).NonNeg := by
    intro e he
    obtain ⟨e', he', rfl⟩ := List.mem_map.1 he
    exact mul_nonneg (hp e' he') (hl _ _)
  have h1 := DFunLike.congr_fun (toFinsupp_eq_zero_of_mass_zero hnn h0) θ
  rw [jointGiven, reweight_toFinsupp_apply] at h1
  exact (mul_eq_zero.1 h1).resolve_right hθ

/-- **agreement, characterised (first reading)**: two AI players with one likelihood hold the
same posterior after every shared record of positive probability under *both* priors iff the priors
are proportional, without division, on each set of hypotheses that some record leaves possible.

* `K`, `Θ`, `R`: the scalars, the hypotheses and the records
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: an ordered field
* `p`, `q`: the priors of the two AI players (implicit)
* `lik`: the likelihood that both use (implicit)
* `hp`, `hq`: the priors are non-negative
* `hl`: the likelihood is non-negative

The result is the equivalence. -/
theorem agree_iff_propOn (hp : p.NonNeg) (hq : q.NonNeg) (hl : ∀ θ r, 0 ≤ lik θ r) :
    (∀ r, (jointGiven p lik r).mass ≠ 0 → (jointGiven q lik r).mass ≠ 0 →
      (postGiven p lik r).toFinsupp = (postGiven q lik r).toFinsupp)
    ↔ ∀ r, PropOn p.toFinsupp q.toFinsupp (leftBy lik r) := by
  constructor
  · intro h r
    by_cases h1 : (jointGiven p lik r).mass = 0
    · intro θ hθ θ' hθ'
      rw [prior_zero_of_mass_zero hp hl h1 hθ, prior_zero_of_mass_zero hp hl h1 hθ', zero_mul,
        zero_mul]
    · by_cases h2 : (jointGiven q lik r).mass = 0
      · intro θ hθ θ' hθ'
        rw [prior_zero_of_mass_zero hq hl h2 hθ, prior_zero_of_mass_zero hq hl h2 hθ', mul_zero,
          mul_zero]
      · exact (scaledOn_of_postGiven_eq p q lik r h1 h2 (h r h1 h2)).propOn
  · intro h r h1 h2
    exact postGiven_eq_of_scaledOn p q lik r (PropOn.scaledOn p q lik r h1 h2 (h r))

/-- **agreement, characterised (second reading)**: two AI players with one likelihood hold the
same posterior after every shared record of positive probability under *at least one* of the priors
iff the priors are proportional with a non-zero factor on each set of hypotheses that some record
leaves possible.  Where only one player holds the record possible, the other's normalised belief is
the zero measure, so the two do not agree there.

* `K`, `Θ`, `R`, `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: as for
  `agree_iff_propOn`
* `p`, `q`, `lik`: the two priors and the common likelihood (implicit)
* `hp`, `hq`, `hl`: they are non-negative

The result is the equivalence. -/
theorem agree_iff_scaledOn (hp : p.NonNeg) (hq : q.NonNeg) (hl : ∀ θ r, 0 ≤ lik θ r) :
    (∀ r, (jointGiven p lik r).mass ≠ 0 ∨ (jointGiven q lik r).mass ≠ 0 →
      (postGiven p lik r).toFinsupp = (postGiven q lik r).toFinsupp)
    ↔ ∀ r, ScaledOn p.toFinsupp q.toFinsupp (leftBy lik r) := by
  have hz : ∀ (d d' : FinDist K Θ) (r : R), (jointGiven d lik r).mass ≠ 0 →
      (jointGiven d' lik r).mass = 0 →
      (postGiven d lik r).toFinsupp ≠ (postGiven d' lik r).toFinsupp := by
    intro d d' r h1 h2 he
    have := congrArg Meas.mass he
    rw [FinDist.mass_toFinsupp, FinDist.mass_toFinsupp, postGiven, postGiven, normalise_mass,
      normalise_mass, h2, zero_mul, mul_inv_cancel₀ h1] at this
    exact one_ne_zero this
  constructor
  · intro h r
    by_cases h1 : (jointGiven p lik r).mass = 0 <;> by_cases h2 : (jointGiven q lik r).mass = 0
    · exact ⟨1, one_ne_zero, fun θ hθ => by
        rw [prior_zero_of_mass_zero hp hl h1 hθ, prior_zero_of_mass_zero hq hl h2 hθ, mul_zero]⟩
    · exact absurd (h r (Or.inr h2)).symm (hz q p r h2 h1)
    · exact absurd (h r (Or.inl h1)) (hz p q r h1 h2)
    · exact scaledOn_of_postGiven_eq p q lik r h1 h2 (h r (Or.inl h1))
  · intro h r _
    exact postGiven_eq_of_scaledOn p q lik r (h r)

/-! ### Corollaries -/

/-- **a common prior is enough**: with one prior and one likelihood the posteriors agree after
every shared record.

* `K`, `Θ`, `R`, `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: as for
  `agree_iff_propOn`
* `p`, `q`, `lik`: the two priors and the common likelihood (implicit)
* `h`: the two priors are one measure
* `r`: the shared record

The result is the equation of the two posteriors. -/
theorem agree_of_common (h : p.toFinsupp = q.toFinsupp) (r : R) :
    (postGiven p lik r).toFinsupp = (postGiven q lik r).toFinsupp :=
  postGiven_eq_of_scaledOn p q lik r ⟨1, one_ne_zero, fun θ _ => by rw [h, one_mul]⟩

omit [IsStrictOrderedRing K] in
/-- **a record that settles nothing forces equal priors**: if some record leaves every hypothesis
possible and two probability priors give the same posterior after it, with positive probability
under both, then the priors are equal.

* `K`, `Θ`, `R`: the scalars, the hypotheses and the records
* `[Field K]`, `[LinearOrder K]`: the arithmetic, and the order that `IsProb` reads
* `p`, `q`, `lik`: the two priors and the common likelihood (implicit)
* `hp`, `hq`: the priors are probabilities
* `r`: the record (implicit)
* `hr`: it leaves every hypothesis possible
* `h1`, `h2`: it has non-zero probability under `p` and under `q`
* `h`: the posteriors after it agree

The result is `p.toFinsupp = q.toFinsupp`. -/
theorem eq_of_agree_of_full (hp : p.IsProb) (hq : q.IsProb) {r : R} (hr : ∀ θ, lik θ r ≠ 0)
    (h1 : (jointGiven p lik r).mass ≠ 0) (h2 : (jointGiven q lik r).mass ≠ 0)
    (h : (postGiven p lik r).toFinsupp = (postGiven q lik r).toFinsupp) :
    p.toFinsupp = q.toFinsupp := by
  obtain ⟨c, -, hc⟩ := scaledOn_of_postGiven_eq p q lik r h1 h2 h
  have hs : p.toFinsupp = c • q.toFinsupp := by
    ext θ
    rw [hc θ (hr θ), Finsupp.smul_apply, smul_eq_mul]
  have hm := congrArg Meas.mass hs
  rw [mass_smul, FinDist.mass_toFinsupp, FinDist.mass_toFinsupp, hp.2, hq.2, mul_one] at hm
  rw [hs, ← hm, one_smul]

/-- the likelihood of a record that shows the cell of ϑ in a partition: 1 for the cell of ϑ, 0
for the others.

* `K`, `Θ`, `R`: the scalars, the hypotheses and the cells
* `[Zero K]`, `[One K]`: the values 0 and 1
* `[DecidableEq R]`: the test of the cell
* `cell`: the cell of each hypothesis
* `θ`: the hypothesis
* `r`: the cell shown

The result is `1` if `cell θ = r`, else `0`. -/
def cellLik [Zero K] [One K] [DecidableEq R] (cell : Θ → R) (θ : Θ) (r : R) : K :=
  if cell θ = r then 1 else 0

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- a record that shows the cell leaves the hypotheses of the cell.

* `K`, `Θ`, `R`, `[Field K]`: the scalars, the hypotheses, the cells and the arithmetic
* `[DecidableEq R]`: the test of the cell
* `cell`: the cell of each hypothesis
* `r`: the cell shown

The result is `leftBy (cellLik cell) r = {θ | cell θ = r}`. -/
theorem leftBy_cellLik [DecidableEq R] (cell : Θ → R) (r : R) :
    leftBy (cellLik (K := K) cell) r = {θ | cell θ = r} := by
  ext θ
  simp [leftBy, cellLik]

/-- **agreement for one information partition**: when the shared record shows the cell of ϑ, the
two AI players agree after every record of positive probability under both priors iff the priors are
proportional on each cell.

* `K`, `Θ`, `R`, `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: as for
  `agree_iff_propOn`; `R` is the type of the cells
* `p`, `q`: the two priors (implicit)
* `[DecidableEq R]`: the test of the cell
* `cell`: the cell of each hypothesis, the information partition after sharing
* `hp`, `hq`: the priors are non-negative

The result is the equivalence. -/
theorem agree_iff_cells [DecidableEq R] (cell : Θ → R) (hp : p.NonNeg) (hq : q.NonNeg) :
    (∀ r, (jointGiven p (cellLik cell) r).mass ≠ 0 → (jointGiven q (cellLik cell) r).mass ≠ 0 →
      (postGiven p (cellLik cell) r).toFinsupp = (postGiven q (cellLik cell) r).toFinsupp)
    ↔ ∀ r, PropOn p.toFinsupp q.toFinsupp {θ | cell θ = r} := by
  have h := agree_iff_propOn (R := R) (lik := cellLik (K := K) cell) hp hq fun θ r => by
    unfold cellLik
    split_ifs <;> simp
  simpa only [leftBy_cellLik] using h

end Agree

/-! ### The mixed reading is false -/

/-- **claim (false)**: agreement after every record of positive probability under both priors
gives priors that are proportional with a non-zero factor on each set of hypotheses that some
record leaves possible.  Refuted by `not_AgreeScaledClaim`; the two repairs are
`agree_iff_propOn` and `agree_iff_scaledOn`.

The claim has no arguments: it quantifies over the hypotheses `Θ`, the records `R`, the
probability priors `p`, `q` over ℚ and the non-negative likelihoods `lik`. -/
def AgreeScaledClaim : Prop :=
  ∀ (Θ R : Type) (p q : FinDist ℚ Θ) (lik : Θ → R → ℚ), p.IsProb → q.IsProb →
    (∀ θ r, 0 ≤ lik θ r) →
    (∀ r, (jointGiven p lik r).mass ≠ 0 → (jointGiven q lik r).mass ≠ 0 →
      (postGiven p lik r).toFinsupp = (postGiven q lik r).toFinsupp) →
    ∀ r, ScaledOn p.toFinsupp q.toFinsupp (leftBy lik r)

/-- the claim is false: one AI player is sure of `true`, the other of `false`, and the record
shows ϑ; no record has positive probability under both priors.

The result is `¬ AgreeScaledClaim`. -/
theorem not_AgreeScaledClaim : ¬ AgreeScaledClaim := by
  intro h
  obtain ⟨c, hc, h1⟩ := h Bool Bool (FinDist.pure true) (FinDist.pure false) (cellLik id)
    (FinDist.isProb_pure _) (FinDist.isProb_pure _)
    (fun θ r => by unfold cellLik; split_ifs <;> simp)
    (fun r h1 h2 => by
      cases r
      · exact absurd (by decide +kernel) h1
      · exact absurd (by decide +kernel) h2) true
  have h2 := h1 true (by simp [leftBy, cellLik])
  rw [FinDist.toFinsupp_apply, FinDist.toFinsupp_apply] at h2
  have h3 : (FinDist.pure true : FinDist ℚ Bool).weight true = 1 := by decide +kernel
  have h4 : (FinDist.pure false : FinDist ℚ Bool).weight true = 0 := by decide +kernel
  rw [h3, h4, mul_zero] at h2
  exact one_ne_zero h2

/-! ### Exact examples over ℚ -/

namespace ShareAgreeEx

/-- the prior of the first AI player on two hypotheses: 1/2 each. The result is a list. -/
def prior₁ : FinDist ℚ Bool := ⟨[(false, 1 / 2), (true, 1 / 2)]⟩

/-- the prior of the second AI player: 1/4 for `false`, 3/4 for `true`. The result is a list. -/
def prior₂ : FinDist ℚ Bool := ⟨[(false, 1 / 4), (true, 3 / 4)]⟩

/-- the likelihood of the two readings, one per AI player, independent given ϑ: each shows `true`
with probability 1/4 under `false` and 3/4 under `true`.

* `θ`: the hypothesis
* `r`: the pair of the two readings, the record after everything is shared

The result is the product of the two probabilities. -/
def lik (θ : Bool) (r : Bool × Bool) : ℚ :=
  (if r.1 = θ then 3 / 4 else 1 / 4) * (if r.2 = θ then 3 / 4 else 1 / 4)

/-- **two priors, one information partition, different posteriors after sharing everything**:
after the shared record (`true`, `true`) the first AI player gives ϑ = `true` the weight 9/10, the
second 27/28.

The result is the conjunction of the two values. -/
theorem disagree : (postGiven prior₁ lik (true, true)).weight true = 9 / 10
    ∧ (postGiven prior₂ lik (true, true)).weight true = 27 / 28 := by decide +kernel

/-- the uniform prior on four hypotheses. The result is a list. -/
def flat : FinDist ℚ (Bool × Bool) :=
  ⟨[((false, false), 1 / 4), ((false, true), 1 / 4), ((true, false), 1 / 4), ((true, true), 1 / 4)]⟩

/-- a second prior on the four hypotheses, with the weights 1/8 on the first cell and 3/8 on the
second. The result is a list. -/
def tilted : FinDist ℚ (Bool × Bool) :=
  ⟨[((false, false), 1 / 8), ((false, true), 1 / 8), ((true, false), 3 / 8), ((true, true), 3 / 8)]⟩

/-- **a common prior is not necessary**: `flat` and `tilted` differ, and after every record that
shows the first component of ϑ the two posteriors have the same weights.

The result is the conjunction of the two statements. -/
theorem agree_cells : flat.weight (true, true) ≠ tilted.weight (true, true) ∧
    ∀ r θ, (postGiven flat (cellLik Prod.fst) r).weight θ
      = (postGiven tilted (cellLik Prod.fst) r).weight θ := by decide +kernel

end ShareAgreeEx

end Mind
end SafeAgents
