import SafeAgents.CIRL.Belief

/-!
# Weighted lists behind the reduction of the belief value (plan task 5.3)

Technical lemmas for `SafeAgents/CIRL/BeliefMean.lean` (the proof of `beliefValue_eq_mean`); nothing
here carries a modelling choice.

* **Expectations.**  `expect_zero_fun`, `expect_smul_fun`, `expect_comm` (Fubini for two weighted
  lists), `expect_expect_eq_sum` (an iterated expectation as a sum over the points of the second
  draw: the regrouping that Bayes' rule needs), `expect_normalise`.
* **Non-negative denotations.**  `weight_nonneg`, `nonNeg_normalise`, `nonNeg_reweight`,
  `nonNeg_of_tilted`, `expect_mul_eq_zero` (a non-negative density of mean 0 kills every
  integrand).
* **The cancellation at a landing.**  `tilt_mean` (the mean tilt times the mean over the next
  normalised belief is the tilted mean), `tilt_cancel` and `tilt_cancel_own` (the tilted reward
  and factor ratios cancel against the predictive weight, the cases of mass zero included).
-/

namespace SafeAgents
namespace CIRL

variable {K α β V : Type}

/-! ### Expectations -/

/-- the expectation of the zero integrand is zero

* `K`: the scalars
* `α`: the points
* `V`: the values
* `[Semiring K]`, `[AddCommMonoid V]`, `[Module K V]`: `V` is a module over `K`
* `d`: the weighted list

The result is `E_d[0] = 0`. -/
theorem expect_zero_fun [Semiring K] [AddCommMonoid V] [Module K V] (d : FinDist K α) :
    (d.expect fun _ => (0 : V)) = 0 := by
  unfold FinDist.expect
  apply List.sum_eq_zero
  intro v hv
  obtain ⟨p, -, rfl⟩ := List.mem_map.1 hv
  exact smul_zero _

/-- a scalar factor comes out of a module-valued expectation (commutative scalars)

* `K`: the scalars
* `α`: the points
* `V`: the values
* `[CommSemiring K]`, `[AddCommMonoid V]`, `[Module K V]`: `V` is a module over `K`
* `d`: the weighted list
* `c`: the factor
* `f`: the integrand

The result is `E_d[c • f] = c • E_d[f]`. -/
theorem expect_smul_fun [CommSemiring K] [AddCommMonoid V] [Module K V] (d : FinDist K α)
    (c : K) (f : α → V) : (d.expect fun a => c • f a) = c • d.expect f := by
  unfold FinDist.expect
  rw [List.smul_sum, List.map_map]
  congr 1
  apply List.map_congr_left
  intro p _
  exact smul_comm _ _ _

/-- **Fubini for two weighted lists** (commutative scalars)

* `K`: the scalars
* `α`, `β`: the points of the two lists
* `V`: the values
* `[CommSemiring K]`, `[AddCommMonoid V]`, `[Module K V]`: `V` is a module over `K`
* `d`, `d'`: the two weighted lists
* `f`: the integrand, a function of both points

The result is `E_{a ∼ d} E_{b ∼ d'} f a b = E_{b ∼ d'} E_{a ∼ d} f a b`. -/
theorem expect_comm [CommSemiring K] [AddCommMonoid V] [Module K V] (d : FinDist K α)
    (d' : FinDist K β) (f : α → β → V) :
    (d.expect fun a => d'.expect fun b => f a b) = d'.expect fun b => d.expect fun a => f a b := by
  obtain ⟨l⟩ := d
  induction l with
  | nil =>
    show (0 : V) = _
    exact (expect_zero_fun d').symm
  | cons p l ih =>
    have h : ∀ g : α → V, (FinDist.mk (p :: l) : FinDist K α).expect g
        = p.2 • g p.1 + (FinDist.mk l : FinDist K α).expect g := fun _ => rfl
    simp only [h]
    rw [FinDist.expect_add_fun, expect_smul_fun, ih]

/-- **an iterated expectation as a sum over the points of the second draw**: with the total
weight of each point `a` under each kernel `k θ`, `E_{θ ∼ b} E_{a ∼ k θ} Ψ θ a = ∑_a E_{θ ∼ b}
[(k θ)(a) • Ψ θ a]`, the sum over any finite set that contains the supports

* `K`: the scalars
* `α`: the points of the first draw
* `β`: the points of the second draw
* `V`: the values
* `[CommSemiring K]`, `[AddCommMonoid V]`, `[Module K V]`: `V` is a module over `K`
* `[DecidableEq β]`: points are compared, for the weight of a point
* `b`: the weighted list of the first draw
* `k`: the weighted list of the second draw, for each first point
* `Ψ`: the integrand
* `T`: the finite set of second points summed over
* `hT`: `T` contains the support of the denotation of `k θ` for every `θ` in the support of the
  denotation of `b`

The result is the equation above. -/
theorem expect_expect_eq_sum [CommSemiring K] [AddCommMonoid V] [Module K V] [DecidableEq β]
    (b : FinDist K α) (k : α → FinDist K β) (Ψ : α → β → V) (T : Finset β)
    (hT : ∀ θ ∈ b.toFinsupp.support, (k θ).toFinsupp.support ⊆ T) :
    (b.expect fun θ => (k θ).expect (Ψ θ))
      = ∑ a ∈ T, b.expect fun θ => (k θ).weight a • Ψ θ a := by
  have h1 : ∀ θ ∈ b.toFinsupp.support,
      (k θ).expect (Ψ θ) = ∑ a ∈ T, (k θ).weight a • Ψ θ a := by
    intro θ hθ
    have h2 : (k θ).expect (Ψ θ)
        = ∑ a ∈ (k θ).toFinsupp.support, (k θ).toFinsupp a • Ψ θ a :=
      (FinDist.expect_toFinsupp (k θ) _).symm
    rw [h2]
    refine (Finset.sum_subset (hT θ hθ) ?_).trans (Finset.sum_congr rfl fun a _ => ?_)
    · intro a _ ha
      rw [Finsupp.notMem_support_iff.1 ha, zero_smul]
    · rw [FinDist.toFinsupp_apply]
  calc (b.expect fun θ => (k θ).expect (Ψ θ))
      = ∑ θ ∈ b.toFinsupp.support, b.toFinsupp θ • (k θ).expect (Ψ θ) :=
        (FinDist.expect_toFinsupp b _).symm
    _ = ∑ θ ∈ b.toFinsupp.support, ∑ a ∈ T, b.toFinsupp θ • ((k θ).weight a • Ψ θ a) := by
        refine Finset.sum_congr rfl fun θ hθ => ?_
        rw [h1 θ hθ, Finset.smul_sum]
    _ = ∑ a ∈ T, ∑ θ ∈ b.toFinsupp.support, b.toFinsupp θ • ((k θ).weight a • Ψ θ a) :=
        Finset.sum_comm
    _ = ∑ a ∈ T, b.expect fun θ => (k θ).weight a • Ψ θ a := by
        refine Finset.sum_congr rfl fun a _ => ?_
        exact FinDist.expect_toFinsupp b _

/-- the expectation under a normalised list is that under the list, divided by the mass

* `K`: the scalars
* `α`: the points
* `[Field K]`: the division
* `d`: the weighted list
* `f`: the integrand

The result is `E_{normalise d}[f] = (mass d)⁻¹ · E_d[f]` (zero at mass zero). -/
theorem expect_normalise [Field K] (d : FinDist K α) (f : α → K) :
    (Mind.normalise d).expect f = d.mass⁻¹ * d.expect f := by
  unfold Mind.normalise
  rw [FinDist.expect_reweight]
  simp only [smul_eq_mul]
  exact FinDist.expect_const_mul d f _

/-! ### Non-negative denotations -/

/-- the total weight of a point in a non-negative list is non-negative

* `K`: the scalars
* `α`: the points
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: an ordered field
* `[DecidableEq α]`: points are compared
* `d`: the weighted list
* `hd`: the listed weights of `d` are non-negative
* `a`: the point

The result is `0 ≤ d.weight a`. -/
theorem weight_nonneg [Field K] [LinearOrder K] [IsStrictOrderedRing K] [DecidableEq α]
    {d : FinDist K α} (hd : d.NonNeg) (a : α) : 0 ≤ d.weight a := by
  rw [← FinDist.toFinsupp_apply]
  exact (Meas.nonNeg_iff _).1 hd.toFinsupp a

/-- the normalisation of a list with a non-negative denotation has a non-negative denotation

* `K`: the scalars
* `α`: the points
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: an ordered field
* `B`: the weighted list
* `hB`: the denotation of `B` is non-negative

The result is `Meas.NonNeg (Mind.normalise B).toFinsupp`. -/
theorem nonNeg_normalise [Field K] [LinearOrder K] [IsStrictOrderedRing K] {B : FinDist K α}
    (hB : Meas.NonNeg B.toFinsupp) : Meas.NonNeg (Mind.normalise B).toFinsupp := by
  have hm : 0 ≤ B.mass := by
    rw [← FinDist.mass_toFinsupp]
    show 0 ≤ ∑ a ∈ B.toFinsupp.support, B.toFinsupp a
    exact Finset.sum_nonneg fun a _ => (Meas.nonNeg_iff _).1 hB a
  refine (Meas.nonNeg_iff _).2 fun θ => ?_
  rw [Mind.normalise_toFinsupp, Finsupp.smul_apply, smul_eq_mul]
  exact mul_nonneg (inv_nonneg.2 hm) ((Meas.nonNeg_iff _).1 hB θ)

/-- reweighting by a non-negative density keeps a non-negative denotation

* `K`: the scalars
* `α`: the points
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: an ordered field
* `B`: the weighted list
* `hB`: the denotation of `B` is non-negative
* `g`: the density
* `hg`: `g` is non-negative

The result is `Meas.NonNeg (B.reweight g).toFinsupp`. -/
theorem nonNeg_reweight [Field K] [LinearOrder K] [IsStrictOrderedRing K] {B : FinDist K α}
    (hB : Meas.NonNeg B.toFinsupp) {g : α → K} (hg : ∀ θ, 0 ≤ g θ) :
    Meas.NonNeg (B.reweight g).toFinsupp := by
  classical
  rw [FinDist.toFinsupp_reweight, Meas.reweight]
  refine Meas.NonNeg.bind hB fun a _ => (Meas.nonNeg_iff _).2 fun b => ?_
  rw [Finsupp.single_apply]
  split_ifs
  · exact hg a
  · exact le_rfl

/-- a list that denotes the normalised reweighting of a non-negative denotation by a non-negative
density has a non-negative denotation (the invariant of the tilted rule)

* `K`: the scalars
* `α`: the points
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: an ordered field
* `B`: the list before the update
* `B'`: the list after the update
* `hB`: the denotation of `B` is non-negative
* `g`: the density
* `hg`: `g` is non-negative
* `hB'`: `B'` denotes the normalisation of `B` reweighted by `g`

The result is `Meas.NonNeg B'.toFinsupp`. -/
theorem nonNeg_of_tilted [Field K] [LinearOrder K] [IsStrictOrderedRing K] {B B' : FinDist K α}
    (hB : Meas.NonNeg B.toFinsupp) {g : α → K} (hg : ∀ θ, 0 ≤ g θ)
    (hB' : B'.toFinsupp = (Mind.normalise (B.reweight g)).toFinsupp) :
    Meas.NonNeg B'.toFinsupp := by
  rw [hB']
  exact nonNeg_normalise (nonNeg_reweight hB hg)

/-- **a non-negative density of mean zero kills every integrand**: under a non-negative
denotation, `E_b[g] = 0` with `g ≥ 0` gives `E_b[g · v] = 0`

* `K`: the scalars
* `α`: the points
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: an ordered field
* `b`: the weighted list
* `hb`: the denotation of `b` is non-negative
* `g`: the density
* `hg`: `g` is non-negative
* `h0`: the mean of `g` under `b` is 0
* `v`: the integrand

The result is `E_b[g · v] = 0`. -/
theorem expect_mul_eq_zero [Field K] [LinearOrder K] [IsStrictOrderedRing K] {b : FinDist K α}
    (hb : Meas.NonNeg b.toFinsupp) {g : α → K} (hg : ∀ θ, 0 ≤ g θ) (h0 : b.expect g = 0)
    (v : α → K) : (b.expect fun θ => g θ * v θ) = 0 := by
  have e1 : ∀ f : α → K, b.expect f = ∑ θ ∈ b.toFinsupp.support, b.toFinsupp θ * f θ :=
    fun f => (FinDist.expect_toFinsupp b f).symm
  rw [e1] at h0 ⊢
  have hz := (Finset.sum_eq_zero_iff_of_nonneg fun θ _ =>
    mul_nonneg ((Meas.nonNeg_iff _).1 hb θ) (hg θ)).1 h0
  refine Finset.sum_eq_zero fun θ hθ => ?_
  rw [← mul_assoc, hz θ hθ, zero_mul]

/-! ### The cancellation at a landing -/

/-- field arithmetic: the mass `t ≠ 0` of the tilted list cancels

* `K`: the scalars
* `[Field K]`: the field
* `a`, `t`, `E`: the inverse mass before the move, the tilted mass, the tilted mean
* `h`: `t ≠ 0`

The result is `a · t · ((t · t⁻¹)⁻¹ · (t⁻¹ · E)) = a · E`. -/
private theorem alg1 [Field K] (a t E : K) (h : t ≠ 0) :
    a * t * ((t * t⁻¹)⁻¹ * (t⁻¹ * E)) = a * E := by
  rw [mul_inv_cancel₀ h, inv_one, one_mul, mul_assoc, ← mul_assoc t, mul_inv_cancel₀ h, one_mul]

/-- field arithmetic: a predictive weight `ℓ ≠ 0` cancels against the two ratios

* `K`: the scalars
* `[Field K]`: the field
* `ℓ`, `N`, `T`, `W`: the predictive weight, the two numerators, the next value
* `h`: `ℓ ≠ 0`

The result is `ℓ · (N / ℓ + T / ℓ · W) = N + T · W`. -/
private theorem alg2 [Field K] (ℓ N T W : K) (h : ℓ ≠ 0) :
    ℓ * (N / ℓ + T / ℓ * W) = N + T * W := by
  have h1 : ℓ * ℓ⁻¹ = 1 := mul_inv_cancel₀ h
  calc ℓ * (N / ℓ + T / ℓ * W) = ℓ * ℓ⁻¹ * (N + T * W) := by ring
    _ = N + T * W := by rw [h1, one_mul]

/-- **the mean tilt times the mean over the next normalised belief is the tilted mean**: for a
belief `B` with a non-negative denotation, a non-negative density `g` (the tilt of a move) and a
list `B'` that denotes the normalised reweighting of `B` by `g` (the next belief),
`E_{B̂}[g] · E_{B̂'}[v] = E_{B̂}[g · v]`, hats for normalisations.  Where the tilted mass is 0
both sides are 0, by non-negativity.

* `K`: the scalars
* `α`: the points (the labels)
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: an ordered field
* `B`: the belief before the move
* `B'`: the belief after the move
* `hB`: the denotation of `B` is non-negative
* `g`: the tilt
* `hg`: `g` is non-negative
* `hB'`: `B'` denotes the normalisation of `B` reweighted by `g`
* `v`: the integrand (the values of the labels at the landing state)

The result is the equation above. -/
theorem tilt_mean [Field K] [LinearOrder K] [IsStrictOrderedRing K] {B B' : FinDist K α}
    (hB : Meas.NonNeg B.toFinsupp) {g : α → K} (hg : ∀ θ, 0 ≤ g θ)
    (hB' : B'.toFinsupp = (Mind.normalise (B.reweight g)).toFinsupp) (v : α → K) :
    (Mind.normalise B).expect g * (Mind.normalise B').expect v
      = (Mind.normalise B).expect fun θ => g θ * v θ := by
  have ht : (B.reweight g).mass = B.expect g := by
    rw [FinDist.mass_eq_expect, FinDist.expect_reweight]
    simp only [smul_eq_mul, mul_one]
  have hm : B'.mass = (B.reweight g).mass * (B.reweight g).mass⁻¹ := by
    rw [← FinDist.mass_toFinsupp, hB', FinDist.mass_toFinsupp, Mind.normalise_mass]
  have hv : B'.expect v = (B.reweight g).mass⁻¹ * B.expect fun θ => g θ * v θ := by
    rw [expect_eq_of_toFinsupp hB' v, expect_normalise, FinDist.expect_reweight]
    simp only [smul_eq_mul]
  rw [expect_normalise, expect_normalise, expect_normalise, hm, hv, ht]
  by_cases h0 : B.expect g = 0
  · rw [h0, expect_mul_eq_zero hB hg h0 v]
    simp only [mul_zero, zero_mul]
  · exact alg1 _ _ _ h0

/-- **the cancellation at a landing**: with the likelihood `l`, the discount `d`, the reward `r`
and the factor `κ` of a move under each label, the predictive weight `ℓ = E_{B̂}[l]` times the
tilted reward plus the tilted factor times the mean value under the next belief is the mean of
`l · (d r + d κ v)`: `ℓ · (E[l d r]/ℓ + E[l d κ]/ℓ · E_{B̂'}[v]) = E_{B̂}[l (d r + d κ v)]`.  The
cases `ℓ = 0` and tilted mass zero hold by non-negativity.

* `K`: the scalars
* `α`: the points (the labels)
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: an ordered field
* `B`: the belief before the move
* `B'`: the belief after the move
* `hB`: the denotation of `B` is non-negative
* `l`: the likelihood of the move under each label
* `d`: the discount of the wait of the move under each label
* `r`: the reward of the move under each label
* `κ`: the stopping factor of the move under each label
* `v`: the value of each label at the landing state
* `hl`: `l` is non-negative
* `hg`: the tilt `l · d · κ` is non-negative
* `hB'`: `B'` denotes the normalisation of `B` reweighted by the tilt

The result is the equation above. -/
theorem tilt_cancel [Field K] [LinearOrder K] [IsStrictOrderedRing K] {B B' : FinDist K α}
    (hB : Meas.NonNeg B.toFinsupp) (l d r κ v : α → K) (hl : ∀ θ, 0 ≤ l θ)
    (hg : ∀ θ, 0 ≤ l θ * d θ * κ θ)
    (hB' : B'.toFinsupp = (Mind.normalise (B.reweight fun θ => l θ * d θ * κ θ)).toFinsupp) :
    (Mind.normalise B).expect l *
        ((Mind.normalise B).expect (fun θ => l θ * d θ * r θ) / (Mind.normalise B).expect l
          + (Mind.normalise B).expect (fun θ => l θ * d θ * κ θ) / (Mind.normalise B).expect l
            * (Mind.normalise B').expect v)
      = (Mind.normalise B).expect fun θ => l θ * (d θ * r θ + d θ * κ θ * v θ) := by
  have hsplit : ((Mind.normalise B).expect fun θ => l θ * (d θ * r θ + d θ * κ θ * v θ))
      = (Mind.normalise B).expect (fun θ => l θ * d θ * r θ)
        + (Mind.normalise B).expect (fun θ => l θ * d θ * κ θ)
          * (Mind.normalise B').expect v := by
    rw [tilt_mean hB hg hB' v, ← FinDist.expect_add_fun]
    congr 1
    funext θ
    ring
  by_cases h0 : (Mind.normalise B).expect l = 0
  · rw [h0, zero_mul]
    exact (expect_mul_eq_zero (nonNeg_normalise hB) hl h0 _).symm
  · rw [hsplit]
    exact alg2 _ _ _ _ h0

/-- **the cancellation at a landing of an own move**: where the likelihood is 1 under every
label, the tilted reward plus the tilted factor times the mean value under the next belief is the
mean of `d r + d κ v`, also at mass zero (where both sides are 0)

* `K`: the scalars
* `α`: the points (the labels)
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: an ordered field
* `B`: the belief before the move
* `B'`: the belief after the move
* `hB`: the denotation of `B` is non-negative
* `l`: the likelihood of the move under each label
* `d`: the discount of the wait of the move under each label
* `r`: the reward of the move under each label
* `κ`: the stopping factor of the move under each label
* `v`: the value of each label at the landing state
* `hl`: `l` is 1 under every label
* `hg`: the tilt `l · d · κ` is non-negative
* `hB'`: `B'` denotes the normalisation of `B` reweighted by the tilt

The result is `E[l d r]/E[l] + E[l d κ]/E[l] · E_{B̂'}[v] = E_{B̂}[d r + d κ v]`. -/
theorem tilt_cancel_own [Field K] [LinearOrder K] [IsStrictOrderedRing K] {B B' : FinDist K α}
    (hB : Meas.NonNeg B.toFinsupp) (l d r κ v : α → K) (hl : ∀ θ, l θ = 1)
    (hg : ∀ θ, 0 ≤ l θ * d θ * κ θ)
    (hB' : B'.toFinsupp = (Mind.normalise (B.reweight fun θ => l θ * d θ * κ θ)).toFinsupp) :
    (Mind.normalise B).expect (fun θ => l θ * d θ * r θ) / (Mind.normalise B).expect l
          + (Mind.normalise B).expect (fun θ => l θ * d θ * κ θ) / (Mind.normalise B).expect l
            * (Mind.normalise B').expect v
      = (Mind.normalise B).expect fun θ => d θ * r θ + d θ * κ θ * v θ := by
  have hl0 : ∀ θ, 0 ≤ l θ := fun θ => by rw [hl θ]; exact zero_le_one
  have key := tilt_cancel hB l d r κ v hl0 hg hB'
  have e : (fun θ => l θ * (d θ * r θ + d θ * κ θ * v θ))
      = fun θ => d θ * r θ + d θ * κ θ * v θ := funext fun θ => by rw [hl θ, one_mul]
  rw [e] at key
  by_cases hM : B.mass = 0
  · have hz : ∀ f : α → K, (Mind.normalise B).expect f = 0 := fun f => by
      rw [expect_normalise, hM, inv_zero, zero_mul]
    simp only [hz, zero_div, zero_mul, add_zero]
  · have h1 : (Mind.normalise B).expect l = 1 := by
      have hl' : l = fun _ => 1 := funext hl
      rw [hl', ← FinDist.mass_eq_expect, Mind.normalise_mass, mul_inv_cancel₀ hM]
    rw [h1, one_mul] at key
    rw [h1]
    exact key

end CIRL
end SafeAgents
