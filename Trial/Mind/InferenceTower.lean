import Trial.Mind.InferenceOcc

/-!
# Trial: the tower law for posteriors, and small facts on the form with a mind (plan task 2.7)

General facts used by `Trial/Mind/InferenceFixed.lean` and `Trial/Mind/InferenceBayes.lean`.

* **The tower law.**  `expect_tower`: if `c l` is a posterior of the part of a measure with the
  label `l`, for every `l`, then the mean of `φ (label) (point)` is the mean of the mean of
  `φ (label)` under `c (label)`.  Its parts: `expect_const_meas`, `expect_eq_sum_fibre`,
  `expect_of_posterior`.
* **Posteriors of measures.**  `apply_eq_zero_of_mass_zero`; `normalise_isPosteriorOf_smul`,
  `normalise_isPosteriorOf_meas` (the normalisation of a list is a posterior of it, and of a
  multiple of it, that is non-negative as a measure); `isProb_of_posterior` (a posterior of a
  measure of positive mass is a probability); `pendingBelief_toFinsupp` (the pending belief as a
  part of the law of the draw); `map_fst_fibre_snd_apply`; `isProb_of_posterior_fibre` (a memory
  that occurs, if it is the belief given the memory, is a probability).
* **Means over weighted lists.**  `expect_zero_fun`, `smul_expect`, `expect_filter_ite`,
  `expect_eq_weight_smul`; `exists_of_bind_ne_zero`.
* **Forms.**  `isTerminal_of_rank_eq_zero`; `occ_start_ne_zero`; `expect_moveLaw_withMind` (the
  law of the next move on the form with a mind, unfolded).
-/

namespace SafeAgents
namespace Mind

open EventGameForm

variable {S : GameSig} {X K D Ω : Type}

/-! ### The tower law -/

/-- the mean of a constant is the mass times the constant.

* `K`: the scalars
* `[Semiring K]`: sums and products of weights
* `α`: the points
* `V`: the values
* `[AddCommMonoid V]`, `[Module K V]`: `V` is a module over `K`
* `d`: the measure
* `v`: the constant

The result is `Meas.expect d (fun _ => v) = Meas.mass d • v`. -/
theorem expect_const_meas [Semiring K] {α V : Type} [AddCommMonoid V] [Module K V]
    (d : Meas K α) (v : V) : Meas.expect d (fun _ => v) = Meas.mass d • v := by
  simp only [Meas.expect, Meas.mass, Finsupp.sum, Finset.sum_smul]

/-- the mean under a measure is the sum, over the labels that occur, of the means under its parts
with one label.

* `K`: the scalars
* `[Semiring K]`: sums and products of weights
* `Y`: the points
* `L`: the labels
* `V`: the values
* `[DecidableEq L]`: the test of the label
* `[AddCommMonoid V]`, `[Module K V]`: `V` is a module over `K`
* `j`: the measure
* `lab`: the label of a point
* `F`: the integrand

The result is the equation of `Meas.expect j F` and that sum. -/
theorem expect_eq_sum_fibre [Semiring K] {Y L V : Type} [DecidableEq L] [AddCommMonoid V]
    [Module K V] (j : Meas K Y) (lab : Y → L) (F : Y → V) :
    Meas.expect j F = ∑ l ∈ j.support.image lab, Meas.expect (fibre lab j l) F := by
  simp only [Meas.expect, Finsupp.sum, fibre, Finsupp.support_filter]
  rw [← Finset.sum_fiberwise_of_maps_to (g := lab)
    (fun y hy => Finset.mem_image_of_mem lab hy)]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun y hy => ?_
  rw [Finsupp.filter_apply_pos (fun y => lab y = l) j (Finset.mem_filter.1 hy).2]

/-- the mean under a measure is its mass times the mean under a posterior of it.

* `K`: the scalars
* `[CommSemiring K]`: a commutative semiring of weights
* `α`: the points
* `V`: the values
* `[AddCommMonoid V]`, `[Module K V]`: `V` is a module over `K`
* `c`: the posterior
* `j`: the measure
* `h`: `c` is a posterior of `j`
* `f`: the integrand

The result is `Meas.expect j f = Meas.mass j • Meas.expect c f`. -/
theorem expect_of_posterior [CommSemiring K] {α V : Type} [AddCommMonoid V] [Module K V]
    (c j : Meas K α) (h : IsPosteriorOf c j) (f : α → V) :
    Meas.expect j f = Meas.mass j • Meas.expect c f := by
  have hj : j = Meas.mass j • c := by
    ext x
    rw [Finsupp.smul_apply, smul_eq_mul, mul_comm]
    exact (h x).symm
  conv_lhs => rw [hj]
  rw [Meas.expect_smul]

/-- **the tower law**: if for every label `l` the measure `c l` is a posterior of the part of `j`
with the label `l` (seen through `about`), then in the mean the point may be drawn anew from the
posterior given its label.

Mathematically `E_{y∼j}[φ(lab y, about y)] = E_{y∼j}[E_{z∼c(lab y)}[φ(lab y, z)]]`.

* `K`: the scalars
* `[CommSemiring K]`: a commutative semiring of weights
* `Y`: the points
* `Z`: what the posteriors are about
* `L`: the labels
* `V`: the values
* `[DecidableEq L]`: the test of the label
* `[AddCommMonoid V]`, `[Module K V]`: `V` is a module over `K`
* `j`: the measure
* `lab`: the label of a point
* `about`: the part of a point that the posteriors are about
* `c`: the posterior given each label
* `hc`: `c l` is a posterior of the image under `about` of the part of `j` with the label `l`
* `φ`: the integrand, a function of the label and of the part

The result is the equation of the two means. -/
theorem expect_tower [CommSemiring K] {Y Z L V : Type} [DecidableEq L] [AddCommMonoid V]
    [Module K V] (j : Meas K Y) (lab : Y → L) (about : Y → Z) (c : L → Meas K Z)
    (hc : ∀ l, IsPosteriorOf (c l) (Meas.map about (fibre lab j l))) (φ : L → Z → V) :
    Meas.expect j (fun y => φ (lab y) (about y))
      = Meas.expect j fun y => Meas.expect (c (lab y)) (φ (lab y)) := by
  rw [expect_eq_sum_fibre j lab, expect_eq_sum_fibre j lab]
  refine Finset.sum_congr rfl fun l _ => ?_
  have hl : ∀ y ∈ (fibre lab j l).support, lab y = l := fun y hy => by
    rw [fibre, Finsupp.support_filter, Finset.mem_filter] at hy
    exact hy.2
  rw [Meas.expect_congr (f := fun y => φ (lab y) (about y)) (g := fun y => φ l (about y))
      fun y hy => by rw [hl y hy],
    Meas.expect_congr (f := fun y => Meas.expect (c (lab y)) (φ (lab y)))
      (g := fun _ => Meas.expect (c l) (φ l)) fun y hy => by rw [hl y hy],
    expect_const_meas, ← Meas.expect_map about _ (φ l), expect_of_posterior _ _ (hc l),
    Meas.mass_map]

/-! ### Posteriors of measures -/

/-- a non-negative measure of mass 0 is 0 at every point.

* `K`: the scalars
* `[Semiring K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: ordered weights
* `α`: the points
* `j`: the measure
* `hj`: `j` is non-negative
* `h`: the mass of `j` is 0
* `a`: the point

The result is `j a = 0`. -/
theorem apply_eq_zero_of_mass_zero [Semiring K] [LinearOrder K] [IsStrictOrderedRing K]
    {α : Type} (j : Meas K α) (hj : Meas.NonNeg j) (h : Meas.mass j = 0) (a : α) : j a = 0 := by
  by_contra ha
  have h1 : j a ≤ Meas.mass j :=
    Finset.single_le_sum (f := fun y => j y) (fun y _ => hj y) (Finsupp.mem_support_iff.2 ha)
  exact ha (le_antisymm (h1.trans h.le) (hj a))

/-- **the normalisation of a list is a posterior of every multiple of the list that is non-negative
as a measure** (the list may have negative entries that cancel; compare
`normalise_isPosteriorOf`).

* `X`, `K`: the points and the weights
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: an ordered field of weights
* `d`: the weighted list
* `c`: the factor
* `h`: `c` times the measure that `d` denotes is non-negative

The result is `IsPosteriorOf (normalise d).toFinsupp (c • d.toFinsupp)`. -/
theorem normalise_isPosteriorOf_smul [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (d : FinDist K X) (c : K) (h : Meas.NonNeg (c • d.toFinsupp)) :
    IsPosteriorOf (normalise d).toFinsupp (c • d.toFinsupp) := by
  intro x
  have hm : Meas.mass (c • d.toFinsupp) = c * d.mass := by
    rw [mass_smul, FinDist.mass_toFinsupp]
  by_cases h0 : d.mass = 0
  · have hm0 : Meas.mass (c • d.toFinsupp) = 0 := by rw [hm, h0, mul_zero]
    rw [hm0, mul_zero, apply_eq_zero_of_mass_zero _ h hm0 x]
  · rw [hm, normalise_toFinsupp, Finsupp.smul_apply, Finsupp.smul_apply, smul_eq_mul, smul_eq_mul]
    field_simp

/-- the normalisation of a list that is non-negative as a measure is a posterior of it.

* `X`, `K`: the points and the weights
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: an ordered field of weights
* `d`: the weighted list
* `hd`: the measure that `d` denotes is non-negative

The result is `IsPosteriorOf (normalise d).toFinsupp d.toFinsupp`. -/
theorem normalise_isPosteriorOf_meas [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (d : FinDist K X) (hd : Meas.NonNeg d.toFinsupp) :
    IsPosteriorOf (normalise d).toFinsupp d.toFinsupp := by
  have h := normalise_isPosteriorOf_smul d 1 (by rwa [one_smul])
  rwa [one_smul] at h

/-- **a posterior of a non-negative measure of mass other than 0 is a probability**.

* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: an ordered field of weights
* `α`: the points
* `c`: the posterior
* `j`: the measure
* `hj`: `j` is non-negative
* `hM`: the mass of `j` is not 0
* `h`: `c` is a posterior of `j`

The result is `Meas.IsProb c`. -/
theorem isProb_of_posterior [Field K] [LinearOrder K] [IsStrictOrderedRing K] {α : Type}
    (c j : Meas K α) (hj : Meas.NonNeg j) (hM : Meas.mass j ≠ 0) (h : IsPosteriorOf c j) :
    Meas.IsProb c := by
  have hMp : 0 < Meas.mass j :=
    lt_of_le_of_ne (Finset.sum_nonneg fun x _ => hj x) (Ne.symm hM)
  refine ⟨fun x => ?_, ?_⟩
  · by_contra hneg
    have : c x * Meas.mass j < 0 := mul_neg_of_neg_of_pos (not_le.1 hneg) hMp
    rw [h x] at this
    exact absurd (hj x) (not_le.2 this)
  · have h1 := expect_of_posterior _ _ h fun _ => (1 : K)
    rw [← Meas.mass_eq_expect, ← Meas.mass_eq_expect, smul_eq_mul] at h1
    exact mul_left_cancel₀ hM (h1.symm.trans (mul_one _).symm)

/-- the pending belief is the image of the part of the law of the draw with one label.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of
  the form
* `[Semiring K]`: sums and products of weights
* `G`: the form
* `b`: the belief before the draw
* `l`: the label, an event type and an information state

The result is the equation of the measure of `pendingBelief G b l.1 l.2` and that image. -/
theorem pendingBelief_toFinsupp [Semiring K] (G : EventGameForm S X K D) (b : FinDist K X)
    (l : S.E × S.B) :
    (pendingBelief G b l.1 l.2).toFinsupp
      = Meas.map Prod.snd
          (fibre (fun p => (p.1, G.infoAt p.1 p.2)) (b.bind G.pre).toFinsupp l) := by
  classical
  rw [pendingBelief, FinDist.toFinsupp_map, FinDist.toFinsupp_filter, fibre]
  congr 1
  ext p
  simp [Finsupp.filter_apply, Prod.ext_iff]

/-- the image of the part of a measure with one memory, read at a state, is the measure at the
pair.

* `X`, `K`: the states and the weights
* `[Semiring K]`: sums and products of weights
* `Mem`: the memories
* `[DecidableEq Mem]`: the test of the memory
* `j`: the measure on pairs
* `μ`: the memory
* `x`: the state

The result is `Meas.map Prod.fst (fibre Prod.snd j μ) x = j (x, μ)`. -/
theorem map_fst_fibre_snd_apply [Semiring K] {Mem : Type} [DecidableEq Mem] (j : Meas K (X × Mem))
    (μ : Mem) (x : X) : Meas.map Prod.fst (fibre Prod.snd j μ) x = j (x, μ) := by
  classical
  rw [map_fibre_apply, Finsupp.linearCombination_apply, Finsupp.sum,
    Finset.sum_eq_single (x, μ)]
  · simp
  · intro z _ hz
    rw [ite_eq_right fun h => hz (Prod.ext h.2 h.1), smul_zero]
  · intro h
    rw [Finsupp.notMem_support_iff.1 h, zero_smul]

/-- **a memory that occurs is a probability**, if it is a posterior of the part of the measure
with this memory.

* `X`, `K`: the states and the weights
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: an ordered field of weights
* `Mem`: the memories
* `[DecidableEq Mem]`: the test of the memory
* `o`: the measure on pairs of a state and a memory (the occupation measure)
* `ho`: `o` is non-negative
* `z`: the pair that occurs
* `hz`: `o` has a weight other than 0 at `z`
* `b`: the meaning of the memory `z.2`, a measure
* `hb`: `b` is a posterior of the states with the memory `z.2`

The result is `Meas.IsProb b`. -/
theorem isProb_of_posterior_fibre [Field K] [LinearOrder K] [IsStrictOrderedRing K] {Mem : Type}
    [DecidableEq Mem] (o : Meas K (X × Mem)) (ho : Meas.NonNeg o) (z : X × Mem) (hz : o z ≠ 0)
    (b : Meas K X) (hb : IsPosteriorOf b (Meas.map Prod.fst (fibre Prod.snd o z.2))) :
    Meas.IsProb b := by
  have hj : Meas.NonNeg (Meas.map Prod.fst (fibre Prod.snd o z.2)) := fun x => by
    rw [map_fst_fibre_snd_apply]
    exact ho _
  have hM : Meas.mass (Meas.map Prod.fst (fibre Prod.snd o z.2)) ≠ 0 := fun h0 => by
    have := apply_eq_zero_of_mass_zero _ hj h0 z.1
    rw [map_fst_fibre_snd_apply] at this
    exact hz this
  exact isProb_of_posterior _ _ hj hM hb

/-! ### Means over weighted lists -/

/-- the mean of the constant 0 is 0.

* `K`: the scalars
* `[Semiring K]`: sums and products of weights
* `α`: the points
* `V`: the values
* `[AddCommMonoid V]`, `[Module K V]`: `V` is a module over `K`
* `d`: the weighted list

The result is `d.expect (fun _ => 0) = 0`. -/
theorem expect_zero_fun [Semiring K] {α V : Type} [AddCommMonoid V] [Module K V]
    (d : FinDist K α) : d.expect (fun _ => (0 : V)) = 0 := by
  rw [← FinDist.expect_toFinsupp, expect_const_meas, smul_zero]

/-- a scalar factor of a mean is a factor of the integrand.

* `K`: the scalars
* `[CommSemiring K]`: a commutative semiring of weights
* `α`: the points
* `V`: the values
* `[AddCommMonoid V]`, `[Module K V]`: `V` is a module over `K`
* `c`: the factor
* `d`: the weighted list
* `f`: the integrand

The result is `c • d.expect f = d.expect fun a => c • f a`. -/
theorem smul_expect [CommSemiring K] {α V : Type} [AddCommMonoid V] [Module K V] (c : K)
    (d : FinDist K α) (f : α → V) : c • d.expect f = d.expect fun a => c • f a :=
  FD.map_expect (LinearMap.lsmul K V c) d f

/-- the mean over a filtered list is the mean of the integrand set to 0 off the test.

* `K`: the scalars
* `[Semiring K]`: sums and products of weights
* `α`: the points
* `V`: the values
* `[AddCommMonoid V]`, `[Module K V]`: `V` is a module over `K`
* `d`: the weighted list
* `P`: the test
* `[DecidablePred P]`: the test is decidable
* `f`: the integrand

The result is the equation of the two means. -/
theorem expect_filter_ite [Semiring K] {α V : Type} [AddCommMonoid V] [Module K V]
    (d : FinDist K α) (P : α → Prop) [DecidablePred P] (f : α → V) :
    (d.filter fun a => decide (P a)).expect f = d.expect fun a => if P a then f a else 0 := by
  obtain ⟨l⟩ := d
  simp only [FinDist.expect, FinDist.filter]
  induction l with
  | nil => rfl
  | cons q l ih => by_cases h : P q.1 <;> simp [h, ih]

/-- the mean of an integrand that is 0 off one point is the weight of the point times its value.

* `K`: the scalars
* `[Semiring K]`: sums and products of weights
* `α`: the points
* `V`: the values
* `[DecidableEq α]`: the weight of a point
* `[AddCommMonoid V]`, `[Module K V]`: `V` is a module over `K`
* `d`: the weighted list
* `a`: the point
* `f`: the integrand
* `h`: `f` is 0 at every other point

The result is `d.expect f = d.weight a • f a`. -/
theorem expect_eq_weight_smul [Semiring K] {α V : Type} [DecidableEq α] [AddCommMonoid V]
    [Module K V] (d : FinDist K α) (a : α) (f : α → V) (h : ∀ a', a' ≠ a → f a' = 0) :
    d.expect f = d.weight a • f a := by
  rw [← FinDist.expect_toFinsupp, Meas.expect, Finsupp.sum, Finset.sum_eq_single a,
    FinDist.toFinsupp_apply]
  · intro a' _ ha'
    rw [h a' ha', smul_zero]
  · intro ha
    rw [Finsupp.notMem_support_iff.1 ha, zero_smul]

/-- a point that a composition charges is charged from a point that the first measure charges.

* `K`: the scalars
* `[Semiring K]`: sums and products of weights
* `α`, `β`: the points of the first and of the second draw
* `d`: the measure of the first draw
* `k`: the kernel of the second draw
* `b`: the point
* `h`: the composition has a weight other than 0 at `b`

The result is a point `a` with `d a ≠ 0` and `k a b ≠ 0`. -/
theorem exists_of_bind_ne_zero [Semiring K] {α β : Type} (d : Meas K α) (k : α → Meas K β) (b : β)
    (h : Meas.bind d k b ≠ 0) : ∃ a, d a ≠ 0 ∧ k a b ≠ 0 := by
  by_contra hc
  apply h
  rw [Meas.bind_apply, Meas.expect_congr (g := fun _ => (0 : K)) fun a ha => ?_,
    expect_const_meas, smul_zero]
  by_contra h0
  exact hc ⟨a, Finsupp.mem_support_iff.1 ha, h0⟩

/-! ### Forms -/

/-- a state of rank 0 of a well-formed form is terminal (compare
`Resp.isTerminal_of_rank_zero`, for `WaitLaw`).

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of
  the form
* `[Semiring K]`, `[PartialOrder K]`, `[IsOrderedRing K]`: an ordered semiring of weights
* `[Nontrivial K]`: the weights 0 and 1 differ
* `[WaitWF D]`: well-formedness of the laws of waiting times
* `G`: the form
* `σ`: a state policy
* `hG`: `G` is well formed
* `hσ`: σ is a policy at the draws of `G`
* `x`: the state
* `hx`: the rank of `x` is 0

The result is `G.isTerminal x = true`. -/
theorem isTerminal_of_rank_eq_zero [Semiring K] [PartialOrder K] [IsOrderedRing K] [Nontrivial K]
    [WaitWF D] (G : EventGameForm S X K D) (σ : StatePolicy S X K) (hG : G.WF)
    (hσ : σ.IsPolicyAtDraws G) (x : X) (hx : G.rank x = 0) : G.isTerminal x = true := by
  by_contra ht
  obtain ⟨m, hm, hs⟩ := G.exists_move hG hσ (by simpa using ht)
  have := hG.rank_lt m hm
  rw [hs, hx] at this
  exact Nat.not_lt_zero _ this

/-- the occupation measure has a weight other than 0 at the start.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of
  the form
* `[Semiring K]`, `[PartialOrder K]`, `[IsOrderedRing K]`: an ordered semiring of weights
* `[Nontrivial K]`: the weights 0 and 1 differ
* `G`: the form
* `σ`: the state policy
* `hG`: `G` satisfies the rank law
* `hσ`: σ is on the menus
* `hm`: the law of the next move is non-negative at every state
* `x`: the start state

The result is `occ G σ x x ≠ 0`. -/
theorem occ_start_ne_zero [Semiring K] [PartialOrder K] [IsOrderedRing K] [Nontrivial K]
    (G : EventGameForm S X K D) (σ : StatePolicy S X K) (hG : G.RankLaw) (hσ : σ.OnMenu G)
    (hm : ∀ x, (G.moveLaw σ x).NonNeg) (x : X) : occ G σ x x ≠ 0 := by
  have h2 : Meas.NonNeg (Meas.bind (G.moveLaw σ x).toFinsupp fun m => occ G σ m.dst) :=
    Meas.NonNeg.bind (hm x).toFinsupp fun m _ => occ_nonNeg G σ hG hσ hm m.dst
  have h1 : (1 : K) ≤ occ G σ x x := by
    rw [occ_eq G σ hG hσ, ← FinDist.expect_toFinsupp, Finsupp.add_apply]
    have : (Meas.pure x : Meas K X) x = 1 := Finsupp.single_eq_same
    rw [this]
    exact le_add_of_nonneg_right ((Meas.nonNeg_iff _).1 h2 x)
  intro h0
  rw [h0] at h1
  exact zero_ne_one (le_antisymm zero_le_one h1)

/-- the mean under the law of the next move on the form with a mind, unfolded into the draw, the
action and the landing.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of
  the form
* `Ω`: the readings
* `[Semiring K]`: sums and products of weights
* `Mem`: the memories
* `V`: the values
* `[AddCommMonoid V]`, `[Module K V]`: `V` is a module over `K`
* `G`: the form
* `see`: the sensor
* `upd`: the update of the memory
* `τ`: the state policy of the form with a mind
* `z`: the state, a pair of a state of `G` and a memory
* `F`: the integrand, a function of the move

The result is the equation of the mean of `F` and the iterated mean. -/
theorem expect_moveLaw_withMind [Semiring K] {Mem V : Type} [AddCommMonoid V] [Module K V]
    (G : EventGameForm S X K D) (see : Sensor S X Ω) (upd : Mem → Ω → Mem)
    (τ : StatePolicy S (X × Mem) K) (z : X × Mem) (F : Move S (X × Mem) → V) :
    ((withMind G see upd).moveLaw τ z).expect F
      = (G.pre z.1).expect fun p => (τ p.1 (p.2, z.2)).expect fun a =>
          (G.land p.1 p.2 a).expect fun x' =>
            F ⟨z, p.1, (p.2, z.2), a, (x', upd z.2 (see p.1 p.2 a x'))⟩ := by
  simp only [moveLaw, withMind, EventGameForm.augment, FinDist.expect_bind, FinDist.expect_map]

end Mind
end SafeAgents
