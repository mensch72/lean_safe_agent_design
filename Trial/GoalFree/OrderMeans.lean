import Trial.GoalFree.Capacity

/-!
# Means of an order, and laws made from laws (trial, for review)

Tools for `Trial/GoalFree/Orders.lean`.

* `meanOrder α p x` is the mean of order `α` of the numbers `x_i` with the weights `p_i`,
  `(∑_i p_i x_i^α)^(1/α)`. For `α ≥ 1` the mean of a sum is at most the sum of the means
  (`meanOrder_add_le`, `meanOrder_sum_le`).
* A mixture of laws, the law of a function, and a law on tables whose entries are drawn
  independently (`IsLaw.mix`, `exists_push`, `exists_table`).

**Status**: proved with the standard axioms only; no `sorry`. New definition: `meanOrder`.
-/

namespace SafeAgents

open Pool

namespace GoalFree

variable {ι K : Type} [Fintype ι] [Fintype K]

/-! ### The mean of an order -/

/-- **the mean of order `α`** of the numbers `x_i` with the weights `p_i`: `(∑_i p_i x_i^α)^(1/α)`.

* `[Fintype ι]`: `ι` is finite
* `ι`: what the numbers belong to, with `[Fintype ι]`: finitely many (implicit)
* `α`: the order
* `p`: the weights
* `x`: the numbers

The result is the mean. -/
noncomputable def meanOrder (α : ℝ) (p x : ι → ℝ) : ℝ := (∑ i, p i * x i ^ α) ^ (1 / α)

/-- the sum under the root is not negative.

* `[Fintype ι]`: `ι` is finite
* `hp`, `hx`: `∀ (i : ι), 0 ≤ p i`; `∀ (i : ι), 0 ≤ x i`
* `α`: the order (implicit)
* `p`, `x`: the weights and the numbers (implicit), with `hp`, `hx`: none is negative

The result is the inequality. -/
theorem meanOrder_sum_nonneg {α : ℝ} {p x : ι → ℝ} (hp : ∀ i, 0 ≤ p i) (hx : ∀ i, 0 ≤ x i) :
    0 ≤ ∑ i, p i * x i ^ α :=
  Finset.sum_nonneg fun i _ => mul_nonneg (hp i) (Real.rpow_nonneg (hx i) _)

/-- the mean is not negative.

* `[Fintype ι]`: `ι` is finite
* `hp`, `hx`: `∀ (i : ι), 0 ≤ p i`; `∀ (i : ι), 0 ≤ x i`
* `α`: the order (implicit)
* `p`, `x`: the weights and the numbers (implicit), with `hp`, `hx`: none is negative

The result is the inequality. -/
theorem meanOrder_nonneg {α : ℝ} {p x : ι → ℝ} (hp : ∀ i, 0 ≤ p i) (hx : ∀ i, 0 ≤ x i) :
    0 ≤ meanOrder α p x := Real.rpow_nonneg (meanOrder_sum_nonneg hp hx) _

/-- a common factor of the numbers is a factor of the mean.

* `[Fintype ι]`: `ι` is finite
* `hα`, `hp`, `hx`, `hc`: `0 < α`; `∀ (i : ι), 0 ≤ p i`; `∀ (i : ι), 0 ≤ x i`; `0 ≤ c`
* `α`: the order (implicit), with `hα`: positive
* `p`, `x`: the weights and the numbers (implicit), with `hp`, `hx`: none is negative
* `c`: the factor (implicit), with `hc`: not negative

The result is the equation. -/
theorem meanOrder_smul {α : ℝ} (hα : 0 < α) {p x : ι → ℝ} (hp : ∀ i, 0 ≤ p i)
    (hx : ∀ i, 0 ≤ x i) {c : ℝ} (hc : 0 ≤ c) :
    meanOrder α p (fun i => c * x i) = c * meanOrder α p x := by
  have e : ∑ i, p i * (c * x i) ^ α = c ^ α * ∑ i, p i * x i ^ α := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Real.mul_rpow hc (hx i)]
    ring
  rw [meanOrder, e, Real.mul_rpow (Real.rpow_nonneg hc _) (meanOrder_sum_nonneg hp hx),
    ← Real.rpow_mul hc, mul_one_div_cancel hα.ne', Real.rpow_one, meanOrder]

/-- the mean of the sums is at most the sum of the means (Minkowski's inequality).

* `[Fintype ι]`: `ι` is finite
* `hα`, `hp`, `hx`, `hy`: `1 ≤ α`; `∀ (i : ι), 0 ≤ p i`; `∀ (i : ι), 0 ≤ x i`; `∀ (i : ι), 0 ≤ y i`
* `α`: the order (implicit), with `hα`: at least 1
* `p`: the weights (implicit), with `hp`: none is negative
* `x`, `y`: two families of numbers (implicit), with `hx`, `hy`: none is negative

The result is the inequality. -/
theorem meanOrder_add_le {α : ℝ} (hα : 1 ≤ α) {p x y : ι → ℝ} (hp : ∀ i, 0 ≤ p i)
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i) :
    meanOrder α p (fun i => x i + y i) ≤ meanOrder α p x + meanOrder α p y := by
  have h0 : 0 < α := one_pos.trans_le hα
  have e : ∀ z : ι → ℝ, (∀ i, 0 ≤ z i) →
      ∑ i, p i * z i ^ α = ∑ i, (p i ^ (1 / α) * z i) ^ α := fun z hz =>
    Finset.sum_congr rfl fun i _ => by
      rw [Real.mul_rpow (Real.rpow_nonneg (hp i) _) (hz i), ← Real.rpow_mul (hp i),
        one_div_mul_cancel h0.ne', Real.rpow_one]
  have h := Real.Lp_add_le_of_nonneg (s := Finset.univ) (f := fun i => p i ^ (1 / α) * x i)
    (g := fun i => p i ^ (1 / α) * y i) hα
    (fun i _ => mul_nonneg (Real.rpow_nonneg (hp i) _) (hx i))
    fun i _ => mul_nonneg (Real.rpow_nonneg (hp i) _) (hy i)
  unfold meanOrder
  rw [e _ fun i => add_nonneg (hx i) (hy i), e x hx, e y hy]
  simpa only [mul_add] using h

/-- the same for a finite sum of families.

* `[Fintype ι]`: `ι` is finite
* `hα`, `hp`, `hg`: `1 ≤ α`; `∀ (i : ι), 0 ≤ p i`; `∀ (y : Ω) (i : ι), 0 ≤ g y i`
* `Ω`: the index of the families (implicit)
* `s`: the families that are added
* `α`: the order (implicit), with `hα`: at least 1
* `p`: the weights (implicit), with `hp`: none is negative
* `g`: the families of numbers (implicit), with `hg`: no number is negative

The result is the inequality. -/
theorem meanOrder_sum_le {Ω : Type*} (s : Finset Ω) {α : ℝ} (hα : 1 ≤ α) {p : ι → ℝ}
    (hp : ∀ i, 0 ≤ p i) {g : Ω → ι → ℝ} (hg : ∀ y i, 0 ≤ g y i) :
    meanOrder α p (fun i => ∑ y ∈ s, g y i) ≤ ∑ y ∈ s, meanOrder α p (g y) := by
  classical
  have h0 : 0 < α := one_pos.trans_le hα
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, meanOrder, Real.zero_rpow h0.ne', mul_zero,
      Finset.sum_const_zero, Real.zero_rpow (one_div_pos.2 h0).ne', le_refl]
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (meanOrder_add_le hα hp (hg a) fun i => Finset.sum_nonneg fun y _ => hg y i).trans
      (add_le_add le_rfl ih)

/-! ### Laws made from laws -/

/-- a mixture of laws is a law.

* `K`: the parts of the mean, finitely many (implicit)
* `[Fintype ι]`, `[Fintype K]`: `ι` is finite; `K` is finite
* `hw`, `hs`: `GoalFree.IsLaw w`; `∀ (k : K), GoalFree.IsLaw (s k)`
* `w`: the weights of the mixture (implicit), with `hw`: a law
* `s`: the laws that are mixed (implicit), with `hs`: each is a law

The result is the claim about the mixture. -/
theorem IsLaw.mix {w : K → ℝ} (hw : IsLaw w) {s : K → ι → ℝ} (hs : ∀ k, IsLaw (s k)) :
    IsLaw fun i => ∑ k, w k * s k i :=
  ⟨fun i => Finset.sum_nonneg fun k _ => mul_nonneg (hw.1 k) ((hs k).1 i), by
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, (hs _).2, mul_one, hw.2]⟩

/-- a mean under a mixture is the mixture of the means.

* `K`: the parts of the mean, finitely many (implicit)
* `[Fintype ι]`, `[Fintype K]`: `ι` is finite; `K` is finite
* `w`: the weights of the mixture
* `s`: the families that are mixed
* `F`: what is averaged

The result is the equation. -/
theorem sum_mix (w : K → ℝ) (s : K → ι → ℝ) (F : ι → ℝ) :
    ∑ i, (∑ k, w k * s k i) * F i = ∑ k, w k * ∑ i, s k i * F i := by
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [mul_assoc]

/-- the law of a function of a random index.

* `K`: the parts of the mean, finitely many (implicit)
* `[Fintype ι]`, `[Fintype K]`: `ι` is finite; `K` is finite
* `hw`: `GoalFree.IsLaw w`
* `w`: the law of the index (implicit), with `hw`: a law
* `g`: the function

The result is a law `p` on the values, together with the rule that means under `p` are means
under `w`. -/
theorem exists_push {w : K → ℝ} (hw : IsLaw w) (g : K → ι) :
    ∃ p : ι → ℝ, IsLaw p ∧ ∀ F : ι → ℝ, ∑ i, p i * F i = ∑ k, w k * F (g k) := by
  classical
  refine ⟨fun i => ∑ k, w k * if g k = i then 1 else 0,
    hw.mix (s := fun k i => if g k = i then 1 else 0) fun k =>
      ⟨fun i => by
        show 0 ≤ if g k = i then (1 : ℝ) else 0
        split_ifs <;> norm_num, by simp⟩, fun F => ?_⟩
  rw [sum_mix]
  simp

/-- some index has a positive chance.

* `[Fintype ι]`: `ι` is finite
* `hp`: `GoalFree.IsLaw p`
* `p`: the chances (implicit), with `hp`: a law

The result is the existence of the index. -/
theorem IsLaw.exists_ne {p : ι → ℝ} (hp : IsLaw p) : ∃ i, 0 < p i := by
  by_contra! h
  have h1 := Finset.sum_nonpos fun i (_ : i ∈ Finset.univ) => h i
  rw [hp.2] at h1
  linarith

/-- the law of the tables `f` whose entries are drawn independently, the entry at `c` with the
chances `p_c`: a mean that reads the entry at `c` only is a mean with the chances `p_c`.

* `[Fintype C]`, `[DecidableEq C]`, `[(c : C) → Fintype (O c)]`: `C` is finite; equality in `C` can
  be decided; each `O c` is finite
* `h`: `∀ (c : C), ∑ i, p c i = 1`
* `C`: the places of a table, finitely many (implicit)
* `O`: the possible entries at each place, finitely many (implicit)
* `p`: the chances of the entries at each place (implicit), with `h`: they sum to 1
* `c`: the place that is read
* `F`: what is averaged

The result is the equation. -/
theorem sum_table {C : Type} [Fintype C] [DecidableEq C] {O : C → Type} [∀ c, Fintype (O c)]
    {p : ∀ c, O c → ℝ} (h : ∀ c, ∑ i, p c i = 1) (c : C) (F : O c → ℝ) :
    ∑ f : ∀ c, O c, (∏ c', p c' (f c')) * F (f c) = ∑ i, p c i * F i := by
  have e : ∀ f : ∀ c, O c, (∏ c', p c' (f c')) * F (f c)
      = ∏ c', Function.update p c (fun i => p c i * F i) c' (f c') := fun f => by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ c),
      ← Finset.mul_prod_erase _ (fun c' => Function.update p c (fun i => p c i * F i) c' (f c'))
        (Finset.mem_univ c), Function.update_self]
    have : ∏ c' ∈ Finset.univ.erase c, Function.update p c (fun i => p c i * F i) c' (f c')
        = ∏ c' ∈ Finset.univ.erase c, p c' (f c') := Finset.prod_congr rfl fun c' hc' => by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hc')]
    rw [this]
    ring
  have h1 := Finset.prod_univ_sum (fun c => (Finset.univ : Finset (O c)))
    (Function.update p c fun i => p c i * F i)
  rw [Fintype.piFinset_univ] at h1
  rw [Finset.sum_congr rfl fun f _ => e f, ← h1, ← Finset.mul_prod_erase _ _ (Finset.mem_univ c),
    Function.update_self, Finset.prod_eq_one, mul_one]
  intro c' hc'
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hc'), h c']

/-- there is a law on the tables under which the entry at each place `c` has the chances `p_c`.

* `[Fintype C]`, `[(c : C) → Fintype (O c)]`, `[Fintype ((c : C) → O c)]`: `C` is finite; each `O c`
  is finite; `((c : C) → O c)` is finite
* `h`: `∀ (c : C), GoalFree.IsLaw (p c)`
* `C`: the places of a table, finitely many (implicit)
* `O`: the possible entries at each place, finitely many (implicit)
* `p`: the chances of the entries at each place (implicit), with `h`: each is a law

The result is the existence of the law, with the rule for means that read one entry. -/
theorem exists_table {C : Type} [Fintype C] {O : C → Type} [∀ c, Fintype (O c)]
    [Fintype (∀ c, O c)] {p : ∀ c, O c → ℝ} (h : ∀ c, IsLaw (p c)) :
    ∃ P : (∀ c, O c) → ℝ, IsLaw P ∧
      ∀ (c : C) (F : O c → ℝ), ∑ f : ∀ c, O c, P f * F (f c) = ∑ i, p c i * F i := by
  classical
  have key : ∀ (c : C) (F : O c → ℝ),
      ∑ f : ∀ c, O c, (∏ c', p c' (f c')) * F (f c) = ∑ i, p c i * F i := fun c F => by
    rw [← sum_table (fun c => (h c).2) c F]
    congr!
  refine ⟨fun f => ∏ c, p c (f c), ⟨fun f => Finset.prod_nonneg fun c _ => (h c).1 _, ?_⟩, key⟩
  rcases isEmpty_or_nonempty C with hC | ⟨⟨c⟩⟩
  · rw [Fintype.sum_eq_single (fun c => (hC.false c).elim) fun f hf =>
      absurd (funext fun c => (hC.false c).elim) hf]
    exact Finset.prod_of_isEmpty _
  · have h1 := key c fun _ => 1
    simpa only [mul_one, (h c).2] using h1

end GoalFree

end SafeAgents
