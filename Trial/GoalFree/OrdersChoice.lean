import Trial.GoalFree.Orders

/-!
# Sums with a mean over the plans, over a choice (trial, for review)

A device for `Trial/GoalFree/Between.lean`. If the human first chooses between two situations, the
law on the plans is shared between them, and the best shares give (`orderValue_choice`)

`V(S or T)^s = V(S)^s + V(T)^s` with `s = α / (α − ζ)`, for `0 < ζ < α`,

where `V` is the greatest sum `orderValue α ζ r`.

**Status**: proved with the standard axioms only; no `sorry`; no new definition.
-/

namespace SafeAgents

open Pool

namespace GoalFree

variable {ι : Type} [Fintype ι]

/-! ### A choice -/

/-- a common factor of the weights comes out of the mean with its root.

* `ι`: the points, finitely many (implicit)
* `[Fintype ι]`: `ι` is finite
* `hp`, `hx`, `hc`: `∀ (i : ι), 0 ≤ p i`; `∀ (i : ι), 0 ≤ x i`; `0 ≤ c`
* `α`: the order (implicit)
* `p`, `x`: the weights and the numbers (implicit), with `hp`, `hx`: none is negative
* `c`: the factor (implicit), with `hc`: not negative

The result is the equation. -/
theorem meanOrder_weights {α : ℝ} {p x : ι → ℝ} (hp : ∀ i, 0 ≤ p i) (hx : ∀ i, 0 ≤ x i) {c : ℝ}
    (hc : 0 ≤ c) : meanOrder α (fun i => c * p i) x = c ^ (1 / α) * meanOrder α p x := by
  rw [meanOrder, meanOrder, ← Real.mul_rpow hc (meanOrder_sum_nonneg hp hx), Finset.mul_sum]
  simp only [mul_assoc]

/-- a common factor `c` of the weights of the plans multiplies the sum by `c^(ζ/α)`.

* `hS`, `hp`, `hc`: `S.Ok`; `∀ (i : S.menu.Opt), 0 ≤ p i`; `0 ≤ c`
* `α`, `ζ`, `r`: the order, the exponent and the discount rate (implicit)
* `S`: the situation (implicit), with `hS`: its laws hold
* `p`: the weights of the plans (implicit), with `hp`: none is negative
* `c`: the factor (implicit), with `hc`: not negative

The result is the equation. -/
theorem orderSum_weights {α ζ r : ℝ} {S : Situation} (hS : S.Ok) {p : S.menu.Opt → ℝ}
    (hp : ∀ i, 0 ≤ p i) {c : ℝ} (hc : 0 ≤ c) :
    orderSum α ζ r S (fun i => c * p i) = c ^ (ζ / α) * orderSum α ζ r S p := by
  rw [orderSum, orderSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [meanOrder_weights hp (fun i => law_nonneg hS y i) hc,
    show Real.exp (-(r * S.delay y)) * (c ^ (1 / α) * meanOrder α p fun i => S.menu.law i y)
      = c ^ (1 / α) * (Real.exp (-(r * S.delay y)) * meanOrder α p fun i => S.menu.law i y) by
        ring,
    Real.mul_rpow (Real.rpow_nonneg hc _) (orderTerm_nonneg hS hp y), ← Real.rpow_mul hc,
    show 1 / α * ζ = ζ / α by ring]
  ring

/-- a bound of the sum for weights that need not be a law.

* `hα`, `hζ`, `hS`, `hw`: `0 < α`; `0 < ζ`; `S.Ok`; `∀ (i : S.menu.Opt), 0 ≤ w i`
* `α`, `ζ`: the order and the exponent (implicit), with `hα`, `hζ`: positive
* `r`: the discount rate
* `S`: the situation (implicit), with `hS`: its laws hold
* `w`: the weights of the plans (implicit), with `hw`: none is negative

The result is the inequality. -/
theorem orderSum_weights_le {α ζ : ℝ} (hα : 0 < α) (hζ : 0 < ζ) (r : ℝ) {S : Situation}
    (hS : S.Ok) {w : S.menu.Opt → ℝ} (hw : ∀ i, 0 ≤ w i) :
    orderSum α ζ r S w ≤ (∑ i, w i) ^ (ζ / α) * orderValue α ζ r S := by
  have h0 : 0 ≤ ∑ i, w i := Finset.sum_nonneg fun i _ => hw i
  obtain ⟨p, hp, e⟩ : ∃ p : S.menu.Opt → ℝ, IsLaw p ∧ w = fun i => (∑ i, w i) * p i := by
    rcases h0.eq_or_lt with h | h
    · obtain ⟨p, hp⟩ := exists_law S.menu
      refine ⟨p, hp, funext fun i => ?_⟩
      rw [← h, zero_mul]
      exact (Finset.sum_eq_zero_iff_of_nonneg fun i _ => hw i).1 h.symm i (Finset.mem_univ i)
    · refine ⟨fun i => w i / ∑ i, w i, ⟨fun i => div_nonneg (hw i) h0, by
        rw [← Finset.sum_div, div_self h.ne']⟩, funext fun i => ?_⟩
      rw [mul_div_cancel₀ _ h.ne']
  have h1 := orderSum_weights (α := α) (ζ := ζ) (r := r) hS hp.1 h0
  rw [← e] at h1
  rw [h1]
  exact mul_le_mul_of_nonneg_left (orderSum_le hα hζ.le r hp) (Real.rpow_nonneg h0 _)

/-- over a choice between two situations the sums add up.

* `hα`: `0 < α`
* `α`, `ζ`: the order and the exponent (implicit), with `hα`: a positive order
* `r`: the discount rate
* `S`, `T`: the two situations
* `P`: the weights of the plans of both

The result is the equation. -/
theorem orderSum_choice {α ζ : ℝ} (hα : 0 < α) (r : ℝ) (S T : Situation)
    (P : S.menu.Opt ⊕ T.menu.Opt → ℝ) :
    orderSum α ζ r (S.choice T) P
      = orderSum α ζ r S (fun i => P (Sum.inl i)) + orderSum α ζ r T fun j => P (Sum.inr j) := by
  refine (Fintype.sum_sum_type _).trans (congrArg₂ (· + ·) ?_ ?_)
  · refine Finset.sum_congr rfl fun y _ => ?_
    have e : meanOrder α P (fun k => (S.menu.apart T.menu).law k (Sum.inl y))
        = meanOrder α (fun i => P (Sum.inl i)) fun i => S.menu.law i y := by
      refine congrArg (· ^ (1 / α)) ((Fintype.sum_sum_type _).trans ?_)
      refine (congrArg₂ (· + ·) rfl (Finset.sum_eq_zero fun j _ => ?_)).trans (add_zero _)
      show P (Sum.inr j) * (0 : ℝ) ^ α = 0
      rw [Real.zero_rpow hα.ne', mul_zero]
    exact congrArg (fun m => S.vol y ^ (1 - ζ) * (Real.exp (-(r * S.delay y)) * m) ^ ζ) e
  · refine Finset.sum_congr rfl fun z _ => ?_
    have e : meanOrder α P (fun k => (S.menu.apart T.menu).law k (Sum.inr z))
        = meanOrder α (fun j => P (Sum.inr j)) fun j => T.menu.law j z := by
      refine congrArg (· ^ (1 / α)) ((Fintype.sum_sum_type _).trans ?_)
      refine (congrArg₂ (· + ·) (Finset.sum_eq_zero fun i _ => ?_) rfl).trans (zero_add _)
      show P (Sum.inl i) * (0 : ℝ) ^ α = 0
      rw [Real.zero_rpow hα.ne', mul_zero]
    exact congrArg (fun m => T.vol z ^ (1 - ζ) * (Real.exp (-(r * T.delay z)) * m) ^ ζ) e

/-- the greatest value of `l^t A + m^t B` over shares `l + m = 1`, for `0 < t < 1`: it is
`(A^s + B^s)^(1/s)` with `s = 1 / (1 − t)`.

* `h0`, `h1`, `hs`, `hA`: `0 < t`; `t < 1`; `s = 1 / (1 - t)`; `0 < A`
* `hB`: `0 < B`
* `t`: the exponent of the shares (implicit), with `h0`, `h1`: between 0 and 1
* `s`: the number `1 / (1 − t)` (implicit), with `hs`: this equation
* `A`, `B`: the two factors (implicit), with `hA`, `hB`: positive

The result is the bound for all shares, and shares that attain it. -/
theorem share_max {t s A B : ℝ} (h0 : 0 < t) (h1 : t < 1) (hs : s = 1 / (1 - t)) (hA : 0 < A)
    (hB : 0 < B) :
    (∀ l m : ℝ, 0 ≤ l → 0 ≤ m → l + m = 1 →
      l ^ t * A + m ^ t * B ≤ (A ^ s + B ^ s) ^ (1 / s)) ∧
    (A ^ s / (A ^ s + B ^ s)) ^ t * A + (B ^ s / (A ^ s + B ^ s)) ^ t * B
      = (A ^ s + B ^ s) ^ (1 / s) := by
  have h2 : 0 < 1 - t := sub_pos.2 h1
  have s0 : 0 < s := by rw [hs]; exact one_div_pos.2 h2
  have hs' : 1 / s = 1 - t := by rw [hs, one_div_one_div]
  refine ⟨fun l m hl hm hlm => ?_, ?_⟩
  · have hpq : (1 / t).HolderConjugate s := by
      rw [Real.holderConjugate_iff]
      refine ⟨by rw [lt_div_iff₀ h0, one_mul]; exact h1, ?_⟩
      rw [one_div, inv_inv, ← one_div, hs']
      ring
    have h := Real.inner_le_Lp_mul_Lq_of_nonneg (s := (Finset.univ : Finset Bool))
      (f := fun b => bif b then l ^ t else m ^ t) (g := fun b => bif b then A else B) hpq
      (fun b _ => by cases b <;> simp only [Bool.cond_true, Bool.cond_false] <;> positivity)
      fun b _ => by cases b <;> simp only [Bool.cond_true, Bool.cond_false] <;> positivity
    simp only [Fintype.sum_bool, Bool.cond_true, Bool.cond_false] at h
    rw [← Real.rpow_mul hl, ← Real.rpow_mul hm, mul_one_div_cancel h0.ne', Real.rpow_one,
      Real.rpow_one, hlm, Real.one_rpow, one_mul] at h
    exact h
  · have hAs := Real.rpow_pos_of_pos hA s
    have hBs := Real.rpow_pos_of_pos hB s
    have hD : 0 < A ^ s + B ^ s := add_pos hAs hBs
    have st : s * t + 1 = s := by
      rw [hs]
      field_simp
      ring
    have e : ∀ C : ℝ, 0 < C → (C ^ s / (A ^ s + B ^ s)) ^ t * C = C ^ s / (A ^ s + B ^ s) ^ t :=
      fun C hC => by
        rw [Real.div_rpow (Real.rpow_nonneg hC.le _) hD.le, ← Real.rpow_mul hC.le,
          div_mul_eq_mul_div]
        nth_rewrite 2 [← Real.rpow_one C]
        rw [← Real.rpow_add hC, st]
    rw [e A hA, e B hB, ← add_div, hs', Real.rpow_sub hD, Real.rpow_one]

/-- over a choice between two situations a power of the greatest sums adds up.

* `hζ`, `hα`, `hS`, `hT`: `0 < ζ`; `ζ < α`; `S.Ok`; `T.Ok`
* `α`, `ζ`: the order and the exponent (implicit), with `hζ`: a positive exponent, `hα`: smaller
  than the order
* `r`: the discount rate
* `S`, `T`: the two situations (implicit), with `hS`, `hT`: their laws hold

The result is the equation. -/
theorem orderValue_choice {α ζ : ℝ} (hζ : 0 < ζ) (hα : ζ < α) (r : ℝ) {S T : Situation}
    (hS : S.Ok) (hT : T.Ok) :
    orderValue α ζ r (S.choice T) ^ (α / (α - ζ))
      = orderValue α ζ r S ^ (α / (α - ζ)) + orderValue α ζ r T ^ (α / (α - ζ)) := by
  have h0 : 0 < α := hζ.trans hα
  have hd : 0 < α - ζ := sub_pos.2 hα
  have hA := orderValue_pos h0 hζ.le r hS
  have hB := orderValue_pos h0 hζ.le r hT
  have hs : α / (α - ζ) = 1 / (1 - ζ / α) := by
    field_simp
  obtain ⟨hle, heq⟩ := share_max (div_pos hζ h0) ((div_lt_one h0).2 hα) hs hA hB
  have s0 : 0 < α / (α - ζ) := div_pos h0 hd
  have hAs := Real.rpow_pos_of_pos hA (α / (α - ζ))
  have hBs := Real.rpow_pos_of_pos hB (α / (α - ζ))
  have hD := add_pos hAs hBs
  have key : orderValue α ζ r (S.choice T) = (orderValue α ζ r S ^ (α / (α - ζ))
      + orderValue α ζ r T ^ (α / (α - ζ))) ^ (1 / (α / (α - ζ))) := by
    apply le_antisymm
    · refine orderValue_le α ζ r fun (P : S.menu.Opt ⊕ T.menu.Opt → ℝ) hP => ?_
      have h1 : ∑ i, P (Sum.inl i) + ∑ j, P (Sum.inr j) = 1 :=
        (Fintype.sum_sum_type P).symm.trans hP.2
      rw [orderSum_choice h0]
      exact (add_le_add (orderSum_weights_le h0 hζ r hS fun i => hP.1 _)
        (orderSum_weights_le h0 hζ r hT fun j => hP.1 _)).trans
          (hle _ _ (Finset.sum_nonneg fun i _ => hP.1 _) (Finset.sum_nonneg fun j _ => hP.1 _) h1)
    · obtain ⟨p, hp, ep⟩ := exists_orderValue h0 hζ.le r S
      obtain ⟨q, hq, eq⟩ := exists_orderValue h0 hζ.le r T
      obtain ⟨l, hl⟩ : ∃ l, l = orderValue α ζ r S ^ (α / (α - ζ))
        / (orderValue α ζ r S ^ (α / (α - ζ)) + orderValue α ζ r T ^ (α / (α - ζ))) := ⟨_, rfl⟩
      obtain ⟨m, hm⟩ : ∃ m, m = orderValue α ζ r T ^ (α / (α - ζ))
        / (orderValue α ζ r S ^ (α / (α - ζ)) + orderValue α ζ r T ^ (α / (α - ζ))) := ⟨_, rfl⟩
      have l0 : 0 ≤ l := by rw [hl]; positivity
      have m0 : 0 ≤ m := by rw [hm]; positivity
      have h1 : l + m = 1 := by rw [hl, hm, ← add_div, div_self hD.ne']
      rw [← hl, ← hm] at heq
      rw [← heq]
      have hP : IsLaw (Sum.elim (fun i => l * p i) fun j => m * q j) :=
        ⟨fun k => by
          rcases k with i | j
          · exact mul_nonneg l0 (hp.1 i)
          · exact mul_nonneg m0 (hq.1 j), by
          rw [Fintype.sum_sum_type]
          simp only [Sum.elim_inl, Sum.elim_inr, ← Finset.mul_sum, hp.2, hq.2, mul_one, h1]⟩
      refine le_trans (le_of_eq ?_) (orderSum_le h0 hζ.le r (S := S.choice T) hP)
      rw [orderSum_choice h0 r S T]
      simp only [Sum.elim_inl, Sum.elim_inr]
      rw [orderSum_weights hS hp.1 l0, orderSum_weights hT hq.1 m0, ep, eq]
  rw [key, ← Real.rpow_mul hD.le, one_div_mul_cancel s0.ne', Real.rpow_one]

end GoalFree

end SafeAgents
