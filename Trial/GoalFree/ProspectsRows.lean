import Trial.GoalFree.OrdersChoice

/-!
# Sums over rows of chances that need not add up to 1 (trial, for review)

A device for `Trial/GoalFree/ProspectsFamily.lean`. In `Orders.lean` each plan of a situation has a
law on the outcomes. For random times and plans that may fail each plan has a row of numbers in its
place, the discounted chances of the outcomes. This file has the rules for the sums

`∑_y v_y^(1−z) (∑_i w_i x_i(y)^α)^(z/α)` (`rowSum α z v x w`)

for finitely many rows `x_i` of numbers that are not negative, with the weights `w_i`: a change of
the outcomes that nobody steers does not raise them (`rowSum_noise_le`), and the rules for two
matters one after the other (`rowSum_andThen`, `rowSum_prod`) and for a lot that is seen
(`rowSum_lot`).

**Status**: proved with the standard axioms only; no `sorry`. New definition: `rowSum`, a device of
the proof.
-/

namespace SafeAgents

open Pool

namespace GoalFree

variable {ι κ Ω Ω' : Type} [Fintype ι] [Fintype κ] [Fintype Ω] [Fintype Ω']

/-- the sum `∑_y v_y^(1−z) (∑_i w_i x_i(y)^α)^(z/α)` over the outcomes.

* `ι`, `Ω`: the rows, finitely many; the outcomes, finitely many (implicit)
* `[Fintype ι]`, `[Fintype Ω]`: `ι` is finite; `Ω` is finite
* `α`: the order of the mean over the rows
* `z`: the exponent of the chances
* `v`: the volumes of the outcomes
* `x`: the rows
* `w`: their weights

The result is a real. -/
noncomputable def rowSum (α z : ℝ) (v : Ω → ℝ) (x : ι → Ω → ℝ) (w : ι → ℝ) : ℝ :=
  ∑ y, v y ^ (1 - z) * meanOrder α w (fun i => x i y) ^ z

variable {α z : ℝ} {v : Ω → ℝ} {x : ι → Ω → ℝ} {w : ι → ℝ}

/-- the sum is not negative.

* `ι`, `Ω`: the rows, finitely many; the outcomes, finitely many (implicit)
* `[Fintype ι]`, `[Fintype Ω]`: `ι` is finite; `Ω` is finite
* `α`: the order of the mean over the rows (implicit)
* `z`: the exponent of the chances (implicit)
* `v`: the volumes of the outcomes (implicit)
* `x`: the rows (implicit)
* `w`: an element of `ι → ℝ`
* `hv`, `hx`, `hw`: `∀ (y : Ω), 0 < v y`; `∀ (i : ι) (y : Ω), 0 ≤ x i y`; `∀ (i : ι), 0 ≤ w i`
* `α`, `z`, `v`, `x`, `w` (implicit), with `hv`: positive volumes, `hx`, `hw`: no negative numbers

The result is the inequality. -/
theorem rowSum_nonneg (hv : ∀ y, 0 < v y) (hx : ∀ i y, 0 ≤ x i y) (hw : ∀ i, 0 ≤ w i) :
    0 ≤ rowSum α z v x w :=
  Finset.sum_nonneg fun y _ => mul_nonneg (Real.rpow_nonneg (hv y).le _)
    (Real.rpow_nonneg (meanOrder_nonneg hw fun i => hx i y) _)

/-- the sum reads the rows only through the sums `∑_i w_i x_i(y)^α`, and grows with them.

* `ι`, `κ`, `Ω`: the rows, finitely many; the indices of the second family; the outcomes, finitely
  many (implicit)
* `[Fintype ι]`, `[Fintype κ]`, `[Fintype Ω]`: `ι` is finite; `κ` is finite; `Ω` is finite
* `α`: the order of the mean over the rows (implicit)
* `z`: the exponent of the chances (implicit)
* `v`: the volumes of the outcomes (implicit)
* `x`: the rows (implicit)
* `w`: an element of `ι → ℝ`
* `hα`, `hz`, `hv`, `hx`: `0 < α`; `0 ≤ z`; `∀ (y : Ω), 0 < v y`; `∀ (i : ι) (y : Ω), 0 ≤ x i y`
* `hw`: `∀ (i : ι), 0 ≤ w i`
* `α`, `z` (implicit), with `hα`: positive, `hz`: not negative
* `v`, `x`, `w` (implicit), with `hv`: positive volumes, `hx`, `hw`: no negative numbers
* `x'`, `w'`: other rows and weights (implicit)
* `h`: the comparison for each outcome

The result is the inequality. -/
theorem rowSum_le_of (hα : 0 < α) (hz : 0 ≤ z) (hv : ∀ y, 0 < v y) (hx : ∀ i y, 0 ≤ x i y)
    (hw : ∀ i, 0 ≤ w i) {x' : κ → Ω → ℝ} {w' : κ → ℝ}
    (h : ∀ y, ∑ i, w i * x i y ^ α ≤ ∑ j, w' j * x' j y ^ α) :
    rowSum α z v x w ≤ rowSum α z v x' w' :=
  Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
    (meanOrder_nonneg hw fun i => hx i y) (Real.rpow_le_rpow
      (meanOrder_sum_nonneg hw fun i => hx i y) (h y) (one_div_pos.2 hα).le) hz)
    (Real.rpow_nonneg (hv y).le _)

/-- a common factor of the rows comes out with the exponent `z`.

* `ι`, `Ω`: the rows, finitely many; the outcomes, finitely many (implicit)
* `[Fintype ι]`, `[Fintype Ω]`: `ι` is finite; `Ω` is finite
* `α`: the order of the mean over the rows (implicit)
* `z`: the exponent of the chances (implicit)
* `v`: the volumes of the outcomes (implicit)
* `x`: the rows (implicit)
* `w`: an element of `ι → ℝ`
* `hα`, `hx`, `hw`, `hc`: `0 < α`; `∀ (i : ι) (y : Ω), 0 ≤ x i y`; `∀ (i : ι), 0 ≤ w i`; `0 ≤ c`
* `α`, `z`, `v`, `x`, `w` (implicit), with `hα`: a positive order, `hx`, `hw`: no negative numbers
* `c`: the factor (implicit), with `hc`: not negative

The result is the equation. -/
theorem rowSum_smul (hα : 0 < α) (hx : ∀ i y, 0 ≤ x i y) (hw : ∀ i, 0 ≤ w i) {c : ℝ} (hc : 0 ≤ c) :
    rowSum α z v (fun i y => c * x i y) w = c ^ z * rowSum α z v x w := by
  rw [rowSum, rowSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [meanOrder_smul hα hw (fun i => hx i y) hc,
    Real.mul_rpow hc (meanOrder_nonneg hw fun i => hx i y)]
  ring

/-- a common factor of the weights comes out with the exponent `z/α`.

* `ι`, `Ω`: the rows, finitely many; the outcomes, finitely many (implicit)
* `[Fintype ι]`, `[Fintype Ω]`: `ι` is finite; `Ω` is finite
* `α`: the order of the mean over the rows (implicit)
* `z`: the exponent of the chances (implicit)
* `v`: the volumes of the outcomes (implicit)
* `x`: the rows (implicit)
* `w`: an element of `ι → ℝ`
* `hx`, `hw`, `hc`: `∀ (i : ι) (y : Ω), 0 ≤ x i y`; `∀ (i : ι), 0 ≤ w i`; `0 ≤ c`
* `α`, `z`, `v`, `x`, `w` (implicit), with `hx`, `hw`: no negative numbers
* `c`: the factor (implicit), with `hc`: not negative

The result is the equation. -/
theorem rowSum_weights (hx : ∀ i y, 0 ≤ x i y) (hw : ∀ i, 0 ≤ w i) {c : ℝ} (hc : 0 ≤ c) :
    rowSum α z v x (fun i => c * w i) = c ^ (z / α) * rowSum α z v x w := by
  rw [rowSum, rowSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [meanOrder_weights hw (fun i => hx i y) hc, Real.mul_rpow (Real.rpow_nonneg hc _)
    (meanOrder_nonneg hw fun i => hx i y), ← Real.rpow_mul hc, show 1 / α * z = z / α by ring]
  ring

/-- **a change of the outcomes that nobody steers does not raise the sum.**

* `ι`, `Ω`, `Ω'`: the rows, finitely many; the outcomes, finitely many; the new outcomes (implicit)
* `[Fintype ι]`, `[Fintype Ω]`, `[Fintype Ω']`: `ι` is finite; `Ω` is finite; `Ω'` is finite
* `α`: the order of the mean over the rows (implicit)
* `z`: the exponent of the chances (implicit)
* `v`: the volumes of the outcomes (implicit)
* `x`: the rows (implicit)
* `w`: an element of `ι → ℝ`
* `hα`, `hz`, `hv`, `hx`: `1 ≤ α`; `1 ≤ z`; `∀ (y : Ω), 0 < v y`; `∀ (i : ι) (y : Ω), 0 ≤ x i y`
* `hw`, `hk`: `∀ (i : ι), 0 ≤ w i`; `Pool.IsChannel k`
* `α`, `z` (implicit), with `hα`, `hz`: at least 1
* `v`, `x`, `w` (implicit), with `hv`: positive volumes, `hx`, `hw`: no negative numbers
* `k`: the chances of the new outcomes after each old one (implicit), with `hk`: laws

The result is the inequality. -/
theorem rowSum_noise_le (hα : 1 ≤ α) (hz : 1 ≤ z) (hv : ∀ y, 0 < v y) (hx : ∀ i y, 0 ≤ x i y)
    (hw : ∀ i, 0 ≤ w i) {k : Ω → Ω' → ℝ} (hk : IsChannel k) :
    rowSum α z (through k v) (fun i t => ∑ y, k y t * x i y) w ≤ rowSum α z v x w := by
  have h0 : 0 < α := one_pos.trans_le hα
  have h1 : ∀ t, meanOrder α w (fun i => ∑ y, k y t * x i y)
      ≤ ∑ y, k y t * meanOrder α w fun i => x i y := fun t => by
    refine (meanOrder_sum_le Finset.univ hα hw (g := fun y i => k y t * x i y)
      fun y i => mul_nonneg (hk.1 y t) (hx i y)).trans (le_of_eq ?_)
    exact Finset.sum_congr rfl fun y _ => meanOrder_smul h0 hw (fun i => hx i y) (hk.1 y t)
  have h2 : ∀ t, through k v t ^ (1 - z) * meanOrder α w (fun i => ∑ y, k y t * x i y) ^ z
      ≤ ∑ y, k y t * (v y ^ (1 - z) * meanOrder α w (fun i => x i y) ^ z) := fun t => by
    have h3 := volume_jensen Finset.univ hz (a := fun y => k y t) (v := v)
      (c := fun y => meanOrder α w fun i => x i y) (fun y _ => hk.1 y t) (fun y _ => hv y)
      fun y _ => meanOrder_nonneg hw fun i => hx i y
    have h4 : through k v t = ∑ y, k y t * v y := Finset.sum_congr rfl fun y _ => mul_comm _ _
    refine (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (meanOrder_nonneg hw fun i =>
      Finset.sum_nonneg fun y _ => mul_nonneg (hk.1 y t) (hx i y)) (h1 t) (zero_le_one.trans hz))
      (Real.rpow_nonneg (through_nonneg hk.1 hv t) _)).trans ?_
    rw [h4]
    exact h3
  refine (Finset.sum_le_sum fun t _ => h2 t).trans (le_of_eq ?_)
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun y _ => by rw [← Finset.sum_mul, hk.2, one_mul]

/-- Jensen's inequality for weights that add up to at most 1.

* `ι`: the rows, finitely many (implicit)
* `[Fintype ι]`: `ι` is finite
* `α`: the order of the mean over the rows (implicit)
* `hα`, `h0`, `h1`, `ht`: `1 ≤ α`; `∀ (i : ι), 0 ≤ q i`; `∑ i, q i ≤ 1`; `∀ (i : ι), 0 ≤ t i`
* `α` (implicit), with `hα`: at least 1
* `q`: the weights (implicit), with `h0`: not negative, `h1`: of sum at most 1
* `t`: the numbers (implicit), with `ht`: not negative

The result is the inequality. -/
theorem sub_jensen (hα : 1 ≤ α) {q t : ι → ℝ} (h0 : ∀ i, 0 ≤ q i) (h1 : ∑ i, q i ≤ 1)
    (ht : ∀ i, 0 ≤ t i) : (∑ i, q i * t i) ^ α ≤ ∑ i, q i * t i ^ α := by
  have h := Real.rpow_arith_mean_le_arith_mean_rpow (Finset.univ : Finset (Option ι))
    (fun j => j.elim (1 - ∑ i, q i) q) (fun j => j.elim 0 t)
    (fun j _ => by cases j; exacts [sub_nonneg.2 h1, h0 _])
    (by rw [Fintype.sum_option]; exact sub_add_cancel _ _)
    (fun j _ => by cases j; exacts [le_rfl, ht _]) hα
  rw [Fintype.sum_option, Fintype.sum_option] at h
  simpa only [Option.elim_none, Option.elim_some, mul_zero, zero_add,
    Real.zero_rpow (one_pos.trans_le hα).ne'] using h

/-! ### One after the other, and a lot that is seen -/

/-- weights that are not negative are a multiple of a law.

* `ι`: the rows, finitely many (implicit)
* `[Fintype ι]`, `[Nonempty ι]`: `ι` is finite; `ι` is not empty
* `hu`: `∀ (i : ι), 0 ≤ u i`
* `u`: the weights (implicit), with `hu`: not negative, on a set that is not empty

The result is the law. -/
theorem exists_share [Nonempty ι] {u : ι → ℝ} (hu : ∀ i, 0 ≤ u i) :
    ∃ q : ι → ℝ, IsLaw q ∧ ∀ i, u i = (∑ i, u i) * q i := by
  have h0 : 0 ≤ ∑ i, u i := Finset.sum_nonneg fun i _ => hu i
  rcases h0.eq_or_lt with h | h
  · obtain ⟨q⟩ := exists_law (Menu.mk ι fun _ (_ : Unit) => (1 : ℝ))
    exact ⟨q.1, q.2, fun i => by
      rw [← h, zero_mul]
      exact (Finset.sum_eq_zero_iff_of_nonneg fun i _ => hu i).1 h.symm i (Finset.mem_univ i)⟩
  · exact ⟨fun i => u i / ∑ i, u i, ⟨fun i => div_nonneg (hu i) h0, by
      rw [← Finset.sum_div, div_self h.ne']⟩, fun i => (mul_div_cancel₀ _ h.ne').symm⟩

/-- **two matters, one after the other**: the sum for both is at most a sum for the first one times
a bound for the second one.

* `ι`, `Ω`, `Ω'`: the rows, finitely many; the outcomes, finitely many; the new outcomes (implicit)
* `[Fintype ι]`, `[Fintype Ω]`, `[Fintype Ω']`: `ι` is finite; `Ω` is finite; `Ω'` is finite
* `α`: the order of the mean over the rows (implicit)
* `z`: the exponent of the chances (implicit)
* `v`: the volumes of the outcomes (implicit)
* `x`: the rows (implicit)
* `w`: an element of `ι → ℝ`
* `v'`: a number for each new outcome (implicit)
* `x'`: an element of `ι → Ω → Ω' → ℝ`
* `hv`, `hx`, `hw`, `hv'`: `∀ (y : Ω), 0 < v y`; `∀ (i : ι) (y : Ω), 0 ≤ x i y`; `GoalFree.IsLaw w`;
  `∀ (t : Ω'), 0 < v' t`
* `hx'`: `∀ (i : ι) (y : Ω) (t : Ω'), 0 ≤ x' i y t`
* `h`: `∀ (y : Ω) (q : ι → ℝ), GoalFree.IsLaw q → GoalFree.rowSum α z v' (fun i ↦ x' i y) q ≤ b`
* `α`, `z` (implicit)
* `v`, `x`, `w` (implicit): the first matter, with `hv`: positive volumes, `hx`: no negative
  numbers, `hw`: a law
* `v'`, `x'` (implicit): the second one after each outcome of the first, with `hv'`, `hx'`
* `b`: the bound (implicit), with `h`: for all weights that are a law

The result is the inequality. -/
theorem rowSum_andThen (hv : ∀ y, 0 < v y) (hx : ∀ i y, 0 ≤ x i y)
    (hw : IsLaw w) {v' : Ω' → ℝ} {x' : ι → Ω → Ω' → ℝ} (hv' : ∀ t, 0 < v' t)
    (hx' : ∀ i y t, 0 ≤ x' i y t) {b : ℝ}
    (h : ∀ (y : Ω) (q : ι → ℝ), IsLaw q → rowSum α z v' (fun i => x' i y) q ≤ b) :
    rowSum α z (fun p : Ω × Ω' => v p.1 * v' p.2) (fun i p => x i p.1 * x' i p.1 p.2) w
      ≤ rowSum α z v x w * b := by
  have : Nonempty ι := by
    by_contra h0
    rw [not_nonempty_iff] at h0
    exact zero_ne_one ((Finset.sum_of_isEmpty (f := w) Finset.univ).symm.trans hw.2)
  rw [rowSum, Fintype.sum_prod_type, rowSum, Finset.sum_mul]
  refine Finset.sum_le_sum fun y _ => ?_
  obtain ⟨q, hq, e⟩ := exists_share (u := fun i => w i * x i y ^ α)
    fun i => mul_nonneg (hw.1 i) (Real.rpow_nonneg (hx i y) _)
  have hA := meanOrder_sum_nonneg (α := α) hw.1 fun i => hx i y
  have e1 : ∀ t, meanOrder α w (fun i => x i y * x' i y t)
      = meanOrder α w (fun i => x i y) * meanOrder α q fun i => x' i y t := fun t => by
    rw [meanOrder, meanOrder, meanOrder, ← Real.mul_rpow hA
      (meanOrder_sum_nonneg hq.1 fun i => hx' i y t), Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Real.mul_rpow (hx i y) (hx' i y t), ← mul_assoc, e i, mul_assoc]
  have m0 := meanOrder_nonneg (α := α) hw.1 fun i => hx i y
  calc ∑ t, (v y * v' t) ^ (1 - z) * meanOrder α w (fun i => x i y * x' i y t) ^ z
      = v y ^ (1 - z) * meanOrder α w (fun i => x i y) ^ z * rowSum α z v' (fun i => x' i y) q := by
        rw [rowSum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [e1, Real.mul_rpow (hv y).le (hv' t).le,
          Real.mul_rpow m0 (meanOrder_nonneg hq.1 fun i => hx' i y t)]
        ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (h y q hq)
        (mul_nonneg (Real.rpow_nonneg (hv y).le _) (Real.rpow_nonneg m0 _))

/-- if the rows for two matters are drawn independently, the sums multiply.

* `ι`, `κ`, `Ω`, `Ω'`: the rows, finitely many; the indices of the second family; the outcomes,
  finitely many; the new outcomes (implicit)
* `[Fintype ι]`, `[Fintype κ]`, `[Fintype Ω]`, `[Fintype Ω']`: `ι` is finite; `κ` is finite; `Ω` is
  finite; `Ω'` is finite
* `α`: the order of the mean over the rows (implicit)
* `z`: the exponent of the chances (implicit)
* `v`: the volumes of the outcomes (implicit)
* `x`: the rows (implicit)
* `w`: an element of `ι → ℝ`
* `v'`: a number for each new outcome (implicit)
* `x'`: an element of `κ → Ω' → ℝ`
* `w'`: a number for each index (implicit)
* `hv`, `hx`, `hw`, `hv'`: `∀ (y : Ω), 0 < v y`; `∀ (i : ι) (y : Ω), 0 ≤ x i y`; `∀ (i : ι), 0 ≤ w
  i`; `∀ (t : Ω'), 0 < v' t`
* `hx'`, `hw'`: `∀ (j : κ) (t : Ω'), 0 ≤ x' j t`; `∀ (j : κ), 0 ≤ w' j`
* `α`, `z` (implicit)
* `v`, `x`, `w` (implicit): the first matter, with `hv`: positive volumes, `hx`, `hw`: no negative
  numbers
* `v'`, `x'`, `w'` (implicit): the second one, with `hv'`, `hx'`, `hw'`

The result is the equation. -/
theorem rowSum_prod (hv : ∀ y, 0 < v y) (hx : ∀ i y, 0 ≤ x i y) (hw : ∀ i, 0 ≤ w i) {v' : Ω' → ℝ}
    {x' : κ → Ω' → ℝ} {w' : κ → ℝ} (hv' : ∀ t, 0 < v' t) (hx' : ∀ j t, 0 ≤ x' j t)
    (hw' : ∀ j, 0 ≤ w' j) :
    rowSum α z (fun p : Ω × Ω' => v p.1 * v' p.2) (fun (i : ι × κ) p => x i.1 p.1 * x' i.2 p.2)
      (fun i => w i.1 * w' i.2) = rowSum α z v x w * rowSum α z v' x' w' := by
  have e : ∀ y t, meanOrder α (fun i : ι × κ => w i.1 * w' i.2) (fun i => x i.1 y * x' i.2 t)
      = meanOrder α w (fun i => x i y) * meanOrder α w' fun j => x' j t := fun y t => by
    rw [meanOrder, meanOrder, meanOrder, ← Real.mul_rpow (meanOrder_sum_nonneg hw fun i => hx i y)
      (meanOrder_sum_nonneg hw' fun j => hx' j t), Fintype.sum_prod_type, Finset.sum_mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [Real.mul_rpow (hx i y) (hx' j t)]
    ring
  rw [rowSum, Fintype.sum_prod_type, rowSum, rowSum, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun t _ => ?_
  rw [e, Real.mul_rpow (hv y).le (hv' t).le, Real.mul_rpow (meanOrder_nonneg hw fun i => hx i y)
    (meanOrder_nonneg hw' fun j => hx' j t)]
  ring

/-- **after a lot that is seen the sum is the mean of the sums.**

* `ι`, `O`: the rows, finitely many; the outcomes for each result of the lot (implicit)
* `[Fintype ι]`, `[Fintype C]`, `[(c : C) → Fintype (O c)]`: `ι` is finite; `C` is finite; each `O
  c` is finite
* `α`: the order of the mean over the rows (implicit)
* `z`: the exponent of the chances (implicit)
* `hα`, `hw`, `h0`, `hu`: `0 < α`; `∀ (i : ι), 0 ≤ w i`; `∀ (c : C), 0 < γ c`; `∀ (c : C) (y : O c),
  0 < u c y`
* `ht`: `∀ (i : ι) (c : C) (y : O c), 0 ≤ t i c y`
* `C`: the results of the lot, finitely many (implicit), with their outcomes `O`
* `γ`: the chances of the results (implicit), with `h0`: positive
* `u`, `t`: the volumes and the rows after each result (implicit), with `hu`: positive volumes,
  `ht`: no negative numbers
* `w`: the weights of the rows (implicit), with `hα`: a positive order, `hw`: no negative numbers

The result is the equation. -/
theorem rowSum_lot (hα : 0 < α) (hw : ∀ i, 0 ≤ w i) {C : Type} [Fintype C] {O : C → Type}
    [∀ c, Fintype (O c)] {γ : C → ℝ} (h0 : ∀ c, 0 < γ c) {u : ∀ c, O c → ℝ}
    (hu : ∀ c y, 0 < u c y) {t : ι → ∀ c, O c → ℝ} (ht : ∀ i c y, 0 ≤ t i c y) :
    rowSum α z (fun p : Σ c, O c => γ p.1 * u p.1 p.2) (fun i p => γ p.1 * t i p.1 p.2) w
      = ∑ c, γ c * rowSum α z (u c) (fun i => t i c) w := by
  rw [rowSum, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [rowSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  have e : γ c ^ (1 - z) * γ c ^ z = γ c := by
    rw [← Real.rpow_add (h0 c), sub_add_cancel, Real.rpow_one]
  show (γ c * u c y) ^ (1 - z) * meanOrder α w (fun i => γ c * t i c y) ^ z = _
  rw [meanOrder_smul hα hw (fun i => ht i c y) (h0 c).le, Real.mul_rpow (h0 c).le (hu c y).le,
    Real.mul_rpow (h0 c).le (meanOrder_nonneg hw fun i => ht i c y)]
  linear_combination (u c y ^ (1 - z) * meanOrder α w (fun i => t i c y) ^ z) * e

end GoalFree

end SafeAgents
