import SafeAgents.Steer.Strategic
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# List lemmas for steerability in the strategic setting (plan task 4.5, part (A))

Devices of the proofs in `SafeAgents/Steer/StrategicProps.lean`; nothing here carries a modelling
choice.

* **Folds.**  `maxD` and `minD` (`SafeAgents/Steer/Strategic.lean`) are attained on a non-empty list
  (`maxD_attained`, `minD_attained`) and bound its members (`member_le_maxD`, `minD_le_member`).
* **Excesses over 1.**  For values `a ≥ 1` the number `1 + ∑ (a − 1)` is at least every `a`
  (`le_one_add_sum_sub_one`), at most their product (`one_add_sum_sub_one_le_prod`) and at most
  `n · b` for a common bound `b` of the `n ≥ 1` values (`one_add_sum_sub_one_le_mul`); the sum is
  0 iff every value is 1 (`sum_sub_one_eq_zero_iff`).
* **Superadditivity.**  `a^n + b^n − 1 ≤ (a + b − 1)^n` for `a, b ≥ 1` and natural `n`
  (`pow_add_pow_sub_one_le`), and the same for a real exponent `≥ 1`
  (`rpow_add_rpow_sub_one_le`, by convexity); `one_add_sum_map_sub_one_le` carries such an
  inequality from two values to a list.
* **Replacing members.**  `sum_map_set` and `getD_mem_of_lt`; `rpow_transfer_lt` is the strict
  inequality behind (sP6).
-/

namespace SafeAgents

namespace Steerability

variable {K : Type}

/-! ### Folds of `max` and `min` -/

section Folds

variable [LinearOrder K]

/-- the fold of `max` from `a` over `l` is a member of `a :: l`.

* `K`: the values
* `[LinearOrder K]`: the order that `max` reads
* `a`: the start value
* `l`: the list

The result is `l.foldl max a ∈ a :: l`. -/
theorem foldl_max_mem (a : K) (l : List K) : l.foldl max a ∈ a :: l := by
  induction l generalizing a with
  | nil => exact List.mem_cons_self
  | cons b l ih =>
    rw [List.foldl_cons]
    rcases List.mem_cons.1 (ih (max a b)) with h | h
    · rw [h]
      rcases max_choice a b with h' | h' <;> rw [h'] <;> simp
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)

/-- every member of `a :: l` is at most the fold of `max` from `a` over `l`.

* `x`: a number
* `K`: the values
* `[LinearOrder K]`: the order that `max` reads
* `a`: the start value
* `l`: the list

The result is `x ≤ l.foldl max a` for every member `x` of `a :: l`. -/
theorem le_foldl_max_of_mem_cons (a : K) (l : List K) : ∀ x ∈ a :: l, x ≤ l.foldl max a := by
  induction l generalizing a with
  | nil =>
    intro x hx
    exact (List.mem_singleton.1 hx).le
  | cons b l ih =>
    intro x hx
    rw [List.foldl_cons]
    have h0 : max a b ≤ l.foldl max (max a b) := ih (max a b) _ List.mem_cons_self
    rcases List.mem_cons.1 hx with rfl | hx
    · exact (le_max_left _ _).trans h0
    rcases List.mem_cons.1 hx with rfl | hx
    · exact (le_max_right _ _).trans h0
    · exact ih (max a b) x (List.mem_cons_of_mem _ hx)

/-- the maximum of a non-empty list is a member of it.

* `K`: the values
* `[LinearOrder K]`: the order that `max` reads
* `d`: the value for the empty list (not used)
* `l`: the list
* `hne`: the hypothesis `l ≠ []`

The result is `maxD d l ∈ l`. -/
theorem maxD_attained (d : K) (l : List K) (hne : l ≠ []) : maxD d l ∈ l := by
  cases l with
  | nil => exact absurd rfl hne
  | cons a l => exact foldl_max_mem a l

/-- the maximum of a list is at least every member.

* `x`: a number
* `K`: the values
* `[LinearOrder K]`: the order that `max` reads
* `d`: the value for the empty list
* `l`: the list

The result is `x ≤ maxD d l` for every member `x` of `l`. -/
theorem member_le_maxD (d : K) (l : List K) : ∀ x ∈ l, x ≤ maxD d l := by
  cases l with
  | nil => intro x hx; exact absurd hx List.not_mem_nil
  | cons a l => exact le_foldl_max_of_mem_cons a l

/-- the minimum of a non-empty list is a member of it.

* `K`: the values
* `[LinearOrder K]`: the order that `min` reads
* `d`: the value for the empty list (not used)
* `l`: the list
* `hne`: the hypothesis `l ≠ []`

The result is `minD d l ∈ l`. -/
theorem minD_attained (d : K) (l : List K) (hne : l ≠ []) : minD d l ∈ l := by
  cases l with
  | nil => exact absurd rfl hne
  | cons a l => exact foldl_max_mem (K := Kᵒᵈ) a l

/-- the minimum of a list is at most every member.

* `x`: a number
* `K`: the values
* `[LinearOrder K]`: the order that `min` reads
* `d`: the value for the empty list
* `l`: the list

The result is `minD d l ≤ x` for every member `x` of `l`. -/
theorem minD_le_member (d : K) (l : List K) : ∀ x ∈ l, minD d l ≤ x := by
  cases l with
  | nil => intro x hx; exact absurd hx List.not_mem_nil
  | cons a l => exact le_foldl_max_of_mem_cons (K := Kᵒᵈ) a l

end Folds

/-! ### Sums of excesses over 1 -/

section Excess

variable [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- a sum of `n` values, each at most `b`, is at most `n · b`.

* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars form an ordered field
* `l`: the values
* `b`: the bound
* `h`: the hypothesis that every value is at most `b`

The result is `∑ a ≤ n · b`, for `n` the length of `l`. -/
theorem sum_le_length_mul (l : List K) (b : K) (h : ∀ a ∈ l, a ≤ b) :
    l.sum ≤ l.length * b := by
  rw [← nsmul_eq_mul]
  exact List.sum_le_length_nsmul l b h

/-- the excesses of values `≥ 1` have a non-negative sum.

* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars form an ordered field
* `l`: the values
* `h`: the hypothesis that every value is `≥ 1`

The result is `0 ≤ ∑ (a − 1)`. -/
theorem sum_sub_one_nonneg (l : List K) (h : ∀ a ∈ l, 1 ≤ a) :
    0 ≤ (l.map fun a => a - 1).sum :=
  List.sum_nonneg fun y hy => by
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hy
    exact sub_nonneg.2 (h a ha)

/-- the excesses of values `≥ 1` have the sum 0 iff every value is 1.

* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars form an ordered field
* `l`: the values
* `h`: the hypothesis that every value is `≥ 1`

The result is `∑ (a − 1) = 0 ↔ ∀ a ∈ l, a = 1`. -/
theorem sum_sub_one_eq_zero_iff (l : List K) (h : ∀ a ∈ l, 1 ≤ a) :
    (l.map fun a => a - 1).sum = 0 ↔ ∀ a ∈ l, a = 1 := by
  constructor
  · intro h0 a ha
    refine sub_eq_zero.1 (List.all_zero_of_le_zero_le_of_sum_eq_zero (fun y hy => ?_) h0
      (List.mem_map.2 ⟨a, ha, rfl⟩))
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hy
    exact sub_nonneg.2 (h b hb)
  · intro h1
    have hmap : (l.map fun a => a - 1) = l.map fun _ => (0 : K) :=
      List.map_congr_left fun a ha => by rw [h1 a ha, sub_self]
    rw [hmap]
    simp

/-- each of the values `≥ 1` is at most 1 plus the sum of the excesses.

* `a`: the start value
* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars form an ordered field
* `l`: the values
* `h`: the hypothesis that every value is `≥ 1`

The result is `a ≤ 1 + ∑ (a' − 1)` for every member `a` of `l`. -/
theorem le_one_add_sum_sub_one (l : List K) (h : ∀ a ∈ l, 1 ≤ a) :
    ∀ a ∈ l, a ≤ 1 + (l.map fun a => a - 1).sum := by
  intro a ha
  have h1 : a - 1 ≤ (l.map fun a => a - 1).sum :=
    List.single_le_sum (fun y hy => by
      obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hy
      exact sub_nonneg.2 (h b hb)) (a - 1) (List.mem_map.2 ⟨a, ha, rfl⟩)
  linarith

/-- for values `≥ 1`, 1 plus the sum of the excesses is at most the product.

* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars form an ordered field
* `l`: the values
* `h`: the hypothesis that every value is `≥ 1`

The result is `1 + ∑ (a − 1) ≤ ∏ a`. -/
theorem one_add_sum_sub_one_le_prod (l : List K) (h : ∀ a ∈ l, 1 ≤ a) :
    1 + (l.map fun a => a - 1).sum ≤ l.prod := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ha : 1 ≤ a := h a List.mem_cons_self
    have hl : ∀ b ∈ l, 1 ≤ b := fun b hb => h b (List.mem_cons_of_mem _ hb)
    have h0 := sum_sub_one_nonneg l hl
    have h1 := ih hl
    have h2 : 1 ≤ l.prod := by linarith
    have h3 := mul_nonneg (sub_nonneg.2 ha) (sub_nonneg.2 h2)
    simp only [List.map_cons, List.sum_cons, List.prod_cons]
    nlinarith [h3]

/-- for a non-empty list of `n` values, each at most `b`, 1 plus the sum of the excesses is at
most `n · b`.

* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars form an ordered field
* `l`: the values
* `b`: the bound
* `hne`: the hypothesis `l ≠ []`
* `h`: the hypothesis that every value is at most `b`

The result is `1 + ∑ (a − 1) ≤ n · b`, for `n` the length of `l`. -/
theorem one_add_sum_sub_one_le_mul (l : List K) (b : K) (hne : l ≠ []) (h : ∀ a ∈ l, a ≤ b) :
    1 + (l.map fun a => a - 1).sum ≤ l.length * b := by
  have h1 := sum_le_length_mul (l.map fun a => a - 1) (b - 1) fun y hy => by
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hy
    exact sub_le_sub_right (h a ha) 1
  have h2 : (1 : K) ≤ l.length := Nat.one_le_cast.2 (List.length_pos_iff.2 hne)
  rw [List.length_map, mul_sub, mul_one] at h1
  linarith

/-- the product of the values `x⁻¹^κ` is the same power of the inverse product.

* `K`: the scalars
* `[Field K]`: the field operations of the scalars
* `κ`: the natural exponent
* `l`: the values

The result is `∏ (x⁻¹)^κ = ((∏ x)⁻¹)^κ`. -/
theorem prod_map_inv_pow {K : Type} [Field K] (κ : ℕ) (l : List K) :
    (l.map fun x => x⁻¹ ^ κ).prod = l.prod⁻¹ ^ κ := by
  induction l with
  | nil => simp
  | cons x l ih => rw [List.map_cons, List.prod_cons, List.prod_cons, ih, mul_inv, mul_pow]

/-! ### Superadditivity -/

/-- for `a, b ≥ 1` and natural `n`, the power is superadditive around 1.

* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars form an ordered field
* `n`: the exponent
* `a`, `b`: the two values
* `ha`, `hb`: the hypotheses `1 ≤ a` and `1 ≤ b`

The result is `a^n + b^n − 1 ≤ (a + b − 1)^n`. -/
theorem pow_add_pow_sub_one_le (n : ℕ) (a b : K) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    a ^ n + b ^ n - 1 ≤ (a + b - 1) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hA : 1 ≤ a ^ n := one_le_pow₀ ha
    have hB : 1 ≤ b ^ n := one_le_pow₀ hb
    have hs : 0 ≤ a + b - 1 := by linarith
    have h1 := mul_nonneg (sub_nonneg.2 hA) (sub_nonneg.2 hb)
    have h2 := mul_nonneg (sub_nonneg.2 hB) (sub_nonneg.2 ha)
    have h3 := mul_le_mul_of_nonneg_right ih hs
    rw [pow_succ, pow_succ, pow_succ]
    nlinarith [h1, h2, h3]

/-- for `a, b ≥ 1` and a real exponent `θ ≥ 1`, the power is superadditive around 1; the proof is
the convexity of `t ↦ t^θ` on `[0, ∞)`, applied to the points `1` and `a + b − 1`.

* `θ`: the exponent
* `hθ`: the hypothesis `1 ≤ θ`
* `a`, `b`: the two values
* `ha`, `hb`: the hypotheses `1 ≤ a` and `1 ≤ b`

The result is `a^θ + b^θ − 1 ≤ (a + b − 1)^θ`. -/
theorem rpow_add_rpow_sub_one_le (θ : ℝ) (hθ : 1 ≤ θ) (a b : ℝ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    a ^ θ + b ^ θ - 1 ≤ (a + b - 1) ^ θ := by
  rcases ha.eq_or_lt with rfl | ha'
  · rw [Real.one_rpow, show (1 : ℝ) + b - 1 = b by ring]
    linarith
  have hs : 0 < a + b - 2 := by linarith
  obtain ⟨t, ht0, ht1, ht⟩ : ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ t * (a + b - 2) = a - 1 :=
    ⟨(a - 1) / (a + b - 2), div_nonneg (by linarith) hs.le,
      (div_le_one hs).2 (by linarith), div_mul_cancel₀ _ hs.ne'⟩
  have hconv := (convexOn_rpow hθ).2
  have h1 : (1 : ℝ) ∈ Set.Ici (0 : ℝ) := Set.mem_Ici.2 zero_le_one
  have h2 : a + b - 1 ∈ Set.Ici (0 : ℝ) := Set.mem_Ici.2 (by linarith)
  have e1 := hconv h1 h2 (sub_nonneg.2 ht1) ht0 (sub_add_cancel 1 t)
  have e2 := hconv h1 h2 ht0 (sub_nonneg.2 ht1) (add_sub_cancel t 1)
  simp only [smul_eq_mul, Real.one_rpow, mul_one] at e1 e2
  rw [show 1 - t + t * (a + b - 1) = a by linear_combination ht] at e1
  rw [show t + (1 - t) * (a + b - 1) = b by linear_combination -ht] at e2
  linarith

/-- an inequality `g a + g b − 1 ≤ g (a + b − 1)` for values `≥ 1`, with `g 1 = 1`, extends from
two values to a list.

* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars form an ordered field
* `g`: the function
* `hg1`: the hypothesis `g 1 = 1`
* `hg`: the hypothesis `g a + g b − 1 ≤ g (a + b − 1)` for `a, b ≥ 1`
* `l`: the values
* `h`: the hypothesis that every value is `≥ 1`

The result is `1 + ∑ (g a − 1) ≤ g (1 + ∑ (a − 1))`. -/
theorem one_add_sum_map_sub_one_le (g : K → K) (hg1 : g 1 = 1)
    (hg : ∀ a b, 1 ≤ a → 1 ≤ b → g a + g b - 1 ≤ g (a + b - 1)) (l : List K)
    (h : ∀ a ∈ l, 1 ≤ a) :
    1 + (l.map fun a => g a - 1).sum ≤ g (1 + (l.map fun a => a - 1).sum) := by
  induction l with
  | nil => simp [hg1]
  | cons a l ih =>
    have hl : ∀ b ∈ l, 1 ≤ b := fun b hb => h b (List.mem_cons_of_mem _ hb)
    have h0 := sum_sub_one_nonneg l hl
    have h1 := hg a (1 + (l.map fun a => a - 1).sum) (h a List.mem_cons_self) (by linarith)
    rw [show a + (1 + (l.map fun a => a - 1).sum) - 1
        = 1 + (a - 1 + (l.map fun a => a - 1).sum) by ring] at h1
    have h2 := ih hl
    simp only [List.map_cons, List.sum_cons]
    linarith

end Excess

/-! ### Replacing members of a list of reals -/

/-- the member of a list at an index below its length, read with a default value, is a member.

* `d`: the default value (not used)
* `l`: the list
* `i`: the index
* `hi`: the hypothesis that `i` is below the length

The result is `l.getD i d ∈ l`. -/
theorem getD_mem_of_lt (d : ℝ) (l : List ℝ) (i : ℕ) (hi : i < l.length) : l.getD i d ∈ l := by
  rw [List.getD_eq_getElem l d hi]
  exact List.getElem_mem hi

/-- replacing one member of a list changes a sum over the list by the difference of the terms.

* `g`: the terms of the sum
* `d`: the default value for reading the member at `i` (not used)
* `a`: the new member
* `l`: the list
* `i`: the index
* `hi`: the hypothesis that `i` is below the length

The result is `∑ g` over `l.set i a` as `∑ g` over `l`, less `g` of the member at `i`, plus
`g a`. -/
theorem sum_map_set (g : ℝ → ℝ) (d a : ℝ) (l : List ℝ) (i : ℕ) (hi : i < l.length) :
    ((l.set i a).map g).sum = (l.map g).sum - g (l.getD i d) + g a := by
  induction l generalizing i with
  | nil => exact absurd hi (Nat.not_lt_zero i)
  | cons x l ih =>
    cases i with
    | zero =>
      simp only [List.set_cons_zero, List.map_cons, List.sum_cons, List.getD_cons_zero]
      ring
    | succ i =>
      have h := ih i (by simpa using hi)
      simp only [List.set_cons_succ, List.map_cons, List.sum_cons, List.getD_cons_succ, h]
      ring

/-- **the inequality of a transfer**: for a negative factor `c`, moving `δ > 0` from the larger
exponent `v` to the smaller exponent `u`, with the order kept, lowers the sum of the two powers
of 2.

* `c`: the factor
* `hc`: the hypothesis `c < 0`
* `u`, `v`: the two values before the transfer
* `δ`: the amount moved
* `hδ`: the hypothesis `0 < δ`
* `h`: the hypothesis `u + δ ≤ v − δ`

The result is `2^(c(u + δ)) + 2^(c(v − δ)) < 2^(cu) + 2^(cv)`. -/
theorem rpow_transfer_lt (c : ℝ) (hc : c < 0) (u v δ : ℝ) (hδ : 0 < δ) (h : u + δ ≤ v - δ) :
    (2 : ℝ) ^ (c * (u + δ)) + (2 : ℝ) ^ (c * (v - δ))
      < (2 : ℝ) ^ (c * u) + (2 : ℝ) ^ (c * v) := by
  have h2 : (0 : ℝ) < 2 := by norm_num
  have ht : (2 : ℝ) ^ (c * δ) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (mul_neg_of_neg_of_pos hc hδ)
  have hA : 0 < (2 : ℝ) ^ (c * u) := Real.rpow_pos_of_pos h2 _
  have e1 : (2 : ℝ) ^ (c * (u + δ)) = (2 : ℝ) ^ (c * u) * (2 : ℝ) ^ (c * δ) := by
    rw [← Real.rpow_add h2, mul_add]
  have e2 : (2 : ℝ) ^ (c * v) = (2 : ℝ) ^ (c * (v - δ)) * (2 : ℝ) ^ (c * δ) := by
    rw [← Real.rpow_add h2, ← mul_add, sub_add_cancel]
  have hB : (2 : ℝ) ^ (c * (v - δ)) ≤ (2 : ℝ) ^ (c * (u + δ)) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (mul_le_mul_of_nonpos_left h hc.le)
  have hlt : (2 : ℝ) ^ (c * (v - δ)) < (2 : ℝ) ^ (c * u) := by
    rw [e1] at hB
    exact hB.trans_lt (mul_lt_of_lt_one_right hA ht)
  have hprod := mul_pos (sub_pos.2 hlt) (sub_pos.2 ht)
  rw [e1, e2]
  nlinarith [hprod]

/-! ### Two independent parts -/

/-- **The capabilities for the conjunction goals of two independent models**: all products of a
capability of the first and one of the second.

* `l`, `l'`: the capabilities in the two models

The result is the list of the products `x y`. -/
def conjCaps (l l' : List ℝ) : List ℝ := l.flatMap fun x => l'.map fun y => x * y

end Steerability

end SafeAgents
