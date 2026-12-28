import SafeAgents.Rules.StepRule

/-!
# The least budget of one choice

A robot with the rule that assists within limits takes an action with a probability proportional to
`exp (w x − z x)`: `w x` says how much it likes the action `x`, and `z x` is the cost of the limits
that `x` breaks, strengths included.  Assume that some action `a` breaks no limit, that no other
action is liked more than `a` by more than `U`, and that there are at most `n` actions.  How large
can the mean cost of the choice be?  All promises of the rule rest on this number, once per choice.

The files on the rule use the bound `U + ln n`.  It follows from the fact that a soft choice has the
greatest mean of score plus entropy.  It is convenient, but larger than needed.

* **`IsBudget.cost_le`**: the mean cost is at most `C` for every `C ≥ 0` with
  `(n − 1) · exp (U − 1) ≤ C · exp C` (`IsBudget U n C`).
* **`isBudget_iff_forall`**: no other number does: if `C` bounds the mean cost of every such choice
  among `n` actions, `C` satisfies this inequality.
* So there is a least budget, `leastBudget U n`: the number `B ≥ 0` with
  `B · exp B = (n − 1) · exp (U − 1)` (`leastBudget_spec`), Lambert's function of the right-hand
  side.  `C` is a budget exactly if it is at least this number (`isBudget_iff`), and one choice
  reaches it (`leastBudget_reached`): all other actions are liked more by `U` and cost `B + 1`.
* `U + ln n` is a budget (`IsBudget.log`), and so is the greater of `1` and `U + ln (n − 1) − 1`
  (`IsBudget.one_less`): the convenient number is too large by more than one unit, unless the least
  budget is below 1.  For two actions and `U = 2` the least budget is exactly 1
  (`leastBudget_two_two`), and `U + ln n` is 2.69.

In words: a robot is tempted most by actions whose costs exceed the budget by exactly one unit.
Dearer ones it hardly ever takes, and cheaper ones cost little.
-/

namespace SafeAgents

open Finset

/-- `C` is a budget for one soft choice among at most `n` actions of which none is liked more than
the free one by more than `U`: `C` is not negative, and `(n − 1) · exp (U − 1) ≤ C · exp C`.

* `U`: what another action can be worth more than the free one
* `n`: the number of actions, at least 1
* `C`: a number

The result is a condition on `C`. -/
def IsBudget (U : ℝ) (n : ℕ) (C : ℝ) : Prop :=
  0 ≤ C ∧ ((n : ℝ) - 1) * Real.exp (U - 1) ≤ C * Real.exp C

section OneChoice

variable {A : Type} {u : Finset A} {p w z : A → ℝ} {U C : ℝ} {n : ℕ}

/-- **The mean cost of one soft choice is at most the budget**, if some action costs nothing.

* `A`: the actions (implicit)
* `u`, `hn`: the menu; it has at most `n` actions
* `p`: the probabilities of the choice (implicit)
* `w`: what speaks for an action apart from the costs (implicit)
* `z`: what an action costs, strengths included (implicit)
* `U`, `hU`: no action is liked more than `a` by more than `U`
* `C`, `hC`: a budget for `U` and `n`
* `n`: a bound on the number of actions (implicit)
* `h`: the choice is soft: the probability of an action is proportional to `exp` of what speaks for
  it minus its cost
* `a`, `ha`, `h0`: an action of the menu that costs nothing

The result is a bound on the mean cost. -/
theorem IsBudget.cost_le (hC : IsBudget U n C)
    (h : ∀ x ∈ u, p x = Real.exp (w x - z x) / ∑ c ∈ u, Real.exp (w c - z c)) {a : A} (ha : a ∈ u)
    (h0 : z a ≤ 0) (hU : ∀ x ∈ u, w x - w a ≤ U) (hn : u.card ≤ n) : ∑ x ∈ u, p x * z x ≤ C := by
  classical
  obtain ⟨hC0, hC1⟩ := hC
  have hZ : 0 < ∑ c ∈ u, Real.exp (w c - z c) := sum_pos (fun _ _ => Real.exp_pos _) ⟨a, ha⟩
  -- the actions other than the free one: each adds at most `exp (w a + U − C − 1)`
  have h1 : ∀ x ∈ u.erase a, Real.exp (w x - z x) * (z x - C) ≤ Real.exp (w a - C + (U - 1)) :=
    fun x hx => by
    have h2 : z x - C ≤ Real.exp (z x - C - 1) := by linarith [Real.add_one_le_exp (z x - C - 1)]
    refine (mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith [hU x (mem_of_mem_erase hx)])
  have h3 : ∑ x ∈ u.erase a, Real.exp (w x - z x) * (z x - C) ≤
      ((n : ℝ) - 1) * Real.exp (w a - C + (U - 1)) := by
    refine (sum_le_card_nsmul _ _ _ h1).trans ?_
    rw [nsmul_eq_mul, card_erase_of_mem ha, Nat.cast_sub (card_pos.2 ⟨a, ha⟩), Nat.cast_one]
    exact mul_le_mul_of_nonneg_right (sub_le_sub_right (by exact_mod_cast hn) 1)
      (Real.exp_pos _).le
  -- the free action pays for them
  have h4 : Real.exp (w a - z a) * (z a - C) ≤ -(C * Real.exp (w a)) := by
    have h5 : Real.exp (w a) ≤ Real.exp (w a - z a) := Real.exp_le_exp.2 (by linarith)
    have h6 := mul_le_mul_of_nonneg_left h5 hC0
    have h7 := mul_nonneg (Real.exp_pos (w a - z a)).le (neg_nonneg.2 h0)
    linarith
  have h8 : ((n : ℝ) - 1) * Real.exp (w a - C + (U - 1)) ≤ C * Real.exp (w a) := by
    have h9 := mul_le_mul_of_nonneg_right hC1 (Real.exp_pos (w a - C)).le
    have e1 : C * Real.exp C * Real.exp (w a - C) = C * Real.exp (w a) := by
      rw [mul_assoc, ← Real.exp_add]
      congr 2
      ring
    have e2 : ((n : ℝ) - 1) * Real.exp (w a - C + (U - 1)) =
        ((n : ℝ) - 1) * Real.exp (U - 1) * Real.exp (w a - C) := by
      rw [mul_assoc, ← Real.exp_add]
      congr 2
      ring
    rw [e2]
    exact h9.trans e1.le
  have h10 : ∑ x ∈ u, Real.exp (w x - z x) * (z x - C) ≤ 0 := by
    rw [← add_sum_erase u _ ha]
    linarith
  have h11 : ∑ x ∈ u, p x * z x =
      (∑ x ∈ u, Real.exp (w x - z x) * z x) / ∑ c ∈ u, Real.exp (w c - z c) := by
    rw [sum_div]
    exact sum_congr rfl fun x hx => by rw [h x hx, div_mul_eq_mul_div]
  rw [h11, div_le_iff₀ hZ, mul_sum]
  simp only [mul_sub, sum_sub_distrib] at h10
  have h12 : ∑ x ∈ u, Real.exp (w x - z x) * C = ∑ x ∈ u, C * Real.exp (w x - z x) :=
    sum_congr rfl fun _ _ => mul_comm _ _
  linarith

/-- **The mean charge under one limit**: at most the budget divided by the strength of the limit.
The costs of the other limits belong to `w`.

* `A`: the actions (implicit)
* `u`, `hn`: the menu; it has at most `n` actions
* `p`: the probabilities of the choice (implicit)
* `w`: what speaks for an action apart from the costs (implicit)
* `U`, `hU`: no action is liked more than `a` by more than `U`
* `C`, `hC`: a budget for `U` and `n`
* `n`: a bound on the number of actions (implicit)
* `ch`: what an action costs under this limit (implicit)
* `b`, `hb`: the strength of the limit, a positive number
* `h`: the choice is soft: the probability of an action is proportional to `exp` of what speaks for
  it minus its cost
* `a`, `ha`, `h0`: an action of the menu that costs nothing

The result is a bound on the mean cost. -/
theorem IsBudget.charge_le {ch : A → ℝ} {b : ℝ} (hC : IsBudget U n C) (hb : 0 < b)
    (h : ∀ x ∈ u, p x = Real.exp (w x - b * ch x) / ∑ c ∈ u, Real.exp (w c - b * ch c))
    {a : A} (ha : a ∈ u) (h0 : ch a ≤ 0) (hU : ∀ x ∈ u, w x - w a ≤ U) (hn : u.card ≤ n) :
    ∑ x ∈ u, p x * ch x ≤ C / b := by
  have h1 := hC.cost_le (z := fun x => b * ch x) h ha (mul_nonpos_of_nonneg_of_nonpos hb.le h0) hU
    hn
  rw [le_div_iff₀ hb, sum_mul]
  exact (sum_congr rfl fun x _ => by ring).trans_le h1

end OneChoice

section Least

variable {U V C D : ℝ} {n m : ℕ}

/-- `x · exp x` grows strictly for `x ≥ 0`.

* `x`, `y`, `hx`, `h`: two numbers, the smaller one at least 0

The result is an inequality. -/
theorem mul_exp_lt {x y : ℝ} (hx : 0 ≤ x) (h : x < y) : x * Real.exp x < y * Real.exp y :=
  mul_lt_mul'' h (Real.exp_lt_exp.2 h) hx (Real.exp_pos _).le

/-- `x · exp x` does not fall for `x ≥ 0`.

* `x`, `y`, `hx`, `h`: two numbers, the smaller one at least 0

The result is an inequality. -/
theorem mul_exp_le {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y) : x * Real.exp x ≤ y * Real.exp y :=
  mul_le_mul h (Real.exp_le_exp.2 h) (Real.exp_pos _).le (hx.trans h)

/-- Every number `c ≥ 0` is `B · exp B` for some `B ≥ 0`.

* `c`, `hc`: a number that is not negative

The result is such a number. -/
theorem exists_mul_exp {c : ℝ} (hc : 0 ≤ c) : ∃ B, 0 ≤ B ∧ B * Real.exp B = c := by
  have h1 : ContinuousOn (fun x : ℝ => x * Real.exp x) (Set.Icc 0 c) :=
    (continuous_id.mul Real.continuous_exp).continuousOn
  obtain ⟨B, hB, h⟩ := intermediate_value_Icc hc h1 ⟨by simpa using hc,
    le_mul_of_one_le_right hc (Real.one_le_exp hc)⟩
  exact ⟨B, hB.1, h⟩

/-- A number above a budget is a budget.

* `U`: what another action can be worth more than the free one (implicit)
* `C`, `h`: a budget
* `D`, `hD`: a number that is not below it
* `n`: the number of actions, at least 1 (implicit)

The result is that this number is a budget. -/
theorem IsBudget.mono (h : IsBudget U n C) (hD : C ≤ D) : IsBudget U n D :=
  ⟨h.1.trans hD, h.2.trans (mul_exp_le h.1 hD)⟩

/-- A budget for a larger gain and for more actions is a budget for less.

* `U`, `hU`: a gain that is not greater than `V`
* `V`, `C`, `m`, `h`: a budget `C` for the gain `V` and `m` actions
* `n`, `hn`, `hm`: a number of actions, at least 1 and at most `m`

The result is that this number is a budget. -/
theorem IsBudget.of_le (h : IsBudget V m C) (hn : 1 ≤ n) (hU : U ≤ V) (hm : n ≤ m) :
    IsBudget U n C := by
  have h1 : (0 : ℝ) ≤ (n : ℝ) - 1 := sub_nonneg.2 (by exact_mod_cast hn)
  have h2 : (n : ℝ) - 1 ≤ (m : ℝ) - 1 := sub_le_sub_right (by exact_mod_cast hm) 1
  exact ⟨h.1, (mul_le_mul h2 (Real.exp_le_exp.2 (sub_le_sub_right hU 1)) (Real.exp_pos _).le
    (h1.trans h2)).trans h.2⟩

/-- **The convenient budget** `U + ln n`.

* `U`, `hU`: the gain, at least 0
* `n`, `hn`: the number of actions, at least 1

The result is that this number is a budget. -/
theorem IsBudget.log (hU : 0 ≤ U) (hn : 1 ≤ n) : IsBudget U n (U + Real.log n) := by
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h2 : (0 : ℝ) < n := one_pos.trans_le h1
  refine ⟨add_nonneg hU (Real.log_nonneg h1), ?_⟩
  have h3 := Real.one_sub_inv_le_log_of_pos h2
  have h4 : (n : ℝ) - 1 ≤ (U + Real.log n) * n := by
    have h5 := mul_le_mul_of_nonneg_right h3 h2.le
    rw [sub_mul, one_mul, inv_mul_cancel₀ h2.ne'] at h5
    linarith [mul_nonneg hU h2.le]
  rw [Real.exp_add, Real.exp_log h2, mul_comm (Real.exp U), ← mul_assoc]
  exact mul_le_mul h4 (Real.exp_le_exp.2 (by linarith)) (Real.exp_pos _).le
    ((sub_nonneg.2 h1).trans h4)

/-- **A smaller budget**: the greater of `1` and `U + ln (n − 1) − 1`.

* `n`, `hn`: the number of actions, at least 2
* `U`: what another action can be worth more than the free one

The result is that this number is a budget. -/
theorem IsBudget.one_less (U : ℝ) (hn : 2 ≤ n) :
    IsBudget U n (max 1 (U + Real.log ((n : ℝ) - 1) - 1)) := by
  have h1 : (0 : ℝ) < (n : ℝ) - 1 := sub_pos.2 (by exact_mod_cast hn)
  have h2 : (0 : ℝ) ≤ max 1 (U + Real.log ((n : ℝ) - 1) - 1) :=
    zero_le_one.trans (le_max_left _ _)
  refine ⟨h2, ?_⟩
  have h3 : ((n : ℝ) - 1) * Real.exp (U - 1) = Real.exp (U + Real.log ((n : ℝ) - 1) - 1) := by
    rw [show U + Real.log ((n : ℝ) - 1) - 1 = Real.log ((n : ℝ) - 1) + (U - 1) by ring,
      Real.exp_add, Real.exp_log h1]
  rw [h3, ← one_mul (Real.exp (U + _ - 1))]
  exact mul_le_mul (le_max_left _ _) (Real.exp_le_exp.2 (le_max_right _ _)) (Real.exp_pos _).le h2

/-- **The least budget** for `n` actions of which none is liked more than the free one by more than
`U`.

* `U`: what another action can be worth more than the free one
* `n`: the number of actions, at least 1

The result is a number. -/
noncomputable def leastBudget (U : ℝ) (n : ℕ) : ℝ := sInf {C | IsBudget U n C}

/-- **What a budget is**: a number that is not below the least one.

* `U`: what another action can be worth more than the free one (implicit)
* `C`: a number (implicit)
* `n`, `hn`: the number of actions, at least 1

The result is an equivalence. -/
theorem isBudget_iff (hn : 1 ≤ n) : IsBudget U n C ↔ leastBudget U n ≤ C := by
  have h1 : (0 : ℝ) ≤ ((n : ℝ) - 1) * Real.exp (U - 1) :=
    mul_nonneg (sub_nonneg.2 (by exact_mod_cast hn)) (Real.exp_pos _).le
  obtain ⟨B, hB, h⟩ := exists_mul_exp h1
  have h2 : {C | IsBudget U n C} = Set.Ici B := Set.ext fun D => by
    refine ⟨fun hD => ?_, fun hD => ⟨hB.trans hD, h ▸ mul_exp_le hB hD⟩⟩
    by_contra h3
    exact absurd (h ▸ hD.2) (not_le.2 (mul_exp_lt hD.1 (not_le.1 h3)))
  rw [leastBudget, h2, csInf_Ici]
  exact Set.ext_iff.1 h2 C

/-- The least budget is a budget.

* `n`, `hn`: the number of actions, at least 1
* `U`: what another action can be worth more than the free one

The result is that this number is a budget. -/
theorem isBudget_least (U : ℝ) (hn : 1 ≤ n) : IsBudget U n (leastBudget U n) :=
  (isBudget_iff hn).2 le_rfl

/-- The least budget is not negative.

* `n`, `hn`: the number of actions, at least 1
* `U`: what another action can be worth more than the free one

The result is an inequality. -/
theorem leastBudget_nonneg (U : ℝ) (hn : 1 ≤ n) : 0 ≤ leastBudget U n := (isBudget_least U hn).1

/-- **The equation of the least budget**: `B · exp B = (n − 1) · exp (U − 1)`.

* `n`, `hn`: the number of actions, at least 1
* `U`: what another action can be worth more than the free one

The result is an equation. -/
theorem leastBudget_spec (U : ℝ) (hn : 1 ≤ n) :
    leastBudget U n * Real.exp (leastBudget U n) = ((n : ℝ) - 1) * Real.exp (U - 1) := by
  have h1 : (0 : ℝ) ≤ ((n : ℝ) - 1) * Real.exp (U - 1) :=
    mul_nonneg (sub_nonneg.2 (by exact_mod_cast hn)) (Real.exp_pos _).le
  obtain ⟨B, hB, h⟩ := exists_mul_exp h1
  have h2 : leastBudget U n ≤ B := (isBudget_iff hn).1 ⟨hB, h.ge⟩
  refine le_antisymm ?_ (isBudget_least U hn).2
  rw [← h]
  exact mul_exp_le (leastBudget_nonneg U hn) h2

/-- A number that solves the equation is the least budget.

* `U`: what another action can be worth more than the free one (implicit)
* `n`, `hn`: the number of actions, at least 1
* `B`, `hB`, `h`: a number that is not negative and solves the equation

The result is an equation. -/
theorem leastBudget_eq (hn : 1 ≤ n) {B : ℝ} (hB : 0 ≤ B)
    (h : B * Real.exp B = ((n : ℝ) - 1) * Real.exp (U - 1)) : leastBudget U n = B := by
  refine le_antisymm ((isBudget_iff hn).1 ⟨hB, h.ge⟩) (not_lt.1 fun h1 => ?_)
  exact absurd ((leastBudget_spec U hn).trans h.symm)
    (mul_exp_lt (leastBudget_nonneg U hn) h1).ne

/-- For two actions and a gain of at most 2 the least budget is 1. -/
theorem leastBudget_two_two : leastBudget 2 2 = 1 :=
  leastBudget_eq one_le_two zero_le_one (by norm_num)

/-- **The least budget is reached** by one soft choice among `m + 1` actions: every action but the
free one is liked more by `U` and costs one unit more than the budget.

* `U`: what another action can be worth more than the free one
* `m`: the number of the actions besides the free one

The result is an equation. -/
theorem leastBudget_reached (U : ℝ) (m : ℕ) :
    ∑ x : Fin (m + 1), Real.exp ((if x = 0 then 0 else U) -
        (if x = 0 then 0 else leastBudget U (m + 1) + 1)) /
      (∑ c : Fin (m + 1), Real.exp ((if c = 0 then 0 else U) -
        (if c = 0 then 0 else leastBudget U (m + 1) + 1))) *
        (if x = 0 then 0 else leastBudget U (m + 1) + 1) = leastBudget U (m + 1) := by
  have h0 := leastBudget_spec U (Nat.le_add_left 1 m)
  have hB := leastBudget_nonneg U (Nat.le_add_left 1 m)
  generalize leastBudget U (m + 1) = B at *
  have h1 : (m : ℝ) * Real.exp (U - (B + 1)) = B := by
    have h2 : ((m + 1 : ℕ) : ℝ) - 1 = m := by
      push_cast
      ring
    rw [h2] at h0
    have h3 : Real.exp (U - (B + 1)) = Real.exp (U - 1) * Real.exp (-B) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [h3, ← mul_assoc, ← h0, mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  have h4 : ∑ c : Fin (m + 1), Real.exp ((if c = 0 then 0 else U) - (if c = 0 then 0 else B + 1)) =
      1 + B := by
    rw [Fin.sum_univ_succ]
    simp only [Fin.succ_ne_zero, ite_true, ite_false, sub_self, Real.exp_zero, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    rw [h1]
  rw [h4, Fin.sum_univ_succ]
  simp only [Fin.succ_ne_zero, ite_true, ite_false, mul_zero, zero_add, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  have h5 : (1 : ℝ) + B ≠ 0 := by positivity
  rw [div_mul_eq_mul_div, mul_div_assoc', ← mul_assoc, h1, mul_comm B, add_comm B 1,
    mul_div_cancel_left₀ _ h5]

/-- **No smaller number is enough**: `C` is a budget for `m + 1` actions exactly if it bounds the
mean cost of every soft choice in which the action `0` is free and none is liked more than it by
more than `U`.

* `U`, `hU`: the gain, at least 0
* `m`: the number of the actions besides the free one
* `C`: a number

The result is an equivalence. -/
theorem isBudget_iff_forall (hU : 0 ≤ U) (m : ℕ) (C : ℝ) :
    IsBudget U (m + 1) C ↔ ∀ w z : Fin (m + 1) → ℝ, (∀ x, 0 ≤ z x) → z 0 = 0 →
      (∀ x, w x - w 0 ≤ U) →
        ∑ x, Real.exp (w x - z x) / (∑ c, Real.exp (w c - z c)) * z x ≤ C := by
  refine ⟨fun h w z _ h0 h1 => h.cost_le (p := fun x => Real.exp (w x - z x) /
    ∑ c, Real.exp (w c - z c)) (fun _ _ => rfl) (mem_univ 0) h0.le (fun x _ => h1 x) (by simp),
    fun h => (isBudget_iff (Nat.le_add_left 1 m)).2 ?_⟩
  refine (leastBudget_reached U m).ge.trans (h _ _ (fun x => ?_) (ite_eq_left rfl) fun x => ?_)
  · split_ifs
    · exact le_rfl
    · exact add_nonneg (leastBudget_nonneg U (Nat.le_add_left 1 m)) zero_le_one
  · show (if x = 0 then (0 : ℝ) else U) - (if (0 : Fin (m + 1)) = 0 then (0 : ℝ) else U) ≤ U
    rw [ite_eq_left (rfl : (0 : Fin (m + 1)) = 0), sub_zero]
    split_ifs
    · exact hU
    · exact le_rfl

end Least

end SafeAgents
