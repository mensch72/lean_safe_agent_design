import Trial.GoalFree.Regularised

/-!
# Individual power as Klyubin's empowerment with chances changed at a price (trial, for review)

`regKlyubin ζ r`, the regularised version of Klyubin's empowerment, takes the chances of a situation
as they are. Suppose now that the person may count with other chances: the plan `i` leads to the
outcomes with the chances `Q i` in the place of the true ones, and each bit by which `Q i` stands
out against the true chances costs `κ` bits. No outcome may become possible that was not.

**Main result.** `power_bent`: with the price `κ = ζ`, the greatest value over all such changes is
`ζ * power ζ r`, that is, `ζ` times the individual power. So the individual power counts as if luck
could be had at this price; the regularised version is the case in which it cannot be had at any
price.

**Status**: proved with the standard axioms only; no `sorry`. The definitions `Situation.withLaws`
and `bentWorth` are for review.
-/

namespace SafeAgents

open Pool

namespace GoalFree

variable {ζ : ℝ}

/-- **A situation with other chances**: plans, outcomes, volumes and delays stay.

* `S`: the situation
* `Q`: the new chances: `Q i y` is the chance of the outcome `y` under the plan `i`

The result is a situation. -/
abbrev Situation.withLaws (S : Situation) (Q : S.menu.Opt → S.Out → ℝ) : Situation :=
  ⟨S.Out, ⟨S.menu.Opt, Q⟩, S.vol, S.delay⟩

/-- **The worth of a plan whose chances are changed**: its worth with the new chances, minus `κ` for
each bit by which these stand out against the true ones.

* `κ`: the price of a bit of change, in bits
* `ζ`: the exponent of the matching individual power, as in `planWorth`
* `r`: its rate of time
* `S`: the situation, with the true chances
* `Q`: the new chances
* `i`: the plan

The result is a real, in bits. -/
noncomputable def bentWorth (κ ζ r : ℝ) (S : Situation) (Q : S.menu.Opt → S.Out → ℝ)
    (i : S.menu.Opt) : ℝ :=
  planWorth ζ r (S.withLaws Q) i - κ * relEnt (Q i) (S.menu.law i)

/-- a term of the count of the individual power is positive for each outcome that can be reached.

* `ζ`: how strongly unreliable outcomes are discounted
* `r`: the rate of time, any real
* `hS`, `hy`: `S.Ok`; `0 < S.menu.reach y`
* `ζ` (implicit), `r`: the numbers of the individual power
* `S`: the situation (implicit), with `hS`: its laws
* `y`: the outcome (implicit), with `hy`: some plan reaches it

The result is the inequality. -/
theorem value_term_pos (ζ r : ℝ) {S : Situation} (hS : S.Ok) {y : S.Out} (hy : 0 < S.menu.reach y) :
    0 < S.vol y ^ (1 - ζ) * (Real.exp (-(r * S.delay y)) * S.menu.reach y) ^ ζ :=
  mul_pos (Real.rpow_pos_of_pos (hS.vol y) _)
    (Real.rpow_pos_of_pos (mul_pos (Real.exp_pos _) hy) _)

/-- **relative entropy and worth of a plan with changed chances**, at the price `ζ`. The law to
compare with is the one in proportion to the terms of the count `value ζ r S`. All terms cancel but
`log₂` of the count, and `ζ` times the logarithm of the true chance over the greatest one.

* `hS`, `hQ`, `hc`: `S.Ok`; `GoalFree.IsLaw (Q i)`; `GoalFree.Covers (S.menu.law i) (Q i)`
* `ζ`, `r`: the numbers of the individual power
* `S`: the situation (implicit), with `hS`: its laws
* `Q`: the new chances (implicit)
* `i`: the plan, with `hQ`: its new chances are a law, `hc`: they make nothing possible that was not

The result is the equation. -/
theorem relEnt_add_bentWorth (ζ r : ℝ) {S : Situation} (hS : S.Ok)
    {Q : S.menu.Opt → S.Out → ℝ} (i : S.menu.Opt) (hQ : IsLaw (Q i))
    (hc : Covers (S.menu.law i) (Q i)) :
    relEnt (Q i) (fun y => S.vol y ^ (1 - ζ) * (Real.exp (-(r * S.delay y)) * S.menu.reach y) ^ ζ
        / value ζ r S) + bentWorth ζ ζ r S Q i
      = Real.logb 2 (value ζ r S)
        + ∑ y, Q i y * (ζ * (Real.logb 2 (S.menu.law i y) - Real.logb 2 (S.menu.reach y))) := by
  have hV := value_pos ζ r hS
  have key : ∀ y, Q i y * Real.logb 2 (Q i y / (S.vol y ^ (1 - ζ)
        * (Real.exp (-(r * S.delay y)) * S.menu.reach y) ^ ζ / value ζ r S))
      + ((ζ - 1) * (Q i y * Real.logb 2 (Q i y / S.vol y))
        + Q i y * (-(ζ * r / Real.log 2) * S.delay y)
        - ζ * (Q i y * Real.logb 2 (Q i y / S.menu.law i y)))
      = Q i y * Real.logb 2 (value ζ r S)
        + Q i y * (ζ * (Real.logb 2 (S.menu.law i y) - Real.logb 2 (S.menu.reach y))) := fun y => by
    by_cases h : Q i y = 0
    · simp [h]
    have q0 : 0 < Q i y := lt_of_le_of_ne (hQ.1 y) (Ne.symm h)
    have w0 : 0 < S.menu.law i y :=
      lt_of_le_of_ne ((hS.menu i).1 y) fun e => h (hc y e.symm)
    have m0 := w0.trans_le (S.menu.le_reach y i)
    have x : Real.logb 2 (Real.exp (-(r * S.delay y))) = -(r * S.delay y) / Real.log 2 := by
      rw [Real.logb, Real.log_exp]
    rw [Real.logb_div q0.ne' (div_pos (value_term_pos ζ r hS m0) hV).ne',
      Real.logb_div (value_term_pos ζ r hS m0).ne' hV.ne',
      Real.logb_mul (Real.rpow_pos_of_pos (hS.vol y) _).ne'
        (Real.rpow_pos_of_pos (mul_pos (Real.exp_pos _) m0) _).ne',
      Real.logb_rpow_eq_mul_logb_of_pos (hS.vol y),
      Real.logb_rpow_eq_mul_logb_of_pos (mul_pos (Real.exp_pos _) m0),
      Real.logb_mul (Real.exp_pos _).ne' m0.ne', x, Real.logb_div q0.ne' (hS.vol y).ne',
      Real.logb_div q0.ne' w0.ne']
    ring
  have s := Finset.sum_congr rfl fun y (_ : y ∈ Finset.univ) => key y
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.sum_mul, hQ.2,
    one_mul] at s
  exact s

/-- **no change of the chances gives more than `ζ` times the individual power**, if each bit of
change costs `ζ`.

* `ζ`: how strongly unreliable outcomes are discounted (implicit)
* `hζ`, `hS`, `hQ`, `hc`: `0 < ζ`; `S.Ok`; `∀ (i : S.menu.Opt), GoalFree.IsLaw (Q i)`; `∀ (i :
  S.menu.Opt), GoalFree.Covers (S.menu.law i) (Q i)`
* `ζ` (implicit), with `hζ`: positive
* `r`: the rate of time, any real
* `S`: the situation (implicit), with `hS`: its laws
* `Q`: the new chances (implicit), with `hQ`: they are laws, `hc`: they make nothing possible that
  was not

The result is the inequality. -/
theorem planCapacity_bent_le (hζ : 0 < ζ) (r : ℝ) {S : Situation} (hS : S.Ok)
    {Q : S.menu.Opt → S.Out → ℝ} (hQ : ∀ i, IsLaw (Q i))
    (hc : ∀ i, Covers (S.menu.law i) (Q i)) :
    planCapacity (S.withLaws Q).menu (bentWorth ζ ζ r S Q) ≤ ζ * power ζ r S := by
  have hV := value_pos ζ r hS
  have t0 : ∀ y, 0 ≤ S.vol y ^ (1 - ζ) * (Real.exp (-(r * S.delay y)) * S.menu.reach y) ^ ζ :=
    fun y => mul_nonneg (Real.rpow_nonneg (hS.vol y).le _) (Real.rpow_nonneg
      (mul_nonneg (Real.exp_nonneg _) (Menu.reach_nonneg hS.menu y)) _)
  have e : ζ * power ζ r S = Real.logb 2 (value ζ r S) := by
    rw [power, ← mul_assoc, mul_one_div_cancel hζ.ne', one_mul]
  have m0 : ∀ i y, Q i y ≠ 0 → 0 < S.menu.law i y := fun i y h =>
    lt_of_le_of_ne ((hS.menu i).1 y) fun e => h (hc i y e.symm)
  rw [e]
  refine planCapacity_le (M := (S.withLaws Q).menu) hQ
    (q := fun y => S.vol y ^ (1 - ζ) * (Real.exp (-(r * S.delay y)) * S.menu.reach y) ^ ζ
      / value ζ r S)
    ⟨fun y => div_nonneg (t0 y) hV.le, by rw [← Finset.sum_div]; exact div_self hV.ne'⟩
    (fun i y hy => ?_) fun i => ?_
  · by_contra h
    exact (div_pos (value_term_pos ζ r hS ((m0 i y h).trans_le (S.menu.le_reach y i))) hV).ne' hy
  · refine (relEnt_add_bentWorth ζ r hS i (hQ i) (hc i)).trans_le ?_
    refine add_le_of_nonpos_right (Finset.sum_nonpos fun y _ => ?_)
    by_cases h : Q i y = 0
    · rw [h, zero_mul]
    exact mul_nonpos_of_nonneg_of_nonpos ((hQ i).1 y) (mul_nonpos_of_nonneg_of_nonpos hζ.le
      (sub_nonpos.2 (Real.logb_le_logb_of_le one_lt_two (m0 i y h) (S.menu.le_reach y i))))

/-- **`ζ` times the individual power is the greatest `regKlyubin ζ r` over all changes of the
chances, if each bit of change costs `ζ`.** The best change: draw an outcome in proportion to its
term in the count of the individual power, and take the plan that is the surest for it; the plan
gets the chances of the outcomes that it is drawn for.

* `ζ`: how strongly unreliable outcomes are discounted (implicit)
* `hζ`, `hS`: `0 < ζ`; `S.Ok`
* `ζ` (implicit), with `hζ`: positive
* `r`: the rate of time, any real
* `S`: the situation (implicit), with `hS`: its laws

The result: the value on the right is attained, and no change gives more. -/
theorem power_bent (hζ : 0 < ζ) (r : ℝ) {S : Situation} (hS : S.Ok) :
    IsGreatest {x | ∃ Q : S.menu.Opt → S.Out → ℝ, (∀ i, IsLaw (Q i)) ∧
      (∀ i, Covers (S.menu.law i) (Q i)) ∧
      x = planCapacity (S.withLaws Q).menu (bentWorth ζ ζ r S Q)} (ζ * power ζ r S) := by
  classical
  have hV := value_pos ζ r hS
  have e : ζ * power ζ r S = Real.logb 2 (value ζ r S) := by
    rw [power, ← mul_assoc, mul_one_div_cancel hζ.ne', one_mul]
  refine ⟨?_, fun x ⟨Q, hQ, hc, hx⟩ => hx ▸ planCapacity_bent_le hζ r hS hQ hc⟩
  choose a ha using S.menu.exists_reach
  set q : S.Out → ℝ := fun y => S.vol y ^ (1 - ζ)
    * (Real.exp (-(r * S.delay y)) * S.menu.reach y) ^ ζ / value ζ r S with hq
  have q0 : ∀ y, 0 ≤ q y := fun y => div_nonneg (mul_nonneg (Real.rpow_nonneg (hS.vol y).le _)
    (Real.rpow_nonneg (mul_nonneg (Real.exp_nonneg _) (Menu.reach_nonneg hS.menu y)) _)) hV.le
  have q1 : ∑ y, q y = 1 := by
    rw [hq, ← Finset.sum_div]
    exact div_self hV.ne'
  have qz : ∀ y, S.menu.reach y = 0 → q y = 0 := fun y h => by
    simp only [hq, h, mul_zero, Real.zero_rpow hζ.ne', zero_div]
  set p : S.menu.Opt → ℝ := fun i => ∑ y, if a y = i then q y else 0 with hp
  have p0 : ∀ i, 0 ≤ p i := fun i => Finset.sum_nonneg fun y _ => by
    split_ifs
    exacts [q0 y, le_rfl]
  have p1 : ∑ i, p i = 1 := by
    rw [hp, Finset.sum_comm]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true, q1]
  set Q : S.menu.Opt → S.Out → ℝ := fun i y =>
    if p i = 0 then S.menu.law i y else if a y = i then q y / p i else 0 with hQd
  have hQ : ∀ i, IsLaw (Q i) := fun i => by
    by_cases h : p i = 0
    · simp only [hQd, h, ite_true]
      exact hS.menu i
    · refine ⟨fun y => ?_, ?_⟩
      · simp only [hQd, h, ite_false]
        split_ifs
        exacts [div_nonneg (q0 y) (p0 i), le_rfl]
      · simp only [hQd, h, ite_false]
        have : ∀ y, (if a y = i then q y / p i else 0) = (if a y = i then q y else 0) / p i :=
          fun y => by split_ifs <;> simp
        simp only [this, ← Finset.sum_div]
        exact div_self h
  have hc : ∀ i, Covers (S.menu.law i) (Q i) := fun i y hy => by
    by_cases h : p i = 0
    · simpa only [hQd, h, ite_true] using hy
    · simp only [hQd, h, ite_false]
      split_ifs with h2
      · rw [qz y (by rw [ha y, h2, hy]), zero_div]
      · rfl
  have hj : ∀ i y, p i * Q i y = if a y = i then q y else 0 := fun i y => by
    by_cases h : p i = 0
    · have := (Finset.sum_eq_zero_iff_of_nonneg fun y _ => by
        split_ifs
        exacts [q0 y, le_rfl]).1 h y (Finset.mem_univ y)
      rw [h, zero_mul, this]
    · simp only [hQd, h, ite_false]
      split_ifs
      · field_simp
      · rw [mul_zero]
  have hplay : play (S.withLaws Q).menu p = q := funext fun y => by
    show ∑ i, p i * Q i y = q y
    simp only [hj, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  refine ⟨Q, hQ, hc, le_antisymm ?_ (planCapacity_bent_le hζ r hS hQ hc)⟩
  refine le_trans (le_of_eq ?_) (le_planCapacity (M := (S.withLaws Q).menu) hQ
    (bentWorth ζ ζ r S Q) (p := p) ⟨p0, p1⟩)
  rw [info, hplay, ← Finset.sum_add_distrib, e]
  symm
  have t : ∀ i, p i * relEnt ((S.withLaws Q).menu.law i) q + p i * bentWorth ζ ζ r S Q i
      = p i * Real.logb 2 (value ζ r S) := fun i => by
    rw [← mul_add]
    show p i * (relEnt (Q i) q + _) = _
    rw [relEnt_add_bentWorth ζ r hS i (hQ i) (hc i), mul_add, Finset.mul_sum]
    refine add_eq_left.2 (Finset.sum_eq_zero fun y _ => ?_)
    rw [← mul_assoc, hj]
    split_ifs with h
    · rw [← h, ha y, sub_self, mul_zero, mul_zero]
    · rw [zero_mul]
  simp only [t, ← Finset.sum_mul, p1, one_mul]

end GoalFree

end SafeAgents
