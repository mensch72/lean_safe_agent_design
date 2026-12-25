import Trial.Steer.StrategicFleetAxioms

/-!
# Trial: Proposition 6 of the steerability note, uncompensability (plan task 4.5, part (A))

Robot 0 and `k` further robots have the same steerability `x`.  Robot 0 loses `δ > 0` bits (the
note: one bit).  The loss is **uncompensable** (`Uncompensable`) if the fleet aggregate falls
whatever values the `k` others take afterwards.  All statements are about the aggregate as a
function of the list of the robots' values, so they hold for `fleetSteer` and `fleetAttSteer` of
every setting (`Trial/Steer/Strategic.lean`).

* **Part (a)**, attainment: the values of the others are not bounded above.  The loss of one bit is
  uncompensable iff `k ≤ 2^ξ′ − 1` (`prop6a`; `uncompensable_iff_of_not_bddAbove` for any loss and
  any set of values that is not bounded above, `prop6a_count` without logarithms).
* **Part (b)**, the standard steerability: the values of the others are at most 0.  The loss is
  uncompensable iff `k ≤ 2^ξ′ − 1` or `x > −(1/ξ′) log₂(k/(k + 1 − 2^ξ′))` (`prop6b`,
  `uncompensable_iff_of_nonpos`, `prop6b_count`).  The hypothesis `x ≤ 0` of the note is not
  needed.
* **Edge cases.**  For `k = 0` both sides hold.  For equality `k = 2^ξ′ − 1` the loss is
  uncompensable in both parts, and at equality with the second bound of (b) it is not.  For
  `x = 0` the loss is uncompensable in (b) for every `k` (`prop6b_zero`).
* **The remarks after the proposition.**  No finite `ξ′` serves all `k` in (a)
  (`prop6a_no_finite`).  In (b) the loss is uncompensable for every `k` once `x` is close enough to
  0 (`prop6b_near_zero`), where "close enough" depends on `k`: for no `x < 0` is it uncompensable
  for all `k` (`prop6b_not_uniform`).  For `ξ′ → ∞` the aggregate tends to the minimum
  (`fleet_tendsto_minD`), which makes every loss uncompensable (`uncompensable_minD`) and is not
  strictly increasing in each value (`not_spIncreasing_minD`).
-/

namespace SafeAgents

namespace Steerability

open Set Filter Topology

/-! ### The notion -/

/-- **An uncompensable loss** (§6, Prop. 6): robot 0 and `k` further robots all have the value
`x`, robot 0 loses `δ`, and the aggregate falls for every choice of new values of the `k` others.

* `F`: the fleet aggregate, a function of the list of the robots' values
* `D`: the set of values that the others can take afterwards; all reals or another set that is not
  bounded above for the attainment steerability, the values at most 0 for the standard one
* `k`: the number of the other robots
* `x`: the common value before the loss
* `δ`: the loss of robot 0; the note has `δ = 1`, one bit

The result is the proposition that `F (x − δ, y_1, …, y_k) < F (x, x, …, x)` for all `y_i ∈ D`. -/
def Uncompensable (F : List ℝ → ℝ) (D : Set ℝ) (k : ℕ) (x δ : ℝ) : Prop :=
  ∀ ys : List ℝ, ys.length = k → (∀ y ∈ ys, y ∈ D) →
    F ((x - δ) :: ys) < F (x :: List.replicate k x)

/-- **the order of the aggregate** is the reverse order of its additive quantity.

* `ξ'`: the parameter of the aggregate
* `hξ`: the hypothesis `0 < ξ′`
* `u`, `v`: two lists of values
* `hu`, `hv`: the hypotheses that they are not empty

The result is `fleet ξ′ u < fleet ξ′ v ↔ ∑_{y ∈ v} 2^(−ξ′ y) < ∑_{y ∈ u} 2^(−ξ′ y)`. -/
theorem fleet_lt_iff (ξ' : ℝ) (hξ : 0 < ξ') (u v : List ℝ) (hu : u ≠ []) (hv : v ≠ []) :
    fleet ξ' u < fleet ξ' v ↔ (v.map fun y => (2 : ℝ) ^ (-ξ' * y)).sum
      < (u.map fun y => (2 : ℝ) ^ (-ξ' * y)).sum := by
  rw [← rpow_neg_mul_fleet ξ' hξ.ne' u hu, ← rpow_neg_mul_fleet ξ' hξ.ne' v hv,
    Real.rpow_lt_rpow_left_iff one_lt_two, mul_lt_mul_left_of_neg (neg_lt_zero.2 hξ)]

/-- **the loss in terms of the additive quantity**: with `a = 2^(−ξ′ x)` and `b = 2^(ξ′ δ)` the
sum is `(k + 1) a` before and `b a + ∑ 2^(−ξ′ y_i)` after the loss.

* `ξ'`: the parameter of the aggregate
* `δ`: the loss
* `hξ`: the hypothesis `0 < ξ′`
* `D`: the set of values of the others
* `k`: the number of the others
* `x`: the common value before

The result is that the loss is uncompensable iff `(k + 1 − b) a < ∑_i 2^(−ξ′ y_i)` for all
`y_1, …, y_k ∈ D`. -/
theorem uncompensable_iff_sum (ξ' δ : ℝ) (hξ : 0 < ξ') (D : Set ℝ) (k : ℕ) (x : ℝ) :
    Uncompensable (fleet ξ') D k x δ ↔ ∀ ys : List ℝ, ys.length = k → (∀ y ∈ ys, y ∈ D) →
      ((k : ℝ) + 1 - 2 ^ (ξ' * δ)) * 2 ^ (-ξ' * x) < (ys.map fun y => (2 : ℝ) ^ (-ξ' * y)).sum := by
  have he : (2 : ℝ) ^ (-ξ' * (x - δ)) = 2 ^ (ξ' * δ) * 2 ^ (-ξ' * x) := by
    rw [← Real.rpow_add two_pos]
    congr 1
    ring
  refine forall_congr' fun ys => forall_congr' fun _ => forall_congr' fun _ => ?_
  rw [fleet_lt_iff ξ' hξ _ _ (by simp) (by simp)]
  simp only [List.map_cons, List.sum_cons, List.map_replicate, List.sum_replicate, nsmul_eq_mul, he]
  constructor <;> intro h <;> linarith

/-- the additive quantity of a list of values is non-negative, and positive if the list is not
empty.

* `ξ'`: the parameter of the aggregate
* `ys`: the list of values

The result is `0 ≤ ∑_y 2^(−ξ′ y)`, with `<` for `ys ≠ []`. -/
theorem sum_two_rpow_nonneg (ξ' : ℝ) (ys : List ℝ) :
    0 ≤ (ys.map fun y => (2 : ℝ) ^ (-ξ' * y)).sum ∧
      (ys ≠ [] → 0 < (ys.map fun y => (2 : ℝ) ^ (-ξ' * y)).sum) := by
  have h0 : ∀ l : List ℝ, 0 ≤ (l.map fun y => (2 : ℝ) ^ (-ξ' * y)).sum := fun l =>
    List.sum_nonneg fun a ha => by
      obtain ⟨y, -, rfl⟩ := List.mem_map.1 ha
      exact (Real.rpow_pos_of_pos two_pos _).le
  refine ⟨h0 ys, fun hne => ?_⟩
  cases ys with
  | nil => exact absurd rfl hne
  | cons y l =>
    rw [List.map_cons, List.sum_cons]
    exact add_pos_of_pos_of_nonneg (Real.rpow_pos_of_pos two_pos _) (h0 l)

/-! ### Part (a): values that are not bounded above -/

/-- **Prop. 6(a), for any loss** and any set of values that is not bounded above.

* `ξ'`, `δ`: the parameter of the aggregate and the loss
* `hξ`, `hδ`: the hypotheses `0 < ξ′` and `0 < δ`
* `D`: the set of values of the others
* `hD`: the hypothesis that `D` is not bounded above
* `k`: the number of the others
* `x`: the common value before the loss

The result is that the loss is uncompensable iff `k ≤ 2^(ξ′ δ) − 1`. -/
theorem uncompensable_iff_of_not_bddAbove (ξ' δ : ℝ) (hξ : 0 < ξ') (hδ : 0 < δ) (D : Set ℝ)
    (hD : ¬ BddAbove D) (k : ℕ) (x : ℝ) :
    Uncompensable (fleet ξ') D k x δ ↔ (k : ℝ) ≤ 2 ^ (ξ' * δ) - 1 := by
  have ha : (0 : ℝ) < 2 ^ (-ξ' * x) := Real.rpow_pos_of_pos two_pos _
  have hb : (1 : ℝ) < 2 ^ (ξ' * δ) := Real.one_lt_rpow one_lt_two (mul_pos hξ hδ)
  rw [uncompensable_iff_sum ξ' δ hξ]
  constructor
  · intro h
    by_contra hk
    push Not at hk
    have hk0 : (0 : ℝ) < k := by linarith
    have ht : 0 < ((k : ℝ) + 1 - 2 ^ (ξ' * δ)) * 2 ^ (-ξ' * x) / k :=
      div_pos (mul_pos (by linarith) ha) hk0
    obtain ⟨y, hyD, hy⟩ := not_bddAbove_iff.1 hD
      (-(1 / ξ') * Real.logb 2 (((k : ℝ) + 1 - 2 ^ (ξ' * δ)) * 2 ^ (-ξ' * x) / k))
    have hy' : -ξ' * y < Real.logb 2 (((k : ℝ) + 1 - 2 ^ (ξ' * δ)) * 2 ^ (-ξ' * x) / k) := by
      have h1 := mul_lt_mul_of_pos_left hy hξ
      have h2 : ξ' * (-(1 / ξ') * Real.logb 2 (((k : ℝ) + 1 - 2 ^ (ξ' * δ)) * 2 ^ (-ξ' * x) / k))
          = -Real.logb 2 (((k : ℝ) + 1 - 2 ^ (ξ' * δ)) * 2 ^ (-ξ' * x) / k) := by
        field_simp
      linarith
    have h3 := (lt_div_iff₀ hk0).1 ((Real.lt_logb_iff_rpow_lt one_lt_two ht).1 hy')
    have h4 := h (List.replicate k y) (by simp) fun z hz => by
      rw [List.eq_of_mem_replicate hz]; exact hyD
    rw [List.map_replicate, List.sum_replicate, nsmul_eq_mul] at h4
    linarith
  · intro hk ys hl _
    rcases Nat.eq_zero_or_pos k with h0 | h0
    · subst h0
      refine lt_of_lt_of_le ?_ (sum_two_rpow_nonneg ξ' ys).1
      exact mul_neg_of_neg_of_pos (by push_cast; linarith) ha
    · refine lt_of_le_of_lt ?_ ((sum_two_rpow_nonneg ξ' ys).2 fun hy => ?_)
      · exact mul_nonpos_of_nonpos_of_nonneg (by linarith) ha.le
      · rw [hy] at hl
        exact h0.ne hl

/-- **Proposition 6(a)** (Uncompensability, attainment): lowering `S⁺_0` from `x` to `x − 1` lowers
F⁺ for every choice of new steerabilities of the `k` others iff `k ≤ 2^ξ′ − 1`.

* `ξ'`: the parameter of the aggregate
* `hξ`: the hypothesis `0 < ξ′`
* `k`: the number of the others
* `x`: the common value before the loss

The result is that equivalence, for the aggregate `fleet ξ′` and all reals as new values. -/
theorem prop6a (ξ' : ℝ) (hξ : 0 < ξ') (k : ℕ) (x : ℝ) :
    Uncompensable (fleet ξ') univ k x 1 ↔ (k : ℝ) ≤ 2 ^ ξ' - 1 := by
  have h := uncompensable_iff_of_not_bddAbove ξ' 1 hξ one_pos univ not_bddAbove_univ k x
  rwa [mul_one] at h

/-- **No finite `ξ′` gives uncompensability for all fleet sizes** in case (a).

* `ξ'`: the parameter of the aggregate
* `hξ`: the hypothesis `0 < ξ′`

The result is a number `k` of other robots for which the loss of one bit can be compensated at
every common value `x`. -/
theorem prop6a_no_finite (ξ' : ℝ) (hξ : 0 < ξ') :
    ∃ k : ℕ, ∀ x : ℝ, ¬ Uncompensable (fleet ξ') univ k x 1 := by
  obtain ⟨k, hk⟩ := exists_nat_gt ((2 : ℝ) ^ ξ')
  exact ⟨k, fun x h => by linarith [(prop6a ξ' hξ k x).1 h]⟩

/-! ### Part (b): values at most 0 -/

/-- **the least additive quantity of values at most 0** is the number of robots, attained when all
values are 0.  So the loss is uncompensable iff it cannot be made up by `k` perfectly steerable
robots.

* `ξ'`, `δ`: the parameter of the aggregate and the loss
* `hξ`: the hypothesis `0 < ξ′`
* `D`: the set of values of the others
* `hD`: the hypothesis that every value in `D` is at most 0
* `h0`: the hypothesis `0 ∈ D`
* `k`: the number of the others
* `x`: the common value before the loss

The result is that the loss is uncompensable iff `(k + 1 − 2^(ξ′ δ)) 2^(−ξ′ x) < k`. -/
theorem uncompensable_iff_lt_of_nonpos (ξ' δ : ℝ) (hξ : 0 < ξ') (D : Set ℝ) (hD : ∀ y ∈ D, y ≤ 0)
    (h0 : (0 : ℝ) ∈ D) (k : ℕ) (x : ℝ) :
    Uncompensable (fleet ξ') D k x δ ↔
      ((k : ℝ) + 1 - 2 ^ (ξ' * δ)) * 2 ^ (-ξ' * x) < k := by
  rw [uncompensable_iff_sum ξ' δ hξ]
  constructor
  · intro h
    have h1 := h (List.replicate k 0) (by simp) fun z hz => by
      rw [List.eq_of_mem_replicate hz]; exact h0
    simpa using h1
  · intro h ys hl hy
    refine lt_of_lt_of_le h ?_
    have h1 : ∀ a ∈ ys.map fun y => (2 : ℝ) ^ (-ξ' * y), (1 : ℝ) ≤ a := fun a ha => by
      obtain ⟨y, hy', rfl⟩ := List.mem_map.1 ha
      exact Real.one_le_rpow one_le_two
        (mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.2 hξ.le) (hD y (hy y hy')))
    have h2 := List.length_nsmul_le_sum _ (1 : ℝ) h1
    simpa [hl] using h2

/-- **Prop. 6(b), for any loss** and any set of values with greatest value 0.

* `ξ'`, `δ`: the parameter of the aggregate and the loss
* `hξ`, `hδ`: the hypotheses `0 < ξ′` and `0 < δ`
* `D`: the set of values of the others
* `hD`: the hypothesis that every value in `D` is at most 0
* `h0`: the hypothesis `0 ∈ D`
* `k`: the number of the others
* `x`: the common value before the loss

The result is that the loss is uncompensable iff `k ≤ 2^(ξ′ δ) − 1` or
`−(1/ξ′) log₂(k/(k + 1 − 2^(ξ′ δ))) < x`. -/
theorem uncompensable_iff_of_nonpos (ξ' δ : ℝ) (hξ : 0 < ξ') (hδ : 0 < δ) (D : Set ℝ)
    (hD : ∀ y ∈ D, y ≤ 0) (h0 : (0 : ℝ) ∈ D) (k : ℕ) (x : ℝ) :
    Uncompensable (fleet ξ') D k x δ ↔ (k : ℝ) ≤ 2 ^ (ξ' * δ) - 1 ∨
      -(1 / ξ') * Real.logb 2 (k / (k + 1 - 2 ^ (ξ' * δ))) < x := by
  have ha : (0 : ℝ) < 2 ^ (-ξ' * x) := Real.rpow_pos_of_pos two_pos _
  have hb : (1 : ℝ) < 2 ^ (ξ' * δ) := Real.one_lt_rpow one_lt_two (mul_pos hξ hδ)
  rw [uncompensable_iff_lt_of_nonpos ξ' δ hξ D hD h0]
  rcases le_or_gt (k : ℝ) (2 ^ (ξ' * δ) - 1) with hk | hk
  · refine iff_of_true ?_ (Or.inl hk)
    rcases Nat.eq_zero_or_pos k with h | h
    · subst h
      rw [Nat.cast_zero] at hk ⊢
      exact mul_neg_of_neg_of_pos (by linarith) ha
    · exact lt_of_le_of_lt (mul_nonpos_of_nonpos_of_nonneg (by linarith) ha.le)
        (Nat.cast_pos.2 h)
  · have hk0 : (0 : ℝ) < k := by linarith
    have hc : (0 : ℝ) < (k : ℝ) + 1 - 2 ^ (ξ' * δ) := by linarith
    have h1 : -(1 / ξ') * Real.logb 2 (k / (k + 1 - 2 ^ (ξ' * δ))) < x ↔
        -ξ' * x < Real.logb 2 (k / (k + 1 - 2 ^ (ξ' * δ))) := by
      rw [show -(1 / ξ') * Real.logb 2 (k / (k + 1 - 2 ^ (ξ' * δ)))
        = -Real.logb 2 (k / (k + 1 - 2 ^ (ξ' * δ))) / ξ' by ring, div_lt_iff₀ hξ]
      constructor <;> intro h <;> linarith
    rw [or_iff_right (not_le.2 hk), h1, Real.lt_logb_iff_rpow_lt one_lt_two (div_pos hk0 hc),
      lt_div_iff₀ hc, mul_comm]

/-- **Proposition 6(b)** (Uncompensability, the standard steerability): lowering `S_0` from `x` to
`x − 1` lowers F for every choice of new steerabilities `≤ 0` of the `k` others iff
`k ≤ 2^ξ′ − 1` or `x > −(1/ξ′) log₂(k/(k + 1 − 2^ξ′))`.

* `ξ'`: the parameter of the aggregate
* `hξ`: the hypothesis `0 < ξ′`
* `k`: the number of the others
* `x`: the common value before the loss; the note's `x ≤ 0` is not needed

The result is that equivalence, for the aggregate `fleet ξ′`.  Where the first alternative holds,
the quotient in the second is meaningless in the note; in Lean it is then some real number, which
does not matter for the disjunction. -/
theorem prop6b (ξ' : ℝ) (hξ : 0 < ξ') (k : ℕ) (x : ℝ) :
    Uncompensable (fleet ξ') (Iic 0) k x 1 ↔ (k : ℝ) ≤ 2 ^ ξ' - 1 ∨
      -(1 / ξ') * Real.logb 2 (k / (k + 1 - 2 ^ ξ')) < x := by
  have h := uncompensable_iff_of_nonpos ξ' 1 hξ one_pos (Iic 0) (fun _ hy => hy) self_mem_Iic k x
  rwa [mul_one] at h

/-- **At the common level 0 every loss is uncompensable** in case (b), for every number of robots.

* `ξ'`, `δ`: the parameter of the aggregate and the loss
* `hξ`, `hδ`: the hypotheses `0 < ξ′` and `0 < δ`
* `k`: the number of the others

The result is that the loss of `δ` at `x = 0` is uncompensable by values at most 0. -/
theorem prop6b_zero (ξ' δ : ℝ) (hξ : 0 < ξ') (hδ : 0 < δ) (k : ℕ) :
    Uncompensable (fleet ξ') (Iic 0) k 0 δ := by
  have hb : (1 : ℝ) < 2 ^ (ξ' * δ) := Real.one_lt_rpow one_lt_two (mul_pos hξ hδ)
  rw [uncompensable_iff_lt_of_nonpos ξ' δ hξ (Iic 0) (fun _ hy => hy) self_mem_Iic, mul_zero,
    Real.rpow_zero, mul_one]
  linarith

/-- **For every `k` the loss of one bit is uncompensable once the common level is close enough to
0**, in case (b).

* `ξ'`: the parameter of the aggregate
* `hξ`: the hypothesis `0 < ξ′`
* `k`: the number of the others

The result is a level `x₀ < 0`, which depends on `k`, such that the loss is uncompensable at every
`x > x₀`. -/
theorem prop6b_near_zero (ξ' : ℝ) (hξ : 0 < ξ') (k : ℕ) :
    ∃ x₀ < 0, ∀ x, x₀ < x → Uncompensable (fleet ξ') (Iic 0) k x 1 := by
  have hb : (1 : ℝ) < 2 ^ ξ' := Real.one_lt_rpow one_lt_two hξ
  rcases le_or_gt (k : ℝ) (2 ^ ξ' - 1) with hk | hk
  · exact ⟨-1, by norm_num, fun x _ => (prop6b ξ' hξ k x).2 (Or.inl hk)⟩
  · refine ⟨_, ?_, fun x hx => (prop6b ξ' hξ k x).2 (Or.inr hx)⟩
    have hc : (0 : ℝ) < (k : ℝ) + 1 - 2 ^ ξ' := by linarith
    refine mul_neg_of_neg_of_pos (neg_lt_zero.2 (one_div_pos.2 hξ)) ?_
    exact Real.logb_pos one_lt_two ((one_lt_div hc).2 (by linarith))

/-- **"Close enough to 0" cannot be chosen for all `k` at once**: at every common level `x < 0` the
loss of one bit can be compensated by enough robots, in case (b).

* `ξ'`: the parameter of the aggregate
* `hξ`: the hypothesis `0 < ξ′`
* `x`: the common level
* `hx`: the hypothesis `x < 0`

The result is a number `k` of other robots for which the loss is not uncompensable. -/
theorem prop6b_not_uniform (ξ' : ℝ) (hξ : 0 < ξ') (x : ℝ) (hx : x < 0) :
    ∃ k : ℕ, ¬ Uncompensable (fleet ξ') (Iic 0) k x 1 := by
  have ha : (1 : ℝ) < 2 ^ (-ξ' * x) :=
    Real.one_lt_rpow one_lt_two (mul_pos_of_neg_of_neg (neg_lt_zero.2 hξ) hx)
  have ha' : (0 : ℝ) < 2 ^ (-ξ' * x) - 1 := by linarith
  obtain ⟨k, hk⟩ := exists_nat_gt ((2 ^ ξ' - 1) * 2 ^ (-ξ' * x) / ((2 : ℝ) ^ (-ξ' * x) - 1))
  refine ⟨k, fun h => ?_⟩
  rw [uncompensable_iff_lt_of_nonpos ξ' 1 hξ (Iic 0) (fun _ hy => hy) self_mem_Iic, mul_one] at h
  have h1 := (div_lt_iff₀ ha').1 hk
  linarith

/-! ### The limit `ξ′ → ∞` -/

/-- **The limit of the aggregate for `ξ′ → ∞` is the minimum of the values.**

* `vals`: the robots' values
* `hne`: the hypothesis that there is a robot

The result is `fleet ξ′ vals → min vals` for `ξ′ → ∞`. -/
theorem fleet_tendsto_minD (vals : List ℝ) (hne : vals ≠ []) :
    Tendsto (fun ξ' => fleet ξ' vals) atTop (𝓝 (minD 0 vals)) := by
  have h1 : Tendsto (fun ξ' : ℝ => minD 0 vals - Real.logb 2 vals.length / ξ') atTop
      (𝓝 (minD 0 vals)) := by
    have h2 := (tendsto_const_nhds (x := minD 0 vals)).sub
      ((tendsto_const_nhds (x := Real.logb 2 vals.length)).div_atTop
        (tendsto_id (α := ℝ) (x := atTop)))
    rw [sub_zero] at h2
    exact h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 tendsto_const_nhds ?_ ?_
  · exact (eventually_gt_atTop 0).mono fun ξ' h => (eq16_real ξ' h vals hne).1
  · exact (eventually_gt_atTop 0).mono fun ξ' h => (eq16_real ξ' h vals hne).2

/-- **The minimum makes every loss uncompensable**, for all `k`, all `x` and all sets of values.

* `D`: the set of values of the others
* `k`: the number of the others
* `x`: the common value before the loss
* `δ`: the loss
* `hδ`: the hypothesis `0 < δ`

The result is that the loss is uncompensable for the aggregate `minD 0`. -/
theorem uncompensable_minD (D : Set ℝ) (k : ℕ) (x δ : ℝ) (hδ : 0 < δ) :
    Uncompensable (minD 0) D k x δ := by
  intro ys _ _
  have h1 : minD 0 (x :: List.replicate k x) = x := by
    have h := minD_attained 0 (x :: List.replicate k x) (by simp)
    rcases List.mem_cons.1 h with h | h
    · exact h
    · exact List.eq_of_mem_replicate h
  have h2 := minD_le_member 0 ((x - δ) :: ys) (x - δ) (by simp)
  rw [h1]
  linarith

/-- **The minimum is not strictly increasing in each robot's value**, so the limit violates the
monotonicity part of (sP2).

* `D`: the set of values of the robots
* `x`, `y`: two values
* `hx`, `hy`: the hypotheses that they lie in `D`
* `hxy`: the hypothesis `x < y`

The result is `¬ SPIncreasing D (minD 0)`: the fleets `(x, x)` and `(x, y)` have the same
minimum. -/
theorem not_spIncreasing_minD (D : Set ℝ) (x y : ℝ) (hx : x ∈ D) (hy : y ∈ D) (hxy : x < y) :
    ¬ SPIncreasing D (minD 0) := by
  intro h
  have h1 := h [x] [] x y (by simpa [ValuesIn] using hx) (by simp [ValuesIn]) hx hy hxy
  simp [minD, min_eq_left hxy.le] at h1

/-! ### Without logarithms -/

section Count

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- the additive quantity of F for equal values.

* `K`: the scalars
* `[Field K]`: the field operations of the scalars
* `e`: the exponent
* `c`: the common value
* `k`: the number of further robots

The result is `fleetCount e (c, …, c) = (k + 1) c^e` for `k + 1` robots. -/
theorem fleetCount_replicate {K : Type} [Field K] (e : ℤ) (c : K) (k : ℕ) :
    fleetCount e (c :: List.replicate k c) = ((k : K) + 1) * c ^ e := by
  simp [fleetCount]
  ring

/-- **Prop. 6(a) without logarithms**, for `ξ′ = m` natural and values `c = 2^(S⁺) > 0`: halving
the value of robot 0 raises the additive quantity of F⁺, that is lowers F⁺, for every choice of new
values of the `k` others iff `k + 1 ≤ 2^m`.

* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the ordered field of the scalars
* `m`: the natural parameter `ξ′`
* `k`: the number of the others
* `hm`: the hypothesis `m ≠ 0`
* `c`: the common value before the loss
* `hc`: the hypothesis `0 < c`

The result is that equivalence; the right-hand side is a statement on natural numbers. -/
theorem prop6a_count (m k : ℕ) (hm : m ≠ 0) (c : K) (hc : 0 < c) :
    (∀ cs : List K, cs.length = k → (∀ y ∈ cs, 0 < y) →
      fleetCount (-(m : ℤ)) (c :: List.replicate k c) < fleetCount (-(m : ℤ)) (c / 2 :: cs)) ↔
      k + 1 ≤ 2 ^ m := by
  have ha : 0 < c ^ (-(m : ℤ)) := zpow_pos hc _
  have he : (c / 2) ^ (-(m : ℤ)) = 2 ^ m * c ^ (-(m : ℤ)) := by
    rw [div_zpow, zpow_neg 2, zpow_natCast, div_inv_eq_mul, mul_comm]
  have h2 : ∀ cs : List K, fleetCount (-(m : ℤ)) (c / 2 :: cs)
      = 2 ^ m * c ^ (-(m : ℤ)) + (cs.map fun y => y ^ (-(m : ℤ))).sum := fun cs => by
    rw [fleetCount, List.map_cons, List.sum_cons, he]
  constructor
  · intro h
    by_contra hk
    have hk1 : 2 ^ m ≤ k := by omega
    have hk0 : (0 : K) < k := Nat.cast_pos.2 (lt_of_lt_of_le (by positivity) hk1)
    have hk2 : (2 : K) ^ m ≤ k := by exact_mod_cast hk1
    have hy1 : (1 : K) ≤ max 1 (k / c ^ (-(m : ℤ))) := le_max_left _ _
    have hy0 : (0 : K) < max 1 (k / c ^ (-(m : ℤ))) := lt_of_lt_of_le one_pos hy1
    have h3 := h (List.replicate k (max 1 (k / c ^ (-(m : ℤ))))) (by simp) fun z hz => by
      rw [List.eq_of_mem_replicate hz]; exact hy0
    rw [fleetCount_replicate, h2, List.map_replicate, List.sum_replicate, nsmul_eq_mul] at h3
    have h4 : (k : K) * max 1 (k / c ^ (-(m : ℤ))) ^ (-(m : ℤ)) ≤ c ^ (-(m : ℤ)) := by
      rw [zpow_neg, zpow_natCast, ← div_eq_mul_inv, div_le_iff₀ (pow_pos hy0 m),
        ← div_le_iff₀' ha]
      exact (le_max_right _ _).trans (le_self_pow₀ hy1 hm)
    have h5 := mul_le_mul_of_nonneg_right hk2 ha.le
    linarith
  · intro hk cs hl hy
    have hk2 : (k : K) + 1 ≤ 2 ^ m := by exact_mod_cast hk
    have h3 := mul_le_mul_of_nonneg_right hk2 ha.le
    have h4 : ∀ z ∈ cs.map fun y => y ^ (-(m : ℤ)), 0 < z := fun z hz => by
      obtain ⟨y, hy', rfl⟩ := List.mem_map.1 hz
      exact zpow_pos (hy y hy') _
    rw [fleetCount_replicate, h2]
    cases cs with
    | nil =>
      have h5 : (1 : K) < 2 ^ m := one_lt_pow₀ one_lt_two hm
      have h6 := mul_lt_mul_of_pos_right h5 ha
      obtain rfl : 0 = k := hl
      simpa using h6
    | cons y l =>
      have h5 := List.sum_pos _ h4 (by simp)
      linarith

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- the additive quantity of F for a natural exponent after the loss of robot 0.

* `K`: the scalars
* `[Field K]`: the field operations of the scalars
* `m`, `κ`: the natural exponents `ξ′ζ′` and `1/ζ′`
* `d`: the value of robot 0 before the loss
* `ds`: the values of the others after it

The result is `fleetCount m (2^κ d, ds) = 2^(κ m) d^m + ∑_y y^m`. -/
theorem fleetCount_loss (m κ : ℕ) (d : K) (ds : List K) :
    fleetCount (m : ℤ) (2 ^ κ * d :: ds)
      = 2 ^ (κ * m) * d ^ m + (ds.map fun y => y ^ m).sum := by
  simp only [fleetCount, List.map_cons, List.sum_cons, zpow_natCast, mul_pow, ← pow_mul]

/-- **Prop. 6(b) without logarithms**, for `ζ′ = 1/κ` and `m = ξ′ζ′` natural and values
`d = 2^(−S/ζ′)`, which are at least 1: the loss of one bit of robot 0 multiplies its value by
`2^κ`, and it raises the additive quantity of F, that is lowers F, for every choice of new values
`≥ 1` of the `k` others iff `(k + 1 − 2^(κ m)) d^m < k`.

* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the ordered field of the scalars
* `m`, `κ`: the natural exponents `ξ′ζ′` and `1/ζ′`, so that `ξ′ = κ m`
* `k`: the number of the others
* `d`: the common value before the loss

The result is that equivalence. -/
theorem prop6b_count (m κ k : ℕ) (d : K) :
    (∀ ds : List K, ds.length = k → (∀ y ∈ ds, 1 ≤ y) →
      fleetCount (m : ℤ) (d :: List.replicate k d) < fleetCount (m : ℤ) (2 ^ κ * d :: ds)) ↔
      ((k : K) + 1 - 2 ^ (κ * m)) * d ^ m < k := by
  simp only [fleetCount_loss, fleetCount_replicate, zpow_natCast]
  constructor
  · intro h
    have h1 := h (List.replicate k 1) (by simp) fun z hz => by
      rw [List.eq_of_mem_replicate hz]
    rw [List.map_replicate, List.sum_replicate, one_pow, nsmul_eq_mul, mul_one] at h1
    linarith
  · intro h ds hl hy
    have h1 : ∀ a ∈ ds.map fun y => y ^ m, (1 : K) ≤ a := fun a ha => by
      obtain ⟨y, hy', rfl⟩ := List.mem_map.1 ha
      exact one_le_pow₀ (hy y hy')
    have h2 := List.length_nsmul_le_sum _ (1 : K) h1
    rw [List.length_map, hl, nsmul_eq_mul, mul_one] at h2
    linarith

end Count

end Steerability

end SafeAgents
