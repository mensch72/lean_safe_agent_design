import Trial.GoalFree.OnlyPossibleIff

/-!
# Metrics for which only counts what is possible: weights and costs

A third rule for admissible weights, with a number `r ≥ 1`. Let each outcome `y` have a cost
`d_y ≥ 0`, and let a plan cost `(∑_y d_y^r)^(1/r)`, the sum over the outcomes that it can lead to.
The weights `b` are admissible if for all costs some plan costs at most `∑_y b_y d_y`
(`CostWeights`).

These weights fit the ways in which situations are put together (`costWeights_rule`), so they give a
metric for each `r` (`WeightRule.axioms`). The reason is that sums of powers can be formed in steps:
the least cost of a plan for two situations one after the other is the least cost of a plan for the
first one, if each of its outcomes costs what the best plan for the second one then costs.

With `r = 1` these are the weights of `PlanWeights`, and with a growing `r` they come near to those
of `BlockWeights` (`OnlyPossibleValues.lean`).

Definitions: `planCost`, `CostWeights`, `costGauge`.
-/

namespace SafeAgents

open Pool

namespace GoalFree

/-! ### What a plan costs -/

open Classical in
/-- the cost of a plan, raised to the power `r`: the sum of the powers of the costs of the outcomes
that it can lead to.

* `r`: the exponent, meant to be at least 1
* `S`: the situation
* `d`: the costs of the outcomes, meant to be not negative
* `i`: the plan

The result is a number. -/
noncomputable def planCost (r : ℝ) (S : Situation) (d : S.Out → ℝ) (i : S.menu.Opt) : ℝ :=
  ∑ y, if S.menu.law i y = 0 then 0 else d y ^ r

/-- **For all costs of the outcomes some plan costs at most the weighted sum of the costs**, and no
weight is negative.

* `r`: the exponent, meant to be at least 1
* `S`: the situation
* `b`: the weights

The result is a proposition. -/
def CostWeights (r : ℝ) (S : Situation) (b : S.Out → ℝ) : Prop :=
  (∀ y, 0 ≤ b y) ∧ ∀ d : S.Out → ℝ, (∀ y, 0 ≤ d y) → ∃ i, planCost r S d i ≤ (∑ y, b y * d y) ^ r

variable {r : ℝ} {S T : Situation}

/-- the cost is not negative.

* `hd`: `∀ (y : S.Out), 0 ≤ d y`
* `r`, `S`: the exponent and the situation (implicit)
* `d`: the costs of the outcomes (implicit), with `hd`: not negative
* `i`: the plan

The result is the inequality. -/
theorem planCost_nonneg {d : S.Out → ℝ} (hd : ∀ y, 0 ≤ d y) (i : S.menu.Opt) :
    0 ≤ planCost r S d i := Finset.sum_nonneg fun y _ => by
  split_ifs
  exacts [le_rfl, Real.rpow_nonneg (hd y) _]

/-- the cost if all outcomes cost more by one factor.

* `hd`, `hc`: `∀ (y : S.Out), 0 ≤ d y`; `0 ≤ c`
* `r`, `S`: the exponent and the situation (implicit)
* `d`: the costs of the outcomes (implicit), with `hd`: not negative
* `c`: the factor (implicit), with `hc`: not negative
* `i`: the plan

The result is the equation. -/
theorem planCost_smul {d : S.Out → ℝ} (hd : ∀ y, 0 ≤ d y) {c : ℝ} (hc : 0 ≤ c)
    (i : S.menu.Opt) : planCost r S (fun y => c * d y) i = c ^ r * planCost r S d i := by
  rw [planCost, planCost, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  split_ifs
  · rw [mul_zero]
  · exact Real.mul_rpow hc (hd y)

/-- if every outcome costs 1, then each plan costs at least 1.

* `hS`: `S.Ok`
* `r`: the exponent (implicit)
* `S`: the situation (implicit), with `hS`: its laws
* `i`: the plan

The result is the inequality. -/
theorem one_le_planCost (hS : S.Ok) (i : S.menu.Opt) :
    1 ≤ planCost r S (fun _ => 1) i := by
  obtain ⟨y, hy⟩ := hS.exists_possible i
  refine le_trans (le_of_eq ?_) (Finset.single_le_sum (f := fun y =>
    if S.menu.law i y = 0 then (0 : ℝ) else 1 ^ r) (fun y _ => ?_) (Finset.mem_univ y))
  · rw [ite_eq_right hy, Real.one_rpow]
  · split_ifs
    exacts [le_rfl, Real.rpow_nonneg zero_le_one _]

/-! ### The least weighted cost if every plan costs at least 1 -/

/-- **the least weighted sum of the costs if every plan costs at least 1.** The weights are
admissible if this number is at least 1.

* `r`: the exponent, meant to be at least 1
* `S`: the situation
* `b`: the weights

The result is a number. -/
noncomputable def costGauge (r : ℝ) (S : Situation) (b : S.Out → ℝ) : ℝ :=
  ⨅ d : {d : S.Out → ℝ // (∀ y, 0 ≤ d y) ∧ ∀ i, 1 ≤ planCost r S d i}, ∑ y, b y * d.1 y

/-- the weighted sums have a lower bound.

* `hb`: `∀ (y : S.Out), 0 ≤ b y`
* `r`, `S`: the exponent and the situation (implicit)
* `b`: the weights (implicit), with `hb`: not negative

The result is the property. -/
theorem costGauge_bdd {b : S.Out → ℝ} (hb : ∀ y, 0 ≤ b y) : BddBelow (Set.range
    fun d : {d : S.Out → ℝ // (∀ y, 0 ≤ d y) ∧ ∀ i, 1 ≤ planCost r S d i} =>
      ∑ y, b y * d.1 y) :=
  ⟨0, by
    rintro _ ⟨d, rfl⟩
    exact Finset.sum_nonneg fun y _ => mul_nonneg (hb y) (d.2.1 y)⟩

/-- the least weighted sum is not negative.

* `hb`: `∀ (y : S.Out), 0 ≤ b y`
* `r`, `S`: the exponent and the situation (implicit)
* `b`: the weights (implicit), with `hb`: not negative

The result is the inequality. -/
theorem costGauge_nonneg {b : S.Out → ℝ} (hb : ∀ y, 0 ≤ b y) : 0 ≤ costGauge r S b :=
  Real.iInf_nonneg fun d => Finset.sum_nonneg fun y _ => mul_nonneg (hb y) (d.2.1 y)

/-- the least weighted sum is at most each of them.

* `hb`, `hd`: `∀ (y : S.Out), 0 ≤ b y`; `∀ (y : S.Out), 0 ≤ d y`
* `h`: `∀ (i : S.menu.Opt), 1 ≤ GoalFree.planCost r S d i`
* `r`, `S`: the exponent and the situation (implicit)
* `b`: the weights (implicit), with `hb`: not negative
* `d`: the costs (implicit), with `hd`: not negative, `h`: each plan costs at least 1

The result is the inequality. -/
theorem costGauge_le {b : S.Out → ℝ} (hb : ∀ y, 0 ≤ b y) {d : S.Out → ℝ} (hd : ∀ y, 0 ≤ d y)
    (h : ∀ i, 1 ≤ planCost r S d i) : costGauge r S b ≤ ∑ y, b y * d y :=
  ciInf_le (costGauge_bdd hb) ⟨d, hd, h⟩

/-- some costs come as near to the least weighted sum as one likes.

* `hS`, `hε`: `S.Ok`; `0 < ε`
* `r`: the exponent (implicit)
* `S`: the situation (implicit), with `hS`: its laws
* `b`: the weights
* `ε`: how near (implicit), with `hε`: positive

The result is the existence of the costs. -/
theorem exists_lt_costGauge (hS : S.Ok) (b : S.Out → ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ d : S.Out → ℝ, (∀ y, 0 ≤ d y) ∧ (∀ i, 1 ≤ planCost r S d i) ∧
      ∑ y, b y * d y < costGauge r S b + ε := by
  have : Nonempty {d : S.Out → ℝ // (∀ y, 0 ≤ d y) ∧ ∀ i, 1 ≤ planCost r S d i} :=
    ⟨⟨fun _ => 1, fun _ => zero_le_one, one_le_planCost hS⟩⟩
  obtain ⟨d, hd⟩ := exists_lt_of_ciInf_lt (lt_add_of_pos_right (costGauge r S b) hε)
  exact ⟨d.1, d.2.1, d.2.2, hd⟩

/-- weights that are divided by at most their least weighted sum are admissible.

* `hr`, `hb`, `hx`: `1 ≤ r`; `∀ (y : S.Out), 0 ≤ b y`; `0 < x`
* `h`: `x ≤ GoalFree.costGauge r S b`
* `r`: the exponent (implicit), with `hr`: at least 1
* `S`: the situation (implicit)
* `b`: the weights (implicit), with `hb`: not negative
* `x`: the divisor (implicit), with `hx`: positive, `h`: at most the least weighted sum

The result is the property. -/
theorem costWeights_div (hr : 1 ≤ r) {b : S.Out → ℝ} (hb : ∀ y, 0 ≤ b y) {x : ℝ} (hx : 0 < x)
    (h : x ≤ costGauge r S b) : CostWeights r S fun y => b y / x := by
  have r0 : 0 < r := one_pos.trans_le hr
  refine ⟨fun y => div_nonneg (hb y) hx.le, fun d hd => ?_⟩
  have : Nonempty S.menu.Opt := S.menu.ne
  obtain ⟨i, hi⟩ := Finite.exists_min (planCost r S d)
  refine ⟨i, ?_⟩
  have e : ∑ y, b y / x * d y = (∑ y, b y * d y) / x := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun y _ => by ring
  have s0 : 0 ≤ ∑ y, b y * d y := Finset.sum_nonneg fun y _ => mul_nonneg (hb y) (hd y)
  rw [e]
  rcases eq_or_lt_of_le (planCost_nonneg (r := r) hd i) with c0 | c0
  · rw [← c0]
    exact Real.rpow_nonneg (div_nonneg s0 hx.le) _
  · obtain ⟨c, hc⟩ : ∃ c, c = planCost r S d i ^ (1 / r) := ⟨_, rfl⟩
    have c1 : 0 < c := hc ▸ Real.rpow_pos_of_pos c0 _
    have c2 : c ^ r = planCost r S d i := by
      rw [hc, ← Real.rpow_mul c0.le, one_div_mul_cancel r0.ne', Real.rpow_one]
    have l := costGauge_le (r := r) hb (d := fun y => c⁻¹ * d y)
      (fun y => mul_nonneg (inv_nonneg.2 c1.le) (hd y)) fun j => by
        rw [planCost_smul hd (inv_nonneg.2 c1.le), Real.inv_rpow c1.le, c2,
          ← div_eq_inv_mul, le_div_iff₀ c0, one_mul]
        exact hi j
    have l1 : c ≤ (∑ y, b y * d y) / x := by
      rw [le_div_iff₀ hx]
      have l2 := h.trans l
      have : ∑ y, b y * (c⁻¹ * d y) = c⁻¹ * ∑ y, b y * d y := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun y _ => by ring
      rw [this, ← div_eq_inv_mul, le_div_iff₀ c1] at l2
      linarith
    rw [← c2]
    exact Real.rpow_le_rpow c1.le l1 r0.le

/-! ### The nine demands -/

/-- **these weights fit the ways in which situations are put together**, for each exponent from 1
on.

* `hr`: `1 ≤ r`
* `r`: the exponent (implicit), with `hr`: at least 1

The result is the property. -/
theorem costWeights_rule (hr : 1 ≤ r) : WeightRule (CostWeights r) where
  nonneg h := h.1
  large {S b} hS h := by
    have r0 : 0 < r := one_pos.trans_le hr
    obtain ⟨i, hi⟩ := h.2 (fun _ => 1) fun _ => zero_le_one
    have h1 := (one_le_planCost hS i).trans hi
    have e : ∑ y, b y * (1 : ℝ) = ∑ y, b y := Finset.sum_congr rfl fun y _ => mul_one _
    rw [e] at h1
    by_contra h2
    exact absurd h1 (not_le.2 (Real.rpow_lt_one (Finset.sum_nonneg fun y _ => h.1 y)
      (not_le.1 h2) r0))
  one {S} _ := ⟨fun _ => zero_le_one, fun d hd => by
    obtain ⟨i⟩ : Nonempty S.menu.Opt := S.menu.ne
    refine ⟨i, (Finset.sum_le_sum fun y _ => ?_).trans ((sum_rpow_le_rpow Finset.univ hd hr).trans
      (le_of_eq ?_))⟩
    · split_ifs
      exacts [Real.rpow_nonneg (hd y) _, le_rfl]
    · simp only [one_mul]⟩
  relabel {S T b b'} f g h hb hfg := by
    classical
    refine ⟨hb, fun d hd => ?_⟩
    have r0 : 0 < r := one_pos.trans_le hr
    obtain ⟨D, hD⟩ : ∃ D : T.Out → ℝ, ∀ y', D y' =
      ∑ y, if g y = y' ∧ ∃ j, S.menu.law (f j) y ≠ 0 then d y else 0 := ⟨_, fun _ => rfl⟩
    have t0 : ∀ y y', 0 ≤ if g y = y' ∧ ∃ j, S.menu.law (f j) y ≠ 0 then d y else 0 :=
      fun y y' => by
        split_ifs
        exacts [hd y, le_rfl]
    have D0 : ∀ y', 0 ≤ D y' := fun y' => hD y' ▸ Finset.sum_nonneg fun y _ => t0 y y'
    obtain ⟨j, hj⟩ := h.2 D D0
    refine ⟨f j, le_trans ?_ (hj.trans (Real.rpow_le_rpow
      (Finset.sum_nonneg fun y' _ => mul_nonneg (h.1 y') (D0 y')) ?_ r0.le))⟩
    · have e : planCost r S d (f j)
          = ∑ y', ∑ y, if g y = y' then (if S.menu.law (f j) y = 0 then 0 else d y ^ r) else 0 := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun y _ => by
          rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ _)]
      rw [e]
      refine Finset.sum_le_sum fun y' _ => ?_
      by_cases hy' : T.menu.law j y' = 0
      · rw [ite_eq_left hy']
        refine (Finset.sum_eq_zero fun y _ => ?_).le
        split_ifs with h1 h2
        · rfl
        · exact absurd (h1 ▸ hy') (hfg j y h2).1
        · rfl
      · rw [ite_eq_right hy', hD]
        refine (Finset.sum_le_sum fun y _ => ?_).trans
          (sum_rpow_le_rpow Finset.univ (fun y => t0 y y') hr)
        by_cases h1 : g y = y'
        · by_cases h2 : S.menu.law (f j) y = 0
          · rw [ite_eq_left h1, ite_eq_left h2]
            exact Real.rpow_nonneg (t0 y y') _
          · rw [ite_eq_left h1, ite_eq_right h2, ite_eq_left ⟨h1, j, h2⟩]
        · rw [ite_eq_right h1]
          exact Real.rpow_nonneg (t0 y y') _
    · have e : ∑ y', b' y' * D y'
          = ∑ y, if ∃ j, S.menu.law (f j) y ≠ 0 then b' (g y) * d y else 0 := by
        calc _ = ∑ y', ∑ y, if g y = y' then
              (if ∃ j, S.menu.law (f j) y ≠ 0 then b' (g y) * d y else 0) else 0 := by
              refine Finset.sum_congr rfl fun y' _ => ?_
              rw [hD, Finset.mul_sum]
              refine Finset.sum_congr rfl fun y _ => ?_
              by_cases h1 : g y = y'
              · by_cases h2 : ∃ j, S.menu.law (f j) y ≠ 0
                · rw [ite_eq_left ⟨h1, h2⟩, ite_eq_left h1, ite_eq_left h2, h1]
                · rw [ite_eq_right fun h => h2 h.2, ite_eq_left h1, ite_eq_right h2, mul_zero]
              · rw [ite_eq_right fun h => h1 h.1, ite_eq_right h1, mul_zero]
          _ = _ := by
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun y _ => by
                rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ _)]
      rw [e]
      refine Finset.sum_le_sum fun y _ => ?_
      split_ifs with h1
      · obtain ⟨j, hj⟩ := h1
        exact mul_le_mul_of_nonneg_right (hfg j y hj).2 (hd y)
      · exact mul_nonneg (hb y) (hd y)
  pair {S T b b'} h h' := by
    classical
    refine ⟨fun z => mul_nonneg (h.1 _) (h'.1 _), fun d hd => ?_⟩
    choose j hj using fun y => h'.2 (fun z => d (y, z)) fun z => hd (y, z)
    obtain ⟨D, hD⟩ : ∃ D : S.Out → ℝ, ∀ y, D y = ∑ z, b' z * d (y, z) := ⟨_, fun _ => rfl⟩
    have D0 : ∀ y, 0 ≤ D y := fun y =>
      hD y ▸ Finset.sum_nonneg fun z _ => mul_nonneg (h'.1 z) (hd (y, z))
    obtain ⟨i, hi⟩ := h.2 D D0
    refine ⟨(i, j), ?_⟩
    have e : planCost r (S.andThen T) d (i, j)
        = ∑ y, if S.menu.law i y = 0 then 0 else planCost r T (fun z => d (y, z)) (j y) := by
      refine (Fintype.sum_prod_type _).trans (Finset.sum_congr rfl fun y _ => ?_)
      by_cases h1 : S.menu.law i y = 0
      · rw [ite_eq_left h1]
        refine Finset.sum_eq_zero fun z _ => ite_eq_left ?_
        show S.menu.law i y * _ = 0
        rw [h1, zero_mul]
      · rw [ite_eq_right h1]
        refine Finset.sum_congr rfl fun z _ => ?_
        by_cases h2 : T.menu.law (j y) z = 0
        · rw [ite_eq_left h2]
          refine ite_eq_left ?_
          show _ * T.menu.law (j y) z = 0
          rw [h2, mul_zero]
        · rw [ite_eq_right h2]
          exact ite_eq_right (mul_ne_zero h1 h2)
    rw [e]
    refine (Finset.sum_le_sum fun y _ => ?_).trans (hi.trans (le_of_eq ?_))
    · split_ifs
      · exact le_rfl
      · rw [hD]
        exact hj y
    · congr 1
      refine Eq.trans (Finset.sum_congr rfl fun y _ => ?_) (Fintype.sum_prod_type _).symm
      rw [hD, Finset.mul_sum]
      exact Finset.sum_congr rfl fun z _ => (mul_assoc _ _ _).symm
  split {S T b} hS hT h := by
    classical
    have r0 : 0 < r := one_pos.trans_le hr
    have b0 : ∀ y z, 0 ≤ b (y, z) := fun y z => h.1 _
    refine ⟨fun y => costGauge r T fun z => b (y, z), ⟨fun y => costGauge_nonneg (b0 y),
      fun d hd => ?_⟩, fun y => ?_⟩
    · have : Nonempty S.menu.Opt := S.menu.ne
      obtain ⟨i, hi⟩ := Finite.exists_min (planCost r S d)
      refine ⟨i, ?_⟩
      have s0 : 0 ≤ ∑ y, costGauge r T (fun z => b (y, z)) * d y :=
        Finset.sum_nonneg fun y _ => mul_nonneg (costGauge_nonneg (b0 y)) (hd y)
      have c0 := planCost_nonneg (r := r) hd i
      have root : planCost r S d i = (planCost r S d i ^ (1 / r)) ^ r := by
        rw [← Real.rpow_mul c0, one_div_mul_cancel r0.ne', Real.rpow_one]
      rw [root]
      refine Real.rpow_le_rpow (Real.rpow_nonneg c0 _) ?_ r0.le
      refine le_of_forall_pos_le_add fun ε hε => ?_
      obtain ⟨M, hM⟩ : ∃ M, M = ∑ y, d y + 1 := ⟨_, rfl⟩
      have M0 : 0 < M := hM ▸ add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun y _ => hd y) one_pos
      choose D hD hD1 hD2 using fun y => exists_lt_costGauge (r := r) hT (fun z => b (y, z))
        (div_pos hε M0)
      obtain ⟨⟨i', j⟩, hj⟩ := h.2 (fun w => d w.1 * D w.1 w.2)
        fun w => mul_nonneg (hd _) (hD _ _)
      have l1 : planCost r S d i' ≤ planCost r (S.andThen T) (fun w => d w.1 * D w.1 w.2)
          (i', j) := by
        refine (Finset.sum_le_sum fun y _ => ?_).trans (Fintype.sum_prod_type _).ge
        by_cases h1 : S.menu.law i' y = 0
        · rw [ite_eq_left h1]
          refine Finset.sum_nonneg fun z _ => ?_
          split_ifs
          exacts [le_rfl, Real.rpow_nonneg (mul_nonneg (hd _) (hD _ _)) _]
        · rw [ite_eq_right h1]
          refine (le_mul_of_one_le_right (Real.rpow_nonneg (hd y) _) (hD1 y (j y))).trans ?_
          rw [planCost, Finset.mul_sum]
          refine Finset.sum_le_sum fun z _ => ?_
          by_cases h2 : T.menu.law (j y) z = 0
          · rw [ite_eq_left h2, mul_zero]
            split_ifs
            exacts [le_rfl, Real.rpow_nonneg (mul_nonneg (hd _) (hD _ _)) _]
          · rw [ite_eq_right h2, ← Real.mul_rpow (hd y) (hD y z)]
            exact (ite_eq_right (mul_ne_zero h1 h2)).ge
      have l2 : ∑ w : S.Out × T.Out, b w * (d w.1 * D w.1 w.2)
          ≤ ∑ y, costGauge r T (fun z => b (y, z)) * d y + ε := by
        calc _ = ∑ y, d y * ∑ z, b (y, z) * D y z := by
              refine (Fintype.sum_prod_type _).trans (Finset.sum_congr rfl fun y _ => ?_)
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun z _ => by ring
          _ ≤ ∑ y, d y * (costGauge r T (fun z => b (y, z)) + ε / M) :=
              Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hD2 y).le (hd y)
          _ = ∑ y, costGauge r T (fun z => b (y, z)) * d y + (∑ y, d y) * (ε / M) := by
              rw [Finset.sum_mul, ← Finset.sum_add_distrib]
              exact Finset.sum_congr rfl fun y _ => by ring
          _ ≤ _ := by
              have : (∑ y, d y) * (ε / M) ≤ M * (ε / M) :=
                mul_le_mul_of_nonneg_right (by linarith) (div_pos hε M0).le
              rw [mul_div_cancel₀ _ M0.ne'] at this
              linarith
      have l3 := Real.rpow_le_rpow c0 ((hi i').trans (l1.trans hj)) (one_div_pos.2 r0).le
      have w0 : 0 ≤ ∑ w : S.Out × T.Out, b w * (d w.1 * D w.1 w.2) :=
        Finset.sum_nonneg fun w _ => mul_nonneg (h.1 w) (mul_nonneg (hd _) (hD _ _))
      refine l3.trans (le_trans (le_of_eq ?_) l2)
      exact (Real.rpow_mul w0 _ _).symm.trans (by
        rw [mul_one_div_cancel r0.ne', Real.rpow_one])
    · rcases eq_or_lt_of_le (costGauge_nonneg (r := r) (b0 y)) with h' | h'
      · exact Or.inl h'.symm
      · exact Or.inr (costWeights_div hr (b0 y) h' le_rfl)
  join {S T b b' l m} h h' l0 m0 lm := by
    refine ⟨fun y => ?_, fun d hd => ?_⟩
    · rcases y with y | y
      · exact mul_nonneg l0 (h.1 y)
      · exact mul_nonneg m0 (h'.1 y)
    have r0 : 0 < r := one_pos.trans_le hr
    obtain ⟨i, hi⟩ := h.2 (fun y => d (Sum.inl y)) fun y => hd _
    obtain ⟨j, hj⟩ := h'.2 (fun y => d (Sum.inr y)) fun y => hd _
    obtain ⟨u, hu⟩ : ∃ u, u = ∑ y, b y * d (Sum.inl y) := ⟨_, rfl⟩
    obtain ⟨v, hv⟩ : ∃ v, v = ∑ y, b' y * d (Sum.inr y) := ⟨_, rfl⟩
    have u0 : 0 ≤ u := hu ▸ Finset.sum_nonneg fun y _ => mul_nonneg (h.1 y) (hd _)
    have v0 : 0 ≤ v := hv ▸ Finset.sum_nonneg fun y _ => mul_nonneg (h'.1 y) (hd _)
    rw [← hu] at hi
    rw [← hv] at hj
    have e : ∑ w : S.Out ⊕ T.Out, Sum.elim (fun y => l * b y) (fun y => m * b' y) w * d w
        = l * u + m * v := by
      rw [Fintype.sum_sum_type, hu, hv, Finset.mul_sum, Finset.mul_sum]
      exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun y _ => mul_assoc _ _ _)
        (Finset.sum_congr rfl fun y _ => mul_assoc _ _ _)
    rcases le_total u v with huv | huv
    · refine ⟨Sum.inl i, le_trans (le_of_eq ?_) (hi.trans (Real.rpow_le_rpow u0 ?_ r0.le))⟩
      · refine (Fintype.sum_sum_type _).trans ?_
        have : ∑ z : T.Out, (if (S.choice T).menu.law (Sum.inl i) (Sum.inr z) = 0 then (0 : ℝ)
            else d (Sum.inr z) ^ r) = 0 := Finset.sum_eq_zero fun z _ => ite_eq_left rfl
        rw [this, add_zero]
        rfl
      · refine le_trans ?_ e.ge
        nlinarith
    · refine ⟨Sum.inr j, le_trans (le_of_eq ?_) (hj.trans (Real.rpow_le_rpow v0 ?_ r0.le))⟩
      · refine (Fintype.sum_sum_type _).trans ?_
        have : ∑ z : S.Out, (if (S.choice T).menu.law (Sum.inr j) (Sum.inl z) = 0 then (0 : ℝ)
            else d (Sum.inl z) ^ r) = 0 := Finset.sum_eq_zero fun z _ => ite_eq_left rfl
        rw [this, zero_add]
        rfl
      · refine le_trans ?_ e.ge
        nlinarith
  part {S T b} hS hT h := by
    have r0 : 0 < r := one_pos.trans_le hr
    have b1 : ∀ y, 0 ≤ b (Sum.inl y) := fun y => h.1 _
    have b2 : ∀ y, 0 ≤ b (Sum.inr y) := fun y => h.1 _
    obtain ⟨x, hx⟩ : ∃ x, x = costGauge r S fun y => b (Sum.inl y) := ⟨_, rfl⟩
    obtain ⟨x', hx'⟩ : ∃ x, x = costGauge r T fun y => b (Sum.inr y) := ⟨_, rfl⟩
    have x0 : 0 ≤ x := hx ▸ costGauge_nonneg b1
    have x0' : 0 ≤ x' := hx' ▸ costGauge_nonneg b2
    have h1 : 1 ≤ x + x' := by
      refine le_of_forall_pos_le_add fun ε hε => ?_
      obtain ⟨d, d0, d1, d2⟩ := exists_lt_costGauge (r := r) hS (fun y => b (Sum.inl y))
        (half_pos hε)
      obtain ⟨d', d0', d1', d2'⟩ := exists_lt_costGauge (r := r) hT (fun y => b (Sum.inr y))
        (half_pos hε)
      have e0 : ∀ w, 0 ≤ Sum.elim d d' w := fun w => by
        rcases w with y | y
        exacts [d0 y, d0' y]
      obtain ⟨i, hi⟩ := h.2 (Sum.elim d d') e0
      have e : ∑ w : S.Out ⊕ T.Out, b w * Sum.elim d d' w
          = ∑ y, b (Sum.inl y) * d y + ∑ y, b (Sum.inr y) * d' y := Fintype.sum_sum_type _
      have c : 1 ≤ planCost r (S.choice T) (Sum.elim d d') i := by
        rcases i with i | i
        · refine (d1 i).trans (le_trans (le_of_eq ?_) (Fintype.sum_sum_type _).ge)
          have : ∑ z : T.Out, (if (S.choice T).menu.law (Sum.inl i) (Sum.inr z) = 0 then (0 : ℝ)
              else d' z ^ r) = 0 := Finset.sum_eq_zero fun z _ => ite_eq_left rfl
          exact ((congrArg _ this).trans (add_zero _)).symm
        · refine (d1' i).trans (le_trans (le_of_eq ?_) (Fintype.sum_sum_type _).ge)
          have : ∑ z : S.Out, (if (S.choice T).menu.law (Sum.inr i) (Sum.inl z) = 0 then (0 : ℝ)
              else d z ^ r) = 0 := Finset.sum_eq_zero fun z _ => ite_eq_left rfl
          exact ((congrArg (· + _) this).trans (zero_add _)).symm
      have s0 : 0 ≤ ∑ w : S.Out ⊕ T.Out, b w * Sum.elim d d' w :=
        Finset.sum_nonneg fun w _ => mul_nonneg (h.1 w) (e0 w)
      have s1 : 1 ≤ ∑ w : S.Out ⊕ T.Out, b w * Sum.elim d d' w := by
        by_contra h2
        exact absurd (c.trans hi) (not_le.2 (Real.rpow_lt_one s0 (not_le.1 h2) r0))
      rw [e] at s1
      linarith
    have p : 0 < x + x' := one_pos.trans_le h1
    refine ⟨x / (x + x'), x' / (x + x'), div_nonneg x0 p.le, div_nonneg x0' p.le, by
      rw [← add_div, div_self p.ne'], ?_, ?_⟩
    · rcases eq_or_lt_of_le x0 with h' | h'
      · exact Or.inl (by rw [← h', zero_div])
      · exact Or.inr (costWeights_div hr b1 (div_pos h' p)
          ((div_le_self x0 h1).trans hx.le))
    · rcases eq_or_lt_of_le x0' with h' | h'
      · exact Or.inl (by rw [← h', zero_div])
      · exact Or.inr (costWeights_div hr b2 (div_pos h' p)
          ((div_le_self x0' h1).trans hx'.le))
  ofLot {C _ γ S b} hγ h := by
    classical
    refine ⟨fun w => (h w.1).1 w.2, fun d hd => ?_⟩
    choose f hf using fun c => (h c).2 (fun y => d ⟨c, y⟩) fun y => hd _
    refine ⟨f, ?_⟩
    have e : planCost r (lot γ S) d f = ∑ c, planCost r (S c) (fun y => d ⟨c, y⟩) (f c) := by
      refine (Fintype.sum_sigma _).trans (Finset.sum_congr rfl fun c _ =>
        Finset.sum_congr rfl fun y _ => ?_)
      by_cases h1 : (S c).menu.law (f c) y = 0
      · rw [ite_eq_left h1]
        refine ite_eq_left ?_
        show γ c * _ = 0
        rw [h1, mul_zero]
      · rw [ite_eq_right h1]
        exact ite_eq_right (mul_ne_zero (hγ c).ne' h1)
    rw [e]
    refine (Finset.sum_le_sum fun c _ => hf c).trans ((sum_rpow_le_rpow Finset.univ (fun c =>
      Finset.sum_nonneg fun y _ => mul_nonneg ((h c).1 y) (hd _)) hr).trans (le_of_eq ?_))
    congr 1
    exact (Fintype.sum_sigma fun w : Σ c, (S c).Out => b w * d w).symm

end GoalFree

end SafeAgents
