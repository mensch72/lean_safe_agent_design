import SafeAgents.Rules.HierOwn
import Trial.Rules.TeamWeak

/-!
# The rule in units of the present lack, on whole hierarchies of models

`Trial/Power/DecisionAhead.lean` characterises the rule `π(a) ∝ exp (−β c(a)/u)`, whose choices do
not become careless when much lies ahead in any case. Here `c(a) = E_a V_L` is the lack of power
that lies ahead after `a`, and `u = 2^(−η P(s))` is the present lack per unit of time. So `c(a)/u`
is a time: for so long the present lack would have to go on to add up to as much. `P(s)` depends on
what the robot does now, so the rule is an equation for the behaviour.

* **`OpenHier.present_picked`**: if every play ends, at least one behaviour fits, and exactly one of
  those that fit has in every situation the greatest `P(s)` among the choices that solve the
  equation there with the same later choices.
* **`OpenHier.present_order`**: of two solutions in a situation the one with more present power also
  has the smaller mean of `c(a)`. `Present.mean_cost_anti`: a stronger soft choice has a lower mean
  cost.
* **`OpenHier.present_exactly_one`**: exactly one behaviour fits if `β K R < 4 m²` in every
  situation. Here `m` is the least present lack, `K` says how strongly the present lack depends on
  the lottery of the robot, and `R` how much the numbers `c(a)` differ. If what the robot does now
  does not change what people can do now, `K = 0`.
* **`Present.three_fit`**: with two actions there can be three solutions. A careless robot leaves
  the person little power now, and then a later loss seems small.
* `OpenHier.present_odds`: the odds of two actions read only the difference of the two numbers
  `c(a)`, so what lies ahead in any case has no influence.
-/

namespace SafeAgents

open Hierarchy Constrained Finset

namespace Present

variable {A : Type} {t : Finset A} {c : A → ℝ} {u : (A → ℝ) → ℝ} {b : ℝ}

/-- **A lottery solves the rule in units of the present lack**, where the present lack depends on
the lottery itself: `x(a) ∝ exp (−b c(a)/u(x))`.

* `A`: the actions (implicit)
* `t`, `c`: the available actions and their costs
* `u`: the present lack, as a function of the lottery
* `b`: how strongly the rule prefers lower costs, not negative where this is needed
* `x`: the lottery

The result is that proposition. -/
def Solves (t : Finset A) (c : A → ℝ) (u : (A → ℝ) → ℝ) (b : ℝ) (x : A → ℝ) : Prop :=
  x ∈ lawsOn t.toList ∧ ∀ a ∈ t, x a =
    Real.exp (-(b * c a / u x)) / ∑ k ∈ t, Real.exp (-(b * c k / u x))

/-- **The stronger a soft choice, the lower its mean cost.**

* `A`: the actions (implicit)
* `t`, `c`: the available actions and their costs
* `ht`: there is an available action
* `s`, `r`, `h`: two strengths, the second at least as great as the first

The result is an inequality. -/
theorem mean_cost_anti (ht : t.Nonempty) (c : A → ℝ) {s r : ℝ} (h : s ≤ r) :
    ∑ a ∈ t, Real.exp (-(r * c a)) / (∑ k ∈ t, Real.exp (-(r * c k))) * c a ≤
      ∑ a ∈ t, Real.exp (-(s * c a)) / (∑ k ∈ t, Real.exp (-(s * c k))) * c a := by
  have hR : 0 < ∑ k ∈ t, Real.exp (-(r * c k)) := sum_pos (fun _ _ => Real.exp_pos _) ht
  have hS : 0 < ∑ k ∈ t, Real.exp (-(s * c k)) := sum_pos (fun _ _ => Real.exp_pos _) ht
  have e : ∀ q, ∑ a ∈ t, Real.exp (-(q * c a)) / (∑ k ∈ t, Real.exp (-(q * c k))) * c a =
      (∑ a ∈ t, Real.exp (-(q * c a)) * c a) / ∑ k ∈ t, Real.exp (-(q * c k)) := fun q => by
    rw [sum_div]
    exact sum_congr rfl fun a _ => by ring
  rw [e, e, div_le_div_iff₀ hR hS, sum_mul_sum, sum_mul_sum]
  have h1 : ∑ i ∈ t, ∑ j ∈ t, Real.exp (-(r * c i)) * c i * Real.exp (-(s * c j)) =
      ∑ i ∈ t, ∑ j ∈ t, Real.exp (-(r * c j)) * c j * Real.exp (-(s * c i)) := sum_comm
  have h2 : ∑ i ∈ t, ∑ j ∈ t, Real.exp (-(s * c i)) * c i * Real.exp (-(r * c j)) =
      ∑ i ∈ t, ∑ j ∈ t, Real.exp (-(s * c j)) * c j * Real.exp (-(r * c i)) := sum_comm
  have h3 : 0 ≤ ∑ i ∈ t, ∑ j ∈ t, (c i - c j) *
      (Real.exp (-(s * c i)) * Real.exp (-(r * c j)) -
        Real.exp (-(r * c i)) * Real.exp (-(s * c j))) := by
    refine sum_nonneg fun i _ => sum_nonneg fun j _ => ?_
    rw [← Real.exp_add, ← Real.exp_add]
    rcases le_total (c i) (c j) with hij | hij
    · refine mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 hij) (sub_nonpos.2 (Real.exp_le_exp.2 ?_))
      nlinarith [mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 hij)]
    · refine mul_nonneg (sub_nonneg.2 hij) (sub_nonneg.2 (Real.exp_le_exp.2 ?_))
      nlinarith [mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 hij)]
  have h4 : ∑ i ∈ t, ∑ j ∈ t, (c i - c j) *
      (Real.exp (-(s * c i)) * Real.exp (-(r * c j)) -
        Real.exp (-(r * c i)) * Real.exp (-(s * c j))) =
      ∑ i ∈ t, ∑ j ∈ t, Real.exp (-(s * c i)) * c i * Real.exp (-(r * c j)) -
        ∑ i ∈ t, ∑ j ∈ t, Real.exp (-(r * c i)) * c i * Real.exp (-(s * c j)) -
        (∑ i ∈ t, ∑ j ∈ t, Real.exp (-(r * c j)) * c j * Real.exp (-(s * c i)) * 1 -
          ∑ i ∈ t, ∑ j ∈ t, Real.exp (-(r * c j)) * c j * Real.exp (-(s * c i)) * 1) +
        (∑ i ∈ t, ∑ j ∈ t, Real.exp (-(s * c j)) * c j * Real.exp (-(r * c i)) -
          ∑ i ∈ t, ∑ j ∈ t, Real.exp (-(r * c j)) * c j * Real.exp (-(s * c i))) := by
    simp only [← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  rw [h4, sub_self, sub_zero, ← h1, ← h2] at h3
  linarith

/-- **The less the present lack, the more careful is the choice**: of two solutions the one with the
smaller present lack has the lower mean cost.

* `A`, `t`, `c`, `u`, `b`, `x`: as in `Solves`
* `y`, `hx`, `hy`: two lotteries that solve the rule
* `hb`: how strongly the rule prefers lower costs, not negative where this is needed
* `h0`, `h`: the present lack is positive under the first one, and not smaller under the second one

The result is an inequality. -/
theorem Solves.order {x y : A → ℝ} (hx : Solves t c u b x) (hy : Solves t c u b y) (hb : 0 ≤ b)
    (h0 : 0 < u x) (h : u x ≤ u y) : ∑ a ∈ t, x a * c a ≤ ∑ a ∈ t, y a * c a := by
  have ht := laws_nonempty hx.1
  have h1 := mean_cost_anti ht c (div_le_div_of_nonneg_left hb h0 h)
  have e : ∀ q a, b / q * c a = b * c a / q := fun q a => by ring
  simp only [e] at h1
  have h2 : ∑ a ∈ t, x a * c a =
      ∑ a ∈ t, Real.exp (-(b * c a / u x)) / (∑ k ∈ t, Real.exp (-(b * c k / u x))) * c a :=
    sum_congr rfl fun a ha => by rw [hx.2 a ha]
  have h3 : ∑ a ∈ t, y a * c a =
      ∑ a ∈ t, Real.exp (-(b * c a / u y)) / (∑ k ∈ t, Real.exp (-(b * c k / u y))) * c a :=
    sum_congr rfl fun a ha => by rw [hy.2 a ha]
  rw [h2, h3]
  exact h1

/-- Two solutions with the same present lack are equal.

* `A`, `t`, `c`, `u`, `b`, `x`: as in `Solves`
* `y`, `hx`, `hy`: two lotteries that solve the rule
* `h`: the present lack is the same under both

The result is an equation. -/
theorem Solves.same {x y : A → ℝ} (hx : Solves t c u b x) (hy : Solves t c u b y)
    (h : u x = u y) : x = y :=
  lawsOn_ext hx.1 hy.1 fun a ha => by
    have ha' := Finset.mem_toList.1 ha
    rw [hx.2 a ha', hy.2 a ha', h]

/-- **Exactly one lottery solves the rule if it is soft enough**, that is if `b K R < 4 m²`.

* `A`, `t`, `c`, `u`, `b`, `x`: as in `Solves`
* `y`, `hx`, `hy`: two lotteries that solve the rule
* `hb`: how strongly the rule prefers lower costs, not negative where this is needed
* `m`, `hm`, `hu`: the present lack is at least `m`, a positive number, under every lottery
* `K`, `hK`, `hK'`: the present lack changes by at most `K` times the distance of two lotteries
* `R`, `hR`: the costs differ by at most `R`
* `h`: the rule is soft enough

The result is an equation. -/
theorem Solves.unique {x y : A → ℝ} (hx : Solves t c u b x) (hy : Solves t c u b y) (hb : 0 ≤ b)
    {m K R : ℝ} (hm : 0 < m) (hu : ∀ x ∈ lawsOn t.toList, m ≤ u x) (hK : 0 ≤ K)
    (hK' : ∀ x ∈ lawsOn t.toList, ∀ y ∈ lawsOn t.toList, u x - u y ≤ K * apart t x y)
    (hR : ∀ a ∈ t, ∀ a' ∈ t, c a - c a' ≤ R) (h : b * K * R < 4 * m ^ 2) : x = y := by
  wlog hxy : u x ≤ u y generalizing x y
  · exact (this hy hx (le_of_not_ge hxy)).symm
  refine hx.same hy (le_antisymm hxy (not_lt.1 fun hlt => ?_))
  have h1 := hu x hx.1
  have h2 := hu y hy.1
  have hx0 : 0 < u x := hm.trans_le h1
  have hy0 : 0 < u y := hm.trans_le h2
  have hR0 : 0 ≤ R := by
    obtain ⟨a, ha⟩ := laws_nonempty hx.1
    linarith [hR a ha a ha]
  have h3 : apart t y x ≤ b * R * (1 / u x - 1 / u y) / 4 := by
    refine soft_apart hy.1 hx.1 hy.2 hx.2 fun a ha a' ha' => ?_
    have h4 : 0 ≤ b * (1 / u x - 1 / u y) :=
      mul_nonneg hb (sub_nonneg.2 (one_div_le_one_div_of_le hx0 hxy))
    calc -(b * c a / u y) - -(b * c a / u x) - (-(b * c a' / u y) - -(b * c a' / u x)) =
          b * (1 / u x - 1 / u y) * (c a - c a') := by ring
      _ ≤ b * (1 / u x - 1 / u y) * R := mul_le_mul_of_nonneg_left (hR a ha a' ha') h4
      _ = b * R * (1 / u x - 1 / u y) := by ring
  have h5 : 1 / u x - 1 / u y ≤ (u y - u x) / m ^ 2 := by
    rw [div_sub_div _ _ hx0.ne' hy0.ne', one_mul, mul_one]
    refine div_le_div_of_nonneg_left (sub_nonneg.2 hxy) (by positivity) ?_
    rw [sq]
    exact mul_le_mul h1 h2 hm.le hx0.le
  have h6 : u y - u x ≤ K * (b * R * ((u y - u x) / m ^ 2) / 4) :=
    (hK' y hy.1 x hx.1).trans (mul_le_mul_of_nonneg_left (h3.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left h5 (mul_nonneg hb hR0)) (by norm_num))) hK)
  have h7 : K * (b * R * ((u y - u x) / m ^ 2) / 4) =
      (b * K * R) / (4 * m ^ 2) * (u y - u x) := by
    field_simp
  have h8 : (b * K * R) / (4 * m ^ 2) < 1 := (div_lt_one (by positivity)).2 h
  rw [h7] at h6
  nlinarith [mul_lt_mul_of_pos_right h8 (sub_pos.2 hlt)]

/-! ### Three behaviours that fit -/

/-- The present lack of a person who can do ten things if the robot stays out of the way and one
thing if it stands in the way, for `ζ = 1` and `η = 8`, in units of the least lack: `(V/10)^(−8)`
with `V = 10 − 9 x`, where `x` is the chance that the robot is in the way.

* `x`: the lottery

The result is a number. -/
noncomputable def lackOf (x : Bool → ℝ) : ℝ := ((1 - 9 / 10 * x true) ^ 8)⁻¹

/-- The lottery over two actions with the odds `e^(−r)` for the action `true`.

* `r`: the number `r`; in the theorem it solves the equation
* `a`: an action; `true` means that the robot stands in the way

The result is the chance of the action. -/
noncomputable def lawOf (r : ℝ) (a : Bool) : ℝ :=
  if a then 1 / (1 + Real.exp r) else 1 - 1 / (1 + Real.exp r)

/-- When this lottery solves the rule: an equation for the one number `r`.

* `r`, `h`: the number `r`; in the theorem it solves the equation

The result is that it solves the rule. -/
theorem solves_lawOf {r : ℝ} (h : 5 * (1 - 9 / 10 * (1 / (1 + Real.exp r))) ^ 8 = r) :
    Solves univ (fun a : Bool => if a then 1 else 0) lackOf 5 (lawOf r) := by
  have hE := Real.exp_pos r
  have h0 : (0 : ℝ) < 1 + Real.exp r := by positivity
  have h1 : 1 / (1 + Real.exp r) ≤ 1 := (div_le_one h0).2 (by linarith)
  have hu : ∀ v : ℝ, v / lackOf (lawOf r) = v * (1 - 9 / 10 * (1 / (1 + Real.exp r))) ^ 8 :=
    fun v => by
      rw [lackOf, div_inv_eq_mul]
      rfl
  refine ⟨⟨fun a => ?_, fun a ha => absurd (Finset.mem_toList.2 (mem_univ a)) ha, ?_⟩, ?_⟩
  · cases a
    · exact sub_nonneg.2 h1
    · exact (one_div_pos.2 h0).le
  · rw [Finset.sum_map_toList, Fintype.sum_bool]
    show 1 / (1 + Real.exp r) + (1 - 1 / (1 + Real.exp r)) = 1
    ring
  · have h2 : Real.exp (-r) * Real.exp r = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have h3 := Real.exp_pos (-r)
    intro a _
    rw [Fintype.sum_bool]
    simp only [hu, ite_true, Bool.false_eq_true, ite_false, mul_one, mul_zero, zero_mul, neg_zero,
      Real.exp_zero, h]
    cases a
    · show 1 - 1 / (1 + Real.exp r) = _
      simp only [Bool.false_eq_true, ite_false, zero_mul, neg_zero, Real.exp_zero, mul_zero]
      rw [eq_div_iff (by positivity), sub_mul, div_mul_eq_mul_div, sub_eq_iff_eq_add,
        ← sub_eq_iff_eq_add', eq_div_iff h0.ne']
      nlinarith
    · show 1 / (1 + Real.exp r) = _
      simp only [ite_true, mul_one, h]
      rw [div_eq_div_iff h0.ne' (by positivity)]
      nlinarith

/-- **Three behaviours can fit.** The robot is in the way of the person with a chance below 0.02,
between 0.04 and 0.27, or above 0.37, and each of the three solves the rule.

The result is that there are three such lotteries. -/
theorem three_fit : ∃ x y z : Bool → ℝ,
    Solves univ (fun a : Bool => if a then 1 else 0) lackOf 5 x ∧
      Solves univ (fun a : Bool => if a then 1 else 0) lackOf 5 y ∧
      Solves univ (fun a : Bool => if a then 1 else 0) lackOf 5 z ∧
      x true < 2 / 100 ∧ 4 / 100 < y true ∧ y true < 27 / 100 ∧ 37 / 100 < z true := by
  have e1 := Real.exp_one_gt_d9
  have e2 := Real.exp_one_lt_d9
  have e3 : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
  have e4 : Real.exp 4 = Real.exp 1 ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
  have e5 : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
  have h3 : 20 < Real.exp 3 := by
    rw [e3]
    calc (20 : ℝ) < 2.7182818283 ^ 3 := by norm_num
      _ < Real.exp 1 ^ 3 := pow_lt_pow_left₀ e1 (by norm_num) (by norm_num)
  have h3' : Real.exp 3 < 21 := by
    rw [e3]
    calc Real.exp 1 ^ 3 < 2.7182818286 ^ 3 := pow_lt_pow_left₀ e2 (Real.exp_pos _).le (by norm_num)
      _ < 21 := by norm_num
  have h4 : 54 < Real.exp 4 := by
    rw [e4]
    calc (54 : ℝ) < 2.7182818283 ^ 4 := by norm_num
      _ < Real.exp 1 ^ 4 := pow_lt_pow_left₀ e1 (by norm_num) (by norm_num)
  have h2 : Real.exp (1 / 2) < 165 / 100 := by
    refine lt_of_pow_lt_pow_left₀ 2 (by norm_num) ?_
    rw [e5]
    norm_num at e2 ⊢
    linarith
  set f : ℝ → ℝ := fun r => 5 * (1 - 9 / 10 * (1 / (1 + Real.exp r))) ^ 8 - r with hf
  have hc : Continuous f := by
    have h : ∀ r : ℝ, 1 + Real.exp r ≠ 0 := fun r => by positivity
    fun_prop (disch := exact h _)
  have hq : ∀ {r k : ℝ}, 0 < k → k < 1 + Real.exp r → 1 / (1 + Real.exp r) < 1 / k :=
    fun hk h => one_div_lt_one_div_of_lt hk h
  have f0 : 0 ≤ f 0 := by
    simp only [hf, Real.exp_zero]
    norm_num
  have fh : f (1 / 2) ≤ 0 := by
    have h : 1 / (265 / 100) < 1 / (1 + Real.exp (1 / 2)) :=
      one_div_lt_one_div_of_lt (by positivity) (by linarith)
    have h' : 1 / (1 + Real.exp (1 / 2)) ≤ 1 :=
      (div_le_one (by positivity)).2 (by linarith [Real.exp_pos (1 / 2 : ℝ)])
    have h'' : (1 - 9 / 10 * (1 / (1 + Real.exp (1 / 2)))) ^ 8 ≤ (67 / 100) ^ 8 :=
      pow_le_pow_left₀ (by linarith) (by norm_num at h ⊢; linarith) 8
    simp only [hf]
    norm_num at h'' ⊢
    linarith
  have f1 : f 1 ≤ 0 := by
    have h : 1 / (372 / 100) < 1 / (1 + Real.exp 1) :=
      one_div_lt_one_div_of_lt (by positivity) (by norm_num at e2 ⊢; linarith)
    have h' : 1 / (1 + Real.exp 1) ≤ 1 :=
      (div_le_one (by positivity)).2 (by linarith [Real.exp_pos (1 : ℝ)])
    have h'' : (1 - 9 / 10 * (1 / (1 + Real.exp 1))) ^ 8 ≤ (76 / 100) ^ 8 :=
      pow_le_pow_left₀ (by linarith) (by norm_num at h ⊢; linarith) 8
    simp only [hf]
    norm_num at h'' ⊢
    linarith
  have f3 : 0 ≤ f 3 := by
    have h := hq (r := 3) (k := 21) (by norm_num) (by linarith)
    have h'' : (95 / 100) ^ 8 ≤ (1 - 9 / 10 * (1 / (1 + Real.exp 3))) ^ 8 :=
      pow_le_pow_left₀ (by norm_num) (by linarith) 8
    simp only [hf]
    norm_num at h'' ⊢
    linarith
  have f4 : 0 ≤ f 4 := by
    have h := hq (r := 4) (k := 55) (by norm_num) (by linarith)
    have h'' : (98 / 100) ^ 8 ≤ (1 - 9 / 10 * (1 / (1 + Real.exp 4))) ^ 8 :=
      pow_le_pow_left₀ (by norm_num) (by linarith) 8
    simp only [hf]
    norm_num at h'' ⊢
    linarith
  have f5 : f 5 ≤ 0 := by
    have h0 : 0 < 1 / (1 + Real.exp 5) := by positivity
    have h' : 1 / (1 + Real.exp 5) ≤ 1 :=
      (div_le_one (by positivity)).2 (by linarith [Real.exp_pos (5 : ℝ)])
    have h'' : (1 - 9 / 10 * (1 / (1 + Real.exp 5))) ^ 8 ≤ 1 :=
      pow_le_one₀ (by linarith) (by linarith)
    simp only [hf]
    linarith
  obtain ⟨z, hz, hz'⟩ := intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 1 / 2) hc.continuousOn
    (show (0 : ℝ) ∈ Set.Icc (f (1 / 2)) (f 0) from ⟨fh, f0⟩)
  obtain ⟨y, hy, hy'⟩ := intermediate_value_Icc (by norm_num : (1 : ℝ) ≤ 3) hc.continuousOn
    (show (0 : ℝ) ∈ Set.Icc (f 1) (f 3) from ⟨f1, f3⟩)
  obtain ⟨x, hx, hx'⟩ := intermediate_value_Icc' (by norm_num : (4 : ℝ) ≤ 5) hc.continuousOn
    (show (0 : ℝ) ∈ Set.Icc (f 5) (f 4) from ⟨f5, f4⟩)
  refine ⟨lawOf x, lawOf y, lawOf z, solves_lawOf (sub_eq_zero.1 hx'),
    solves_lawOf (sub_eq_zero.1 hy'), solves_lawOf (sub_eq_zero.1 hz'), ?_, ?_, ?_, ?_⟩
  · show 1 / (1 + Real.exp x) < 2 / 100
    have h := Real.exp_le_exp.2 hx.1
    exact (hq (k := 55) (by norm_num) (by linarith)).trans (by norm_num)
  · show 4 / 100 < 1 / (1 + Real.exp y)
    have h := Real.exp_le_exp.2 hy.2
    exact (by norm_num : (4 / 100 : ℝ) < 1 / 22).trans
      (one_div_lt_one_div_of_lt (by positivity) (by linarith))
  · show 1 / (1 + Real.exp y) < 27 / 100
    have h := Real.exp_le_exp.2 hy.1
    exact (hq (k := 371 / 100) (by norm_num) (by norm_num at e1 ⊢; linarith)).trans (by norm_num)
  · show 37 / 100 < 1 / (1 + Real.exp z)
    have h := Real.exp_le_exp.2 hz.2
    exact (by norm_num : (37 / 100 : ℝ) < 1 / (265 / 100)).trans
      (one_div_lt_one_div_of_lt (by positivity) (by linarith))

end Present

namespace OpenHier

variable {H A Ar ι : Type} {St : ι → Type} {N : OpenHier H A Ar ι St}

/-- **The lack of power that lies ahead after an action**: `2^(−η Q(s, a))`, which is the mean of
the numbers `V_L` after it (`aheadLack_eq`).

* `H`, `A`, `Ar`, `ι`, `St`: the players, their actions, the robot's actions, the names of the
  models, the states of each model (implicit)
* `[Fintype H]`: finitely many humans
* `N`: the hierarchy of models, the parameters, and what persons aim at
* `p`: what the robot does; it chooses by lotteries over its menus where this is needed
* `s`: a situation; the robot chooses there where this is needed
* `a`: an action, available where this is needed

The result is a number. -/
noncomputable def aheadLack [Fintype H] (N : OpenHier H A Ar ι St) (p : Sit ι St → Ar → ℝ)
    (s : Sit ι St) (a : Ar) : ℝ :=
  2 ^ (-(N.par.η * N.Q p s a))

/-- **The present lack of power** per unit of time: `2^(−η P(s))`.

* `H`, `A`, `Ar`, `ι`, `St`: the players, their actions, the robot's actions, the names of the
  models, the states of each model (implicit)
* `[Fintype H]`, `N`, `p`, `s`: as in `aheadLack`

The result is a number. -/
noncomputable def nowLack [Fintype H] (N : OpenHier H A Ar ι St) (p : Sit ι St → Ar → ℝ)
    (s : Sit ι St) : ℝ :=
  2 ^ (-(N.par.η * N.P p s))

/-- **The score of the rule in units of the present lack**: `−b` times the lack ahead, divided by
the present lack.

* `H`, `A`, `Ar`, `ι`, `St`: the players, their actions, the robot's actions, the names of the
  models, the states of each model (implicit)
* `[Fintype H]`: finitely many humans
* `N`: the hierarchy of models, the parameters, and what persons aim at
* `b`: how strongly the rule prefers less lack of power, not negative where this is needed
* `p`: what the robot does; it chooses by lotteries over its menus where this is needed
* `s`: a situation; the robot chooses there where this is needed
* `a`: an action, available where this is needed

The result is a number. -/
noncomputable def presentScore [Fintype H] (N : OpenHier H A Ar ι St) (b : ℝ)
    (p : Sit ι St → Ar → ℝ) (s : Sit ι St) (a : Ar) : ℝ :=
  -(b * N.aheadLack p s a / N.nowLack p s)

/-- The present lack is positive.

* `H`, `A`, `Ar`, `ι`, `St`: the players, their actions, the robot's actions, the names of the
  models, the states of each model (implicit)
* `N`, `[Fintype H]`, `p`, `s`: as in `aheadLack`

The result is an inequality. -/
theorem nowLack_pos [Fintype H] (p : Sit ι St → Ar → ℝ) (s : Sit ι St) : 0 < N.nowLack p s :=
  Real.rpow_pos_of_pos two_pos _

/-- The lack ahead is the mean of the numbers `V_L` of the situations after the action.

* `H`, `A`, `Ar`, `ι`, `St`: the players, their actions, the robot's actions, the names of the
  models, the states of each model (implicit)
* `N`: the hierarchy of models, the parameters, and what persons aim at (implicit)
* `[Fintype H]`: finitely many humans
* `hN`: every play ends, and there is something to choose wherever the robot moves
* `hS`: the data fit together: chances, weights and parameters are as they should be
* `hη`: the exponent `η` is not 0
* `p`, `hp`: what the robot does; it chooses by lotteries over its menus where this is needed
* `ix`, `up`: a situation in which the robot chooses: the state of the finest model, and the states
  above it (implicit)
* `hs`: the robot chooses in this situation
* `a`, `ha`: an action, available where this is needed

The result is an equation. -/
theorem aheadLack_eq [Fintype H] (hN : N.Ok) (hS : N.Sound) (hη : N.par.η ≠ 0)
    {p : Sit ι St → Ar → ℝ} (hp : N.Laws p) {ix : Σ i, St i} {up : Sit ι St}
    (hs : N.Moves (ix :: up)) {a : Ar} (ha : a ∈ N.base.menuAt (ix :: up)) :
    N.aheadLack p (ix :: up) a = Meas.expect ((N.base.model ix.1).moveLawOf ix.2 a) fun m =>
      N.VL p ((⟨ix.1, m.2⟩ : Σ i, St i) :: up) := by
  have h0 : 0 < Meas.expect ((N.base.model ix.1).moveLawOf ix.2 a) fun m =>
      N.VL p ((⟨ix.1, m.2⟩ : Σ i, St i) :: up) :=
    WholeLow.expect_pos_on (hS.move ix.1 ix.2 hs.2 a ha) fun m _ => VL_pos hN hS hp _
  rw [aheadLack, Q_eq hN]
  generalize Meas.expect ((N.base.model ix.1).moveLawOf ix.2 a) (fun m =>
      N.VL p ((⟨ix.1, m.2⟩ : Σ i, St i) :: up)) = y at h0
  have e : -(N.par.η * levelL N.par.η y) = Real.logb 2 y := by
    unfold levelL
    field_simp
  rw [e, Real.rpow_logb two_pos (by norm_num) h0]

variable [DecidableEq (Sit ι St)]

/-- The rule can be solved state by state: it reads the later choices and the present one, and the
latter continuously.

* `H`, `A`, `Ar`, `ι`, `St`: the players, their actions, the robot's actions, the names of the
  models, the states of each model (implicit)
* `N`, `[Fintype H]`, `hN`, `hS`: as in `aheadLack_eq`
* `[DecidableEq (Sit ι St)]`: situations can be compared
* `[Nonempty H]`: at least one human
* `b`: how strongly the rule prefers less lack of power, not negative where this is needed

The result is that the conditions of the general theorem hold. -/
theorem present_ok [Fintype H] [Nonempty H] (hN : N.Ok) (hS : N.Sound) (b : ℝ) :
    (N.rule (N.presentScore b)).Ok where
  ne_nil s hs := Finset.toList_eq_nil.not.2 (hN.menu s hs.1 hs.2).ne_empty
  nodup s _ := Finset.nodup_toList _
  reads p p' _ _ s hs hl h a ha := by
    have ha' : a ∈ N.base.menuAt s := Finset.mem_toList.1 ha
    show N.presentScore b p s a = N.presentScore b p' s a
    unfold presentScore aheadLack nowLack
    rw [Q_congr hN hs hl ha', (levels_now hN hs hl h).1]
  cont p hp s hs a ha := by
    have ha' : a ∈ N.base.menuAt s := Finset.mem_toList.1 ha
    have e : ∀ q ∈ lawsOn (N.base.menuAt s).toList,
        N.presentScore b (Function.update p s q) s a =
          -(b * N.aheadLack p s a / N.nowLack (Function.update p s q) s) := fun q _ => by
      have hl : ∀ s', N.Moves s' → N.base.rank s' < N.base.rank s →
          Function.update p s q s' = p s' := fun s' h1 h2 => by
        rw [update_below p s q (p s) s' h1 h2, Function.update_eq_self]
      unfold presentScore aheadLack
      rw [Q_congr hN hs hl ha']
    refine ContinuousOn.congr ?_ e
    refine (ContinuousOn.div continuousOn_const ?_ fun q _ => (nowLack_pos _ s).ne').neg
    exact ContinuousOn.rpow continuousOn_const (continuousOn_const.mul (P_cont hN hS hp hs)).neg
      fun q _ => Or.inl two_ne_zero

/-- **Exactly one behaviour fits and has the greatest present power**, state by state, if every play
ends.

* `H`, `A`, `Ar`, `ι`, `St`: the players, their actions, the robot's actions, the names of the
  models, the states of each model (implicit)
* `N`: the hierarchy of models, the parameters, and what persons aim at (implicit)
* `[DecidableEq (Sit ι St)]`: situations can be compared
* `[Fintype H]`: finitely many humans
* `[Nonempty H]`: at least one human
* `hN`: every play ends, and there is something to choose wherever the robot moves
* `hS`: the data fit together: chances, weights and parameters are as they should be
* `b`: how strongly the rule prefers less lack of power, not negative where this is needed

The result is that there is one, and that every other one agrees with it wherever the robot
chooses. -/
theorem present_picked [Fintype H] [Nonempty H] (hN : N.Ok) (hS : N.Sound) (b : ℝ) :
    ∃ p, (N.rule (N.presentScore b)).Picked [N.P] p ∧
      ∀ p', (N.rule (N.presentScore b)).Picked [N.P] p' → ∀ s, N.Moves s → p' s = p s := by
  refine StepRule.picked_exactly_one (present_ok hN hS b) ?_ ?_ ?_
  · intro c hc p p' hp hp' s hs hl h
    rw [List.mem_singleton.1 hc]
    exact (levels_now hN hs hl h).1
  · intro c hc p hp s hs
    rw [List.mem_singleton.1 hc]
    exact P_cont hN hS hp hs
  · intro p p' _ _ s hs hl h a ha
    have ha' : a ∈ N.base.menuAt s := Finset.mem_toList.1 ha
    have h1 : N.P p s = N.P p' s := h _ List.mem_cons_self
    show N.presentScore b p s a = N.presentScore b p' s a
    unfold presentScore aheadLack nowLack
    rw [Q_congr hN hs hl ha', h1]

omit [DecidableEq (Sit ι St)] in
/-- **More present power, less lack ahead**: of two solutions in a situation with the same later
choices, the one with the greater `P(s)` also has the smaller mean of the lack ahead.

* `H`, `A`, `Ar`, `ι`, `St`: the players, their actions, the robot's actions, the names of the
  models, the states of each model (implicit)
* `N`: the hierarchy of models, the parameters, and what persons aim at (implicit)
* `[Fintype H]`: finitely many humans
* `hN`: every play ends, and there is something to choose wherever the robot moves
* `b`, `hb`: how strongly the rule prefers less lack of power, not negative where this is needed
* `hη`: the exponent `η` is positive
* `p`, `p'`, `hp`, `hp'`: two behaviours that solve the rule in the situation
* `s`, `hs`: a situation; the robot chooses there where this is needed
* `hl`: the later choices are the same
* `h`: the second one leaves at least as much present power

The result is an inequality. -/
theorem present_order [Fintype H] (hN : N.Ok) {b : ℝ} (hb : 0 ≤ b) (hη : 0 < N.par.η)
    {p p' : Sit ι St → Ar → ℝ} {s : Sit ι St} (hs : N.Moves s)
    (hp : (N.rule (N.presentScore b)).SolvesAt p s)
        (hp' : (N.rule (N.presentScore b)).SolvesAt p' s)
    (hl : ∀ s', N.Moves s' → N.base.rank s' < N.base.rank s → p s' = p' s')
    (h : N.P p s ≤ N.P p' s) :
    ∑ a ∈ N.base.menuAt s, p' s a * N.aheadLack p' s a ≤
      ∑ a ∈ N.base.menuAt s, p s a * N.aheadLack p s a := by
  have e : ∀ a ∈ N.base.menuAt s, N.aheadLack p' s a = N.aheadLack p s a := fun a ha => by
    unfold aheadLack
    rw [Q_congr hN hs hl ha]
  have h1 : N.nowLack p' s ≤ N.nowLack p s :=
    Real.rpow_le_rpow_of_exponent_le one_le_two
      (neg_le_neg (mul_le_mul_of_nonneg_left h hη.le))
  have h2 := Present.mean_cost_anti (hN.menu s hs.1 hs.2) (N.aheadLack p s)
    (div_le_div_of_nonneg_left hb (nowLack_pos p' s) h1)
  have e2 : ∀ q a, b / q * N.aheadLack p s a = b * N.aheadLack p s a / q := fun q a => by ring
  simp only [e2] at h2
  have h3 : ∀ a ∈ N.base.menuAt s, p s a = Real.exp (-(b * N.aheadLack p s a / N.nowLack p s)) /
      ∑ k ∈ N.base.menuAt s, Real.exp (-(b * N.aheadLack p s k / N.nowLack p s)) := fun a ha => by
    rw [hp.2 a (Finset.mem_toList.2 ha), ← Finset.sum_map_toList]
    rfl
  have h4 : ∀ a ∈ N.base.menuAt s, p' s a = Real.exp (-(b * N.aheadLack p s a / N.nowLack p' s)) /
      ∑ k ∈ N.base.menuAt s, Real.exp (-(b * N.aheadLack p s k / N.nowLack p' s)) := fun a ha => by
    rw [hp'.2 a (Finset.mem_toList.2 ha), ← sum_congr rfl fun k hk => by rw [← e k hk],
      ← Finset.sum_map_toList, ← e a ha]
    rfl
  have h5 := sum_congr rfl fun a (ha : a ∈ N.base.menuAt s) =>
    show p' s a * N.aheadLack p' s a = _ by rw [h4 a ha, e a ha]
  have h6 := sum_congr rfl fun a (ha : a ∈ N.base.menuAt s) =>
    show p s a * N.aheadLack p s a = _ from congrArg (· * N.aheadLack p s a) (h3 a ha)
  rw [h5, h6]
  exact h2

omit [DecidableEq (Sit ι St)] in
/-- **The odds of two actions** read only the difference of their lacks ahead, in units of the
present lack.

* `H`, `A`, `Ar`, `ι`, `St`: the players, their actions, the robot's actions, the names of the
  models, the states of each model (implicit)
* `N`: the hierarchy of models, the parameters, and what persons aim at (implicit)
* `[Fintype H]`: finitely many humans
* `b`: how strongly the rule prefers less lack of power, not negative where this is needed
  (implicit)
* `p`, `hp`: a behaviour that solves the rule in the situation
* `s`: a situation; the robot chooses there where this is needed (implicit)
* `a`, `a'`, `ha`, `ha'`: two available actions

The result is an equation. -/
theorem present_odds [Fintype H] {b : ℝ} {p : Sit ι St → Ar → ℝ} {s : Sit ι St}
    (hp : (N.rule (N.presentScore b)).SolvesAt p s) {a a' : Ar} (ha : a ∈ N.base.menuAt s)
    (ha' : a' ∈ N.base.menuAt s) :
    p s a / p s a' = Real.exp (b * (N.aheadLack p s a' - N.aheadLack p s a) / N.nowLack p s) := by
  obtain ⟨Z, hZ⟩ : ∃ Z, Z =
      ((N.base.menuAt s).toList.map fun k => Real.exp (N.presentScore b p s k)).sum := ⟨_, rfl⟩
  have h0 : 0 < Z := hZ ▸ (Real.exp_pos _).trans_le (List.single_le_sum (fun _ h => by
      obtain ⟨k, _, rfl⟩ := List.mem_map.1 h
      exact (Real.exp_pos _).le) _ (List.mem_map_of_mem (Finset.mem_toList.2 ha)))
  have e : ∀ k ∈ N.base.menuAt s, p s k = Real.exp (N.presentScore b p s k) / Z := fun k hk => by
    rw [hZ]
    exact hp.2 k (Finset.mem_toList.2 hk)
  rw [e a ha, e a' ha', div_div_div_cancel_right₀ h0.ne', ← Real.exp_sub]
  congr 1
  unfold presentScore
  ring

/-- **Exactly one behaviour fits if the rule is soft enough**, that is if `b K R < 4 m²` in every
situation.

* `H`, `A`, `Ar`, `ι`, `St`: the players, their actions, the robot's actions, the names of the
  models, the states of each model (implicit)
* `N`: the hierarchy of models, the parameters, and what persons aim at (implicit)
* `[DecidableEq (Sit ι St)]`: situations can be compared
* `[Fintype H]`: finitely many humans
* `[Nonempty H]`: at least one human
* `hN`: every play ends, and there is something to choose wherever the robot moves
* `hS`: the data fit together: chances, weights and parameters are as they should be
* `b`, `hb`: how strongly the rule prefers less lack of power, not negative where this is needed
* `m`, `hm`, `h1`: the present lack is at least `m s`, a positive number, whatever the robot does
* `K`, `hK`, `h2`: the present lack changes by at most `K s` times the distance of two lotteries of
  the present choice
* `R`, `h3`: the lacks ahead of two actions differ by at most `R s`
* `h4`: the rule is soft enough in every situation

The result is that there is one, and that every other one agrees with it wherever the robot
chooses. -/
theorem present_exactly_one [Fintype H] [Nonempty H] (hN : N.Ok) (hS : N.Sound) {b : ℝ}
    (hb : 0 ≤ b) (m K R : Sit ι St → ℝ) (hm : ∀ s, 0 < m s) (hK : ∀ s, 0 ≤ K s)
    (h1 : ∀ p, N.Laws p → ∀ s, N.Moves s → m s ≤ N.nowLack p s)
    (h2 : ∀ p p', N.Laws p → N.Laws p' → ∀ s, N.Moves s →
      (∀ s', N.Moves s' → N.base.rank s' < N.base.rank s → p s' = p' s') →
        N.nowLack p s - N.nowLack p' s ≤ K s * apart (N.base.menuAt s) (p s) (p' s))
    (h3 : ∀ p, N.Laws p → ∀ s, N.Moves s → ∀ a ∈ N.base.menuAt s, ∀ a' ∈ N.base.menuAt s,
      N.aheadLack p s a - N.aheadLack p s a' ≤ R s)
    (h4 : ∀ s, N.Moves s → b * K s * R s < 4 * m s ^ 2) :
    ∃ p, (N.rule (N.presentScore b)).Follows p ∧
      ∀ p', (N.rule (N.presentScore b)).Follows p' → ∀ s, N.Moves s → p' s = p s := by
  obtain ⟨p, hp, _⟩ := present_picked hN hS b
  refine ⟨p, hp.1, fun p' hp' => ?_⟩
  have hl := hp.1.laws
  have hl' := hp'.laws
  refine StepRule.Follows.unique (R := N.rule (N.presentScore b)) hp' hp.1 fun s hs hsame a ha => ?_
  have hsame' : ∀ s', N.Moves s' → N.base.rank s' < N.base.rank s → p' s' = p s' := hsame
  -- the present lack as a function of the law chosen now
  have hu : ∀ r : Sit ι St → Ar → ℝ,
      (∀ s', N.Moves s' → N.base.rank s' < N.base.rank s → r s' = p s') →
        N.nowLack r s = N.nowLack (Function.update p s (r s)) s := fun r hr => by
    have h := (levels_now hN hs (p := r) (p' := Function.update p s (r s)) (fun s' i j => by
      rw [hr s' i j, update_below p s (r s) (p s) s' i j, Function.update_eq_self])
      (by rw [Function.update_self])).1
    unfold nowLack
    rw [h]
  have key : ∀ {r : Sit ι St → Ar → ℝ}, N.Laws r →
      (∀ s', N.Moves s' → N.base.rank s' < N.base.rank s → r s' = p s') →
      (N.rule (N.presentScore b)).SolvesAt r s →
        Present.Solves (N.base.menuAt s) (N.aheadLack p s)
          (fun q => N.nowLack (Function.update p s q) s) b (r s) := fun {r} hr hrl hsol => by
    refine ⟨hr s hs, fun k hk => ?_⟩
    rw [hsol.2 k (Finset.mem_toList.2 hk), ← Finset.sum_map_toList]
    show _ = Real.exp (-(b * N.aheadLack p s k / N.nowLack (Function.update p s (r s)) s)) /
      ((N.base.menuAt s).toList.map fun k =>
        Real.exp (-(b * N.aheadLack p s k / N.nowLack (Function.update p s (r s)) s))).sum
    rw [← hu r hrl]
    have e : ∀ k ∈ (N.base.menuAt s).toList, Real.exp (N.presentScore b r s k) =
        Real.exp (-(b * N.aheadLack p s k / N.nowLack r s)) := fun k hk => by
      unfold presentScore aheadLack
      rw [Q_congr hN hs hrl (Finset.mem_toList.1 hk)]
    exact congrArg₂ (· / ·) (e k (Finset.mem_toList.2 hk))
        (congrArg List.sum (List.map_congr_left e))
  have hne := h4 s hs
  have e : p' s = p s := (key hl' hsame' (hp' s hs)).unique (key hl (fun _ _ _ => rfl) (hp.1 s hs))
    hb (hm s) (fun q hq => h1 _ (hl.update hq) s hs) (hK s) (fun q hq q' hq' => by
      have h := h2 _ _ (hl.update hq) (hl.update hq') s hs (update_below p s q q')
      rwa [Function.update_self, Function.update_self] at h) (h3 p hl s hs) hne
  exact (present_ok hN hS b).reads p' p hl' hl s hs hsame e a ha

end OpenHier

end SafeAgents
