import Trial.GoalFree.OrdersChoice
import Trial.GoalFree.Floor
import Trial.GoalFree.Options
import Trial.GoalFree.Unique

/-!
# Metrics between Klyubin's empowerment and individual power (trial, for review)

**In short.** `ζ` times the individual power and the entropy-regularised version of Klyubin's
empowerment meet the same axioms (`OptionAxioms`) and differ in one mean: after a lot that is seen,
the number of options `2^X` is the arithmetic mean for the one and the geometric mean for the other.
For each order `β` between 0 and 1 there is a mean between the two, the mean of order `β`, and a
metric that takes it: with the laws `W_i` of the plans, the weights `u_y = v_y^(1−ζ) e^(−ζ r d_y)`
of the outcomes and the best law `p` on the plans,

`2^(β X) = max_p ∑_y u_y^β (∑_i p_i W_i(y)^((1 + (ζ − 1) β) / (1 − β)))^(1 − β)`.

**Main result.** `betweenPower_axioms`: for `0 < β < 1`, `ζ ≥ 1` and `r ≥ 0` this metric meets the
common axioms, and after a lot that is seen it takes the mean of order `β` of the numbers of options
(`AxiomSeenLotMean`).

For `ζ = 1` and `r = 0` it is the capacity of order `1 / (1 − β)` of information theory (Sibson,
Arimoto, Csiszár). The proofs rest on the sums of `Trial/GoalFree/Orders.lean`
(`betweenSum_eq_orderSum`).

**Definitions for review:** `AxiomSeenLotMean`, `betweenSum`, `betweenValue`, `betweenPower`.

**Status**: proved with the standard axioms only; no `sorry`.
-/

namespace SafeAgents

open Pool

namespace GoalFree

/-! ### The axiom and the metric -/

/-- **After a lot that the human sees, the number of options is the mean of order `β`** of the
numbers `N = 2^X` that the lot may bring: `N^β` is the mean of the `N_c^β`. For `β = 1` this is the
arithmetic mean (`AxiomSeenLotOptions`).

* `β`: the order of the mean
* `X`: the metric, in bits

The result is a statement. -/
def AxiomSeenLotMean (β : ℝ) (X : Situation → ℝ) : Prop := ∀ (C : Type) [Fintype C] (γ : C → ℝ)
  (S : C → Situation), (∀ c, 0 < γ c) → ∑ c, γ c = 1 → (∀ c, (S c).Ok) →
    (2 : ℝ) ^ (β * X (lot γ S)) = ∑ c, γ c * 2 ^ (β * X (S c))

/-- the sum over the outcomes `∑_y u_y^β (∑_i p_i W_i(y)^((1 + (ζ − 1) β) / (1 − β)))^(1 − β)`.

* `β`: the order of the mean after a seen lot, meant to lie between 0 and 1
* `ζ`, `r`: the exponent of the chances and the rate of time, as in `power ζ r`
* `S`: the situation
* `p`: the chance with which each plan is drawn

The result is the sum. -/
noncomputable def betweenSum (β ζ r : ℝ) (S : Situation) (p : S.menu.Opt → ℝ) : ℝ :=
  ∑ y, outWeight ζ r S y ^ β
    * (∑ i, p i * S.menu.law i y ^ ((1 + (ζ - 1) * β) / (1 - β))) ^ (1 - β)

/-- the greatest sum over all ways to draw the plan.

* `β`: the order of the mean after a seen lot, meant to lie between 0 and 1
* `ζ`, `r`: the exponent of the chances and the rate of time, as in `power ζ r`
* `S`: the situation

The result is the greatest value of `betweenSum β ζ r S p` over all probability laws `p`. -/
noncomputable def betweenValue (β ζ r : ℝ) (S : Situation) : ℝ :=
  ⨆ p : {p : S.menu.Opt → ℝ // IsLaw p}, betweenSum β ζ r S p.1

/-- **The metric of order `β` between `regKlyubin ζ r` and `ζ` times the individual
power**, in bits: `1/β` times `log₂` of the greatest sum.

* `β`: the order of the mean after a seen lot, meant to lie between 0 and 1
* `ζ`, `r`: the exponent of the chances and the rate of time, as in `power ζ r`
* `S`: the situation

The result is the number of bits. -/
noncomputable def betweenPower (β ζ r : ℝ) (S : Situation) : ℝ :=
  1 / β * Real.logb 2 (betweenValue β ζ r S)

/-! ### The same sums as in `Orders.lean` -/

variable {β ζ r : ℝ}

/-- the exponent of the chances after the change of the numbers is at least 1.

* `β`: the order of the mean after a seen lot, meant to lie between 0 and 1 (implicit)
* `ζ`: how strongly unreliable outcomes are discounted (implicit)
* `h0`, `hζ`: `0 ≤ β`; `1 ≤ ζ`
* `β` (implicit), with `h0`: at least 0
* `ζ` (implicit), with `hζ`: at least 1

The result is the inequality. -/
theorem one_le_betweenExp (h0 : 0 ≤ β) (hζ : 1 ≤ ζ) : 1 ≤ 1 + (ζ - 1) * β :=
  le_add_of_nonneg_right (mul_nonneg (sub_nonneg.2 hζ) h0)

/-- the order of the mean over the plans is greater than 1.

* `β`: the order of the mean after a seen lot, meant to lie between 0 and 1 (implicit)
* `ζ`: how strongly unreliable outcomes are discounted (implicit)
* `h0`, `h1`, `hζ`: `0 < β`; `β < 1`; `1 ≤ ζ`
* `β` (implicit), with `h0`, `h1`: between 0 and 1
* `ζ` (implicit), with `hζ`: at least 1

The result is the inequality. -/
theorem one_lt_betweenOrder (h0 : 0 < β) (h1 : β < 1) (hζ : 1 ≤ ζ) :
    1 < (1 + (ζ - 1) * β) / (1 - β) := by
  rw [one_lt_div (sub_pos.2 h1)]
  linarith [one_le_betweenExp h0.le hζ]

/-- **the sum is one of the sums of `Orders.lean`**, with the exponent `z = 1 + (ζ − 1) β`, the
order `z / (1 − β)` and the rate `ζ r β / z`.

* `β`: the order of the mean after a seen lot, meant to lie between 0 and 1 (implicit)
* `ζ`: how strongly unreliable outcomes are discounted (implicit)
* `S`: the situation (implicit)
* `p`: the chance with which each plan is drawn (implicit)
* `h0`, `h1`, `hζ`, `hS`: `0 < β`; `β < 1`; `1 ≤ ζ`; `S.Ok`
* `hp`: `∀ (i : S.menu.Opt), 0 ≤ p i`
* `β` (implicit), with `h0`, `h1`: between 0 and 1
* `ζ` (implicit), with `hζ`: at least 1
* `r`: the rate of time
* `S` (implicit), with `hS`: a proper situation
* `p` (implicit), with `hp`: chances of the plans that are not negative

The result is the equation. -/
theorem betweenSum_eq_orderSum (h0 : 0 < β) (h1 : β < 1) (hζ : 1 ≤ ζ) (r : ℝ) {S : Situation}
    (hS : S.Ok) {p : S.menu.Opt → ℝ} (hp : ∀ i, 0 ≤ p i) :
    betweenSum β ζ r S p = orderSum ((1 + (ζ - 1) * β) / (1 - β)) (1 + (ζ - 1) * β)
      (ζ * r * β / (1 + (ζ - 1) * β)) S p := by
  have hz : (0 : ℝ) < 1 + (ζ - 1) * β := one_pos.trans_le (one_le_betweenExp h0.le hζ)
  have hb : (0 : ℝ) < 1 - β := sub_pos.2 h1
  refine Finset.sum_congr rfl fun y _ => ?_
  have hA : 0 ≤ ∑ i, p i * S.menu.law i y ^ ((1 + (ζ - 1) * β) / (1 - β)) :=
    meanOrder_sum_nonneg hp fun i => law_nonneg hS y i
  have hv := (hS.vol y).le
  rw [outWeight, meanOrder, Real.mul_rpow (Real.rpow_nonneg hv _)
      (Real.rpow_nonneg (Real.exp_pos _).le _), ← Real.rpow_mul hv,
    ← Real.rpow_mul (Real.exp_pos _).le, Real.mul_rpow (Real.exp_pos _).le (Real.rpow_nonneg hA _),
    ← Real.rpow_mul hA, ← Real.exp_mul, ← Real.exp_mul,
    show (1 - ζ) * β = 1 - (1 + (ζ - 1) * β) by ring,
    show 1 / ((1 + (ζ - 1) * β) / (1 - β)) * (1 + (ζ - 1) * β) = 1 - β by field_simp,
    show -(r * S.delay y) * (ζ * β)
      = -(ζ * r * β / (1 + (ζ - 1) * β) * S.delay y) * (1 + (ζ - 1) * β) by field_simp]
  ring

/-- **the greatest sums agree too.** The arguments are those of `betweenSum_eq_orderSum`.

* `β`: the order of the mean after a seen lot, meant to lie between 0 and 1 (implicit)
* `ζ`: how strongly unreliable outcomes are discounted (implicit)
* `S`: the situation (implicit)
* `h0`, `h1`, `hζ`, `hS`: `0 < β`; `β < 1`; `1 ≤ ζ`; `S.Ok`
* `β` (implicit), with `h0`, `h1`: between 0 and 1
* `ζ` (implicit), with `hζ`: at least 1
* `r`: the rate of time
* `S` (implicit), with `hS`: a proper situation

The result is the equation. -/
theorem betweenValue_eq_orderValue (h0 : 0 < β) (h1 : β < 1) (hζ : 1 ≤ ζ) (r : ℝ) {S : Situation}
    (hS : S.Ok) : betweenValue β ζ r S = orderValue ((1 + (ζ - 1) * β) / (1 - β))
      (1 + (ζ - 1) * β) (ζ * r * β / (1 + (ζ - 1) * β)) S := by
  unfold betweenValue orderValue
  exact iSup_congr fun p => betweenSum_eq_orderSum h0 h1 hζ r hS p.2.1

/-- the greatest sum is positive.

* `β`: the order of the mean after a seen lot, meant to lie between 0 and 1 (implicit)
* `ζ`: how strongly unreliable outcomes are discounted (implicit)
* `S`: the situation (implicit)
* `h0`, `h1`, `hζ`, `hS`: `0 < β`; `β < 1`; `1 ≤ ζ`; `S.Ok`
* `β` (implicit), with `h0`, `h1`: between 0 and 1
* `ζ` (implicit), with `hζ`: at least 1
* `r`: the rate of time
* `S` (implicit), with `hS`: a proper situation

The result is the inequality. -/
theorem betweenValue_pos (h0 : 0 < β) (h1 : β < 1) (hζ : 1 ≤ ζ) (r : ℝ) {S : Situation}
    (hS : S.Ok) : 0 < betweenValue β ζ r S := by
  rw [betweenValue_eq_orderValue h0 h1 hζ r hS]
  exact orderValue_pos (one_pos.trans (one_lt_betweenOrder h0 h1 hζ))
    (zero_le_one.trans (one_le_betweenExp h0.le hζ)) _ hS

/-- `2^(β X)` is the greatest sum.

* `β`: the order of the mean after a seen lot, meant to lie between 0 and 1 (implicit)
* `ζ`: how strongly unreliable outcomes are discounted (implicit)
* `S`: the situation (implicit)
* `h0`, `h1`, `hζ`, `hS`: `0 < β`; `β < 1`; `1 ≤ ζ`; `S.Ok`
* `β` (implicit), with `h0`, `h1`: between 0 and 1
* `ζ` (implicit), with `hζ`: at least 1
* `r`: the rate of time
* `S` (implicit), with `hS`: a proper situation

The result is the equation. -/
theorem two_rpow_betweenPower (h0 : 0 < β) (h1 : β < 1) (hζ : 1 ≤ ζ) (r : ℝ) {S : Situation}
    (hS : S.Ok) : (2 : ℝ) ^ (β * betweenPower β ζ r S) = betweenValue β ζ r S := by
  rw [betweenPower, ← mul_assoc, mul_one_div_cancel h0.ne', one_mul,
    Real.rpow_logb two_pos (by norm_num) (betweenValue_pos h0 h1 hζ r hS)]

/-! ### The axioms -/

/-- outcomes that no plan can bring about do not change the greatest sum.

* `β`: the order of the mean after a seen lot, meant to lie between 0 and 1 (implicit)
* `ζ`: how strongly unreliable outcomes are discounted (implicit)
* `h0`, `h1`, `hζ`: `0 < β`; `β < 1`; `1 ≤ ζ`
* `β` (implicit), with `h0`, `h1`: between 0 and 1
* `ζ` (implicit), with `hζ`: at least 1
* `r`: the rate of time

The result is the axiom. -/
theorem outOfReach_betweenPower (h0 : 0 < β) (h1 : β < 1) (hζ : 1 ≤ ζ) (r : ℝ) :
    AxiomOutOfReach (betweenPower β ζ r) := by
  intro S Ω _ v d hS hv hd
  have hα : (1 + (ζ - 1) * β) / (1 - β) ≠ 0 :=
    (one_pos.trans (one_lt_betweenOrder h0 h1 hζ)).ne'
  have e : ∀ p : S.menu.Opt → ℝ, betweenSum β ζ r (S.idle v d) p = betweenSum β ζ r S p := by
    intro p
    have h := Fintype.sum_sum_type fun y : S.Out ⊕ Ω => outWeight ζ r (S.idle v d) y ^ β
      * (∑ i, p i * (S.idle v d).menu.law i y ^ ((1 + (ζ - 1) * β) / (1 - β))) ^ (1 - β)
    refine h.trans ?_
    rw [Finset.sum_eq_zero (s := (Finset.univ : Finset Ω)) fun z _ => ?_, add_zero]
    · rfl
    · have z0 : ∑ i, p i * (S.idle v d).menu.law i (Sum.inr z)
          ^ ((1 + (ζ - 1) * β) / (1 - β)) = 0 :=
        Finset.sum_eq_zero fun i _ => by
          show p i * (0 : ℝ) ^ ((1 + (ζ - 1) * β) / (1 - β)) = 0
          rw [Real.zero_rpow hα, mul_zero]
      rw [z0, Real.zero_rpow (sub_pos.2 h1).ne', mul_zero]
  exact congrArg (fun x => 1 / β * Real.logb 2 x) (iSup_congr fun p => e p.1)

/-- **For each order `β` between 0 and 1 the metric meets the common axioms, and after a lot that is
seen it takes the mean of order `β` of the numbers of options.**

* `β`: the order of the mean after a seen lot, meant to lie between 0 and 1 (implicit)
* `ζ`: how strongly unreliable outcomes are discounted (implicit)
* `r`: the rate of time (implicit)
* `h0`, `h1`, `hζ`, `hr`: `0 < β`; `β < 1`; `1 ≤ ζ`; `0 ≤ r`
* `β` (implicit), with `h0`, `h1`: between 0 and 1
* `ζ` (implicit), with `hζ`: at least 1
* `r` (implicit), with `hr`: at least 0

The result is the conjunction of the lists. -/
theorem betweenPower_axioms (h0 : 0 < β) (h1 : β < 1) (hζ : 1 ≤ ζ) (hr : 0 ≤ r) :
    OptionAxioms (betweenPower β ζ r) ∧ AxiomSeenLotMean β (betweenPower β ζ r) := by
  have hz : (0 : ℝ) < 1 + (ζ - 1) * β := one_pos.trans_le (one_le_betweenExp h0.le hζ)
  have hb : (0 : ℝ) < 1 - β := sub_pos.2 h1
  have z0 : (0 : ℝ) < ζ := one_pos.trans_le hζ
  have ho := one_lt_betweenOrder h0 h1 hζ
  have h : AxiomsShared (betweenPower β ζ r) :=
    (order_shared ho.le (one_le_betweenExp h0.le hζ)
      (div_nonneg (mul_nonneg (mul_nonneg z0.le hr) h0.le) hz.le) (one_div_pos.2 h0)).congr
      fun S hS => by rw [betweenPower, betweenValue_eq_orderValue h0 h1 hζ r hS]
  refine ⟨⟨h.unsteered, h.morePlans, outOfReach_betweenPower h0 h1 hζ r, h.oneAfterOther,
    fun S T hS hT => ?_⟩, fun C _ γ S hγ hγ1 hS => ?_⟩
  · have key : ∀ T : Situation, T.Ok →
        (2 : ℝ) ^ betweenPower β ζ r T = betweenValue β ζ r T ^ (1 / β) := fun T hT => by
      rw [betweenPower, mul_comm, Real.rpow_mul zero_le_two,
        Real.rpow_logb two_pos (by norm_num) (betweenValue_pos h0 h1 hζ r hT)]
    have he : (1 + (ζ - 1) * β) / (1 - β)
        / ((1 + (ζ - 1) * β) / (1 - β) - (1 + (ζ - 1) * β)) = 1 / β := by
      have : (1 + (ζ - 1) * β) / (1 - β) - (1 + (ζ - 1) * β)
          = (1 + (ζ - 1) * β) * β / (1 - β) := by
        field_simp
        ring
      rw [this]
      field_simp
    have hlt : 1 + (ζ - 1) * β < (1 + (ζ - 1) * β) / (1 - β) := by
      rw [lt_div_iff₀ hb]
      nlinarith [mul_pos hz h0]
    rw [key _ (hS.choice hT), key S hS, key T hT, betweenValue_eq_orderValue h0 h1 hζ r hS,
      betweenValue_eq_orderValue h0 h1 hζ r hT,
      betweenValue_eq_orderValue h0 h1 hζ r (hS.choice hT), ← he]
    exact orderValue_choice hz hlt _ hS hT
  · rw [two_rpow_betweenPower h0 h1 hζ r (ok_lot hγ hγ1 hS),
      betweenValue_eq_orderValue h0 h1 hζ r (ok_lot hγ hγ1 hS),
      orderValue_lot (one_pos.trans ho) hz.le _ hγ hS]
    exact Finset.sum_congr rfl fun c _ => by
      rw [two_rpow_betweenPower h0 h1 hζ r (hS c), betweenValue_eq_orderValue h0 h1 hζ r (hS c)]

end GoalFree

end SafeAgents
