import Trial.GoalFree.OnlyPossibleDiffer
import Trial.GoalFree.OnlyPossibleBelow
import Trial.GoalFree.OnlyPossibleAbove

/-!
# Metrics for which only counts what is possible: all of them lie between two

* `onlyPossible_range`: for each order `β < 0` of the mean after a seen lot and each rate `s ≥ 0` of
  the delays, the metrics for which only counts what is possible have a least and a greatest one.
  The least belongs to `PlanWeights`, the greatest to `BlockWeights`.
* `optionMetrics_cases`: with `everyOrder_iff` this covers all metrics that meet the axioms on
  options and take some mean after a seen lot: such a metric is given by one formula with three
  numbers, or it lies between the two metrics for some `β < 0` and `s ≥ 0`.

How many metrics lie between the two is open.

Definitions: `OnlyPossibleMetric`, `leastPossible`, `mostPossible`.
-/

namespace SafeAgents

open Pool

namespace GoalFree

variable {X : Situation → ℝ} {β s : ℝ}

/-- **A metric for which only counts what is possible**, with the order of its mean after a seen lot
and its rate of the delays.

* `β`: the order of the mean after a seen lot, meant to be below 0
* `s`: the rate of the delays, meant to be not negative
* `X`: the metric

The result is a proposition, the conjunction of the fields. -/
structure OnlyPossibleMetric (β s : ℝ) (X : Situation → ℝ) : Prop where
  /-- it meets the axioms on options -/
  options : OptionAxioms X
  /-- after a seen lot it takes the mean of order `β` of the numbers of options -/
  mean : AxiomSeenLotMean β X
  /-- it reads only which outcomes each plan can lead to -/
  possible : AxiomOnlyPossible X
  /-- a sure outcome of volume 1 has the power `−s` if it comes one unit of time later -/
  late : X (sure 1 1) = -s

/-- **the least metric for which only counts what is possible**: that of `PlanWeights`, where a plan
is drawn at random.

* `β`: the order of the mean after a seen lot, meant to be below 0
* `s`: the rate of the delays
* `S`: the situation

The result is a number, in bits. -/
noncomputable def leastPossible (β s : ℝ) (S : Situation) : ℝ := weightPower PlanWeights (-β) s S

/-- **the greatest metric for which only counts what is possible**: that of `BlockWeights`, where
sets that no plan is sure to avoid have weights of at least 1.

* `β`: the order of the mean after a seen lot, meant to be below 0
* `s`: the rate of the delays
* `S`: the situation

The result is a number, in bits. -/
noncomputable def mostPossible (β s : ℝ) (S : Situation) : ℝ := weightPower BlockWeights (-β) s S

/-- admissible weights give such a metric.

* `hA`, `hβ`, `hs`: `GoalFree.WeightRule A`; `β < 0`; `0 ≤ s`
* `A`: which weights are admissible (implicit), with `hA`: it fits the ways in which situations are
  put together
* `β`: the order of the mean after a seen lot (implicit), with `hβ`: below 0
* `s`: the rate of the delays (implicit), with `hs`: not negative

The result is the property. -/
theorem WeightRule.onlyPossibleMetric {A : ∀ S : Situation, (S.Out → ℝ) → Prop}
    (hA : WeightRule A) (hβ : β < 0) (hs : 0 ≤ s) :
    OnlyPossibleMetric β s (weightPower A (-β) s) := by
  have h0 : 0 < -β := neg_pos.2 hβ
  obtain ⟨h1, h2, h3⟩ := hA.axioms h0 hs
  rw [neg_neg] at h2
  exact ⟨h1, h2, h3, by
    rw [hA.power_sure h0 s one_pos zero_le_one, Real.logb_one, mul_zero, mul_one, zero_sub]⟩

/-- the order is below 0, unless it is 0.

* `h`, `h0`: `GoalFree.OnlyPossibleMetric β s X`; `β ≠ 0`
* `X`: the metric (implicit), with `h`: only counts what is possible
* `β`, `s`: the order and the rate (implicit), with `h0`: the order is not 0

The result is the inequality. -/
theorem OnlyPossibleMetric.neg (h : OnlyPossibleMetric β s X) (h0 : β ≠ 0) : β < 0 := by
  have hs := seenLot_of_order h0 h.mean
  obtain ⟨β', hβ', hm, -⟩ := (onlyPossible_iff h.options hs).1 h.possible
  exact same_order (h.options.shared hs) h.options.optionsAdd h0 hβ'.ne h.mean hm ▸ hβ'

/-- the powers of its sure outcomes: the volume counts with the exponent `−1/β`.

* `h`, `hβ`: `GoalFree.OnlyPossibleMetric β s X`; `β < 0`
* `X`: the metric (implicit), with `h`: only counts what is possible
* `β`: the order of the mean after a seen lot (implicit), with `hβ`: below 0
* `s`: the rate of the delays (implicit)

The result: the shared axioms and the powers of sure outcomes. -/
theorem OnlyPossibleMetric.form (h : OnlyPossibleMetric β s X) (hβ : β < 0) :
    SureForm X (1 / -β) s := by
  have hs := seenLot_of_order hβ.ne h.mean
  obtain ⟨β', hβ', hm, h2⟩ := (onlyPossible_iff h.options hs).1 h.possible
  have e : β = β' :=
    same_order (h.options.shared hs) h.options.optionsAdd hβ.ne hβ'.ne h.mean hm
  subst e
  obtain ⟨b, s', f⟩ := h.options.exists_form hs
  have e1 := f.sure two_pos le_rfl
  have e2 := f.sure one_pos zero_le_one
  rw [h2, Real.logb_self_eq_one one_lt_two, mul_one, mul_zero, sub_zero] at e1
  rw [h.late, Real.logb_one, mul_zero, neg_zero, zero_sub, mul_one, neg_inj] at e2
  have e3 : b = 1 / -β := by
    rw [one_div_neg_eq_neg_one_div, e1, neg_neg]
  exact e3 ▸ e2 ▸ f

/-- **each metric for which only counts what is possible lies between the two.**

* `h`, `hβ`, `hS`: `GoalFree.OnlyPossibleMetric β s X`; `β < 0`; `S.Ok`
* `X`: the metric (implicit), with `h`: only counts what is possible
* `β`: the order of the mean after a seen lot (implicit), with `hβ`: below 0
* `s`: the rate of the delays (implicit)
* `S`: the situation (implicit), with `hS`: its laws

The result: both inequalities. -/
theorem OnlyPossibleMetric.between (h : OnlyPossibleMetric β s X) (hβ : β < 0) {S : Situation}
    (hS : S.Ok) : leastPossible β s S ≤ X S ∧ X S ≤ mostPossible β s S := by
  have h0 : 0 < -β := neg_pos.2 hβ
  have hr : AxiomSeenLotMean (- -β) X := by
    rw [neg_neg]
    exact h.mean
  exact ⟨h.options.plan_le (h.form hβ) h0 hr hS,
    SureForm.le_block (h.form hβ) h0 hr h.possible hS⟩

/-- **the least and the greatest metric for which only counts what is possible.**

* `hβ`, `hs`, `hS`: `β < 0`; `0 ≤ s`; `S.Ok`
* `β`: the order of the mean after a seen lot (implicit), with `hβ`: below 0
* `s`: the rate of the delays (implicit), with `hs`: not negative
* `S`: the situation (implicit), with `hS`: its laws

The result: among the powers that these metrics give to the situation, `leastPossible` is the least
and `mostPossible` is the greatest; both are taken. -/
theorem onlyPossible_range (hβ : β < 0) (hs : 0 ≤ s) {S : Situation} (hS : S.Ok) :
    IsLeast {x | ∃ X, OnlyPossibleMetric β s X ∧ X S = x} (leastPossible β s S) ∧
      IsGreatest {x | ∃ X, OnlyPossibleMetric β s X ∧ X S = x} (mostPossible β s S) :=
  ⟨⟨⟨_, planWeights_rule.onlyPossibleMetric hβ hs, rfl⟩,
      fun _ ⟨_, h, e⟩ => e ▸ (h.between hβ hS).1⟩,
    ⟨⟨_, blockWeights_rule.onlyPossibleMetric hβ hs, rfl⟩,
      fun _ ⟨_, h, e⟩ => e ▸ (h.between hβ hS).2⟩⟩

/-- **all metrics that meet the axioms on options and take some mean after a seen lot.**

* `hX`, `hs`: `GoalFree.OptionAxioms X`; `GoalFree.AxiomSeenLot X`
* `X`: the metric (implicit), with `hX`: it meets the axioms on options, `hs`: after a seen lot it
  is a mean on an increasing scale

The result: the metric is `powerOfOrder` with three numbers, or only counts what is possible and it
lies between the least and the greatest such metric of its order and rate. -/
theorem optionMetrics_cases (hX : OptionAxioms X) (hs : AxiomSeenLot X) :
    (∃ β ζ r : ℝ, β ≤ 1 ∧ 1 ≤ ζ ∧ 0 < 1 + (ζ - 1) * β ∧ 0 ≤ r ∧
      ∀ S : Situation, S.Ok → X S = powerOfOrder β ζ r S) ∨
    ∃ β s : ℝ, β < 0 ∧ 0 ≤ s ∧ OnlyPossibleMetric β s X ∧
      ∀ S : Situation, S.Ok → leastPossible β s S ≤ X S ∧ X S ≤ mostPossible β s S := by
  by_cases h : AxiomOnlyPossible X
  · obtain ⟨β, hβ, hm, -⟩ := (onlyPossible_iff hX hs).1 h
    obtain ⟨b, s, f⟩ := hX.exists_form hs
    have hM : OnlyPossibleMetric β s X := ⟨hX, hm, h, by
      rw [f.sure one_pos zero_le_one, Real.logb_one, mul_zero, neg_zero, zero_sub, mul_one]⟩
    exact Or.inr ⟨β, s, hβ, f.rate, hM, fun S hS => hM.between hβ hS⟩
  · exact Or.inl ((everyOrder_iff X).1 ⟨hX, hs, h⟩)

end GoalFree

end SafeAgents
