import Trial.GoalFree.EveryOrderIff
import Trial.Power.RoughNumbers

/-!
# Small errors in the chances, for metrics without goals

Which of the metrics without goals can be computed from a model that is only roughly right? The
axiom `AxiomRough K` asks for the following. If each chance of each plan is right up to the factor
`2^ε`, the metric is wrong by at most `K ε` bits.

This file has the metrics that meet it. Both count options in the sense that a free choice between
`k` sure outcomes of volume 1 gives `log₂ k` bits (`powerOfOrder`), or `1/ζ` times as much
(`power`).

* `rough_power`: the individual power `power ζ r` of the note, with `K = 1`, for every `ζ > 0`.
* `rough_order`: the metric of order `β` of `everyOrder_iff`, for every order except 0, with `K = (1
  + (ζ−1)β)/|β|` (`orderPrice`). For `β = 1`, which is `ζ` times the individual power, this is `ζ`.
* `rough_of_onlyPossible`: a metric for which only what is possible counts, with `K = 0`.

`RoughCases.lean` shows that the order 0, that is Klyubin's empowerment and its regularised
versions, meets the axiom for no `K`. `RoughLeast.lean` shows that the numbers `K` above are the
least ones, and puts the results together.
-/

namespace SafeAgents
namespace GoalFree

open Finset Pool Rough

/-- **Small errors in the chances have a small effect.** If two situations differ only in the
chances of the outcomes under the plans, and each chance is right up to the factor `2^ε`, their
powers differ by at most `K ε` bits.

* `K`: the constant: the error of the power for each bit of error in the chances
* `X`: the metric

The result is the statement about the metric. -/
def AxiomRough (K : ℝ) (X : Situation → ℝ) : Prop :=
  ∀ (S : Situation) (L : S.menu.Opt → S.Out → ℝ) (ε : ℝ), S.Ok → (∀ i, IsLaw (L i)) → 0 ≤ ε →
    (∀ i y, Upto ε (S.menu.law i y) (L i y)) →
      |X S - X ⟨S.Out, ⟨S.menu.Opt, L⟩, S.vol, S.delay⟩| ≤ K * ε

variable {X : Situation → ℝ} {K β ζ r ε : ℝ}

/-- with other laws it is still a situation with its laws.

* `S`: the situation (implicit)
* `hS`: `S.Ok`
* `L`: other laws of the outcomes, for the same plans (implicit)
* `hL`: `∀ (i : S.menu.Opt), IsLaw (L i)`

The result: the new situation is sound. -/
theorem ok_other {S : Situation} (hS : S.Ok) {L : S.menu.Opt → S.Out → ℝ}
    (hL : ∀ i, IsLaw (L i)) : (⟨S.Out, ⟨S.menu.Opt, L⟩, S.vol, S.delay⟩ : Situation).Ok :=
  ⟨hL, hS.vol, hS.delay⟩

/-- what is right up to a factor is 0 just if the other one is 0.

* `ε`: the error of the chances, in bits (implicit)
* `x`: a number (implicit)
* `y`: a number that is nearly the same (implicit)
* `h`: `Upto ε x y`
* `hx`: `0 ≤ x`
* `hy`: `0 ≤ y`

The result is the equivalence. -/
theorem upto_zero_iff {x y : ℝ} (h : Upto ε x y) (hx : 0 ≤ x) (hy : 0 ≤ y) : y = 0 ↔ x = 0 := by
  constructor
  · rintro rfl
    exact le_antisymm (h.1.trans_eq (mul_zero _)) hx
  · rintro rfl
    exact le_antisymm (h.2.trans_eq (mul_zero _)) hy

/-- **a metric for which only what is possible counts does not react to such errors at all.**

* `X`: the metric (implicit)
* `hX`: `AxiomOnlyPossible X`

The result: the axiom holds with `K = 0`. -/
theorem rough_of_onlyPossible (hX : AxiomOnlyPossible X) : AxiomRough 0 X := by
  intro S L ε hS hL _ h
  rw [hX S L hS hL fun i y => upto_zero_iff (h i y) ((hS.menu i).1 y) ((hL i).1 y), sub_self,
    abs_zero, zero_mul]

/-- the greatest chance of an outcome over all plans has the same error as the chances.

* `ε`: the error of the chances, in bits (implicit)
* `S`: the situation (implicit)
* `L`: other laws of the outcomes, for the same plans (implicit)
* `h`: `∀ (i : S.menu.Opt) (y : S.Out), Upto ε (S.menu.law i y) (L i y)`
* `y`: an outcome

The result: the two chances are right up to `2^ε`. -/
theorem reach_upto {S : Situation} {L : S.menu.Opt → S.Out → ℝ}
    (h : ∀ i y, Upto ε (S.menu.law i y) (L i y)) (y : S.Out) :
    Upto ε (S.menu.reach y) ((⟨S.menu.Opt, L⟩ : Menu S.Out).reach y) := by
  have p : (0 : ℝ) ≤ 2 ^ ε := (Real.rpow_pos_of_pos two_pos _).le
  constructor
  · exact Menu.reach_le fun i => (h i y).1.trans
      (mul_le_mul_of_nonneg_left (Menu.le_reach (⟨S.menu.Opt, L⟩ : Menu S.Out) y i) p)
  · exact Menu.reach_le fun i => (h i y).2.trans
      (mul_le_mul_of_nonneg_left (Menu.le_reach S.menu y i) p)

/-- the greatest chance of an outcome is not negative.

* `S`: the situation (implicit)
* `hS`: `S.Ok`
* `y`: an outcome

The result is the inequality. -/
theorem reach_nonneg {S : Situation} (hS : S.Ok) (y : S.Out) : 0 ≤ S.menu.reach y := by
  obtain ⟨i, hi⟩ := Menu.exists_reach S.menu y
  rw [hi]
  exact (hS.menu i).1 y

/-- the count of the individual power is right up to `2^(ζε)`.

* `ζ`: how much certainty counts (implicit)
* `ε`: the error of the chances, in bits (implicit)
* `hζ`: `0 < ζ`
* `r`: the discount rate
* `S`: the situation (implicit)
* `hS`: `S.Ok`
* `L`: other laws of the outcomes, for the same plans (implicit)
* `hL`: `∀ (i : S.menu.Opt), IsLaw (L i)`
* `h`: `∀ (i : S.menu.Opt) (y : S.Out), Upto ε (S.menu.law i y) (L i y)`

The result: the two counts are right up to this factor. -/
theorem value_upto (hζ : 0 < ζ) (r : ℝ) {S : Situation} (hS : S.Ok)
    {L : S.menu.Opt → S.Out → ℝ} (hL : ∀ i, IsLaw (L i))
    (h : ∀ i y, Upto ε (S.menu.law i y) (L i y)) :
    Upto (ζ * ε) (value ζ r S) (value ζ r ⟨S.Out, ⟨S.menu.Opt, L⟩, S.vol, S.delay⟩) := by
  refine upto_sum _ fun y _ => Upto.const_mul (Upto.rpow ?_ ?_ ?_ hζ.le)
    (Real.rpow_nonneg (hS.vol y).le _)
  · exact (reach_upto h y).const_mul (Real.exp_pos _).le
  · exact mul_nonneg (Real.exp_pos _).le (reach_nonneg hS y)
  · exact mul_nonneg (Real.exp_pos _).le (reach_nonneg (ok_other hS hL) y)

/-- **the individual power of the note is wrong by at most `ε` bits**, for every `ζ > 0`.

* `ζ`: how much certainty counts (implicit)
* `hζ`: `0 < ζ`
* `r`: the discount rate

The result: the axiom holds with `K = 1`. -/
theorem rough_power (hζ : 0 < ζ) (r : ℝ) : AxiomRough 1 (power ζ r) := by
  intro S L ε hS hL _ h
  rw [one_mul, power, power]
  exact (levelI_upto hζ (value_pos ζ r hS) (value_pos ζ r (ok_other hS hL))).2
    (value_upto hζ r hS hL h)

/-- a multiple of the metric has the same multiple of the error.

* `X`: the metric (implicit)
* `K`: the constant: the error of the power for each bit of error in the chances (implicit)
* `c`: the factor (implicit)
* `hX`: `AxiomRough K X`
* `hc`: `0 ≤ c`

The result: the axiom holds with `c K`. -/
theorem AxiomRough.scale {c : ℝ} (hX : AxiomRough K X) (hc : 0 ≤ c) :
    AxiomRough (c * K) fun S => c * X S := by
  intro S L ε hS hL he h
  rw [← mul_sub, abs_mul, abs_of_nonneg hc, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hX S L ε hS hL he h) hc

/-- the axiom is read only on sound situations.

* `X`: the metric (implicit)
* `K`: the constant: the error of the power for each bit of error in the chances (implicit)
* `Y`: a second metric (implicit)
* `hY`: `AxiomRough K Y`
* `h`: `∀ (S : Situation), S.Ok → X S = Y S`

The result: the axiom holds for `X`. -/
theorem AxiomRough.congr {Y : Situation → ℝ} (hY : AxiomRough K Y)
    (h : ∀ S : Situation, S.Ok → X S = Y S) : AxiomRough K X := by
  intro S L ε hS hL he hu
  rw [h S hS, h _ (ok_other hS hL)]
  exact hY S L ε hS hL he hu

/-- the sum of order `α` for one way to draw the plan is right up to `2^(ζε)`.

* `ζ`: how much certainty counts (implicit)
* `ε`: the error of the chances, in bits (implicit)
* `α`: the order of the sum (implicit)
* `hα`: `0 < α`
* `hζ`: `0 ≤ ζ`
* `r`: the discount rate
* `S`: the situation (implicit)
* `hS`: `S.Ok`
* `L`: other laws of the outcomes, for the same plans (implicit)
* `hL`: `∀ (i : S.menu.Opt), IsLaw (L i)`
* `h`: `∀ (i : S.menu.Opt) (y : S.Out), Upto ε (S.menu.law i y) (L i y)`
* `p`: the chances with which the plan is drawn (implicit)
* `hp`: `IsLaw p`

The result: the two sums are right up to this factor. -/
theorem orderSum_upto {α : ℝ} (hα : 0 < α) (hζ : 0 ≤ ζ) (r : ℝ) {S : Situation} (hS : S.Ok)
    {L : S.menu.Opt → S.Out → ℝ} (hL : ∀ i, IsLaw (L i))
    (h : ∀ i y, Upto ε (S.menu.law i y) (L i y)) {p : S.menu.Opt → ℝ} (hp : IsLaw p) :
    Upto (ζ * ε) (orderSum α ζ r S p)
      (orderSum α ζ r ⟨S.Out, ⟨S.menu.Opt, L⟩, S.vol, S.delay⟩ p) := by
  have m0 : ∀ (l : S.menu.Opt → ℝ), (∀ i, 0 ≤ l i) → 0 ≤ ∑ i, p i * l i ^ α := fun l hl =>
    sum_nonneg fun i _ => mul_nonneg (hp.1 i) (Real.rpow_nonneg (hl i) _)
  refine upto_sum _ fun y _ => Upto.const_mul (Upto.rpow (Upto.const_mul ?_ (Real.exp_pos _).le)
    ?_ ?_ hζ) (Real.rpow_nonneg (hS.vol y).le _)
  · have := (upto_sum univ fun i (_ : i ∈ univ) => ((h i y).rpow ((hS.menu i).1 y) ((hL i).1 y)
      hα.le).const_mul (hp.1 i)).rpow (m0 _ fun i => (hS.menu i).1 y) (m0 _ fun i => (hL i).1 y)
        (one_div_pos.2 hα).le
    rwa [← mul_assoc, one_div_mul_cancel hα.ne', one_mul] at this
  · exact mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (m0 _ fun i => (hS.menu i).1 y) _)
  · exact mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (m0 _ fun i => (hL i).1 y) _)

/-- so is its greatest value over all ways to draw the plan.

* `ζ`: how much certainty counts (implicit)
* `ε`: the error of the chances, in bits (implicit)
* `α`: the order of the sum (implicit)
* `hα`: `0 < α`
* `hζ`: `0 ≤ ζ`
* `r`: the discount rate
* `S`: the situation (implicit)
* `hS`: `S.Ok`
* `L`: other laws of the outcomes, for the same plans (implicit)
* `hL`: `∀ (i : S.menu.Opt), IsLaw (L i)`
* `h`: `∀ (i : S.menu.Opt) (y : S.Out), Upto ε (S.menu.law i y) (L i y)`

The result: the two values are right up to `2^(ζε)`. -/
theorem orderValue_upto {α : ℝ} (hα : 0 < α) (hζ : 0 ≤ ζ) (r : ℝ) {S : Situation} (hS : S.Ok)
    {L : S.menu.Opt → S.Out → ℝ} (hL : ∀ i, IsLaw (L i))
    (h : ∀ i y, Upto ε (S.menu.law i y) (L i y)) : Upto (ζ * ε) (orderValue α ζ r S)
      (orderValue α ζ r ⟨S.Out, ⟨S.menu.Opt, L⟩, S.vol, S.delay⟩) := by
  have p : (0 : ℝ) ≤ 2 ^ (ζ * ε) := (Real.rpow_pos_of_pos two_pos _).le
  constructor
  · exact orderValue_le α ζ r fun q hq => (orderSum_upto hα hζ r hS hL h hq).1.trans
      (mul_le_mul_of_nonneg_left (orderSum_le hα hζ r hq) p)
  · exact orderValue_le α ζ r fun q hq => (orderSum_upto hα hζ r hS hL h hq).2.trans
      (mul_le_mul_of_nonneg_left (orderSum_le hα hζ r hq) p)

/-- so is its least value over all ways to draw the plan.

* `ζ`: how much certainty counts (implicit)
* `ε`: the error of the chances, in bits (implicit)
* `α`: the order of the sum (implicit)
* `hα`: `0 < α`
* `hζ`: `0 ≤ ζ`
* `r`: the discount rate
* `S`: the situation (implicit)
* `hS`: `S.Ok`
* `L`: other laws of the outcomes, for the same plans (implicit)
* `hL`: `∀ (i : S.menu.Opt), IsLaw (L i)`
* `h`: `∀ (i : S.menu.Opt) (y : S.Out), Upto ε (S.menu.law i y) (L i y)`

The result: the two values are right up to `2^(ζε)`. -/
theorem leastValue_upto {α : ℝ} (hα : 0 < α) (hζ : 0 ≤ ζ) (r : ℝ) {S : Situation} (hS : S.Ok)
    {L : S.menu.Opt → S.Out → ℝ} (hL : ∀ i, IsLaw (L i))
    (h : ∀ i y, Upto ε (S.menu.law i y) (L i y)) : Upto (ζ * ε) (leastValue α ζ r S)
      (leastValue α ζ r ⟨S.Out, ⟨S.menu.Opt, L⟩, S.vol, S.delay⟩) := by
  have p : (0 : ℝ) < 2 ^ (ζ * ε) := Real.rpow_pos_of_pos two_pos _
  constructor
  · rw [← inv_mul_le_iff₀ p]
    refine le_leastValue α ζ r fun q hq => ?_
    rw [inv_mul_le_iff₀ p]
    exact (leastValue_le α ζ r hS hq).trans (orderSum_upto hα hζ r hS hL h hq).1
  · rw [← inv_mul_le_iff₀ p]
    refine le_leastValue α ζ r fun q hq => ?_
    rw [inv_mul_le_iff₀ p]
    exact (leastValue_le α ζ r (ok_other hS hL) hq).trans (orderSum_upto hα hζ r hS hL h hq).2

/-- **how strongly the metric of order `β` reacts to errors in the chances**: `(1 + (ζ−1)β)/|β|`
bits for each bit of error. For `0 < β ≤ 1` this is `ζ − 1 + 1/β`.

* `β`: the order of the mean after a seen lot
* `ζ`: how much certainty counts

The result is a number. -/
noncomputable def orderPrice (β ζ : ℝ) : ℝ := (1 + (ζ - 1) * β) / |β|

/-- the logarithm of a number that is right up to `2^e`, divided by `β`, is wrong by at most
`e/|β|`.

* `β`: the divisor (implicit)
* `x`: a number (implicit)
* `y`: a number that is nearly the same (implicit)
* `e`: the error in bits (implicit)
* `h0`: `β ≠ 0`
* `hx`: `0 < x`
* `hy`: `0 < y`
* `h`: `Upto e x y`

The result is the inequality. -/
theorem logb_upto {x y e : ℝ} (h0 : β ≠ 0) (hx : 0 < x) (hy : 0 < y) (h : Upto e x y) :
    |1 / β * Real.logb 2 x - 1 / β * Real.logb 2 y| ≤ e / |β| := by
  rw [← mul_sub, abs_mul, abs_div, abs_one, one_div, inv_mul_le_iff₀ (abs_pos.2 h0),
    mul_div_cancel₀ _ (abs_pos.2 h0).ne']
  exact (upto_iff hx hy).1 h

/-- **every metric of the family of `everyOrder_iff` with an order other than 0 has a bound for the
effect of small errors.**

* `β`: the order of the mean after a seen lot (implicit)
* `ζ`: how much certainty counts (implicit)
* `h0`: `β ≠ 0`
* `h1`: `β ≤ 1`
* `hζ`: `1 ≤ ζ`
* `hz`: `0 < 1 + (ζ - 1) * β`
* `r`: the discount rate

The result: the axiom holds with `K = orderPrice β ζ`. -/
theorem rough_order (h0 : β ≠ 0) (h1 : β ≤ 1) (hζ : 1 ≤ ζ) (hz : 0 < 1 + (ζ - 1) * β) (r : ℝ) :
    AxiomRough (orderPrice β ζ) (powerOfOrder β ζ r) := by
  intro S L ε hS hL he h
  have hS' := ok_other hS hL
  have e : orderPrice β ζ * ε = (1 + (ζ - 1) * β) * ε / |β| := by
    unfold orderPrice
    ring
  rw [e]
  rcases h1.eq_or_lt with rfl | h1
  · have e2 : ∀ S : Situation, powerOfOrder 1 ζ r S = ζ * power ζ r S := fun S => by
      rw [powerOfOrder, ite_eq_right (not_lt.2 zero_le_one), familyPower_one]
    rw [e2, e2]
    have := (rough_power (zero_lt_one.trans_le hζ) r).scale (zero_le_one.trans hζ) S L ε hS hL he h
    refine this.trans_eq ?_
    rw [abs_one, div_one]
    ring
  · have a0 : 0 < (1 + (ζ - 1) * β) / (1 - β) := div_pos hz (by linarith)
    rcases lt_or_gt_of_ne h0 with hn | hp
    · have e2 : ∀ S : Situation, powerOfOrder β ζ r S = lowPower β ζ r S := fun S => by
        rw [powerOfOrder, ite_eq_left hn]
      rw [e2, e2, lowPower_eq h1 hz r hS, lowPower_eq h1 hz r hS']
      exact logb_upto h0 (leastValue_pos a0 hz.le _ hS) (leastValue_pos a0 hz.le _ hS')
        (leastValue_upto a0 hz.le _ hS hL h)
    · have e2 : ∀ S : Situation, powerOfOrder β ζ r S = betweenPower β ζ r S := fun S => by
        rw [powerOfOrder, ite_eq_right (not_lt.2 hp.le), familyPower_between hp h1]
      rw [e2, e2, betweenPower, betweenPower, betweenValue_eq_orderValue hp h1 hζ r hS,
        betweenValue_eq_orderValue hp h1 hζ r hS']
      exact logb_upto h0 (orderValue_pos a0 hz.le _ hS) (orderValue_pos a0 hz.le _ hS')
        (orderValue_upto a0 hz.le _ hS hL h)

end GoalFree
end SafeAgents
