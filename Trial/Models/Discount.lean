import SafeAgents.Models.Discount

/-!
# Trial: Examples for the weight that a metric gives to a waiting time

Phase A, step 1 (`notes/phase-a-move.md`) moved the definitions and the proved theorems of this
file, unchanged, to `SafeAgents/Models/Discount.lean`. What stays here: the examples.

The specification is `notes/model-design.md`, Sections 2.3, 2.4, 2.7, 2.8 and 2.9, as revised for
ruling 38: time is one real variable on a single scale, no model has a time unit, and a duration
is a number `d ≥ 0` of the model's field.  A metric's weight takes, beside its rate `ω`, a *factor
function* `χ`, where `χ d` stands for `e^(−ωd)`; over the real numbers it is `expFactor ω`.

This file holds: the closure of the well-formed laws; the mean duration and its condition; the
laws of the standard weight; the fit of a model's numbers to a metric's, exactly over the real
numbers and algebraically in an ordered field; `SameDiscount`; the terminal hazard, piece by
piece.  Everything is proved; the file has no `sorry`.

## Where the rest of Section 2 is

* The family of laws, its well-formedness and the definitions of the standard weight
  (`WaitLaw.weightOf`, `WaitPiece.discount`, `WaitLaw.discount`) are the core's
  (`SafeAgents/Core/Wait.lean`): the toy example reads the weight.  The fourth definition of
  Section 2.7, `WaitLaw.length`, and the laws of all four are here.
* Section 2.6 (the weight of a move, `UnitWeight`, the linear value) is the core's
  (`SafeAgents/Core/Fin.lean`).
* The mean duration of a move (`WorldModel.meanDuration`, Section 4.2) comes with the world model.

## Not printed in the specification

* Steps of proofs: `pow_bound_low`, `pow_bound_up`, `cut_bound_of_link`, `exp_neg_lt_one`,
  `cut_condition_exact`, `clock_split_pieces`.
* `WaitPiece.tilt`, the law of a piece given that the hazard has not struck, which `hazard_piece`
  states.
* The specification states in words, and gives no names for: `WaitLaw.WF.seq`, `WaitLaw.WF.mix`,
  `WaitLaw.none_wf`, `WaitLaw.fixed_wf` (Section 2.3); `WaitLaw.weightOf_seq`,
  `WaitLaw.weightOf_mix`, `WaitLaw.weightOf_none`, `WaitLaw.weightOf_fixed`,
  `WaitLaw.discount_none`, `WaitLaw.discount_fixed`, `WaitPiece.discount_zero_one`,
  `WaitLaw.discount_zero_one`, `WaitPiece.discount_nonneg`, `WaitLaw.discount_nonneg`,
  `WaitPiece.discount_fixed_le_one`, `WaitPiece.discount_clock_le_one`,
  `WaitPiece.discount_cut_le_one_iff`, `WaitPiece.discount_mapK`, `WaitLaw.discount_mapK`,
  `WaitLaw.length_seq`, `expFactor_pos`, `expFactor_le_one`, `expFactor_mul` (Section 2.7);
  `WaitLaw.SameDiscount.refl`, `.symm`, `.trans`, `fixed_seq_sameDiscount`,
  `clock_split_sameDiscount` (Section 2.8); `WaitLaw.none_mapK`, `WaitLaw.mean_none`,
  `WaitLaw.mean_fixed`.
-/

namespace SafeAgents

variable {K L : Type}

/-! ## Section 2.4: the mean duration

Rates and durations are measured on the one time scale (ruling 38). -/

/-- the counterexample of the specification: `Λ = d = 1`, `s = 9/10` give the mean `−8`.
The piece is `WaitPiece.cut Λ d s`, a clock of rate `Λ` given that it rings before `d`, with the
survival probability `s`; the numbers do not fit (over ℝ, `s` would be `e^(−1)`), so the mean is
negative.  It has no parameters; the result is the equation `mean = −8` over ℚ. -/
example : (WaitPiece.cut (1 : ℚ) 1 (9 / 10)).mean = -8 := by
  norm_num [WaitPiece.mean]

/-! ## Section 2.7: the standard weight, and how a model's numbers fit a metric's

`WaitLaw.weightOf`, `WaitPiece.discount` and `WaitLaw.discount` are the core's.  `weightOf w` is
multiplicative: it gives a sequence the product and a mixture the average of the weights, and
`none` the weight 1.  `discount ω χ` is the weight function of a metric with the rate `ω` and the
factor function `χ`, where `χ d` stands for `e^(−ωd)`. -/

/-- the counterexample of the specification: `Λ = 1`, `ω = 1/10`, `s = 9/10` and the factor
`1/2` give the weight 5.  The piece is `WaitPiece.cut Λ d s` with `Λ = d = 1`, the metric's
rate is `ω` and its factor function `χ` is constant `1/2`.  It has no parameters; the result is
the equation `discount ω χ = 5` over ℚ. -/
example : (WaitPiece.cut (1 : ℚ) 1 (9 / 10)).discount (1 / 10) (fun _ => 1 / 2) = 5 := by
  norm_num [WaitPiece.discount]

/-- the toy values: the duration 1 has the weight 9/10 under the factor 9/10, and "no wait" the
weight 1.  It has no parameters; the result is the equation for the fixed duration 1 at the
rate 0 and the constant factor 9/10. -/
example : (WaitLaw.fixed 1 : WaitLaw ℚ).discount 0 (fun _ => 9 / 10) = 9 / 10 :=
  WaitLaw.discount_fixed _ _ _

/-- "no wait" (`WaitLaw.none`) has the weight 1 at the rate 0 and the constant factor 9/10.
It has no parameters; the result is the equation `discount = 1` over ℚ. -/
example : (WaitLaw.none : WaitLaw ℚ).discount 0 (fun _ => 9 / 10) = 1 :=
  WaitLaw.discount_none _ _

/-! ### The discounted length -/

/-- the length of a fixed duration `d` is `(1 − χ d)/ω`: the discounted length
`(1 − discount ω χ)/ω` of the law that waits exactly `d`; over ℝ with `χ = expFactor ω` it is
`∫₀^d e^(−ωt) dt`.

* `K`: the scalars, the model's field
* `[Field K]`: the division by `ω`
* `ω`: the metric's rate
* `d`: the fixed duration
* `χ`: the metric's factor function, `χ d` standing for `e^(−ωd)`

The result is the equation `length ω χ = (1 − χ d)/ω`. -/
example [Field K] (ω d : K) (χ : K → K) :
    (WaitLaw.fixed d : WaitLaw K).length ω χ = (1 - χ d) / ω := by
  simp [WaitLaw.length, WaitLaw.discount_fixed]

/-! ## Section 2.9: the terminal hazard, piece by piece

Decision 11 restated for weights: a hazard of the rate `lam` acts as the change from `(ω, χ)` to
`(ω + lam, χ θ)`, where `θ d` stands for `e^(−lam d)`, the probability that the hazard does not
strike within `d`.  Law by law and move by move the identity is checked by the mathematics
reviews, not in Lean; it does not extend to the discounted length of a step. -/

/-- over the real numbers the changed weight is the standard weight of the rate `ω + lam`:
since `e^(−ωd) · e^(−lam·d) = e^(−(ω + lam)d)`, the factor function `χ θ` is `expFactor (ω + lam)`.

* `ω`: the metric's rate
* `lam`: the rate of the terminal hazard
* `p`: the piece of a law of a waiting time whose weight is taken

The result is the equation of the two weights of `p` at the rate `ω + lam`. -/
example (ω lam : ℝ) (p : WaitPiece ℝ) :
    p.discount (ω + lam) (fun d => expFactor ω d * expFactor lam d)
      = p.discount (ω + lam) (expFactor (ω + lam)) := by
  have : (fun d => expFactor ω d * expFactor lam d) = expFactor (ω + lam) :=
    funext fun d => expFactor_mul ω lam d
  rw [this]

end SafeAgents
