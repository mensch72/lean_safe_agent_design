# The complete weighted power metric: which axioms force it

25 December 2026. *Status: a draft. The axioms and the argument are derived by hand, and every row of
the tables is tested with random numbers; the proof in Lean is in work (plan task 3.12). Parts of the
metric are characterised in Lean on other kinds of models; they are named in Section 6.*

No axiom here is required, and none is better than its rival (rulings 46, 109 and 119 of
`DECISIONS.md`). The note says which axioms tell the versions apart.

## 1. The metric

A model is a set of states without recurrence. A *player* `h` is a person or a group that acts as one,
with a weight `ω_h > 0`. At a state, a *waypoint* `y` of `h` is an action of `h` together with the state
that comes next. The metric reads three things of it:

* its volume `v_y > 0`: the weight of the action times the weight of the state, divided by the yardstick
  `p₀` of the model;
* the law `μ_y` of the time until `y` is reached while `h` aims at it. Its total mass is the probability
  of success. With a discount `a` per unit of time, `0 < a < 1`, the *capability* is `κ_y = E a^t`, where
  failure counts 0;
* the state after it, with its own count.

The three levels are

* the count of the paths that `h` can bring about: `V(s) = 1 + ∑_y v_y^(1−ζ) κ_y^ζ V(y)`, and `V = 1`
  at the end of play;
* the power of all players now: `P(s) = −(1/ξ) log₂ ∑_h ω_h 2^(−ξ I_h(s))` with
  `I_h = (1/ζ) log₂ V_h`;
* long-term power: `2^(−η L(s)) = E[(1 − γ^D) 2^(−η P(s)) + γ^D 2^(−η L(s′))]`, where `D` is the random
  wait until the next state `s′`, and `L` has given values at the end of play.

On a hierarchy of models of different detail the same formulas are read off one model, in which every
region is described by its finest model (`notes/hierarchy-metric.md`).

## 2. The count

The axioms are about the value `V(s)` of any count. The third column names a formula that breaks this
axiom and meets all the others, so none of them follows from the rest.

| Axiom | In words | A formula that breaks only this one |
|---|---|---|
| End | At the end of play the count is 1. | twice the count |
| Local | `V(s)` reads only the volumes, the laws and the later counts of the waypoints at `s`. | an exponent that depends on the number of players |
| Separate | What a waypoint adds does not depend on the other waypoints. | an increasing function of the count, such as `(V² + 2)/3` |
| Flat | A path is a goal: a path of two steps adds the same as one step with the product of the volumes and the sum of the waits. | a count in which later steps weigh less, or not at all |
| Capability | A law `μ_y` is read only through `κ_y`. | the mean over the waits, `∑ v^(1−ζ) q^(ζ−1) ∫ a^(ζt) dμ V(y)` |
| Monotone | More capability of a waypoint raises the count. | `ζ ≤ 0`; the constant 1 |
| Split | A waypoint may be divided into two with parts of its volume and of its capability in the same proportion. | any other exponent of the volume |

**Result.** A count that meets all of them is `V` for some `ζ > 0`.

*Why.* By the third axiom `V = 1 + ∑ t(v, κ, V(y))`. "Flat" for one and for two steps that follow makes `t`
additive in the later count, hence proportional to it: `t = τ(v, κ) V(y)` with `τ` multiplicative. A
monotone multiplicative function of `κ` is a power `κ^ζ`. "Split" makes `τ(v, 1) v^ζ` additive in `v`, so
`τ(v, 1) = v^(1−ζ)`. So the exponents of state weights, action weights and random waits come from the
same three lines.

## 3. The power of all players now

`P` is a function of the pairs `(ω_h, V_h)`.

| Axiom | In words | A formula that breaks only this one |
|---|---|---|
| Split of a player | A group may be divided into two groups with the same count. | weights that enter squared, or not at all |
| Separable | A player whom nothing touches does not change a comparison. | an exponent `ξ` that depends on the total weight |
| Ratio | A common factor on all `V_h^(1/ζ)` shifts `P` by its logarithm. | the mean on another scale, such as `1/(1 + I)` |
| No compensation | `P` stays bounded if the count of one player alone grows. | `ξ < 0` |
| Unit | One player of weight 1 has `P = I`. | `P + 1` |

**Result.** With continuity, `P` is the formula of Section 1 for some `ξ > 0`. The least power
`min_h I_h` is the limit `ξ → ∞`; it breaks "separable" in the strict form used here.

The logarithm in `I_h` is a unit here. For goals that are sets of states it follows from an axiom on two
processes side by side; for paths as goals it does not, since the counts of two processes do not
multiply.

## 4. Long-term power

`L(s)` is a function of `P(s)` and of the joint law of the wait and of the later `L`.

| Axiom | In words | A formula that breaks only this one |
|---|---|---|
| No time, no power | At a wait of 0 the present power plays no role. | chance judged by gains and losses against the present power |
| Two chances are one | Two chance moves in a row, without a wait, count as one. | extra weight on the worst case |
| A wait may be cut | A wait at constant power may be cut in two. | hyperbolic discounting, `1/(1 + d)` in place of `γ^d` |
| Early or late news | It does not matter whether chance is resolved before or after a wait at constant power. | an exponent `ρ ≠ 1` on the bracket |
| Common shift | The same amount added to all powers is added to `L`. | the mean on another scale, such as `1/(1 + e^x)` |
| Increasing | More power now, or later, is more. | only the end counts, `γ = 1` |
| Steady state | Constant power for ever has this value. | a constant factor on the first term |
| No compensation | `L` stays bounded if only the present power grows. | `η < 0`, or the mean of `P` |

**Result.** With continuity, `L` is the formula of Section 1 for some `η > 0` and `0 < γ < 1`.

*Why.* "Two chances are one" gives a mean on some scale `u`. "Early or late news" makes the effect of a
wait affine on this scale, and "a wait may be cut" makes its factor `γ^d`. The common shift leaves
exponential scales and the linear one; the last axiom leaves `η > 0`. The exponent `ρ = 1` of the
recursion is thus a result. The axiom on early and late news is that of Kreps and Porteus (1978) on the
timing of the resolution of uncertainty.

## 5. Beside it

* *Waits that count.* If a wait may be cut in two in the count as well, a wait of length `d` counts
  `(1 − a^(ζd))/(1 − a^ζ)` and not 1. This axiom contradicts the list of Section 2, for which a state at
  which nothing happens is a goal like any other. Both versions stand side by side.
* *Copies of an action.* If each of two copies of an action can be aimed at by itself, their
  capabilities are equal and not divided, and the volume of an action enters with the exponent 1
  instead of `1 − ζ`.
* *The numbers.* The axioms leave `ζ, a, ξ, η, γ`, the weights and the yardstick `p₀` open.
* *Hierarchies* add one axiom: the value is read off the model that joins the finest descriptions.

## 6. What is proved in Lean so far

* State weights and the exponent `ζ`, for paths of states on acyclic models with steps of equal length
  (`firstTheoremCountWeightedAll`).
* Weights of players and the form of `P`, for goals that are sets of states, with waits of any length
  (`smFirstTheoremPWeightedScale`).
* Time weights and `η > 0`, on the same models (`smFirstTheoremTEv_uncond`, `smFirstTheoremLEv_uncond`).
* The two versions for waits (`firstTheoremCountSMFull`; for random waits `eventRule_of_axioms`,
  `capRule_of_axioms`), and the exponents of an action's volume for one term (`weightTheorem_two`).

The theorem of this note joins these parts on one kind of model.
