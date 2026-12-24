# Phase B: individual power pointwise, and the Bellman equation of long-term power

Task 3.2 of the plan, part (a) and the recursion of long-term power for `ρ = 1`.  State of
24 December 2026 (wave 12, round 1).  Everything listed under "proved" compiles; what is by hand
is marked `[by hand]`, what is not done `[open]`.

## 1. The Bellman equation of long-term power, `ρ = 1`

The EMPO paper's long-term power is `L(s) = −ld E (∑_u γ_r^u 2^(−η P(s_u)))^ρ` (equation (4)).
For `ρ = 1` it states the recursion (7):
`−2^(−L(s)) = −2^(−η P(s)) + 1[s ∉ 𝒮^⊤] γ_r E(−2^(−L(s')))`.

**The positive sum.**  For a cost `c` of the states and a discount factor `γ`, let
`W(s) = E ∑_u γ^u c(s_u)`, the expectation over the trajectories from `s₀ = s`
(`RoundModel.restLaw`, `discSum`).  Proved, over every ordered commutative semiring
(`SafeAgents/Power/LPBellman.lean`):

* `RoundModel.lpBellman_restLaw`: `W(s) = c(s) + 1[s not terminal] γ E_{s'} W(s')`, the next
  state drawn from `RoundModel.stepLaw`.  No logarithm, no power, no sign: the equation has the
  shape `V = c + k V` of the linear core.

**The paper's form.**  Over `ℝ`, for objects `P`, `T`, `L` with
`T = −lamT · ld ∑_u γ^u 2^(−η P(s_u))` (third form of Proposition 5, `TPOfSeq`) and
`L = −lamL · ld E 2^(−ρ T)` (third form of Proposition 6, `LPOfLaw`), on a part of the Round
domain, with `γ ≥ 0`, `ρ · lamT = 1` and `κ · lamL = 1`.  Proved in the same file:

* `RoundModel.lpBellman_two_rpow_eq`: `2^(−κ L(s)) = W(s)` for the cost `c = 2^(−η P)`;
* `RoundModel.lpBellman_paper_form`:
  `2^(−κ L(s)) = 2^(−η P(s)) + 1[s not terminal] γ E_{s'} 2^(−κ L(s'))`;
* `RoundModel.lpBellman_paper_signed`: the same with the paper's signs, equation (7).

The condition `ρ · lamT = 1` says that the sum enters the expectation with the exponent `1`.

| scale | `lamT` | `lamL` | `ρ` | `κ` | the recursion is for |
|---|---|---|---|---|---|
| the paper's | `1` | `1` | `1` | `1` | `2^(−L)` |
| rescaled (ruling 70) | `1/η` | `1/η` | `η` | `η` | `2^(−η L°)` |

On the rescaled scale `T° = −(1/η) ld Z` and `L° = −(1/(η r)) ld E Z^r` with the count exponent
`r = 1`, so `2^(−ρ T°) = Z` for `ρ = η` (`notes/normalisation.md`, Section 2.2).

Why the positive form first: the linear core solves `V = c + k V` over semirings, without
subtraction, and its order laws (`linSolve_nonneg`, `linSolve_mono`) are for costs that are not
negative; the signed form needs a ring and is the negative of the positive one.

`[open]` for the next rounds:

* that `W` is the solution `linSolve` of the linear core for the kernel `γ • stepLaw` cut at
  terminal states, and the same sum on the general layer (an event game form) as an instance of
  `linValue`, each waypoint landing contributing its cost; how the sum reads the durations of
  the steps outside the Round domain is not decided (`notes/model-design.md`, Section 6.6);
* names in `Trial/` for the positive sum and for the robot's action cost
  `q(s, a_r) = E_{s'} W(s')`, and the candidates for the robot's decision rule (ruling 71:
  `∝ q^(−n)` with the exponent as a parameter; the family `∝ (E W^(1/(η ρ)))^(−β)`), as
  definitions for review; no rule is selected;
* the instance for the trial objects `paperT`, `paperL` with `ρ = 1` `[by hand: the two forms
  hold with lamT = lamL = 1]`;
* for `ρ ≠ 1` the quantity `E Z^ρ` is not linear in the sum, and no one-step recursion of this
  kind is claimed (ruling 41 keeps `ρ ≠ 1` as a candidate known to fail truncation).

## 2. Individual power, pointwise from the values of capability

The paper's individual power is `I_h(s) = ld ∑_{g ∈ 𝒢_h} C_h^g(s)^ζ` (equation (2)): a function
of the values of capability at the state `s` alone.  Stated and proved in
`Trial/Power/IPPointwise.lean` (definitions for review):

**The exact layer** (a semiring, natural exponent `z`):

* `listPowSum z xs = ∑_i x_i^z` for a list of values; `RoundGACObject.powerCount C z M πr h s`, the
  count `∑_{g ∈ 𝒢_h} C_h^g(s)^z` on the Round domain (`powerCount_eq_listPowSum`);
* `listPowSum_nonneg`; `one_le_listPowSum`: a value `1` among values `≥ 0` gives a count `≥ 1`
  (under coverage (G1) the state lies in a goal); `listPowSum_le_length`: values in `[0, 1]` give a
  count of at most the number of goals;
* `listPowSum_map_mul`: a common delay `C ↦ γ C` multiplies the count by `γ^z`;
* `listPowSum_one`: for `z = 1` the count is the sum; `map_listPowSum`: transfer along a
  homomorphism of the scalars.

**Over `ℝ`**: individual power on the scale `lam` is `lam · ld` of the count (`lam = 1` on the
paper's scale, `lam = 1/ζ` on the rescaled scale of ruling 70).

* `RoundGACObject.rpow_sum_eq_powerCount`: for the real exponent `(z : ℝ)` the sum in the
  library's `IPPaperForm` is the count of the exact layer;
* `two_rpow_scaledLogb`: `2^(κ · lam · ld X) = X` for `κ · lam = 1`, `X > 0`;
* `scaledLogb_le_iff`: for `lam > 0` the scaled logarithm keeps the order of positive counts;
* `scaledLogb_nonneg`: `0 ≤ lam · ld X` for `lam ≥ 0`, `X ≥ 1`;
* `scaledLogb_delay`: `lam · ld (γ^z X) = lam · z · ld γ + lam · ld X`: a common delay shifts
  individual power by `ζ ld γ` on the paper's scale and by `ld γ` on the rescaled scale.

Cautions: `Real.logb 2 0 = 0`, so positivity of the count is a hypothesis wherever the logarithm
is inverted or compared.

`[open]` for the next rounds: monotonicity of the count in the values; the count on the general
layer as a relation through `GoalFamily.HasIntegral`, for any goal set; the statements for an
object `I` of the form `IPPaperForm` with a natural exponent (they follow by rewriting with
`rpow_sum_eq_powerCount` `[by hand]`).
