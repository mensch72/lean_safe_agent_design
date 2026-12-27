# Phase B: individual power pointwise, and the Bellman equation of long-term power

Task 3.2 of the plan, part (a) and the recursion of long-term power for `ρ = 1`.  State of
24 December 2026 (wave 12, round 2).  Everything listed under "proved" compiles; what is by hand
is marked `[by hand]`, what is not done `[open]`.  Definitions in `Trial/` wait for review.

## 1. The Bellman equation of long-term power, `ρ = 1`

The EMPO paper's long-term power is `L(s) = −ld E (∑_u γ_r^u 2^(−η P(s_u)))^ρ` (equation (4)).
For `ρ = 1` it states the recursion (7):
`−2^(−L(s)) = −2^(−η P(s)) + 1[s ∉ 𝒮^⊤] γ_r E(−2^(−L(s')))`.

**The positive sum.**  For a cost `c` of the states and a discount factor `γ`, let
`W(s) = E ∑_u γ^u c(s_u)`, the expectation over the trajectories from `s₀ = s`
(`RoundModel.restLaw`, `discSum`).  Proved, over every ordered commutative semiring:

* `RoundModel.lpBellman_restLaw` (`SafeAgents/Power/LPBellman.lean`):
  `W(s) = c(s) + 1[s not terminal] γ E_{s'} W(s')`, the next state drawn from
  `RoundModel.stepLaw`.  No logarithm, no power, no sign.
* `RoundModel.lpBellman_restLaw_meas`, `RoundModel.lpBellman_eq_linSolve`
  (`SafeAgents/Power/LPBellmanLin.lean`): with the kernel
  `k(s) = 1[s not terminal] γ • stepLaw(s)`, `W = c + k W` in the form of the linear core, and
  `W = linSolve M.rank c k`, the unique solution.  The laws of the core apply to `W`.

**The paper's form.**  Over `ℝ`, for objects `P`, `T`, `L` with
`T = −lamT · ld ∑_u γ^u 2^(−η P(s_u))` (third form of Proposition 5, `TPOfSeq`) and
`L = −lamL · ld E 2^(−ρ T)` (third form of Proposition 6, `LPOfLaw`), on a part of the Round
domain, with `γ ≥ 0`, `ρ · lamT = 1` and `κ · lamL = 1`.  Proved in
`SafeAgents/Power/LPBellman.lean`:

* `RoundModel.lpBellman_two_rpow_eq`: `2^(−κ L(s)) = W(s)` for the cost `c = 2^(−η P)`;
* `RoundModel.lpBellman_paper_form`:
  `2^(−κ L(s)) = 2^(−η P(s)) + 1[s not terminal] γ E_{s'} 2^(−κ L(s'))`;
* `RoundModel.lpBellman_paper_signed`: the same with the paper's signs, equation (7).

The condition `ρ · lamT = 1` says that the sum enters the expectation with the exponent `1`.
All statements hold for every policy of the robot (ruling 71: no decision rule is fixed), and for
every list of counted humans that is not empty and has no repetition.

| scale | `lamT` | `lamL` | `ρ` | `κ` | the recursion is for |
|---|---|---|---|---|---|
| the paper's | `1` | `1` | `1` | `1` | `2^(−L)` |
| rescaled (ruling 70) | `1/η` | `1/η` | `η` | `η` | `2^(−η L°)` |

On the rescaled scale `T° = −(1/η) ld Z` and `L° = −(1/(η r)) ld E Z^r` with the count exponent
`r = 1`, so `2^(−ρ T°) = Z` for `ρ = η` (`notes/normalisation.md`, Section 2.2).

**The paper's objects** (`SafeAgents/Power/LPBellmanPaper.lean`, proved): `paperT_tpOfSeq`,
`paperL_lpOfLaw` (the trial objects have the third forms with the scale factors `1`);
`paperL_bellman`: equation (7) for `paperL (paperT P γr η) 1`, any `P`; `paperLP_bellman`: for
`paperLP γh ζ ξ γr η 1` and `paperPP γh ζ ξ`.

**Names for review** (same trial file): `RoundModel.longCost` (`W`), `RoundModel.actionCost`
(`q(s, a_r) = E_{s'} W(s')`), with `RoundModel.longCost_eq` and
`RoundModel.stepLaw_expect_longCost` (`E_{s'} W(s') = E_{a_r ∼ π(s)} q(s, a_r)`);
`RoundModel.longCostPow`, the sum with a natural exponent `ρ`, a definition only (ruling 41;
`longCostPow_one`).

Why the positive form first: the linear core solves `V = c + k V` over semirings, without
subtraction, and its order laws need weights of `k` that are not negative: then the solution grows
with the cost (`linSolve_mono`), and it is not negative if the cost is not (`linSolve_nonneg`); the
signed form needs a ring and is the negative of the positive one.

`[open]`:

* the same sum on the general layer (an event game form): a proposal stands for review
  (`EventGameForm.occSum`, `Trial/Power/EmbeddingOcc.lean`: the time integral over the waits); the
  library's long-term power per event is `smEvLP` (`notes/phase-b-embedding.md`);
* the robot's decision rule (ruling 71): candidates and axioms stand for review, none is chosen
  (`notes/phase-b-decision-rules.md`, `notes/phase-b-certainty-equivalents.md`);
* for `ρ ≠ 1` there is no one-step recursion in the long-term power alone (`present_of_next_iff`,
  `Trial/Power/CertEquivOrder.lean`); general `ρ` beyond the definition `longCostPow` is deferred,
  as the plan's default says.

## 2. Individual power, pointwise from the values of capability

The paper's individual power is `I_h(s) = ld ∑_{g ∈ 𝒢_h} C_h^g(s)^ζ` (equation (2)): a function
of the values of capability at the state `s` alone.

**The exact layer, lists** (`SafeAgents/Power/IPPointwise.lean`, proved; a semiring, natural `z`):

* `listPowSum z xs = ∑_i x_i^z`; `RoundGACObject.powerCount C z M πr h s`, the count
  `∑_{g ∈ 𝒢_h} C_h^g(s)^z` on the Round domain (`powerCount_eq_listPowSum`);
* `listPowSum_nonneg`; `one_le_listPowSum`: a value `1` among values `≥ 0` gives a count `≥ 1`;
  `listPowSum_le_length`: values in `[0, 1]` give a count of at most the number of goals;
* `listPowSum_map_mul`: a common delay `C ↦ γ C` multiplies the count by `γ^z`;
* `listPowSum_one`: for `z = 1` the count is the sum; `map_listPowSum`: transfer along a
  homomorphism of the scalars; `listPowSum_map_mono` (`Trial/Power/IPPointwiseLog.lean`): the
  count is monotone in the capabilities.

**Any goal set** (`SafeAgents/Power/IPPointwiseGen.lean`, proved; a division ring).  On the general
layer a goal set has a carrier, which need not be listed, and volumes;
`notes/model-design.md` (Sections 5.4 and 6.6) reads the paper's sum as the integral of the
contributions `μ(g) · (C(g)/μ(g))^ζ`.

* `goalContribution z μ c = μ · (c/μ)^z`; `goalContribution_one` (`= c^z` for `μ = 1`),
  `goalContribution_succ` (`= c^(z+1) / μ^z`);
* `GoalSet.IsPowerCount 𝒢 z cap v`: `v` is the integral (`GoalFamily.HasIntegral`) of the
  contributions, for the capabilities `cap` at one state; `HumanModel.IsPowerCount`: the
  instance for the capability `HumanModel.cap` of the library, the linear metric;
* `GoalSet.IsPowerCount.unique`; `GoalSet.isPowerCount_congr`: the count depends on the
  capabilities only through their values at the goals of the carrier;
  `GoalSet.isPowerCount_of_listed`: for a listed carrier it is the sum of the contributions;
  `GoalSet.isPowerCount_unweighted`: for an unweighted listed goal set it is the paper's sum
  `listPowSum`; `GoalSet.one_le_of_isPowerCount`: for an unweighted listed goal set and capabilities
  `≥ 0`, a certain goal gives a count `≥ 1`.

**Over `ℝ`**: individual power on the scale `lam` is `lam · ld` of the count (`lam = 1` on the
paper's scale, `lam = 1/ζ` on the rescaled scale of ruling 70).

* `two_rpow_scaledLogb`, `scaledLogb_le_iff`, `scaledLogb_nonneg`, `scaledLogb_delay`
  (`SafeAgents/Power/IPPointwise.lean`): the count is `2^(κ · lam · ld X)` for `κ · lam = 1`; the
  order is kept for `lam > 0`; `0 ≤ lam · ld X` for `X ≥ 1`; a common delay shifts individual
  power by `lam · z · ld γ` (`ζ ld γ` on the paper's scale, `ld γ` on the rescaled scale);
* `RoundGACObject.rpow_sum_eq_powerCount`: for the real exponent `(z : ℝ)` the sum in
  `IPPaperForm` is the count of the exact layer;
* the Round domain (`Trial/Power/IPPointwiseRound.lean`): `RoundGACObject.one_le_powerCount` (under
  coverage (G1), for capabilities `≥ 0` that are 1 in the goal), `powerCount_le_length`,
  `powerCount_nonneg`; for `I` of the paper's form with a natural exponent:
  `ipPointwise_eq_scaledLogb` and, under the conditions of `one_le_powerCount`,
  `ipPointwise_nonneg` (`I ≥ 0`, for `lam ≥ 0`) and `ipPointwise_two_rpow` (`2^(κ I) = ∑_g C^z`, for
  `κ · lam = 1`);
* the general layer: `ipPointwise_gen_form` (`SafeAgents/Power/IPPointwiseGen.lean`): `I` of the
  form `IPSumFormGen` with `x ↦ x^z`, `y ↦ lam · ld y` is `lam · ld` of the count, at an unweighted
  listed goal set;
  `GoalSet.IsIndividualPower` (`Trial/Power/IPPointwiseLog.lean`): the relation
  `i = lam · ld v` for a positive count `v`, with `unique`, `two_rpow`, `rescale`,
  `isIndividualPower_unweighted` and `nonneg`.

Cautions: `Real.logb 2 0 = 0`, so positivity of the count is a hypothesis wherever the logarithm
is inverted or compared; (G1) enters as a hypothesis, as the plan asks.

Goal sets with volumes and a real exponent `ζ` over `ℝ` are defined since, for review:
`GoalSet.IsPowerCountReal` (`Trial/Power/TrajCountReal.lean`) and `GoalSet.IsIndividualPowerReal`
(`Trial/Power/TrajCountPower.lean`). `[open]`: that the count of the Round image for the
linear-metric capability is `powerCount` (it belongs to the embedding theorem, task 3.1).
