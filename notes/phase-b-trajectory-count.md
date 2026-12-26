# Phase B, task 3.2 (b): the weighted trajectory count

**Status (25 December 2026)**: the count is defined by its count kernel on a finite model
(definitions in `Trial/`, for review). Proved in Lean: `V = 1 + K_h V`; the agreement theorem
for natural exponents `ζ ≥ 1` over every field with a linear order and for real exponents
`ζ > 0` over ℝ, each with the special case of volume 1; the special case on a tree as a
statement about the state goals `{s}`, with `2^(I_h) = V_h`; the bridge to the counts of the
Round domain (Section 5); the verdicts on the paper's axioms (Section 6).

Specification: `notes/model-design.md`, Section 5.4; plan, task 3.2 (b), Sections 5.5 and 5.6;
ruling 19 (Assumption T). The counts of the Round domain: `notes/phase-a-g-semimarkov.md`,
Sections 4 and 5.

## 1. Setting

A world model `W` (an event game form with the importance measure Ψ), a record `H` whose aims
are the states, a weight `w` of every move (the discounting), a profile `π` of the modeller's
own movers, a human `h`, a reference mass `p₀`. The trajectory goals at the finest resolution
are the lists `g = [x₁, …, xₙ]` of states with `Ψ({xᵢ}) > 0`; the goal means the waypoint
sequence of the one-state cells `{x₁}, …, {xₙ}`, its aims are `x₁, …, xₙ`, and its volume is
`μ(g) = ∏ᵢ Ψ({xᵢ})/p₀` (`GoalSet.trajectory W (fun s y => decide (y = s)) p₀`).

Assumption T (one target at a time) is built into the capability of a sequence goal read from
the record (`HumanModel.cap`): leg `i` is evaluated under the closed policy in which `h` aims
at `xᵢ` (`H.aimed G π h xᵢ`). The boundary values are 0 throughout.

## 2. The definitions (for review)

All in `SafeAgents/Power/TrajCount.lean`.

* `WorldModel.posStates`: the list, without repetitions, of the states `a` with `Ψ({a}) > 0`
  (`Ψ({a})` is `W.importance.weight a`).
* `HumanModel.aimStep`: the step capability `q_h(a | x)`, the weight of `a` under the kernel
  to the next waypoint from `x` (`nextWaypointAt`) under the policy in which `h` aims at `a`.
  It is the capability of the one-step goal `[a]` (`HumanModel.aimStep_eq_seqCap`).
* `HumanModel.trajStep`: `K_h(x, a) = κ(Ψ({a})/p₀, q_h(a | x))` for a contribution function
  `κ(μ, C)`.
* `HumanModel.trajKernel`: the count kernel, the list over `posStates` with these weights; so
  `K_h(x, a) = 0` where `Ψ({a}) = 0`, by the definition.
* `HumanModel.trajCount`: the count `V_h = linSolve W.rank 1 K_h`, the solution of
  `V = 1 + K_h V` in the linear core.
* `goalContribution ζ μ C = μ · (C/μ)^ζ`, the contribution with a natural exponent; for `μ ≠ 0`
  it is `μ^(1−ζ) · C^ζ` (`goalContribution_eq_zpow`).

Points for review.

1. The contribution function `κ` is a parameter of the kernel and of the count; the count of
   the specification is the instance `κ = goalContribution ζ`. The reason is that the exponent
   is a natural number on the exact layer and a real number over ℝ (ruling 70).
2. The count needs the aims to be the states (a record `HumanModel S F X X K`). The abstract
   object `CountObject` takes records with any goal and aim labels; the count is not given as
   such an object here.
3. The form `μ · (C/μ)^ζ` is total (no negative power); it is the first form of the
   specification.

## 3. `V = 1 + K_h V`

`HumanModel.trajCount_eq`: under the rank law of `W`, policies on the menus, and `κ(μ, 0) = 0`,

    V_h(x) = 1 + ∑_{a : Ψ({a}) > 0} K_h(x, a) · V_h(a).

The kernel lowers the rank because a state charged by the kernel to the next waypoint has a
lower rank (`EventGameForm.nextWaypointAt_rank_lt`) and `κ(μ, 0) = 0`
(`HumanModel.trajStep_rank_lt`).

## 4. The agreement theorem

`HumanModel.trajCount_hasIntegral` (`Trial/Power/TrajCountAgree.lean`): for a natural `ζ ≥ 1`,
over every field with a linear order, if the goal set of `h` is the trajectory goal set at the
finest resolution, then for every state `x`

    V_h(x) = ∑_g μ(g)^(1−ζ) · C_h(g)(x)^ζ,

the integral over the trajectory goals (`GoalFamily.HasIntegral`: a finite list of goals carries
every nonzero term). Hypotheses: the rank law of `W` and aimed policies on the menus. Not used:
the laws of the model, `p₀ > 0`, the compatibility of the order with the field.

Proof, in four steps.

1. With boundary values 0, the capability of a sequence is, leg by leg, the expectation under
   the kernel to the next waypoint: `C(c :: rest)(x) = ∑_y q_σ(y | x) [y ∈ c] C(rest)(y)`
   (`EventGameForm.seqCap_cons_zero`); at a one-state cell `{a}` it is the product
   `q_σ(a | x) · C(rest)(a)` (`EventGameForm.seqCap_cons_point`).
2. Hence `C_h([x₁, …, xₙ])(x) = ∏ᵢ q_h(xᵢ | xᵢ₋₁)` with `x₀ = x`, and, `κ` being multiplicative
   with `κ(1, 1) = 1`, the contribution of the goal is the product of the step weights
   `∏ᵢ K_h(xᵢ₋₁, xᵢ)` (`HumanModel.trajContribution_eq_pathWeight`).
3. The solution of `V = 1 + K V` for a listed kernel that lowers the rank is the sum of these
   products over the lists of length at most the rank of `x`: `V = ∑ₙ Kⁿ 1`
   (`linSolve_one_eq_sum_pathWeight`).
4. A goal longer than the rank of `x` has the contribution 0
   (`length_le_of_pathWeight_ne_zero`), so the list of the goals of length at most the rank of
   `x` carries the integral.

The theorem for a general contribution function (`HumanModel.trajCount_hasIntegral_of`) asks
that `κ(1, 1) = 1`, `κ(μ, 0) = 0`, and that `κ` is multiplicative on the volumes with a
predicate `P` and the capabilities with a predicate `Q` that hold at 1, at products, and at the
volumes `Ψ({a})/p₀` and the step capabilities.

Limits.

* `ζ = 0`: the integral does not exist when some state has positive importance and `p₀ ≠ 0`,
  since every goal then contributes its volume and there are infinitely many goals [by hand].
* Real `ζ > 0` over ℝ [proved]: `HumanModel.trajCount_isPowerCountReal`
  (`Trial/Power/TrajCountReal.lean`). The contribution is `goalContributionReal ζ μ C =
  μ · (C/μ)^ζ` with the real power; for `μ > 0` and `C ≥ 0` it is `μ^(1−ζ) · C^ζ`
  (`goalContributionReal_eq_rpow`), and at a natural exponent it is `goalContribution`. The
  theorem asks more than the natural case: `p₀ > 0`, the laws of the game form, move weights
  that are not negative, and that the closed policy for every aim is a policy at the draws.
  From these, `q_h ≥ 0` (`HumanModel.aimStep_nonneg`).
* A coarser resolution: the integral differs from the count (specification); not treated.

## 5. Special cases

* Volume 1 (`HumanModel.trajCount_hasIntegral_unweighted` for natural `ζ`,
  `HumanModel.trajCount_hasIntegral_real_unweighted` for real `ζ`): if every trajectory goal has
  volume 1, `V_h(x) = ∑_g C_h(g)(x)^ζ`.
* All trajectories on a tree [proved] (`Trial/Power/TrajCountTree.lean`, `TrajCountPower.lean`),
  as a statement about the state goals `{s}`, one for each state `s` of positive importance
  (`GoalSet.statePoints`). The hypotheses, besides `p₀ > 0` and those of Section 4:
  1. a tree (`EventGameForm.WaypointTree`): a state that can be the next waypoint of two states
     reached from `x₀` is the next waypoint of one only. "Can" is read from the menus and the
     draws of the form, not from a policy;
  2. Assumption T for these goals below `x₀` (`HumanModel.OneTargetAt`): while `h` aims at `s`,
     the weight of the step from `x` to a next waypoint `a` through which `s` is reached is
     `q_h(a | x)`;
  3. volume 1: `Ψ({a}) = p₀` for every state `a` reached from `x₀`.

  Then `V_h(x₀) = ∑_s C_h({s})(x₀)^ζ` (`HumanModel.trajCount_tree` for natural `ζ ≥ 1`,
  `HumanModel.trajCount_tree_real` for real `ζ > 0`), and for individual power
  `I_h = λ ld ∑_s C_h({s})^ζ` (`GoalSet.IsIndividualPowerReal`) `2^(I_h/λ) = V_h(x₀)`
  (`HumanModel.two_rpow_individualPower_tree`), the relation of the plan's Section 5.6.
* On any graph without cycles `2^(I_h/λ) = V_h(x)` holds with `I_h` taken over the trajectory goals
  themselves (`HumanModel.two_rpow_individualPower_trajectory`; the game form is well-formed,
  `p₀ > 0`, `ζ > 0`). The tree is needed only to replace a trajectory by its last state.
* The hypotheses of the tree case hold together [proved] (`Trial/Power/TrajCountTreeModel.lean`):
  on every model of the domain 𝒟₀ of the Round domain (a tree with one goal `{t}` for each state
  and Assumption T) with equal masses (`RoundModel.exists_treeHypotheses`). A concrete one is the
  tree `0 → 1, 2` with aim probabilities 1/2, where `V = 3/2` for `ζ = 2`
  (`cherryHalf_treeHypotheses`). The tree case asks that the closed policy is a policy for every
  aim, also for states of importance 0; the laws of the record do not give this in general, but
  these models have it.
* **The Round domain** [proved] (`Trial/Power/TrajCountRound.lean`). Let `M` be a model of the
  Round domain over ℝ with one goal `{t}` for each state and positive masses; its graph is acyclic
  by the rank law. A record `H` *reads* `M` for `h` (`HumanModel.ReadsRound`, for review) if the
  modelled agent owns the robot's moves only and if, while `h` aims at the start of a round in
  `t`, the others behave as `M` believes for the goal `{t}`. Such a record exists for every
  choice of goal families (`RoundModel.exists_readsRound`). Then, at the start of a round in `s`,
  `V_h = n2WeightCount(a, ζ, p₀)(s)`, with `a` the discount of one round
  (`HumanModel.ReadsRound.trajCount_eq_n2WeightCount`), and `V_h = n2Count(a, ζ)(s)` if every
  mass is `p₀` (`HumanModel.ReadsRound.trajCount_eq_n2Count`). Both sides satisfy the recursion
  `V(s) = 1 + ∑_c (Ψ(c)/p₀)^(1−ζ) (a q_h(c | s))^ζ V(c)` over the successors `c`. Neither a tree
  nor Assumption T is needed.

## 6. Verdicts on the axioms

By Section 4, `I_h = λ ld V_h` is the paper's individual power of the trajectory goal set, whose
goals have volumes: `V_h = ∑_g μ(g)^(1−ζ) C(g)^ζ`. The paper's axioms are read for this goal set.
`TrajPowerAt 𝒢 λ ζ C i` (for review) says that in some lawful model the trajectory goal set is
`𝒢`, its goals have the capabilities `C`, and the power of the count is `i`. It takes the place of
`IPAt` of the Round domain, which reads the capabilities as a multiset, without the goals.

| Axiom | Verdict | Reason | Lean |
|---|---|---|---|
| (I1a), (I1b), (I1c) | fail | volumes matter, within one model and for one policy (1) | `not_TrajPowerNeutral` |
| in place of (I1) | holds | a one-to-one renaming of the goals that keeps volumes and capabilities changes nothing, nor do further goals of capability 0 | `TrajPowerAt.eq_of_volume` |
| relabelling of the states | holds | | `HumanModel.RelabelledAlong.trajCount_eq` |
| (I2a), (I2b) | hold | strictly increasing and continuous in every capability | `TrajPowerAt.lt_of_le`, `TrajPowerAt.continuous_entry` |
| (I3), goal by goal | holds | `V` is a sum over the goals | `TrajPowerAt.lt_iff_of_eq` |
| (I4) | holds | goals of capability 0 add 0 | `TrajPowerAt.eq_of_volume` (`h0`) |
| (I5a) | fails | a goal of small volume can lose more than the other gains (2) | `not_TrajPowerTransfer` |
| in place of (I5) | holds, `ζ > 1` | transfer to a goal with at least the same density `C/μ` | `TrajPowerAt.lt_of_transfer` |
| (I6a), (I6e) | no instance | the empty trajectory always has capability 1 | `TrajPowerAt.factor_eq_one` |
| (I6n) | fails | as for the paper's own formula, with volume 1 (3) | `not_TrajPowerScale` |
| in place of (I6) | holds | the same goals, attained in both profiles, are not scaled | `TrajPowerAt.lt_of_scale` |
| (I7), (I7o), products | fail | on trees with volume 1 and one step left (4) | `not_TrajPowerProduct` |
| splitting of a state | holds | `AxiomG2Split` of step (g), through the bridge | `HumanModel.ReadsRound.trajCount_split` |

The counterexamples, all with `λ = 1`, `ζ = 2`, `p₀ = 1` and no discount:

1. Two sure steps side by side in one model, `0 → 1` and `2 → 3`, with the volumes 1 of `[1]` and
   1/2 of `[3]`. At `0` and at `2` two goals have capability 1 and all others 0, but `V(0) = 2` and
   `V(2) = 3`.
2. The tree `0 → 1, 2` with the volumes 1/4 and 1. The capabilities 1/4 and 1/2 give `V = 3/2`;
   after a transfer of 1/8 they are 1/8 and 5/8, and `V = 93/64`.
3. The same tree with volume 1. The capabilities 1, 0 give `V = 2`, and 9/10, 9/10 give 2.62. With
   the factor 1/2 on the capabilities below 1 these become 2 and 1.405.
4. Two sure steps `0 → 1` have `V = 2` each. Their synchronous product is one sure step with
   `V = 2`, not 4.

Remarks on the readings.

* (I3a) and (I3b) speak of the multiset of the capabilities and presuppose (I1); the row (I3) is
  the reading that names the goal, as (I3c), and it holds for any four realised situations.
* (I4a) adds one goal to a model. The trajectory goal set is given by the world model, so a single
  goal cannot be added; adding a state adds many trajectories, and they do not count as long as
  their capability is 0.
* (I5b) compares two states of one model. By hand it fails with the numbers of (2) on a graph in
  which two states both lead to `1` and `2`; this is not in Lean.
* (I6d), one sure step before each of two states: if the two states have the same importance their
  order is kept, since the count before the step is `1 + κ V` with the same `κ > 0` [by hand].

On a tree with equal importance and Assumption T, `V_h` is the paper's sum `∑_s C({s})^ζ` over the
state goals (Section 5). For this goal set all volumes are 1, so (I1) and, for `ζ > 1`, (I5) hold
as printed (`GoalSet.IsIndividualPowerReal.eq_of_volume`,
`GoalSet.IsIndividualPowerReal.lt_of_transfer`); (I6n) and (I7) fail there too.

(I7) in the paper is additivity over products of games. The splitting of a state is an axiom of
step (g): together with the compatibility at all masses (`AxiomG2CompatAll`), (CN0) and (CW1) to
(CW3) it singles out the weighted count on the Round models without cycles in which every state is
one goal and has a mass in `(0, 1]` (`countWeighted_of_compatAll`, for `0 < p₀ ≤ 1`). The count
axioms (CN0), (CW1) to (CW4) and (CW6) are proved there for `n2WeightCount`
(`n2WeightCount_axiomsW`) and read for `V_h` through the bridge.

## 7. Lean names

* `SafeAgents/Power/TrajCountSeq.lean` (proved): `EventGameForm.seqCap_cons_zero`,
  `EventGameForm.seqCap_cons_point`, `EventGameForm.seqSolve_cons_succ`.
* `SafeAgents/Power/TrajCountPaths.lean` (proved): `listsUpTo`, `pathWeight`,
  `linSolve_one_eq_sum_pathWeight`, `length_le_of_pathWeight_ne_zero`.
* `SafeAgents/Power/TrajCountRank.lean` (proved): `EventGameForm.nextWaypointAt_rank_lt`,
  `linSolve_one_ofFn_eq`, `GoalFamily.HasIntegral.congr`.
* `SafeAgents/Power/TrajCount.lean`: the definitions, for review (`WorldModel.posStates`,
  `HumanModel.aimStep`, `HumanModel.trajStep`, `HumanModel.trajKernel`,
  `HumanModel.trajCount`, `goalContribution`); proved: `HumanModel.trajCount_eq`,
  `HumanModel.aimStep_eq_seqCap`, `HumanModel.trajStep_rank_lt`, `goalContribution_eq_zpow`.
* `Trial/Power/TrajCountAgree.lean` (proved): `HumanModel.cap_trajectory`,
  `HumanModel.trajContribution_eq_pathWeight`, `HumanModel.trajCount_hasIntegral_of`,
  `HumanModel.trajCount_hasIntegral`, `HumanModel.trajCount_hasIntegral_unweighted`.
* `SafeAgents/Power/TrajCountReach.lean` (proved): `EventGameForm.gac_zero_eq_nextWaypointAt`,
  `EventGameForm.gac_zero_rank_lt`, `linSolve_one_ofFn_unique`.
* `SafeAgents/Power/TrajCountNonneg.lean` (proved): `EventGameForm.nextWaypointAt_nonneg`,
  `map_sum_of_atMostOne`.
* `Trial/Power/TrajCountGraph.lean`: definitions for review (`EventGameForm.IsNextWaypoint`,
  `EventGameForm.WaypointReach`, `EventGameForm.WaypointTree`); proved:
  `EventGameForm.isNextWaypoint_of_ne_zero`, `EventGameForm.waypointReach_of_gac_ne_zero`,
  `EventGameForm.WaypointTree.next_unique`.
* `Trial/Power/TrajCountReal.lean`: definitions for review (`goalContributionReal`,
  `GoalSet.IsPowerCountReal`, the real form of `goalContribution` and `GoalSet.IsPowerCount`);
  proved: `HumanModel.trajCount_isPowerCountReal`,
  `HumanModel.trajCount_hasIntegral_real_unweighted`.
* `Trial/Power/TrajCountTree.lean`: definitions for review (`GoalSet.statePoints`,
  `HumanModel.OneTargetAt`; the device `HumanModel.stateCap`); proved:
  `HumanModel.trajCount_tree_of`, for a contribution function `κ`.
* `Trial/Power/TrajCountPower.lean`: definition for review (`GoalSet.IsIndividualPowerReal`);
  proved: `HumanModel.one_le_trajCount`, `HumanModel.trajCount_tree`,
  `HumanModel.trajCount_tree_isPowerCountReal`, `HumanModel.trajCount_tree_real`,
  `HumanModel.two_rpow_individualPower_tree`, `HumanModel.two_rpow_individualPower_trajectory`.
* `Trial/Power/TrajCountRound.lean`: definition for review (`HumanModel.ReadsRound`); proved: the
  bridge (Section 5), `HumanModel.ReadsRound.aimStep_child`,
  `HumanModel.ReadsRound.isPolicyAtDraws`.
* `Trial/Power/TrajCountTreeModel.lean` (proved): `RoundModel.isNextWaypoint_base`,
  `RoundModel.waypointTree_round`, `HumanModel.ReadsRound.oneTargetAt`,
  `RoundModel.exists_treeHypotheses`, `cherryHalf_treeHypotheses`.
* `Trial/Power/TrajCountGoalAxioms.lean` (proved): the axioms for any goal set with volumes,
  `GoalSet.IsIndividualPowerReal.eq_of_volume`, `….lt_of_le`, `….continuous_entry`,
  `….lt_iff_of_terms`, `….lt_of_transfer`.
* `Trial/Power/TrajCountAxioms.lean`: definition for review (`TrajPowerAt`); proved: the positive
  verdicts of Section 6, `HumanModel.cap_eq_pathWeight`, `TrajPowerAt.facts`.
* `Trial/Power/TrajCountRoundPower.lean`: the device `RoundModel.roundStep`; proved:
  `RoundModel.exists_trajModel` (one model of the count for all states of a Round model),
  `RoundModel.trajPowerAt`, `HumanModel.ReadsRound.trajCount_split`.
* `Trial/Power/TrajCountSmallTrees.lean` (proved): devices, the count and the capabilities on the
  tree `0 → 1, 2` and on two steps side by side (`twinTree`).
* `Trial/Power/TrajCountAxiomsNot.lean`: the refuted claims `TrajPowerNeutral`,
  `TrajPowerTransfer`, `TrajPowerScale`, `TrajPowerProduct`; the device `RoundCountObject.toIP`.
* `Trial/Power/TrajCountListed.lean` (proved): `RoundGACObject.powerCount_eq_countPower`,
  `GoalSet.listed_isPowerCountReal`, `PowerCount.countPower_isPowerCountReal`: the sums of powers
  over the listed goals in the trial library are one quantity, `GoalSet.IsPowerCountReal`.
