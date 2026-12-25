# Phase B, task 3.2 (b): the weighted trajectory count

**Status (25 December 2026)**: the count is defined by its count kernel on a finite model
(definitions in `Trial/`, for review). Proved in Lean: `V = 1 + K_h V`; the agreement theorem
for natural exponents `ζ ≥ 1` over every field with a linear order and for real exponents
`ζ > 0` over ℝ, each with the special case of volume 1; the special case on a tree as a
statement about the state goals `{s}`, with `2^(I_h) = V_h`. Open: the bridge to the counts of
the Round domain, and the verdicts on the axioms (Section 6).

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

All in `Trial/Power/TrajCount.lean`.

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
* `powContribution ζ μ C = μ · (C/μ)^ζ`, the contribution with a natural exponent; for `μ ≠ 0`
  it is `μ^(1−ζ) · C^ζ` (`powContribution_eq_zpow`).

Points for review.

1. The contribution function `κ` is a parameter of the kernel and of the count; the count of
   the specification is the instance `κ = powContribution ζ`. The reason is that the exponent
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
  (`goalContributionReal_eq_rpow`), and at a natural exponent it is `powContribution`. The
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
  (`GoalSet.statePoints`). The hypotheses:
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
* On any graph `2^(I_h/λ) = V_h(x)` holds with `I_h` taken over the trajectory goals themselves
  (`HumanModel.two_rpow_individualPower_trajectory`). The tree is needed only to replace a
  trajectory by its last state.
* Limits of the tree case. It asks that the closed policy charge menu actions only for every
  aim, also for states of importance 0, for which the laws of the record do not give it. No
  concrete model that satisfies all the hypotheses together is checked in Lean.
* The Round domain: there the count on a tree is `n2Count` (`n2Count_eq_sum`); the bridge from
  the count of this note to the counts of the Round domain (`n2Count`, `n2WeightCount`) is
  [open in Lean].

## 6. Verdicts on the axioms

[open]. The count axioms (CN0) to (CN6) and the axioms (G2) of the weighted count are stated on
the Round domain, where they are proved for `n2Count` and `n2WeightCount`
(`n2Count_axioms`, `n2WeightCount_shape`, `n2WeightCount_compat`, `n2WeightCount_split`). They
transfer to the count of this note through the bridge of Section 5. Which of the paper's axioms
for individual power the weighted count satisfies in place of (I1) is not examined yet.

## 7. Lean names

* `SafeAgents/Power/TrajCountSeq.lean` (proved): `EventGameForm.seqCap_cons_zero`,
  `EventGameForm.seqCap_cons_point`, `EventGameForm.seqSolve_cons_succ`.
* `SafeAgents/Power/TrajCountPaths.lean` (proved): `listsUpTo`, `pathWeight`,
  `linSolve_one_eq_sum_pathWeight`, `length_le_of_pathWeight_ne_zero`.
* `SafeAgents/Power/TrajCountRank.lean` (proved): `EventGameForm.nextWaypointAt_rank_lt`,
  `linSolve_one_ofFn_eq`, `GoalFamily.HasIntegral.congr`.
* `Trial/Power/TrajCount.lean`: the definitions, for review (`WorldModel.posStates`,
  `HumanModel.aimStep`, `HumanModel.trajStep`, `HumanModel.trajKernel`,
  `HumanModel.trajCount`, `powContribution`); proved: `HumanModel.trajCount_eq`,
  `HumanModel.aimStep_eq_seqCap`, `HumanModel.trajStep_rank_lt`, `powContribution_eq_zpow`.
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
