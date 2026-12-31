# Own-reference fixed points and parameter homotopies

This note gathers the work on the own-reference fixed point of the candidate rules: on the
five-state stock chain (the rule `Proposal.Obeys` with the own reference `r(s) = L(s)`), in the
constrained family `Par`, on the steerability switch example, and for the finite soft-max
candidates. It grew out of `notes/two-rates.md`, Section 11 (the candidate rules on the stock),
and out of the question how the own-reference fixed point moves with the parameters — a
QRE-style homotopy from strength `β = 0`, and in `γr`, `γh`, `ζ`, `η`. The two-rates proposal
itself, its axioms A, B and C, the account and the least-loss plans stay in `notes/two-rates.md`.

The Lean files are in `Trial/Power/OwnReference/` (the stock chain instance, the `Par` family
files, the steerability switch files and the candidate policy files). The notation is that of
the files; `stockOwnNext`, `stockOwnFixedPoint`, `stockOwnLeast`, `stockOwnGreatest` and the loss
constants `S`, `c` are defined in `StockOwn.lean` and `StockOwnConstants.lean`.

When there is no robot discounting (`γr = 0`) the equation is solved in closed form
(`Trial/Power/OwnReference/StockOwnNoDiscount.lean`): the two full-trajectory losses coincide
(`stockOwnLoss_zero_discount`), the own reference is `ℓ_hold` (`stockOwnRef_zero_discount`,
`stockUseAfter_zero`), so the map is constant in `x` and equal to `1/(1 + exp(−β ℓ_hold))`
(`stockOwnNext_zero_discount`, `stockLogistic`), the fixed point is unique
(`stockOwnFixedPoint_zero_discount_unique`) and explicit; compared with the soft-maximum value
`1/(1 + exp(−ℓ_hold))` it lies below for `β < 1` and above for `β > 1`
(`stockOwnFixedPoint_zero_discount_lt_soft`, `soft_lt_stockOwnFixedPoint_zero_discount`), the
two rules give the same hold probability at `β = 1`
(`stock_obeys_own_hold_eq_soft_zero_discount`), so neither rule dominates the other globally
(`own_soft_ordering_depends_on_beta`), and the fixed point tends to `1` as `β → ∞`
(`stockOwnNext_zero_discount_tendsto_one`). The own reference itself is strictly below the
soft-maximum reference for the same policy (`stock_refOwn_lt_softMax_zero_discount`).

**Regularity and order of the own-reference map** [Lean]. `StockOwnRegularity.lean`:
the two full losses and the mixed loss on `[0,1]` are positive, the own-reference loss is
(strictly) antitone in `x` and the own reference `r(x)` is (strictly) monotone on `[0,1]`; the
map `x ↦ stockOwnNext` is continuous in `x` at every point of `[0,1]`
(`continuousOn_stockOwnNext_unit`) and continuous in `β` (`continuous_stockOwnNext_beta`). The
difference of the two power scores is `β * min (max 0 (r − ℓ_use)) (ℓ_hold − ℓ_use)`
(`stockPowerScore_gap_eq_min`, a clamped shortfall), which yields the monotonicity of the map:
nondecreasing in `x` on `[0,1]` for `β ≥ 0` (`stockOwnNext_monotoneOn_unit`) and nondecreasing
in `β` (`stockOwnNext_monotone_beta`). In `StockOwnOrder.lean` the fixed points therefore
have a least and a greatest element (`exists_least_stockOwnFixedPoint`,
`exists_greatest_stockOwnFixedPoint`): the least, `stockOwnLeast`, is the limit of the map
iterated from `1/2` (`stockOwnIterHalf_tendsto`), the greatest, `stockOwnGreatest`, the limit
from `1` (`stockOwnIterOne_tendsto`); every fixed point lies between them
(`stockOwnLeast_le_of_fixedPoint`, `le_stockOwnGreatest_of_fixedPoint`), and the fixed point is
unique exactly when the two extreme ones coincide (`stockOwnFixedPoint_unique_iff`). Both
extreme fixed points are nondecreasing in the strength `β` (`stockOwnLeast_mono_beta`,
`stockOwnGreatest_mono_beta`), because the map is pointwise nondecreasing in `β`. Every orbit
started in `[1/2, 1]` converges to a fixed point between the least and the greatest
(`stockOwnIterFrom`, `exists_stockOwnIterFrom_tendsto`: nondecreasing when `x₀ ≤ f x₀`,
nonincreasing when `f x₀ ≤ x₀`).

**Continuity in the strength** [Lean]. `StockOwnContinuity.lean` (namespace
`…OwnFixedPoint.BetaContinuity`): the limit of fixed points is a fixed point
(`stockOwnFixedPoint_of_tendsto_of_tendsto`, from joint continuity of the map in `(β, x)`); the
least fixed point is left-continuous at every `β > 0` (`continuousWithinAt_stockOwnLeast_left`)
and the greatest right-continuous at every `β ≥ 0` (`continuousWithinAt_stockOwnGreatest_right`),
each without uniqueness assumptions; at a parameter with a unique fixed point both maps are
continuous on `[0, ∞)` (`continuousWithinAt_stockOwnLeast_of_unique`,
`continuousWithinAt_stockOwnGreatest_of_unique`), in particular at every parameter satisfying
the small-strength bound (`…_of_small_beta`).

**Comparative statics in the parameters** [Lean]. `StockOwnComparativeStatics.lean`
(namespace `…OwnFixedPoint.ComparativeStatics`): for `x ∈ [0,1]` and `β ≥ 0` the own-reference
map is pointwise nondecreasing in `γh` (`stockOwnNext_le_of_gammah_le`) and in `η`
(`stockOwnNext_le_of_eta_le`) and pointwise nonincreasing in `ζ` (`stockOwnNext_le_of_zeta_le`)
and in `γr` (`stockOwnNext_le_of_gammar_le`); the iteration comparison lemmas
(`stockOwnLeast_le_of_next_le`, `stockOwnGreatest_le_of_next_le`) lift each to both extremes:
`stockOwnLeast` and `stockOwnGreatest` are nondecreasing in `γh` and `η` and nonincreasing in
`ζ` and `γr` (all eight theorems are in the file).

**Local continuation** [Lean]. `StockOwnContinuation.lean` (namespace
`…OwnFixedPoint.Continuation`): the scalar implicit-function statement
`exists_local_continuous_branch_of_hasDerivAt` — if `F β₀ x₀ = 0`, both partial derivatives
exist near `(β₀, x₀)` and are continuous there, and `∂ₓF` at `(β₀, x₀)` is nonzero, then there
is a continuous local zero branch through `x₀`, locally unique. For `γr = 0`,
`∂ₓ stockOwnPhi = 1/(1 − x) + 1/x > 0`, so every interior fixed point lies on a locally unique
continuous branch in `β` (`exists_local_stockOwnFixedPoint_branch_zero_discount`), and the
explicit logistic branch is recovered.

**The `γr` endpoints and a sufficient threshold** [Lean]. `StockOwnGammaR.lean`
(namespace `…OwnFixedPoint.GammaRHomotopy`): at `γr = 0` both extremes equal
`stockLogistic (β * stockHoldAfter γh ζ 0 η)` (`stockOwnLeast_zero_discount`,
`stockOwnGreatest_zero_discount`); if `r(1) ≤ ℓu` both equal `1/2`
(`stockOwnLeast_eq_half_of_ref_one_le`, `stockOwnGreatest_eq_half_of_ref_one_le`). Since
`γr² 2^(−η/ζ) ≤ stockHoldLoss` (`sq_mul_two_rpow_neg_le_stockHoldLoss`), the explicit threshold
`γr ≥ max 1 (2 / 2^(−η/ζ))` makes `r(1) ≤ ℓu` (`stockOwnRef_one_le_useAfter_of_threshold`),
hence the fixed point is uniquely `1/2` for every real `β`
(`stockOwnFixedPoint_iff_half_of_threshold`) and both extremes are `1/2`
(`stockOwnExtremes_eq_half_of_threshold`); at `γh = 3, ζ = 1, η = 3` the threshold is `γr ≥ 16`
(`stockOwnFixedPoint_iff_half_of_sixteen_le`). A caveat proved in the same file: the closure
of the graph of a monotone function need not be connected
(`not_isConnected_closure_monotoneStepGraph`: at a jump the vertical segment is missing), so a
connected-branch statement must use the filled-in graph or the fixed-point set itself.

**Discontinuity of the least branch in `β`** [Lean]. `StockOwnSaddleNode.lean`
(namespace `…OwnFixedPoint.SaddleNode`): at `ζ = 1`, `γr = 17/10`,
`θ = −logb 2 (81/850)`, `γh = (9/100)^(−1/θ) − 1` and `β₀ = 2 log 2` all losses are rational
(`stockOwnLoss … x = 9 (325 − 289 x)/625`), and the middle-regime equation is the cubic
`4x(325 − 289x)² − 140625(1 − x) = 4·289² (x − 25/34)² (x − 225/289)`. So `25/34` and `225/289`
are fixed points at `β₀` (`saddle_fixed_double_root`, `saddle_fixed_high_root`) and the least
fixed point at `β₀` is `25/34` (`saddle_least_critical`); for every `β > β₀` there is no fixed
point at or below `3/4` (`saddle_not_fixed_of_beta_gt`) and the least fixed point is `> 3/4`
(`saddle_least_gt_three_quarters`); the jump exceeds `1/68` (`saddle_least_jump_bound`) and
the least branch is not continuous at `β₀` (`not_continuousAt_stockOwnLeast_saddle`).

**Jumps of the extreme branches** [Lean]. `StockOwnJumps.lean` (namespace
`…OwnFixedPoint.Jumps`): the right limit of `stockOwnLeast` at `b ≥ 0` and the left limit of
`stockOwnGreatest` at `b > 0` are fixed points at `b`
(`stockOwnFixedPoint_rightLim_stockOwnLeast`, `stockOwnFixedPoint_leftLim_stockOwnGreatest`);
the other sides do not jump (`leftLim_stockOwnLeast`, `rightLim_stockOwnGreatest`); a strict
jump (equivalently failure of one-sided continuity, or any discontinuity at `b > 0`) gives two
distinct fixed points at `b` (`exists_two_fixedPoints_of_stockOwnLeast_lt_rightLim`,
`exists_two_fixedPoints_of_not_continuousAt_stockOwnLeast`, …); the discontinuity sets are
countable (`countable_not_continuousWithinAt_stockOwnLeast`, … from Mathlib's
`MonotoneOn.countable_not_continuousWithinAt`); the explicit saddle-node yields two fixed
points (`saddle_two_fixedPoints_of_least_discontinuity`).

**Filled graph not inside the fixed-point set** [Lean]. `StockOwnFilledGraph.lean`
(namespace `…M9FilledGraph`): with one-sided limits defined by sSup/sInf, at the saddle node
`(β₀, 3/4)` belongs to the completed graph of `stockOwnLeast` (`saddle_completedGraph_membership`)
while `3/4` is not a fixed point at `β₀` (`saddle_not_fixed_three_quarters`); hence filling the
vertical jump does not stay in the fixed-point set (`saddle_completedGraph_not_subset_stockOwnS`).

**Crossing structure of `φ`** [Lean]. `StockOwnCrossing.lean` (namespace
`…CrossingAnalysis`): `stockOwnPhi x < 0 ↔ stockOwnNext x < x` and `> 0 ↔ x < stockOwnNext x`
(`stockOwnPhi_neg_iff_lt_stockOwnNext`, `stockOwnPhi_pos_iff_stockOwnNext_lt`); a continuous
function without zeros on an open interval has constant sign
(`sign_eq_neg_or_pos_of_continuousOn_of_ne_zero_on_Ioo`), so `stockOwnNext x − x` has constant
sign between consecutive fixed points (`stockOwnNext_sign_between_consecutive_fixedPoints`)
and alternates across the three fixed points of the explicit example
(`stockOwnNext_alternates_between_three_intermediate_fixedPoints`).

**Endpoints in `γh`, `ζ`, `η`** [Lean]. `StockOwnParameterEndpoints.lean` (namespace
`…ParameterEndpoints`): the exact gap `H − (1 + γr) = γr² 2^(−η/ζ) − (1 + γr)(1 − (1 + γh^ζ)^(−η/ζ))`
(`stockHoldLoss_sub_useTailLoss_eq`) gives the power bound
`(1 + γr)(η/ζ) γh^ζ ≤ γr² 2^(−η/ζ)` for `r(1) ≤ ℓu`
(`stockUseTailLoss_le_stockHoldLoss_of_power_bound`,
`stockOwnRef_one_le_useAfter_of_power_bound`), hence `1/2` is the only fixed point for every
real `β` under that bound (`stockOwnFixedPoint_iff_half_of_power_bound`), and both extremes
are `1/2` (`stockOwnExtremes_eq_half_of_power_bound`). Corollaries: `θ ≤ 1` with
`(1 + γr) θ γh^ζ ≤ γr²/2` (`stockOwnFixedPoint_iff_half_of_small_theta`); small `γh`, below
`stockOwnSmallGammaHThreshold ζ γr η = (γr² 2^(−η/ζ)/((1 + γr)(η/ζ)))^(1/ζ)`
(`stockOwnFixedPoint_iff_half_of_small_gammah`, `exists_small_gammah_unique_half`); large `ζ`
for `0 < γh ≤ 1` with `2(1 + γr) η ≤ γr² ζ` (`stockOwnFixedPoint_iff_half_of_large_zeta`);
small `η` (`stockOwnFixedPoint_iff_half_of_small_eta`, `exists_small_eta_unique_half`);
e.g. `γh = 1/4`, `ζ = 1`, `γr = 1`, `η = 1` has unique fixed point `1/2`
(`stockOwnFixedPoint_iff_half_of_quarter_example`). Limits: both extreme branches tend to
`1/2` as `γh → 0⁺` (`tendsto_stockOwnExtremes_small_gammah`), as `η → 0⁺`
(`tendsto_stockOwnExtremes_small_eta`), and as `ζ → ∞` for `0 < γh ≤ 1`
(`tendsto_stockOwnExtremes_large_zeta`).

**The connected fixed-point branch through `(0, 1/2)`** [Lean].
`StockOwnConnectedBranch.lean` (namespace `…M3ConnectedBranch`): for `0 < γh`, `0 < ζ`,
`0 < η/ζ`, `0 ≤ γr`, the connected component of `stockOwnS = {(β,x) : β ≥ 0, 1/2 ≤ x ≤ 1,
fixed point}` through `(0, 1/2)` has strength projection exactly `[0, ∞)`
(`fst_connectedComponentIn_stockOwnS`). Proof: if `r(1/2) > ℓu` then `stockOwnDelta < 0` on
`[1/2, 1)` (`delta_neg_of_mem_Ico`), and solving the logarithmic fixed-point equation for `β`
gives the explicit preconnected branch
`fixedPointBranch = {(log ((1−x)/x)/Δ(x), x) : x ∈ [1/2, 1)}` inside `stockOwnS` through
`(0, 1/2)` (`isPreconnected_fixedPointBranch`, `fixedPointBranch_subset_stockOwnS`,
`zero_half_mem_fixedPointBranch`), and `exists_stockOwnFixedPoint` places it above every
`β ≥ 0`; if `r(1/2) ≤ ℓu` the horizontal half-line `{(β, 1/2)}` lies in `stockOwnS`. So the
component through `(0, 1/2)` is a connected set of fixed points meeting every strength, even
where the least branch jumps (`ici_zero_subset_fst_connectedComponentIn_stockOwnS_saddle`).

**The completed graph and its closure** [Lean]. `StockOwnCompletedClosure.lean`
(namespace `…M4Closure`): `stockOwnS` is closed (`isClosed_stockOwnS`); for a monotone `L` the
one-sided endpoints `(x, L(x−))` and `(x, L(x+))` lie in the closure of the graph
(`leftLimitOn_mem_closure_graphOn`, `rightLimitOn_mem_closure_graphOn`), but the completed
graph can contain points outside it: `(1, 1/2)` is in the completed graph of a step function
and not in the closure of its graph (`monotoneStep_midpoint_not_mem_closure_graphOn`,
`completedGraph_monotoneStep_not_subset_closure_graphOn`), and at the saddle node `(β₀, 3/4)`
is in the completed graph of `stockOwnLeast` and not in the closure of the fixed-point set
(`saddle_completedGraph_not_subset_closure_stockOwnS`).

**The completed graph is connected** [Lean]. `StockOwnCompletedConnected.lean`
(namespace `…ConnectedCompletedGraph`): for a monotone `L : ℝ → ℝ` the completed graph
`completedGraphOn L univ` is preconnected (`isPreconnected_completedGraphOn_univ`) and
connected (`isConnected_completedGraphOn_univ`); for `L` monotone on `Ici 0` with `L 0 ≥ 0`,
`completedGraphOn L (Ici 0)` is connected (`isConnected_completedGraphOn_Ici_of_monotoneOn`).
With the counterexample of the previous paragraph (the completed graph need not lie in the
fixed-point set) this settles the general topological lemma.

**Limit points inside the completed graph** [Lean]. `StockOwnCompletedLimitPoints.lean`
(namespace `…CompletedLimitPoints`): every limit point of the graph of a monotone function lies
in its completed graph (`closure_graph_subset_completedGraphOn_univ`); at a strict jump, a
point strictly between the one-sided limits and different from the function value lies in the
completed graph and not in the closure of the graph
(`completedGraphOn_univ_not_mem_closure_graph_of_jump`). At the saddle-node slice,
`(β₀, y) ∈ closure (stockOwnS …)` exactly for `y ∈ {25/34, 225/289}`
(`saddle_mem_closure_stockOwnS_slice_iff`), so the points strictly between the two are not
even limits of fixed points (`saddle_interior_not_mem_closure_stockOwnS`); the slice of
`stockOwnS` at `β₀` is exactly `{25/34, 225/289}` (`saddle_stockOwnS_slice_iff`), and the
completed graph of the least branch is not contained in the closure of the fixed-point set
(`saddle_completedGraph_not_subset_closure_stockOwnS`).

**Candidate functional rules: explicit policies** [Lean]. `FunctionalRules.lean`
(namespace `SafeAgents.FunctionalRules`): the logistic and `strengthLogistic β Δ = 1/(1+e^{−βΔ})`
are continuous, strictly monotone in `Δ` and tend to `0`/`1` at `±∞`
(`continuous_strengthLogistic`, `strictMono_strengthLogistic_of_pos`,
`tendsto_strengthLogistic_atTop_of_pos`); at a two-action menu the power-only rule with any
reference covering both powers has `p s a = strengthLogistic β (ℓ_a − ℓ_b)`
(`obeys_power_apply_strengthLogistic`); with only a steerability restraint
(`steerStrengths`, `steerVersions`, `steerCharge`, `score_steerStrengths`) the switch example
gives `p .start true = 1/(1 + exp (b · charge))` (`switch_steer_rule`).
`SoftmaxHomotopy.lean` (namespace `SafeAgents.SoftmaxHomotopy`): for a finite menu the
Boltzmann policy is continuous in the whole score vector (`continuous_policy`), the odds are
`exp (s a − s b)` (`odds`), probabilities are ordered like the scores (`apply_lt_apply_iff`), at
zero strength each action has probability `1/|menu|` (`apply_zero`), and along a strength ray
the probability of a highest-valued action is monotone in `β`, strictly if some action has a
lower value (`apply_smul_monotone`, `apply_smul_strictMono`).

**The steerability own reference on the switch example** [Lean]. `SwitchSteerOwn.lean` (namespace
`SafeAgents.Constrained.SwitchOwn`): for the switch `switchData stop` with the own steerability
reference `steer = cap = fun π s => (switchData stop).unprevented κ ε π s` and strengths
`steerStrengths b`, the capability at the start is
`capability stop x = (1 − x) won (firstCan stop false) + x won (firstCan stop true)` and the
measure is `measure stop κ ε x = (max ε (capability stop x))⁻¹^κ − 1`
(`unprevented_start`, `unprevented_start_policy`, `after_unprevented_start`). With
`changeStop c x _ = c && x` the capability is `x`, the shortfall is
`scalarShortfall κ ε x = max 0 (ε⁻¹^κ − 1 − measure changeStop κ ε x)`, and any behaviour
following the rule obeys the scalar fixed point equation `x = logistic (b · scalarShortfall κ ε x)`
(`scalarNext`, `ScalarFixedPoint`, `obeys_changeStop_start`, `obeys_own_start`,
`obeys_own_start_exp`). For this equation: existence for every real `b` (`exists_scalarFixedPoint`,
by the intermediate value theorem); at `b = 0` the unique fixed point is `1/2`
(`scalarFixedPoint_zero_iff`); for `b ≥ 0` the map is monotone on `[0,1]` and in `b`, giving
least and greatest fixed points (`least`, `greatest`, `exists_least_scalarFixedPoint`,
`exists_greatest_scalarFixedPoint`, `least_mono_strength`, `greatest_mono_strength`), every
fixed point is `≥ 1/2` (`half_le_of_scalarFixedPoint`), the relation has closed graph
(`scalarFixedPoint_of_tendsto_of_tendsto`), and the logarithmic form is
`b · scalarShortfall κ ε x = log (x/(1 − x))` (`scalarFixedPoint_iff_log`).
`SwitchOwnTopological.lean` (namespace `SafeAgents.SwitchOwnTopological`): an abstract version
for the equation `x = logistic (b · delta A₀ A₁ M x)` with `charge A M = max 0 (A − M)` and a
continuous `M` on `[0,1]`: if `delta` is antitone on `[1/2, 1]` and nonpositive on `[0,1]`, the
connected component of the fixed-point set through `(0, 1/2)` has strength projection exactly
`[0, ∞)` (`fst_connectedComponentIn_graph`), with an explicit nonconstant example
(`fst_connectedComponentIn_graph_example`). Instantiating the abstract theorem with
`A₀ = fullDeficit κ ε`, `A₁ = 0`, `M x = measure changeStop κ ε x` (so that `delta =
−scalarShortfall`, `SwitchSteerBranch.lean`: `delta_changeStop_eq`, `next_changeStop_eq`,
`fixedPoint_changeStop_iff`) gives the connected-component theorem for the steerability
own-reference equation itself: `switch_steer_fst_connectedComponentIn_graph` — the connected
component of the bounded fixed-point set of the scalar steerability equation through
`(0, 1/2)` has strength projection exactly `[0, ∞)`.

**Steerability, continued** [Lean]. `SwitchOwnMirror.lean` (namespaces `…SwitchOwnTopological`
and `…Constrained.SwitchOwn`): the mirror statement — if `delta ≥ 0` on `[0,1]` and antitone on
`[0, 1/2]`, the connected component of the lower fixed-point graph through `(0, 1/2)` projects
onto `[0, ∞)` (`fst_connectedComponentIn_lowerGraph`, transported by `(b,x) ↦ (b, 1−x)` from the
upper theorem; `le_half_of_fixedPoint`), with an example `delta = 1 − x` and the concrete
`reverseChangeStop` case (`reverseChangeStop_fst_connectedComponentIn_lowerGraph`).
`SwitchSteerOwnLimits.lean`: as `b → ∞` the scalar policy tends to `1` where the shortfall is
positive and to `1/2` where it vanishes (`tendsto_scalarNext_atTop_of_pos`,
`tendsto_scalarNext_atTop_of_eq_zero`); the least and greatest fixed points have explicit
limits (`tendsto_leastTotal_atTop_of_half_pos`, `tendsto_greatestTotal_atTop_of_half_pos`,
`tendsto_leastTotal_atTop_of_one_eq_zero`, `tendsto_leastTotal_atTop_of_kappa_pos`,
`tendsto_greatestTotal_atTop_of_kappa_pos`, `tendsto_leastTotal_atTop_zero_kappa`); the
shortfall is strictly monotone in `x` for `κ > 0` (`scalarShortfall_strictMonoOn`);
comparative statics: the extreme fixed points are antitone in the floor `ε`
(`least_antitone_floor`, `greatest_antitone_floor`) and monotone in `κ` (`least_mono_kappa`,
`greatest_mono_kappa`); and one-sided continuity in `b` (`continuousWithinAt_leastTotal_left`,
`continuousWithinAt_greatestTotal_right`). `SwitchOwnDynamics.lean` (namespace
`SafeAgents.SwitchOwnDynamics`): the iterates from `1/2` and from `1` converge to the least and
greatest fixed points (`iterHalf_tendsto`, `iterOne_tendsto`, `leastFixed_fixedPoint`,
`greatestFixed_fixedPoint`); every fixed point dominates the iterates from `1/2` and is
dominated by those from `1`; every orbit from `[1/2, 1]` converges to a fixed point between
them (`iterFrom_tendsto_of_le`, `iterFrom_tendsto_of_ge`).

**The constrained family `Par`: Boltzmann form and weight** [Lean]. `ParHomotopy.lean`
(namespace `SafeAgents.Constrained.ParHomotopy`): the family rule is the Boltzmann law of the
net scores (`law_eq_boltz`), with `law_eq_one_div`, odds `exp (net a − net b)` (`law_odds`),
and the assistance weight `P.weight` is nondecreasing in the reference for positive band and
strictly increasing on `[crit, crit + band]` (`weight_monotone`, `weight_strictMonoOn`).

**The constrained family `Par`: monotonicity in the reference and two-round limits** [Lean].
`ParMonotonicity.lean` (namespace `SafeAgents.Constrained.ParMonotonicity`): on a finite nodup
menu with equal continuation powers the shortfall and power terms cancel in a net-score
difference (`net_sub_of_after_eq`), the odds are nondecreasing in `r` when the numerator action
has at least as much assistance (`law_odds_monotone_of_after_eq`), so a maximal-assistance
action has nondecreasing probability in `r` (`law_monotone_of_after_eq_of_assist_max`), strictly
increasing on `[crit, crit + band]` if some action has strictly less assistance
(`law_strictMonoOn_of_after_eq_of_assist_max`); a two-action probability is a sigmoid of its net
difference (`law_pair_sigmoid`). Monotonicity in `r` is false in general: the checked
`counterPar` (`counterPar_ok`) with `counterChoice` has net advantage `49/50` at `r = 2` and
`97/100` at `r = 3` (`counter_net_sub_two`, `counter_net_sub_three`), so
`counter_law_decreases`, `counter_law_not_monotone`. `RoundChoiceLimits.lean` (namespace
`SafeAgents.TwoRates.RoundChoiceLimits`): for the two-round stock choice with `P.Ok`, the use
probability is `1/(1 + exp (net hold − net use))` (`roundChoice_law_use_eq_one_div`); for
`r ≤ crit` and `r` at most both powers it equals the pure-long-term-power law
`exp(β_P ℓ_U)/(exp(β_P ℓ_H) + exp(β_P ℓ_U))` (`roundChoice_law_use_of_low`), which is its limit
as `r → −∞` (`roundChoice_law_use_tendsto_atBot`); as `r → +∞` it tends to the pure-assistance
Boltzmann probability `exp(β_A q_U)/(exp(β_A q_H) + exp(β_A q_U))`
(`roundChoice_law_use_tendsto_atTop`, via `roundChoice_net_sub`).

**The constrained family `Par`: continuity and infinite-strength limits** [Lean].
`ParContinuity.lean` (namespace `…ParHomotopy`, with `Par.withStrengths`, `Par.withCrit`,
`Par.withBand`, `Par.withFloor`, `Par.withPenaltyCoeff`): the law is continuous in `(β_A, β_P)`
(`continuous_law_betaA_betaP`, `continuous_law_strengths`), in `crit` (`continuous_law_crit`),
in the floor where positive (`continuousOn_law_floor`), in `band` (`continuousOn_law_band`), in
`(β_L, scale)` (`continuous_law_ref_penaltyCoeff`), and in `r` at every point where the penalty
denominator stays positive (`continuousAt_law_ref`, `continuous_law_ref_of_floor_pos`; the
general continuity lemma is `continuous_law_of_continuous_net`). `ParLimits.lean`: the Boltzmann
law of an affine family in a parameter tends to the limit law on the maximisers
(`tendsto_boltz_affine_atTop`, `tendsto_boltz_affine_atTop_of_strict`); for `Par` with
`P.Ok`: `β_A → ∞` gives the pure-assistance Boltzmann law on the maximal-`q` actions
(`tendsto_law_betaA_atTop`), `β_P → ∞` the pure-power law on the maximal-`ℓ` actions
(`tendsto_law_betaP_atTop`), `r → +∞` the same (`tendsto_law_atTop`) and `r → −∞` the
pure-power law (`tendsto_law_atBot`); the soft maximum tends to the hard maximum as `β → ∞`
(`tendsto_softMax_atTop`), with the uniform-tie law when the maximisers share the remaining
data (`tendsto_law_betaP_atTop_tie_uniform`, `boltz_const_eq_inv_length`).

**The constrained family `Par` with the own reference** [Lean]. `ParOwnBranch.lean` (namespace
`SafeAgents.Constrained.ParOwnBranch`): the own-reference relation of a `ChoicePoint`
(`own P c r : c.present (P.law c r) = r`, `ReferenceVersions`) is solved in closed form on two
explicit non-vacuous examples with strengths `(β_A, β_P)`. On `highPoint` (equal continuations,
assistance `1` vs `0`, `present p = 1 + p true/2`) every own solution has weight 1 and
`high_own_iff : own P highPoint r ↔ r = 1 + sigmoid β_A/2`; on `lowPoint` (continuations `1` vs
`0`, `present p = −1 + p true/2`) every solution has weight 0 and zero shortfall and
`low_own_iff : own P lowPoint r ↔ r = −1 + sigmoid β_P/2`. In both cases the own solution exists,
is unique, is the least and the greatest own solution, is strictly monotone and continuous in
the varying strength, equals `5/4` (resp. `−3/4`) at strength `0`, and its graph is connected
and projects onto all real values of the strength (`isConnected_highGraph`, `fst_highGraph`, and
the low analogues).

**General `stop` predicate** [Lean]. `SwitchGeneral.lean` (namespace `…Constrained.SwitchOwn`):
for an arbitrary `stop : Bool → Bool → Bool → Bool`, the capability at the start is affine in `x`,
so it is `x`, `1 − x` or constant (`general_capability_eq_of_increasing`,
`general_capability_eq_of_decreasing`, `general_capability_eq_of_firstCan_eq`); the continuation
values are `gap κ ε (firstCan stop a)` (`general_charge_gap`) and every behaviour obeying the
own-steerability versions satisfies the scalar equation `GeneralFixedPoint stop b κ ε x`
(`obeys_general_start`); the exponent gap is antitone on `[0,1]` (`general_delta_antitoneOn`),
nonpositive in the increasing case and nonnegative in the decreasing one
(`general_delta_nonpos_of_increasing`, `general_delta_nonneg_of_decreasing`), and zero in the
constant case. There is a fixed point for every real `b` (`exists_generalFixedPoint`), unique at
`b = 0` (`generalFixedPoint_zero_iff`); for `b ≥ 0` the map is monotone on the unit interval, so
there are least and greatest fixed points with extremality and comparative statics in `b`
(increasing in the nonpositive-gap regime, decreasing in the nonnegative-gap regime:
`generalNext_strength_mono_of_nonpos`, `generalNext_strength_anti_of_nonneg`); the connected
component through `(0, 1/2)` projects onto `[0, ∞)` in both non-constant regimes and in general
(`general_connectedBranch`), with two concrete non-pure stop tables (`generalEitherStop`,
`generalTransferStop`). `SwitchGeneralStop.lean` gives an independent formulation of the same
general-stop equation (`delta_stop_eq`, `obeys_stop_start`, `exists_stopFixedPoint`,
`stopLeast`, `stopGreatest`).

**Audit of the "one is enough" aggregation** [Lean]. `SwitchAnyAudit.lean` (namespace
`…Constrained.SwitchOwn.AnyAudit`): at `.held c` the `unpreventedAny` capability is the maximum
of the two individual held capabilities (`anyPrevents_held`), but the maximum over overseers is
taken at each state, so at `.start` it is the maximum of the two expected individual
capabilities (`canPrevent_start_first`, `canPrevent_start_second`, `anyPrevents_start`), not the
expectation of the held-state maximum. On the transfer table `generalTransferStop` with the
policy `auditPolicy x` (`auditPolicy_isPolicy`, start probability `x` of `true`), the first
overseer's start capability is `1 − x` and the second's is `x` (`transfer_first_start`,
`transfer_second_start`), so the actual `unpreventedAny` start capability is `max x (1 − x)`
(`transfer_any_start`), which is not affine, whereas the expectation of the held capability is
constantly `1` (`transfer_expected_held_any`); at `x = 1/2`, `κ = 1`, `ε = 1/2` the own
reference `unpreventedAny` at `.start` is `1` (`transfer_unpreventedAny_start_half`) and the
deficit computed from the expected held capability is `0` (`transfer_expected_held_deficit_half`,
`transfer_unpreventedAny_start_ne_expected_held_deficit`). So `unpreventedAny` is not covered by
the affine template of `SwitchGeneral`; its scalar equation needs the max-of-two-affines start
capability.

**The scalar equation for the four aggregations** [Lean]. `SwitchAggregations.lean`
(namespace `…Constrained.SwitchOwn.Aggregations`): for any reference `R` used both as the
steerability measure and as its cap, a behaviour obeying the rule satisfies the scalar
fixed-point equation at `.start` with the start value of `R` and the two continuation values after
the robot's actions (`obeys_steerVersions_start`, `obeys_steerVersions_start_exp`,
`obeys_reference_fixedPoint`). The four aggregations get explicit start capabilities and
scalar measures: `affineCapability`, `secondCapability`, `anyCapability`, `togetherCapability`,
`scalarMeasure`, the reference families `firstReference`, `secondReference`, `anyReference`,
`togetherReference`, their versions `firstVersions`, `secondVersions`, `anyVersions`,
`togetherVersions` (`referenceVersions`), and their start measures
(`firstCanPrevent_start_policy`, `secondCanPrevent_start_policy`, `anyPrevents_start_policy`,
`togetherCanPrevent_start_policy`, `firstReference_start_policy`, …) and continuations
(`after_firstReference_start`, …); also the general start formulas `canPrevent_start_by`,
`firstCanPrevent_start`, `secondCanPrevent_start`, `groupPrevents_start`,
`togetherCanPrevent_start`. The first overseer's own reference satisfies the unrestricted
`GeneralFixedPoint stop b κ ε x` (`obeys_first_start`), and the "one is enough" reference
satisfies `AnyFixedPoint stop b κ ε x` (`obeys_any_start`). Relabelling the switch table as
`secondStop` (only the second overseer may stop) or `togetherStop` (only both together), the
second and joint equations `SecondFixedPoint` and `TogetherFixedPoint` are exactly
`GeneralFixedPoint` of the relabelled table (`secondFixedPoint_iff_general`,
`togetherFixedPoint_iff_general`), so they inherit existence for every strength
(`exists_secondFixedPoint`, `exists_togetherFixedPoint`), the unique fixed point `1/2` at zero
strength (`secondFixedPoint_zero_iff`, `togetherFixedPoint_zero_iff`) and the connected branch
(`second_connectedBranch`, `together_connectedBranch`). For "one is enough" the start capability
is not affine; here only existence is proved, by continuity (`continuous_anyCapability`,
`continuous_anyMeasure`, `exists_anyFixedPoint`).

**Completed graphs and parameter homotopy engine** [Lean]. `ParameterHomotopyEngine.lean`
(namespace `…OwnFixedPoint.ParameterHomotopyEngine`): for a monotone `L : ℝ → ℝ` the completed
graph on `univ` is closed (`isClosed_completedGraphOn_univ`), contains the ordinary graph
(`self_mem_completedGraphOn_univ`), projects onto `univ` (`fst_completedGraphOn_univ`), and is
the connected component through any ordinary point (`connectedComponentIn_completedGraphOn_univ`,
`fst_connectedComponentIn_completedGraphOn_univ`); on `Ici 0` with `0 ≤ L 0` the relative
completed graph contains the ordinary graph (`self_mem_completedGraphOn_Ici`) and its component
projects exactly onto `Ici 0` (`fst_completedGraphOn_Ici`,
`fst_connectedComponentIn_completedGraphOn_Ici`); the hypothesis `0 ≤ L 0` cannot be dropped
(constant `−1`: `zero_not_mem_fst_completedGraphOn_Ici_constant_neg`).

**Strength graphs of candidate policies** [Lean]. `CandidatePolicyHomotopy.lean` (namespace
`SafeAgents.CandidatePolicyHomotopy`): `strengthGraph π s` is the image of the strength set `s`
under `β ↦ (β, π β)`; a continuous selection gives a preconnected, connected, path-connected
graph over a preconnected, connected, path-connected parameter set (`isPreconnected_strengthGraph`,
`isConnected_strengthGraph`, `isPathConnected_strengthGraph`), with
`fst_strengthGraph : Prod.fst '' strengthGraph π s = s`; over a preconnected set the graph is
the connected component through any point (`connectedComponentIn_strengthGraph`,
`fst_connectedComponentIn_strengthGraph`). For the finite Boltzmann policy
`softmaxPolicy l q β = a ↦ boltz l (β q) a`: continuous in `β` (`continuous_softmaxPolicy`),
uniform on the menu at `β = 0` (`softmaxPolicy_zero`), point mass at a strict maximizer as
`β → ∞` (`tendsto_softmaxPolicy_atTop_of_strict`), and over `Ici 0` the graph is connected and
path-connected (`isConnected_softmaxStrengthGraph_Ici`,
`isPathConnected_softmaxStrengthGraph_Ici`) and the component through `(0, softmaxPolicy l q 0)`
projects onto `Ici 0` (`fst_connectedComponentIn_softmaxStrengthGraph_Ici`).

**`Par` own reference in a scaled strength parameter and in the threshold** [Lean].
`ParScaledOwnBranch.lean` (namespace `…Constrained.ParOwnBranch`): scaling both strengths of
`strengthPar` by a common `t` (`branchScaledPar baseA baseP t = strengthPar.withStrengths
(t baseA) (t baseP)`), the own equation at `highPoint` resp. `lowPoint` stays explicit
(`high_branchScaled_own_iff`, `low_branchScaled_own_iff`: `r = highRef (t baseA)`, resp.
`r = lowRef (t baseP)`); the scaled graphs `highBranchScaledGraph`, `lowBranchScaledGraph` over
`t ≥ 0` are continuous curves (`highBranchScaledGraph_eq`, `lowBranchScaledGraph_eq`),
connected (`isConnected_highBranchScaledGraph`, `isConnected_lowBranchScaledGraph`), their
components through `(0, highRef 0)` resp. `(0, lowRef 0)` are the whole graph and project onto
`Ici 0` (`fst_connectedComponentIn_highBranchScaledGraph`,
`fst_connectedComponentIn_lowBranchScaledGraph`); for positive base strength the scaled reference
is strictly increasing (`strictMono_highBranchScaledRef`, `strictMono_lowBranchScaledRef`), with
limits `5/4` resp. `−3/4` as `t → 0⁺` (`tendsto_highBranchScaledRef_zero`,
`tendsto_lowBranchScaledRef_zero`) and `3/2` resp. `−1/2` as `t → ∞`
(`tendsto_highBranchScaledRef_atTop`, `tendsto_lowBranchScaledRef_atTop`), and the selected
probability of `true` is the scaled sigmoid `Real.sigmoid (t baseA)` resp.
`Real.sigmoid (t baseP)` (`highBranchScaled_law_true_eq`, `lowBranchScaled_law_true_eq`),
tending to `1/2` at `0` and `1` at `∞`. `ParThresholdOwnBranch.lean` (same namespace): for any
`P` with `P.Ok` and `P.crit ≥ 0`, at `lowPoint` every own reference is `lowRef P.betaP`
independently of the threshold, band, floor, penalty coefficients and `β_A`
(`low_own_iff_of_nonneg_crit`, also least and greatest: `low_ownLeast_iff_of_nonneg_crit`,
`low_ownGreatest_iff_of_nonneg_crit`); hence for any family of `P` with valid parameters and
nonnegative threshold the whole own-reference graph over a parameter set `s` is the graph of
the continuous branch `t ↦ lowRef ((F t).betaP)` (`lowGraphOn_eq`, connected if `s` is connected
and `β_P` continuous: `isConnected_lowGraphOn`), in particular over the threshold ray `crit ≥ 0`
and the band ray `band > 0` (`isConnected_lowCritGraph`, `fst_lowCritGraph`,
`isConnected_lowBandGraph`, `fst_lowBandGraph`).

**Abstract unique-fixed-point selection** [Lean]. `AbstractFixedPointSelection.lean` (namespace
`SafeAgents.AbstractParameterHomotopy`): for a jointly continuous `F : X → Y → Y` into a compact
Hausdorff space `Y`, if every fibre has exactly one fixed point, the unique fixed-point selection
is continuous (`continuous_uniqueFixedPointSelection`), the fixed-point graph `fixedPointGraph F`
is closed (`isClosed_fixedPointGraph`) and equals the graph of the selection
(`fixedPointGraph_eq_graphOn_uniqueFixedPointSelection`), projects onto `X` (`fst_fixedPointGraph`),
is connected / path-connected when `X` is (`isConnected_fixedPointGraph`,
`isPathConnected_fixedPointGraph`), the component through any point is the whole graph
(`connectedComponentIn_fixedPointGraph`, `pathComponentIn_fixedPointGraph`), with a relative
form over a subtype parameter domain (`exists_continuous_fixedPointSelectionOn`). Without fibre-wise
uniqueness the conclusion fails: the jointly continuous `jumpMap` on `[0, 1]` has unique fixed point
`0` for `x < 0`, unique `1` for `x > 0`, and every point fixed at `x = 0`; its fixed-point graph is
closed and projects onto `ℝ`, but no continuous fixed-point selection exists
(`isClosed_fixedPointGraph_jumpMap`, `fst_fixedPointGraph_jumpMap`,
`not_unique_fixedPoint_jumpMap_zero`, `not_exists_continuous_jumpMap_selection`).

**General `Par` parameter homotopies and a least-branch jump** [Lean]. `ParGeneralOwnHomotopy.lean`
(namespace `…Constrained.ParGeneralOwnHomotopy`): scaling both varying strengths by a common `t`
(`parScale P t = P.withStrengths (t β_A) (t β_P)`), own-reference existence and compactness need
only `P.beta > 0` and `P.floor > 0`: every nonnegative scale has an own reference
(`parScale_own_exists`), every fibre is compact (`isCompact_parScale_own`), the complete
nonnegative-scale graph `parOwnGraph P c` is closed (`isClosed_parOwnGraph`) and projects onto
`Ici 0` (`fst_parOwnGraph`), and least and greatest own references exist at every scale
(`ownLeast_exists_of_beta_floor_pos`, `ownGreatest_exists_of_beta_floor_pos`). Connectedness can
fail: for the explicit `jumpPar` (`β_P = 1/8`) and `jumpPoint` (`present p = 8 p true − 12`,
continuations `0` and `−8`), the point `(0, −8)` is an isolated point of the complete graph
(`jumpGraph_isolation`): every own reference at `t ≥ 0` lies in `[−8, −4]` (`jump_own_bounds`), so
the component of `(0, −8)` projects only to `{0}`.

**Strength and reference homotopies of the two-round soft rule** [Lean].
`RoundChoiceStrengthHomotopy.lean` (namespace `SafeAgents.CandidatePolicyHomotopy.RoundChoiceHomotopy`,
with `Par.withStrengthScale` scaling `β_A`, `β_L`, `β_P` together): scaling the three score strengths
scales every net score by `t` (`Par.withStrengthScale_net`) and the scaled law is the Boltzmann law
at strength `t` of the unscaled scores (`Par.withStrengthScale_law_eq_boltz`); the scaled
`roundSoftPolicy` reduces exactly to the finite Boltzmann policy with the unscaled net scores
(`roundSoftScalePolicy_eq_softmaxPolicy`), is continuous in `t` (`continuous_roundSoftScalePolicy`),
uniform on the menu at `t = 0` (`roundSoftScalePolicy_zero`), tends to the point mass at a strict
net-score maximiser as `t → ∞` (`tendsto_roundSoftScalePolicy_atTop_of_strict`), has connected and
path-connected graph over `Ici 0` and `Icc 0 1` (`isConnected_roundSoftScaleGraph_Ici`,
`isPathConnected_roundSoftScaleGraph_Icc`), and the component through the uniform policy at `0`
projects onto `Ici 0` and onto `Icc 0 1` and contains the original policy at `1`
(`fst_connectedComponentIn_roundSoftScaleGraph_Ici`,
`mem_connectedComponentIn_roundSoftScaleGraph_Icc_one`); a net-score maximiser's probability is
monotone, strictly monotone if not tied (`roundSoftScalePolicy_monotone_of_max`,
`roundSoftScalePolicy_strictMono_of_max`). For equal assistance in `roundChoice` the better
continuation has strictly larger net score (`roundChoice_net_hold_gt_use`,
`roundChoice_net_use_gt_hold`, `roundChoice_strictMax_hold`, `roundChoice_strictMax_use`); hence in
the ban regime (`1 < a + g a^(θ+1)`) the whole policy tends to the point mass on `hold` and the
`hold` probability is strictly increasing in `t` from `1/2` to `1`
(`tendsto_roundSoftScalePolicy_roundChoice_ban`,
`roundSoftScalePolicy_roundChoice_ban_hold_strictMono`), and at the geometric no-ban candidate
(`a + g a^(θ+1) < 1`) the policy tends to the point mass on `use` with the `use` probability strictly
increasing (`tendsto_roundSoftScalePolicy_roundChoice_noBan`,
`roundSoftScalePolicy_roundChoice_noBan_use_strictMono`). The reference is a second homotopy
parameter: `r ↦ P.law c r` is continuous when `floor > 0` (`continuous_roundRefPolicy`), its graph
over any preconnected reference set is connected and its component projects onto the set
(`connectedComponentIn_roundRefGraph`, `fst_connectedComponentIn_roundRefGraph`), the joint
reference-strength map `(r, t) ↦ (P.withStrengthScale t).law c r` is jointly continuous
(`continuous_roundJointLaw`) and its graph over a connected set of pairs is connected and projects
onto the set (`isConnected_roundJointGraph`, `connectedComponentIn_roundJointGraph`,
`isConnected_roundJointGraph_Icc_prod`).

**Strength homotopy of the two-round soft rule at fixed penalty** [Lean].
`RoundSoftStrengthHomotopy.lean` (namespace `SafeAgents.TwoRates.RoundSoftStrengthHomotopy`):
scaling only `β_A` and `β_P` by a common `t` (`roundSoftScalePar`), the net score at the fixed
soft-maximum reference is `t * roundSoftSlope + roundSoftResidual` (`roundSoftScalePar_net`), so
the scaled policy is a Boltzmann law of affine scores (`roundSoftStrengthPolicy_eq_boltz`),
continuous in `t` for `P.beta > 0` and `P.floor > 0` (`continuous_roundSoftStrengthPolicy`), equal
at `t = 0` to the residual Boltzmann law (`roundSoftStrengthPolicy_zero`) with zero-right limit,
tending as `t → ∞` to the Boltzmann law on the slope maximisers with the residual breaking ties
(`tendsto_roundSoftStrengthPolicy_atTop`; a strict maximiser gets probability `1`:
`tendsto_roundSoftStrengthPolicy_atTop_of_strict`), with connected and path-connected strength graph
over `Ici 0` and component through `(0, ·)` projecting onto `Ici 0`
(`isConnected_roundSoftStrengthGraph`, `fst_connectedComponentIn_roundSoftStrengthGraph_Ici`); for
`roundChoice` the slopes and residuals are explicit (`roundSoftSlope_roundChoice_hold`,
`roundSoftResidual_roundChoice_use`, …), the policy path is continuous, the component projects onto
`Ici 0`, the zero-scale use probability is the explicit residual Boltzmann probability, and if
`use` has larger slope its probability tends to `1`
(`tendsto_roundChoiceStrengthPolicy_use_atTop_of_hold_lt`).

**Multiplicity of middle-regime fixed points on the stock** [Lean]. `StockOwnMultiplicity.lean`
(namespace `…OwnFixedPoint.Multiplicity`): at strength `2 log 2`, in the middle regime
(`ℓ_hold < stockOwnLoss x < stockUseTailLoss`), `stockOwnPhi` is the logarithm of the explicit
rational expression `x (stockOwnLoss / stockUseTailLoss)^2 / (1 − x)`
(`stockOwnPhi_two_log_eq_log`), so its sign is the sign of the cubic
`stockMiddleCubic = x (stockOwnLoss)^2 − (1 − x)(stockUseTailLoss)^2`
(`stockOwnPhi_two_log_sign_iff`), and a middle fixed point is exactly a root of that cubic
(`stockOwnFixedPoint_two_log_iff_middleCubic`); the cubic expands with leading coefficient
`(stockHoldLoss − stockUseLoss)^2` (`stockMiddleCubic_eq_expanded`), nonzero when `γh > 0`,
`η/ζ > 0`, `γr > 0` (`stockHoldLoss_lt_stockUseLoss`), giving a monic cubic
(`stockMiddleCubic_monic_eq_zero`, `stockMiddleFixedPoint_monic_eq_zero`), so among any four
middle-regime fixed points at `2 log 2` at least two are equal
(`eq_or_eq_or_eq_of_stockMiddleFixedPoint`).

**Small-strength parameter homotopies of the stock own reference** [Lean].
`StockOwnGammaRSmallStrength.lean` (namespace `…OwnFixedPoint.GammaRSlice`): with
`S = stockLossS γh ζ η = (1 + γh^ζ)^(−η/ζ)` and `c = stockLossC ζ η = 2^(−η/ζ)`, the losses are
`stockHoldLoss = S(1 + γr) + c γr²` and `stockUseLoss = S + γr + γr²`
(`stockHoldLoss_eq_formula`, `stockUseLoss_eq_formula`), so
`stockUseLoss − stockHoldLoss = γr(1 − S) + γr²(1 − c)` (`stockUseLoss_sub_stockHoldLoss_eq`);
uniformly over `γr ≥ 0` the gap satisfies
`stockUseLoss − stockHoldLoss ≤ ((2 − S − c) / min S c) stockHoldLoss`
(`stockUseLoss_sub_stockHoldLoss_le_planned`), and also the sharper bound with
`max ((1 − S)/S) ((1 − c)/c)` (`stockUseLoss_sub_stockHoldLoss_le_sharp`, `sharp_le_planned`).
`StockOwnParameterInfrastructure.lean` (namespace `…OwnFixedPoint.ParameterHomotopy`): on `γr ≥ 0`
the stock map lifts to a self-map of the compact fibre `[1/2, 1]` (`gammaRMap`), jointly
continuous (`continuous_gammaRMap`); the raw slice `stockOwnSγr` is the image of its abstract
fixed-point graph (`image_fixedPointGraph_gammaRMap`) and projects onto `Ici 0` unconditionally
(`fst_stockOwnSγr`); fibre-wise uniqueness gives a continuous selection
(`exists_continuous_stockOwnFixedPointSelection_gammaR_of_unique`), a connected slice
(`isConnected_stockOwnSγr_of_unique`), and the component through any fixed point at `γr = 0`
projecting onto `Ici 0` (`fst_connectedComponentIn_stockOwnSγr_of_unique`).
`StockOwnSmallStrengthHomotopy.lean` combines the two: if
`β (2 − S − c) ≤ 4 log 2 · min S c`, every `γr ≥ 0` has exactly one fixed point
(`stockOwnFixedPoint_existsUnique_of_gammaR_small_beta`, `gammaRMap_existsUnique_of_small_beta`),
and the component of the `γr` slice through `(0, stockLogistic (β · stockHoldAfter γh ζ 0 η))`
projects onto `Ici 0` (`fst_connectedComponentIn_stockOwnSγr_of_small_beta`).
`StockOwnGammahSlice.lean` (namespace `…OwnFixedPoint.GammahSlice`): for `γr > 0` and small
`β (1 + (1 − c) γr) ≤ 4 log 2 · c γr`, every `γh > 0` has a unique fixed point
(`existsUnique_stockOwnFixedPoint_of_gammah_small_beta`), the lifted map on
`(0, ∞) × [1/2, 1]` has a continuous selection (`exists_continuous_gammah_fixedPointSelection`),
the slice `stockOwnSγh` is connected, projects onto `(0, ∞)`, and every component is the whole
slice (`isConnected_stockOwnSγh`, `fst_stockOwnSγh`, `connectedComponentIn_stockOwnSγh`,
`fst_connectedComponentIn_stockOwnSγh`). `StockOwnEtaZetaSmallStrength.lean` (namespace
`…OwnFixedPoint.ParameterHomotopy`): the loss-gap ratio is monotone in the two powers
(`stockLossRatio_le_of_powers_le`), so on `0 < η ≤ η₂` it is bounded by its value at `η₂` and on
`ζ ≥ ζ₁ > 0` by its value at `ζ₁` (`stockLossRatio_le_right_of_eta_le`,
`stockLossRatio_le_left_of_zeta_le`), giving uniform existence and uniqueness of the fixed point
with the smallness threshold evaluated at that one endpoint
(`existsUnique_stockOwnFixedPoint_of_eta_le`, `existsUnique_stockOwnFixedPoint_of_zeta_le`).
`GeneralContinuation.lean` (namespace `…OwnFixedPoint.GeneralContinuation`): derivatives of
`stockOwnLoss`, `stockOwnRef`, `stockOwnDelta` and `stockOwnPhi` in `x` and `β`, in the three
regimes separated by `stockUseAfter`, `stockOwnRef` and `stockHoldAfter`
(`hasDerivAt_stockOwnPhi_x_of_ref_lt_use`, `…_of_between`, `…_of_hold_lt_ref`,
`hasDerivAt_stockOwnPhi_beta`), for local continuation.

**The η slice and general-strength compactness** [Lean]. `StockOwnEtaSlice.lean` (namespace
`…OwnFixedPoint.EtaSlice`): the own-reference map is jointly continuous in `(η, y)` on `η > 0`
and `y ∈ [1/2, 1]` (`continuous_stockOwnNext_eta_ioi`, `continuous_etaOwnNext`); its fixed points
are the scalar ones (`etaOwnNext_eq_self_iff`, `etaOwnNextOn_eq_self_iff`); under the
small-strength threshold at `η₂`, every `0 < η ≤ η₂` has a unique fixed point
(`existsUnique_etaOwnNext`, `existsUnique_etaOwnNextOn`) and the η-slice `stockOwnSη` over
`[η₁, η₂]` (`0 < η₁ ≤ η₂`) and `stockOwnSηIoc` over `(0, η₂]` are connected, equal their own
components, and project onto `[η₁, η₂]` resp. `(0, η₂]` (`isConnected_stockOwnSη`,
`fst_stockOwnSη`, `connectedComponentIn_stockOwnSη`, `fst_connectedComponentIn_stockOwnSη`,
`isConnected_stockOwnSηIoc`, `fst_connectedComponentIn_stockOwnSηIoc`); the threshold is also
written with `S` and `c` at the endpoint (`eta_small_threshold_ratio_iff`,
`eta_small_threshold_explicit_at_endpoint`, `isConnected_stockOwnSη_of_explicit_threshold`).
`StockOwnJointContinuity.lean` (namespace `…OwnFixedPoint.JointContinuity`): the map is jointly
continuous in all six coordinates on the physical domain `γh > 0, ζ > 0, γr ≥ 0, η > 0,
x ∈ [0, 1]` (`continuousAt_stockOwnJointNext`, `continuousOn_stockOwnJointNext`,
`continuous_stockOwnNext_joint`). `StockOwnGeneralBetaCompactness.lean` (namespace
`…OwnFixedPoint.GeneralBetaCompactness`): at arbitrary `β ≥ 0` without uniqueness, the slice
`stockOwnSβIcc` over a compact strength interval `[a, b]` is closed and compact, projects onto
`[a, b]`, its fibres are nonempty compact, the projection is a closed map, and every component
projects onto a closed interval with no gaps (meeting both endpoint fibres implies projecting
onto all of `[a, b]`) (`isClosed_stockOwnSβIcc`, `isCompact_stockOwnSβIcc`, `fst_stockOwnSβIcc`,
`nonempty_isCompact_stockOwnβFibre`, `isClosedMap_fst_stockOwnSβIcc`,
`fst_connectedComponentIn_stockOwnSβIcc_eq_Icc`,
`fst_connectedComponentIn_stockOwnSβIcc_of_endpoints`); the same for the `γr` slice over a
compact interval `[a, b]` at fixed arbitrary `β` (`stockOwnSγrIcc`, `isCompact_stockOwnSγrIcc`,
`fst_stockOwnSγrIcc`, `fst_connectedComponentIn_stockOwnSγrIcc_eq_Icc`,
`fst_connectedComponentIn_stockOwnSγrIcc_of_endpoints`). `StockOwnEtaMultiplicity.lean`
(namespace `…OwnFixedPoint.EtaMultiplicity`): `stockOwnPhi` is continuous in `η` at fixed `x`
(`continuousAt_stockOwnPhi_eta`); in the explicit example (`γh = 3`, `ζ = 1`, `γr = 9/5`,
`β = 2 log 2`) the fixed point is unique for every `0 < η ≤ 1`
(`existsUnique_stockOwnFixedPoint_eta_le_one_example`), while three ordered fixed points persist
on a neighbourhood of `η = 3` (`intermediate_phi_signs`,
`eventually_exists_three_stockOwnFixedPoint_eta`,
`eventually_not_existsUnique_stockOwnFixedPoint_eta`).

**The ζ slice, the β slice, η/ζ compactness, and branch continuity** [Lean]. `StockOwnZetaSlice.lean`
(namespace `…OwnFixedPoint.ZetaSlice`): continuity of `1 + γh^ζ`, `(1 + γh^ζ)^(−η/ζ)` and
`2^(−η/ζ)` in `ζ > 0` (`continuous_zeta_stockStartCount`, `continuous_zeta_rpow_stockStartCount`,
`continuous_zeta_rpow_two`), joint continuity of the map in `(ζ, x)`
(`continuous_stockOwnNext_zeta_ioi`), the subtype maps `zetaOwnNext`/`zetaOwnNextOn` and their
fixed-point correspondence (`zetaOwnNext_eq_self_iff`, `zetaOwnNextOn_eq_self_iff`), uniqueness for
all `ζ ≥ ζ₁` under the left-endpoint small-strength threshold (`existsUnique_zetaOwnNextOn`,
`existsUnique_zetaOwnNext`), connected graph and continuous selection
(`isConnected_zeta_fixedPointGraphOn`, `exists_continuous_zeta_fixedPointSelectionOn`), and the
slices `stockOwnSζ` over `[ζ₁, ζ₂]` and `stockOwnSζIci` over `[ζ₁, ∞)` are connected, equal their
components, and project onto the interval (`isConnected_stockOwnSζ`, `fst_stockOwnSζ`,
`connectedComponentIn_stockOwnSζ`, `fst_connectedComponentIn_stockOwnSζ`, and the `Ici`
analogues); the explicit endpoint threshold in `S, c` is also given
(`zeta_small_threshold_explicit_at_endpoint`, `isConnected_stockOwnSζ_of_explicit_threshold`,
`isConnected_stockOwnSζIci_of_explicit_threshold`). `StockOwnBetaSlice.lean` (namespace
`…OwnFixedPoint.BetaSlice`): under the small-strength bound at `b`, every `β ∈ [0, b]` has a
unique fixed point (`existsUnique_stockOwnFixedPoint_of_small_beta_interval`,
`existsUnique_betaOwnNext`), giving a continuous unique-fixed-point selection on the β slice
(`betaOwnNext`, `continuous_betaOwnNext`, `exists_continuous_beta_fixedPointSelection`,
`exists_continuous_stockOwnFixedPointSelection_beta`), a connected and path-connected graph
(`isConnected_beta_fixedPointGraph`, `isPathConnected_beta_fixedPointGraph`), and the slice
`stockOwnSβIcc` over `[0, b]` is connected and path-connected with every component (and the path
component) the whole slice and projection `[0, b]`
(`isConnected_stockOwnSβIcc_of_small_beta`, `isConnected_stockOwnSβIcc_of_small_beta`,
`connectedComponentIn_stockOwnSβIcc_of_small_beta`,
`fst_connectedComponentIn_stockOwnSβIcc_zero_of_small_beta`, explicit-threshold versions).
`StockOwnEtaZetaGeneralBetaCompactness.lean` (namespace `…OwnFixedPoint.GeneralBetaEtaZeta`): at
arbitrary `β ≥ 0` and for compact intervals `[a, b]` with `a > 0`, the η and ζ slices are compact,
closed, project onto the interval, have nonempty compact fibres and a closed first projection,
and every component projects onto a closed interval; meeting both endpoint fibres implies
projection onto the whole interval (`stockOwnSηIcc`, `isCompact_stockOwnSηIcc`, `fst_stockOwnSηIcc`,
`fst_connectedComponentIn_stockOwnSηIcc_eq_Icc`,
`fst_connectedComponentIn_stockOwnSηIcc_of_endpoints`; the ζ analogues `stockOwnSζIcc`, …);
`stockOwnSηIcc_eq_EtaSlice` identifies the η slice with the `EtaSlice` one.
`StockOwnBranchContinuity.lean` (namespace `…OwnFixedPoint.ParameterBranchContinuity`): limits of
fixed points are fixed points on the η and ζ slices (`stockOwnFixedPoint_of_tendsto_eta`,
`stockOwnFixedPoint_of_tendsto_zeta`); without uniqueness the least fixed point is left-continuous
in η and the greatest right-continuous, and in ζ the least is right-continuous and the greatest
left-continuous (`continuousWithinAt_stockOwnLeast_eta_left`,
`continuousWithinAt_stockOwnGreatest_eta_right`, `continuousWithinAt_stockOwnLeast_zeta_right`,
`continuousWithinAt_stockOwnGreatest_zeta_left`); at uniqueness parameters both are continuous,
and failure of continuity gives two fixed points
(`exists_two_fixedPoints_of_not_continuousAt_stockOwnLeast_eta`, …); in the explicit example the
least and greatest branches coincide and are continuous for `0 < η ≤ 1` and are eventually
strictly separated near `η = 3` (`stockOwnLeast_eq_stockOwnGreatest_eta_le_one_example`,
`continuousAt_stockOwnLeast_eta_le_one_example`,
`eventually_stockOwnLeast_lt_stockOwnGreatest_eta_example`).

**`γh` slices at arbitrary strength and joint `η`–`ζ` boxes** [Lean].
`StockOwnGammahGeneralBetaCompactness.lean` (namespace `…OwnFixedPoint.GeneralBetaGammah`):
continuity in `(γh, x)` at nonnegative `γh` and `x ∈ [0, 1]` (boundary `γh = 0` via continuity of
`γh^ζ` for `ζ > 0`), fixed points are at least `1/2` and exist for all `γh ≥ 0`, the subtype map
`gammahIccMap` on `γh ∈ [a, b]`, and the slices `stockOwnSγhIcc` over compact `[a, b]` with
`0 ≤ a` are compact (`isCompact_stockOwnSγhIcc`), closed, project onto `[a, b]`
(`fst_stockOwnSγhIcc`), have nonempty compact fibres and a closed first projection, every
component projects onto a closed interval (`fst_connectedComponentIn_stockOwnSγhIcc_eq_Icc`) and
meeting both endpoint fibres gives the whole interval
(`fst_connectedComponentIn_stockOwnSγhIcc_of_endpoints`), including the boundary `γh = 0` fibre
(`fst_stockOwnSγhIcc_zero_left`, `nonempty_isCompact_stockOwnγhZeroFibre`).
`StockOwnGammahBranchContinuity.lean` (namespace `…OwnFixedPoint.GammahBranchContinuity`):
limits of fixed points in γh are fixed points (`stockOwnFixedPoint_of_tendsto_gammah`); the least
fixed point is left-continuous and the greatest right-continuous in γh without a uniqueness
assumption (`continuousWithinAt_stockOwnLeast_gammah_left`,
`continuousWithinAt_stockOwnGreatest_gammah_right`). `StockOwnJointSlice.lean` (namespace
`…OwnFixedPoint.JointSlice`): joint parameter slices along a path `(η(t), ζ(t))` and over the
rectangle `[η₁, η₂] × [ζ₁, ζ₂]` (`jointOwnNext`, `stockOwnSJointPath`, `stockOwnSηζBox`); at
arbitrary `β ≥ 0` the path slices and the box are compact and closed
(`isCompact_stockOwnSJointPath`, `isCompact_stockOwnSηζBox`), project onto the path/box
(`fst_coord_stockOwnSηζBox`, `snd_coord_stockOwnSηζBox`), have nonempty compact fibres and closed
projections; every component projects onto closed intervals with no gaps in each coordinate
(`fst_connectedComponentIn_stockOwnSJointPath_eq_Icc`,
`fst_coord_connectedComponentIn_stockOwnSηζBox_eq_Icc`,
`snd_coord_connectedComponentIn_stockOwnSηζBox_eq_Icc`), and meeting both endpoint fibres gives
the whole path (`fst_connectedComponentIn_stockOwnSJointPath_of_endpoints`). Under the single
corner small-strength threshold `β ((U − H)/H)(η₂, ζ₁) ≤ 4 log 2`, every point of the rectangle
has a unique fixed point (`stockLossRatio_le_joint_corner`,
`existsUnique_stockOwnFixedPoint_of_joint_small`, `existsUnique_etaZetaBoxOwnNext`), giving a
continuous selection on the whole rectangle (`exists_continuous_etaZetaBoxFixedPointSelection`),
a connected fixed-point graph (`isConnected_etaZetaBoxFixedPointGraph`), and the box slice itself
connected with every component the whole slice and full projection
(`isConnected_stockOwnSηζBox_of_small`, `connectedComponentIn_stockOwnSηζBox_of_small`,
`fst_connectedComponentIn_stockOwnSηζBox_of_small`).

**The intermediate regime and an explicit three-fixed-point example** [Lean].
`StockOwnIntermediate.lean` (namespace `…OwnFixedPoint.Intermediate`): if
`ℓ_use < r(1/2)` and `r(p) < ℓ_hold` (with `β > 0`) then `φ(1/2) < 0 < φ(p)`
(`stockOwnPhi_half_neg`, `stockOwnPhi_soft_pos`), so by the intermediate value theorem there is
a fixed point strictly between `1/2` and `p` (`exists_stockOwnFixedPoint_between_half_soft`);
four alternating signs of `φ` at `a < b < c < d` in `(0,1)` give three distinct fixed points
(`exists_three_stockOwnFixedPoint_of_phi_signs`).
`StockOwnIntermediateExample.lean` (namespace `…OwnFixedPoint.IntermediateRegime`): the
same interior existence (`exists_stockOwnFixedPoint_of_intermediate_endpoint_signs`), and a
fully explicit example with three fixed points: at `γh = 3`, `ζ = 1`, `γr = 9/5`, `η = 3`,
`β = 2 log 2` there are fixed points in each of `(1/2, 3/5)`, `(3/5, 4/5)` and
`(4/5, 16384/16505)` (`exists_three_stockOwnFixedPoint_intermediate_example`); every fixed
point of that example lies in `(1/2, 16384/16505)`
(`stockOwnFixedPoint_intermediate_example_strict_interior`) and is a root of the explicit
cubic `intermediateCubic` (`intermediateCubic_eq_zero_of_stockOwnFixedPoint`); the cubic is
monic after division (`intermediateCubic_monic_eq_zero`), so there are exactly three fixed
points there (`eq_or_eq_or_eq_stockOwnFixedPoint_intermediate_example`).

**Comparison with the soft-maximum benchmark** [Lean]. `StockOwnSoftComparison.lean`
writes the map as `stockLogistic (β * gap (r x))` with the clipped shortfall
`gap r = max 0 (r − ℓ_use) − max 0 (r − ℓ_hold)` (`stockRefGap`,
`stockOwnNext_eq_stockLogistic_gap`) and `p = stockLogistic (β (ℓ_hold − ℓ_use))`
(`stockSoftBenchmark`). For `β > 0` and `ℓ_use < ℓ_hold`, `1/2` is a fixed point exactly when
`r(1/2) ≤ ℓ_use` (`stockOwnFixedPoint_half_iff`) and `p` exactly when `ℓ_hold ≤ r(p)`
(`stockOwnFixedPoint_soft_iff`); if neither holds, every fixed point lies strictly between
`1/2` and `p` (`stockOwnFixedPoint_strict_interior`). For `γr > 0`, `r(p) ≤ ℓ_use` makes `1/2`
the unique fixed point (`stockOwnFixedPoint_half_unique_of_soft_ref_le_use`) and
`ℓ_hold ≤ r(1/2)` makes `p` the unique one (`stockOwnFixedPoint_soft_unique_of_half_ref_ge_hold`).
Every fixed point obeys the one-step bracket
`stockLogistic (β gap (r (1/2))) ≤ x ≤ stockLogistic (β gap (r p))`
(`stockOwnFixedPoint_endpoint_gap_bracket`), tighter than `[1/2, p]`. Three fully explicit
numeric examples cover the strict interior and the two unique regimes
(`explicit_strict_interior_example`, `explicit_unique_half_example`,
`explicit_unique_soft_example`).

**The large-strength limit** [Lean]. `StockOwnLimit.lean` writes the map as
`stockLogistic (−β Δ(x))` with `Δ(x) = max 0 (r(x) − ℓ_hold) − max 0 (r(x) − ℓ_use)`
(`stockOwnDelta`, `stockOwnNext_eq_exp`), so a fixed point is a zero of
`φ(x) = β Δ(x) − log ((1 − x)/x)` on `(0,1)` (`stockOwnFixedPoint_iff_log`,
`stockOwnFixedPoint_iff_phi`). Any limit of fixed points with `β → ∞` lies in `[1/2, 1]`, has
reference at most `ℓ_use` unless it is `1`, and reference exactly `ℓ_use` unless it is `1` or
`1/2` (`stockOwnFixedPoint_cluster`); if `r(1/2) < ℓ_use` then `1/2` is an isolated fixed point
for every `β` (`stockOwnFixedPoint_half_isolated`); if `r(1/2) > ℓ_use` then every fixed point
passes above `1 − ε` for large `β` (`stockOwnFixedPoint_tendsto_one_of_ref_half_gt`, after the
quantitative lower bound `stockOwnFixedPoint_ge_logistic`); and if `r(1) ≤ ℓ_use` then `1/2` is
the only fixed point for every `β` (`stockOwnFixedPoint_iff_half_of_ref_one_le`).

**Uniqueness for small strength** [Lean]. `StockOwnSmallBeta.lean`: if
`β (U − H) ≤ 4 log 2 · H`, where `H` and `U` are the two full losses, the fixed point is unique
(`stockOwnFixedPoint_unique_of_small_beta`, with existence `existsUnique_stockOwnFixedPoint_of_small_beta`);
with the soft bound one may take `L(p_soft)` instead of `H`
(`stockOwnFixedPoint_unique_of_small_beta_soft`); under the bound, `r(1/2) ≤ ℓ_use` makes `1/2`
the fixed point and `ℓ_hold ≤ r(p_soft)` makes `p_soft` the fixed point
(`stockOwnFixedPoint_eq_half_of_small_beta`, `stockOwnFixedPoint_eq_soft_of_small_beta`).

**Iteration estimates** [Lean]. `StockOwnContraction.lean` (namespace
`…OwnFixedPoint.Contraction`): `stockLogistic` is quarter-Lipschitz
(`abs_stockLogistic_sub_le_quarter`, from the sigmoid derivative), so the own-reference map is
Lipschitz on `[0,1]` with constant `K = β (U − H)/(4 log 2 · H)` (`stockOwnNext_sub_le_of_le`,
`dist_stockOwnNext_le`); the distance to any fixed point contracts by `K` per step
(`dist_stockOwnNext_fixedPoint_le`), the error of the iteration from `1/2` (from `1`) is at
most `K^n/2` (`dist_stockOwnIterHalf_le_half_mul_pow`, `dist_stockOwnIterOne_le_half_mul_pow`)
and tends to `0` when `K < 1`, that is `β (U − H) < 4 log 2 · H`
(`stockOwnContractionConstant_lt_one_iff`), with an explicit example.

**The reference root and the branches at large strength** [Lean]. `StockOwnRoot.lean`
(namespace `…OwnFixedPoint.RootAnalysis`): if `r(1/2) < ℓ_use < r(1)` there is a root
`x₀ ∈ (1/2, 1)` of `r(x₀) = ℓ_use` (`exists_stockOwnRef_eq_useAfter_half_one`), unique on `[0,1]`
by strict monotonicity (`stockOwnRef_eq_useAfter_unique_on_unit`). A root above `1/2` is never a
fixed point (`stockOwnFixedPoint_root_not_fixed_of_half_lt`); every fixed point is `1/2` or lies
strictly above `x₀` (`stockOwnFixedPoint_eq_half_or_root_lt`); a cluster point of fixed points as
`β → ∞` other than `1` and `1/2` equals `x₀` (`stockOwnFixedPoint_cluster_eq_root`), and a
convergent sequence of fixed points all different from `1/2` with `x₀ > 1/2` has limit `x₀` or
`1` (`stockOwnFixedPoint_cluster_eq_root_or_one_of_ne_half`); explicit example `γh = ζ = η = 1`,
`γr = 3/2` (`explicit_reference_root_example`).

**Comparative statics and endpoints in the strength** [Lean]. `StockOwnBetaStatics.lean`
(namespace `…OwnFixedPoint.BetaStatics`): at `β = 0` the map is constantly `1/2`
(`stockOwnNext_zero_beta`, `stockOwnFixedPoint_zero_beta_iff`) and both extreme fixed points
equal `1/2` (`stockOwnLeast_zero`, `stockOwnGreatest_zero`), continuously as `β → 0⁺`
(`continuousWithinAt_stockOwnLeast_zero`, `continuousWithinAt_stockOwnGreatest_zero`). `1/2` is
the least fixed point for all `β ≥ 0` exactly when `r(1/2) ≤ ℓ_use`
(`stockOwnLeast_eq_half_of_ref_half_le`, `stockOwnLeast_eq_half_iff` for `β > 0`); if
`r(1/2) > ℓ_use` every fixed point is strictly above `1/2` for positive strength
(`stockOwnFixedPoint_gt_half_of_ref_half_gt`) and both extreme fixed points are strictly
increasing in `β` (`stockOwnLeast_strictMonoOn_beta_of_ref_half_gt`,
`stockOwnGreatest_strictMonoOn_beta_of_ref_half_gt`); in that case both tend to `1` as
`β → ∞` (`tendsto_stockOwnLeast_atTop_one_of_ref_half_gt`,
`tendsto_stockOwnGreatest_atTop_one_of_ref_half_gt`). Whenever `ℓ_use < r(1)` the greatest
fixed point tends to `1` (`stockOwnGreatest_tendsto_one_of_ref_one_gt`), in particular in the
boundary case `r(1/2) = ℓ_use` (`stockOwnGreatest_tendsto_one_of_ref_half_eq`); and when
`r(1/2) ≤ ℓ_use < r(1)` or `r(1/2) = ℓ_use` there are at least two distinct fixed points for
all sufficiently large `β` (`exists_two_stockOwnFixedPoint_of_ref_half_le_of_ref_one_gt`,
`exists_two_stockOwnFixedPoint_of_ref_half_eq`), so multiplicity really occurs.



**Scaling, γr branch continuity, a sharper threshold and local folds** [Lean]. `StockOwnScaling.lean`
(namespace `…OwnFixedPoint.Scaling`): the scalar equation depends on `(γh, ζ, η)` only through
`A = γh^ζ` and `θ = η/ζ`, with the exact symmetry `(γh, ζ, η) ↦ (γh^c, ζ/c, η/c)` for `c ≠ 0`
preserving the powers, losses, own reference, map, fixed points, iterates, least and greatest
fixed points, and uniqueness (`stockOwn_rpow_scale`, `stockOwn_theta_scale`,
`stockHoldLoss_scale`, `stockOwnLoss_scale`, `stockOwnNext_scale`, `stockOwnFixedPoint_scale`,
`stockOwnLeast_scale`, `stockOwnGreatest_scale`, `stockOwnFixedPoint_unique_scale`), with the
canonical normalization `ζ = 1` (`stockOwnNext_normalize`, `stockOwnFixedPoint_normalize`,
`stockOwnLeast_normalize`, `stockOwnGreatest_normalize`, `stockOwnNext_of_invariants_eq`) and
scale invariance of the small-strength criteria (`stockOwn_small_beta_criterion_scale`,
`stockOwn_soft_beta_criterion_scale`, `stockOwn_gammaR_small_beta_criterion_scale`).
`StockOwnGammaRBranchContinuity.lean` (namespace `…OwnFixedPoint.GammaRBranchContinuity`): limits
of fixed points on the γr slice are fixed points (`stockOwnFixedPoint_of_tendsto_gammaR`); the
least fixed point is right-continuous and the greatest left-continuous in γr
(`continuousWithinAt_stockOwnLeast_gammaR_right`, `continuousWithinAt_stockOwnGreatest_gammaR_left`),
and both are continuous at a uniqueness parameter (`continuousAt_stockOwnLeast_gammaR_of_unique`,
`continuousAt_stockOwnGreatest_gammaR_of_unique`). `StockOwnSharpThreshold.lean` (namespace
`…ParameterHomotopy`): the sharper `max ((1 − S)/S) ((1 − c)/c)` constant replaces the planned
`(2 − S − c)/min S c` in the uniform γr theorems
(`stockOwnFixedPoint_existsUnique_of_gammaR_small_beta_sharp`,
`gammaRMap_existsUnique_of_small_beta_sharp`,
`fst_connectedComponentIn_stockOwnSγr_of_small_beta_sharp`). `StockOwnLocalFoldCalculus.lean`
(namespace `…OwnFixedPoint.LocalFoldCalculus`): the scalar implicit branch with derivative
(`exists_local_hasDerivAt_branch`: from `F(p₀, x₀) = 0`, partial derivatives in `p` and `x` near
`(p₀, x₀)`, continuous coefficients and `∂_x F(p₀, x₀) ≠ 0`, a locally unique branch `ψ` through
`(p₀, x₀)` is differentiable with `ψ'(p₀) = −F_p/F_x`).



**Local fold calculus** [Lean]. `StockOwnFoldCalculus.lean` (namespace `…OwnFixedPoint.FoldCalculus`):
the scalar continuation theorem is upgraded to a differentiable local branch
(`exists_local_differentiable_branch_of_hasDerivAt`), and the stock own-reference equation gets a
local branch in the strength `β` at a non-degenerate fixed point
(`exists_local_stockOwnFixedPoint_branch_beta_of_hasDerivAt`); the derivative of `stockOwnPhi` in
`x` is `stockLogOddsDeriv` (`1/(1 − x) + 1/x`) in the three strict clipping regimes
(`hasDerivAt_stockOwnPhi_x_of_ref_lt_use'`, `…_of_between'`, `…_of_hold_lt_ref'`), with
`stockOwnMiddlePhiDeriv` in the middle regime and continuity of the derivative coefficients
(`continuousAt_stockOwnDelta_pair`, `continuousAt_stockLogOddsDeriv_pair`,
`continuousAt_stockOwnMiddlePhiDeriv_pair`) and of the regime neighbourhoods
(`eventually_stockOwnRef_lt_use`, `eventually_stockHold_lt_stockOwnRef`,
`eventually_stockOwnRef_between`); at the saddle-node high root `stockOwnPhi` has derivative
`stockLogOddsDeriv` and the double-root derivative vanishes at `β₀`
(`hasDerivAt_stockOwnPhi_saddle_high_root`, `saddle_double_root_phi_and_deriv_zero`).



**Scaling invariance of slices and components** [Lean]. `StockOwnScalingComponents.lean`
(namespace `…OwnFixedPoint.ScalingComponents`): the scaling symmetry of `StockOwnScaling` leaves
`β`, `γr` and `x` unchanged, so the compact γr slice `stockOwnSγrIcc` and the full slice
`stockOwnSγr` are literally equal at scaled parameters (`stockOwnSγrIcc_scale`,
`stockOwnSγr_scale`); membership, connected components and the first projections of components
transfer by equality, including failure of a component to project onto the full interval
(`fst_connectedComponentIn_stockOwnSγrIcc_scale`, …), and every statement has a canonical
`ζ = 1` normalized form (`stockOwnSγrIcc_normalize`, …).

**An improved uniform `γr` threshold** [Lean]. `StockOwnImprovedThreshold.lean` (namespace
`…OwnFixedPoint.SharperThreshold`): when `S < c`, retaining the constant term `S` in the hold
loss gives the strictly smaller ratio bound `improvedLossRatio S c = (1 − S)/S −
min (1 − S) ((c − S)/S)/(2S + c)` (`stockUseLoss_sub_stockHoldLoss_le_improved`), hence uniform
uniqueness for all `γr ≥ 0` and the full connected branch under `β · improvedLossRatio S c ≤
4 log 2` (`stockOwnFixedPoint_existsUnique_of_gammaR_small_beta_improved`,
`fst_connectedComponentIn_stockOwnSγr_of_small_beta_improved`). The concrete case
`γh = 3`, `ζ = η = 1`, `β = (3/2) log 2` satisfies the improved threshold but not the previous
sharp uniform one (`old_sharp_threshold_fails_three_one_one`,
`improved_threshold_holds_three_one_one`,
`fst_connectedComponentIn_stockOwnSγr_three_one_one`).

**Bounded `Par` own-reference graphs and the `jumpPar` component** [Lean].
`ParGeneralOwnCompactness.lean` (namespace `…Constrained.ParGeneralOwnHomotopy`): for a valid
`Par` rule and choice point and a compact scale interval `[a, b]`, the own-reference graph
`parOwnGraphIcc` is closed and compact, projects onto `[a, b]`, has nonempty compact fibres and a
closed first projection (`isClosed_parOwnGraphIcc`, `isCompact_parOwnGraphIcc`, `fst_parOwnGraphIcc`),
and every component projects onto a closed interval; meeting both endpoint fibres gives the whole
interval (`fst_connectedComponentIn_parOwnGraphIcc_eq_Icc`,
`fst_connectedComponentIn_parOwnGraphIcc_of_endpoints`). For the explicit `jumpPar` example, the
zero-scale point `(0, −8)` is isolated: its connected component is `{(0, −8)}` while the whole
graph projects onto `Ici 0` (`connectedComponentIn_jumpGraph`,
`fst_connectedComponentIn_jumpGraph`, `fst_connectedComponentIn_jumpGraph_ne`).



**Exact uniform loss-ratio threshold** [Lean]. `StockOwnExactThreshold.lean` (namespace
`…OwnFixedPoint.ExactThreshold`): for `0 < S < c < 1`, the positive stationary point
`lossPeakGamma S c` and the ratio `optimalLossRatio S c` satisfy
`optimalLossRatio S c * (S(1+g) + c g²) − (g(1−S) + g²(1−c)) = (...) (g − t)²`
(`optimalLossRatio_sub_gap_eq_sq`), so the optimal ratio bounds the loss gap for every `γr ≥ 0`
and no smaller uniform constant does (`loss_gap_le_optimalLossRatio`,
`optimalLossRatio_le_of_forall`, `optimalLossRatio_le_improvedLossRatio`). At `S = 1/4`,
`c = 1/2`, the peak is at `γr = 3/2` and the optimal ratio is `9/7`, strictly below the improved
`9/4` (`lossPeakGamma_one_quarter_one_half`, `optimalLossRatio_one_quarter_one_half`,
`improvedLossRatio_not_sharp_three_one_one`); the actual stock-loss bound is attained at `γr = 3/2`
(`stockUseLoss_sub_stockHoldLoss_eq_exact_three_one_one`). The optimal threshold
`β · optimalLossRatio S c ≤ 4 log 2` gives uniqueness for all `γr ≥ 0` and the full connected
branch (`stockOwnFixedPoint_existsUnique_of_gammaR_small_beta_optimal`,
`fst_connectedComponentIn_stockOwnSγr_of_small_beta_optimal`); in the concrete case
`γh = 3`, `ζ = η = 1`, `β = 2 log 2` the improved threshold fails while the optimal one holds
(`improved_threshold_fails_two_log_two`, `optimal_threshold_holds_two_log_two`,
`fst_connectedComponentIn_stockOwnSγr_two_log_two`).

**General `Par` own-reference projection and selection** [Lean]. `ParGeneralOwnProjection.lean`
(namespace `…Constrained.ParGeneralOwnProjection`): a closed subset of `X × K` with `K` compact
has a closed first-projection map (`isClosedMap_fst_subtype_of_isClosed_of_subset_prod_compact`),
and the same closed-graph argument gives continuity (`continuous_of_isClosed_graphOn_of_subset_prod_compact`);
every reference in `parOwnGraph P c` lies in a fixed compact interval uniformly in the scale
(`parOwnGraph_subset_prod_Icc`), so the first projection is closed and every component has closed
preconnected scale projection (`isClosed_fst_connectedComponentIn_parOwnGraph`,
`isPreconnected_fst_connectedComponentIn_parOwnGraph`); a zero-based component projection is
`Icc 0 b` or `Ici 0`, and if unbounded above it is `Ici 0`
(`fst_connectedComponentIn_parOwnGraph_zero_eq_Icc_or_Ici`,
`fst_connectedComponentIn_parOwnGraph_zero_of_not_bddAbove`). Fibre-wise uniqueness of the own
reference on nonnegative scales gives a continuous real-valued selection
(`continuous_parOwnUniqueSelection`).



**The general-strength `γr` projection** [Lean]. `StockOwnGeneralBetaProjection.lean` (namespace
`…OwnFixedPoint.GeneralBetaProjection`): for every `γh, ζ, η > 0` with `0 < η/ζ` and every
`β ≥ 0`, without a small-strength bound, the connected component of the compact `γr` slice
`stockOwnSγrIcc β γh ζ η 0 T` through `(0, stockLogistic (β * stockHoldAfter γh ζ 0 η))`
projects onto all of `[0, T]` (`fst_connectedComponentIn_stockOwnSγrIcc_of_general_beta`), and
the component of the full slice `stockOwnSγr` projects onto `[0, ∞)`
(`fst_connectedComponentIn_stockOwnSγr_of_general_beta`). The proof applies
`ZeroSetProjection.isConnected_of_isCompact_of_snd_surjective_of_preconnected_fibre` to
`S' = S ∩ {y_T ≤ x ≤ x₀}`, where `y_T = stockOwnGreatest γh ζ T η β`: the horizontal fibre at
`x` is the zero set of `r ↦ stockOwnNext γh ζ r η β x − x`, an interval because the map is
antitone in `r`; it is nonempty on `[y_T, x₀]` by the intermediate value theorem in `r`
(`g 0 x = x₀ − x ≥ 0`, and `g T x < 0` for `y_T < x ≤ x₀`), so `S'` is connected, contains
`(0, x₀)` and `(T, y_T)`, lies in the component, and projects onto `[0, T]`.

**The general-strength strength-slice projection** [Lean]. `StockOwnBetaGeneralProjection.lean`
(namespace `…OwnFixedPoint.GeneralBetaStrengthProjection`): for every `γh, ζ, η > 0` with
`0 < η/ζ`, every `γr ≥ 0` and every `T ≥ 0`, without a small-strength bound, the component of the
compact strength slice `stockOwnSβIcc γh ζ γr η 0 T` through the unique zero-strength fixed point
`(0, 1/2)` projects onto `[0, T]` (`fst_connectedComponentIn_stockOwnSβIcc_zero_of_general`), and
the component of the full nonnegative strength slice `M9FilledGraph.stockOwnS` projects onto
`[0, ∞)` (`fst_connectedComponentIn_stockOwnS_zero_of_general`). The proof is the `γr` argument
with the parameter `β` in place of `γr` and the band `[1/2, y_T]` for
`y_T = stockOwnLeast γh ζ γr η T`: the map is nondecreasing in `β`
(`stockOwnNext_monotone_beta_stock`), so the horizontal fibres are intervals, and for
`1/2 < x < y_T` the residual is `< 0` at `β = 0` (`stockOwnNext_zero_beta`) and `> 0` at `β = T`
(otherwise iterating from `1/2` would give a fixed point below `y_T`); the intermediate value
theorem in `β` makes every horizontal fibre nonempty, and
`ZeroSetProjection.isConnected_of_isCompact_of_snd_surjective_of_preconnected_fibre` applies.

**Multiplicity at general strength** [Lean]. `StockOwnGeneralMultiplicity.lean` (namespace
`…OwnFixedPoint.GeneralMultiplicity`): at positive strength, `γh > 0`, `γr > 0` and `η/ζ > 0`
there are no four strictly ordered middle-regime fixed points
(`false_of_four_ordered_stockGeneralMiddleFixedPoint`), where a middle-regime fixed point
(`stockGeneralMiddleFixedPoint`) has `stockUseAfter γr < stockOwnRef γh ζ γr η x <
stockHoldAfter γh ζ γr η`. In that regime the derivative of `stockOwnPhi` is
`−β(U−H)/(log 2 · L(x)) + 1/(1−x) + 1/x` (`hasDerivAt_stockOwnPhi_x_of_between`), and at a zero
of it the point satisfies the quadratic
`β(U−H)x² − (β + log 2)(U−H)x + log 2 · U = 0` (`stockOwnMiddleDeriv_eq_zero_quadratic`), with
`β(U−H) ≠ 0`; four ordered zeros would give, by Rolle's theorem, three distinct roots of one
nondegenerate quadratic (`false_of_three_ordered_roots_of_nonneg_left_of_deriv_quadratic`,
`false_of_four_ordered_roots_of_deriv_quadratic`), which is impossible. So there are at most
three middle-regime fixed points at any positive strength.

**The soft denominator is strictly sharper than the universal one** [Lean].
`StockOwnSoftThreshold.lean` (namespace `…OwnFixedPoint.SoftThreshold`): in the concrete slice
`γh = ζ = γr = η = 1` at `β = log 65`, the universal loss criterion `β(U−H) ≤ 4 log 2 · H` fails
(`universal_criterion_fails_log65`) while the soft-denominator criterion with
`stockOwnSoftProb 1 1 1 1 (log 65) = 65/66` (`softProb_concrete`) holds
(`soft_criterion_holds_log65`), so the fixed point is unique (`existsUnique_concrete_log65`); the
proof uses `log 65 ≤ 6 log 2 + 1/64` (`log65_le`, from `Real.log_le_sub_one_of_pos`). The soft
criterion is therefore not implied by the universal one.

**Connected branches under fibre-wise uniqueness in `Par`** [Lean]. `ParGeneralOwnSelection.lean`
(namespace `…Constrained.ParGeneralOwnSelection`): if the own reference is unique in every
nonnegative-scale fibre, the selected branch `parOwnUniqueBranch` is continuous
(`continuous_parOwnUniqueBranch`), its range is the whole own-reference graph
(`range_parOwnUniqueBranch`), so the graph is connected and path-connected
(`isConnected_parOwnGraph_of_unique`, `isPathConnected_parOwnGraph_of_unique`), has one connected
and one path component (`connectedComponentIn_parOwnGraph_of_unique`,
`pathComponentIn_parOwnGraph_of_unique`), and every component projects onto `Ici 0`. In the jump
example the component of `(0, −8)` is a singleton (`connectedComponentIn_jumpGraph`), so no
continuous own-reference selection on `[0, ∞)` passes through that zero-scale own reference
(`not_exists_continuous_jumpSelection_through_zero`); the obstruction is exactly the multiple
zero-scale fibre, not noncompactness.

**The monotone-parameter projection lemma** [Lean]. `MonotoneParameterProjection.lean` (namespace
`…OwnFixedPoint.MonotoneParameterProjection`): `fst_connectedComponentIn_of_isCompact_of_monotone_of_endpoint_signs`
— let `S ⊆ [a,b] × [c,e]` be compact, the zero set in `[a,b] × [c,e]` of a continuous `g` that is
monotone in the parameter on `[a,b] × [c,d]`; if `g a c = 0`, `g b d = 0`, `g a x ≤ 0` and
`0 ≤ g b x` for `x ∈ [c,d]`, then the component of `(a,c)` in `S` projects onto `[a,b]`. The
horizontal fibres are intervals by monotonicity in the parameter, nonempty by the intermediate
value theorem, and the zero-set lemma
`ZeroSetProjection.isConnected_of_isCompact_of_snd_surjective_of_preconnected_fibre` connects the
two endpoint fixed points. This packages the argument of the `γr` and `β` slice projections for
all monotone parameters. `AntitoneParameterProjection.lean` (same namespace) gives the
order-dual `fst_connectedComponentIn_of_isCompact_of_antitone_of_endpoint_signs`: for a compact
zero set of a residual antitone in the parameter with reversed endpoint signs
(`0 ≤ g a x` and `g b x ≤ 0` on `[c,d]`) the component of `(a,c)` projects onto `[a,b]`; the proof
negates the residual and applies the monotone lemma.

**Large-scale limits in the explicit jump family** [Lean]. `ParJumpLimits.lean` (namespace
`…Constrained.ParJumpLimits`): for every function `r` with `own (jumpFamily t) jumpPoint (r t)`
for all `t ≥ 0`, `r t = 8 · sigmoid (r t + 8 + t) − 12`
(`jump_own_eq_sigmoid`), and `8 · sigmoid t − 12 ≤ r t ≤ −4` (`jump_own_lower_bound`), so
`r t → −4` as `t → ∞` (`tendsto_jumpOwn_atTop`) and the probability of `true` tends to `1`
(`tendsto_jumpLaw_true_atTop`); no continuity, measurability or uniqueness is assumed, and the
limit holds for every own-reference branch. `jumpSelectedOwn` is an explicit selection defined by
choice at nonnegative scales and `−4` at negative ones, with the same two limits
(`tendsto_jumpSelectedOwn_atTop`, `tendsto_jumpSelectedLaw_true_atTop`). So while the zero-scale
point `(0, −8)` is isolated (`connectedComponentIn_jumpGraph`), every branch escapes the
isolation as the scale grows and converges to `−4`.

**The "one is enough" aggregation has a connected own-reference branch** [Lean].
`AnyAggregationBranch.lean` (namespace `…Constrained.SwitchOwn.Aggregations`): `anyCapability` is
the maximum of the two affine start capabilities; its endpoint values at `0` and `1` determine it
on `[0,1]`: it is `x` in the increasing orientation (`anyCapability_eq_id_of_false_true`), `1 − x`
in the decreasing orientation (`anyCapability_eq_one_sub_of_true_false`) and constant when the
endpoints agree (`anyCapability_eq_zero_of_false_false`), with `anyCapability_zero`,
`anyCapability_one`. The exponent gap `delta` is antitone in the appropriate half interval in the
two asymmetric orientations (`any_delta_antitoneOn_of_false_true`,
`any_delta_antitoneOn_of_true_false`), while in the symmetric orientation the exponent gap is
identically zero (`any_delta_eq_zero_of_eq`). Hence the upper or the lower bounded fixed-point
graph has the connected component through `(0, 1/2)` with strength projection exactly `[0, ∞)`:
`any_connectedBranch` (`any_fst_connectedComponentIn_graph_of_false_true`,
`…_lowerGraph_of_true_false`, `…_graph_of_eq`, `…_lowerGraph_of_eq`). Together with the three
affine aggregations this completes the `first`/`second`/`together`/`any` package.

**Endpoint signs from uniqueness** [Lean]. `MonotoneParameterProjection.lean` now also contains
`stockOwnNext_sub_self_le_zero_of_unique_half` (if `1/2` is the unique fixed point then
`stockOwnNext γh ζ γr η β x ≤ x` on `[1/2, 1]`) and `zero_le_stockOwnNext_sub_self_of_le_least`
(on `[1/2, stockOwnLeast γh ζ γr η β]` the residual is nonnegative, including at the least fixed
point). These are the sign hypotheses of the monotone-parameter projection lemma in the
degenerate and the least-fixed-point bands.

**The small-strength criteria are not sharp** [Lean]. `StockOwnIntermediateSharpness.lean` (namespace
`…OwnFixedPoint.IntermediateSharpness`): in the explicit three-fixed-point example `γh = 3`, `ζ = 1`,
`γr = 9/5`, `η = 3` the full losses are rational (`stockHoldLoss = 359/800`,
`stockUseLoss = 8089/1600`, gap `7371/1600`, ratio `7371/718`). At `β = 2 log 2` the ratio form is
`β (U − H)/H = (7371/359) log 2 > 4 log 2`, so the universal small-strength criterion
`β (U − H) ≤ 4 log 2 · H` fails (`smallBeta_criterion_fails_intermediate_example`); the softened
criterion with soft probability `16384/16505` fails as well
(`smallBetaSoft_criterion_fails_intermediate_example`); and the fixed point is not unique
(`not_existsUnique_stockOwnFixedPoint_intermediate_example`). Combined:
`intermediate_example_beyond_smallBeta_criteria`. So neither sufficient criterion is sharp.

**At most one fixed point in each strict outer regime** [Lean]. `StockOwnTotalMultiplicity.lean`
(namespace `…OwnFixedPoint.TotalMultiplicity`): `stockGeneralLowFixedPoint` (fixed point with
`stockOwnRef < stockUseAfter`) and `stockGeneralHighFixedPoint` (fixed point with
`stockHoldAfter < stockOwnRef`). In either strict outer regime the `x`-derivative of `stockOwnPhi`
is `1/(1−x) + 1/x > 0` (`hasDerivAt_stockOwnPhi_x_of_ref_lt_use`,
`hasDerivAt_stockOwnPhi_x_of_hold_lt_ref`), so two ordered fixed points in the same strict outer
regime are impossible (`false_of_two_ordered_stockGeneralLowFixedPoint`,
`false_of_two_ordered_stockGeneralHighFixedPoint`). Together with `StockOwnGeneralMultiplicity`:
at most one low, at most one high and at most three middle fixed points.

**Compact exhaustion of components** [Lean]. `CompactExhaustion.lean` (namespace
`…OwnFixedPoint.CompactExhaustion`): if compact connected subsets of a full slice share a basepoint
and their first projections are cofinal in the parameter set, then their union is preconnected and
lies in the component of the basepoint in the full slice, so that component projects onto the
whole parameter set (`image_connectedComponentIn_eq_of_compact_exhaustion`,
`fst_connectedComponentIn_stockOwnSγr_of_compact_exhaustion`,
`fst_connectedComponentIn_stockOwnSβ_zero_of_compact_exhaustion`). This is a second route to the
general-strength `γr` and `β` projections which uses only the compact-slice components, and the
general lemmas (`isPreconnected_iUnion_connectedComponentIn`,
`image_iUnion_connectedComponentIn_eq`) apply to any exhaustion of a parameter set by compact
slices.

**Boundary monotonicity in `γh` and the general-strength slices** [Lean].
`StockOwnGeneralStrengthSlices.lean` (namespace `…OwnFixedPoint.GeneralStrengthSlices`):
`stockOwnNext_le_of_gammah_le_nonneg` extends the pointwise monotonicity in `γh`
(`stockOwnNext_le_of_gammah_le`) to the boundary `γh = 0`, i.e. `0 ≤ γh₁ ≤ γh₂`, `ζ, η > 0`,
`γr, β ≥ 0`, `x ∈ [0,1]` gives `stockOwnNext γh₁ ζ γr η β x ≤ stockOwnNext γh₂ ζ γr η β x`. This
is the hypothesis needed to include the boundary fibre `γh = 0` in the general-strength `γh`
slice argument.

**The general-strength `η` slice projection** [Lean]. `StockOwnEtaGeneralProjection.lean`
(namespace `…OwnFixedPoint.GeneralEtaStrengthProjection`): at `η = 0` the two continuation losses
coincide (`stockHoldTailLoss_zero_eta`, `stockHoldLoss_zero_eta`), hence so do the continuation
powers (`stockHoldAfter_zero_eta`), the own-reference map is constant `1/2`
(`stockOwnNext_zero_eta`) and `1/2` is the unique fixed point at `η = 0`
(`stockOwnFixedPoint_zero_eta_iff`); the map stays above `1/2` for every `η ≥ 0`
(`stockOwnNext_ge_half_of_eta_nonneg`). The packaged map `etaIccMapNonneg` on `η ∈ [a,b]` with
`a ≥ 0`, its continuity, its fixed points and the compactness of `stockOwnSηIcc β γh ζ γr a b`
for `0 ≤ a` are proved (`isCompact_stockOwnSηIcc_nonneg`). Then, at arbitrary strength
`β ≥ 0` and for all `γh, ζ > 0`, `γr ≥ 0`, `T ≥ 0`, the component through `(0, 1/2)` of the
compact `η` slice over `[0,T]` projects onto the whole interval:
`fst_connectedComponentIn_stockOwnSηIcc_zero_of_general`, `Prod.fst '' connectedComponentIn
(stockOwnSηIcc β γh ζ γr 0 T) (0, 1/2) = Icc 0 T`. The proof applies the monotone-parameter
projection lemma with parameter `η`, band `[1/2, stockOwnLeast γh ζ γr T β]`, residual `≤ 0` at
`η = 0` and `≥ 0` at `η = T`; the monotonicity in `η` for `η₁ > 0` is
`stockOwnNext_le_of_eta_le`, for `η₁ = 0` it is `stockOwnNext_zero_eta`.
**Limits at zero strength** [Lean]. `StockOwnZeroStrengthLimit.lean` (namespace
`…OwnFixedPoint.ZeroStrengthLimit`): every fixed point at nonnegative strength lies between `1/2`
and the explicit logistic envelope `stockOwnZeroStrengthEnvelope γh ζ γr η β =
stockLogistic (β (ℓ_hold − ℓ_use))` (`stockOwnFixedPoint_mem_zeroStrengthEnvelope`,
`dist_stockOwnFixedPoint_zero_le_envelope`); the envelope tends to `1/2` as `β → 0⁺`
(`tendsto_stockOwnZeroStrengthEnvelope_zero_right`), so every fixed-point selection on positive
strengths tends to `1/2` from the right with a uniform distance bound
(`tendsto_zero_of_fixedPoint_selection_of_pos`), in particular the least and the greatest fixed
points (`tendsto_stockOwnLeast_zero_right`, `tendsto_stockOwnGreatest_zero_right`).
**Boundary regimes of the multiplicity count** [Lean]. `StockOwnTotalBoundary.lean` (namespace
`…OwnFixedPoint.TotalBoundary`): a fixed point whose own reference is at most the use continuation
power is exactly `1/2` (`eq_half_of_stockOwnFixedPoint_of_ref_le_use`), and a fixed point whose
reference is at least the hold continuation power is exactly the soft benchmark
(`eq_stockSoftBenchmark_of_stockOwnFixedPoint_of_hold_le_ref`), including the boundary cases
`r = ℓ_use` and `r = ℓ_hold`. Consequently a fixed point with an earlier fixed point cannot lie in
the non-strict low regime (`use_lt_ref_of_stockOwnFixedPoint_of_lt_of_stockOwnFixedPoint`) and one
with a later fixed point cannot lie in the non-strict high regime
(`ref_lt_hold_of_stockOwnFixedPoint_of_lt_of_stockOwnFixedPoint`); the middle-regime derivative is
positive where its quadratic is positive (`stockOwnMiddlePhiDeriv_pos_of_quadratic_pos`).

**A bounded `Par` component: the explicit example and its first bounds** [Lean].
`ParFiniteComponentBase.lean` (namespace `…Constrained.ParFiniteComponent`): the example
`finitePar` (`β = 1`, `β_A = β_L = 1`, `β_P = 1/5`, `crit = 20`, `band = 1`, `floor = 1`) with the
two-action choice point `finitePoint` (`after true = 10`, `after false = 5`, `present p = 20 p true
− 10`) is a valid rule and choice point (`finitePar_ok`, `finitePoint_ok`). Every own reference lies
in `[−10, 10]` (`finite_own_bounds`) and the own-reference equation in that range is
`r = 20 (sigmoid (finiteGap r + t) − 1/2)` with `finiteGap r = max 0 (r − 5) − max 0 (r − 10)`
(`finite_own_iff`); `7` is never an own reference at a nonnegative scale (`finite_seven_not_own`),
while at scale `log 16` every own reference is strictly above `7`
(`finite_at_log_sixteen_gt_seven`). These are the bounds for isolating the zero-based component in
a finite interval `[0, b]`.

**The full nonnegative `η` slice** [Lean]. `StockOwnEtaGlobalProjection.lean` (namespace
`…OwnFixedPoint.GeneralEtaStrengthExhaustion`): the raw slice `stockOwnSηNonneg β γh ζ γr` over
all `η ≥ 0` (including the degenerate point `η = 0`), the inclusions
`stockOwnSηIcc β γh ζ γr 0 T ⊆ stockOwnSηNonneg`, and the compact-exhaustion argument give, at
arbitrary strength `β ≥ 0` and for `γh, ζ > 0`, `γr ≥ 0`,
`Prod.fst '' connectedComponentIn (stockOwnSηNonneg β γh ζ γr) (0, 1/2) = Set.Ici 0`
(`fst_connectedComponentIn_stockOwnSηNonneg_zero_of_compact_exhaustion`), with the union of the
compact zero-based components preconnected (`isPreconnected_iUnion_connectedComponentIn_stockOwnSηIcc_zero`)
and already projecting onto `[0, ∞)`.

**The general-strength `γh` slice projection** [Lean]. `StockOwnGammahGeneralProjection.lean`
(namespace `…OwnFixedPoint.GeneralGammahStrengthProjection`): at `γh = 0` the first negative power
is `1` (`stockStartCount_rpow_neg_div_zero_gammah`), the own reference lies at or below the use
continuation power so the clipped reference gap vanishes and the map is constant `1/2`
(`stockOwnNext_zero_gammah`, `stockOwnFixedPoint_zero_gammah_iff`); the map stays above `1/2` for
all `γh ≥ 0` (`stockOwnNext_ge_half_of_gammah_nonneg`). At arbitrary strength `β ≥ 0` and for
`ζ, η > 0`, `γr ≥ 0`, `T ≥ 0`, the component through `(0, 1/2)` of the compact `γh` slice over
`[0,T]` projects onto `[0,T]`:
`fst_connectedComponentIn_stockOwnSγhIcc_zero_of_general`, `Prod.fst '' connectedComponentIn
(stockOwnSγhIcc β ζ γr η 0 T) (0, 1/2) = Icc 0 T`. Proof: monotone-parameter projection with
band `[1/2, stockOwnLeast T ζ γr η β]` and monotonicity `stockOwnNext_le_of_gammah_le_nonneg`.
Compact exhaustion then gives the same for the full nonnegative `γh` slice `stockOwnSγhNonneg`
(`fst_connectedComponentIn_stockOwnSγhNonneg_zero_of_general`).

**The `ζ → 0⁺` boundary** [Lean]. `StockOwnZetaZeroBoundary.lean` (namespace
`…OwnFixedPoint.ZetaZeroBoundary`): for `γh > 0`, `η > 0` as `ζ → 0⁺` the start count tends to
`2`, the negative powers tend to `0`, the hold loss tends to `0` and the use loss to `γr + γr²`
(`tendsto_stockHoldLoss_zero_right`, `tendsto_stockUseLoss_zero_right`,
`tendsto_stockOwnLoss_zero_right`); at the literal parameter `ζ = 0` division by zero makes both
exponents zero, so both losses equal `1 + γr + γr²` and are not continuous at `0`
(`not_continuousAt_stockHoldLoss_zero`, `not_continuousAt_stockUseLoss_zero`). The `ζ` slice must
therefore be treated on `ζ > 0` and cannot be anchored at `ζ = 0`.

**Fold characterisation** [Lean]. `StockOwnFoldCharacterisation.lean` (namespace
`…OwnFixedPoint.FoldCharacterisation`): in the strict middle regime the derivative of
`stockOwnPhi` in `x` is `stockOwnMiddlePhiDeriv`, and with the positive denominator
`stockOwnFoldQuadDen = log 2 · L(x) · x · (1 − x)` one has
`stockOwnFoldQuad = stockOwnFoldQuadDen * stockOwnMiddlePhiDeriv`
(`stockOwnFoldQuad_eq_den_mul_deriv`), so `stockOwnFoldQuad = 0 ↔ stockOwnMiddlePhiDeriv = 0`
(`stockOwnFoldQuad_eq_zero_iff_deriv_eq_zero`). A middle fold is a middle-regime fixed point
(`stockOwnMiddleFixedPoint`) with vanishing middle derivative (`stockOwnMiddleFold`), equivalently
a zero of the quadratic (`stockOwnMiddleFold_iff_quad`), and for a strict middle fixed point the
derivative of `y ↦ stockOwnPhi ... y` vanishes at `x` exactly when the middle derivative vanishes
(`hasDerivAt_stockOwnPhi_zero_iff_middleDeriv`).

**Sharp total multiplicity: at most three fixed points** [Lean].
`StockOwnTotalCardinality.lean` (namespace `…OwnFixedPoint.TotalCardinality`): for all `γh > 0`,
`η/ζ > 0`, `γr ≥ 0` and `β ≥ 0` there are no four strictly ordered own-reference fixed points
(`false_of_four_ordered_stockOwnFixedPoint`), covering the degenerate cases `γr = 0` (unique) and
`β = 0` (unique `1/2`), the strict outer regimes, the middle regime (quadratic derivative
obstruction) and the two kink boundaries (`StockOwnTotalBoundary`). Hence the set
`stockOwnFixedPoints γh ζ γr η β` has at most three elements
(`encard_stockOwnFixedPoints_le_three`, `ncard_stockOwnFixedPoints_le_three`,
`finite_stockOwnFixedPoints`), and the bound is sharp: the explicit intermediate example
`γh = 3, ζ = 1, γr = 9/5, η = 3, β = 2 log 2` has exactly three
(`encard_stockOwnFixedPoints_intermediate_example`).

**A bounded `Par` component projects onto a finite interval** [Lean].
`ParFiniteComponentExample.lean` (namespace `…Constrained.ParFiniteComponent`): for the explicit
example `finitePar`/`finitePoint` the zero-based own-reference component projects onto a finite
interval: there is `b` with `log 3 ≤ b < log 16` such that
`Prod.fst '' connectedComponentIn finiteGraph (0, 0) = Icc 0 b`
(`finite_component_projection_eq_Icc`), hence the projection is not `Ici 0`
(`finite_component_projection_ne_Ici`). The proof exhibits a continuous branch
`finiteBranch t ∈ finiteGraph` for `t ∈ [0, log 3]` (`finiteBranch_mem_connectedComponent`,
`finite_Icc_log_three_subset_fst_connectedComponent`), shows the component stays below the line
`r = 7` because the graph avoids it and `7` is never an own reference
(`finite_connectedComponentIn_subset_lt_seven`), while at scale `log 16` every own reference is
above `7` (`finite_log_sixteen_not_mem_fst_connectedComponent`); so the component is clopenly
separated from scale `log 16` and the a priori `Icc 0 b` or `Ici 0` alternative
(`fst_connectedComponentIn_parOwnGraph_zero_eq_Icc_or_Ici`) cannot be `Ici 0`.

**The full positive `η` slice from an arbitrary basepoint** [Lean].
`StockOwnEtaPositiveProjection.lean` (namespace `…OwnFixedPoint.GeneralEtaPositiveProjection`):
for the positive slice `stockOwnSηPositive β γh ζ γr = {(η,x) : η > 0, 1/2 ≤ x ≤ 1, x fixed}` and
at arbitrary strength `β ≥ 0`, for `γh, ζ > 0` and every `γr ≥ 0` there is a point `(e, x)` with
`0 < e` such that `Prod.fst '' connectedComponentIn (stockOwnSηPositive β γh ζ γr) (e, x) =
Set.Ioi 0` (`exists_stockOwnSηPositive_component_projection`). The proof uses a small-`η`
uniqueness interval around `1/2` (or the explicit no-discount branch when `γr = 0`) as basepoint
and the monotone projection to its right, with compact exhaustion
(`fst_connectedComponentIn_stockOwnSηIcc_half_left_of_unique`,
`fst_connectedComponentIn_stockOwnSηIcc_right_half_of_uniqueOn`,
`fst_connectedComponentIn_stockOwnSηPositive_zero_discount`).

**Algebraic consequences of the fold quadratic** [Lean]. `StockOwnFoldQuadratic.lean` (namespace
`…OwnFixedPoint.FoldCharacterisation`): the discriminant and completion of the square of
`stockOwnFoldQuad` (`stockOwnFoldDiscriminant_eq_factor`, `stockOwnFoldQuad_completing_square`);
a middle fold requires `β > log 2` (`log_two_lt_beta_of_stockOwnMiddleFold`) and satisfies the
threshold inequality (`stockOwnFold_threshold_of_stockOwnMiddleFold`); every middle fold lies at
or above the explicit square-root threshold
`stockOwnFoldStrengthThreshold = log 2 (√U + √H)/(√U − √H)`
(`stockOwnFoldStrengthThreshold_le_of_stockOwnMiddleFold`, positive for `γr > 0`,
`stockOwnFold_threshold_factorization` gives the two roots of the discriminant quadratic in
`β`); at the threshold the discriminant vanishes, the quadratic has the double root
`(β + log 2)/(2β)` and there is at most one middle fold
(`stockOwnFoldQuad_eq_zero_iff_eq_vertex_of_eq_strengthThreshold`,
`stockOwnMiddleFold_eq_of_eq_strengthThreshold`).

**Regularity of the extreme selections in `ζ`** [Lean]. `StockOwnZetaSelectionRegularity.lean`
(namespace `…OwnFixedPoint.ZetaSelectionRegularity`): the least and greatest own-reference fixed
points are antitone in `ζ`; at a parameter with a unique fixed point the least fixed point is
left-continuous and the greatest right-continuous in `ζ`, hence both are continuous there
(`continuousWithinAt_stockOwnLeast_zeta_left_of_unique`,
`continuousWithinAt_stockOwnGreatest_zeta_right_of_unique`,
`continuousAt_stockOwnLeast_zeta_of_unique`, `continuousAt_stockOwnGreatest_zeta_of_unique`,
and the within versions at unique points). A failure of continuity at a parameter forces two
distinct fixed points there (`exists_two_fixedPoints_of_not_continuousAt_stockOwnLeast_zeta`,
`…_stockOwnGreatest_zeta`), and in general `stockOwnLeast < stockOwnGreatest` exactly when there
are two fixed points (`stockOwnLeast_lt_stockOwnGreatest_iff_exists_two_fixedPoints`).
Fibre-wise uniqueness on `ζ ∈ (0, ∞)` therefore yields a continuous fixed-point selection on the
whole open half-line (`continuousOn_stockOwnLeast_zeta_of_forall_unique`,
`exists_continuousOn_stockOwnFixedPointSelection_zeta`).

**The `ζ → ∞` boundary** [Lean]. `StockOwnZetaInfinity.lean` (namespace
`…OwnFixedPoint.ZetaInfinity`): as `ζ → ∞` the second negative power
`2^(−η/ζ)` tends to `1` (`tendsto_two_rpow_neg_eta_div_atTop`) and the first
`(1 + γh^ζ)^(−η/ζ)` tends to `(max 1 γh)^(−η)`
(`tendsto_stockStartCount_rpow_neg_eta_div_atTop`): for `γh < 1` the power `γh^ζ` tends to `0`
so the base tends to `1` and the limit is `1`; for `γh = 1` it is `2^(−η)`; for `γh > 1` the
limit is `γh^(−η)` (`tendsto_stockStartCount_rpow_neg_eta_div_atTop_of_one_le`). The helper
`tendsto_rpow_of_base_tendsto_of_exponent_tendsto_zero` covers the `0^0`-type case by rewriting
the real power as an exponential.

**A fold-existence criterion** [Lean]. `StockOwnFoldExistence.lean` (namespace
`…OwnFixedPoint.FoldCharacterisation`): the two roots
`stockOwnFoldLowerRoot`, `stockOwnFoldUpperRoot` of the fold quadratic
(`stockOwnFoldQuad_eq_zero_iff_eq_roots`); when the discriminant is nonnegative and the quadratic
is nondegenerate, a middle fold exists exactly when one of the two roots is a middle fixed point
(`exists_stockOwnMiddleFold_iff_middleFixedPoint_roots`) — nonnegativity of the discriminant alone
is not sufficient; at the zero-discriminant threshold a middle fold exists exactly when the
vertex `(β + log 2)/(2β)` is a middle fixed point
(`exists_stockOwnMiddleFold_iff_middleFixedPoint_vertex_of_eq_strengthThreshold`). Below the
threshold there is no middle fold (`not_exists_stockOwnMiddleFold_of_lt_strengthThreshold`), and
between `log 2` and the threshold the discriminant is strictly negative
(`stockOwnFoldDiscriminant_neg_of_log_two_lt_of_lt_strengthThreshold`).

**The general-strength `ζ` slice projection** [Lean]. `StockOwnZetaGeneralProjection.lean`
(namespace `…OwnFixedPoint.GeneralZetaStrengthProjection`): for all `γh, η > 0`, `γr ≥ 0`,
`β ≥ 0` and `0 < a ≤ b`, the component of the compact `ζ` slice
`stockOwnSζIcc β γh γr η a b` through `(a, stockOwnLeast γh a γr η β)` projects onto the whole
interval: `Prod.fst '' connectedComponentIn (stockOwnSζIcc β γh γr η a b)
(a, stockOwnLeast γh a γr η β) = Set.Icc a b`
(`fst_connectedComponentIn_stockOwnSζIcc_least_left_of_general`); hence some component projects
onto `[a, b]` (`exists_stockOwnSζIcc_component_projection_of_general`). The proof is the
antitone-parameter band: `c` is the least fixed point at the left endpoint `a`; `d` is the
greatest fixed point at the right endpoint `b` that is `≤ c` (nonempty since the least fixed
point at `b` is `≤ c` by `stockOwnLeast_le_of_zeta_le`); on `[d, c]` the residual at `a` is
`≥ 0` and at `b` is `≤ 0`, the horizontal fibres are intervals by antitonicity
(`stockOwnNext_le_of_zeta_le`), the zero-set lemma makes the band connected, and the endpoint
criterion `fst_connectedComponentIn_stockOwnSζIcc_of_endpoints` finishes.

**The unbounded `ζ` slice over `[a, ∞)`** [Lean]. `StockOwnZetaExhaustion.lean` (namespace
`…OwnFixedPoint.GeneralZetaExhaustion`): the raw positive slice `stockOwnSζPositive` over
`ζ > 0` and the half-line slice `stockOwnSζIci β γh η γr a` over `ζ ≥ a` are set up
(`stockOwnSζIcc β γh ζ γr η a b ⊆ stockOwnSζIci`); compact exhaustion of the general-strength
compact projections gives, for all `γh, η > 0`, `γr ≥ 0`, `β ≥ 0` and `a > 0`,
`Prod.fst '' connectedComponentIn (stockOwnSζIci β γh η γr a) (a, stockOwnLeast γh a γr η β) =
Set.Ici a` (`fst_connectedComponentIn_stockOwnSζIci_least_left_of_general`,
`exists_stockOwnSζIci_component_projection_of_general`), at arbitrary strength and with no
uniqueness hypothesis. At a unique endpoint fixed point the component through that point projects
onto `[a,b]` (`fst_connectedComponentIn_stockOwnSζIcc_of_unique_left`,
`fst_connectedComponentIn_stockOwnSζIcc_of_unique_right`).

**Selection regularity in `γh`, strict comparative statics, simple branches, boundary limits and multiplicity transitions** [Lean].
`StockOwnGammahSelectionRegularity.lean` (namespace `…OwnFixedPoint.GammahSelectionRegularity`):
the same regularity package as for `ζ`, now in `γh`: at a unique fixed point the least selection is
right-continuous and the greatest left-continuous (`continuousAt_stockOwnLeast_gammah_of_unique`,
`continuousAt_stockOwnGreatest_gammah_of_unique`), discontinuity forces two fixed points, and
fibre-wise uniqueness on `γh > 0` gives a continuous selection
(`exists_continuousOn_stockOwnFixedPointSelection_gammah`).

`StockOwnStrictParameterStatics.lean` (namespace `…OwnFixedPoint.StrictParameterStatics`): when
the clipped reference gap strictly increases between two parameter values, the least and greatest
fixed points strictly increase (`stockOwnLeast_lt_of_gammah_lt_of_refGap_lt`,
`stockOwnGreatest_lt_of_eta_lt_of_refGap_lt`, `…_of_zeta_lt_…`, `…_of_gammar_lt_…`, and the
general `stockOwnLeast_lt_of_next_le_of_next_lt`); the dependence on `γh`, `η` is increasing and on
`ζ`, `γr` decreasing.

`StockOwnSimpleBranch.lean` (namespace `…OwnFixedPoint.SimpleBranch`): at a simple fixed point
(nonzero `x`-derivative, `stockOwnMiddlePhiDeriv ≠ 0 ↔ stockOwnFoldQuad ≠ 0`) the fixed point
continues locally to a unique differentiable branch in `β` in each strict clipping regime
(`exists_local_stockOwnFixedPoint_branch_beta_of_low`, `…_of_between`, `…_of_high`).

`StockOwnBoundarySelectionLimits.lean` (namespace `…OwnFixedPoint.BoundarySelectionLimits`): if the
own reference at `1` is at most the use continuation power, then `stockOwnNext` is identically
`1/2` on the unit fibre, and as `β → ∞` every fixed-point selection tends to `1/2`
(`tendsto_beta_atTop_half_of_fixedPoint_selection_of_ref_one_le`,
`tendsto_stockOwnExtremes_beta_atTop_half_of_ref_one_le`); the same in the large-`γr` limit
(`tendsto_stockOwnNext_gammar_atTop_half`, `tendsto_stockOwnExtremes_gammar_atTop_half`).

`StockOwnGammahInfinity.lean` (namespace `…OwnFixedPoint.GammahInfinity`): as `γh → ∞` the start
count tends to `∞` and the first negative power `(1 + γh^ζ)^(−η/ζ)` tends to `0`, with explicit
limiting losses `stockGammahInfHoldTailLoss = γr`, `stockGammahInfHoldLoss = γr + γr²`,
`stockGammahInfUseLoss = γr + γr²` (for `γr > 0`), limiting own reference and limiting map
`stockGammahInfNext` and fixed-point predicate `stockGammahInfFixedPoint`
(`tendsto_stockHoldLoss_gammah_atTop`, `tendsto_stockUseLoss_gammah_atTop`,
`tendsto_stockOwnLoss_gammah_atTop`, `tendsto_stockOwnNext_gammah_atTop`,
`tendsto_stockOwnRef_gammah_atTop`).

`StockOwnMultiplicityTransitions.lean` (namespace `…OwnFixedPoint.MultiplicityTransitions`): three
ordered middle fixed points force two ordered roots of the fold quadratic
(`exists_two_ordered_stockOwnFoldQuad_roots_of_three_ordered_middleFixedPoint`), hence a positive
discriminant (`stockOwnFoldDiscriminant_pos_of_three_ordered_middleFixedPoint`) and a strength
strictly above the threshold
(`stockOwnFoldStrengthThreshold_lt_of_three_ordered_middleFixedPoint`); three ordered fixed points
are exactly three (`encard_stockOwnFixedPoints_eq_three_of_ordered`), and there is no fold strictly
between the middle ones (`not_exists_stockOwnFold_between_of_three_ordered`). The saddle-node
example has a genuine fold yet exactly two fixed points
(`stockOwnFold_saddle_and_encard_fixedPoints_eq_two`), so a fold alone does not give three fixed
points.

**Displacement sign interlacing and derivative roots between fixed points** [Lean].
`StockOwnDisplacementInterlacing.lean` (namespace `…OwnFixedPoint.DisplacementInterlacing`):
between any two ordered middle fixed points there is a zero of `stockOwnMiddlePhiDeriv`
(`exists_stockOwnMiddlePhiDeriv_eq_zero_between_two_middleFixedPoint`); on a fixed-point-free open
interval the residual `stockOwnNext − id` has one strict sign
(`stockOwnNext_sub_self_eq_neg_or_pos_of_no_fixedPoint_on_Ioo`); and for three ordered middle
fixed points the residual is negative on the first gap and positive on the second
(`stockOwnNext_sub_self_interlaces_three_ordered_middleFixedPoint`), matching the upward
quadratic.

**Joint continuous selection over the full parameter domain** [Lean]. `StockOwnJointSelection.lean`
(namespace `…OwnFixedPoint.JointSelection`): the own-reference map is jointly continuous in all
five parameters and the fibre variable on the physical domain (`continuous_parameterOwnNext`);
over an arbitrary topological parameter space `T`, fibre-wise uniqueness of the scalar fixed point
gives a continuous selection into the compact fibre `[1/2, 1]`
(`exists_continuous_parameterFixedPointSelection`), the ambient fixed-point graph/set is connected
(respectively path-connected) whenever `T` is (`isConnected_parameterFixedPointGraph`,
`isPathConnected_parameterFixedPointSet`), and the small-strength condition
`stockOwnSmallStrength` gives uniqueness and continuity
(`existsUnique_parameterFixedPoint_of_small`,
`isConnected_parameterFixedPointSet_of_small`).

**Large-strength and large-`η` boundaries** [Lean]. `StockOwnBetaBoundary.lean` (namespace
`…OwnFixedPoint.BetaBoundary`): if the own reference at `1/2` is above the use continuation power,
every fixed-point selection tends to `1` as `β → ∞`
(`tendsto_beta_atTop_one_of_fixedPoint_selection_of_ref_half_gt`); every sequential cluster point
of fixed points as `β → ∞` is `1/2`, the reference root, or `1`
(`stockOwnFixedPoint_cluster_eq_half_or_root_or_one`). `StockOwnEtaInfinity.lean` (namespace
`…OwnFixedPoint.EtaInfinity`): as `η → ∞` (with `γh, ζ > 0`) the use loss, own loss at `x < 1` and
hold continuation power have explicit limits (the last to `+∞`), the clipped reference gap has an
explicit limit (`stockEtaInfRefGap_eq`), the map converges pointwise
(`tendsto_stockOwnNext_eta_atTop`) and every limit of fixed points below `1` satisfies the
limiting logistic equation (`stockOwnFixedPoint_cluster_eta_atTop`); in the degenerate cases the
selection tends to `1/2` (when `β = 0`) or to `1` (when `γr = 0`)
(`tendsto_eta_atTop_half_of_fixedPoint_selection_zero_beta`,
`tendsto_eta_atTop_one_of_fixedPoint_selection_zero_discount`).

**Right continuity at `γr = 0`** [Lean]. `StockOwnGammaRZeroBoundary.lean` (namespace
`…OwnFixedPoint.GammaRZeroBoundary`): at `γr = 0` the fixed point is unique and explicit, so the
one-sided continuity results give that the least and greatest fixed points tend to the
zero-discount value as `γr → 0⁺` (`tendsto_stockOwnLeast_gammar_zero_right`,
`tendsto_stockOwnGreatest_gammar_zero_right`, `tendsto_stockOwnExtremes_gammar_zero_right`), and
since every fixed point lies between them, every fixed-point selection has the same limit
(`tendsto_gammar_zero_right_of_fixedPoint_selection`) without any continuity or measurability
assumption.

**Dynamics selected by the displacement sign** [Lean]. `StockOwnDynamics.lean` (namespace
`…OwnFixedPoint.Dynamics`): for a continuous nondecreasing self-map of a compact interval, a
strict displacement sign on a one-sided interval forces every orbit started there to converge to
the endpoint at which the sign points (`tendsto_orbit_of_pos_on_left`,
`tendsto_orbit_of_neg_on_right`); instantiated to `stockOwnNext` with the interlacing signs:
the iterates from a point below the least fixed point converge up to it
(`stockOwnIterFrom_tendsto_least_of_lt`), from above the greatest fixed point down to it
(`stockOwnIterFrom_tendsto_greatest_of_gt`), from the left gap of three ordered middle fixed points
to the middle one (`stockOwnIterFrom_tendsto_left_gap_of_three_ordered_middleFixedPoint`) and from
the right gap to the middle one
(`stockOwnIterFrom_tendsto_right_gap_of_three_ordered_middleFixedPoint`). Also
`stockOwnNext_sub_self_pos_of_lt_least`, `stockOwnNext_sub_self_neg_of_gt_greatest`,
`stockOwnExtremes_eq_of_three_ordered`.

**Set-valued fixed-point correspondence and upper hemicontinuity** [Lean].
`StockOwnFixedPointCorrespondence.lean` (namespace `…OwnFixedPoint.Correspondence`): for a jointly
continuous family `F : X → Y → Y` the fixed-point fibres are closed (`isClosed_fixedPointFibre`)
and compact when `Y` is compact (`isCompact_fixedPointFibre`); the set-valued correspondence is
upper hemicontinuous (`upperHemicontinuous_fixedPointFibre`, `upperHemicontinuous_image`,
no compactness of the parameter space and no uniqueness). Instantiated to `stockOwnNext`:
compact nonempty fibres (`isCompact_parameterFixedPointFibre`,
`nonempty_parameterFixedPointFibre`) and upper hemicontinuity of the parameterised own-reference
fixed-point fibre (`upperHemicontinuous_parameterFixedPointFibre`).

**Comparative statics of the fold-strength threshold** [Lean]. `StockOwnFoldSensitivity.lean`
(namespace `…OwnFixedPoint.FoldSensitivity`): the explicit threshold is a decreasing function of
the relative loss gap `(U − H)/H` (`stockOwnFoldStrengthThreshold_le_of_lossRatio_le`,
`sqrtThreshold_le_of_lossRatio_le`); hence the threshold is antitone in `γh` and `η`, monotone in
`ζ` (`stockOwnFoldStrengthThreshold_le_of_gammah_le`, `…_of_eta_le`, `…_of_zeta_le`) and antitone
in `γr` when `stockLossC ≤ stockLossS`
(`stockOwnFoldStrengthThreshold_le_of_gammar_le_of_lossC_le_lossS`). In the concrete slice
`γh = 3`, `ζ = η = 1` the threshold is `5 log 2` at `γr = 1` and at `γr = 5/2` but strictly
smaller at the intermediate `γr = 3/2`, where it equals `log 2 · (4 + √7)/(4 − √7)`
(`stockOwnFoldStrengthThreshold_three_one_one_one`,
`stockOwnFoldStrengthThreshold_three_one_five_halves_one`,
`stockOwnFoldStrengthThreshold_three_one_three_halves_one`,
`stockOwnFoldStrengthThreshold_three_one_three_halves_one_lt`); as a function of `γr` on this
slice the threshold is neither monotone nor antitone
(`not_monotone_stockOwnFoldStrengthThreshold_gammaR_three_one_one`,
`not_antitone_stockOwnFoldStrengthThreshold_gammaR_three_one_one`), so monotonicity in `γr` fails
without the loss condition.

**Uniqueness below the fold threshold** [Lean]. `StockOwnUniqueCardinality.lean` (namespace
`…OwnFixedPoint.UniqueCardinality`): below the fold-strength threshold the fixed-point set is a
subsingleton (`subsingleton_stockOwnFixedPoints_of_lt_strengthThreshold`,
`encard_stockOwnFixedPoints_le_one_of_lt_strengthThreshold`,
`ncard_stockOwnFixedPoints_le_one_of_lt_strengthThreshold`, no existence hypothesis and no
positivity of `ζ` needed); with the standard existence hypotheses it is exactly a singleton
(`stockOwnFixedPoints_eq_singleton_of_lt_strengthThreshold`,
`encard_stockOwnFixedPoints_eq_one_of_lt_strengthThreshold`,
`ncard_stockOwnFixedPoints_eq_one_of_lt_strengthThreshold`). The degenerate regimes are explicit:
at `β = 0` the fixed-point set is `{1/2}` (`stockOwnFixedPoints_zero_beta_eq_singleton`), at
`γr = 0` it is the logistic singleton (`stockOwnFixedPoints_zero_discount_eq_singleton`).

**Endpoint limits for arbitrary fixed-point selections** [Lean].
`StockOwnEndpointSelectionLimits.lean` (namespace `…OwnFixedPoint.EndpointSelectionLimits`): the
extreme-branch limits in `StockOwnParameterEndpoints` also determine every fixed-point selection
(no continuity or measurability): as `γh → 0⁺`, as `η → 0⁺`, and as `ζ → ∞`
(`tendsto_gammah_zero_right_of_fixedPoint_selection`,
`tendsto_eta_zero_right_of_fixedPoint_selection`,
`tendsto_zeta_atTop_of_fixedPoint_selection`).

**Fixed-point cluster points at the large-`ζ` boundary** [Lean].
`StockOwnZetaInfinityFixedPoint.lean` (namespace `…OwnFixedPoint.ZetaInfinity`): the pointwise
limit of the own-reference map at `ζ → ∞` upgrades to joint convergence along varying parameters
and points (`tendsto_stockOwnNext_atTop_of_tendsto`), so every convergent fixed-point selection
satisfies the explicit limiting equation (`stockOwnFixedPoint_cluster_atTop`,
`stockOwnFixedPoint_tendsto_atTop`).

**Global census, fold normal form and arbitrary-start iteration rates** [Lean].
`StockOwnGlobalCensus.lean` (namespace `…OwnFixedPoint.GlobalCensus`): three ordered fixed points
give an exact triple enumeration of the whole fixed-point set
(`stockOwnFixedPoints_eq_triple_of_ordered`,
`stockOwnFixedPoint_eq_middle_of_three_ordered`,
`stockOwnFixedPoints_subset_Icc_of_three_ordered`), hence a one-, two- or three-element census
(`stockOwnFixedPoints_census`), equality of the extremes in the singleton and pair cases
(`stockOwnExtremes_eq_of_fixedPoints_eq_singleton`, `…_of_fixedPoints_eq_pair`) and the resulting
orbit-limit statement (`exists_stockOwnIterFrom_tendsto_triple_of_ordered`).

`FoldNormalForm.lean` (namespace `…OwnFixedPoint.FoldNormalForm`): the discriminant factors as a
quadratic in `β` with the two strength thresholds
(`stockOwnFoldDiscriminant_eq_threshold_factors`), the lower threshold sits between `log 2` and the
square-root threshold (`stockOwnFoldLowerStrengthThreshold_lt_log_two`,
`log_two_lt_stockOwnFoldStrengthThreshold`,
`stockOwnFoldLowerStrengthThreshold_lt_upper`), and above the upper threshold the two roots have
the vertex-plus-square-root normal form with explicit offset
(`stockOwnFoldThresholdGap`, `stockOwnFoldRootOffset`) and quantitative two-sided square-root
bounds.

`StockOwnIterationRates.lean` (namespace `…OwnFixedPoint.IterationRates`): the contraction
estimates hold from every initial point of `[0,1]`
(`dist_stockOwnIterFrom_fixedPoint_le`, `dist_stockOwnIterFrom_fixedPoint_le_pow`,
`dist_stockOwnIterFrom_fixedPoint_le_step_div`), with residual-based error bounds not needing the
fixed point in advance, convergence when the contraction constant is below `1`
(`tendsto_stockOwnIterFrom_fixedPoint_of_lt_one`), and uniqueness/existence from a contraction
bound (`stockOwnFixedPoint_eq_of_contraction_lt_one`,
`existsUnique_stockOwnFixedPoint_of_contraction_lt_one`).

**Residual signs at a middle fold and residual-based iteration bounds** [Lean].
`StockOwnFoldResidual.lean` (namespaces `…OwnFixedPoint.FoldResidual` and
`…OwnFixedPoint.Contraction`): at a middle fold point `(β*, x*)` the strength dependence of the
fixed-point function is explicit: `stockOwnPhi β₁ x − stockOwnPhi β₂ x` factors through
`(β₁ − β₂)`, the fold point has `stockOwnDelta < 0` and
`stockOwnPhi β x = (β − β*) · stockOwnDelta` with the same sign structure
(`stockOwnPhi_eq_strength_sub_mul_delta_of_stockOwnMiddleFold`); hence for `β < β*` the residual
at `x*` is positive and `stockOwnNext` lies above the diagonal there, and for `β > β*` it is
negative and `stockOwnNext` lies below
(`stockOwnPhi_pos_of_strength_lt_of_stockOwnMiddleFold`,
`stockOwnPhi_neg_of_strength_gt_of_stockOwnMiddleFold`,
`stockOwnNext_lt_of_strength_lt_of_stockOwnMiddleFold`,
`lt_stockOwnNext_of_strength_gt_of_stockOwnMiddleFold`,
`eventually_stockOwnPhi_sub_phi_strength_sign_of_stockOwnMiddleFold`). For the iteration: the
one-step displacement is at most a quarter of the absolute logarithmic residual
(`dist_stockOwnNext_le_abs_stockOwnPhi_quarter`), giving the error bound
`dist_fixedPoint_le_abs_stockOwnPhi_div` and the geometric arbitrary-start bound
`dist_stockOwnIterFrom_fixedPoint_le_pow_mul_abs_stockOwnPhi_div` driven by the initial
logarithmic residual.

**Continuity of the fold thresholds and equality refinements** [Lean].
`StockOwnFoldThresholdContinuity.lean`: the square-root threshold
`stockOwnFoldStrengthThreshold` and the lower strength threshold
`stockOwnFoldLowerStrengthThreshold` are continuous at every positive value of each of the four
parameters `γr`, `η`, `ζ`, `γh` (where the losses are continuous and `0 < H < U`), via the
explicit formulas in terms of the pure losses
(`continuousAt_stockOwnFoldStrengthThreshold_gammaR`, `…_eta`, `…_zeta`, `…_gammah` and the
lower-threshold variants).

`FoldEqualityRefinements.lean` (namespace `…OwnFixedPoint.FoldNormalForm`): complete sign
characterisation of the fold discriminant in the nondegenerate regime:
`stockOwnFoldDiscriminant_eq_zero_iff`, `stockOwnFoldDiscriminant_pos_iff`,
`stockOwnFoldDiscriminant_neg_iff` (positive exactly above the upper threshold, negative strictly
between), `stockOwnFoldRootOffset_eq_zero_iff`, and the two roots coincide exactly at the
threshold (`stockOwnFoldLowerRoot_eq_upperRoot_iff`,
`stockOwnFoldLowerRoot_lt_upperRoot_iff`).

**Equality refinements for the loss ratio and the small-strength bounds** [Lean].
`LossRatioEqualityRefinements.lean` (namespace `…OwnFixedPoint.LossRatioEqualityRefinements`): for
`c ≤ S` distinct nonnegative robot discounts give a strict comparison of the loss ratios
(`quadraticLossRatio_lt_of_lt_of_c_le_S`,
`stockOwnLossRatio_lt_of_gammar_lt_of_lossC_le_lossS`) with an exact equality criterion
(`quadraticLossRatio_eq_iff_of_le_of_c_le_S`,
`stockOwnLossRatio_eq_iff_of_gammar_le_of_lossC_le_lossS`), and the square-root fold threshold
inherits the strict comparison and the iff characterisation
(`stockOwnFoldStrengthThreshold_lt_of_gammar_lt_of_lossC_le_lossS`,
`stockOwnFoldStrengthThreshold_eq_iff_of_gammar_le_of_lossC_le_lossS`,
`stockOwnFoldStrengthThreshold_lt_iff_of_gammar_le_of_lossC_le_lossS`).

`SmallStrengthEquality.lean` (namespace `…OwnFixedPoint.SmallStrengthEquality`): the sharp and
planned uniform small-strength bounds coincide exactly when `max S c = 1`
(`max_lossRatio_eq_planned_iff_max_eq_one`, `sharp_eq_planned_iff_max_eq_one`); in the
nondegenerate regime `0 < γh`, `η/ζ > 0` the sharp bound is strictly better
(`sharp_lt_planned`).

`StockOwnFoldThresholdBoundaries.lean` (namespace `…OwnFixedPoint.FoldThresholdBoundaries`):
one-parameter boundary limits of the two explicit fold thresholds. As `ζ → 0⁺` both tend to
`log 2` (`tendsto_stockOwnFoldThresholds_zeta_zero_right`); as `γh → ∞` both have explicit finite
radical limits in terms of `stockLossC ζ η` (`tendsto_stockOwnFoldThresholds_gammah_atTop`); as
`γh → 0⁺` both have explicit finite limits from the boundary losses `1 + γr + γr²` and
`1 + γr + stockLossC ζ η * γr²` (`tendsto_stockOwnFoldThresholds_gammah_zero_right`, through
`tendsto_stockLossS_gammah_zero_right`); and the large-`ζ` limit is piecewise: for `1 < γh` the
limiting losses stay strictly ordered and both thresholds have finite radical limits
(`tendsto_stockOwnFoldThresholds_zeta_atTop_of_one_lt`), while for `0 < γh ≤ 1` the limiting
losses coincide and the upper threshold tends to `+∞`, the lower one to `0`
(`tendsto_stockOwnFoldThresholds_zeta_atTop_of_le_one`).

`StockOwnGlobalDynamics.lean` (namespace `…OwnFixedPoint.GlobalDynamics`): global consequences of
the displacement-sign dynamics. No nonfixed periodic orbit of the stock map exists: a positive
return to the initial point forces a fixed point (`eq_self_of_orbit_eq_self_of_pos`,
`stockOwnFixedPoint_of_iterFrom_eq_self_of_pos`); every orbit started at a fixed point is constant
(`stockOwnIterFrom_eq_const_of_fixedPoint`); the arbitrary-start iteration at `1/2` (at `1`) is
the least-fixed-point (greatest-fixed-point) iteration (`stockOwnIterFrom_half_eq`,
`stockOwnIterFrom_one_eq`); and in the three-middle-fixed-point regime the basin of the left
fixed point `x` is exactly `{x₀ ∈ [1/2,1] : x₀ < y}`, that of the middle one is `{y}`, and that
of the right one is `{x₀ ∈ [1/2,1] : y < x₀}`
(`stockOwnIterFrom_tendsto_iff_of_three_ordered_middleFixedPoint` and its `left`/`middle`/`right`
`_iff` corollaries).

`StockOwnMiddleCubicVieta.lean` (namespace `…OwnFixedPoint.MiddleCubicVieta`): at strength
`2 * log 2` the own losses of middle-regime fixed points are roots of the monic cubic
`L^3 − U L^2 + V^2 L − H V^2` (`stockMiddleLossCubic`,
`stockMiddleLossCubic_eq_zero_of_stockMiddleFixedPoint`, from `stockMiddleCubic`), so three
distinct middle fixed points satisfy Vieta's relations in the own loss
(`stockMiddleFixedPoint_three_loss_vieta`: sum `U`, pairwise sum `V^2`, product `H V^2`) and,
since `stockOwnLoss` is affine with nonzero slope `H − U` and hence injective, in the hold
probability as well (`stockMiddleFixedPoint_three_vieta`), via the general Vieta lemma
`monicCubic_vieta_of_three_distinct_roots`.

`StockOwnRemainingDynamics.lean` (namespace `…OwnFixedPoint.RemainingDynamics`): basins outside
the three-middle-fixed-point regime. From any start in `[1/2,1]` the orbit is monotone below the
least fixed point or above the greatest (`stockOwnIterFrom_monotone_of_mem_Icc_least`,
`stockOwnIterFrom_antitone_of_mem_Icc_greatest`) and converges to them
(`stockOwnIterFrom_tendsto_least_of_mem_Icc`, `stockOwnIterFrom_tendsto_greatest_of_mem_Icc`);
when the fixed point is unique every real start converges to it
(`stockOwnIterFrom_tendsto_of_unique_of_arbitrary`, with zero-strength and zero-discount
corollaries `stockOwnIterFrom_zero_beta_tendsto_half_of_arbitrary`,
`stockOwnIterFrom_zero_discount_tendsto_logistic_of_arbitrary`). With exactly two fixed points
the extremes are explicit, the displacement sign on the open gap is trichotomic in both possible
regimes, and the basins are characterised exactly (`stockOwnExtremes_eq_of_two_fixedPoints`,
`stockOwnNext_sub_self_eq_neg_or_pos_of_two_fixedPoints`,
`stockOwnIterFrom_tendsto_iff_of_two_fixedPoints_of_neg`, `…_of_pos`,
`stockOwnIterFrom_basins_of_two_fixedPoints`).

`ParNegativeLimits.lean` (namespaces `…Constrained.ParHomotopy`, `…CandidatePolicyHomotopy`):
negative-infinite-strength limits of the finite Boltzmann laws. Affine scores `t * α + d`
converge actionwise as `t → −∞` to the residual-score Boltzmann law on the minimisers of `α`
(`tendsto_boltz_affine_atBot`, strict form `tendsto_boltz_affine_atBot_of_strict`), giving
`β_A → −∞` for `r > crit` and `β_P → −∞` for `r < crit + band`
(`tendsto_law_betaA_atBot`, `tendsto_law_betaP_atBot` and their `_of_strict` forms) and the
whole-policy limit of the softmax policy (`tendsto_softmaxPolicy_atBot_of_strict`).

`StockOwnFoldGammaRPeak.lean` (namespace `…OwnFixedPoint.FoldGammaRPeak`): one-sided
monotonicity of the fold thresholds at the loss-ratio peak. For `0 < S < c < 1` the relative
loss ratio `stockOwnLossRatio` strictly increases up to `lossPeakGamma S c` and strictly
decreases afterwards (`stockOwnLossRatio_strictMonoOn_lossPeak`,
`stockOwnLossRatio_strictAntiOn_lossPeak`); the upper fold threshold is strictly antitone on
the left of the peak and strictly monotone on the right
(`stockOwnFoldStrengthThreshold_strictAntiOn_lossPeak_left`,
`stockOwnFoldStrengthThreshold_strictMonoOn_lossPeak_right`), the lower one is strictly
monotone on the left and strictly antitone on the right, and the peak value is strictly
extremal (`stockOwnFoldStrengthThreshold_lossPeak_lt_of_ne`,
`stockOwnFoldLowerStrengthThreshold_lt_lossPeak_of_ne`).

`StockOwnFoldThresholdJointBoundaries.lean` (namespace
`…OwnFixedPoint.FoldThresholdJointBoundaries`): joint boundary limits of the explicit thresholds
on the slice `γh = 1`. Along the positive paths `γr = k * stockLossC ζ η` as `ζ → 0⁺` both
`γr` and `ζ` tend to zero but the normalised losses have limits that depend on `k`, so the lower
threshold has path-dependent limits at the corner and no common joint limit
(`stockOwnFoldLowerStrengthThreshold_path_limits_differ`,
`stockOwnFoldLowerStrengthThreshold_no_common_joint_limit`), with explicit path limits at `k = 3`
and `k = 8` and differing iterated limits
(`stockOwnFoldLowerStrengthThreshold_iterated_limits_differ`).

`AnyAggregationFibres.lean` (namespace `…Constrained.SwitchOwn.Aggregations`): fibre
classification for the "one is enough" own-reference equation. Equal endpoint capabilities give
the unique fixed point `1/2` at every strength (`anyFixedPoint_iff_half_of_eq`,
`existsUnique_anyFixedPoint_of_eq`, `anyFixedPoint_zero_iff`), the mixed orientations confine
every nonnegative-strength fixed point to the upper or lower half
(`half_le_of_anyFixedPoint_of_false_true`, `anyFixedPoint_le_half_of_true_false`), and the
bounded graph fibres coincide with the unrestricted ones in those regimes
(`mem_anyGraph_iff_of_false_true`, `mem_anyLowerGraph_iff_of_true_false`,
`anyGraph_eq_horizontal_of_eq`, `transferAnyFixedPoint_iff`).

`ParMiddleOwnBranch.lean` (namespace `…Constrained.ParOwnBranch`): further explicit
own-reference branches for the constrained family with active shortfall penalties.
`penaltyHighPoint` (high-weight region, continuations `2` and `0`, own reference
`1 + sigmoid (β_A + 1) / 2`), `penaltyLowPoint` (low-weight region, continuations `-1` and
`-2`, own reference `-1 + sigmoid (β_P + 1) / 2`) and the family `midPoint`/`midFamily` inside
the weight band with own reference `sigmoid (2 t) / 2` along `β_A = 2 t - 1`, `β_P = t`; each
comes with `_ok`, uniqueness, least/greatest characterisations, strict monotonicity of the
reference and connected graph/projection results (`penaltyHigh_ownLeast_iff`,
`penaltyLow_ownLeast_iff`, `mid_existsUnique`, `fst_penaltyHighGraph`,
`fst_penaltyLowGraph`), and `own_iff_pair_affine` reduces the two-action equation to a scalar
logistic equation.

`StockOwnFoldThresholdRates.lean` (namespace `…OwnFixedPoint.FoldThresholdRates`): ratio forms
of the thresholds. With the pure-loss ratio `q = stockHoldLoss / stockUseLoss`, the upper and
lower thresholds are the Möbius functions `log 2 * (1 ± √q)/(1 ∓ √q)`
(`stockOwnLossRatio`, `foldUpperRatio_eq_sqrt_ratio`, `foldLowerRatio_eq_sqrt_ratio`,
`stockOwnFoldStrengthThreshold_eq_lossRatio`, `stockOwnFoldLowerStrengthThreshold_eq_lossRatio`).

`ParPowerLawComparison.lean` (namespace `…Constrained.ParOwnBranch`): finite-strength comparison
of the pure-power Boltzmann law `powerChoice` with the constrained `Par` law on the high and low
two-action choice points: exact and strict comparisons of the probabilities and reference
fibres at every real strength (`highRef_powerOnly_compare`, `high_law_powerChoice_compare`,
`high_own_law_eq_powerChoice_iff`, `low_own_law_eq_powerChoice_true`).

`AnyAggregationExtrema.lean` (namespace `…Constrained.SwitchOwn.Aggregations`): extremal fixed
points for the max-of-two-affines aggregation: its fixed-point equation reduces to the
general-stop equation with the disjunction of the two endpoints
(`anyFixedPoint_iff_general_anyStop`), and the general-stop least and greatest fixed points
give `anyLeast`, `anyGreatest`, their monotonicity in strength and the value `1/2` when the
endpoints agree (`anyLeast_zero`, `anyLeast_eq_half_of_eq`, `anyLeast_mono_strength_of_false_true`).

`StockOwnMiddleCubicDiscriminant.lean` (namespace `…OwnFixedPoint.MiddleCubicDiscriminant`):
discriminant of the middle-regime own-loss cubic. For a monic cubic the discriminant
`monicCubicDiscriminant` is the product of squared pairwise root gaps
(`monicCubicDiscriminant_eq_root_product`) and is positive for three distinct roots
(`monicCubicDiscriminant_pos_of_three_distinct_roots`); at strength `2 log 2` it has an explicit
coefficient formula (`stockMiddleLossCubicDiscriminant_eq_coefficients`), equals the root-gap
products in the own loss and in the hold probability
(`stockMiddleLossCubicDiscriminant_eq_loss_root_product`,
`stockMiddleLossCubicDiscriminant_eq_probability_root_product`) and is strictly positive for
three distinct middle fixed points (`stockMiddleLossCubicDiscriminant_pos_of_three_distinct`).

`ParZeroStrength.lean` (namespace `…Constrained.ParOwnBranch`): the two zero-strength fibres of
the constrained equation. Scaling all three strengths to zero makes the law uniform and gives a
unique own reference (`withStrengthScale_zero_law`, `own_withStrengthScale_zero_iff`,
`existsUnique_own_withStrengthScale_zero`, `ownLeast_withStrengthScale_zero_iff`); scaling only
assistance and power keeps the shortfall penalty and leaves an explicit residual term
(`parScale_zero_net`, `own_parScale_zero_iff_of_shortfall_const`,
`own_parScale_zero_pair_affine_iff`). The two fibres agree at `highPoint` and `lowPoint`
(`high_zero_fibres_agree`, `low_zero_fibres_agree`) and differ at `penaltyHigh` and
`penaltyLow` (`penaltyHigh_zero_fibres_differ`, `penaltyLow_zero_fibres_differ`, with
`5/4 < penaltyHighRef 0` and `-3/4 < penaltyLowRef 0`).

`DualAggregation.lean` (namespace `…Constrained.SwitchOwn.Aggregations`): the min-of-two-affines
dual of the "one is enough" aggregation. `dualCapability` takes the minimum of the two affine
functions with the endpoint conjunction; it is continuous, its measure dominates the max and
single-capability measures (`dualCapability_le_anyCapability`, `anyMeasure_le_dualMeasure`,
`measure_le_dualMeasure`), and on the unit interval its fixed-point equation reduces to a
general-stop equation with the dual stop table (`dualFixedPoint_iff_general_dualStop`), giving
least and greatest fixed points (`dualLeast_fixedPoint`, `dualGreatest_fixedPoint`), zero and
equal-endpoint values (`dualFixedPoint_zero_iff`, `dualFixedPoint_iff_half_of_eq`) and the
strength comparisons.

`StockOwnFoldThresholdQuantitative.lean` (namespace `…OwnFixedPoint.FoldThresholdRates`):
explicit Lipschitz estimates for the fold thresholds from their Möbius ratio forms. Difference
formulas for the lower and upper Möbius functions (`foldLowerMobius_sub_eq`,
`foldUpperMobius_sub_eq`), an absolute bound for the lower one on the whole nonnegative
half-line (`abs_foldLowerMobius_sub_le`), an upper bound on a compact bound away from ratio one
(`abs_foldUpperMobius_sub_le`), the square-root Lipschitz estimate
`abs_sqrt_sub_le_div_two_sqrt`, and the resulting bounds for the thresholds in the square root
of the loss ratio (`abs_stockOwnFoldLowerStrengthThreshold_sub_le_sqrt_lossRatio`,
`abs_stockOwnFoldStrengthThreshold_sub_le_sqrt_lossRatio`) and in the loss ratio itself
(`abs_stockOwnFoldLowerStrengthThreshold_sub_le_lossRatio`,
`abs_stockOwnFoldStrengthThreshold_sub_le_lossRatio`).

`StockOwnMiddleCubicSeparation.lean` (namespace `…OwnFixedPoint.MiddleCubicDiscriminant`):
quantitative separation of the middle-regime cubic roots. A monic cubic with three ordered
roots has fixed derivative signs (`monicCubic_deriv_signs_of_three_ordered_roots`); its
discriminant is at most either adjacent gap squared times the fourth power of the interval
length (`monicCubicDiscriminant_le_adjacent_gap_sq_mul_interval_length_pow_four`), giving an
explicit lower bound on both adjacent gaps (`sqrt_monicCubicDiscriminant_div_interval_length_sq_le_adjacent_gaps`),
specialised to the own-loss cubic (`stockMiddleFixedPoint_sqrt_discriminant_div_le_min_loss_gap`)
and transported to the hold probabilities
(`stockMiddleFixedPoint_sqrt_discriminant_div_le_min_probability_gap`).

`DualAggregationBranches.lean` (namespace `…Constrained.SwitchOwn.Aggregations`): graphs and
connected branches for the dual aggregation. Both bounded dual graphs equal the graphs of the
general-stop equation for `dualStop` (`dualGraph_eq_general_dualStop`,
`dualLowerGraph_eq_general_dualStop`); the general connected-branch theorem gives a connected
component through `(0, 1/2)` projecting onto `Ici 0` (`dual_connectedBranch`, with the
orientation-specific component projections), and the fibre classification and equal-endpoint
constant-strength consequences follow through `dualLeast`/`dualGreatest`
(`dual_fst_connectedComponentIn_graph_of_false_true`, `half_le_of_dualFixedPoint_of_false_true`,
`dualFixedPoint_le_half_of_true_false`, `existsUnique_dualFixedPoint_of_eq`).

`ParZeroStrengthBridge.lean` (namespace `…Constrained.ParOwnBranch`): exact bridges between the
two zero-strength operations. A vanishing residual penalty makes `parScale 0` agree with
`withStrengthScale 0` (`parScale_zero_law_eq_of_penalty_eq_zero`,
`own_parScale_zero_iff_of_penalty_eq_zero`), and on an affine-present two-action menu the
converse criterion at a fully zeroed own reference is explicit: the residual-penalty fibre
agrees exactly when the penalty vanishes or the two shortfalls agree
(`own_parScale_zero_pair_affine_iff_of_full_zero`,
`own_parScale_zero_pair_affine_iff_of_full_zero_of_penalty_ne_zero`).

`AggregationDominance.lean` (namespace `…Constrained.SwitchOwn.Aggregations`): dominated
overseers collapse the max and min aggregations. If the first overseer's endpoint prevention
implies the second's at both actions, the first affine capability is at most the second on the
unit interval (`capability_le_secondCapability_of_endpoint_le`), the maximum aggregation
reduces to the second overseer and its minimum dual to the first
(`anyCapability_eq_secondCapability_of_endpoint_le`, `dualCapability_eq_capability_of_endpoint_le`,
with the measure identities), giving exact fixed-point and least/greatest identities
(`anyFixedPoint_iff_secondFixedPoint_of_endpoint_le`, `dualFixedPoint_iff_general_of_endpoint_le`,
`anyLeast_eq_generalLeast_secondStop_of_endpoint_le`,
`dualLeast_eq_generalLeast_of_endpoint_le`).

`StockOwnMiddleCubicLocalisation.lean` (namespace `…OwnFixedPoint.MiddleCubicLocalisation`):
critical-point localisation of the middle-regime cubic roots. The two critical points of a
monic cubic interlace its three ordered roots (`monicCubic_criticalPoints_interlace_of_three_ordered_roots`)
with fixed critical-value signs (`monicCubic_criticalValues_signs_of_three_ordered_roots`); at
strength `2 log 2` this yields explicit sign-change brackets in the own loss
(`stockMiddleFixedPoint_loss_critical_brackets`,
`stockMiddleFixedPoint_loss_signChange_brackets`, `stockMiddleFixedPoint_loss_signs_alternate`)
and, under the strictly antitone loss-to-probability map, in the hold probabilities
(`stockMiddleFixedPoint_probability_criticalPoints_interlace`,
`stockMiddleFixedPoint_probability_signChange_brackets`,
`stockMiddleFixedPoint_probability_middle_brackets`).

`StockOwnFoldThresholdBoundaryQuantitative.lean` (namespace
`…OwnFixedPoint.FoldThresholdRates`): quantitative estimates for the pure-loss ratio of the fold
thresholds. The ratio is written as a function of `S = stockLossS` and `c = stockLossC`
(`foldLossRatio`, `stockOwnLossRatio_eq_foldLossRatio`) with denominator positivity,
nonnegativity and the `< 1` bound, exact left/right difference formulas
(`foldLossRatio_sub_sub_left`, `foldLossRatio_sub_sub_right`), bracket positivity and sign
(`foldLossRatio_bracket_pos`, `foldLossRatio_bracket_le`), absolute difference bounds
(`abs_foldLossRatio_sub_le_of_left`, `abs_foldLossRatio_sub_le_of_right`,
`abs_foldLossRatio_sub_le`), the Möbius forms of the two thresholds (`foldUpperMobius`,
`foldLowerMobius`, `stockOwnFoldStrengthThreshold_eq_foldUpperMobius`,
`stockOwnFoldLowerStrengthThreshold_eq_foldLowerMobius`, `foldUpperMobius_div_eq`,
`foldLowerMobius_div_eq`), monotonicity in `S` and `c` and membership of the ratio in a box
(`foldLossRatio_mem_box`).

`ParBranchOrder.lean` (namespace `…Constrained.ParOwnBranch`): ordering of the explicit
constrained branches and residual zero-strength laws. `highRef` and `lowRef` are order
isomorphisms (`highRef_le_highRef_iff`, `lowRef_lt_lowRef_iff`), the penalty references are unit
shifts (`penaltyHighRef_eq_highRef_add_one`, `penaltyLowRef_eq_lowRef_add_one`) with order and
strict comparison criteria and the special values `5/4` and `-3/4`, `midRef` sits at `1/4` exactly
when `t = 0` and satisfies the reflection identities, the law-true probabilities and their
strict increase under penalty are explicit (`high_own_law_true`, `penaltyHigh_own_law_true`,
`high_own_law_true_lt_penaltyHigh_own_law_true`), and the residual zero-strength pair law has
half-line and sign criteria (`parScale_zero_law_pair_apply`,
`parScale_zero_present_lt_full_zero_iff`, `parScale_zero_present_eq_full_zero_iff`,
`own_parScale_zero_pair_affine_iff_of_full_zero_mul_eq_zero`).

`StockOwnFoldThresholdBoundaryRates.lean` (namespace `…OwnFixedPoint.FoldThresholdRates`):
explicit convergence rates for the boundary limits of the fold thresholds: a square-root error
bound relative to a positive limiting ratio (`abs_sqrt_sub_le_div_sqrt_right`), Möbius error
bounds (`abs_foldLowerMobius_sub_le_of_right_pos`, `abs_foldUpperMobius_sub_le_of_right_pos`),
stock-power estimates built on `1 − A^(−θ) ≤ θ (A − 1)` (`one_sub_stockLossC_le`,
`one_sub_stockLossS_le_gammah_pow`, `abs_stockLossS_sub_stockZetaInfPower_le`), the ratio
bounds for the ζ→∞ and γh→0⁺ regimes, and the four explicit rate theorems
(`abs_stockOwnFoldLowerStrengthThreshold_zeta_atTop_sub_limit_le`,
`abs_stockOwnFoldStrengthThreshold_zeta_atTop_sub_limit_le_of_one_lt`,
`abs_stockOwnFoldLowerStrengthThreshold_gammah_zero_right_sub_limit_le`,
`abs_stockOwnFoldStrengthThreshold_gammah_zero_right_sub_limit_le`, the last two with an
explicit `hγr : 0 ≤ γr` in the Möbius–radical identities).

`StockOwnSmallBetaNotNecessary.lean` (namespace `…OwnFixedPoint.SmallBetaNotNecessary`): the
small-strength uniqueness criteria are sufficient but not necessary. In the rational slice
`γh = ζ = η = 1`, `γr = 2` the own loss is `7/2` and the use loss `13/2` at `x = 1/2`, the fixed
point is `1/2` for every `β ≥ 0` and unique (`stockOwnFixedPoint_half_unique_unique_half_slice`,
`existsUnique_stockOwnFixedPoint_unique_half_slice`), while at strength `10 log 2` both explicit
small-strength sufficient criteria fail (`smallBeta_criterion_fails_unique_half_slice_ten_log_two`,
`smallBetaSoft_criterion_fails_unique_half_slice_ten_log_two`,
`smallBeta_criteria_not_necessary_unique_half_slice`).

`ParPenaltyPowerComparison.lean` (namespaces `…Constrained.ParOwnBranch` and
`…Constrained.SwitchOwn.Aggregations`): finite-strength pure-power comparisons on the
active-penalty branches. At `penaltyHighPoint` the constrained and power-only references are
ordered exactly by `2 β_P ≤ β_A + 1` (`penaltyHighRef_powerOnly_compare`,
`penaltyHighRef_powerOnly_strictCompare`, `penaltyHighRef_eq_powerOnly_iff`, with the equal-strength
threshold `t = 1`); at `penaltyLowPoint` the constrained reference and `true` probability strictly
exceed the pure-power ones at every finite strength (`penaltyLow_powerOnly_reference_lt_own`,
`penaltyLow_powerChoice_true_lt_own_law`, `penaltyLow_own_law_ne_powerChoice`); along `midFamily`
the two laws and reference fibres agree exactly (`mid_own_iff_powerOnly`,
`mid_own_law_eq_powerChoice`). At the middle pure-power reference the max and dual capabilities
collapse (`anyCapability_eq_parMidPowerOnly_of_endpoint_le`,
`dualCapability_eq_parMidPowerOnly_of_endpoint_le`,
`parMidPowerOnly_aggregation_fixedPoint_collapse`).

`StockOwnFoldThresholdGammahInfinityRates.lean` (namespace
`…OwnFixedPoint.FoldThresholdRates`): explicit large-γh convergence rates for both fold
thresholds. For `γh ≥ 1` one has `S ≤ γh^(−η)` (`stockLossS_le_gammah_rpow_neg_eta_of_one_le`),
the loss-ratio error is at most `γh^(−η)/γr` (`abs_foldLossRatio_stock_gammah_atTop_le`), the
Möbius–radical identities hold at the large-γh limit (`foldLowerMobius_gammah_atTop_eq_radical`,
`foldUpperMobius_gammah_atTop_eq_radical`), and the two rate theorems are
`abs_stockOwnFoldLowerStrengthThreshold_gammah_atTop_sub_limit_le` and
`abs_stockOwnFoldStrengthThreshold_gammah_atTop_sub_limit_le`.

`ParCrossLawPositiveStrength.lean` (namespaces `SafeAgents.SwitchOwnTopological` and
`…Constrained.SwitchOwn.Aggregations`): positive-strength cross-law consequences at the middle
`Par` pure-power branch. At a fixed point strictly below `1/2` the exponent gap is positive
(`delta_pos_of_fixedPoint_of_lt_half`), hence it is positive for the general, second-overseer,
maximum and dual equations at `midRef t` (`general_delta_pos_at_parMidPowerOnly`,
`second_delta_pos_at_parMidPowerOnly`, `any_delta_pos_at_parMidPowerOnly`,
`dual_delta_pos_at_parMidPowerOnly`), with the resulting brackets and the obstruction to
increasing-orientation or `false_true` fixed points at the middle reference
(`parMidPowerOnly_dual_bracket_of_generalFixedPoint`,
`not_generalFixedPoint_at_parMidPowerOnly_of_increasing`,
`not_anyFixedPoint_at_parMidPowerOnly_of_false_true`).

`StockOwnFoldThresholdEndpointRates.lean` (namespace `…OwnFixedPoint.FoldThresholdRates`):
explicit convergence rates at the remaining parameter boundaries: the small-`γr` blow-up
bounds (`abs_stockOwnFoldLowerStrengthThreshold_gammaR_zero_right_le`,
`stockOwnFoldStrengthThreshold_gammaR_zero_right_ge`), the large-`γr` `O(1/γr)` convergence to
the explicit limits (`abs_stockOwnFoldLowerStrengthThreshold_gammaR_atTop_sub_limit_le`,
`abs_stockOwnFoldStrengthThreshold_gammaR_atTop_sub_limit_le`), and the ratio estimates
`abs_foldLossRatio_sub_stockLossC_le`, `foldLossRatio_le_half_add_of_two_le`; the small-`η`
blow-ups live in `StockOwnFoldThresholdEtaZeroRates.lean`: the loss-ratio gap is linear in
`η`, giving a rate for the lower threshold tending to zero
(`abs_stockOwnFoldLowerStrengthThreshold_eta_zero_right_le`) and a lower bound for the
blow-up of the upper threshold (`stockOwnFoldStrengthThreshold_eta_zero_right_lower_bound`).

`StockOwnUniformThreshold.lean` (namespace `…OwnFixedPoint.ExactThreshold`): the sharp uniform
loss-ratio threshold in every regime. `limitLossRatio c = (1 − c)/c` is the limit of the
quadratic ratio at infinity, `uniformLossRatio S c` is `optimalLossRatio S c` for `S < c` and
`limitLossRatio c` for `c ≤ S` (`uniformLossRatio_eq_optimalLossRatio_of_lt`,
`uniformLossRatio_eq_limitLossRatio_of_ge`); for `c ≤ S` the ratio is strictly increasing with
that limit (`tendsto_quadraticLossRatio_atTop`), the bound `loss_gap_le_uniformLossRatio` is
sharp (`uniformLossRatio_le_of_forall`) and compares with the older sharp bound
(`uniformLossRatio_le_sharp`, `uniformLossRatio_eq_sharp_iff`).

`AnyAggregationContinuity.lean` (namespaces `SafeAgents.Constrained.SwitchOwn` and
`…Aggregations`): one-sided continuity of the extremal own-reference fixed points, totalised by
`1/2` below zero strength: for a nonpositive exponent gap the least selection is left-continuous
and the greatest right-continuous, for a nonnegative gap the roles reverse
(`continuousWithinAt_generalLeastTotal_left_of_nonpos`,
`continuousWithinAt_generalGreatestTotal_right_of_nonpos`,
`continuousWithinAt_anyLeastTotal_left_of_false_true`,
`continuousWithinAt_anyGreatestTotal_left_of_true_false`, and the equal-endpoint continuity
`continuousAt_anyLeastTotal_of_eq`).

`StockOwnMiddleCubicRootRegimes.lean` (namespace `…OwnFixedPoint.MiddleCubicRootRegimes`):
root regimes of the middle cubic. It factors as `L^2 (L − U) + V^2 (L − H)`, all real roots lie
strictly between `H` and `U` (`stockMiddleLossCubic_root_mem_Ioo`), and three ordered real roots
exist exactly when the discriminant is positive and the critical values have the alternating
signs (`stockMiddleLossCubic_three_ordered_roots_iff`,
`stockMiddleLossCubicDiscriminant_pos_iff_three_ordered_roots`,
`monicCubic_criticalValues_signs_of_discriminant_pos`).

`StockOwnFoldThresholdSharpenedRates.lean` (namespace `…OwnFixedPoint.FoldThresholdRates`):
sharpened boundary rates that retain the exact denominator factors discarded by the earlier
Möbius bounds (`foldLowerMobius_sub_ratio_eq`, `abs_foldLowerMobius_sub_le_of_right_pos_sharpened`,
`foldUpperMobius_sub_ratio_eq`, `abs_foldUpperMobius_sub_le_of_left_le_sharpened`), propagated to
the large-ζ and small-γh threshold rates
(`abs_stockOwnFoldLowerStrengthThreshold_zeta_atTop_sub_limit_le_sharpened`,
`abs_stockOwnFoldLowerStrengthThreshold_gammah_zero_right_sub_limit_le_sharpened`,
`abs_stockOwnFoldStrengthThreshold_zeta_atTop_sub_limit_le_of_one_lt_sharpened`,
`abs_stockOwnFoldStrengthThreshold_gammah_zero_right_sub_limit_le_sharpened`).

`StockOwnMiddleCubicComparativeStatics.lean` (namespace
`…OwnFixedPoint.MiddleCubicComparativeStatics`): comparative statics of the middle-cubic critical
points. They depend only on the pure use loss `U` and the tail loss `V`; increasing `U` moves the
lower critical point down and the upper one up (`monicCubicCriticalPoints_le_of_useLoss_le`,
`monicCubicCriticalPoints_lt_of_useLoss_lt`), increasing `V²` moves them towards each other
(`monicCubicCriticalPoints_le_of_useTail_sq_le`, `monicCubicCriticalPoints_lt_of_useTail_sq_lt`),
and the critical interval is nested in both cases
(`monicCubicCriticalInterval_subset_of_useLoss_le`,
`monicCubicCriticalInterval_subset_of_useTail_sq_le`).

`StockOwnLargeStrengthRates.lean` (namespace `…OwnFixedPoint.BetaBoundary`): explicit
exponential rates at large own-reference strength. With the large-strength gap
`stockOwnLargeStrengthGap` and the logistic complement bounds (`one_sub_stockLogistic_eq`,
`one_sub_stockLogistic_le_exp_neg`, `exp_neg_div_two_le_one_sub_stockLogistic`), every
fixed point, the least and the greatest satisfy two-sided exponential bounds on `1 − x`
(`one_sub_stockOwnFixedPoint_le_exp_neg`, `exp_neg_div_two_le_one_sub_stockOwnFixedPoint`,
`stockOwnFixedPoint_exp_bounds`, `stockOwnLeast_exp_bounds`, `stockOwnGreatest_exp_bounds`).

`ParPenaltyBranchFineStructure.lean` (namespace `…Constrained.ParOwnBranch`): first- and
second-order structure of the logistic sigmoid. The derivatives of `σ` and `σ(1 − σ)`
(`hasDerivAt_sigmoid_deriv`, `deriv_deriv_sigmoid`), the inflection point at `0`
(`sigmoid_eq_half_iff`, `deriv_deriv_sigmoid_eq_zero_iff`), the bound `deriv σ ≤ 1/4` with
equality exactly at `0` (`deriv_sigmoid_le_quarter`, `deriv_sigmoid_eq_quarter_iff`), the sign
of the second derivative (`deriv_deriv_sigmoid_pos_iff`, `deriv_deriv_sigmoid_neg_iff`), and
strict convexity on `Iic 0` and strict concavity on `Ici 0`
(`strictConvexOn_sigmoid_Iic_zero`, `strictConcaveOn_sigmoid_Ici_zero`).

`AggregationComparativeStatics.lean` (namespace `…SwitchOwnTopological.ComparativeStatics`):
pointwise comparison of monotone self-maps compares their least and greatest fixed points
(`lfp_eq_iff_of_le`, `lfp_lt_iff_of_le`, `gfp_eq_iff_of_le`, `gfp_lt_iff_of_le`); for the
scalar own-reference equation it defines the unit next map and its least and greatest fixed
points (`unitNext`, `least`, `greatest`) and proves exact equality and strict-inequality
criteria for the induced comparison of softmax maps, plus order-preservation under measure and
continuation comparisons (`least_lt_iff_of_next_le`, `greatest_lt_iff_of_next_le`,
`least_le_least_of_measure_le_of_continuation_le`,
`least_le_least_of_measure_le_of_continuation_ge`).

`StockOwnInvariantRegions.lean` (namespace `…OwnFixedPoint.InvariantRegions`): invariant regions
and orbit comparison for the stock own-reference map. Closed intervals between fixed points are
positively invariant for a monotone map (`mapsTo_Icc_of_monotoneOn_fixed_endpoints`,
`stockOwnNext_mapsTo_Icc_of_fixedPoints`, `stockOwnIterFrom_mem_Icc_of_fixedPoints`), and the
displacement interlacing sharpens the two sides of a middle fixed point to strictly invariant
regions (`stockOwnNext_lt_middle_of_lt_of_three_ordered_middleFixedPoint`,
`stockOwnIterFrom_lt_middle_of_lt_of_three_ordered_middleFixedPoint`, `…_gt_middle…`). Two
parameter tuples with pointwise ordered maps have ordered arbitrary-start orbits and limits
(`stockOwnIterFrom_le_of_next_le`, `stockOwnOrbitLimit_le_of_next_le`,
`stockOwnIterFrom_le_of_beta_le`, `stockOwnOrbitLimit_le_of_beta_le`).

`ParPenaltyBranchStrengthStatics.lean` (namespace `…Constrained.ParOwnBranch`): strength statics
and separation of the explicit `Par` branches. Each branch law-true probability is strictly
monotone in its own strength and its complementary probability strictly antitone
(`high_own_law_true_strictMono_betaA`, `penaltyHigh_own_law_true_strictMono_betaA`,
`low_own_law_true_strictMono_betaP`, `penaltyLow_own_law_true_strictMono_betaP`,
`mid_own_law_true_strictMono`, and the `_strictAnti` forms), each law is independent of the
irrelevant strength (`high_own_law_betaP_independent`, `low_own_law_betaA_independent`), and the
low, middle and high reference branches are uniformly separated
(`high_own_law_true_lt_penaltyHigh_own_law_true_iff`).

`StockOwnFoldThresholdEtaInfinityRates.lean` (namespace `…OwnFixedPoint.FoldThresholdRates`):
explicit large-`η` convergence rates for both fold thresholds. The stock loss ratio is bounded by
the sum of two powers with exponent `−η / ζ`
(`foldLossRatio_le_stockEtaLossRatioBound`, the explicit bounds `stockEtaLossRatioBound` and
its square root `stockEtaSqrtRatioBound` with `sqrt_foldLossRatio_stock_le_stockEtaSqrtRatioBound`
and `tendsto_stockEtaSqrtRatioBound_eta_atTop`, eventually at most `1 / 2`:
`eventually_stockEtaSqrtRatioBound_le_half`). The Möbius bounds then give
`|lower threshold − log 2| ≤ 2 (log 2) · stockEtaSqrtRatioBound`
(`abs_stockOwnFoldLowerStrengthThreshold_eta_atTop_sub_log_two_le`) and, once the bound is at most
`1 / 2`, `|upper threshold − log 2| ≤ 8 (log 2) · stockEtaSqrtRatioBound`
(`abs_stockOwnFoldStrengthThreshold_eta_atTop_sub_log_two_le_of_le_half`,
`eventually_abs_stockOwnFoldStrengthThreshold_eta_atTop_sub_log_two_le`).

`StrictAggregationDominance.lean` (namespace `…SwitchOwn.Aggregations`): strict separation and
uniqueness for dominated aggregations. On `Ioo 0 1`, componentwise endpoint dominance gives strict
capability separation exactly when an endpoint inequality is strict
(`capability_lt_secondCapability_iff_of_endpoint_le`,
`dualCapability_lt_anyCapability_iff_of_endpoint_le`); for `κ ≠ 0` and a capability above the floor
`ε`, strict capability order reverses into strict measure order
(`scalarMeasure_lt_of_capability_lt`, `secondMeasure_lt_measure_of_endpoint_lt`,
`anyMeasure_lt_dualMeasure_of_endpoint_lt`); the fixed-point collapses transport uniqueness in both
directions (`existsUnique_anyFixedPoint_iff_existsUnique_secondFixedPoint_of_endpoint_le`,
`existsUnique_dualFixedPoint_iff_existsUnique_general_of_endpoint_le`) and at nonnegative strength
uniqueness is equivalent to coincidence of the least and greatest fixed points
(`existsUnique_anyFixedPoint_iff_anyLeast_eq_anyGreatest`,
`existsUnique_dualFixedPoint_iff_dualLeast_eq_dualGreatest`); all of this is specialised to strict
cross-law inequalities at the middle `Par` pure-power reference
(`dualCapability_lt_anyCapability_at_parMidPowerOnly_iff`,
`secondMeasure_lt_measure_at_parMidPowerOnly_of_endpoint_lt`,
`anyMeasure_lt_dualMeasure_at_parMidPowerOnly_of_endpoint_lt`,
`anyMeasure_lt_measure_at_parMidPowerOnly_of_endpoint_lt`).

`StockOwnFoldThresholdLogarithmicRates.lean` (namespace `…OwnFixedPoint.FoldThresholdRates`):
sharper large-`ζ` boundary rates with the logarithmic constant instead of `A − 1`. For `A ≥ 1`,
`0 ≤ θ` one has `1 − A^(−θ) ≤ θ log A` (`one_sub_rpow_neg_le_mul_log`), with the matching quotient
bound (`mul_log_div_one_add_mul_log_le_one_sub_rpow_neg`), applied to `stockLossC` and `stockLossS`
(`one_sub_stockLossC_le_log`, `abs_stockLossC_sub_one_le_log`, `one_sub_stockLossS_le_log`,
`abs_stockLossS_sub_stockZetaInfPower_le_log`), giving the large-`ζ` loss-ratio bound with constant
`log 2` (`abs_foldLossRatio_stock_zeta_atTop_le_log`) and sharper error bounds for the lower
threshold and, in the regime `1 < γh`, the upper threshold
(`abs_stockOwnFoldLowerStrengthThreshold_zeta_atTop_sub_limit_le_log`,
`abs_stockOwnFoldStrengthThreshold_zeta_atTop_sub_limit_le_of_one_lt_log`). The second-order
normalised bound `|(1 − A^(−θ))/θ − log A| ≤ θ (log A)²`
(`abs_one_sub_rpow_neg_div_sub_log_le`), the exact first-order limit
(`tendsto_one_sub_rpow_neg_div_log`), and `log 2 < 1` (`foldRates_log_two_lt_one`) show that the
new constant is exact and strictly better than the earlier `1`.

`StockOwnFoldThresholdZetaZeroRates.lean` (namespace `…OwnFixedPoint.FoldThresholdRates`): explicit
`ζ → 0⁺` convergence rates for both fold thresholds. With the small-`ζ` ratio constant
`foldZetaZeroRatioBound γr = (1 + γr + γr²)/(γr + γr²)` (`foldZetaZeroRatioBound_pos`), when
`stockStartCount γh ζ ≥ 3/2` both pure powers are at most `(3/2)^(−η/ζ)`
(`stockLossS_le_three_halves_of_startCount_ge`, `stockLossC_le_three_halves`) so the loss ratio is
at most `foldZetaZeroRatioBound γr · (3/2)^(−η/ζ)` (`foldLossRatio_le_of_powers_le`,
`foldLossRatio_stock_zeta_zero_right_le`). The Möbius expressions at ratio zero are within
`2 L √q` and `4 L √q` of `L` (`abs_foldLowerMobius_sub_self_le`,
`abs_foldUpperMobius_sub_self_le`), giving explicit bounds on `|lower − log 2|` and (once the ratio
bound is at most `1/4`) `|upper − log 2|`
(`abs_stockOwnFoldLowerStrengthThreshold_zeta_zero_right_sub_log_two_le`,
`abs_stockOwnFoldStrengthThreshold_zeta_zero_right_sub_log_two_le`), and since
`(3/2)^(−η/ζ) → 0` (`tendsto_three_halves_rpow_neg_eta_div_zero_right`) the bounds hold eventually
in `ζ → 0⁺` (`eventually_abs_stockOwnFoldLowerStrengthThreshold_zeta_zero_right_sub_log_two_le`,
`eventually_abs_stockOwnFoldStrengthThreshold_zeta_zero_right_sub_log_two_le`).

`StockOwnInvariantTails.lean` (namespace `…OwnFixedPoint.InvariantTails`): tail invariance for the
stock own-reference iteration. Iterating `m + n` steps is iterating the `m`-step iterate for `n`
more (`stockOwnIterFrom_add`); once an orbit is in the closed interval between two fixed points it
stays there for all later times (`stockOwnIterFrom_mem_Icc_of_le_of_mem_fixedPoints`), so the
least-to-greatest interval traps every orbit started in it (`stockOwnIterFrom_mem_Icc_extremes`),
and in the three-middle-fixed-point regime the strict sides of the middle fixed point remain
strictly invariant after any entrance time
(`stockOwnIterFrom_lt_middle_of_le_of_lt_of_three_ordered_middleFixedPoint`,
`stockOwnIterFrom_gt_middle_of_le_of_gt_of_three_ordered_middleFixedPoint`).

`ParBranchOrderRefinements.lean` (namespace `…Constrained.ParOwnBranch`): universal ordering and
quantitative gaps of the five explicit `Par` reference branches. Every low reference (penalised or
not) lies below every high reference, with a gap of more than `3/2`
(`lowRef_lt_highRef`, `lowRef_lt_penaltyHighRef`, `penaltyLowRef_lt_highRef`,
`penaltyLowRef_lt_penaltyHighRef`, `three_halves_lt_highRef_sub_lowRef`,
`three_halves_lt_penaltyHighRef_sub_penaltyLowRef`); every high reference exceeds every middle
reference by more than `1/2`, and every middle reference exceeds every low reference by more than
`1/2` (`one_half_lt_highRef_sub_midRef`, `one_half_lt_midRef_sub_lowRef`). The opposite-parameter
sums `highRef a + lowRef b` and `midRef s + midRef t` are below, equal to or above `1/2` exactly
according as the parameter sum is negative, zero or positive (`highRef_add_lowRef_lt_half_iff`,
`highRef_add_lowRef_eq_half_iff`, `half_lt_highRef_add_lowRef_iff`,
`midRef_add_midRef_lt_half_iff`, `midRef_add_midRef_eq_half_iff`,
`half_lt_midRef_add_midRef_iff`).

`StockOwnEnvelopeIntervals.lean` (namespace `…OwnFixedPoint.EnvelopeIntervals`): finite-time endpoint
envelopes for the stock own-reference iteration. At every finite time the iterations from `1/2`
and `1` bracket the iteration from any physical initial point
(`stockOwnIterFrom_mem_endpointEnvelope`), with the lower endpoint never exceeding the upper
(`stockOwnIterHalf_le_stockOwnIterOne`). Every endpoint-envelope interval is positively invariant
(`stockOwnNext_mapsTo_endpointEnvelope`), so an orbit entering it remains there forever
(`stockOwnIterFrom_mem_endpointEnvelope_of_mem`) and every physical orbit enters the `n`th envelope
at time `n` (`stockOwnIterFrom_mem_endpointEnvelope_of_le`); the envelopes are nested
(`endpointEnvelope_subset_of_le`) and every fixed point lies in every envelope
(`fixedPoint_mem_endpointEnvelope`). The width bounds the distance between any two physical orbits
and between an orbit and a fixed point (`dist_stockOwnIterFrom_le_endpointEnvelope_width`,
`dist_stockOwnIterFrom_fixedPoint_le_endpointEnvelope_width`), and tends to the greatest-minus-least
fixed-point gap (`tendsto_endpointEnvelope_width`), hence to `0` in the unique-fixed-point regime
without any contraction hypothesis (`tendsto_endpointEnvelope_width_of_unique`).

`ParBranchCollapseRefinements.lean` (namespaces `…Constrained.ParOwnBranch` and
`…SwitchOwn.Aggregations`): penalty-branch gaps and uniqueness after aggregation collapse.
Penalised high exceeds middle and middle exceeds penalised low by more than `1/2`
(`one_half_lt_penaltyHighRef_sub_midRef`, `one_half_lt_midRef_sub_penaltyLowRef`), the mixed
gaps `highRef − penaltyLowRef` and `penaltyHighRef − lowRef` exceed `3/2`
(`three_halves_lt_highRef_sub_penaltyLowRef`, `three_halves_lt_penaltyHighRef_sub_lowRef`), and
the penalised opposite-parameter sum signs hold
(`penaltyHighRef_add_penaltyLowRef_lt_half_iff`, `penaltyHighRef_add_penaltyLowRef_eq_half_iff`,
`half_lt_penaltyHighRef_add_penaltyLowRef_iff`). At nonnegative strength uniqueness is equivalent
to coincidence of the least and greatest fixed points for the general, second-overseer,
maximum-aggregation and minimum-dual equations
(`existsUnique_generalFixedPoint_iff_generalLeast_eq_generalGreatest`,
`existsUnique_secondFixedPoint_iff_generalLeast_secondStop_eq_generalGreatest_secondStop`,
`existsUnique_anyFixedPoint_iff_generalLeast_secondStop_eq_generalGreatest_secondStop`,
`existsUnique_dualFixedPoint_iff_generalLeast_eq_generalGreatest`).

`StockOwnFoldThresholdSecondOrder.lean` (namespace `…OwnFixedPoint.FoldThresholdRates`): exact
second-order expansions of the two Möbius threshold maps in the loss ratio, with the displayed
quadratic remainders (`foldLowerMobius_sub_eq_linear_add_quadratic`,
`foldUpperMobius_sub_eq_linear_add_quadratic`), explicit remainder bounds
(`abs_foldLowerMobius_secondOrder_remainder_le`, `abs_foldUpperMobius_secondOrder_remainder_le`)
and refinements given an error in the ratio
(`abs_foldLowerMobius_secondOrder_remainder_le_of_error`,
`abs_foldUpperMobius_secondOrder_remainder_le_of_error`).

`ParStrictFixedPointSeparation.lean` (namespace `…SwitchOwn.Aggregations`): strict separation of
fixed-point fibres at the middle `Par` reference. Equal second-overseer endpoint capabilities give
the fixed point `1/2` only (`secondFixedPoint_iff_half_of_secondCan_eq`); at the middle `Par`
power reference and positive strength, strict endpoint dominance makes the general and
second-overseer fibres disjoint
(`not_generalFixedPoint_and_secondFixedPoint_at_parMidPowerOnly_of_endpoint_lt`), and with the
aggregation collapses the same holds for general and maximum, minimum-dual and second, and
minimum-dual and maximum (`not_generalFixedPoint_and_anyFixedPoint_at_parMidPowerOnly_of_endpoint_lt`,
`not_dualFixedPoint_and_secondFixedPoint_at_parMidPowerOnly_of_endpoint_lt`,
`not_dualFixedPoint_and_anyFixedPoint_at_parMidPowerOnly_of_endpoint_lt`).

`StockOwnFoldThresholdGammaRSecondOrder.lean` (namespace `…OwnFixedPoint.FoldThresholdRates`):
second-order expansion of the pure-loss ratio at the large-`γr` boundary,
`foldLossRatio S c r = c + (S − c)/r + (c (1 − S) r − S (S − c))/(r (S + r + r²))`
(`foldLossRatio_gammaR_secondOrder`), with explicit quadratic remainder bound
`|foldLossRatio S c r − c − (S − c)/r| ≤ (c (1 − S) + S |S − c|)/r²`
(`abs_foldLossRatio_gammaR_secondOrder_remainder_le`), together with two-sided upper-Möbius
quadratic remainder bounds on `q ≤ q₁ < 1`
(`abs_foldUpperMobius_secondOrder_remainder_le_of_le`,
`abs_foldUpperMobius_secondOrder_remainder_le_of_le_of_error`).

`StockOwnOrbitCauchyRates.lean` (namespace `…OwnFixedPoint.Contraction`): quantitative comparison
of own-reference orbits. Two unit-interval orbits separate at most geometrically
(`dist_stockOwnIterFrom_pair_le`, `dist_stockOwnIterFrom_pair_le_pow`), consecutive displacements
decay geometrically from the observable initial step (`dist_stockOwnIterFrom_succ_le`), and strict
contraction makes every unit-interval orbit Cauchy without selecting a fixed point in advance
(`cauchySeq_stockOwnIterFrom_of_contraction_lt_one`).

`StockOwnUniformDynamics.lean` (namespace `…OwnFixedPoint.UniformDynamics`): uniform dynamics in
the unique-fixed-point regime. From the endpoint-envelope width bound and its zero limit, one
time threshold works for every physical initial point
(`exists_stockOwnIterFrom_dist_lt_of_unique`), the arbitrary-start iteration converges uniformly on
`Icc 1/2 1` to the least fixed point (`tendstoUniformlyOn_stockOwnIterFrom_of_unique`), and after
one step it converges uniformly over all real initial points
(`tendstoUniformly_stockOwnIterFrom_succ_of_unique`), without any contraction hypothesis.

`ParAggregationBranchConsequences.lean` (namespaces `…SwitchOwnTopological` and
`…SwitchOwn.Aggregations`): fixed-point localisation at the explicit `Par` references and strict
extrema. Every scalar own-reference fixed point lies strictly between zero and one, so none of the
four outer explicit `Par` references (`highRef`, `lowRef`, `penaltyHighRef`, `penaltyLowRef`) can
be a fixed point (`not_scalarFixedPoint_at_highRef`, `not_scalarFixedPoint_at_lowRef`,
`not_scalarFixedPoint_at_penaltyHighRef`, `not_scalarFixedPoint_at_penaltyLowRef`); a fixed point
at any of the five explicit references must be the middle one
(`eq_midRef_of_fixedPoint_of_explicitParRef`, `explicitParRef_fixedPoint_localization`). At the
middle `Par` power reference, strict endpoint dominance separates the least and greatest fixed
points of the dominated and dominating aggregation laws, not just their fixed-point predicates
(`not_generalOrDual_and_secondOrAny_at_parMidPowerOnly_of_endpoint_lt`,
`not_generalExtremum_and_anyExtremum_at_parMidPowerOnly_of_endpoint_lt`,
`not_dualExtremum_and_anyExtremum_at_parMidPowerOnly_of_endpoint_lt`,
`not_generalExtremum_and_secondExtremum_at_parMidPowerOnly_of_endpoint_lt`,
`not_dualExtremum_and_secondExtremum_at_parMidPowerOnly_of_endpoint_lt`).

`StockOwnFoldThresholdGammaRThresholdSecondOrder.lean` (namespace
`…OwnFixedPoint.FoldThresholdRates`): threshold-level second-order expansions at large `γr`.
Combining the exact second-order loss-ratio expansion with the quadratic Möbius remainder bounds
gives map-level bounds (`abs_foldLowerMobius_comp_gammaR_secondOrder_le`,
`abs_foldUpperMobius_comp_gammaR_secondOrder_le`) and hence explicit bounds on both fold
thresholds after subtracting their first-order `1/γr` terms: for `γr ≥ 1` the lower threshold is
within an explicit constant over `γr²` of
`log 2 (1 − √c)/(1 + √c) + log 2 (S − c)/(γr √c (1 + √c)²)`
(`abs_stockOwnFoldLowerStrengthThreshold_gammaR_secondOrder_le`), and for `γr ≥ 2` the upper
threshold is within an explicit constant over `γr²` of
`log 2 (1 + √c)/(1 − √c) − log 2 (S − c)/(γr √c (1 − √c)²)`
(`abs_stockOwnFoldStrengthThreshold_gammaR_secondOrder_le`).

`StockOwnFoldThresholdZetaZeroSecondOrder.lean` (namespace `…OwnFixedPoint.FoldThresholdRates`):
second-order expansions at the small-`ζ` boundary. About ratio zero the two Möbius maps have exact
expansions `foldLowerMobius L q − L + 2 L √q = 2 L q/(1 + √q)` and
`foldUpperMobius L q − L − 2 L √q = 2 L q/(1 − √q)` (`foldLowerMobius_zero_secondOrder`,
`foldUpperMobius_zero_secondOrder`), with remainder bounds `2 L q` and `4 L q` on `q ≤ 1/4`
(`abs_foldLowerMobius_zero_secondOrder_le`, `abs_foldUpperMobius_zero_secondOrder_le`). At the
threshold level both fold thresholds are within `2 log 2 · q` and `4 log 2 · q` of their linear
`√q` expansions (`abs_stockOwnFoldLowerStrengthThreshold_zeta_zero_secondOrder_le`,
`abs_stockOwnFoldStrengthThreshold_zeta_zero_secondOrder_le`), and with the merged small-`ζ` ratio
bound the remainder is at most a constant times `(3/2)^(−η/ζ)`
(`abs_stockOwnFoldLowerStrengthThreshold_zeta_zero_right_secondOrder_le`,
`abs_stockOwnFoldStrengthThreshold_zeta_zero_right_secondOrder_le`).

`ParCrossBranchSymmetry.lean` (namespace `…Constrained.ParOwnBranch`): mixed-branch symmetry laws
for the explicit `Par` references. For the mixed high/low pair the sum is below, equal to or above
`1/2` according as the shifted parameter sum `a + b + 1` is negative, zero or positive
(`highRef_add_penaltyLowRef_lt_half_iff`, `highRef_add_penaltyLowRef_eq_half_iff`,
`half_lt_highRef_add_penaltyLowRef_iff`); for the mixed penalty-high/low pair the same threshold
holds with `a + b` (`penaltyHighRef_add_lowRef_lt_half_iff`,
`penaltyHighRef_add_lowRef_eq_half_iff`, `half_lt_penaltyHighRef_add_lowRef_iff`). The high/middle
and penalty-high/middle sums are compared with `3/2`
(`highRef_add_midRef_lt_three_halves_iff`, `highRef_add_midRef_eq_three_halves_iff`,
`three_halves_lt_highRef_add_midRef_iff`, `penaltyHighRef_add_midRef_lt_three_halves_iff`,
`penaltyHighRef_add_midRef_eq_three_halves_iff`,
`three_halves_lt_penaltyHighRef_add_midRef_iff`), and the middle/low and middle/penalty-low sums
with `−1/2` (`midRef_add_lowRef_lt_neg_half_iff`, `midRef_add_lowRef_eq_neg_half_iff`,
`neg_half_lt_midRef_add_lowRef_iff`, `midRef_add_penaltyLowRef_lt_neg_half_iff`,
`midRef_add_penaltyLowRef_eq_neg_half_iff`, `neg_half_lt_midRef_add_penaltyLowRef_iff`).

`StockOwnFoldThresholdGammahZeroSecondOrder.lean` (namespace
`…OwnFixedPoint.FoldThresholdRates`): second-order fold-threshold expansions at the small `γh`
boundary. The exact expansion of the pure-loss ratio in its first stock power
(`foldLossRatio_sub_eq_linear_sub_quadratic`), its quadratic remainder bound
(`abs_foldLossRatio_secondOrder_remainder_le_of_left`) and the quadratic Möbius bounds
(`abs_foldLowerMobius_sub_linear_sub_le`, `abs_foldUpperMobius_sub_linear_sub_le`) compose to
explicit bounds on both fold thresholds after subtracting their first-order terms in the stock-power
defect `stockLossS − 1`, with the remaining error at most a constant times `(γh^ζ)^2`
(`abs_stockOwnFoldLowerStrengthThreshold_gammah_zero_right_secondOrder_le`,
`abs_stockOwnFoldStrengthThreshold_gammah_zero_right_secondOrder_le`).

`StockOwnMiddleCubicRootComparativeStatics.lean` (namespace
`…OwnFixedPoint.MiddleCubicRootComparativeStatics`): comparative statics of the three roots in the
constant term. Lowering the constant term of a monic cubic with three ordered real roots moves the
smallest and largest roots strictly upward and the middle root strictly downward
(`monicCubic_ordered_roots_lt_of_constantTerm_lt`), via root factorisation and critical-point
interlacing. For the middle-regime loss cubic `L³ − U L² + V² L − H V²` increasing the hold loss
`H` with `U` and `V` fixed moves the smallest and largest loss roots strictly upward and the middle
loss root strictly downward (`middleLossCubic_ordered_roots_lt_of_holdLoss_lt`).

`ParBranchDifferenceRefinements.lean` (namespace `…Constrained.ParOwnBranch`): exact difference
thresholds for the explicit `Par` references. The high/low, penalty-high/penalty-low,
high/penalty-low and penalty-high/low differences cross `2` exactly by the corresponding
sigmoid-argument comparison (`highRef_sub_lowRef_lt_two_iff`, `highRef_sub_lowRef_eq_two_iff`,
`two_lt_highRef_sub_lowRef_iff`, `penaltyHighRef_sub_penaltyLowRef_lt_two_iff`,
`penaltyHighRef_sub_penaltyLowRef_eq_two_iff`, `two_lt_penaltyHighRef_sub_penaltyLowRef_iff`,
`highRef_sub_penaltyLowRef_lt_two_iff`, `highRef_sub_penaltyLowRef_eq_two_iff`,
`two_lt_highRef_sub_penaltyLowRef_iff`, `penaltyHighRef_sub_lowRef_lt_two_iff`,
`penaltyHighRef_sub_lowRef_eq_two_iff`, `two_lt_penaltyHighRef_sub_lowRef_iff`); the high/middle,
penalty-high/middle, middle/low and middle/penalty-low differences cross `1` in the same way
(`highRef_sub_midRef_lt_one_iff`, `highRef_sub_midRef_eq_one_iff`, `one_lt_highRef_sub_midRef_iff`,
`penaltyHighRef_sub_midRef_lt_one_iff`, `penaltyHighRef_sub_midRef_eq_one_iff`,
`one_lt_penaltyHighRef_sub_midRef_iff`, `midRef_sub_lowRef_lt_one_iff`,
`midRef_sub_lowRef_eq_one_iff`, `one_lt_midRef_sub_lowRef_iff`,
`midRef_sub_penaltyLowRef_lt_one_iff`, `midRef_sub_penaltyLowRef_eq_one_iff`,
`one_lt_midRef_sub_penaltyLowRef_iff`).

`ParStrictFixedPointSeparationBelowHalf.lean` (namespace `…SwitchOwn.Aggregations`): strict
aggregation separation at every `x < 1/2`, generalising the `midRef`-only results. In the
increasing orientation no positive-strength general fixed point lies below `1/2`, with unit-interval
bounds taken from the fixed point itself (`not_generalFixedPoint_of_lt_half_of_increasing`), and
endpoint-dominance collapses give the four pairwise separation theorems
(`not_generalFixedPoint_and_secondFixedPoint_of_lt_half_of_endpoint_lt`,
`not_generalFixedPoint_and_anyFixedPoint_of_lt_half_of_endpoint_lt`,
`not_dualFixedPoint_and_secondFixedPoint_of_lt_half_of_endpoint_lt`,
`not_dualFixedPoint_and_anyFixedPoint_of_lt_half_of_endpoint_lt`) and the unified class-separation
result (`not_generalOrDual_and_secondOrAny_of_lt_half_of_endpoint_lt`).

`StockOwnFoldThresholdGammahInfinitySecondOrder.lean` (namespace
`…OwnFixedPoint.FoldThresholdRates`): second-order fold-threshold expansions at large `γh`. The
upper-Möbius bound on the fixed ratio box (`abs_foldUpperMobius_sub_linear_sub_le_of_le`) and the
quadratic expansion of the loss ratio give explicit threshold-level expansions for the lower and
upper fold thresholds as `γh → ∞`
(`abs_stockOwnFoldLowerStrengthThreshold_gammah_atTop_secondOrder_le`,
`abs_stockOwnFoldStrengthThreshold_gammah_atTop_secondOrder_le`), subtracting the `S = 0` limit and
the exact first-order term in `stockLossS`, with remainder at most a constant times `γh^(−2η)`.

`StockOwnFoldThresholdZetaInfinitySecondOrder.lean` (namespace
`…OwnFixedPoint.FoldThresholdRates`): threshold-level second-order expansions at large `ζ`. After
subtracting the linear term in the exact pure-loss-ratio defect, the remaining error of both fold
thresholds is bounded by an explicit constant times
`((1/γr + γr/(1 + γr)) · (η/ζ))²`: for the lower threshold in all positive parameters
(`abs_stockOwnFoldLowerStrengthThreshold_zeta_atTop_secondOrder_le`) and for the upper threshold in
the nondegenerate regime `1 < γh` (`abs_stockOwnFoldStrengthThreshold_zeta_atTop_secondOrder_le_of_one_lt`).

`StockOwnFoldThresholdExplicitNineFourteenths.lean` (namespace `…FoldExplicitInstances`): an
explicit rational fold-threshold instance. In the slice `γh = 3`, `ζ = η = 1`, `γr = 9/14` both
pure losses are rational squares (`stockHoldLoss_three_one_nine_fourteenths_one`,
`stockUseLoss_three_one_nine_fourteenths_one` and their square roots), the upper and lower
zero-discriminant strengths have exact closed forms
(`stockOwnFoldStrengthThreshold_three_one_nine_fourteenths_one`,
`stockOwnFoldLowerStrengthThreshold_three_one_nine_fourteenths_one`), the fold quadratic factors as
explicit double-root quadratics (`stockOwnFoldQuad_three_one_nine_fourteenths_one_upper`,
`stockOwnFoldQuad_three_one_nine_fourteenths_one_lower`), the discriminants and roots are
computed (`stockOwnFoldDiscriminant_three_one_nine_fourteenths_one_upper`,
`stockOwnFoldDiscriminant_three_one_nine_fourteenths_one_lower`,
`stockOwnFold_roots_three_one_nine_fourteenths_one_upper`), and no middle fold exists below the
threshold (`not_exists_stockOwnMiddleFold_three_one_nine_fourteenths_one_of_lt`).

`DualAggregationContinuity.lean` (namespace `…SwitchOwn.Aggregations`): one-sided continuity of
extreme fixed points for the min-of-two-affines dual aggregation. The least/greatest dual fixed
points are totalised by `1/2` at negative strength (`dualLeastTotal`, `dualGreatestTotal`,
`dualLeastTotal_of_nonneg`, `dualGreatestTotal_of_nonneg`), the dual stop signs are
`dualStop_delta_nonpos_of_false_true` and `dualStop_delta_nonneg_of_true_false`, and the
one-sided selection regularity transports: `continuousWithinAt_dualLeastTotal_left_of_false_true`,
`continuousWithinAt_dualGreatestTotal_right_of_false_true`,
`continuousWithinAt_dualLeastTotal_right_of_true_false`,
`continuousWithinAt_dualGreatestTotal_left_of_true_false`, with equality at equal endpoints
(`dualLeastTotal_eq_half_of_eq`, `dualGreatestTotal_eq_half_of_eq`) and continuity there
(`continuousAt_dualLeastTotal_of_eq`, `continuousAt_dualGreatestTotal_of_eq`).

`LossRatioExplicitSharpness.lean` (namespace `…ExplicitLossRatioSharpness`): an explicit tightness
witness for the exact uniform loss-ratio bound. At `S = 1/2`, `c = 7/8` the loss-ratio peak is
exactly at `γ = 1` (`lossPeakGamma_one_half_seven_eighths`), the optimal and uniform loss ratios are
both `1/3` (`optimalLossRatio_one_half_seven_eighths`, `uniformLossRatio_one_half_seven_eighths`,
`quadraticLossRatio_one_half_seven_eighths_one`), the loss gap is at most `1/3` with equality
exactly at `γ = 1` (`optimalLossRatio_sub_gap_one_half_seven_eighths`,
`loss_gap_le_one_third_one_half_seven_eighths`,
`loss_gap_eq_one_third_iff_one_half_seven_eighths`), and `1/3` is the least constant valid for all
`γ` (`one_third_le_of_forall_loss_gap_bound_one_half_seven_eighths`).

`StockOwnFoldThresholdGammaRZeroSecondOrder.lean` (namespace `…OwnFixedPoint.FoldThresholdRates`):
second-order fold-threshold expansions at the small `γr` boundary. The pure-loss ratio has an exact
second-order expansion about `r = 0` (`foldLossRatio_gammaR_zero_secondOrder`) with explicit
remainder (`abs_foldLossRatio_gammaR_zero_secondOrder_remainder_le`,
`abs_foldLossRatio_sub_one_gammaR_zero_le`), composed with the Möbius maps
(`abs_foldLowerMobius_gammaR_zero_secondOrder_le`, `foldUpperMobius_gammaR_zero_reciprocal_eq`,
`abs_mul_foldUpperMobius_gammaR_zero_sub_le`,
`abs_mul_foldUpperMobius_foldLossRatio_gammaR_zero_sub_le`,
`abs_mul_foldUpperMobius_foldLossRatio_gammaR_zero_sub_le_simplified`) to give threshold-level
bounds: the lower threshold has a second-order expansion
(`abs_stockOwnFoldLowerStrengthThreshold_gammaR_zero_secondOrder_le`) and the product `γr` times the
upper threshold does too (`abs_mul_stockOwnFoldStrengthThreshold_gammaR_zero_secondOrder_le`).

`ParStrictFixedPointSeparationAboveHalf.lean` (namespaces `…SwitchOwnTopological` and
`…SwitchOwn.Aggregations`): strict aggregation separation at every point above `1/2`. At positive
strength a general fixed point strictly above `1/2` has strictly negative exponent gap
(`delta_neg_of_fixedPoint_of_gt_half`), no such fixed point exists in the decreasing orientation
(`not_generalFixedPoint_of_gt_half_of_decreasing`), and strict endpoint dominance separates the
general/second, general/any, dual/second and dual/any fibres at every `x > 1/2`
(`not_generalFixedPoint_and_secondFixedPoint_of_gt_half_of_endpoint_lt`,
`not_generalFixedPoint_and_anyFixedPoint_of_gt_half_of_endpoint_lt`,
`not_dualFixedPoint_and_secondFixedPoint_of_gt_half_of_endpoint_lt`,
`not_dualFixedPoint_and_anyFixedPoint_of_gt_half_of_endpoint_lt`) with the unified class-separation
statement `not_generalOrDual_and_secondOrAny_of_gt_half_of_endpoint_lt`.

`StockOwnTrappingRefinements.lean` (namespace `…OwnFixedPoint.TrappingRefinements`): refined
trapping regions for the stock own-reference iteration. The intersection of a fixed-point interval
with a finite-time endpoint envelope is positively invariant
(`stockOwnNext_mapsTo_fixedPoint_endpointEnvelope_inter`), so an orbit entering the intersection
stays in it forever (`stockOwnIterFrom_mem_fixedPoint_endpointEnvelope_inter`,
`stockOwnIterFrom_mem_fixedPoint_endpointEnvelope_inter_of_le`); in the unique-fixed-point regime
every pair of physical orbits collapses uniformly (`exists_stockOwnIterFrom_pair_dist_lt_of_unique`).

`ParReferenceInflection.lean` (namespace `…Constrained.ParOwnBranch`): inflection structure of the
explicit `Par` reference branches. Transporting the sigmoid convexity/concavity through the affine
changes of variable and value gives strict convexity on `Iic 0` and strict concavity on `Ici 0` for
the unpenalised and middle branches (`strictConvexOn_highRef_Iic_zero`,
`strictConcaveOn_highRef_Ici_zero`, `strictConvexOn_lowRef_Iic_zero`,
`strictConcaveOn_lowRef_Ici_zero`, `strictConvexOn_midRef_Iic_zero`,
`strictConcaveOn_midRef_Ici_zero`), with inflection at `−1` for the penalised branches
(`strictConvexOn_penaltyHighRef_Iic_neg_one`, `strictConcaveOn_penaltyHighRef_Ici_neg_one`,
`strictConvexOn_penaltyLowRef_Iic_neg_one`, `strictConcaveOn_penaltyLowRef_Ici_neg_one`).

`StockOwnMiddleCubicSecondOrderStatics.lean` (namespace `…MiddleCubicSecondOrderStatics`):
second-order statics of the middle-cubic critical points. On the nonnegative critical-discriminant
branch (`criticalCoefficientDomain_eq_Iic`) the lower critical point is strictly convex and the
upper one strictly concave in the linear coefficient
(`strictConvexOn_monicCubicLowerCriticalPoint`, `strictConcaveOn_monicCubicUpperCriticalPoint`,
`convexOn_monicCubicLowerCriticalPoint`, `concaveOn_monicCubicUpperCriticalPoint`), with explicit
midpoint second-order inequalities (`monicCubicLowerCriticalPoint_midpoint_second_order_lt`,
`monicCubicUpperCriticalPoint_midpoint_second_order_lt`).

`ParTotalAggregationCollapse.lean` (namespace `…SwitchOwn.Aggregations`): endpoint-dominance collapse
of the totalised aggregation extrema for every real strength. Under endpoint dominance the totalised
least and greatest maximum-aggregation fixed points equal those of the second overseer
(`anyLeastTotal_eq_generalLeastTotal_secondStop_of_endpoint_le`,
`anyGreatestTotal_eq_generalGreatestTotal_secondStop_of_endpoint_le`) and the totalised dual extrema
equal the general ones (`dualLeastTotal_eq_generalLeastTotal_of_endpoint_le`,
`dualGreatestTotal_eq_generalGreatestTotal_of_endpoint_le`); below zero both sides reduce to `1/2`.

`ExplicitBoundaryLossRatioSharpness.lean` (namespace `…ExplicitBoundaryLossRatioSharpness`): an
explicit asymptotic sharpness witness on the loss-ratio boundary. At `S = c = 1/2` the limit and
uniform loss ratios are both `1` (`limitLossRatio_one_half`, `uniformLossRatio_half_half`), the
quadratic loss ratio is strictly below `1` at every finite nonnegative `γ` and comes arbitrarily
close (`quadraticLossRatio_half_half`, `one_sub_quadraticLossRatio_half_half`,
`quadraticLossRatio_half_half_lt_one`, `exists_quadraticLossRatio_half_half_gt`), so `1` is the
least constant valid for all `γ` (`loss_gap_lt_one_half_half`,
`one_le_of_forall_loss_gap_bound_half_half`); the same calculation applies to the stock losses in
the slice `γh = ζ = η = 1` (`stockLossS_one_one_one`, `stockLossC_one_one_boundary`,
`stockOwnLossRatio_one_one_one`, `stockOwnLossRatio_one_one_one_lt_one`,
`exists_stockOwnLossRatio_one_one_one_gt`, `one_le_of_forall_stockLoss_bound_one_one_one`).

`StockOwnFoldLowerSensitivity.lean` (namespace `…FoldLowerSensitivity`): comparative statics of
the lower own-reference fold threshold. Since the upper and lower thresholds have product
`(log 2)²`, every upper comparison reverses to a lower one
(`stockOwnFoldLowerStrengthThreshold_le_of_upper_le_general`,
`stockOwnFoldLowerStrengthThreshold_lt_of_upper_lt_general`,
`stockOwnFoldLowerStrengthThreshold_le_of_lossRatio_le`,
`stockOwnFoldLowerStrengthThreshold_lt_of_lossRatio_lt`,
`stockOwnFoldLowerStrengthThreshold_le_of_powers_le`), giving lower-threshold statics in `γh`, `η`
and `ζ` (`stockOwnFoldLowerStrengthThreshold_le_of_gammah_le`,
`stockOwnFoldLowerStrengthThreshold_le_of_eta_le`,
`stockOwnFoldLowerStrengthThreshold_le_of_zeta_le`) and strict/equality/iff refinements in `γr`
under `c ≤ S` (`stockOwnFoldLowerStrengthThreshold_le_of_gammar_le_of_lossC_le_lossS`,
`stockOwnFoldLowerStrengthThreshold_lt_of_gammar_lt_of_lossC_le_lossS`,
`stockOwnFoldLowerStrengthThreshold_eq_iff_of_gammar_le_of_lossC_le_lossS`,
`stockOwnFoldLowerStrengthThreshold_lt_iff_of_gammar_le_of_lossC_le_lossS`).

`StockOwnMiddleCubicRootSecondOrder.lean` (namespace `…MiddleCubicRootSecondOrder`): algebraic tools
for second-order root statics of the monic cubic: the fixed part `monicCubicFixedPart` and its chord
identity (`monicCubicEval_eq_fixedPart_add`, `monicCubicFixedPart_eq_neg_of_eval_eq_zero`,
`monicCubicFixedPart_chord`, `monicCubicEval_chord`), the critical-point sums
(`three_mul_monicCubicLowerCriticalPoint_add`, `three_mul_monicCubicUpperCriticalPoint_add`) and
sign-based root-ordering lemmas (`leastRoot_lt_of_eval_pos`, `greatestRoot_gt_of_eval_neg`,
`middleRoot_gt_of_eval_pos`, `middleRoot_lt_of_eval_neg`).

`LossRatioExplicitSharpnessEight.lean` (namespace `…ExplicitLossRatioSharpnessEight`): an explicit
sharp loss-ratio witness in the `γh = 8`, `ζ = η = 1` unit slice (`S = 1/9`, `c = 1/2`). The peak
is at `γr = 2/3` with sharp ratio `2` (`lossPeakGamma_one_ninth_one_half`,
`optimalLossRatio_one_ninth_one_half`, `uniformLossRatio_one_ninth_one_half`), the loss gap is at
most `2` for every real `γ` with equality exactly at `2/3`, and `2` is the least uniform constant
(`loss_gap_le_two_one_ninth_one_half`, `loss_gap_eq_two_iff_one_ninth_one_half`,
`two_le_of_forall_loss_gap_bound_one_ninth_one_half`), with the stock-slice analogues
(`stockOwnLossRatio_eight_one_one`, `stockUseLoss_sub_stockHoldLoss_le_two_eight_one_one`,
`stockUseLoss_sub_stockHoldLoss_eq_two_eight_one_two_thirds`,
`stockUseLoss_sub_stockHoldLoss_eq_two_iff_eight_one_one`,
`two_le_of_forall_stockLoss_bound_eight_one_one`) and the `β = 2 log 2` uniqueness statement
(`smallBeta_uniform_criterion_iff_eight`, `existsUnique_stockOwnFixedPoint_eight_two_log_two`).

`StockOwnMiddleCubicRootCurvature.lean` (namespace `…MiddleCubicRootCurvature`): curvature of
ordered monic-cubic roots in the constant term. With `IsOrderedRootTriple` and the chord identity,
the critical-point interlacing determines the chord-bracket sign (`chordBracket_neg_of_nonpos`,
`chordBracket_pos_of_nonneg`, `monicCubicEval_chord_pos_of_bracket_neg`,
`monicCubicEval_chord_neg_of_bracket_pos`) and the roots are located relative to the chord
(`leastRoot_lt_chord`, `chord_lt_greatestRoot`, `chord_lt_middleRoot_of_le`,
`middleRoot_lt_chord_of_ge`). Hence the outer roots are strictly convex/concave and the middle root
has the stated curvature on either side of `−A/3` (`strictConvexOn_leastRoot`,
`strictConcaveOn_greatestRoot`, `strictConcaveOn_middleRoot_of_le`,
`strictConvexOn_middleRoot_of_ge`), with midpoint second-order inequalities
(`leastRoot_midpoint_second_order_lt`, `greatestRoot_midpoint_second_order_lt`,
`middleRoot_midpoint_second_order_lt_of_le`, `middleRoot_midpoint_second_order_lt_of_ge`).

`StockOwnBasinComparativeStatics.lean` (namespace `…BasinComparativeStatics`): comparative statics
of own-reference basins inside the physical interval `[1/2, 1]` (`stockOwnBasin`). The three-fixed-
point basin characterisation turns an order between two middle fixed points into inclusions of the
left and right basins (`stockOwnBasin_subset_left_of_beta_le_of_middle_ge`,
`stockOwnBasin_subset_right_of_beta_le_of_middle_ge`,
`stockOwnBasin_ssubset_left_of_beta_le_of_middle_lt`,
`stockOwnBasin_ssubset_right_of_beta_le_of_middle_lt`), with convergence from any point of a middle
window (`stockOwnIterFrom_tendsto_of_mem_middle_window`).

`StockOwnMiddleCubicRootGapStatics.lean` (namespace `…MiddleCubicRootGapStatics`): comparative
statics and curvature of the adjacent root gaps of the monic cubic in the constant term. Increasing
the constant term strictly increases the lower adjacent gap and strictly decreases the upper one
(`monicCubic_ordered_root_gaps_lt_of_constantTerm_lt`) and therefore strictly increases the gap
ratio (`monicCubic_ordered_rootGapRatio_lt_of_constantTerm_lt`); the merged root-curvature lemmas
give strict concavity of the lower gap below the inflection point and of the upper gap above it
(`lowerRootGap_chord_lt_of_le`, `upperRootGap_chord_lt_of_ge`). For the middle-regime loss cubic,
increasing the hold loss strictly decreases the lower adjacent loss-root gap and strictly increases
the upper one (`middleLossCubic_ordered_root_gaps_lt_of_holdLoss_lt`) and strictly decreases the gap
ratio (`middleLossCubic_ordered_rootGapRatio_lt_of_holdLoss_lt`).

`ParReferenceInflectionMidpoint.lean` (namespace `SafeAgents.Constrained.ParOwnBranch`): strict
two-point midpoint Jensen bounds at every explicit `Par` reference inflection. Each reference is
strictly convex on its left half-line and strictly concave on its right half-line, with the
penalised branches turning at `−1` instead of `0`; the midpoint of two distinct points of the
convex side lies strictly below the average of the endpoint values and on the concave side strictly
above it, for the high, low and middle references (`highRef_midpoint_lt_average_of_nonpos`,
`average_lt_highRef_midpoint_of_nonneg`, `lowRef_midpoint_lt_average_of_nonpos`,
`average_lt_lowRef_midpoint_of_nonneg`, `midRef_midpoint_lt_average_of_nonpos`,
`average_lt_midRef_midpoint_of_nonneg`) and the two penalised references
(`penaltyHighRef_midpoint_lt_average_of_le_neg_one`,
`average_lt_penaltyHighRef_midpoint_of_neg_one_le`,
`penaltyLowRef_midpoint_lt_average_of_le_neg_one`,
`average_lt_penaltyLowRef_midpoint_of_neg_one_le`).

`ParTotalAggregationSeparation.lean` (namespace `SafeAgents.Constrained.SwitchOwn.Aggregations`):
separation of the totalised extrema at the middle reference. Strict endpoint dominance (both
endpoint comparisons `≤`, at least one strict) prevents a totalised general, minimum-dual or
second-overseer extremum from coinciding with the middle reference together with a totalised
maximum-aggregation extremum
(`not_generalExtremumTotal_and_anyExtremumTotal_at_parMidPowerOnly_of_endpoint_lt`,
`not_dualExtremumTotal_and_anyExtremumTotal_at_parMidPowerOnly_of_endpoint_lt`,
`not_generalExtremumTotal_and_secondExtremumTotal_at_parMidPowerOnly_of_endpoint_lt`,
`not_dualExtremumTotal_and_secondExtremumTotal_at_parMidPowerOnly_of_endpoint_lt`). At negative
strength all eight totalised extrema default to `1/2` and hence differ from every explicit `Par`
reference (`totalisedExtrema_ne_explicitParRef_of_strength_neg`).

`ParTotalAggregationOffHalf.lean` (namespace `SafeAgents.Constrained.SwitchOwn.Aggregations`):
separation of the totalised extrema away from one half. Combining the merged below-half and
above-half fixed-point separation gives the fibre separation at every point `x ≠ 1/2`
(`not_generalFixedPoint_and_anyFixedPoint_of_ne_half_of_endpoint_lt`,
`not_dualFixedPoint_and_anyFixedPoint_of_ne_half_of_endpoint_lt`,
`not_generalOrDual_and_secondOrAny_of_ne_half_of_endpoint_lt`), and the merged fixed-point
lemmas transport each to the four totalised extremum pairs at positive strength
(`not_generalExtremumTotal_and_anyExtremumTotal_of_ne_half_of_endpoint_lt`,
`not_dualExtremumTotal_and_anyExtremumTotal_of_ne_half_of_endpoint_lt`,
`not_generalExtremumTotal_and_secondExtremumTotal_of_ne_half_of_endpoint_lt`,
`not_dualExtremumTotal_and_secondExtremumTotal_of_ne_half_of_endpoint_lt`), the second-overseer
statements through the totalised collapse identities.

`StockOwnFoldThresholdUniformBoxSecondOrder.lean` (namespace `…FoldThresholdRates`): second-order
Möbius bounds with one constant on a whole ratio box. With the explicit box constants
`foldLowerSecondOrderBoxConst` and `foldUpperSecondOrderBoxConst` (defined from `|L|`, `qmin`,
`qmax` only), the pointwise second-order coefficients are bounded by them
(`foldLowerSecondOrder_coefficient_le_box`, `foldUpperSecondOrder_coefficient_le_box`), and hence
the lower-Möbius remainder is bounded uniformly over `q, q₀ ∈ [qmin, qmax]` with `qmin > 0`
(`abs_foldLowerMobius_secondOrder_remainder_le_uniform_box`) and the upper-Möbius remainder
uniformly on the one-sided range `q ≤ q₀` with `qmin > 0` and `qmax < 1`
(`abs_foldUpperMobius_secondOrder_remainder_le_uniform_box`).

`StockOwnMiddleCubicTotalGapCurvature.lean` (namespace `…MiddleCubicTotalGapCurvature`): curvature
of the total spread of ordered monic-cubic roots in the constant term. The total spread `w - u`
is the sum of the two adjacent gaps (`totalRootGap_eq_adjacent_gaps`) and, by the merged outer-root
chord inequalities, is strictly concave: at a strict convex combination of two constant terms the
spread of the interpolated triple exceeds the combination of the endpoint spreads
(`totalRootGap_chord_lt`), without any inflection-side hypothesis on the middle root; hence the
spread branch is strictly concave on any convex parameter set carrying ordered root triples
(`strictConcaveOn_totalRootGap`), with the midpoint second-difference form
(`totalRootGap_midpoint_second_order_lt`).

`LossRatioExplicitSharpnessFiveEighths.lean` (namespace `…ExplicitLossRatioSharpnessFiveEighths`):
a finite-attainment sharpness witness for the uniform loss ratio at `S = 1/4`, `c = 5/8`. The
positive stationary point is exactly `γ = 1` (`lossPeakGamma_one_quarter_five_eighths`), the
optimal and uniform loss ratios are both one (`optimalLossRatio_one_quarter_five_eighths`,
`uniformLossRatio_one_quarter_five_eighths`), the quadratic loss ratio attains one at the peak
(`quadraticLossRatio_one_quarter_five_eighths_one`), the exact square defect is
`(1/4)(γ − 1)^2` (`optimalLossRatio_sub_gap_one_quarter_five_eighths`), giving the unit bound
(`loss_gap_le_one_one_quarter_five_eighths`), equality exactly at `γ = 1`
(`loss_gap_eq_one_iff_one_quarter_five_eighths`), strictness away from it
(`loss_gap_lt_one_of_ne_one_one_quarter_five_eighths`), and no smaller uniform constant
(`one_le_of_forall_loss_gap_bound_one_quarter_five_eighths`).

`ParTotalAggregationLocalization.lean` (namespace `SafeAgents.Constrained.SwitchOwn.Aggregations`):
all-strength localisation of the totalised extrema at the explicit `Par` references. At every real
strength, if any of the eight totalised extrema equals one of the five explicit references then that
reference is the middle one (`explicitParRef_totalisedExtremum_localization`): for nonnegative
strength the merged fixed-point localisation is transported through the `*_of_nonneg` and
`*_fixedPoint` lemmas, and for negative strength all totalised extrema default to `1/2`; in
particular no totalised extremum equals any of the four outer, including the two penalised,
references at any real strength (`totalisedExtrema_ne_outerParRef`).

`ParAggregationRigidity.lean` (namespaces `SafeAgents.Constrained.SwitchOwn.Aggregations` and
`SafeAgents.Constrained.ParOwnBranch`): totalised aggregation rigidity and remaining `Par`
cross-branch comparisons. At nonpositive strength each of the six totalised extrema is `1/2`
(`generalLeastTotal_eq_half_of_nonpos`, `generalGreatestTotal_eq_half_of_nonpos`,
`anyLeastTotal_eq_half_of_nonpos`, `anyGreatestTotal_eq_half_of_nonpos`,
`dualLeastTotal_eq_half_of_nonpos`, `dualGreatestTotal_eq_half_of_nonpos`,
`allTotalisedExtrema_eq_half_of_nonpos`). Under strict endpoint dominance any equality between a
totalised general (or minimum-dual) extremum and a totalised maximum-aggregation (or
second-overseer) extremum forces the common value to be `1/2`, at every real strength
(`generalExtremumTotal_eq_anyExtremumTotal_imp_eq_half_of_endpoint_lt`,
`dualExtremumTotal_eq_anyExtremumTotal_imp_eq_half_of_endpoint_lt`,
`generalExtremumTotal_eq_secondExtremumTotal_imp_eq_half_of_endpoint_lt`,
`dualExtremumTotal_eq_secondExtremumTotal_imp_eq_half_of_endpoint_lt`). The file also records the
sigmoid-sum comparisons (`sigmoid_add_lt_one_iff`, `sigmoid_add_eq_one_iff`,
`one_lt_sigmoid_add_iff`), the same-sign reference sum signs
(`highRef_add_highRef_lt_five_halves_iff`, `highRef_add_highRef_eq_five_halves_iff`,
`five_halves_lt_highRef_add_highRef_iff`, the penalised and mixed partners, and the low-sum
negative counterparts around `−3/2`), and the exact strength thresholds comparing the
own-reference law of `true` across the five explicit branches
(`high_own_law_true_lt_low_own_law_true_iff`,
`high_own_law_true_lt_mid_own_law_true_iff`,
`high_own_law_true_lt_penaltyLow_own_law_true_iff`,
`low_own_law_true_lt_mid_own_law_true_iff`,
`low_own_law_true_lt_penaltyHigh_own_law_true_iff`,
`mid_own_law_true_lt_penaltyHigh_own_law_true_iff`,
`mid_own_law_true_lt_penaltyLow_own_law_true_iff`,
`penaltyHigh_own_law_true_lt_penaltyLow_own_law_true_iff`).

`StockOwnFoldThresholdUniformBoxHigherOrder.lean` (namespace `…FoldThresholdRates`): higher-order
and two-sided uniform bounds on the fold-threshold Möbius maps. The difference of each Möbius map
is split into its linear and quadratic terms plus an explicit cubic remainder
(`foldLowerMobius_sub_eq_linear_quadratic_add_cubic`,
`foldUpperMobius_sub_eq_linear_quadratic_add_cubic`); the box constants are nonnegative
(`foldLowerSecondOrderBoxConst_nonneg`, `foldUpperSecondOrderBoxConst_nonneg`,
`foldUpperTwoSidedSecondOrderBoxConst_nonneg`), and the one-sided hypothesis `q ≤ q₀` of the
upper-map box estimate is removed at the cost of the larger explicit constant
`foldUpperTwoSidedSecondOrderBoxConst`
(`abs_foldUpperMobius_secondOrder_remainder_le_uniform_box_twoSided`), with error-form variants of
the lower, upper and two-sided estimates
(`abs_foldLowerMobius_secondOrder_remainder_le_uniform_box_of_error`,
`abs_foldUpperMobius_secondOrder_remainder_le_uniform_box_of_error`,
`abs_foldUpperMobius_secondOrder_remainder_le_uniform_box_twoSided_of_error`).

`LossRatioExplicitSharpnessTwoThirds.lean` (namespace `…ExplicitLossRatioSharpnessTwoThirds`):
equality refinements for the exact optimal quadratic loss ratio and a second rational sharpness
witness. For `0 < S < c < 1` the defect of the optimal quadratic loss ratio is a positive multiple
of a square, so equality in its uniform bound holds exactly at the positive stationary point
`lossPeakGamma S c` (`loss_gap_eq_optimalLossRatio_iff`) and is strict elsewhere
(`loss_gap_lt_optimalLossRatio_of_ne`). At `S = 2/3`, `c = 5/6` the peak is `γ = 2`
(`lossPeakGamma_two_thirds_five_sixths`), the optimal and uniform loss ratios are `1/4`
(`optimalLossRatio_two_thirds_five_sixths`, `uniformLossRatio_two_thirds_five_sixths`), the
quadratic loss ratio attains `1/4` at `γ = 2`
(`quadraticLossRatio_two_thirds_five_sixths_two`), the exact defect is `(1/24)(γ − 2)^2`
(`optimalLossRatio_sub_gap_two_thirds_five_sixths`), giving the quarter bound
(`loss_gap_le_one_quarter_two_thirds_five_sixths`), equality exactly at `γ = 2`
(`loss_gap_eq_one_quarter_iff_two_thirds_five_sixths`), strictness elsewhere
(`loss_gap_lt_one_quarter_of_ne_two_two_thirds_five_sixths`) and sharpness of `1/4`
(`one_quarter_le_of_forall_loss_gap_bound_two_thirds_five_sixths`).

`ParAggregationCrossClassRegimes.lean` (namespace `SafeAgents.Constrained.SwitchOwn.Aggregations`):
cross-class constant regimes at the middle `Par` reference. At positive strength, under strict
endpoint dominance, a general fixed point at `midRef t` forces the maximum aggregation and the
second overseer into their constant regime, so both pairs of extrema equal `1/2`
(`anyExtrema_eq_half_of_generalFixedPoint_at_parMidPowerOnly_of_endpoint_lt`,
`anyExtremaTotal_eq_half_of_generalFixedPoint_at_parMidPowerOnly_of_endpoint_lt`); dually a
second-overseer, maximum-aggregation or minimum-dual fixed point at `midRef t` forces the general
and minimum-dual extrema to `1/2`
(`generalExtrema_eq_half_of_secondFixedPoint_at_parMidPowerOnly_of_endpoint_lt`,
`generalExtremaTotal_eq_half_of_secondFixedPoint_at_parMidPowerOnly_of_endpoint_lt`,
`generalExtrema_eq_half_of_anyFixedPoint_at_parMidPowerOnly_of_endpoint_lt`,
`generalExtremaTotal_eq_half_of_anyFixedPoint_at_parMidPowerOnly_of_endpoint_lt`,
`anyExtrema_eq_half_of_dualFixedPoint_at_parMidPowerOnly_of_endpoint_lt`,
`anyExtremaTotal_eq_half_of_dualFixedPoint_at_parMidPowerOnly_of_endpoint_lt`). Hence a general
fixed point at `midRef t` puts every maximum/second totalised extremum strictly above that
reference (`midRef_lt_anyExtremaTotal_of_generalFixedPoint_at_parMidPowerOnly_of_endpoint_lt`) and
a second-overseer fixed point puts every general/dual totalised extremum strictly above it
(`midRef_lt_generalExtremaTotal_of_secondFixedPoint_at_parMidPowerOnly_of_endpoint_lt`).

`LossRatioExplicitSharpnessTwoFifths.lean` (namespace `…ExplicitLossRatioSharpnessTwoFifths`): a
third rational sharpness witness for the uniform loss ratio, at `S = 2/5`, `c = 4/5`. The positive
stationary point is `γ = 1` (`lossPeakGamma_two_fifths_four_fifths`), the optimal and uniform loss
ratios are `1/2` (`optimalLossRatio_two_fifths_four_fifths`,
`uniformLossRatio_two_fifths_four_fifths`), the quadratic loss ratio attains `1/2` at the peak
(`quadraticLossRatio_two_fifths_four_fifths_one`), the exact defect is `(1/5)(γ − 1)^2`
(`optimalLossRatio_sub_gap_two_fifths_four_fifths`), giving the half bound
(`loss_gap_le_one_half_two_fifths_four_fifths`), equality exactly at `γ = 1`
(`loss_gap_eq_one_half_iff_two_fifths_four_fifths`), strictness elsewhere
(`loss_gap_lt_one_half_of_ne_one_two_fifths_four_fifths`) and sharpness of `1/2`
(`one_half_le_of_forall_loss_gap_bound_two_fifths_four_fifths`).

`ParAggregationGlobalRegimes.lean` (namespace `SafeAgents.Constrained.SwitchOwn.Aggregations`):
the global constant-regime alternative under strict endpoint dominance. A finite Boolean argument
shows that componentwise dominance with one strict inequality forces equal general endpoint
capabilities or equal second-overseer endpoint capabilities
(`firstCan_eq_or_secondCan_eq_of_endpoint_lt`); equal general endpoint capabilities make both
totalised general extrema `1/2` at every real strength
(`generalExtremaTotal_eq_half_of_firstCan_eq`), and transporting through the merged dual and
second-overseer collapse identities gives that at least one whole cross-class family of totalised
extrema — general and minimum-dual, or maximum-aggregation and second-overseer — is constant at
`1/2` at every real strength (`generalDualOrAnySecondExtremaTotal_eq_half_of_endpoint_lt`).

`MiddleCubicThirdOrderStatics.lean` (namespace `…MiddleCubicThirdOrderStatics`): third-order
statics of the middle-cubic critical points in the linear coefficient. On the positive
critical-discriminant domain the critical points are smooth
(`contDiffAt_monicCubicLowerCriticalPoint`, `contDiffAt_monicCubicUpperCriticalPoint`), and the
iterated-derivative chain rule applied to the affine discriminant gives closed-form third
derivatives (`deriv_criticalDiscriminant`, `iteratedDeriv_two_criticalDiscriminant`,
`iteratedDeriv_three_criticalDiscriminant`, `iteratedDeriv_three_rpow_half`,
`iteratedDeriv_three_sqrt_criticalDiscriminant`,
`iteratedDeriv_three_monicCubicLowerCriticalPoint`,
`iteratedDeriv_three_monicCubicUpperCriticalPoint`); the lower critical point has strictly positive
third derivative and the upper strictly negative one
(`iteratedDeriv_three_monicCubicLowerCriticalPoint_pos`,
`iteratedDeriv_three_monicCubicUpperCriticalPoint_neg`).

`ExplicitLossRatioSharpnessOneThird.lean` (namespace `…ExplicitLossRatioSharpnessOneThird`): an
explicit asymptotic sharpness witness in the strict `c < S` regime. In the slice `γh = 1/3`,
`ζ = η = 1` the losses are `S = 3/4` and `c = 1/2`
(`stockLossS_one_third_one_one`, `stockLossC_one_one_one_third`), the quadratic loss ratio is
`(γ + 2γ²)/(3 + 3γ + 2γ²)` with defect `(3 + 2γ)/(3 + 3γ + 2γ²)`
(`quadraticLossRatio_three_quarters_one_half`,
`one_sub_quadraticLossRatio_three_quarters_one_half`), strictly below `1` at every finite
nonnegative `γ` (`quadraticLossRatio_three_quarters_one_half_lt_one`), and the choice `γ = 1/ε`
comes within `ε` of `1` (`exists_quadraticLossRatio_three_quarters_one_half_gt`). The limiting and
uniform ratios are both `1` (`limitLossRatio_one_half_one_third`,
`uniformLossRatio_three_quarters_one_half`), the unit bound is strict and sharp
(`loss_gap_lt_one_three_quarters_one_half`,
`one_le_of_forall_loss_gap_bound_three_quarters_one_half`); the stock losses in the slice reduce to
the quadratic ones (`stockOwnLossRatio_one_third_one_one`,
`stockOwnLossRatio_one_third_one_one_closed`, `stockOwnLossRatio_one_third_one_one_lt_one`,
`exists_stockOwnLossRatio_one_third_one_one_gt`,
`stockUseLoss_sub_stockHoldLoss_lt_one_third_one_one`,
`one_le_of_forall_stockLoss_bound_one_third_one_one`), the small-strength criterion is
`β ≤ 4 log 2` (`smallBeta_uniform_criterion_iff_one_third`), and at `β = 4 log 2` every nonnegative
discount fibre in the slice has a unique own-reference fixed point
(`existsUnique_stockOwnFixedPoint_one_third_four_log_two`).

`ParCrossBranchFalseLaws.lean` (namespace `SafeAgents.Constrained.ParOwnBranch`): the ten
complementary cross-branch laws for the probability of `false`. Since
`1 − σ x < 1 − σ y ↔ y < x` (`one_sub_sigmoid_lt_one_sub_sigmoid_iff`), the merged false-probability
formulas give the exact pairwise thresholds between the five explicit `Par` branches
(`high_own_law_false_lt_low_own_law_false_iff`, `high_own_law_false_lt_mid_own_law_false_iff`,
`high_own_law_false_lt_penaltyLow_own_law_false_iff`,
`low_own_law_false_lt_mid_own_law_false_iff`,
`low_own_law_false_lt_penaltyHigh_own_law_false_iff`,
`mid_own_law_false_lt_penaltyHigh_own_law_false_iff`,
`mid_own_law_false_lt_penaltyLow_own_law_false_iff`,
`penaltyHigh_own_law_false_lt_penaltyLow_own_law_false_iff`,
`high_own_law_false_lt_penaltyHigh_own_law_false_iff`,
`low_own_law_false_lt_penaltyLow_own_law_false_iff`).

`StockOwnBasinBoundaries.lean` (namespace `…BasinBoundaries`): exact own-reference basin
boundaries across independent parameter tuples. In the three-middle-fixed-point regime with ordered
middle fixed points `x < y < z`, the physical basins are exactly `Ico (1/2) y` for the left
attractor, `{y}` for the repelling middle fixed point and `Ioc y 1` for the right attractor
(`stockOwnBasin_left_eq_of_three_ordered_middleFixedPoint`,
`stockOwnBasin_middle_eq_of_three_ordered_middleFixedPoint`,
`stockOwnBasin_right_eq_of_three_ordered_middleFixedPoint`). For two completely independent
parameter tuples, `y₂ ≤ y₁` gives the left-basin inclusion and right-basin reverse inclusion
(`stockOwnBasin_subset_left_of_middle_ge`, `stockOwnBasin_subset_right_of_middle_ge`); strict
`y₂ < y₁` gives strict inclusions with explicit boundary witnesses
(`stockOwnBasin_ssubset_left_of_middle_lt`, `stockOwnBasin_ssubset_right_of_middle_lt`), and
between ordered boundaries the old orbit converges to the old left attractor while the new orbit
converges to the new middle boundary at its endpoint and otherwise to the new right attractor
(`stockOwnIterFrom_tendsto_of_mem_middle_window_across`).

`ExplicitLossRatioTightness.lean` (namespace `…ExplicitLossRatioTightness`): explicit tightness
witnesses in the limiting loss-ratio regime `0 < c ≤ S < 1`. With the positive scale
`lossRatioTightnessScale` and the explicit discount `lossRatioTightnessGamma S c ε`, the exact
defect is `((1 − c) S + (S − c) γ) / (c (S(1 + γ) + c γ²))`
(`limitLossRatio_sub_quadraticLossRatio_eq`), is at most `scale / γ` for `γ ≥ 1`
(`limitLossRatio_sub_quadraticLossRatio_le_scale_div`), and the explicit discount comes within `ε`
of the limiting ratio (`limitLossRatio_sub_eps_lt_quadraticLossRatio_tightnessGamma`). In the unit
slice `γh = 1/2`, `ζ = η = 1` the losses are `S = 2/3`, `c = 1/2`
(`stockLossS_one_half_one_one`, `stockLossC_one_one_one_half`), the ratio is
`(2γ + 3γ²)/(4 + 4γ + 3γ²)` with defect `(4 + 2γ)/(4 + 4γ + 3γ²)`, strictly below one and reaching
within `ε` of one at the explicit discount `1 + 3/ε`
(`quadraticLossRatio_two_thirds_one_half`, `one_sub_quadraticLossRatio_two_thirds_one_half`,
`quadraticLossRatio_two_thirds_one_half_explicit_tightness`, and the stock analogues
`stockOwnLossRatio_one_half_one_one`, `stockOwnLossRatio_one_half_one_one_explicit_tightness`),
with sharp unit bound, small-strength criterion `β ≤ 4 log 2` and endpoint uniqueness
(`smallBeta_uniform_criterion_iff_one_half`, `existsUnique_stockOwnFixedPoint_one_half_four_log_two`).

`ParAggregationGlobalSeparation.lean` (namespaces `SafeAgents.Constrained.SwitchOwn.Aggregations`
and `SafeAgents.Constrained.ParOwnBranch`): uniform strict separation from the middle `Par`
reference under strict endpoint dominance. Either the general and minimum-dual totalised extrema
are strictly above `midRef t` for every strength `b` and parameter `t`, or the
maximum-aggregation and second-overseer extrema are
(`midRef_lt_generalDualOrAnySecondExtremaTotal_of_endpoint_lt`,
`midRef_lt_extremaTotal_at_of_endpoint_lt`), obtained by applying the merged global
constant-regime alternative and `midRef_lt_half`; the exact identity
`1/2 − midRef t = midRef (−t)` (`half_sub_midRef_eq_midRef_neg`) follows from the merged
`midRef_add_midRef_neg`.

`StockOwnFoldThresholdUniformBoxThirdOrder.lean` (namespace `…FoldThresholdRates`, with the
imports and opens for `StockOwnFoldQuadratic` and `FoldNormalForm` added by hand): uniform
third-order box bounds for the fold-threshold Möbius maps. With the shared numerator bound
`foldThirdOrderNumeratorBound` and the box constants `foldLowerThirdOrderBoxConst` and
`foldUpperThirdOrderBoxConst` (depending only on `|L|`, `qmin`, `qmax`), the cubic remainder of the
lower Möbius map is uniformly bounded on a ratio box with `qmin > 0`, and that of the upper map on
a box with `qmin > 0` and `qmax < 1`
(`abs_foldLowerMobius_thirdOrder_remainder_le_uniform_box`,
`abs_foldUpperMobius_thirdOrder_remainder_le_uniform_box`), with error-form variants replacing
`|q − q₀|^3` by `E^3` when `|q − q₀| ≤ E` (the `_of_error` lemmas), nonnegativity of the constants
and transport to the stock fold thresholds at `L = log 2`
(`abs_stockOwnFoldStrengthThreshold_thirdOrder_remainder_le_uniform_box`,
`abs_stockOwnFoldLowerStrengthThreshold_thirdOrder_remainder_le_uniform_box`).

`ExplicitLossRatioSharpnessOneThirdThirteenTwentyFourths.lean` (namespace
`…ExplicitLossRatioSharpnessOneThirdThirteenTwentyFourths`): a rational sharpness witness at
`S = 1/3`, `c = 13/24`. The positive stationary point is `γ = 2`
(`lossPeakGamma_one_third_thirteen_twentyfourths`), the optimal and uniform loss ratios are one
(`optimalLossRatio_one_third_thirteen_twentyfourths`,
`uniformLossRatio_one_third_thirteen_twentyfourths`), the quadratic loss ratio attains one at the
peak (`quadraticLossRatio_one_third_thirteen_twentyfourths_two`), the square defect is explicit
(`optimalLossRatio_sub_gap_one_third_thirteen_twentyfourths`), giving the unit bound and its
equality case, strictness away from `γ = 2`, the direct quadratic-ratio forms and sharpness of
`1` (`loss_gap_le_one_one_third_thirteen_twentyfourths`,
`loss_gap_eq_one_iff_one_third_thirteen_twentyfourths`,
`loss_gap_lt_one_of_ne_two_one_third_thirteen_twentyfourths`,
`quadraticLossRatio_le_one_one_third_thirteen_twentyfourths`,
`quadraticLossRatio_eq_one_iff_one_third_thirteen_twentyfourths`,
`quadraticLossRatio_lt_one_of_ne_two_one_third_thirteen_twentyfourths`,
`one_le_of_forall_loss_gap_bound_one_third_thirteen_twentyfourths`,
`one_le_of_forall_quadraticLossRatio_bound_one_third_thirteen_twentyfourths`).

`ExplicitStockLossRatioSharpnessTwoThree.lean` (namespace
`…ExplicitStockLossRatioSharpnessTwoThree`): an actual stock-slice sharpness witness at
`γh = 2`, `ζ = η = 3`, where `S = 1/9`, `c = 1/2`
(`stockLossS_two_three_three`, `stockLossC_three_three`) and the sharp ratio peak is at
`γr = 2/3` with value `2` (`stockOwnLossRatio_two_three_three`,
`stockHoldLoss_two_three_two_thirds_three`, `stockUseLoss_two_three_two_thirds_three`). The stock
loss gap is at most `2` (`stockUseLoss_sub_stockHoldLoss_le_two_two_three_three`), equals `2`
exactly at `2/3` (`stockUseLoss_sub_stockHoldLoss_eq_two_two_three_two_thirds`,
`stockUseLoss_sub_stockHoldLoss_eq_two_iff_two_three_three`), strictly below away from it
(`stockUseLoss_sub_stockHoldLoss_lt_two_two_three_three`), the stock ratio has the same peak,
bound, equality and strictness laws and `2` is the least uniform constant
(`stockOwnLossRatio_le_two_two_three_three`, `stockOwnLossRatio_eq_two_iff_two_three_three`,
`stockOwnLossRatio_lt_two_of_ne_two_three_three`,
`two_le_of_forall_stockLoss_bound_two_three_three`,
`two_le_of_forall_stockOwnLossRatio_bound_two_three_three`), with the small-strength criterion and
endpoint uniqueness at `β = 2 log 2` and the connected `γr` component projection
(`smallBeta_uniform_criterion_iff_two_three_three`,
`existsUnique_stockOwnFixedPoint_two_three_two_log_two`,
`fst_connectedComponentIn_stockOwnSγr_two_three_two_log_two`).

`FoldThresholdUniformParameterBox.lean` (namespace `…FoldThresholdRates`): uniform second-order
fold bounds on a box of the two negative powers `S`, `c` at fixed positive robot discount `r`.
Using the endpoint loss ratios `foldLossRatio_mem_box` and the joint Lipschitz estimate for
`foldLossRatio`, one second-order constant works for the whole parameter box for the lower Möbius
map and (two-sided) for the upper map
(`abs_foldLowerMobius_foldLossRatio_secondOrder_remainder_le_uniform_parameter_box`,
`abs_foldUpperMobius_foldLossRatio_secondOrder_remainder_le_uniform_parameter_box_twoSided`), with
error forms eliminating the ratio error
(`abs_foldLowerMobius_foldLossRatio_secondOrder_remainder_le_uniform_parameter_box_of_error`,
`abs_foldUpperMobius_foldLossRatio_secondOrder_remainder_le_uniform_parameter_box_twoSided_of_error`),
and transport to the stock fold thresholds
(`abs_stockOwnFoldLowerStrengthThreshold_secondOrder_remainder_le_uniform_box`,
`abs_stockOwnFoldStrengthThreshold_secondOrder_remainder_le_uniform_box_twoSided`).

`ParOwnLawSumComparison.lean` (namespace `SafeAgents.Constrained.ParOwnBranch`): sum-versus-one
comparisons for own-reference laws on the explicit `Par` branches. For logistic own-law
probabilities the threshold of `σ x + σ y` against `1` is exactly `x + y` against `0`, and the
complementary inequalities reverse (`sigmoid_add_compare_one_aux`), giving general Boolean-choice
criteria for own-law probabilities and their complements (`own_law_true_add_compare_one`,
`own_law_false_add_compare_one`), instantiated on the unpenalised and penalised branches
(`high_own_law_true_add_low_own_law_true_compare_one`,
`high_own_law_false_add_low_own_law_false_compare_one`,
`high_own_law_true_add_penaltyLow_own_law_true_compare_one`,
`high_own_law_false_add_penaltyLow_own_law_false_compare_one`).

`StockOwnCrossTupleDynamics.lean` (namespace `…CrossTupleDynamics`): cross-tuple invariant boxes
and endpoint orbit comparisons. For two pointwise ordered stock own-reference maps, a fixed point
of the lower map and a fixed point of the upper map give a common inward-endpoint interval
(`mapsTo_Icc_of_monotoneOn_inward_endpoints`,
`stockOwnNext_mapsTo_Icc_of_fixedPoints_across`); the interval from the least fixed point of the
lower map to the greatest fixed point of the upper map is a common trapping region
(`stockOwnLeast_le_stockOwnGreatest_across`,
`stockOwnIterFrom_mem_Icc_least_greatest_across`,
`stockOwnIterFrom_mem_Icc_of_fixedPoints_across`), supported by the orbit comparison
`stockOwnIterFrom_le_of_next_le_of_start_le` and the cross-tuple monotone comparison
`stockOwnIterHalf_le_stockOwnIterOne_across`.

`ParPenalisedLawSumComparison.lean` (namespace `SafeAgents.Constrained.ParOwnBranch`): the sixteen
remaining sum-versus-one comparisons on the explicit `Par` branches. Instantiating the merged
criteria `own_law_true_add_compare_one` and `own_law_false_add_compare_one` with the explicit
own-law formulas gives every remaining unordered pair of distinct branches, for both `true` and
`false` probabilities: high/middle, high/penalised-high, low/middle, low/penalised-high,
low/penalised-low, penalised-high/middle, middle/penalised-low and
penalised-high/penalised-low (e.g. `high_own_law_true_add_mid_own_law_true_compare_one`,
`low_own_law_false_add_penaltyHigh_own_law_false_compare_one`,
`penaltyHigh_own_law_true_add_penaltyLow_own_law_true_compare_one`).

`StockOwnCrossTupleEnvelope.lean` (namespace `…CrossTupleEnvelopeIntervals`): finite-time
cross-tuple endpoint envelopes for two pointwise ordered stock own-reference maps. The lower
tuple's iteration from `1/2` and the upper tuple's iteration from `1` are ordered
(`stockOwnIterHalf_le_stockOwnIterHalf_across`, `stockOwnIterOne_le_stockOwnIterOne_across`) and
form a common positively invariant envelope for both maps and all finite times
(`stockOwnNext_mapsTo_crossEndpointEnvelope`,
`stockOwnIterFrom_mem_crossEndpointEnvelope_across`,
`stockOwnIterFrom_mem_crossEndpointEnvelope_of_mem_across`,
`stockOwnIterFrom_mem_crossEndpointEnvelope_of_le_across`), nested in time
(`crossEndpointEnvelope_subset_of_le_across`), containing every fixed point of either tuple
(`fixedPoint_mem_crossEndpointEnvelope_left`, `fixedPoint_mem_crossEndpointEnvelope_right`); the
envelope width bounds the distance of any two physical orbits with independent initial points
(`dist_stockOwnIterFrom_le_crossEndpointEnvelope_width_across`) and converges to the gap from the
lower tuple's least fixed point to the upper tuple's greatest fixed point
(`tendsto_crossEndpointEnvelope_width_across`).

`StockOwnCrossTupleContraction.lean` (namespace `…CrossTupleContraction`): quantitative geometric
rates for cross-tuple endpoint envelopes. The least-to-greatest fixed-point gap is a lower bound
for every finite-time envelope width (`gap_le_crossEndpointEnvelope_width`); the excess over that
gap is at most half the sum of the two endpoint contraction powers
(`crossEndpointEnvelope_width_le_gap_add_geometric`), giving a two-sided geometric sandwich
(`crossEndpointEnvelope_width_geometric_sandwich`), and any two physical orbits with different
parameter tuples and independent initial points are separated by at most the gap plus half that
sum (`dist_stockOwnIterFrom_le_gap_add_geometric_across`).

`MiddleCubicLinearCoefficientStatics.lean` (namespace `…MiddleCubicLinearCoefficientStatics`):
ordered-root statics in the linear coefficient. For `P_B(t) = t³ + A t² + B t + C` the
perturbation between two linear coefficients is `(B₂ − B₁) t`, whose sign is fixed on a positive
(or negative) root regime; on positive roots increasing `B` moves the two outer roots inward and
the middle root outward (`monicCubic_ordered_roots_lt_of_linearCoefficient_lt_of_pos`,
`explicit_positive_linearCoefficient_statics`), while on negative roots all three movements reverse
(`monicCubic_ordered_roots_lt_of_linearCoefficient_lt_of_neg`,
`explicit_negative_linearCoefficient_statics`). The adjacent-gap and gap-ratio comparisons follow
in both regimes (`monicCubic_ordered_root_gaps_lt_of_linearCoefficient_lt_of_pos`,
`monicCubic_ordered_rootGapRatio_lt_of_linearCoefficient_lt_of_pos` and the `_of_neg` analogues).

`FoldThresholdQuarter.lean` (namespace `…QuarterFoldExplicitInstances`): a rational fold-threshold
witness at `γh = 1/4` in the positive slice `ζ = 1`, `η = 2`, `γr = 7/24`. The losses are
`S = 16/25` and `c = 1/4` (`stockLossS_quarter_one_two`, `stockLossC_one_two`); the pure losses are
rational squares `(221/240)^2` and `(121/120)^2`
(`stockHoldLoss_quarter_one_seven_twentyfourths_two`,
`stockUseLoss_quarter_one_seven_twentyfourths_two`,
`sqrt_stockHoldLoss_quarter_one_seven_twentyfourths_two`,
`sqrt_stockUseLoss_quarter_one_seven_twentyfourths_two`), the upper and lower zero-discriminant
strengths are `(463/21) log 2` and `(21/463) log 2`
(`stockOwnFoldStrengthThreshold_quarter_one_seven_twentyfourths_two`,
`stockOwnFoldLowerStrengthThreshold_quarter_one_seven_twentyfourths_two`), the fold quadratic is an
explicit rational square at both thresholds and the discriminant vanishes
(`stockOwnFoldQuad_quarter_one_seven_twentyfourths_two_upper`,
`stockOwnFoldQuad_quarter_one_seven_twentyfourths_two_lower`,
`stockOwnFoldDiscriminant_quarter_one_seven_twentyfourths_two_upper`,
`stockOwnFoldDiscriminant_quarter_one_seven_twentyfourths_two_lower`), both derivative roots coalesce
at `242/463` (upper) and `242/21` (lower)
(`stockOwnFold_roots_quarter_one_seven_twentyfourths_two_upper`,
`stockOwnFold_roots_quarter_one_seven_twentyfourths_two_lower`), and below the upper threshold there
is no middle fold and exactly one own-reference fixed point for every nonnegative strength
(`not_exists_stockOwnMiddleFold_quarter_one_seven_twentyfourths_two_of_lt`,
`existsUnique_stockOwnFixedPoint_quarter_one_seven_twentyfourths_two_of_lt`).

`CrossTupleFixedPointEnvelopeInter.lean` (namespace `…CrossTupleTrappingRefinements`): refined
cross-tuple trapping intervals. For two pointwise ordered stock own-reference maps with a fixed
point `a` of the lower map and a fixed point `b ≥ a` of the upper map, the intersection
`[max a (lower endpoint orbit), min b (upper endpoint orbit)]` of the common fixed-point box with
the `n`th finite-time cross-tuple endpoint envelope is positively invariant under both maps
(`stockOwnNext_mapsTo_crossFixedPoint_endpointEnvelope_inter`), so two orbits started in it stay
there forever (`stockOwnIterFrom_mem_crossFixedPoint_endpointEnvelope_inter`,
`stockOwnIterFrom_mem_crossFixedPoint_endpointEnvelope_inter_of_le`).

`StockOwnExplicitCrossTuple.lean` (namespace `…ExplicitCrossTuple`): an explicit zero-gap
cross-tuple orbit comparison at `γh = ζ = η = 1`, `γr = 2`. The unit-strength map has explicit
losses, contraction constant `3/(14 log 2)` and unique fixed point `1/2`
(`stockHoldLoss_two_numeric`, `stockUseLoss_two_numeric`,
`stockOwnContractionConstant_two_numeric`, `stockOwnContractionConstant_two_numeric_lt_one`,
`stockOwnExtremes_two_numeric`), the zero-strength map lies below it on the unit interval with
explicit iterates (`stockOwnNext_zero_le_one_two_numeric`, `stockOwnIterHalf_zero_two_numeric`,
`stockOwnIterFrom_zero_two_numeric_succ`), and the general cross-tuple envelope estimate becomes a
geometric synchronisation bound with zero limiting gap
(`stockOwnIterFrom_mem_explicit_crossEnvelope`, `dist_explicit_crossTuple_succ_le`,
`dist_explicit_crossTuple_le`, `dist_explicit_unit_orbit_le_half`,
`tendsto_dist_explicit_crossTuple_zero`).

`FoldThresholdUniformParameterBoxRates.lean` (namespace `…FoldThresholdRates`): uniform
first-order fold-threshold rates on a parameter box. With the parameter error `foldParameterError`
and the joint Lipschitz estimate for `foldLossRatio`
(`abs_foldLossRatio_sub_le_foldParameterError`), one constant works for the whole negative-power
parameter box directly in the two parameter errors
(`abs_foldLowerMobius_foldLossRatio_sub_le_uniform_parameter_box`,
`abs_foldUpperMobius_foldLossRatio_sub_le_uniform_parameter_box`), with third-order error forms
(`abs_foldLowerMobius_foldLossRatio_thirdOrder_remainder_le_uniform_parameter_box_of_error`,
`abs_foldUpperMobius_foldLossRatio_thirdOrder_remainder_le_uniform_parameter_box_of_error`) and
rational-box specialisations (`foldLowerThirdOrderBoxConst_rational_box`,
`foldUpperThirdOrderBoxConst_rational_box`,
`abs_foldLowerMobius_foldLossRatio_sub_le_uniform_rational_box`,
`abs_foldUpperMobius_foldLossRatio_sub_le_uniform_rational_box`, with the slice values
`foldLossRatio_zero_one_half_one`, `foldLossRatio_one_half_three_fifths_one`).

`StockOwnPositiveStrengthCrossTuple.lean` (namespace `…PositiveStrengthCrossTuple`): positive-strength
cross-tuple dynamics in the unique-half slice `γh = ζ = η = 1`, `γr = 2`. For every nonnegative
strength the unique fixed point is `1/2` (`stockOwnExtremes_eq_half_unique_half_slice`,
`stockOwnIterHalf_eq_half_unique_half_slice`), the strength-two contraction constant is explicit and
below one (`stockOwnContractionConstant_strength_two_unique_half_slice`,
`stockOwnContractionConstant_strength_two_unique_half_slice_lt_one`), the lower endpoint orbit is
constant so ordered strengths share the envelope `[1/2, upper orbit]`
(`stockOwnIterFrom_mem_unique_half_crossEnvelope`,
`stockOwnIterFrom_mem_unique_half_crossEnvelope_of_le`) with an orbit-distance bound governed by the
upper strength alone (`dist_stockOwnIterFrom_unique_half_cross_le`,
`dist_explicit_positive_strength_crossTuple_le`) and convergence to zero
(`tendsto_dist_stockOwnIterFrom_unique_half_cross_zero`,
`tendsto_dist_explicit_positive_strength_crossTuple_zero`).

`AggregationSigmoidSumLaws.lean` (namespace `SafeAgents.SwitchOwnTopological`): sigmoid-sum laws for
the own-reference update. The scalar own-reference map is a sigmoid of the negated exponent gap
(`next_eq_sigmoid_neg`), so the sum of two own-reference values compares with one according to the
sign of the sum of the exponent gaps (`next_add_compare_one`); fixed points inherit the comparison
(`fixedPoint_compare`, `fixedPoint_add_compare_one`, `fixedPoint_false_add_compare_one`,
`fixedPoint_true_add_false_compare_one`), and the explicit own-law instances and mixed
high/middle true/false and any/dual fixed-point comparisons follow
(`own_law_true_add_false_compare_one`,
`high_own_law_true_add_mid_own_law_false_compare_one`,
`anyFixedPoint_add_dualFixedPoint_compare_one`).

`ParAggregationSigmoidSumLaws.lean` (namespace `SafeAgents.Constrained.SwitchOwn.Aggregations`):
sigmoid-sum laws transported to the totalised extrema and to explicit `Par` laws. The any/dual
fixed-point sum criterion is lifted to the least totalised extrema at nonnegative strengths
(`anyLeastTotal_add_dualLeastTotal_compare_one`), and an explicit `Par` true- or false-probability
added to a logistic aggregated value compares with one according to the sum, respectively the
order, of the two logistic arguments (`add_parOwnLaw_true_compare_one_of_eq_sigmoid`,
`add_parOwnLaw_false_compare_one_of_eq_sigmoid`). Equal first-overseer endpoints put the general and
minimum-dual extrema at `1/2` under endpoint dominance, equal second-overseer endpoints put the
maximum-aggregation and second-overseer extrema at `1/2`, and the cross-class sums are one
(`generalDualExtremaTotal_eq_half_of_firstCan_eq_of_endpoint_le`,
`anySecondExtremaTotal_eq_half_of_secondCan_eq_of_endpoint_le`,
`generalDualTotal_add_eq_one_of_firstCan_eq_of_endpoint_le`,
`anySecondTotal_add_eq_one_of_secondCan_eq_of_endpoint_le`); strict endpoint dominance selects one of
the two families (`generalDualOrAnySecondTotal_add_eq_one_of_endpoint_lt`). In the constant regimes
the sums of an extremum with the middle, penalised-high, respectively penalised-low `Par` law
compare with one at the thresholds `t = 0`, `β_A = -1` and `β_P = -1`
(`generalLeastTotal_add_mid_own_law_true_compare_one_of_firstCan_eq`,
`generalGreatestTotal_add_penaltyHigh_own_law_true_compare_one_of_firstCan_eq`,
`dualLeastTotal_add_penaltyLow_own_law_false_compare_one_of_firstCan_eq_of_endpoint_le`,
`anyLeastTotal_add_mid_own_law_false_compare_one_of_secondCan_eq_of_endpoint_le`).

`StockOwnUniformContractionBox.lean` (namespace `SafeAgents.StockChain.OwnFixedPoint.Contraction`): a
single contraction constant on a parameter box. On `γh ∈ (0,1]`, `ζ > 0`, `η/ζ ∈ (0,Θ]`,
`γr ∈ [0,ρ]`, `β ∈ [0,B]` (`UniformContractionBox`) the pointwise contraction constant is bounded by
the box factor `B * ρ * 2 ^ Θ / (4 log 2)` (`stockOwnContractionConstant_le_uniform_box`,
`uniformBoxContractionFactor`, `uniformBoxContractionFactor_nonneg`,
`uniformBoxContractionFactor_lt_one`).

`StockOwnExplicitParameterCrossTuple.lean` (namespace
`SafeAgents.StockChain.OwnFixedPoint.ExplicitParameterCrossTuple`): an explicit parameter cross-tuple.
Two explicit tuples `A = (1/16, 1, 2, 1)` and `B = (1/8, 1, 1, 1)` have closed hold and use losses
(`stockHoldLoss_lower_explicit`, `stockUseLoss_lower_explicit`, `stockHoldLoss_upper_explicit`,
`stockUseLoss_upper_explicit`) and linear-in-strength contraction constants
(`stockOwnContractionConstant_lower_explicit`, `stockOwnContractionConstant_upper_explicit`) with
power bounds certifying the unique-half regime (`lower_powerBound`, `upper_powerBound`); at both
tuples `1/2` is the only fixed point at every real strength (`lower_fixedPoint_iff_half`,
`upper_fixedPoint_iff_half`, `lower_extremes_eq_half`, `upper_extremes_eq_half`,
`stockOwnIterHalf_eq_half_of_unique_half`) and the endpoint orbits are constant
(`stockOwnIterHalf_lower_explicit`, `stockOwnIterHalf_upper_explicit`). Comparative statics order the
two maps (`stockOwnNext_lower_le_upper_explicit`, `stockOwnNext_lower_le_upper_of_strength_le`); both
physical orbits lie in the common explicit envelope `[1/2, stockOwnIterOne B b n]`
(`stockOwnIterFrom_mem_explicit_parameter_crossEnvelope`,
`stockOwnIterFrom_mem_explicit_parameter_crossEnvelope_of_le`), whose width is governed by the upper
contraction constant (`stockOwnIterOne_upper_explicit_sub_half_le`,
`dist_stockOwnIterFrom_explicit_parameter_le_half`,
`dist_stockOwnIterFrom_explicit_parameter_cross_le`). At unit upper strength the contraction constant
is below one (`stockOwnContractionConstant_upper_unit_lt_one`) and the cross-parameter distance tends
to zero with that explicit geometric majorant
(`tendsto_dist_stockOwnIterFrom_explicit_parameter_cross_zero`,
`dist_explicit_parameter_crossTuple_le`, `tendsto_dist_explicit_parameter_crossTuple_zero`).

`ParStrengthOwnContinuity.lean` (namespace `SafeAgents.Constrained.ParStrengthOwnContinuity`):
continuity of own references under independent strength variation. The assistance and long-term
power strengths vary independently: joint continuity of the present level in both strengths and the
reference (`continuous_present_parStrength_law`) makes the own-reference graph closed
(`isClosed_parStrengthOwnGraph`), and the graph is uniformly bounded in one compact interval
(`parStrengthOwnGraph_subset_prod_Icc`). Fibre-wise uniqueness therefore gives a continuous selection
on the whole strength plane (`continuous_parStrengthOwnUniqueSelection`,
`parStrengthOwnUniqueSelection`, `parStrengthOwnUniqueSelection_isOwn`,
`eq_parStrengthOwnUniqueSelection_of_isOwn`,
`parStrengthOwnGraph_eq_graphOn_parStrengthOwnUniqueSelection`) and a jointly continuous induced law
(`continuous_parStrengthOwnUniqueLaw`), with no compactness or boundedness hypothesis on the strength
plane.

`ExplicitParameterNonUnitTuples.lean` (namespace
`SafeAgents.StockChain.OwnFixedPoint.ExplicitParameterNonUnitTuples`): explicit rational own-reference
slices with non-unit exponents. Two further rational tuples: the boundary tuple `(1/2, 2, 1, 2)`, where
the sufficient power bound for uniqueness of `1/2` is attained with equality, and the quadratic-theta
tuple `(1/2, 3, 2, 6)` with `η/ζ = 2`. Both have explicit rational hold and use losses and
linear-in-strength contraction constants `β/(12 log 2)` and `277β/(1092 log 2)`
(`stockHoldLoss_boundary_explicit`, `stockUseLoss_boundary_explicit`,
`stockOwnContractionConstant_boundary_explicit`, `stockHoldLoss_thetaTwo_explicit`,
`stockUseLoss_thetaTwo_explicit`, `stockOwnContractionConstant_thetaTwo_explicit`), `1/2` is the only
fixed point at every real strength (`boundary_fixedPoint_iff_half`, `thetaTwo_fixedPoint_iff_half`,
power bounds `boundary_powerBound_eq`, `thetaTwo_powerBound`), the nonnegative-strength extrema are
`1/2` and the lower endpoint orbits are constant (`boundary_extremes_eq_half`,
`thetaTwo_extremes_eq_half`, `stockOwnIterHalf_boundary_explicit`,
`stockOwnIterHalf_thetaTwo_explicit`), the contraction constant is below one exactly on explicit rays
(`boundary_contraction_lt_one_iff`, `thetaTwo_contraction_lt_one_iff`) and every orbit in the unit
interval converges geometrically to `1/2` with the stated majorants
(`dist_stockOwnIterFrom_boundary_le_half`, `dist_stockOwnIterFrom_thetaTwo_le_half`,
`tendsto_stockOwnIterFrom_boundary_unit_half`, `tendsto_stockOwnIterFrom_thetaTwo_unit_half`); at
unit strength the rates are below `1/8` and `1/2`, with explicit finite stopping certificates
(`boundary_contraction_unit_lt_eighth`, `thetaTwo_contraction_unit_lt_half`,
`dist_stockOwnIterFrom_boundary_unit_le`, `dist_stockOwnIterFrom_thetaTwo_unit_le`,
`dist_stockOwnIterFrom_boundary_unit_lt_millionth_of_seven_le`,
`dist_stockOwnIterFrom_thetaTwo_unit_lt_millionth_of_twenty_le`).

`ParPenaltyOwnContinuity.lean` (namespaces `SafeAgents.SoftmaxHomotopy`,
`SafeAgents.Constrained.ParPenaltyOwnContinuity`, `SafeAgents.Constrained.ParHomotopy`): continuity of
own references in the two penalty coefficients. An affine-score finite Boltzmann law is jointly
continuous in its inverse temperature and scores (`continuous_boltz_affine`); the own-reference graph
over the pair of penalty coefficients is closed (`isClosed_parPenaltyOwnGraph`,
`parPenaltyOwnGraph`, `continuous_present_parPenalty_law`) and lies in one compact reference interval
(`parPenaltyOwnGraph_subset_prod_Icc`), so fibre-wise uniqueness yields a continuous selection on the
penalty plane (`continuous_parPenaltyOwnUniqueSelection`, `parPenaltyOwnUniqueSelection`,
`parPenaltyOwnUniqueSelection_isOwn`, `eq_parPenaltyOwnUniqueSelection_of_isOwn`,
`parPenaltyOwnGraph_eq_graphOn_parPenaltyOwnUniqueSelection`) and a jointly continuous induced law
(`continuous_parPenaltyOwnUniqueLaw`). When assistance values all agree, varying `betaA` alone leaves
the law unchanged (`law_withStrengths_eq_of_assist_const`), and a strict maximiser, respectively
strict minimiser, of long-term power gives large-strength and small-strength limits of the law along
the `betaP` direction (`tendsto_law_strengths_atTop_of_assist_const`,
`tendsto_law_strengths_atBot_of_assist_const`).

`FoldThresholdLipschitzBox.lean` (namespace `SafeAgents.StockChain.OwnFixedPoint.FoldThresholdLipschitzBox`):
Lipschitz bounds on the rational fold-threshold box. On the compact rational parameter box
(`rationalFoldParameterBox`, `isCompact_rationalFoldParameterBox`) the packaged parameter error is
at most `3/2` times the product-metric distance (`foldParameterError_one_le_three_halves_mul_dist`),
the pure-loss ratio is Lipschitz with an explicit constant
(`lipschitzOnWith_foldLossRatio_rational_box`), the lower and upper Möbius fold maps are Lipschitz
with explicit constants `L` (`lipschitzOnWith_foldLowerMobius_rational_box`,
`lipschitzOnWith_foldUpperMobius_rational_box`), and all three are uniformly continuous on the box
(`uniformContinuousOn_foldLossRatio_rational_box`,
`uniformContinuousOn_foldLowerMobius_rational_box`,
`uniformContinuousOn_foldUpperMobius_rational_box`).

`StockOwnUniformBoxResidual.lean` (namespace `SafeAgents.StockChain.OwnFixedPoint.UniformBoxResidual`):
finite-time dynamics certificates from the uniform box contraction constant. Two orbits separate at
most with the single geometric factor (`dist_stockOwnIterFrom_pair_le_uniformBox`), the consecutive
displacement is bounded by the same factor (`dist_stockOwnIterFrom_succ_le_uniformBox`,
`dist_stockOwnIterFrom_succ_le_uniformBox_pow`), a step small enough at one iterate puts the orbit
within the corresponding geometric remainder of any fixed point
(`dist_stockOwnIterFrom_fixedPoint_lt_of_uniformBox_step_lt`), and one finite time threshold works
for the observable residual simultaneously over the whole box
(`exists_uniformBox_stockOwnIterFrom_succ_lt`); on the explicit box `B = 1`, `ρ = 1/8`, `Θ = 1`, seven
iterations make the consecutive displacement smaller than one millionth
(`dist_stockOwnIterFrom_succ_lt_millionth_of_seven_le_uniformBox`).

`FoldSensitivityDerivativeBounds.lean` (namespace `SafeAgents.StockChain.OwnFixedPoint.FoldSensitivityDerivatives`):
uniform derivative bounds for the fold thresholds. Derivatives of the upper and lower Möbius fold
maps in the loss ratio (`hasDerivAt_foldUpperMobius`, `hasDerivAt_foldLowerMobius`), of the two-power
loss ratio in each negative power (`hasDerivAt_foldLossRatio_left`,
`hasDerivAt_foldLossRatio_right`) and of the composed fold thresholds in each power
(`hasDerivAt_foldUpperMobius_foldLossRatio_left`, `hasDerivAt_foldUpperMobius_foldLossRatio_right`,
`hasDerivAt_foldLowerMobius_foldLossRatio_left`, `hasDerivAt_foldLowerMobius_foldLossRatio_right`)
are bounded uniformly on ratio boxes (`abs_deriv_foldUpperMobius_le_of_mem_Icc`,
`abs_deriv_foldLowerMobius_le_of_mem_Icc`) and by explicit reciprocals of `S + r + r^2` on the
negative-power domain (`abs_foldLossRatio_deriv_left_le`, `abs_foldLossRatio_deriv_right_le`), giving
uniform derivative bounds in `S` and in `c` for both thresholds
(`abs_deriv_foldUpperMobius_foldLossRatio_left_le`, `abs_deriv_foldUpperMobius_foldLossRatio_right_le`,
`abs_deriv_foldLowerMobius_foldLossRatio_left_le`, `abs_deriv_foldLowerMobius_foldLossRatio_right_le`).
On the rational ratio box `[1/4, 16/25]` (`foldLossRatio_mem_rational_box`,
`sqrt_one_quarter_rational_box`, `sqrt_sixteen_twentyfifths_rational_box`) the Möbius derivatives are
bounded by `50 |L|` and `|L|` (`abs_deriv_foldUpperMobius_le_rational_ratio_box`,
`abs_deriv_foldLowerMobius_le_rational_ratio_box`), and explicit uniform derivative bounds in `S` and
`c` follow for both thresholds on the rational box
(`abs_deriv_foldUpperMobius_foldLossRatio_left_le_rational_box`,
`abs_deriv_foldUpperMobius_foldLossRatio_right_le_rational_box`,
`abs_deriv_foldLowerMobius_foldLossRatio_left_le_rational_box`,
`abs_deriv_foldLowerMobius_foldLossRatio_right_le_rational_box`).

`StockOwnUniformBoxDynamics.lean` (namespace `SafeAgents.StockChain.OwnFixedPoint.UniformBoxDynamics`):
uniform dynamics on the contraction box. On the box the box factor is nonnegative
(`uniformBoxContractionFactor_nonneg_of_box`), the pointwise contraction constant is nonnegative and
below one when the box factor is (`stockOwnContractionConstant_nonneg_of_uniformBox`,
`stockOwnContractionConstant_lt_one_of_uniformBox`), and one-step distances contract with the
parameter-free factor (`dist_stockOwnNext_le_uniformBox`). Orbits separate at most by the `n`-th power
of the box factor, with a sharper `[1/2,1]` start (`dist_stockOwnIterFrom_pair_le_uniformBox_boxPow`,
`dist_stockOwnIterFrom_pair_physical_le_uniformBox`), the distance to any fixed point is bounded by
the same geometric majorant (`dist_stockOwnIterFrom_fixedPoint_le_uniformBox`,
`dist_stockOwnIterFrom_fixedPoint_physical_le_uniformBox`,
`dist_stockOwnIterFrom_fixedPoint_le_step_div_uniformBox`,
`dist_stockOwnIterFrom_fixedPoint_le_uniformBox_initialStepDiv`), consecutive displacements decay
uniformly (`dist_stockOwnIterFrom_succ_le_uniformBox_boxPow`,
`dist_stockOwnIterFrom_succ_physical_le_uniformBox`) and a small observed residual implies an
explicit distance bound (`dist_stockOwnIterFrom_fixedPoint_lt_of_step_lt_uniformBox`). Under the box
contraction hypothesis the fixed point is unique and the least and greatest fixed points agree
(`stockOwnFixedPoint_eq_of_uniformBox`, `existsUnique_stockOwnFixedPoint_of_uniformBox`,
`stockOwnExtremes_eq_of_uniformBox`), the finite-time endpoint envelope shrinks with the box factor
(`stockOwnIterOne_sub_half_le_uniformBox`, `stockOwnIterFrom_mem_uniformBox_shrinkingEnvelope`), and
one stopping time works for every parameter tuple in the box and every unit-interval start, also for
the distance to the canonical least fixed point and for Cauchy tails and two-time separation
(`exists_uniformBox_stopping_time`, `exists_uniformBox_stopping_time_of_factor_mul`,
`exists_uniformBox_dist_least_lt`, `exists_uniformBox_cauchy_tail`,
`dist_stockOwnIterFrom_pair_times_le_uniformBox`, `exists_uniformBox_physical_stopping_time`). Two
explicit boxes are worked: `B = 2`, `ρ = 1/4`, `Θ = 1` has factor below `1/2`
(`uniformBoxContractionFactor_two_quarter_one_lt_half`,
`stockOwnContractionConstant_lt_half_of_explicitBox`) with a thousandth bound after ten steps, a
millionth bound after twenty and a residual certificate
(`explicitBox_dist_lt_thousandth_of_ten`, `explicitBox_dist_lt_millionth_of_twenty`,
`explicitBox_dist_lt_of_step_lt_half`); `B = 1`, `ρ = 1/8`, `Θ = 1` has factor below `1/8`
(`uniformBoxContractionFactor_one_eighth_one_lt_eighth`) with a millionth bound after seven steps
(`explicitEighthBox_dist_lt_millionth_of_seven`).

`ParRayLimits.lean` (namespace `SafeAgents.Constrained.ParRayLimits`): limits of the strength-dependent
`Par` law along rays in the strength plane. On a fixed-ratio ray `(u t, v t)` the constrained law is
an affine-score Boltzmann law with slope `parRaySlope` and fixed residual score `parRayResidual`
(`law_withStrengths_ray_eq_boltz`), with the diagonal `beta_A = beta_P = t` as the unit ray whose
slope is the reference-weighted sum of assistance and power (`parDiagonalSlope_eq`,
`law_withStrengths_diagonal_eq_boltz`). Along a positive ray the law converges to the residual-score
Boltzmann law over the slope maximisers and a strict maximiser attracts probability one
(`tendsto_law_withStrengths_ray_atTop`, `tendsto_law_withStrengths_ray_atTop_of_strict`); along a
negative ray to the residual-score factory over the slope minimisers, likewise with a strict
minimiser (`tendsto_law_withStrengths_ray_atBot`,
`tendsto_law_withStrengths_ray_atBot_of_strict`); on the diagonal the ties of the weighted score are
resolved by the residual score (`tendsto_law_withStrengths_diagonal_atTop`,
`tendsto_law_withStrengths_diagonal_atTop_of_strict`).

`MiddleCubicFourthOrderStatics.lean` (namespace
`SafeAgents.StockChain.OwnFixedPoint.MiddleCubicFourthOrderStatics`): fourth-order statics of the
middle-cubic critical points. With `A^2 - 3 B > 0`, the fourth derivative of the square-root
critical discriminant in `B` is `-1215/16 * (A^2 - 3B)^(-7/2)`
(`hasDerivAt_criticalDiscriminant_rpow`, `iteratedDeriv_four_sqrt_criticalDiscriminant`); the lower
critical point has fourth derivative `405/16 * (A^2 - 3B)^(-7/2)`, strictly positive, and the upper
critical point the negative of that, strictly negative
(`iteratedDeriv_four_monicCubicLowerCriticalPoint`,
`iteratedDeriv_four_monicCubicUpperCriticalPoint`,
`iteratedDeriv_four_monicCubicLowerCriticalPoint_pos`,
`iteratedDeriv_four_monicCubicUpperCriticalPoint_neg`). The critical-point gap is `2/3` of the
square-root discriminant (`monicCubicCriticalPointGap`, `monicCubicCriticalPointGap_eq`), with fourth
derivative `-405/8 * (A^2 - 3B)^(-7/2)`, strictly negative
(`iteratedDeriv_four_monicCubicCriticalPointGap`,
`iteratedDeriv_four_monicCubicCriticalPointGap_neg`).

`ParRayQuantitativeRates.lean` (namespace `SafeAgents.Constrained.ParRayQuantitativeRates`):
quantitative exponential rates for the ray limits of `ParRayLimits`. An affine-score Boltzmann
probability is at most its exponential odds against any fixed action (`boltz_affine_le_exp_sub`),
so on a fixed-ratio ray every action's probability is bounded by `exp` of the ray slope gap plus the
residual-score gap (`law_withStrengths_ray_le_exp_sub`). On a two-action menu the ray law is the
sigmoid of the affine gap (`law_withStrengths_ray_two_eq_sigmoid`), the defect of the first action is
at most the exponential of the negated gap (`one_sub_law_withStrengths_ray_two_le_exp`, split as an
explicit constant times `exp (-(t * slope gap))` under a residual-gap bound
`one_sub_law_withStrengths_ray_two_le_exp_mul_exp_neg`), and on the explicit high-point diagonal at
reference `1` the defect from probability one is at most `exp (-t)`
(`one_sub_high_law_diagonal_le_exp_neg`).

`UniformBoxQuadraticThetaCertificates.lean` (namespace
`SafeAgents.StockChain.OwnFixedPoint.UniformBoxQuadraticThetaCertificates`): explicit rational
evaluation certificates for the uniform-box bounds at the fresh tuple
`(1/2, 2, 1/32, 4)` with `η/ζ = 2`. The start count is `5/4`, the hold loss `67609/102400`, the use
loss `17209/25600`, the contraction constant `1227 β / (270436 log 2)`
(`stockStartCount_quadraticThetaBoxTuple`, `stockHoldLoss_quadraticThetaBoxTuple`,
`stockUseLoss_quadraticThetaBoxTuple`, `stockOwnContractionConstant_quadraticThetaBoxTuple`). The
tuple lies in the box `B = 1`, `ρ = 1/32`, `Θ = 2` (`quadraticThetaBoxTuple_mem_uniformBox`), whose
uniform factor is below `1/16` (`uniformBoxContractionFactor_quadraticThetaBox_lt_sixteenth`); at
unit strength the pointwise constant is below `1/64`
(`stockOwnContractionConstant_quadraticThetaBoxTuple_unit_lt_sixtyfourth`), the tuple has a unique
own-reference fixed point (`quadraticThetaBoxTuple_existsUnique_fixedPoint`), and five steps give a
millionth certificate on the whole box and from the tuple itself at unit strength
(`dist_stockOwnIterFrom_quadraticThetaBox_lt_millionth_of_five_le`,
`dist_stockOwnIterFrom_succ_quadraticThetaBox_lt_millionth_of_five_le`,
`stockOwnIterOne_sub_half_quadraticThetaBox_lt_millionth_of_five_le`,
`dist_stockOwnIterFrom_quadraticThetaBoxTuple_lt_millionth_of_four_le`).

`FoldThresholdGapBounds.lean` (namespace `SafeAgents.StockChain.OwnFixedPoint.FoldThresholdGapComparison`):
the gap between the upper and lower Möbius fold expressions. `foldMobiusGap L q` is the difference
of the two Möbius expressions and equals `L` times the square-root gap factor
(`foldMobiusGap_eq_sqrt`), strictly positive for `L > 0` and `0 < q < 1` (`foldMobiusGap_pos`);
the scalar factor `s / (1 - s^2)` is strictly increasing, respectively nondecreasing, on `[0, 1)`
(`sqrt_gapFactor_strictMono`, `sqrt_gapFactor_mono`), so the gap is strictly increasing in the loss
ratio on `(0, 1)` (`foldMobiusGap_strictMonoOn`). On the rational parameter box the loss ratio lies
in `[1/4, 16/25]` (`sqrt_foldLossRatio_rational_box`), the upper Möbius expression lies between
`3 L` and `9 L` (`foldUpperMobius_rational_box_bounds`), the lower between `L / 9` and `L / 3`
(`foldLowerMobius_rational_box_bounds`), and the Möbius gap between `(8/3) L` and `(80/9) L`
(`foldMobiusGap_rational_box_bounds`).

`MiddleCubicAllOrderStatics.lean` (namespace `SafeAgents.StockChain.OwnFixedPoint.MiddleCubicAllOrderStatics`):
all-order derivatives of the middle-cubic critical points in the linear coefficient. The Taylor
coefficients `criticalSqrtDerivCoeff` of the square-root critical discriminant are strictly negative
at every positive order (`criticalSqrtDerivCoeff_succ_neg`), with the explicit double-factorial form
from order two on (`criticalSqrtDerivCoeff_succ_succ`), giving the all-order derivative formula
(`iteratedDeriv_sqrt_criticalDiscriminant`). Consequently every positive-order derivative of the
lower critical point is strictly positive, of the upper critical point strictly negative, and of the
critical-point gap strictly negative
(`iteratedDeriv_succ_monicCubicLowerCriticalPoint`,
`iteratedDeriv_succ_monicCubicUpperCriticalPoint`,
`iteratedDeriv_succ_monicCubicLowerCriticalPoint_pos`,
`iteratedDeriv_succ_monicCubicUpperCriticalPoint_neg`,
`iteratedDeriv_succ_monicCubicCriticalPointGap`,
`iteratedDeriv_succ_monicCubicCriticalPointGap_neg`); the lower derivatives are strictly monotone
and the upper and gap derivatives strictly antitone in the linear coefficient
(`iteratedDeriv_succ_monicCubicLowerCriticalPoint_strictMonoOn`,
`iteratedDeriv_succ_monicCubicUpperCriticalPoint_strictAntiOn`,
`iteratedDeriv_succ_monicCubicCriticalPointGap_strictAntiOn`), lower and upper derivatives sum to
zero (`iteratedDeriv_succ_monicCubicLower_add_upper`), and the fifth-order formulas are recorded
explicitly (`iteratedDeriv_five_sqrt_criticalDiscriminant`,
`iteratedDeriv_five_monicCubicLowerCriticalPoint`,
`iteratedDeriv_five_monicCubicUpperCriticalPoint`,
`iteratedDeriv_five_monicCubicCriticalPointGap`).

`UniformBoxUnitThetaThirdCertificates.lean` (namespace
`SafeAgents.StockChain.OwnFixedPoint.UniformBoxUnitThetaThirdCertificates`): explicit certificates on
the fresh unit-theta box `B = 1`, `ρ = 1/32`, `Θ = 1` and its rational member
`(γh, ζ, γr, η, β) = (1/3, 2, 1/32, 2, 1)`. The start count is `10/9`, the hold loss `9509/10240`,
the use loss `4773/5120`, the pointwise contraction constant `β/(1028 log 2)`
(`stockStartCount_unitThetaThirdTuple`, `stockHoldLoss_unitThetaThirdTuple`,
`stockUseLoss_unitThetaThirdTuple`, `stockOwnContractionConstant_unitThetaThirdTuple`); the tuple lies
in the box (`unitThetaThirdTuple_mem_uniformBox`) whose uniform factor is below `1/32`
(`uniformBoxContractionFactor_unitThetaThirdBox_lt_thirtysecond`); strict contraction at the tuple
holds exactly below the linear strength threshold `1028 log 2`
(`unitThetaThird_contraction_lt_one_iff`), the unit-strength constant is below `1/512`
(`stockOwnContractionConstant_unitThetaThirdTuple_unit_lt_512th`), the tuple has a unique fixed point
and four steps give a millionth certificate on the box and, at the tuple, three steps
(`unitThetaThirdTuple_existsUnique_fixedPoint`,
`dist_stockOwnIterFrom_unitThetaThirdBox_lt_millionth_of_four_le`).

`MiddleCubicCriticalGapBounds.lean` (namespace
`SafeAgents.StockChain.OwnFixedPoint.MiddleCubicCriticalGapBounds`): sharp bounds on the middle-cubic
critical-point gap. The critical discriminant is the sum of the two adjacent root-gap products
(`monicCubic_criticalDiscriminant_eq_adjacentGaps`) and is bounded above and below in terms of the
largest and sum of the root gaps (`monicCubic_criticalDiscriminant_bounds`), giving sharp
quantitative separation bounds for the two critical points (`monicCubicCriticalPointGap_bounds`).
Equally spaced roots attain the lower constant and a double-root boundary case the upper constant
(`monicCubicEval_equallySpaced_factor`, `monicCubicCriticalPointGap_eq_lower_of_equallySpaced`,
`monicCubicEval_doubleRoot_factor`, `monicCubicCriticalPointGap_eq_upper_of_doubleRoot`).

`MiddleCubicCriticalPointSharpLocation.lean` (namespace
`SafeAgents.StockChain.OwnFixedPoint.MiddleCubicCriticalPointSharpLocation`): sharp four-sided
location of the critical points from three ordered roots. For a monic cubic with ordered roots
`u < v < w`, the lower critical point lies strictly between `(2u+v)/3` and `(u+v)/2`, and the upper
strictly between `(v+w)/2` and `(v+2w)/3` (`monicCubicCriticalPoints_sharp_bracket_of_three_ordered_roots`,
using the root-product derivative factorisation `monicCubic_deriv_eq_roots_product`); the normalized
outer distances lie strictly between one third and one half of the adjacent root gap, and the
complementary normalized brackets from the middle root also hold
(`monicCubic_criticalPoint_normalized_bracket_of_three_ordered_roots`,
`monicCubic_criticalPoint_middleGap_bracket_of_three_ordered_roots`). The polynomial `t(t-3)(t-8)`
has critical points `4/3` and `6` with normalized positions `4/9` and `3/5`
(`monicCubic_criticalPoints_rational_witness`).

`ParRaySecondOrderRates.lean` (namespace `SafeAgents.Constrained.ParRaySecondOrderRates`):
second-order refinement of the ray rates of `ParRayQuantitativeRates`. For the affine gap
(`parRayAffineGap`), the exact sigmoid defect expands as `e^{-x} - e^{-2x} + e^{-3x}/3`
(`one_sub_sigmoid_eq_exp_sub_sq_add_cube_div`), giving two-sided second-order bounds in `x` and in
exponentials (`one_sub_sigmoid_second_order_bounds`, `one_sub_sigmoid_second_order_exp_bounds`); the
normalized second-order coefficient of the defect tends to `-1`
(`tendsto_one_sub_sigmoid_sub_exp_div_exp_sq_atTop`). On any two-action `Par` ray the same
second-order exponential bounds hold, and with a strictly positive slope gap the normalized
second-order defect coefficient tends to `-1`, the residual score affecting only the constant
(`one_sub_law_withStrengths_ray_two_second_order_exp_bounds`,
`tendsto_one_sub_law_withStrengths_ray_two_sub_exp_div_exp_sq_atTop`); the explicit high-point
diagonal has the same bounds and limit
(`one_sub_high_law_diagonal_second_order_exp_bounds`,
`tendsto_one_sub_high_law_diagonal_sub_exp_div_exp_sq_atTop`).

`MiddleCubicNearUpperCertificates.lean` (namespace
`SafeAgents.StockChain.OwnFixedPoint.MiddleCubicNearUpperCertificates`): a rational near-upper
sharpness certificate for the middle-cubic bounds. The cubic with roots `0`, `59`, `2640`
(`A = -2699`, `B = 155760`) factors as `t (t - 59) (t - 2640)`
(`monicCubicEval_nearUpperWitness_factor`) and has critical discriminant `2611^2`, hence rational
critical points `88/3` and `1770` (`monicCubic_criticalPoints_nearUpperWitness`). The normalized
locations `88/177` and `30/89` satisfy all strict sharp-location brackets with defects below `1/100`
from the respective constants `1/2` and `1/3` (`monicCubic_nearUpperWitness_normalized_location`),
and the critical gap is `5222/3`, normalized gap `2611/3960`, strictly below the sharp upper constant
`2/3` with exact defect `29/3960 < 1/100` (`monicCubicCriticalPointGap_nearUpperWitness`).

`ParRayThirdOrderRates.lean` (namespace `SafeAgents.Constrained.ParRayThirdOrderRates`): scalar
third-order expansions of the sigmoid defect. The defect is a single quotient in `exp (-x)`
(`one_sub_sigmoid_eq_exp_div`), has the exact finite alternating expansion of every order with
remainder (`one_sub_sigmoid_eq_alt_sum_add_remainder`), and in particular the exact third-order
expansion `e^{-x} - e^{-2x} + e^{-3x} - e^{-4x}/(1 + e^{-x})`
(`one_sub_sigmoid_eq_exp_sub_sq_add_cube_sub_fourth_div`), giving two-sided third-order bounds
(`one_sub_sigmoid_third_order_bounds`). The sigmoid itself has the mirror expansion and the same
two-sided bounds (`sigmoid_eq_exp_sub_sq_add_cube_sub_fourth_div`, `sigmoid_third_order_bounds`).

`OwnReferenceScaleComposition.lean` (namespace `SafeAgents.StockChain.OwnFixedPoint.ScaleComposition`):
rescaling-composition and fold-invariance laws. The one-parameter rescaling of the three
own-reference coordinates (`stockOwnParameterScale`) has identity, multiplicative composition and two
inverse laws (`stockOwnParameterScale_comp`, `stockOwnParameterScale_inv_left`,
`stockOwnParameterScale_inv_right`); the unit triple is fixed by every rescaling and the zero triple
by every nonzero rescaling, and for positive `γh` and `c ∉ {0, 1}` the fixed locus is exactly
`(1, 0, 0)` (`stockOwnParameterScale_eq_self_iff`). Under rescaling the pure hold-to-use loss ratio,
the fold quadratic and its denominator, the fold discriminant, the middle-regime derivative, both
explicit roots of the fold quadratic, both zero-discriminant strength thresholds, the threshold gap,
the root offset, and the strict middle-fixed-point, middle-fold and derivative fold predicates are
all invariant (`stockOwnLossRatio_scale`, `stockOwnFoldQuad_scale`, `stockOwnFoldQuadDen_scale`,
`stockOwnFoldDiscriminant_scale`, `stockOwnMiddlePhiDeriv_scale`, `stockOwnFoldLowerRoot_scale`,
`stockOwnFoldUpperRoot_scale`, `stockOwnFoldStrengthThreshold_scale`,
`stockOwnFoldLowerStrengthThreshold_scale`, `stockOwnFoldThresholdGap_scale`,
`stockOwnFoldRootOffset_scale`, `stockOwnMiddleFixedPoint_scale`, `stockOwnMiddleFold_scale`,
`stockOwnFold_scale`).

`OwnReferencePlateauAudit.lean` (namespace `SafeAgents.StockChain.OwnFixedPoint.PlateauAudit`): strict
middle-regime dynamics and a rational plateau. The three reference regimes are characterised exactly
by loss inequalities for positive losses and tails
(`stockHoldAfter_le_stockOwnRef_iff`, `stockOwnRef_lt_stockHoldAfter_iff`,
`stockUseAfter_lt_stockOwnRef_iff`); on the upper plateau the update equals the soft benchmark and is
constant (`stockOwnNext_eq_softBenchmark_of_hold_le_ref`, `stockOwnNext_eq_of_hold_le_ref`), while on
a set whose references all lie strictly between the use and hold continuation powers positive
strength makes the update strictly monotone (`stockOwnNext_strictMonoOn_of_middle`). At the rational
tuple `(γh, ζ, γr, η, β) = (2, 1, 1/16, 1, 1)` the own loss is the affine function
`307/768 - (67/1536) x` (`stockOwnLoss_plateau_example`), the tails are `35/96` and `17/16`
(`stockHoldTailLoss_plateau_example`, `stockUseTailLoss_plateau_example`), `3/4` is strictly in the
middle regime, `7/8` and `1` lie on the upper plateau
(`stockOwnRef_plateau_example_middle`, `stockOwnRef_plateau_example_upper`), and the update strictly
increases from `3/4` to `7/8` and is exactly flat from `7/8` to `1`
(`stockOwnNext_plateau_example_comparison`), so it is not strictly monotone on the unit interval
(`not_strictMonoOn_stockOwnNext_plateau_example`).

`ParScoreSpaceRegularity.lean` (namespace `SafeAgents.Constrained.ParScoreSpaceRegularity`): global
regularity of the two-action `Par` law on score space. The probability at a two-action menu changes
by at most `1/4` times the change of the net-score gap, with the two parameter tuples and references
varying independently (`abs_law_pair_sub_le_quarter_netGap`); along a differentiable reference path
the directional derivative is the sigmoid derivative times the gap derivative
(`hasDerivAt_law_pair_of_hasDerivAt_netGap`) with coefficient bounded by `1/4` times the absolute gap
derivative (`abs_law_pair_directionalDeriv_le_quarter`). Every global Lipschitz constant for the real
sigmoid is at least `1/4` (`quarter_le_of_lipschitzWith_sigmoid`,
`quarter_le_of_abs_sigmoid_sub_le`), and on the explicit high-point `Par` family the assistance
strength realises the constant `1/4`, which is therefore optimal
(`abs_high_law_sub_le_quarter`, `quarter_le_of_abs_high_law_sub_le`).

`MiddleCubicGapRatioRefinements.lean` (namespace
`SafeAgents.StockChain.OwnFixedPoint.MiddleCubicGapRatioRefinements`): gap-ratio formulae for the
middle-cubic critical points. With ordered roots `u < v < w` and gap ratio `r = (w - v)/(v - u)`,
the normalized lower critical position `q = (l - u)/(v - u)` satisfies the exact formula
`q = (2 + r - sqrt (r^2 + r + 1)) / 3`
(`monicCubicNormalizedLowerCriticalPosition`, `monicCubicRootGapRatio`,
`monicCubic_criticalPoints_gapRatio_formula`) and the inverse relation
`r = (3 q - 1)(1 - q)/(1 - 2 q)`
(`monicCubic_rootGapRatio_eq_of_normalizedLowerCriticalPosition`).

`MiddleCubicNearUpperFamilyCertificates.lean` (namespace
`SafeAgents.StockChain.OwnFixedPoint.MiddleCubicNearUpperFamilyCertificates`): the near-upper
rational family of middle-cubic cubics. The member with parameter `n` factors with roots `0`,
`4 n`, `3 n^2 + 2 n - 1`, and its critical points and critical-point gap are explicit rational
functions of `n` (`monicCubicEval_nearUpperFamily_factor`,
`monicCubic_criticalPoints_nearUpperFamily`, `monicCubicCriticalPointGap_nearUpperFamily`); for
`n > 1` the roots are strict and ordered, the normalized locations and their defects are explicit
(`monicCubic_nearUpperFamily_isOrderedRootTriple`,
`monicCubic_nearUpperFamily_normalized_location`,
`monicCubic_nearUpperFamily_location_defects`), and the normalized critical-gap defect is
`4 (n - 1)/(3 (3 n^2 + 2 n - 1))`, positive and below `1/n`, so the gap is strictly below the sharp
upper constant `2/3` (`monicCubicCriticalPointGap_nearUpperFamily_defect`).

`ParRayAllOrderRates.lean` (namespace `SafeAgents.Constrained.ParRayAllOrderRates`): all-order
alternating expansions of the sigmoid and its defect. With the `n`-term alternating geometric
partial sums (`sigmoidDefectAltSum`, `sigmoidAltSum`), the sigmoid is its partial sum plus the
explicit remainder (`sigmoid_eq_alt_sum_add_remainder`), the defect lies between two consecutive
alternating sums (`one_sub_sigmoid_alt_bounds`) and so does the sigmoid (`sigmoid_alt_bounds`). The
fourth-order expansion of the defect and of the sigmoid with signed fifth-order remainder and the
fourth-order two-sided bounds are `one_sub_sigmoid_eq_fourth_sum_add_remainder`,
`one_sub_sigmoid_fourth_order_bounds`, `sigmoid_eq_fourth_sum_add_remainder`,
`sigmoid_fourth_order_bounds`, and the normalized `n`-th alternating remainder tends to zero at
`+∞`, respectively at `-∞` (`tendsto_one_sub_sigmoid_alt_remainder_div_exp_atTop`,
`tendsto_sigmoid_alt_remainder_div_exp_atBot`).

`ParRayFourthOrderRates.lean` (namespace `SafeAgents.Constrained.ParRayFourthOrderRates`):
fourth-order exponential bounds for the `Par` ray defect. The exact fourth-order expansion with
positive fifth-order remainder (`one_sub_sigmoid_fourth_order_expansion`), the two-sided fourth-order
bounds (`one_sub_sigmoid_fourth_order_bounds`), the mirror expansion for the sigmoid
(`sigmoid_fourth_order_expansion`), the normalized fourth-order coefficient tending to `-1`
(`tendsto_one_sub_sigmoid_fourth_order_coefficient`) and the normalized quintic remainder tending to
some limit (`tendsto_one_sub_sigmoid_fourth_order_remainder`). On any two-action `Par` strength ray
the fourth-order exponential bounds hold, the normalized fourth-order defect coefficient converges
to `-1` when the slope gap is strictly positive, and the high-point diagonal has the same limit
(`one_sub_law_withStrengths_ray_two_fourth_order_exp_bounds`,
`tendsto_one_sub_law_withStrengths_ray_two_fourth_order_coefficient`,
`tendsto_one_sub_high_law_diagonal_fourth_order_coefficient`). (The namespace is distinct from
`ParRayAllOrderRates`, whose fourth-order bounds concern the scalar sigmoid; the ray-level lift lives
here.)

`UniformBoxLogTwoQuarterCertificates.lean` (namespace
`SafeAgents.StockChain.OwnFixedPoint.UniformBoxLogTwoQuarterCertificates`): a rational trajectory and
a sharpness witness at strength `log 2`. At `(γh, ζ, γr, η) = (1/4, 2, 1/32, 2)` the start count is
`17/16`, the hold loss `33809/34816`, the tails are explicit
(`stockStartCount_logTwoQuarterTuple`, `stockHoldTailLoss_logTwoQuarterTuple`,
`stockUseTailLoss_logTwoQuarterTuple`, `stockHoldLoss_logTwoQuarterTuple`,
`stockUseLoss_logTwoQuarterTuple`), the own loss is affine
(`stockOwnLoss_logTwoQuarterTuple`), every point of the unit interval is strictly in the middle regime
(`stockOwnRef_logTwoQuarterTuple_middle`), and at strength `log 2` the own-reference update is the
explicit rational map with rational first three iterates from zero, strictly increasing
(`stockOwnNext_logTwoQuarterTuple`, `stockOwnIterFrom_logTwoQuarterTuple_zero_one`,
`stockOwnIterFrom_logTwoQuarterTuple_zero_two`,
`stockOwnIterFrom_logTwoQuarterTuple_zero_three`,
`stockOwnIterFrom_logTwoQuarterTuple_zero_strict`). The tuple lies in the box `B = 1`, `ρ = 1/32`,
`Θ = 1` (`logTwoQuarterTuple_mem_uniformBox`) with rational pointwise constant `81/135236`
(`stockOwnContractionConstant_logTwoQuarterTuple`) and box factor `1/(64 log 2)`
(`uniformBoxContractionFactor_logTwoQuarterBox`); the sharpness witness shows the box factor is more
than thirty-two times the pointwise constant
(`thirtyTwo_mul_logTwoQuarterContraction_lt_uniformBox`).

`UniformBoxThetaThreeBoundaryCertificates.lean` (namespace
`SafeAgents.StockChain.OwnFixedPoint.UniformBoxThetaThreeBoundaryCertificates`): certificates on the
cubic-theta box `B = 1`, `ρ = 1/32`, `Θ = 3` and its boundary tuple `(1, 1, 1/32, 3)`. The start
count, hold and use losses, linear-in-strength contraction constant, box membership and box factor
are explicit (`stockStartCount_thetaThreeBoundaryTuple`,
`stockHoldLoss_thetaThreeBoundaryTuple`, `stockUseLoss_thetaThreeBoundaryTuple`,
`stockOwnContractionConstant_thetaThreeBoundaryTuple`,
`thetaThreeBoundaryTuple_mem_uniformBox`, `uniformBoxContractionFactor_thetaThreeBox`,
`uniformBoxContractionFactor_thetaThreeBox_window`); the unit-strength pointwise constant lies in an
explicit window (`stockOwnContractionConstant_thetaThreeBoundaryTuple_unit_window`), every member of
the box has pointwise constant below `1/11` but no uniform bound at most `1/13` holds
(`thetaThreeBox_stockOwnContractionConstant_lt_eleventh`,
`not_thetaThreeBox_uniform_bound_thirteenth`), the box factor is strictly above the boundary
tuple's pointwise constant (`stockOwnContractionConstant_thetaThreeBoundaryTuple_lt_uniformBox`),
strict contraction at the tuple holds exactly below a linear strength threshold, six steps give
millionth certificates (fixed-point, residual, envelope width) on the whole box and at the boundary
tuple, and on any box the uniform factor is not attained at positive strength
(`thetaThreeBoundaryTuple_contraction_lt_one_iff`,
`dist_stockOwnIterFrom_thetaThreeBox_lt_millionth_of_six_le`,
`dist_stockOwnIterFrom_succ_thetaThreeBox_lt_millionth_of_six_le`,
`stockOwnIterOne_sub_half_thetaThreeBox_lt_millionth_of_six_le`,
`thetaThreeBoundaryTuple_existsUnique_fixedPoint`,
`dist_stockOwnIterFrom_thetaThreeBoundaryTuple_lt_millionth_of_six_le`,
`stockOwnContractionConstant_lt_uniform_box_of_pos`).

`FoldThresholdThreeFourteenths.lean` (namespace
`SafeAgents.StockChain.OwnFixedPoint.FoldThresholdThreeFourteenths`): an explicit rational slice with
rational threshold squares and a separated threshold region. At `(γh, ζ, γr, η) = (3, 1, 3/14, 1)`
the pure hold and use losses have rational square roots
(`stockHoldLoss_three_one_three_fourteenths_one`, `stockUseLoss_three_one_three_fourteenths_one`,
`sqrt_stockHoldLoss_three_one_three_fourteenths_one`,
`sqrt_stockUseLoss_three_one_three_fourteenths_one`), the upper zero-discriminant strength is
exactly `9 log 2` and the lower exactly `(1/9) log 2`, strictly separated, with gap `(80/9) log 2`
greater than `8 log 2` (`stockOwnFoldStrengthThreshold_three_one_three_fourteenths_one`,
`stockOwnFoldLowerStrengthThreshold_three_one_three_fourteenths_one`,
`stockOwnFoldThresholds_three_one_three_fourteenths_one_separated`,
`stockOwnFoldLowerStrengthThreshold_three_one_three_fourteenths_one_lt_upper`,
`stockOwnFoldThresholdGap_three_one_three_fourteenths_one`,
`eight_log_two_lt_stockOwnFoldThresholdGap_three_one_three_fourteenths_one`), the fold discriminant
factors and vanishes at both thresholds, with exact value and negative sign at the intermediate
strength `log 2`.
(`stockOwnFoldDiscriminant_three_one_three_fourteenths_one_factor`,
`stockOwnFoldDiscriminant_three_one_three_fourteenths_one_upper`,
`stockOwnFoldDiscriminant_three_one_three_fourteenths_one_lower`,
`stockOwnFoldDiscriminant_three_one_three_fourteenths_one_log_two`,
`stockOwnFoldDiscriminant_three_one_three_fourteenths_one_log_two_neg`). On the whole slice
`γh = 3`, `ζ = 1`, `η = 1` with `0 < r ≤ 1/4` the two thresholds are strictly separated with gap at
least `(63/8) log 2` (`stockOwnFoldThresholds_three_one_quarter_region_separated`,
`stockOwnFoldThresholdGap_three_one_quarter_region_lower_bound`,
`stockOwnFoldThresholds_three_one_quarter_region_strict`).

`TwoRatesBridge.lean` (namespace `SafeAgents.StockChain.OwnFixedPoint.TwoRatesBridge`): a bridge
between the stock own-reference map and the constrained `Par` law. The stock chain is the `Par` law
of an explicit choice point (`stockOwnChoice`, `stockOwnParAt`) with assistance weight `1` and
penalty `β` at the reference and unit `beta`
(`stockOwnParAt_weight`, `stockOwnParAt_penalty`, `stockOwnParAt_beta_pos`,
`stockOwnParAt_net_true`, `stockOwnParAt_net_false`, `stockOwnParAt_net_diff`); the own-reference map
equals the `Par` law at `hold` (`stockOwnNext_eq_parLaw`), its odds are `exp` of `β` times the
clipped power gap (`stockOwnNext_odds`), and the scalar fixed-point equation is exactly the `Par`
own-reference equation (`stockOwnFixedPoint_iff_parOwn`). The own loss is the convex mixture of the
two terminal-inclusive two-rates round losses of the pure trajectories, and the own reference is
minus the binary logarithm of that mixture (`stockOwnLoss_eq_roundLossThrough_mix`,
`stockOwnRef_eq_roundLossThrough_mix`).

`OwnReferencePlateauCurvatureAudit.lean` (namespace
`SafeAgents.StockChain.OwnFixedPoint.PlateauCurvatureAudit`): the upper plateau refutes strict
convexity and strict concavity. At `(γh, ζ, γr, η) = (2, 1, 1/16, 1)` every point from `7/8` to `1`
lies in the upper reference regime (`stockOwnRef_plateau_example_upper_on_Icc`), the update is
exactly constant on the whole plateau (`stockOwnNext_plateau_example_eq_on_upper_Icc`), and so
neither strict convexity nor strict concavity holds on the unit interval
(`not_strictConvexOn_stockOwnNext_plateau_example`,
`not_strictConcaveOn_stockOwnNext_plateau_example`).

`ParRayTwoActionAllOrderRates.lean` (namespace
`SafeAgents.Constrained.ParRayTwoActionAllOrderRates`): all-order bounds for the two-action `Par`
ray. The probability defect on a two-action ray has the exact all-order alternating expansion with
remainder (`one_sub_law_withStrengths_ray_two_eq_alt_sum_add_remainder`) and, at every order, lies
between two consecutive alternating partial sums (`one_sub_law_withStrengths_ray_two_alt_bounds`);
the mirror bounds hold for the action probability itself
(`law_withStrengths_ray_two_sigmoid_alt_bounds`). With a strictly positive slope gap the normalized
`n`-th defect remainder tends to its limit at `+∞` (`tendsto_one_sub_law_withStrengths_ray_two_alt_remainder_atTop`),
with a strictly negative slope gap the normalized remainder of the action tends to its limit
(`tendsto_law_withStrengths_ray_two_alt_remainder_atTop_of_neg`), and the explicit high-point
diagonal inherits the normalized all-order defect limit
(`tendsto_one_sub_high_law_diagonal_alt_remainder`).

`UniformBoxQuarticThetaNonUnitCertificates.lean` (namespace
`SafeAgents.StockChain.OwnFixedPoint.UniformBoxQuarticThetaNonUnitCertificates`): a non-unit-strength
certificate on the quartic-theta box `B = 2`, `ρ = 1/32`, `Θ = 4` and its boundary tuple
`(1, 1, 1/32, 4)`. The start count, hold and use losses and linear-in-strength contraction constant
are explicit (`stockStartCount_quarticThetaNonUnitTuple`, `stockHoldLoss_quarticThetaNonUnitTuple`,
`stockUseLoss_quarticThetaNonUnitTuple`, `stockOwnContractionConstant_quarticThetaNonUnitTuple`,
`stockOwnContractionConstant_quarticThetaNonUnitTuple_two`), the tuple lies in the box and the box
factor is exactly `1/(4 log 2)` (`quarticThetaNonUnitTuple_mem_uniformBox`,
`uniformBoxContractionFactor_quarticThetaNonUnitBox`). At simultaneous strength, discount and stock
the ratio to the uniform factor is exact, with exact gap
(`stockOwnContractionConstant_quarticThetaNonUnitTuple_ratio`,
`uniformBoxContractionFactor_sub_quarticThetaNonUnitTuple`), and even with `β = B`, `γr = ρ` the
pointwise constant stays strictly below the factor (`stockOwnContractionConstant_quarticThetaNonUnitTuple_lt_uniformBox`).
Using `69/100 < log 2 < 7/10` (`log_two_quarticThetaNonUnit_window`), the box factor lies between
`1/3` and `2/5`, every member has pointwise constant below `2/5`, no constant at most `1/3` bounds
the box pointwise (`uniformBoxContractionFactor_quarticThetaNonUnitBox_window`,
`stockOwnContractionConstant_quarticThetaNonUnitTuple_two_window`,
`quarticThetaNonUnitBox_stockOwnContractionConstant_lt_two_fifths`,
`not_quarticThetaNonUnitBox_uniform_bound_third`), strict contraction at the tuple holds exactly
below a linear strength threshold, the tuple has a unique fixed point with explicit geometric
majorant `(17/50)^n`, and sixteen steps give millionth certificates on the box and thirteen at the
tuple (`quarticThetaNonUnitTuple_contraction_lt_one_iff`,
`quarticThetaNonUnitTuple_existsUnique_fixedPoint`,
`dist_stockOwnIterFrom_quarticThetaNonUnitTuple_le_17_50_pow`,
`existsUnique_stockOwnFixedPoint_quarticThetaNonUnitBox`,
`dist_stockOwnIterFrom_quarticThetaNonUnitBox_lt_millionth_of_sixteen_le`,
`dist_stockOwnIterFrom_succ_quarticThetaNonUnitBox_lt_millionth_of_sixteen_le`,
`stockOwnIterOne_sub_half_quarticThetaNonUnitBox_lt_millionth_of_sixteen_le`,
`dist_stockOwnIterFrom_quarticThetaNonUnitTuple_lt_millionth_of_thirteen_le`).

`MiddleCubicGapRatioMonotonicity.lean` (namespace
`SafeAgents.StockChain.OwnFixedPoint.MiddleCubicGapRatioMonotonicity`): monotonicity and threshold
characterisations of the normalized middle-cubic critical gap as a function of the root gap ratio.
With the normalized lower critical position, normalized gap and inverse ratio as explicit functions
of `r` (`middleCubicLowerCriticalPositionOfRatio`, `middleCubicNormalizedGapOfRatio`,
`middleCubicGapRatioOfPosition`), the normalized gap is nonnegative and positive for `r > 0`
(`middleCubicNormalizedGapOfRatio_nonneg`, `middleCubicNormalizedGapOfRatio_pos`), its square has the
explicit closed form and difference and inversion laws
(`middleCubicNormalizedGapOfRatio_sq`, `middleCubicNormalizedGapOfRatio_sq_eq_one_third_add`,
`middleCubicNormalizedGapOfRatio_sq_sub_sq`, `middleCubicNormalizedGapOfRatio_inv`), with comparison
and injectivity criteria (`middleCubicNormalizedGapOfRatio_gt_of_lt_of_mul_lt_one`,
`middleCubicNormalizedGapOfRatio_lt_of_lt_of_one_lt_mul`, `middleCubicNormalizedGapOfRatio_eq_iff`).
It is antitone on `(0, 1]` and monotone on `[1, ∞)`, with minimal value `sqrt 3 / 3` exactly at
`r = 1` and strictly below `2/3` (`middleCubicNormalizedGapOfRatio_antitoneOn_Ioc`,
`middleCubicNormalizedGapOfRatio_monotoneOn_Ici`,
`middleCubicNormalizedGapOfRatio_ge_sqrt_three_div_three`,
`middleCubicNormalizedGapOfRatio_sq_eq_one_third_iff`,
`middleCubicNormalizedGapOfRatio_lt_two_thirds`), with explicit square-root threshold
characterisations at `3/5` and `26/45` and their reciprocal forms
(`middleCubicNormalizedGapOfRatio_ge_iff_sq`,
`middleCubicNormalizedGapOfRatio_ge_three_fifths_iff`,
`middleCubicNormalizedGapOfRatio_ge_three_fifths_iff_reciprocal`,
`middleCubicNormalizedGapOfRatio_ge_26_45_iff`,
`middleCubicNormalizedGapOfRatio_gt_iff_sq`,
`middleCubicNormalizedGapOfRatio_gt_26_45_iff`) and exact values at `r = 7/8` and `r = 8/7`
(`middleCubicNormalizedGapOfRatio_seven_eighths`,
`middleCubicNormalizedGapOfRatio_eight_sevenths`).

`OwnReferencePlanBridge.lean` (namespace `SafeAgents.StockChain.OwnFixedPoint.PlanBridge`): a bridge
between the three-round two-rates plan and the stock own reference — reported as
`OwnReferencePlanBridge.lean` (namespace `SafeAgents.StockChain.OwnFixedPoint.PlanBridge`). The pure
hold and pure use profiles of the stock chain with count factor `γh ^ ζ` are three-round plans and
their total use has the explicit closed form
(`roundTotalUse_three_stockChainHoldProfile`, `roundTotalUse_three_stockChainUseProfile`,
`stockChainHoldProfile_roundPlan`, `stockChainUseProfile_roundPlan`). For `0 < γh < 1`, `0 < ζ`,
`0 < η/ζ`, `0 < γr < 1`, the canonical three-round optimal loss at discount `γh^ζ`, stock
`4 - γh^ζ - (γh^ζ)^2` is at most the pure hold loss and at most the pure use loss
(`roundOptimalLoss_le_stockHoldLoss`, `roundOptimalLoss_le_stockUseLoss`), hence at most the own
loss at any `x ∈ [0, 1]` (`roundOptimalLoss_le_stockOwnLoss`); the bridge theorem bounds the own
reference by the canonical optimal loss (`stockOwnRef_le_roundOptimalL`).

`ParRayAllOrderRayBounds.lean` (namespace `SafeAgents.Constrained.ParRayAllOrderRayBounds`):
all-order alternating bounds for the sigmoid and the two-action `Par` ray. The alternating partial
sums have one-step recurrences (`sigmoidDefectAltSum_succ`, `sigmoidAltSum_succ`), the defect and
the sigmoid lie between consecutive partial sums with parity-split statements
(`one_sub_sigmoid_alt_sum_bounds_of_even`, `one_sub_sigmoid_alt_sum_bounds_of_odd`,
`sigmoid_alt_sum_bounds_of_even`, `sigmoid_alt_sum_bounds_of_odd`), with absolute all-order error
bounds against the next exponential
(`abs_one_sub_sigmoid_sub_altSum_le`, `abs_sigmoid_sub_altSum_le`) and second-order normalized
remainder limits (`tendsto_one_sub_sigmoid_alt_remainder_second_order_atTop`,
`tendsto_sigmoid_alt_remainder_second_order_atBot`). On a two-action `Par` ray the alternating sums
`parRayDefectAltSum` and `parRayLawAltSum` give the exact all-order expansion with remainder, the
all-order two-sided bounds (general, even and odd),
`one_sub_law_withStrengths_ray_two_eq_altSum_add_remainder`,
`one_sub_law_withStrengths_ray_two_all_order_exp_bounds`,
`one_sub_law_withStrengths_ray_two_alt_sum_bounds_of_even`,
`one_sub_law_withStrengths_ray_two_alt_sum_bounds_of_odd`,
`abs_one_sub_law_withStrengths_ray_two_sub_altSum_le`, the exact normalized remainder quotient
`one_sub_law_withStrengths_ray_two_alt_remainder_div_exp_eq`, its limit `(-1)^n` at positive slope
gap and its second-order normalized refinement
(`tendsto_one_sub_law_withStrengths_ray_two_alt_remainder_div_exp`,
`tendsto_one_sub_law_withStrengths_ray_two_alt_remainder_second_order`).

`ParRayVariableDirectionBounds.lean` (namespace `SafeAgents.Constrained.ParRayVariableDirectionBounds`):
variable-direction bounds for two-action `Par` rays. The difference of two affine ray gaps with
different directions is independent of the residual score (`parRayAffineGap_sub_direction`), and
two-action laws on rays with different directions satisfy the global quarter-Lipschitz bound in the
affine-gap difference (`abs_law_withStrengths_ray_two_sub_le_quarter_affineGap`) and an explicit
variable-direction quarter-Lipschitz bound in the direction coordinates
(`abs_law_withStrengths_ray_two_sub_le_quarter_direction`).

`UniformBoxLogTwoStrengthFamily.lean` (namespace
`SafeAgents.StockChain.OwnFixedPoint.UniformBoxLogTwoStrengthFamily`): a symbolic strength family for
the log-2 quarter box. At the log-two quarter tuple `(1/4, 2, 1/32, 2)` the pointwise contraction constant is the explicit
linear function `81 β / (135236 log 2)` (`stockOwnContractionConstant_logTwoQuarterTuple_of_strength`)
and the uniform factor of the box with variable strength endpoint `B`, `ρ = 1/32`, `Θ = 1` is
`B / (64 log 2)` (`uniformBoxContractionFactor_logTwoQuarterStrengthBox`). At the simultaneous
strength endpoint `β = B` the tuple lies in the box (`logTwoQuarterStrengthTuple_mem_uniformBox`),
the pointwise constant has an exact ratio and exact gap to the uniform factor and stays strictly
below it (`stockOwnContractionConstant_logTwoQuarterStrengthTuple_ratio`,
`uniformBoxContractionFactor_sub_logTwoQuarterStrengthTuple`,
`stockOwnContractionConstant_logTwoQuarterStrengthTuple_lt_uniformBox`). Strict contraction at the
tuple and the uniform factor below one are equivalent to explicit linear strength thresholds
(`stockOwnContractionConstant_logTwoQuarterStrengthTuple_lt_one_iff`,
`uniformBoxContractionFactor_logTwoQuarterStrengthBox_lt_one_iff`), below which every member of the
box has a unique fixed point (`existsUnique_stockOwnFixedPoint_logTwoQuarterStrengthBox`); at the
critical strength the uniform factor equals one while the simultaneous endpoint is still a strict
pointwise contraction with a unique fixed point, explicit geometric majorant and a five-step
millionth certificate (`uniformBoxContractionFactor_logTwoQuarterStrengthBox_critical`,
`stockOwnContractionConstant_logTwoQuarterStrengthTuple_critical`,
`stockOwnContractionConstant_logTwoQuarterStrengthTuple_critical_lt_one`,
`logTwoQuarterStrengthTuple_critical_existsUnique_fixedPoint`,
`dist_stockOwnIterFrom_logTwoQuarterStrengthTuple_critical_le_pow`,
`dist_stockOwnIterFrom_logTwoQuarterStrengthTuple_critical_lt_millionth_of_five_le`).

`ParRayVariableDirectionPaths.lean` (namespace `SafeAgents.Constrained.ParRayVariableDirectionPaths`):
all-order path bounds for two-action `Par` laws along arbitrary strength and reference paths. The
strength gap `parStrengthGap` is the difference of the two net scores and the two-action law at any
strengths is the sigmoid of the strength gap (`parStrengthGap_eq_net_sub`,
`law_withStrengths_two_eq_sigmoid_gap`); along any path of strengths and references the law is the
sigmoid of the path gap `parPathGap` (`parPathGap_law_eq_sigmoid`). The path law and path defect
have exact all-order alternating expansions with remainder, two-sided all-order bounds and absolute
all-order error bounds (`path_law_eq_altSum_add_remainder`,
`path_one_sub_law_eq_altSum_add_remainder`, `path_law_alt_bounds`,
`path_one_sub_law_alt_bounds`, `abs_path_law_sub_altSum_le`,
`abs_path_one_sub_law_sub_altSum_le`), exact normalized remainder quotients
(`path_law_alt_remainder_div_exp_eq`, `path_one_sub_law_alt_remainder_div_exp_eq`), and whenever
the gap tends to `+∞` (respectively `-∞`) the normalized `n`-th alternating remainder of the defect
(respectively of the law) tends to its limit with a second-order refinement
(`tendsto_path_one_sub_law_alt_remainder_atTop`,
`tendsto_path_one_sub_law_alt_remainder_second_order_atTop`,
`tendsto_path_law_alt_remainder_atBot`,
`tendsto_path_law_alt_remainder_second_order_atBot`).

`FoldThresholdMobiusAlgebra.lean` (namespace `SafeAgents.StockChain.OwnFixedPoint.FoldMobiusAlgebra`):
the Möbius algebra behind the fold thresholds. The reciprocal involution `foldPhi` and the
order-four map `foldTau` generate the upper and lower fold argument maps with the explicit factors
`L` (`foldPhi`, `foldTau`, `foldUpperArgMap`, `foldLowerArgMap`,
`foldUpperMobius_eq_argMap`, `foldLowerMobius_eq_argMap`,
`foldUpperArgMap_eq_mul_foldTau`, `foldLowerArgMap_eq_mul_foldPhi`). The group laws are
`foldPhi ∘ foldPhi = id` off `-1`, `foldTau ∘ foldPhi = reciprocal`, `foldPhi ∘ foldTau = negate`,
`foldTau ∘ foldTau = negative reciprocal` and `foldTau` has order four (`foldPhi_foldPhi`,
`foldTau_foldPhi`, `foldPhi_foldTau`, `foldTau_foldTau`, `foldTau_four`), with inversion laws for
the upper and lower fold thresholds and their squares and products, and invariance of the upper and
lower Mobius expressions under inversion and argument maps
(`foldUpperMobius_inv_ratio`, `foldLowerMobius_inv_ratio`,
`foldUpperMobius_inv_ratio_sq`, `foldLowerMobius_inv_ratio_sq`,
`foldUpperMobius_mul_foldLowerMobius`, `foldUpperMobius_inv_arg`,
`foldLowerMobius_inv_arg`).

`FoldThresholdMobiusComposition.lean` (namespace
`SafeAgents.StockChain.OwnFixedPoint.FoldMobiusComposition`): composition and fixed-locus laws for the
fold Möbius maps in the rational square-root coordinate. Away from the poles the product of the
upper and lower argument maps is `L^2` (`foldUpperArgMap_mul_foldLowerArgMap`), the upper argument
map after the reciprocal involution is `L / x` and the lower after the order-four map is `-L x`
(`foldUpperArgMap_comp_foldPhi`, `foldLowerArgMap_comp_foldTau`); the upper and lower argument maps
each have fixed locus exactly `L * x = 0`, and they agree precisely on that locus
(`foldUpperArgMap_eq_self_iff`, `foldLowerArgMap_eq_self_iff`,
`foldUpperArgMap_eq_foldLowerArgMap_iff`); the third iterate of the order-four map is the negated
reciprocal involution (`foldTau_foldTau_foldTau`).

`UniformBoxTwoThirdsSixtyFourthCertificates.lean` (namespace
`SafeAgents.StockChain.OwnFixedPoint.UniformBoxTwoThirdsSixtyFourthCertificates`): explicit
certificates on the fresh box `B = 1`, `ρ = 1/64`, `Θ = 2` and its boundary tuple
`(2/3, 2, 1/64, 4)`. The start count, hold and use tails and losses and the linear-in-strength
contraction constant are explicit (`stockStartCount_twoThirdsSixtyFourthTuple`,
`stockHoldTailLoss_twoThirdsSixtyFourthTuple`, `stockHoldLoss_twoThirdsSixtyFourthTuple`,
`stockUseLoss_twoThirdsSixtyFourthTuple`,
`stockOwnContractionConstant_twoThirdsSixtyFourthTuple`), the tuple lies in the box whose uniform
factor has an exact closed form below `1/32`
(`twoThirdsSixtyFourthTuple_mem_uniformBox`,
`uniformBoxContractionFactor_twoThirdsSixtyFourthBox`,
`uniformBoxContractionFactor_twoThirdsSixtyFourthBox_lt_thirtysecond`), the unit-strength
pointwise constant lies in an explicit window, every box member has pointwise constant below `1/32`
and no constant at most `1/180` bounds the box (`stockOwnContractionConstant_twoThirdsSixtyFourthTuple_unit_window`,
`twoThirdsSixtyFourthBox_stockOwnContractionConstant_lt_thirtysecond`,
`not_twoThirdsSixtyFourthBox_uniform_bound_180th`). Strict contraction at the tuple is equivalent
to an explicit linear strength threshold
(`twoThirdsSixtyFourthTuple_contraction_lt_one_iff`), at simultaneous endpoints the pointwise
constant has an exact ratio and gap to the uniform factor and stays strictly below it
(`stockOwnContractionConstant_twoThirdsSixtyFourthTuple_ratio`,
`uniformBoxContractionFactor_sub_twoThirdsSixtyFourthTuple`,
`stockOwnContractionConstant_twoThirdsSixtyFourthTuple_lt_uniformBox`), the tuple has a unique
fixed point, four steps give millionth certificates (fixed-point, residual, envelope) and every
orbit at the tuple has the explicit majorant `(1/160)^n`
(`twoThirdsSixtyFourthTuple_existsUnique_fixedPoint`,
`dist_stockOwnIterFrom_twoThirdsSixtyFourthBox_lt_millionth_of_four_le`,
`dist_stockOwnIterFrom_succ_twoThirdsSixtyFourthBox_lt_millionth_of_four_le`,
`stockOwnIterOne_sub_half_twoThirdsSixtyFourthBox_lt_millionth_of_four_le`,
`dist_stockOwnIterFrom_twoThirdsSixtyFourthTuple_unit_le_160th_pow`).

`MiddleCubicGapRatioDerivatives.lean` (namespace
`SafeAgents.StockChain.OwnFixedPoint.MiddleCubicGapRatioDerivatives`): derivative statics of the
normalized middle-cubic critical gap. The explicit first and second derivative functions are
`middleCubicNormalizedGapDeriv` and `middleCubicNormalizedGapSecondDeriv`, with
`hasDerivAt_middleCubicNormalizedGapOfRatio`, `deriv_middleCubicNormalizedGapOfRatio`,
`deriv_middleCubicNormalizedGapDeriv`, `hasDerivAt_deriv_middleCubicNormalizedGapOfRatio` and the
genuine second derivative `deriv_deriv_middleCubicNormalizedGapOfRatio`. The second derivative is
positive for `0 < r ≤ 3/2` and negative for `r ≥ 2`
(`middleCubicNormalizedGapSecondDeriv_pos_of_le_three_halves`,
`middleCubicNormalizedGapSecondDeriv_neg_of_two_le`), so the normalized gap is convex on
`[0, 3/2]` and concave on `[2, ∞)`
(`middleCubicNormalizedGapOfRatio_convexOn_Icc_zero_three_halves`,
`middleCubicNormalizedGapOfRatio_concaveOn_Ici_two`). The exact first and second derivatives at the
fresh rational ratios `3/5` and `5/3` are recorded
(`middleCubicNormalizedGapDeriv_three_fifths`,
`middleCubicNormalizedGapSecondDeriv_three_fifths`,
`middleCubicNormalizedGapDeriv_five_thirds`,
`middleCubicNormalizedGapSecondDeriv_five_thirds`).

`ParRayDriftedCurvedPaths.lean` (namespace `SafeAgents.Constrained.ParRayDriftedCurvedPaths`):
third-order normalized remainder limits for the sigmoid and its defect. The exponent rewriting
`(exp (-x))^(n+1) = exp (-((n+1) x))` (`exp_neg_pow_eq`) gives the exact normalized `n`-th
alternating remainder quotient of the defect, `(-1)^n / (1 + exp (-x))`
(`one_sub_sigmoid_alt_remainder_quotient_eq`) and of the sigmoid (`sigmoid_alt_remainder_quotient_eq`),
uniform bounds on the quotients and their deviations
(`abs_one_sub_sigmoid_alt_remainder_quotient_sub_le`,
`abs_sigmoid_alt_remainder_quotient_sub_le`), and third-order normalized remainder limits of the
defect at `+∞` and of the sigmoid at `-∞`
(`tendsto_one_sub_sigmoid_alt_remainder_third_order_atTop`,
`tendsto_sigmoid_alt_remainder_third_order_atBot`).

`FoldMobiusLoci.lean` (namespace `SafeAgents.StockChain.OwnFixedPoint.FoldMobiusLoci`): monotonicity,
inverses and composition loci of the fold argument maps. For positive `L` the upper argument map is
positive and strictly monotone on `(-1, 1)`, the lower is positive and strictly antitone
(`foldUpperArgMap_pos`, `foldLowerArgMap_pos`, `foldUpperArgMap_strictMonoOn`,
`foldLowerArgMap_strictAntiOn`), with two-sided inverses on the coordinate (`foldUpperArgMap_inv_coord`,
`foldUpperArgMap_left_inv`, `foldUpperArgMap_right_inv`, `foldLowerArgMap_inv_coord`,
`foldLowerArgMap_left_inv`, `foldLowerArgMap_right_inv`), negation symmetry
(`foldLowerArgMap_eq_upperArgMap_neg`, `foldUpperArgMap_eq_lowerArgMap_neg`), inversion of the
coordinate (`foldUpperArgMap_inv`, `foldLowerArgMap_inv`), the product law
`foldUpperArgMap L x * foldLowerArgMap L x = L^2`, and the four composition laws for upper and
lower argument maps plus the unit-`L` specialisations (`foldUpperArgMap_comp_upper`,
`foldLowerArgMap_comp_lower`, `foldUpperArgMap_comp_lower`, `foldLowerArgMap_comp_upper`,
`foldUpperArgMap_comp_one`, `foldLowerArgMap_comp_one`).

`FoldThresholdGapPeakAudit.lean` (namespace `SafeAgents.StockChain.OwnFixedPoint.FoldGapPeakAudit`):
the fold-threshold separation and its loss-ratio peak. On the positive part of the interval below the
loss-ratio peak the threshold gap is strictly antitone, beyond the peak strictly monotone
(`stockOwnFoldThresholdGap_strictAntiOn_lossPeak_left`,
`stockOwnFoldThresholdGap_strictMonoOn_lossPeak_right`), and has a strict global minimum at the
loss-ratio peak (`stockOwnFoldThresholdGap_lossPeak_lt_of_ne`). In the `γh = 8` unit slice the loss
constants are strictly ordered (`stockLossS_lt_stockLossC_eight_one_one`), the loss-ratio peak is
exactly `2/3` (`lossPeakGamma_eight_one_one`), at every positive discount other than `2/3` the
separation is strictly larger than at the peak
(`stockOwnFoldThresholdGap_eight_two_thirds_lt_of_ne`), and the separation is neither monotone nor
antitone in the robot discount (`not_monotone_stockOwnFoldThresholdGap_gammaR_eight_one_one`,
`not_antitone_stockOwnFoldThresholdGap_gammaR_eight_one_one`).

`UniformBoxTwoThirdsFortyEighthNonUnitCertificates.lean` (namespace
`SafeAgents.StockChain.OwnFixedPoint.UniformBoxTwoThirdsFortyEighthNonUnitCertificates`): explicit
non-unit-strength certificates on the box `B = 3/2`, `ρ = 1/48`, `Θ = 2` and its boundary tuple
`(2/3, 2, 1/48, 4)`. The start count, hold and use tails and losses and the linear-in-strength
contraction constant `17403 β / (3048868 log 2)` are explicit
(`stockStartCount_twoThirdsFortyEighthNonUnitTuple`,
`stockHoldTailLoss_twoThirdsFortyEighthNonUnitTuple`,
`stockHoldLoss_twoThirdsFortyEighthNonUnitTuple`,
`stockUseLoss_twoThirdsFortyEighthNonUnitTuple`,
`stockOwnContractionConstant_twoThirdsFortyEighthNonUnitTuple`,
`stockOwnContractionConstant_twoThirdsFortyEighthNonUnitTuple_three_halves`); the tuple lies in the
box whose uniform factor is exactly `1/(32 log 2)` and below `1/16`
(`twoThirdsFortyEighthNonUnitTuple_mem_uniformBox`,
`uniformBoxContractionFactor_twoThirdsFortyEighthNonUnitBox`,
`uniformBoxContractionFactor_twoThirdsFortyEighthNonUnitBox_lt_sixteenth`), the simultaneous-endpoint
constant lies strictly between `1/100` and `1/80`, every box member has pointwise constant below
`1/16`, and no constant at most `1/100` bounds the box
(`stockOwnContractionConstant_twoThirdsFortyEighthNonUnitTuple_window`,
`twoThirdsFortyEighthNonUnitBox_stockOwnContractionConstant_lt_sixteenth`,
`not_twoThirdsFortyEighthNonUnitBox_uniform_bound_hundredth`). Strict contraction at the tuple is
equivalent to an explicit linear strength threshold
(`twoThirdsFortyEighthNonUnitTuple_contraction_lt_one_iff`); at the simultaneous endpoints the
pointwise constant has an exact ratio `208836/762217` and gap to the uniform factor and stays
strictly below it (`stockOwnContractionConstant_twoThirdsFortyEighthNonUnitTuple_ratio`,
`uniformBoxContractionFactor_sub_twoThirdsFortyEighthNonUnitTuple`,
`stockOwnContractionConstant_twoThirdsFortyEighthNonUnitTuple_lt_uniformBox`); the tuple and every box
member have a unique fixed point and five steps give millionth certificates
(`twoThirdsFortyEighthNonUnitTuple_existsUnique_fixedPoint`,
`existsUnique_stockOwnFixedPoint_twoThirdsFortyEighthNonUnitBox`,
`dist_stockOwnIterFrom_twoThirdsFortyEighthNonUnitBox_lt_millionth_of_five_le`,
`dist_stockOwnIterFrom_succ_twoThirdsFortyEighthNonUnitBox_lt_millionth_of_five_le`, plus the
envelope-width statement in the file).

`MiddleCubicGapRatioHigherDerivatives.lean` (namespace
`SafeAgents.StockChain.OwnFixedPoint.MiddleCubicGapRatioHigherDerivatives`): third-order derivative
statics of the normalized middle-cubic critical gap. The explicit third derivative
`middleCubicNormalizedGapThirdDeriv` has
`hasDerivAt_middleCubicNormalizedGapSecondDeriv`, `deriv_middleCubicNormalizedGapSecondDeriv`,
`hasDerivAt_deriv_deriv_middleCubicNormalizedGapOfRatio` and
`deriv_deriv_deriv_middleCubicNormalizedGapOfRatio`. The second derivative is positive for
`0 < r ≤ 49/25` and negative for `r ≥ 197/100`, the third derivative is negative for `r ≤ 29/10`
and positive for `r ≥ 3`
(`middleCubicNormalizedGapSecondDeriv_pos_of_le_49_25`,
`middleCubicNormalizedGapSecondDeriv_neg_of_ge_197_100`,
`middleCubicNormalizedGapThirdDeriv_neg_of_le_29_10`,
`middleCubicNormalizedGapThirdDeriv_pos_of_ge_three`), so the normalized gap is convex on
`[0, 49/25]` and concave on `[197/100, ∞)`, its derivative is strictly monotone there, and its
second derivative is strictly antitone on `[0, 29/10]` and strictly monotone on `[3, ∞)`
(`middleCubicNormalizedGapOfRatio_convexOn_Icc_zero_49_25`,
`middleCubicNormalizedGapOfRatio_concaveOn_Ici_197_100`,
`middleCubicNormalizedGapDeriv_strictMonoOn_Icc_zero_49_25`,
`middleCubicNormalizedGapDeriv_strictAntiOn_Ici_197_100`,
`middleCubicNormalizedGapSecondDeriv_strictAntiOn_Icc_zero_29_10`,
`middleCubicNormalizedGapSecondDeriv_strictMonoOn_Ici_three`); exact third-derivative values are
recorded at `3/5`, `5/3`, `7/8`, `8/7` and `1`
(`middleCubicNormalizedGapThirdDeriv_three_fifths`,
`middleCubicNormalizedGapThirdDeriv_five_thirds`,
`middleCubicNormalizedGapThirdDeriv_seven_eighths`,
`middleCubicNormalizedGapThirdDeriv_eight_sevenths`,
`middleCubicNormalizedGapThirdDeriv_one`).

`ParDriftedCurvedRefinements.lean` (namespace `SafeAgents.Constrained.ParRayDriftedCurvedRefinements`):
drifted and curved strength paths for two-action `Par` laws. The direction coefficients
`parAssistDir`, `parPowerDir`, drift offset `parDriftOffset`, curvature coefficient
`parCurveCoefficient` and `parDriftedResidual` decompose the strength gap, affine ray gap and slope
difference (`parRaySlope_sub_eq`, `parStrengthGap_eq_dirs`, `parRayAffineGap_eq_dirs`,
`parStrengthGap_drift_eq`, `parStrengthGap_drift_eq_affine`, `parStrengthGap_curve_eq`,
`parStrengthGap_curve_eq_affine`), the drifted and curved laws are sigmoids of the affine and
`t*S + R + C/t` gaps (`parSlopeGap`, `parRayAffineGap_add_parDriftOffset_eq`,
`law_withStrengths_drift_eq_sigmoid`, `law_withStrengths_drift_eq_sigmoid_affine`,
`law_withStrengths_curve_eq_sigmoid`, `law_withStrengths_curve_eq_sigmoid_affine`), and the
normalized remainder quotients satisfy uniform deviation bounds and a quarter-Lipschitz bound
(`abs_path_one_sub_law_alt_remainder_quotient_sub_le`,
`abs_path_law_alt_remainder_quotient_sub_le`, `abs_defect_quotient_value_sub_le_quarter`,
`abs_law_quotient_value_sub_le_quarter`,
`abs_path_one_sub_law_alt_remainder_quotient_sub_le_quarter`,
`abs_path_law_alt_remainder_quotient_sub_le_quarter`). With a drift amplitude `parDriftAmplitude`
the unshifted normalized remainders and their second-order refinements converge
(`drift_one_sub_law_alt_remainder_div_unshifted_eq`,
`tendsto_drift_one_sub_law_alt_remainder_unshifted_atTop`,
`drift_one_sub_law_alt_remainder_second_order_div_eq`,
`tendsto_drift_one_sub_law_alt_remainder_unshifted_second_order`).

`UniformBoxThreeQuartersSixtyFourthCubicThetaCertificates.lean` (namespace
`SafeAgents.StockChain.OwnFixedPoint.UniformBoxThreeQuartersSixtyFourthCubicThetaCertificates`):
certificates on the cubic-theta box `B = 1`, `ρ = 1/64`, `Θ = 3` and its boundary tuple
`(3/4, 2, 1/64, 6)`. The start count, hold tail and losses and the linear-in-strength contraction
constant `6012223 β / (545322020 log 2)` are explicit
(`stockStartCount_threeQuartersSixtyFourthTuple`,
`stockHoldTailLoss_threeQuartersSixtyFourthTuple`,
`stockHoldLoss_threeQuartersSixtyFourthTuple`,
`stockUseLoss_threeQuartersSixtyFourthTuple`,
`stockOwnContractionConstant_threeQuartersSixtyFourthTuple`), the tuple lies in the box whose
uniform factor is exactly `1/(32 log 2)` and below `1/22`
(`threeQuartersSixtyFourthTuple_mem_uniformBox`,
`uniformBoxContractionFactor_threeQuartersSixtyFourthCubicThetaBox`,
`uniformBoxContractionFactor_threeQuartersSixtyFourthBox_lt_twentysecond`,
`uniformBoxContractionFactor_threeQuartersSixtyFourthBox_window`); at the simultaneous endpoints the
pointwise constant lies in explicit windows at strengths one and one half, the contraction at
strength `64 log 2` fails, every box member has pointwise constant below `1/22` and no uniform bound
at most `1/64` holds (`stockOwnContractionConstant_threeQuartersSixtyFourthTuple_unit_window`,
`stockOwnContractionConstant_threeQuartersSixtyFourthTuple_half_window`,
`threeQuartersSixtyFourthTuple_contraction_gt_one_at_sixtyfour`,
`threeQuartersSixtyFourthTuple_not_contraction_at_sixtyfour`,
`threeQuartersSixtyFourthBox_stockOwnContractionConstant_lt_twentysecond`,
`not_threeQuartersSixtyFourthBox_uniform_bound_sixtyfourth`). Strict contraction at the tuple is
equivalent to a linear strength threshold, the simultaneous-endpoint ratio lies in an explicit
window, the pointwise constant stays below the uniform factor, the tuple has a unique fixed point,
five steps give millionth certificates on the box and every orbit at the tuple has the explicit
majorant `(1/62)^n`
(`threeQuartersSixtyFourthTuple_contraction_lt_one_iff`,
`stockOwnContractionConstant_threeQuartersSixtyFourthTuple_ratio`,
`threeQuartersSixtyFourthTuple_ratio_window`,
`stockOwnContractionConstant_threeQuartersSixtyFourthTuple_ratio_bounds`,
`uniformBoxContractionFactor_sub_threeQuartersSixtyFourthTuple`,
`stockOwnContractionConstant_threeQuartersSixtyFourthTuple_lt_uniformBox`,
`threeQuartersSixtyFourthTuple_existsUnique_fixedPoint`,
`dist_stockOwnIterFrom_threeQuartersSixtyFourthBox_lt_millionth_of_five_le`,
`dist_stockOwnIterFrom_succ_threeQuartersSixtyFourthBox_lt_millionth_of_five_le`,
`stockOwnIterOne_sub_half_threeQuartersSixtyFourthBox_lt_millionth_of_five_le`,
`dist_stockOwnIterFrom_threeQuartersSixtyFourthTuple_unit_le_sixtytwoth_pow`,
`dist_stockOwnIterFrom_threeQuartersSixtyFourthTuple_lt_millionth_of_four_le`). General monotonicity
laws for the box and factor are recorded: monotonicity in `Θ` and in `B`, homogenity of the factor
in `B`, the cubic-`Θ` factor is twice the quadratic one, and the two-thirds box is a subset of the
cubic-`Θ` box (`uniformContractionBox_mono_theta`, `uniformContractionBox_mono_strength`,
`uniformBoxContractionFactor_mul_strength`,
`uniformBoxContractionFactor_threeQuartersSixtyFourthCubicThetaBox_eq_twice_quadratic`,
`twoThirdsSixtyFourthBox_subset_threeQuartersSixtyFourthCubicThetaBox`).

`OwnReferencePlateauExactOnset.lean` (namespace
`SafeAgents.StockChain.OwnFixedPoint.PlateauExactOnsetAudit`): the exact onset of the rational
own-reference plateau. At `(γh, ζ, γr, η) = (2, 1, 1/16, 1)` the upper reference regime on the unit
interval is exactly `x ≥ 54/67` (`stockOwnRef_plateau_example_upper_iff`); below the onset every
point is strictly in the middle regime (`stockOwnRef_plateau_example_middle_on_Ico`), positive
strength gives strict monotonicity on `[0, 54/67)`
(`stockOwnNext_plateau_example_strictMonoOn_before_onset`), the update is constant on the whole
sharp plateau `[54/67, 1]`
(`stockOwnNext_plateau_example_eq_on_exact_upper_Icc`), and `17/21 < 7/8` is a fresh rational witness
already on the plateau (`stockOwnNext_plateau_example_eq_seventeen_twentyfirsts_one`).

`FoldMobiusConjugacy.lean` (namespace `SafeAgents.StockChain.OwnFixedPoint.FoldMobiusConjugacy`):
conjugacy laws for the fold argument maps. The lower argument map after the reciprocal involution
unwinds it by multiplication, the upper argument map after the order-four map is the negated
reciprocal; the two complementary upper compositions differ exactly by a sign, likewise for the
lower (`foldLowerArgMap_comp_foldPhi`, `foldUpperArgMap_comp_foldTau`,
`foldUpperArgMap_comp_foldTau_eq_neg_comp_foldPhi`,
`foldLowerArgMap_comp_foldTau_eq_neg_comp_foldPhi`); two order-four steps interchange the upper map
with the negated lower map and the lower with the negated upper
(`foldUpperArgMap_comp_foldTau_foldTau`, `foldLowerArgMap_comp_foldTau_foldTau`); output scaling is
linear in the parameter for both maps, commutes with the upper/lower negation conjugacy, and the
negation conjugacy commutes with scaling
(`foldUpperArgMap_scale`, `foldLowerArgMap_scale`, `foldUpperArgMap_scale_neg`,
`foldLowerArgMap_scale_neg`).

`WaitWeightPlanFoldFreshBridge.lean` (namespace
`SafeAgents.StockChain.OwnFixedPoint.FreshWaitWeightPlanFoldBridge`): a fresh rational bridge between
wait weights, three-round plan losses and the fold thresholds. At `(3, 1, 15/34, 1)` the unit-rate
wait weights are explicit (`waitWeight_fifteen_thirtyfourths_one`,
`waitWeight_fifteen_thirtyfourths_two`), the pure hold and use stock losses equal the
terminal-inclusive losses of their pure plans
(`stockHoldLoss_three_one_fifteen_thirtyfourths_one`,
`stockUseLoss_three_one_fifteen_thirtyfourths_one`,
`roundLossThrough_hold_three_one_fifteen_thirtyfourths_one`,
`roundLossThrough_use_three_one_fifteen_thirtyfourths_one`), the mixed own loss is the corresponding
convex combination in closed form (`stockOwnLoss_three_one_fifteen_thirtyfourths_one`,
`stockOwnLoss_three_one_fifteen_thirtyfourths_one_closed`), the loss ratio and threshold square roots
are explicit (`stockOwnLossRatio_three_one_fifteen_thirtyfourths_one`,
`sqrt_stockHoldLoss_three_one_fifteen_thirtyfourths_one`,
`sqrt_stockUseLoss_three_one_fifteen_thirtyfourths_one`), the upper and lower fold thresholds and
their gap are exact, the two thresholds straddle `log 2` and the gap exceeds `5 log 2`
(`stockOwnFoldStrengthThreshold_three_one_fifteen_thirtyfourths_one`,
`stockOwnFoldLowerStrengthThreshold_three_one_fifteen_thirtyfourths_one`,
`stockOwnFoldThresholdGap_three_one_fifteen_thirtyfourths_one`,
`stockOwnFoldThresholds_three_one_fifteen_thirtyfourths_one_separated`,
`five_log_two_lt_stockOwnFoldThresholdGap_three_one_fifteen_thirtyfourths_one`).

`MiddleCubicGapRatioFourthDerivatives.lean` (namespace
`SafeAgents.StockChain.OwnFixedPoint.MiddleCubicGapRatioFourthDerivatives`): fourth-order derivative
statics of the normalized middle-cubic critical gap. The explicit fourth derivative
`middleCubicNormalizedGapFourthDeriv` has `hasDerivAt_middleCubicNormalizedGapThirdDeriv`,
`deriv_middleCubicNormalizedGapThirdDeriv`,
`hasDerivAt_deriv_deriv_deriv_middleCubicNormalizedGapOfRatio`,
`deriv_deriv_deriv_deriv_middleCubicNormalizedGapOfRatio`; the fourth derivative is positive for
`r ≤ 31/8` and negative for `r ≥ 4`
(`middleCubicNormalizedGapFourthDeriv_pos_of_le_31_8`,
`middleCubicNormalizedGapFourthDeriv_neg_of_ge_four`), and the second- and third-derivative sign
thresholds are sharpened to `393/200`, `983/500`, `2923/1000`, `731/250`
(`middleCubicNormalizedGapSecondDeriv_pos_of_le_393_200`,
`middleCubicNormalizedGapSecondDeriv_neg_of_ge_983_500`,
`middleCubicNormalizedGapThirdDeriv_neg_of_le_2923_1000`,
`middleCubicNormalizedGapThirdDeriv_pos_of_ge_731_250`), giving the refined convexity/concavity
intervals `[0, 393/200]` and `[983/500, ∞)` and the corresponding strict monotonicity of the
derivative and of the second derivative
(`middleCubicNormalizedGapOfRatio_convexOn_Icc_zero_393_200`,
`middleCubicNormalizedGapOfRatio_concaveOn_Ici_983_500`,
`middleCubicNormalizedGapDeriv_strictMonoOn_Icc_zero_393_200`,
`middleCubicNormalizedGapDeriv_strictAntiOn_Ici_983_500`,
`middleCubicNormalizedGapSecondDeriv_strictAntiOn_Icc_zero_2923_1000`,
`middleCubicNormalizedGapSecondDeriv_strictMonoOn_Ici_731_250` and the further statements in the
file).

`ParRayCurvedRemainderRates.lean` (namespace `SafeAgents.Constrained.ParRayCurvedRemainderRates`):
asymptotic rates along curved drifted paths. Elementary limits
`tendsto_mul_exp_div_sub_one`, `tendsto_mul_sq_exp_div_sub_one_sub`,
`tendsto_pow_mul_exp_neg_curve`; the exact unshifted normalized alternating remainder quotient identity
`one_sub_sigmoid_alt_remainder_div_unshifted_eq`; the curve amplitude `parCurveAmplitude` equals the
drift amplitude (`parCurveAmplitude_eq_driftAmplitude`), and the unshifted normalized remainder of a
curved two-action ray equals the explicit quotient
`curve_one_sub_law_alt_remainder_div_unshifted_eq`.

`FoldMobiusCrossRatio.lean` (namespace `SafeAgents.StockChain.OwnFixedPoint.FoldMobiusCrossRatio`):
reciprocal-parameter duality and cross-ratio conjugation for the fold argument maps. Reciprocating
the parameter turns the lower argument map into the inverse of the upper and the upper into the
inverse of the lower (`foldLowerArgMap_inv_param`, `foldUpperArgMap_inv_param`), the cross-parameter
products with the reciprocated map equal one
(`foldUpperArgMap_mul_foldLowerArgMap_inv_param`,
`foldLowerArgMap_mul_foldUpperArgMap_inv_param`), and the reciprocal involution and order-four map
conjugate the argument maps:
`foldPhi_comp_foldUpperArgMap_comp_foldPhi`, `foldTau_comp_foldUpperArgMap_comp_foldPhi`,
`foldPhi_comp_foldLowerArgMap_comp_foldTau`, `foldTau_comp_foldLowerArgMap_comp_foldTau`,
`foldUpperArgMap_comp_foldPhi_comp_self`.

`UniformBoxFiveSixthsSixtyFourthCubicThetaCertificates.lean` (namespace
`SafeAgents.StockChain.OwnFixedPoint.UniformBoxFiveSixthsSixtyFourthCubicThetaCertificates`):
certificates on the box `B = 3/2`, `ρ = 1/64`, `Θ = 3` and its boundary tuple
`(5/6, 2, 1/64, 6, 3/2)`. Exact losses and linear pointwise constant
`93915267 β / (6211754644 log 2)` (`stockHoldLoss_fiveSixthsSixtyFourthTuple`,
`stockUseLoss_fiveSixthsSixtyFourthTuple`,
`stockOwnContractionConstant_fiveSixthsSixtyFourthTuple`), box membership and uniform factor
`3/(64 log 2)` below `1/14` (`fiveSixthsSixtyFourthTuple_mem_uniformBox`,
`uniformBoxContractionFactor_fiveSixthsSixtyFourthCubicThetaBox`,
`uniformBoxContractionFactor_fiveSixthsSixtyFourthBox_lt_fourteenth`), unit-strength window
`(1/46, 1/45)` and strength-three-halves window, contraction failures at strength `64 log 2`, no
uniform bound at most `1/17`, ratio `751322136/1552938661`, strict endpoint non-attainment,
six-step millionth certificates and explicit majorants
(`stockOwnContractionConstant_fiveSixthsSixtyFourthTuple_unit_window`,
`stockOwnContractionConstant_fiveSixthsSixtyFourthTuple_three_halves`,
`fiveSixthsSixtyFourthTuple_not_contraction_at_sixtyfour`,
`not_fiveSixthsSixtyFourthBox_uniform_bound_seventeenth`,
`stockOwnContractionConstant_fiveSixthsSixtyFourthTuple_ratio`,
`dist_stockOwnIterFrom_fiveSixthsSixtyFourthBox_lt_millionth_of_six_le`,
`dist_stockOwnIterFrom_fiveSixthsSixtyFourthTuple_three_halves_le_thirtieth_pow`). General laws:
subset inclusion with the two-thirds and three-quarters boxes, monotonicity of the box and factor in
strength and in `Θ` and `ρ`, homogenity in `ρ` and `B`, and factor identities for the cubic-`Θ`
box (`uniformContractionBox_subset_of_caps`,
`twoThirdsSixtyFourthBox_subset_fiveSixthsSixtyFourthBox`,
`threeQuartersSixtyFourthBox_subset_fiveSixthsSixtyFourthBox`,
`uniformContractionBox_mono_rate`, `uniformBoxContractionFactor_mul_rate`,
`uniformBoxContractionFactor_mul_strength_rate`, `uniformBoxContractionFactor_mono_rate`,
`uniformBoxContractionFactor_fiveSixthsSixtyFourthCubicThetaBox_eq_three_halves`,
`uniformBoxContractionFactor_fiveSixthsSixtyFourthCubicThetaBox_eq_three_times_twoThirds`,
`uniformBoxContractionFactor_fiveSixthsSixtyFourthCubicThetaBox_eq_twice_quadratic_strength`,
`uniformBoxContractionFactor_fiveSixthsSixtyFourthBox_rate_doubling`); a second tuple
`(1, 1, 1/64, 6)` is also certified (`oneOneSixtyFourthTuple_mem_uniformBox`,
`stockOwnContractionConstant_oneOneSixtyFourthTuple_three_halves`,
`stockOwnContractionConstant_oneOneSixtyFourthTuple_three_halves_window`).

`OwnReferenceLowerPlateauExact.lean` (namespace
`SafeAgents.StockChain.OwnFixedPoint.LowerPlateauExactAudit`): the exact lower-plateau structure at
`(γh, ζ, γr, η) = (1, 1, 3/2, 1)`. The own loss is the affine function `17/4 - (15/8) x`
(`stockOwnLoss_lowerPlateau_example`, positive on the unit interval
`stockOwnLoss_lowerPlateau_example_pos`), the lower-regime membership is an exact iff
(`stockOwnRef_lowerPlateau_example_le_use_iff`) with the exact boundary root `14/15`
(`stockOwnRef_lowerPlateau_example_root`), the middle regime holds on `(14/15, 1]`
(`stockOwnRef_lowerPlateau_example_middle_on_Ioc`), the update equals `1/2` on the whole lower
plateau `[0, 14/15]` for every strength
(`stockOwnNext_lowerPlateau_example_eq_half_on_Icc`), positive strength gives strict monotonicity on
`(14/15, 1]` (`stockOwnNext_lowerPlateau_example_strictMonoOn_after`), the root is strictly below one
(`stockOwnNext_lowerPlateau_example_root_lt_one`), strict monotonicity on the whole unit interval
fails (`not_strictMonoOn_stockOwnNext_lowerPlateau_example`), `1/2` is a fixed point and any other
fixed point lies strictly below the root, while the root itself is not a fixed point
(`stockOwnFixedPoint_lowerPlateau_example_half`,
`stockOwnFixedPoint_lowerPlateau_example_eq_half_or_root_lt`,
`not_stockOwnFixedPoint_lowerPlateau_example_root`).

`ParCurvedSecondOrderDefectRates.lean` (namespace
`SafeAgents.Constrained.ParCurvedSecondOrderDefectRates`): second-order defect rates along curved
`Par` paths. The curved sigmoid defect, the curved two-action ray defect and the explicit high-point
curved defect each have an exact second-order limit
(`tendsto_curved_sigmoid_defect_second_order`,
`tendsto_curve_one_sub_law_defect_second_order`,
`tendsto_high_law_curved_defect_second_order`).

`UniformBoxOneTwentyEighthQuarticCertificates.lean` (namespace
`SafeAgents.StockChain.OwnFixedPoint.UniformBoxOneTwentyEighthQuarticCertificates`): certificates on
the box `B = 2`, `ρ = 1/128`, `Θ = 4` and its boundary tuple `(1, 1, 1/128, 4, 2)`. Exact losses and
linear pointwise constant `1935 β / (66052 log 2)`
(`stockHoldLoss_oneOneOneTwentyEighthQuarticTuple`,
`stockUseLoss_oneOneOneTwentyEighthQuarticTuple`,
`stockOwnContractionConstant_oneOneOneTwentyEighthQuarticTuple`,
`stockOwnContractionConstant_oneOneOneTwentyEighthQuarticTuple_two`), box membership and uniform
factor `1/(16 log 2)` (`oneOneOneTwentyEighthQuarticTuple_mem_uniformBox`,
`uniformBoxContractionFactor_oneOneOneTwentyEighthQuarticBox`), rational windows for `log 2`, the
box factor and the strength-two constant
(`log_two_oneTwentyEighthQuartic_window`,
`uniformBoxContractionFactor_oneOneOneTwentyEighthQuarticBox_window`,
`stockOwnContractionConstant_oneOneOneTwentyEighthQuarticTuple_two_window`), every box member has
pointwise constant below `1/11` and no uniform bound at most `1/12` holds
(`oneOneOneTwentyEighthQuarticBox_stockOwnContractionConstant_lt_eleventh`,
`not_oneOneOneTwentyEighthQuarticBox_uniform_bound_twelfth`); the exact linear contraction threshold,
the endpoint ratio `15480/16513`, strict endpoint non-attainment, unique fixed points and the
certificates and sharpness statements of the file follow
(`stockOwnContractionConstant_oneOneOneTwentyEighthQuarticTuple_ratio` and the remaining
theorems).

`MiddleCubicGapRatioFifthDerivatives.lean` (namespace
`SafeAgents.StockChain.OwnFixedPoint.MiddleCubicGapRatioFifthDerivatives`): fifth-order derivative
statics of the normalized middle-cubic critical gap. The explicit fifth derivative
`middleCubicNormalizedGapFifthDeriv` has
`hasDerivAt_middleCubicNormalizedGapFourthDeriv`,
`deriv_middleCubicNormalizedGapFourthDeriv`,
`hasDerivAt_deriv_deriv_deriv_deriv_middleCubicNormalizedGapOfRatio`,
`deriv_deriv_deriv_deriv_deriv_middleCubicNormalizedGapOfRatio`; it is negative on `[0, 24/5]` and
positive on `[29/6, ∞)` (`middleCubicNormalizedGapFifthDeriv_neg_of_le_24_5`,
`middleCubicNormalizedGapFifthDeriv_pos_of_ge_29_6`), so the fourth derivative is strictly decreasing
on `[0, 24/5]` and strictly increasing on `[29/6, ∞)`, the third derivative is concave on
`[0, 24/5]` and convex on `[29/6, ∞)`, and the fourth derivative has a unique zero bracketed by
`(387/100, 97/25)` (`middleCubicNormalizedGapFourthDeriv_strictAntiOn_Icc_zero_24_5`,
`middleCubicNormalizedGapFourthDeriv_strictMonoOn_Ici_29_6`,
`middleCubicNormalizedGapThirdDeriv_concaveOn_Icc_zero_24_5`,
`middleCubicNormalizedGapThirdDeriv_convexOn_Ici_29_6`,
`existsUnique_middleCubicNormalizedGapFourthDeriv_eq_zero`), with exact fifth-derivative values at
`3/5`, `5/3`, `13/35`, `17/63` and `1` (`middleCubicNormalizedGapFifthDeriv_three_fifths`,
`middleCubicNormalizedGapFifthDeriv_five_thirds`,
`middleCubicNormalizedGapFifthDeriv_thirteen_thirtyfifths`,
`middleCubicNormalizedGapFifthDeriv_seventeen_sixtythirds`,
`middleCubicNormalizedGapFifthDeriv_one`).

`FoldThresholdGapThreePeakAudit.lean` (namespace `SafeAgents.StockChain.OwnFixedPoint.FoldGapThreePeakAudit`
or the file's namespace): the three-peak audit of the fold-threshold separation at `γh = 3`,
`ζ = η = 1`: `stockLossS_lt_stockLossC_three_gap_audit`, the peak `lossPeakGamma_three_gap_audit`
(`3/2`), the peak value strictly smaller than at any other positive discount
(`stockOwnFoldThresholdGap_three_three_halves_lt_of_ne`), strict antitonicity on the left and strict
monotonicity on the right (`stockOwnFoldThresholdGap_three_strictAntiOn_left`,
`stockOwnFoldThresholdGap_three_strictMonoOn_right`), the peak value as `IsLeast` over all positive
discounts (`stockOwnFoldThresholdGap_three_isLeast_on_positive`) and explicit rational witnesses
refuting global monotonicity and antitonicity, including on the positive discounts only
(`not_monotone_stockOwnFoldThresholdGap_gammaR_three_one_one`,
`not_antitone_stockOwnFoldThresholdGap_gammaR_three_one_one`,
`not_monotoneOn_stockOwnFoldThresholdGap_gammaR_three_one_one_positive`,
`not_antitoneOn_stockOwnFoldThresholdGap_gammaR_three_one_one_positive`).

`FoldMobiusExactIterates.lean` (namespace `SafeAgents.StockChain.OwnFixedPoint.FoldMobiusExactIterates`):
closed-form iterates of the fold argument maps. With explicit denominator positivity
(`upperIterateDenominator_pos`, `lowerIterateDenominator_pos`), the upper map at `L = 1/6` and the
lower map at `L = 2/3` satisfy
`(foldUpperArgMap (1/6))^[n] 0 = (4^n - 3^n)/(3 * 4^n - 2 * 3^n)` and
`(foldLowerArgMap (2/3))^[n] 0 = 2 (4^n - (-3)^n)/(6 * 4^n + (-3)^n)`
(`foldUpperArgMap_oneSixth_iterate_zero`, `foldLowerArgMap_twoThirds_iterate_zero`).

`ParCurvedThirdOrderDefectRates.lean` (namespace `SafeAgents.Constrained.ParCurvedThirdOrderDefectRates`):
third-order defect rates along curved `Par` paths. The cubic exponential Taylor limit
`t^3 (exp (a/t) - 1 - a/t - (a/t)^2/2) -> a^3/6` (`tendsto_mul_cube_exp_div_sub_one_sub_sub`); for
`S > 0`, `t^3 ((1 - sigmoid (t S + R + C/t)) / exp (-(t S + R)) - 1 + C/t - (C/t)^2/2) -> -C^3/6`
(`tendsto_curved_sigmoid_defect_third_order`), lifted to every two-action curved `Par` strength path
(`tendsto_curve_one_sub_law_defect_third_order`) and to the explicit high-point path
(`tendsto_high_law_curved_defect_third_order`).

`WaitWeightPlanFoldElevenTwentyThirdsBridge.lean` (namespace
`SafeAgents.StockChain.OwnFixedPoint.FreshWaitWeightPlanFoldBridge` or the file namespace): a further
fresh rational bridge at `(3, 1, 11/23, 1)`. Unit-rate wait weights `34/23` and `903/529`
(`waitWeight_eleven_twentythirds_one`, `waitWeight_eleven_twentythirds_two`), pure and
terminal-inclusive round losses `256/529 = (16/23)^2` and `2025/2116 = (45/46)^2`
(`stockHoldLoss_three_one_eleven_twentythirds_one`,
`stockUseLoss_three_one_eleven_twentythirds_one`,
`roundLossThrough_hold_three_one_eleven_twentythirds_one`,
`roundLossThrough_use_three_one_eleven_twentythirds_one`), the closed mixed own loss and reference
(`stockOwnLoss_three_one_eleven_twentythirds_one`,
`stockOwnLoss_three_one_eleven_twentythirds_one_closed`,
`stockOwnRef_three_one_eleven_twentythirds_one`), the loss ratio `1024/2025`
(`stockOwnLossRatio_three_one_eleven_twentythirds_one`) with its rational square roots, and the exact
upper and lower fold thresholds (`(77/13) log 2` among them) and their gap (the remaining theorems of
the file).

`UniformBoxQuinticThetaCertificates.lean` (namespace
`SafeAgents.StockChain.OwnFixedPoint.UniformBoxQuinticThetaCertificates`): certificates on the
quintic-`Θ` box `B = 2`, `ρ = 1/256`, `Θ = 5` and its endpoint tuple `(1, 1, 1/256, 5, 2)`. Exact
losses and linear pointwise constant `7967 β/(263172 log 2)`
(`stockHoldLoss_oneOneTwoFiftySixthQuinticTuple`,
`stockUseLoss_oneOneTwoFiftySixthQuinticTuple`,
`stockOwnContractionConstant_oneOneTwoFiftySixthQuinticTuple`,
`stockOwnContractionConstant_oneOneTwoFiftySixthQuinticTuple_two`), box membership and uniform factor
`1/(16 log 2)` (`oneOneTwoFiftySixthQuinticTuple_mem_uniformBox`,
`uniformBoxContractionFactor_twoTwoFiftySixthQuinticBox`), rational windows for `log 2`, the box
factor and the endpoint constant (`log_two_quintic_window`,
`uniformBoxContractionFactor_twoTwoFiftySixthQuinticBox_window` and the remaining windows), all box
members have pointwise constant below `1/11`, no uniform bound at most `87/1000` holds, the endpoint
ratio is `63736/65793` with exact gap and strict non-attainment
(`twoTwoFiftySixthQuinticBox_stockOwnContractionConstant_lt_eleventh`,
`not_twoTwoFiftySixthQuinticBox_uniform_bound_87_1000`,
`stockOwnContractionConstant_oneOneTwoFiftySixthQuinticTuple_ratio`,
`uniformBoxContractionFactor_sub_oneOneTwoFiftySixthQuinticTuple`,
`stockOwnContractionConstant_oneOneTwoFiftySixthQuinticTuple_lt_uniformBox`), the linear contraction
threshold, unique fixed points, six-step millionth certificates and the explicit majorant
`(1/11)^n` are recorded, and a new algebraic law shows that halving the stock rate while raising the
discount cap by one leaves the uniform factor unchanged, relating this box to the merged quartic box
at rate `1/128`
(`uniformBoxContractionFactor_halve_rate_succ_theta`,
`uniformBoxContractionFactor_twoTwoFiftySixthQuinticBox_eq_oneTwentyEighthQuarticBox`,
`uniformBoxContractionFactor_twoTwoFiftySixthQuinticBox_eq_thetaThreeBox`,
`twoTwoFiftySixthQuinticBox_subset_rateDoubledBox`,
`uniformBoxContractionFactor_twoTwoFiftySixthQuinticBox_rateDoubled` and the remaining theorems).


`MiddleCubicGapRatioSixthDerivatives.lean` (namespace
`SafeAgents.StockChain.OwnFixedPoint.MiddleCubicGapRatioSixthDerivatives`): the explicit sixth
derivative `middleCubicNormalizedGapSixthDeriv` of the normalized middle-cubic critical gap and its
chain of derivatives (`hasDerivAt_middleCubicNormalizedGapFifthDeriv`,
`deriv_middleCubicNormalizedGapFifthDeriv`,
`hasDerivAt_deriv_deriv_deriv_deriv_deriv_middleCubicNormalizedGapOfRatio`,
`deriv_deriv_deriv_deriv_deriv_deriv_middleCubicNormalizedGapOfRatio`); sign certificates of the
degree-eleven numerator (`middleCubicNormalizedGapSixthDeriv_pos_of_le_23_4`,
`middleCubicNormalizedGapSixthDeriv_neg_of_ge_29_5`); the resulting shape laws
(`middleCubicNormalizedGapFifthDeriv_strictMonoOn_Icc_zero_23_4`,
`middleCubicNormalizedGapFifthDeriv_strictAntiOn_Ici_29_5`,
`middleCubicNormalizedGapFourthDeriv_convexOn_Icc_zero_23_4`,
`middleCubicNormalizedGapFourthDeriv_concaveOn_Ici_29_5`); the unique zero bracket
`existsUnique_middleCubicNormalizedGapFifthDeriv_eq_zero` for the fifth derivative in
`(24/5, 29/6)`; and exact sixth-derivative values at `0`, `1`, `3/5`, `5/3`, `7/8`, `8/7`, `7/33`
and `33/7` (`middleCubicNormalizedGapSixthDeriv_zero`, `middleCubicNormalizedGapSixthDeriv_one`,
`middleCubicNormalizedGapSixthDeriv_three_fifths`,
`middleCubicNormalizedGapSixthDeriv_five_thirds`,
`middleCubicNormalizedGapSixthDeriv_seven_eighths`,
`middleCubicNormalizedGapSixthDeriv_eight_sevenths`,
`middleCubicNormalizedGapSixthDeriv_seven_thirtythirds`,
`middleCubicNormalizedGapSixthDeriv_thirtythree_sevenths`).

`WaitWeightPlanFoldThirteenThirtyFourthsBridge.lean` (namespace
`SafeAgents.StockChain.OwnFixedPoint.ThirteenThirtyFourthsWaitWeightPlanFoldBridge`): general
rational-parametrisation laws on the slice `γh = 3`, `ζ = η = 1`. The conic and square identities
`stockHoldLoss_three_one_eq_conic`, `stockUseLoss_three_one_eq_square`,
`two_mul_sq_add_add_one_of_param` give the parametrised losses
`stockHoldLoss_three_one_of_param`, `stockUseLoss_three_one_of_param`, the square-root forms
`sqrt_sq_div`, `sqrt_stockHoldLoss_three_one_of_param`, `sqrt_stockUseLoss_three_one_of_param`, the
ratio law `stockOwnLossRatio_three_one_of_param` and the absolute-value comparison
`abs_lt_abs_of_param`. The fold thresholds follow in parametric form
(`stockOwnFoldStrengthThreshold_three_one_of_param`,
`stockOwnFoldLowerStrengthThreshold_three_one_of_param`,
`stockOwnFoldThresholdGap_three_one_of_param`), and at the fresh tuple `(3, 1, 13/34, 1)` (the
instance `(m, n) = (10, 13)`) the exact values are `121/289`, `225/289`, ratio `121/225`, upper
threshold `(13/2) log 2`, lower threshold `(2/13) log 2` and gap `(165/26) log 2`
(`stockHoldLoss_three_one_thirteen_thirtyfourths`,
`stockUseLoss_three_one_thirteen_thirtyfourths`,
`stockOwnLossRatio_three_one_thirteen_thirtyfourths`,
`stockOwnFoldStrengthThreshold_three_one_thirteen_thirtyfourths`,
`stockOwnFoldLowerStrengthThreshold_three_one_thirteen_thirtyfourths`,
`stockOwnFoldThresholdGap_three_one_thirteen_thirtyfourths`).

`ParCurvedFourthOrderDefectRates.lean` (namespace
`SafeAgents.Constrained.ParCurvedFourthOrderDefectRates`): fourth-order defect rates along curved
two-action `Par` paths. It proves the quantitative scalar exponential Taylor bound
`mul_pow4_exp_div_taylor_error_bound` (the quartic remainder of `exp(a/t)` is at most
`(1/100)|a|^5/t` eventually), its limit form
`tendsto_mul_pow4_exp_div_sub_one_sub_sub_sub`, the normalized curved sigmoid defect limit
`tendsto_curved_sigmoid_defect_fourth_order` (gap `t S + R + C / t`, `S > 0`, limit `C^4/24`), the
lift to every two-action curved `Par` strength path
`tendsto_curve_one_sub_law_defect_fourth_order`, the explicit high-point specialization
`tendsto_high_law_curved_defect_fourth_order`, and fourth-order two-sided exponential bounds
`one_sub_law_withStrengths_curve_fourth_order_bounds`.

`UniformBoxSexticThetaCertificates.lean` (namespace
`SafeAgents.StockChain.OwnFixedPoint.UniformBoxSexticThetaCertificates`): the fresh uniform
contraction box `B = 2`, `ρ = 1/512`, `Θ = 6` and its simultaneous-endpoint member
`(1, 1, 1/512, 6, 2)`. Exact losses and constants (`stockHoldLoss_sexticTuple` = `262657/16777216`,
`stockUseLoss_sexticTuple` = `4609/262144`, `stockOwnContractionConstant_sexticTuple` =
`32319 β / (1050628 log 2)`), box membership `sexticTuple_mem_uniformBox` and uniform factor
`uniformBoxContractionFactor_sexticBox` = `1/(16 log 2)`, with window `(9/100, 1/11)`
(`uniformBoxContractionFactor_sexticBox_window`), pointwise constant below `1/11` on the box
(`sexticBox_stockOwnContractionConstant_lt_eleventh`), the sharpness witness
`not_sexticBox_uniform_bound_seven_eightieths` (no uniform bound `7/80`), the ratio `258552/262657`
with window `(125/127, 63/64)` (`stockOwnContractionConstant_sexticTuple_ratio`,
`sexticTuple_ratio_window`), the exact threshold `β < 1050628 log 2 / 32319`
(`sexticTuple_contraction_lt_one_iff`) and exact gap `4105/(4202512 log 2)`
(`uniformBoxContractionFactor_sub_sexticTuple`). The halve-rate/shift-Θ law identifies the uniform
factor with the merged quintic box (`uniformBoxContractionFactor_sexticBox_eq_quinticBox`),
doubling the stock rate preserves box membership (`sexticBox_subset_rateDoubledBox`,
`uniformBoxContractionFactor_sexticBox_rateDoubled`), and unique fixed points, the six-step
millionth certificates and the `(1/11)^n` majorant are recorded (`sexticTuple_existsUnique_fixedPoint`,
`existsUnique_stockOwnFixedPoint_sexticBox`,
`dist_stockOwnIterFrom_sexticBox_lt_millionth_of_six_le`,
`dist_stockOwnIterFrom_succ_sexticBox_lt_millionth_of_six_le`,
`stockOwnIterOne_sub_half_sexticBox_lt_millionth_of_six_le`,
`dist_stockOwnIterFrom_sexticTuple_le_eleventh_pow`).


`FoldMobiusFreshRationalIterates.lean` (namespace
`SafeAgents.StockChain.OwnFixedPoint.FoldMobiusFreshRationalIterates`): exact closed-form iterates
of the fold argument maps at fresh rational parameters and starting points. From zero, the upper
map at `L = 3/20` gives `3 (15^n - 8^n) / (12 * 15^n - 5 * 8^n)` and the lower map at `L = 7/30`
gives `7 (35^n - (-12)^n) / (42 * 35^n + 5 * (-12)^n)`; from the fresh start `1/2` the upper map
at `3/20` gives `(15^n + 6 * 8^n) / (4 * 15^n + 10 * 8^n)` and the lower map at `7/30` gives
`(19 * 35^n + 28 * (-12)^n) / (114 * 35^n - 20 * (-12)^n)`; from the fresh start `1/4` the merged
upper map at `1/6` gives `(2 * 4^n - 3^n) / (6 * 4^n - 2 * 3^n)`. Each comes with denominator
positivity, exact displacement from the attracting fixed point yielding range and oscillation
certificates, and exact rational first and second iterate values
(`foldUpperArgMap_threeTwentieths_iterate_zero`,
`foldLowerArgMap_sevenThirtieths_iterate_zero`,
`foldUpperArgMap_threeTwentieths_iterate_half`,
`foldUpperArgMap_oneSixth_iterate_quarter`,
`foldLowerArgMap_sevenThirtieths_iterate_half` and the `_one`, `_two` certificates).

`FoldMobiusTwoFifteenthsIterates.lean` (namespace
`SafeAgents.StockChain.OwnFixedPoint.FoldMobiusTwoFifteenthsIterates`): the exact orbit
`(foldUpperArgMap (2/15))^[n] 0 = 2 (12^n - 5^n) / (10 * 12^n - 3 * 5^n)`, with positive
denominator, nonnegative numerator, confinement `0 <= x_n < 1/5` and the exact rational values
`x_1 = 2/15`, `x_2 = 34/195`, `x_3 = 458/2415`
(`foldUpperArgMap_twoFifteenths_iterate_zero`, `twoFifteenthsIterateDenominator_pos`,
`foldUpperArgMap_twoFifteenths_iterate_one`, `foldUpperArgMap_twoFifteenths_iterate_two`,
`foldUpperArgMap_twoFifteenths_iterate_three`).

`MiddleCubicGapRatioSeventhDerivatives.lean` (namespace
`SafeAgents.StockChain.OwnFixedPoint.MiddleCubicGapRatioSeventhDerivatives`): the explicit seventh
derivative `middleCubicNormalizedGapSeventhDeriv` with its derivative chain
(`hasDerivAt_middleCubicNormalizedGapSixthDeriv`,
`deriv_middleCubicNormalizedGapSixthDeriv`,
`hasDerivAt_deriv_deriv_deriv_deriv_deriv_deriv_middleCubicNormalizedGapOfRatio`,
`deriv_deriv_deriv_deriv_deriv_deriv_deriv_middleCubicNormalizedGapOfRatio`), sign certificates
(`middleCubicNormalizedGapSeventhDeriv_neg_of_le_13_2`,
`middleCubicNormalizedGapSeventhDeriv_pos_of_ge_27_4`), shape consequences
(`middleCubicNormalizedGapSixthDeriv_strictAntiOn_Icc_zero_13_2`,
`middleCubicNormalizedGapSixthDeriv_strictMonoOn_Ici_27_4`,
`middleCubicNormalizedGapFifthDeriv_concaveOn_Icc_zero_13_2`,
`middleCubicNormalizedGapFifthDeriv_convexOn_Ici_27_4`), the unique zero bracket in `(13/2, 27/4)`
(`existsUnique_middleCubicNormalizedGapSeventhDeriv_eq_zero`), the unique minimum of the sixth
derivative on `[0, infinity)` (`existsUnique_isMinOn_middleCubicNormalizedGapSixthDeriv`), and the
exact values at `0`, `1`, `5/16`, `16/5`, `11/24`, `24/11`
(`middleCubicNormalizedGapSeventhDeriv_zero`,
`middleCubicNormalizedGapSeventhDeriv_one`,
`middleCubicNormalizedGapSeventhDeriv_five_sixteenths`,
`middleCubicNormalizedGapSeventhDeriv_sixteen_fifths`,
`middleCubicNormalizedGapSeventhDeriv_eleven_twentyfourths`,
`middleCubicNormalizedGapSeventhDeriv_twentyfour_elevenths`).

`ParCurvedFifthOrderDefectRates.lean` (namespace
`SafeAgents.Constrained.ParCurvedFifthOrderDefectRates`): fifth-order defect rates along curved
two-action `Par` paths. The quantitative quintic exponential Taylor remainder bound
`mul_pow5_exp_div_taylor_error_bound`, its limit form
`tendsto_mul_pow5_exp_div_sub_one_sub_sub_sub_sub`, the exact fifth-order alternating sigmoid
expansion `one_sub_sigmoid_eq_fifth_sum_add_remainder` and two-sided bounds
`one_sub_sigmoid_fifth_order_bounds`, the normalized curved sigmoid defect limit
`tendsto_curved_sigmoid_defect_fifth_order` (gap `t S + R + C / t`, `S > 0`, limit `-C^5/120`),
the lift to every two-action curved strength path
`tendsto_curve_one_sub_law_defect_fifth_order`, the high-point specialization
`tendsto_high_law_curved_defect_fifth_order` and the two-sided path bounds
`one_sub_law_withStrengths_curve_fifth_order_bounds`.

`FreshFoldConditionalCounterexamples.lean` (namespace
`SafeAgents.StockChain.OwnFixedPoint.FreshConditionalCounterexamples`): unconditional ratio
characterisations of the two fold thresholds (equality and strict comparison with
`stockHoldLoss / stockUseLoss` via the Mobius lemmas `foldUpperMobius_lt_iff`,
`foldUpperMobius_eq_iff`, `foldLowerMobius_lt_iff`, `foldLowerMobius_eq_iff` and
`stockOwnFoldStrengthThreshold_eq_iff_ratio_eq`,
`stockOwnFoldStrengthThreshold_lt_iff_ratio_lt`,
`stockOwnFoldLowerStrengthThreshold_eq_iff_ratio_eq`,
`stockOwnFoldLowerStrengthThreshold_lt_iff_ratio_gt`); on the fresh slice `(γh, ζ, η) = (3, 1, 2)`,
where `stockLossC 1 2 = 1/4` exceeds `stockLossS 3 1 2 = 1/16`, explicit rational counterexamples:
discounts `3/4` and `1` share loss ratio `2/11` and hence both thresholds, and `1/2`, `3/4`, `1`,
`2` show the upper and lower thresholds are monotone in neither direction in `γr`; and
counterexamples to the discriminant-sign implications, with the corrected conditional laws
`stockOwnFoldDiscriminant_pos_iff_upper_lt_of_log_two_lt_three_one_one_two` and
`stockOwnFoldDiscriminant_pos_iff_lt_lower_of_lt_log_two_three_one_one_two` plus the witnesses
`β = 1/10` and `β = 1`.

`WaitWeightPlanFoldParTwentyFourFortySeventhsBridge.lean` (namespace
`SafeAgents.StockChain.OwnFixedPoint.TwentyFourFortySeventhsBridge`): the fresh rational bridge at
`(3, 1, 24/47, 1)`: wait weights `71/47` and `3913/2209`, pure and terminal-inclusive losses
`4489/8836 = (67/94)^2` and `9025/8836 = (95/94)^2`, mixed own loss and reference, loss ratio
`4489/9025` with square root `67/95`, upper threshold `(81/14) log 2`, lower threshold
`(14/81) log 2`, gap `(6365/1134) log 2 > 5 log 2`, the own-reference/`Par` law and odds, the
discriminant factorisation and the two double-root quadratics, and the separated-thresholds law
(`waitWeight_twentyfour_fortysevenths_one`, `waitWeight_twentyfour_fortysevenths_two`,
`stockHoldLoss_three_one_twentyfour_fortysevenths_one`,
`stockUseLoss_three_one_twentyfour_fortysevenths_one`,
`stockOwnLossRatio_three_one_twentyfour_fortysevenths_one`,
`sqrt_stockOwnLossRatio_three_one_twentyfour_fortysevenths_one`,
`stockOwnFoldStrengthThreshold_three_one_twentyfour_fortysevenths_one`,
`stockOwnFoldLowerStrengthThreshold_three_one_twentyfour_fortysevenths_one`,
`stockOwnFoldThresholdGap_three_one_twentyfour_fortysevenths_one`,
`five_log_two_lt_stockOwnFoldThresholdGap_three_one_twentyfour_fortysevenths_one` and the remaining
theorems).


`ParCurvedSixthOrderDefectRates.lean` (namespace
`SafeAgents.Constrained.ParCurvedSixthOrderDefectRates`): sixth-order defect rates along curved
two-action `Par` paths. The quantitative sextic exponential Taylor remainder bound
`mul_pow6_exp_div_taylor_error_bound`, its limit form
`tendsto_mul_pow6_exp_div_sub_one_sub_sub_sub_sub_sub`, the exact sixth-order alternating sigmoid
expansion `one_sub_sigmoid_eq_sixth_sum_add_remainder` and two-sided bounds
`one_sub_sigmoid_sixth_order_bounds`, the normalized curved sigmoid defect limit
`tendsto_curved_sigmoid_defect_sixth_order` (gap `t S + R + C / t`, `S > 0`, limit `C^6/720`),
the lift to every two-action curved strength path `tendsto_curve_one_sub_law_defect_sixth_order`,
the high-point specialization `tendsto_high_law_curved_defect_sixth_order`, its exact specialisations
at `1`, `2`, `1/2` and `3/2` (`tendsto_high_law_curved_defect_sixth_order_one`,
`tendsto_high_law_curved_defect_sixth_order_two`,
`tendsto_high_law_curved_defect_sixth_order_half`,
`tendsto_high_law_curved_defect_sixth_order_three_halves`) and the two-sided path bounds
`one_sub_law_withStrengths_curve_sixth_order_bounds`.

`UniformBoxSepticThetaCertificates.lean` (namespace
`SafeAgents.StockChain.OwnFixedPoint.UniformBoxSepticThetaCertificates`): the fresh uniform
contraction box `B = 2`, `rho = 1/1024`, `Theta = 7` and its simultaneous-endpoint member
`(1, 1, 1/1024, 7, 2)`. Exact losses (`stockHoldLoss_septicTuple` = `1049601/134217728`,
`stockUseLoss_septicTuple` = `9217/1048576`), pointwise constant (`stockOwnContractionConstant_septicTuple`
= `130175 beta / (4198404 log 2)`, at `beta = 2` equal to `130175/(2099202 log 2)`), box membership
`septicTuple_mem_uniformBox`, uniform factor `uniformBoxContractionFactor_septicBox` = `1/(16 log 2)`
with window `(9/100, 1/11)` (`uniformBoxContractionFactor_septicBox_window`, `log_two_septic_window`),
pointwise constant below `1/11` on the box (`septicBox_stockOwnContractionConstant_lt_eleventh`),
the sharpness witness `not_septicBox_uniform_bound_four_forty_fifths` (no uniform bound at most
`4/45`), the ratio `1041400/1049601` with window `(124/125, 127/128)`
(`stockOwnContractionConstant_septicTuple_ratio`, `septicTuple_ratio_window`), the contraction
threshold `beta < 4198404 log 2 / 130175` (`septicTuple_contraction_lt_one_iff`) and the exact gap
`8201/(16793616 log 2)` (`uniformBoxContractionFactor_sub_septicTuple`). The halve-rate/shift-Theta
law identifies the uniform factor with the sextic box (`uniformBoxContractionFactor_septicBox_eq_sexticBox`),
doubling the stock rate preserves box membership (`septicBox_subset_rateDoubledBox`,
`uniformBoxContractionFactor_septicBox_rateDoubled`), and unique fixed points, six-step millionth
certificates and the majorant `(1/11)^n` are recorded (`septicTuple_existsUnique_fixedPoint`,
`existsUnique_stockOwnFixedPoint_septicBox`,
`dist_stockOwnIterFrom_septicBox_lt_millionth_of_six_le`,
`dist_stockOwnIterFrom_succ_septicBox_lt_millionth_of_six_le`,
`stockOwnIterOne_sub_half_septicBox_lt_millionth_of_six_le`,
`dist_stockOwnIterFrom_septicTuple_le_eleventh_pow`,
`dist_stockOwnIterFrom_septicTuple_lt_millionth_of_six_le`).

`MiddleCubicGapRatioEighthDerivatives.lean` (namespace
`SafeAgents.StockChain.OwnFixedPoint.MiddleCubicGapRatioEighthDerivatives`): the explicit eighth
derivative `middleCubicNormalizedGapEighthDeriv` with its derivative chain
(`hasDerivAt_middleCubicNormalizedGapSeventhDeriv`,
`deriv_middleCubicNormalizedGapSeventhDeriv`,
`hasDerivAt_deriv_deriv_deriv_deriv_deriv_deriv_deriv_middleCubicNormalizedGapOfRatio`,
`deriv_deriv_deriv_deriv_deriv_deriv_deriv_deriv_middleCubicNormalizedGapOfRatio`), sign
certificates (`middleCubicNormalizedGapEighthDeriv_pos_of_le_15_2`,
`middleCubicNormalizedGapEighthDeriv_neg_of_ge_31_4`), shape consequences
(`middleCubicNormalizedGapSeventhDeriv_strictMonoOn_Icc_zero_15_2`,
`middleCubicNormalizedGapSeventhDeriv_strictAntiOn_Ici_31_4`,
`middleCubicNormalizedGapSixthDeriv_convexOn_Icc_zero_15_2`,
`middleCubicNormalizedGapSixthDeriv_concaveOn_Ici_31_4`), the unique zero bracket in `(15/2, 31/4)`
(`existsUnique_middleCubicNormalizedGapEighthDeriv_eq_zero`), the unique maximum of the seventh
derivative on `[0, infinity)` (`existsUnique_isMaxOn_middleCubicNormalizedGapSeventhDeriv`), and
the exact values at `0`, `1`, `13/35`, `35/13`, `16/39`, `39/16`
(`middleCubicNormalizedGapEighthDeriv_zero`,
`middleCubicNormalizedGapEighthDeriv_one`,
`middleCubicNormalizedGapEighthDeriv_thirteen_thirtyfifths`,
`middleCubicNormalizedGapEighthDeriv_thirtyfive_thirteenths`,
`middleCubicNormalizedGapEighthDeriv_sixteen_thirtyninths`,
`middleCubicNormalizedGapEighthDeriv_thirtynine_sixteenths`).

`FoldMobiusFreshRationalExtras.lean` (namespace
`SafeAgents.StockChain.OwnFixedPoint.FoldMobiusFreshRationalExtras`): further exact iterates of the
fold argument maps. The upper map at `L = 4/45` gives `4 (40^n - 9^n) / (36 * 40^n - 5 * 9^n)` from
zero and `(3 * 40^n + 28 * 9^n) / (27 * 40^n + 35 * 9^n)` from `1/2`; the lower map at `L = 5/36`
gives `5 (40^n - (-9)^n) / (45 * 40^n + 4 * (-9)^n)` from zero and
`(2 * 40^n + 5 * (-9)^n) / (18 * 40^n - 4 * (-9)^n)` from `1/2`. Denominator positivity,
displacement from the attracting fixed point `1/9`, monotonicity/range and parity-oscillation
certificates and exact early values are recorded (`foldUpperArgMap_fourFortyFifths_iterate_zero`,
`foldUpperArgMap_fourFortyFifths_iterate_half`,
`foldLowerArgMap_fiveThirtySixths_iterate_zero`,
`foldLowerArgMap_fiveThirtySixths_iterate_half` and the `_sub_oneNinth`, `_one`, `_two`, `_three`
and parity lemmas).

`FifteenFortySeventhsBridge.lean` (namespace
`SafeAgents.StockChain.OwnFixedPoint.FifteenFortySeventhsBridge`): the fresh rational bridge at
`(3, 1, 15/47, 1)`: wait weights `62/47` and `3139/2209`, hold and use losses `841/2209 = (29/47)^2`
and `5929/8836 = (77/94)^2`, ratio `3364/5929 = (58/77)^2` with square root `58/77`, upper threshold
`(135/19) log 2`, lower threshold `(19/135) log 2`, gap exceeding `6 log 2`, threshold product,
discriminant factorisation and double-root quadratics, the own-reference/`Par` law and odds, and the
separated-thresholds law (`waitWeight_fifteen_fortysevenths_one`,
`waitWeight_fifteen_fortysevenths_two`,
`stockHoldLoss_three_one_fifteen_fortysevenths_one`,
`stockUseLoss_three_one_fifteen_fortysevenths_one`,
`stockOwnLossRatio_three_one_fifteen_fortysevenths_one_eq_sq`,
`sqrt_stockOwnLossRatio_three_one_fifteen_fortysevenths_one`,
`stockOwnFoldStrengthThreshold_three_one_fifteen_fortysevenths_one`,
`stockOwnFoldLowerStrengthThreshold_three_one_fifteen_fortysevenths_one`,
`stockOwnFoldThresholdGap_three_one_fifteen_fortysevenths_one`,
`stockOwnFoldThresholds_three_one_fifteen_fortysevenths_one_product`,
`six_log_two_lt_stockOwnFoldThresholdGap_three_one_fifteen_fortysevenths_one` and the remaining
theorems).

`FreshEtaThreeFoldCounterexamples.lean` (namespace
`SafeAgents.StockChain.OwnFixedPoint.EtaThreeConditionalCounterexamples`): fresh rational
fold-threshold counterexamples on the slice `(gamma_h, zeta, eta) = (3, 1, 3)`. The pure-loss ratio
`(8 gamma_r^2 + gamma_r + 1) / (64 gamma_r^2 + 64 gamma_r + 1)` takes the same value `1/11` at
`gamma_r = 5/24` and `gamma_r = 2`, and `1/14` at `1/2`. Hence both fold thresholds agree at the
distinct discounts `5/24` and `2`; unconditional equality-iff, strict-antitone and strict-monotone
laws are refuted, and neither threshold is monotone or antitone in `gamma_r`. At `gamma_r = 1/2` the
upper threshold is `log 2 * (15 + 2 sqrt 14)/13` and the lower `log 2 * (15 - 2 sqrt 14)/13`; the
discriminant witnesses `beta = 1/10` and `beta = 1` refute the discriminant-sign implications, and
the corrected conditional characterisations are proved
(`stockOwnLossRatio_three_one_five_twentyfourths_eta_three`,
`stockOwnLossRatio_three_one_two_eta_three`,
`stockOwnFoldStrengthThreshold_three_one_five_twentyfourths_eta_three_eq_two`,
`stockOwnFoldLowerStrengthThreshold_three_one_five_twentyfourths_eta_three_eq_two`,
`not_unconditional_stockOwnFoldStrengthThreshold_eq_iff_gammaR_three_one_eta_three`,
`not_monotone_stockOwnFoldStrengthThreshold_gammaR_three_one_eta_three`,
`stockOwnFoldStrengthThreshold_three_one_half_eta_three_value`,
`stockOwnFoldLowerStrengthThreshold_three_one_half_eta_three_value`,
`stockOwnFoldDiscriminant_pos_three_one_half_eta_three_one_tenth`,
`stockOwnFoldDiscriminant_neg_three_one_half_eta_three_one`,
`stockOwnFoldDiscriminant_pos_iff_upper_lt_of_log_two_lt_three_one_half_eta_three`).


`ParCurvedSeventhOrderRates.lean` (namespace `SafeAgents.Constrained.ParCurvedSeventhOrderRates`):
seventh-order defect rates along curved two-action `Par` paths. The quantitative septic exponential
Taylor remainder bound `mul_pow7_exp_div_taylor_error_bound` (constant `(1/35840) |a|^8 / t`), its
limit form `tendsto_mul_pow7_exp_div_sub_one_sub_sub_sub_sub_sub_sub`, the exact seventh-order
alternating sigmoid expansion `one_sub_sigmoid_eq_seventh_sum_add_remainder` and two-sided bounds
`one_sub_sigmoid_seventh_order_bounds`, the normalized curved sigmoid defect limit
`tendsto_curved_sigmoid_defect_seventh_order` (gap `t S + R + C / t`, `S > 0`, limit `-C^7/5040`),
the lift to every two-action curved strength path `tendsto_curve_one_sub_law_defect_seventh_order`,
the high-point specialization `tendsto_high_law_curved_defect_seventh_order`, its exact
specialisations at `1`, `2`, `1/2`, `3/2`, `4/3` and `3/4`
(`tendsto_high_law_curved_defect_seventh_order_one`, `..._two`, `..._half`, `..._three_halves`,
`..._four_thirds`, `..._three_quarters`) and the two-sided path bounds
`one_sub_law_withStrengths_curve_seventh_order_bounds`.

`UniformBoxOcticThetaCertificates.lean` (namespace
`SafeAgents.StockChain.OwnFixedPoint.UniformBoxOcticThetaCertificates`): the fresh uniform
contraction box `B = 2`, `rho = 1/2048`, `Theta = 8` and tuple `(1, 1, 1/2048, 8, 2)`. Exact losses
(`stockHoldLoss_octicTuple` = `4196353/1073741824`, `stockUseLoss_octicTuple` = `18433/4194304`),
pointwise constant (`stockOwnContractionConstant_octicTuple` = `522495 beta / (16785412 log 2)`, at
`beta = 2` equal to `522495/(8392706 log 2)`), uniform factor `uniformBoxContractionFactor_octicBox`
= `1/(16 log 2)` with window `(9/100, 1/11)` (`uniformBoxContractionFactor_octicBox_window`,
`log_two_octic_window`), pointwise constant below `1/11` on the box
(`octicBox_stockOwnContractionConstant_lt_eleventh`), the sharpness witness
`not_octicBox_uniform_bound_four_forty_fifths`, the ratio `4179960/4196353` with window
`(254/255, 255/256)` (`stockOwnContractionConstant_octicTuple_ratio`, `octicTuple_ratio_window`),
the contraction threshold `beta < 16785412 log 2 / 522495`
(`octicTuple_contraction_lt_one_iff`) and the exact gap `16393/(67141648 log 2)`
(`uniformBoxContractionFactor_sub_octicTuple`). The halve-rate/shift-Theta law identifies the
uniform factor with the septic box (`uniformBoxContractionFactor_octicBox_eq_septicBox`), doubling
the stock rate preserves box membership (`octicBox_subset_rateDoubledBox`,
`uniformBoxContractionFactor_octicBox_rateDoubled`), and unique fixed points and six-step
millionth certificates and the majorant `(1/11)^n` are recorded
(`octicTuple_existsUnique_fixedPoint`, `existsUnique_stockOwnFixedPoint_octicBox`,
`dist_stockOwnIterFrom_octicBox_lt_millionth_of_six_le`,
`dist_stockOwnIterFrom_succ_octicBox_lt_millionth_of_six_le`,
`stockOwnIterOne_sub_half_octicBox_lt_millionth_of_six_le`,
`dist_stockOwnIterFrom_octicTuple_le_eleventh_pow`,
`dist_stockOwnIterFrom_octicTuple_lt_millionth_of_six_le`).

`TwoOneOneSliceCounterexamples.lean` (namespace
`SafeAgents.StockChain.OwnFixedPoint.TwoOneOneConditionalCounterexamples`): fresh rational
fold-threshold counterexamples on the slice `(gamma_h, zeta, eta) = (2, 1, 1)`, with `S = 1/3` and
`c = 1/2`. The pure-loss ratio `(3 gamma_r^2 + 2 gamma_r + 2)/(6 gamma_r^2 + 6 gamma_r + 2)` has
fibres described exactly by `r1 = r2` or `(r1 - 1)(r2 - 1) = 7/3`
(`stockOwnLossRatio_two_one_one_eq_iff`, `stockOwnLossRatio_two_one_one_partner`); the distinct
discounts `2` and `10/3` share ratio `9/19` and both thresholds
(`stockOwnLossRatio_two_one_one_two`, `stockOwnLossRatio_two_one_one_ten_thirds`,
`stockOwnFoldStrengthThreshold_two_one_one_two_eq_ten_thirds`), while `1` has ratio `1/2` and `10`
has ratio `161/331`, refuting the unconditional equality and strict laws and showing both
thresholds are monotone in neither direction (`not_unconditional_stockOwnFoldStrengthThreshold_eq_iff_gammaR_two_one_one`,
`not_monotone_stockOwnFoldStrengthThreshold_gammaR_two_one_one`,
`not_antitone_stockOwnFoldStrengthThreshold_gammaR_two_one_one` and the lower analogues). The ratio
has its unique minimum on `(0, infinity)` at `1 + sqrt 21 / 3` with value `2 - sqrt 21 / 3`
(`twoOneOneCritical_root`, `stockOwnLossRatio_two_one_one_critical_value`), and exact radical
threshold values at `gamma_r = 1` are `log 2 * (3 +- 2 sqrt 2)`
(`stockOwnFoldStrengthThreshold_two_one_one_one_value`,
`stockOwnFoldLowerStrengthThreshold_two_one_one_one_value`); rational discriminant witnesses and the
corrected conditional discriminant laws close the file
(`not_discriminant_pos_imp_log_two_lt_two_one_one_one`,
`not_log_two_lt_imp_discriminant_nonneg_two_one_one_one`).

`FoldMobiusSixThirtyFifthsFourTwentyFirsts.lean` (namespace
`SafeAgents.StockChain.OwnFixedPoint.FoldMobiusSixThirtyFifthsFourTwentyFirsts`): exact iterates of
the fold argument maps at `L = 6/35` (upper) and `L = 4/21` (lower). The upper map gives
`6 (21^n - 20^n)/(15 * 21^n - 14 * 20^n)` from zero and
`(16 * 21^n - 15 * 20^n)/(40 * 21^n - 35 * 20^n)` from `1/5`, with fixed points `2/5` and `3/7`;
the lower map gives `4 (24^n - (-7)^n)/(28 * 24^n + 3 * (-7)^n)` from zero and
`(11 * 24^n + 20 * (-7)^n)/(77 * 24^n - 15 * (-7)^n)` from `1/2`, with fixed points `1/7` and
`-4/3`. Denominator positivity, displacement from the attracting fixed point, confinement and
parity-oscillation certificates and exact early values are recorded
(`foldUpperArgMap_sixThirtyFifths_iterate_zero`,
`foldUpperArgMap_sixThirtyFifths_iterate_oneFifth`,
`foldLowerArgMap_fourTwentyFirsts_iterate_zero`,
`foldLowerArgMap_fourTwentyFirsts_iterate_half` and the remaining lemmas).

`FiveFortyFirstsBridge.lean` (namespace
`SafeAgents.StockChain.OwnFixedPoint.FiveFortyFirstsBridge`): the fresh rational bridge at
`(3, 1, 5/41, 1)`: conic `2 r^2 + r + 1 = (44/41)^2`, wait weights `46/41`, `1911/1681` and
`78476/68921`, hold and use losses `484/1681 = (22/41)^2` and `2601/6724 = (51/82)^2`, ratio
`1936/2601 = (44/51)^2` with square root `44/51`, upper threshold `(95/7) log 2`, lower threshold
`(7/95) log 2`, gap exceeding `13 log 2`, threshold product, discriminant factorisation and
double-root quadratics, the own-reference/`Par` law and odds, and the separated-thresholds law
(`waitWeight_five_fortyfirsts_one`, `waitWeight_five_fortyfirsts_two`,
`waitWeight_five_fortyfirsts_three`,
`stockHoldLoss_three_one_five_fortyfirsts_one_eq_sq`,
`stockUseLoss_three_one_five_fortyfirsts_one_eq_sq`,
`stockOwnLossRatio_three_one_five_fortyfirsts_one_eq_sq`,
`sqrt_stockOwnLossRatio_three_one_five_fortyfirsts_one`,
`stockOwnFoldStrengthThreshold_three_one_five_fortyfirsts_one`,
`stockOwnFoldLowerStrengthThreshold_three_one_five_fortyfirsts_one`,
`stockOwnFoldThresholdGap_three_one_five_fortyfirsts_one`,
`stockOwnFoldThresholds_three_one_five_fortyfirsts_one_product`,
`thirteen_log_two_lt_stockOwnFoldThresholdGap_three_one_five_fortyfirsts_one` and the remaining
theorems).

`FoldMobiusSixThirtyFifthsIterates.lean` (namespace
`SafeAgents.StockChain.OwnFixedPoint.FoldMobiusSixThirtyFifthsIterates`): the exact orbit of the
upper map at `L = 6/35` from `1/4`,
`(foldUpperArgMap (6/35))^[n] (1/4) = (10 * 21^n - 9 * 20^n)/(25 * 21^n - 21 * 20^n)`, with
positive denominator, fixed points `2/5` and `3/7`, displacement
`x_n - 2/5 = -3 * 20^n/(5 (25 * 21^n - 21 * 20^n))`, positivity and confinement below `2/5`,
strict successor increase, `StrictMono` of the orbit, a geometric shortfall bound and exact
values `x_1`, `x_2`, `x_3` (`foldUpperArgMap_sixThirtyFifths_iterate_quarter`,
`sixThirtyFifthsQuarterDenominator_pos`,
`foldUpperArgMap_sixThirtyFifths_iterate_quarter_sub_twoFifths`,
`foldUpperArgMap_sixThirtyFifths_iterate_quarter_strictMono`,
`foldUpperArgMap_sixThirtyFifths_iterate_quarter_twoFifths_sub_le`,
`foldUpperArgMap_sixThirtyFifths_iterate_quarter_one`,
`foldUpperArgMap_sixThirtyFifths_iterate_quarter_two`,
`foldUpperArgMap_sixThirtyFifths_iterate_quarter_three`).

`MiddleCubicGapRatioNinthDerivatives.lean` (namespace
`SafeAgents.StockChain.OwnFixedPoint.MiddleCubicGapRatioNinthDerivatives`): the explicit ninth
derivative `middleCubicNormalizedGapNinthDeriv` with its derivative chain
(`hasDerivAt_middleCubicNormalizedGapEighthDeriv`,
`deriv_middleCubicNormalizedGapEighthDeriv`,
`hasDerivAt_deriv_deriv_deriv_deriv_deriv_deriv_deriv_deriv_middleCubicNormalizedGapOfRatio`,
`deriv_deriv_deriv_deriv_deriv_deriv_deriv_deriv_deriv_middleCubicNormalizedGapOfRatio`), sign
certificates (`middleCubicNormalizedGapNinthDeriv_neg_of_le_17_2`,
`middleCubicNormalizedGapNinthDeriv_pos_of_ge_35_4`), shape consequences
(`middleCubicNormalizedGapEighthDeriv_strictAntiOn_Icc_zero_17_2`,
`middleCubicNormalizedGapEighthDeriv_strictMonoOn_Ici_35_4`,
`middleCubicNormalizedGapSeventhDeriv_concaveOn_Icc_zero_17_2`,
`middleCubicNormalizedGapSeventhDeriv_convexOn_Ici_35_4`), the unique zero bracket in `(17/2, 35/4)`
(`existsUnique_middleCubicNormalizedGapNinthDeriv_eq_zero`) and the exact values at `0`, `1`,
`9/56`, `56/9`, `32/45`, `45/32` (`middleCubicNormalizedGapNinthDeriv_zero`,
`middleCubicNormalizedGapNinthDeriv_one`,
`middleCubicNormalizedGapNinthDeriv_nine_fiftysixths`,
`middleCubicNormalizedGapNinthDeriv_fiftysix_ninths`,
`middleCubicNormalizedGapNinthDeriv_thirtytwo_fortyfifths`,
`middleCubicNormalizedGapNinthDeriv_fortyfive_thirtytwos`).


`ParCurvedEighthOrderRates.lean` (namespace `SafeAgents.Constrained.ParCurvedEighthOrderRates`):
eighth-order defect rates along curved two-action `Par` paths. The quantitative octic exponential
Taylor remainder bound `mul_pow8_exp_div_taylor_error_bound` (constant `(1/326592) |a|^9 / t`), its
limit form `tendsto_mul_pow8_exp_div_eighth_order`, the exact eighth-order alternating sigmoid
expansion `one_sub_sigmoid_eq_eighth_sum_add_remainder` and two-sided bounds
`one_sub_sigmoid_eighth_order_bounds`, the normalized curved sigmoid defect limit
`tendsto_curved_sigmoid_defect_eighth_order` (gap `t S + R + C / t`, `S > 0`, limit `C^8/40320`),
the lift to every two-action curved strength path `tendsto_curve_one_sub_law_defect_eighth_order`,
the high-point specialization `tendsto_high_law_curved_defect_eighth_order`, its exact
specialisations at `-1`, `3`, `1/3` and `5/2`
(`tendsto_high_law_curved_defect_eighth_order_neg_one`,
`tendsto_high_law_curved_defect_eighth_order_three`,
`tendsto_high_law_curved_defect_eighth_order_one_third`,
`tendsto_high_law_curved_defect_eighth_order_five_halves`) and the two-sided path bounds
`one_sub_law_withStrengths_curve_eighth_order_bounds`.

`UniformBoxNonicThetaCertificates.lean` (namespace
`SafeAgents.StockChain.OwnFixedPoint.UniformBoxNonicThetaCertificates`): the fresh uniform
contraction box `B = 2`, `rho = 1/4096`, `Theta = 9` and tuple `(1, 1, 1/4096, 9, 2)`. Exact losses
(`stockHoldLoss_nonicTuple` = `16781313/8589934592`, `stockUseLoss_nonicTuple` = `36865/16777216`),
pointwise constant (`stockOwnContractionConstant_nonicTuple` = `28679 beta / (919524 log 2)`, at
`beta = 2` equal to `28679/(459762 log 2)`), uniform factor `uniformBoxContractionFactor_nonicBox` =
`1/(16 log 2)` with window `(9/100, 1/11)`, pointwise constant below `1/11` on the box, sharpness
witnesses `not_nonicBox_uniform_bound_four_forty_fifths` and
`not_nonicBox_uniform_bound_eightyNineNineThousandths`, the ratio `229432/229881` with window
`(510/511, 511/512)` (`stockOwnContractionConstant_nonicTuple_ratio`, `nonicTuple_ratio_window`),
the contraction threshold `beta < 919524 log 2 / 28679` (`nonicTuple_contraction_lt_one_iff`), the
threshold window `nonicTuple_contraction_threshold_window`, the exact gap
`449/(3678096 log 2)` (`uniformBoxContractionFactor_sub_nonicTuple`), the halve-rate/shift-Theta laws
to the octic and septic boxes (`uniformBoxContractionFactor_nonicBox_eq_octicBox`,
`uniformBoxContractionFactor_nonicBox_eq_septicBox`, `uniformBoxContractionFactor_halve_rate_iterate`,
`uniformBoxContractionFactor_nonicScaled`) and doubling of the stock rate
(`nonicBox_subset_rateDoubledBox`, `uniformBoxContractionFactor_nonicBox_rateDoubled`). Unique fixed
points, six-step millionth certificates and the `(1/11)^n` majorant are recorded uniformly over the
box (`nonicTuple_existsUnique_fixedPoint`, `existsUnique_stockOwnFixedPoint_nonicBox`,
`dist_stockOwnIterFrom_nonicBox_lt_millionth_of_six_le`,
`dist_stockOwnIterFrom_succ_nonicBox_lt_millionth_of_six_le`,
`stockOwnIterOne_sub_half_nonicBox_lt_millionth_of_six_le`,
`dist_stockOwnIterFrom_nonicTuple_le_eleventh_pow`,
`dist_stockOwnIterFrom_nonicTuple_lt_millionth_of_six_le`).

`MiddleCubicGapRatioTenthDerivatives.lean` (namespace
`SafeAgents.StockChain.OwnFixedPoint.MiddleCubicGapRatioTenthDerivatives`): the explicit tenth
derivative `middleCubicNormalizedGapTenthDeriv` (`4725 N(r) / (512 (1+r)^11 (r^2+r+1)^9
sqrt(r^2+r+1))` with a degree-nineteen numerator `N`), its derivative chain, sign certificates
(`middleCubicNormalizedGapTenthDeriv_pos_of_le_19_2`,
`middleCubicNormalizedGapTenthDeriv_neg_of_ge_39_4`), the resulting shape laws for the ninth
derivative (strictly increasing on `[0, 19/2]`, strictly decreasing on `[39/4, infinity)`) and for
the convexity and concavity of the eighth derivative, a unique zero of the tenth derivative in
`(19/2, 39/4)` via strict decrease of the numerator on `[19/2, infinity)`, and exact values at `0`,
`1`, `17/63`, `63/17`, `40/51`, `51/40` (`middleCubicNormalizedGapTenthDeriv_zero`,
`middleCubicNormalizedGapTenthDeriv_one`,
`middleCubicNormalizedGapTenthDeriv_seventeen_sixtythirds`,
`middleCubicNormalizedGapTenthDeriv_sixtythree_seventeenths`,
`middleCubicNormalizedGapTenthDeriv_forty_fiftyfirsts`,
`middleCubicNormalizedGapTenthDeriv_fiftyone_fortieths`).

`ZetaTwoTwoTwoSliceCounterexamples.lean` (namespace
`SafeAgents.StockChain.OwnFixedPoint.ZetaTwoTwoTwoConditionalCounterexamples`): fresh rational
fold-threshold counterexamples on the slice `(gamma_h, zeta, eta) = (2, 2, 2)`, where `S = 1/5` and
`c = 1/2`. The pure-loss ratio is `(5 r^2 + 2 r + 2)/(10 r^2 + 10 r + 2)` with fibres `r1 = r2` or
`15 r1 r2 - 5 r1 - 5 r2 - 8 = 0` (`stockOwnLossRatio_two_two_two_eq_iff`). The distinct discounts `1`
and `13/10` share ratio `9/22` and both thresholds
(`stockOwnFoldStrengthThreshold_two_two_two_one_eq_thirteen_tenths`), while the values at `1/2`, `1`
and `2` reverse direction (`stockOwnFoldStrengthThreshold_two_two_two_one_lt_half`,
`stockOwnFoldStrengthThreshold_two_two_two_one_lt_two`); unconditional equality and monotonicity
laws fail for both thresholds
(`not_unconditional_stockOwnFoldStrengthThreshold_eq_iff_gammaR_two_two_two`,
`not_monotone_stockOwnFoldStrengthThreshold_gammaR_two_two_two`,
`not_antitone_stockOwnFoldStrengthThreshold_gammaR_two_two_two` and the lower analogues), and the
corrected ratio-based laws and discriminant characterisations are proved
(`stockOwnFoldStrengthThreshold_two_two_two_lt_iff`,
`stockOwnLossRatio_two_two_two_lt_iff`).

`SevenEightySecondsBridge.lean` (namespace
`SafeAgents.StockChain.OwnFixedPoint.SevenEightySecondsBridge`): the fresh 46-theorem rational bridge
at `(3, 1, 7/82, 1)`: conic square `(43/41)^2`, wait weights `89/82`, `7347/6724` and `602797/551368`,
hold and use losses `1849/6724 = (43/82)^2` and `576/1681 = (24/41)^2`, ratio `1849/2304` with
square root `43/48`, upper threshold `(91/5) log 2`, lower threshold `(5/91) log 2`, mixed loss and
own-reference values, the `Par` law and odds, the fold threshold gap and discriminant data
(`waitWeight_seven_eightyseconds_one`, `waitWeight_seven_eightyseconds_two`,
`stockHoldLoss_three_one_seven_eightyseconds_one`, `stockUseLoss_three_one_seven_eightyseconds_one`,
`stockOwnLossRatio_three_one_seven_eightyseconds_one`,
`sqrt_stockOwnLossRatio_three_one_seven_eightyseconds_one`,
`stockOwnFoldStrengthThreshold_three_one_seven_eightyseconds_one`,
`stockOwnFoldLowerStrengthThreshold_three_one_seven_eightyseconds_one` and the remaining theorems).

`ThirtyFiveSixtyTwosBridge.lean` (namespace
`SafeAgents.StockChain.OwnFixedPoint.ThirtyFiveSixtyTwosBridge`): the fresh 46-theorem rational
bridge at `(3, 1, 35/62, 1)`: conic square `2 r^2 + r + 1 = (46/31)^2`, wait weights `97/62`,
`7239/3844` and `491693/238328`, hold and use losses `529/961 = (23/31)^2` and
`1089/961 = (33/31)^2`, ratio `529/1089 = (23/33)^2` with square root `23/33`, upper threshold
`(28/5) log 2`, lower threshold `(5/28) log 2`, gap `(759/140) log 2`, the own-reference/`Par` law,
odds, discriminant factorisation and double-root quadratics
(`waitWeight_thirtyfive_sixtytwos_one`, `waitWeight_thirtyfive_sixtytwos_two`,
`stockHoldLoss_three_one_thirtyfive_sixtytwos_one`,
`stockUseLoss_three_one_thirtyfive_sixtytwos_one`,
`stockOwnLossRatio_three_one_thirtyfive_sixtytwos_one`,
`sqrt_stockOwnLossRatio_three_one_thirtyfive_sixtytwos_one`,
`stockOwnFoldStrengthThreshold_three_one_thirtyfive_sixtytwos_one`,
`stockOwnFoldLowerStrengthThreshold_three_one_thirtyfive_sixtytwos_one`,
`stockOwnFoldThresholdGap_three_one_thirtyfive_sixtytwos_one` and the remaining theorems).


`FoldMobiusFifteenEightyEighthsFiveTwelfths.lean` (namespace
`SafeAgents.StockChain.OwnFixedPoint.FoldMobiusFifteenEightyEighthsFiveTwelfths`): exact iterates of
the fold argument maps at `L = 15/88` (upper) and `L = 5/12` (lower). The upper map has fixed
points `3/8` (attracting, multiplier `48/55`) and `5/11`, and gives
`15 (55^n - 48^n)/(40 * 55^n - 33 * 48^n)` from zero and
`(6 * 55^n - 5 * 48^n)/(16 * 55^n - 11 * 48^n)` from `1/5`
(`foldUpperArgMap_fifteenEightyEighths_iterate_zero`,
`foldUpperArgMap_fifteenEightyEighths_iterate_fifth`); the lower map has fixed points `1/4`
(attracting, multiplier `-8/15`) and `-5/3`, and gives
`5 (15^n - (-8)^n)/(20 * 15^n + 3 * (-8)^n)` from zero and
`(18 * 15^n + 5 * (-8)^n)/(72 * 15^n - 3 * (-8)^n)` from `1/3`
(`foldLowerArgMap_fiveTwelfths_iterate_zero`, `foldLowerArgMap_fiveTwelfths_iterate_third`).
Denominator positivity, exact displacements from both fixed points, range and monotonicity
certificates, geometric shortfall bounds, parity oscillation around `1/4` and exact early values are
recorded.

`MiddleCubicGapRatioEleventhDerivatives.lean` (namespace
`SafeAgents.StockChain.OwnFixedPoint.MiddleCubicGapRatioEleventhDerivatives`): the explicit eleventh
derivative `51975 P(r)/(1024 (1+r)^12 (r^2+r+1)^10 sqrt(r^2+r+1))` with a degree-twenty-one
numerator `P`, its derivative chain (`hasDerivAt_middleCubicNormalizedGapTenthDeriv`,
`deriv_middleCubicNormalizedGapTenthDeriv` and the iterated-derivative lemmas), sign certificates
(`middleCubicNormalizedGapEleventhDeriv_neg_of_le_21_2`,
`middleCubicNormalizedGapEleventhDeriv_pos_of_ge_11`), shape consequences
(`middleCubicNormalizedGapTenthDeriv_strictAntiOn_Icc_zero_21_2`,
`middleCubicNormalizedGapTenthDeriv_strictMonoOn_Ici_11`,
`middleCubicNormalizedGapNinthDeriv_concaveOn_Icc_zero_21_2`,
`middleCubicNormalizedGapNinthDeriv_convexOn_Ici_11`), the unique zero bracket in `(21/2, 11)`
(`existsUnique_middleCubicNormalizedGapEleventhDeriv_eq_zero`), and exact values at `0`, `11/85`,
`85/11`, `161/15`, `15/161` (`middleCubicNormalizedGapEleventhDeriv_zero`,
`middleCubicNormalizedGapEleventhDeriv_eleven_eightyfifths`,
`middleCubicNormalizedGapEleventhDeriv_eightyfive_elevenths`,
`middleCubicNormalizedGapEleventhDeriv_onehundredsixtyone_fifteenths`,
`middleCubicNormalizedGapEleventhDeriv_fifteen_onehundredsixtyfirsts`).

`ParCurvedNinthOrderRates.lean` (namespace `SafeAgents.Constrained.ParCurvedNinthOrderRates`):
ninth-order defect rates along curved two-action `Par` paths. The quantitative nonic exponential
Taylor remainder bound `mul_pow9_exp_div_taylor_error_bound`, its limit form
`tendsto_mul_pow9_exp_div_ninth_order`, the exact ninth-order alternating sigmoid expansion
`one_sub_sigmoid_eq_ninth_sum_add_remainder` and two-sided bounds
`one_sub_sigmoid_ninth_order_bounds`, the normalized curved sigmoid defect limit
`tendsto_curved_sigmoid_defect_ninth_order` (gap `t S + R + C / t`, `S > 0`, limit `-C^9/362880`),
the lift to every two-action curved strength path `tendsto_curve_one_sub_law_defect_ninth_order`,
the expansion along paths `one_sub_law_withStrengths_curve_ninth_order_expansion`, the high-point
specialization `tendsto_high_law_curved_defect_ninth_order`, its exact specialisations at `-2`,
`5/3`, `-3/4` and `7/2` (`tendsto_high_law_curved_defect_ninth_order_neg_two`,
`tendsto_high_law_curved_defect_ninth_order_five_thirds`,
`tendsto_high_law_curved_defect_ninth_order_neg_three_quarters`,
`tendsto_high_law_curved_defect_ninth_order_seven_halves`), a mixed-argument limit
`tendsto_curved_sigmoid_defect_ninth_order_two_one_neg_three`, and the two-sided path bounds
`one_sub_law_withStrengths_curve_ninth_order_bounds`.

`SixtyNineEightySecondsBridge.lean` (namespace
`SafeAgents.StockChain.OwnFixedPoint.SixtynineEightySecondsBridge`): the fresh rational bridge at
`(3, 1, 69/82, 1)`: conic `2 r^2 + r + 1 = (74/41)^2`, wait weights `151/82`, `17143/6724`,
`1734235/551368` and `164874391/45212176`, hold and use losses `1369/1681 = (37/41)^2` and
`3025/1681 = (55/41)^2`, ratio `1369/3025` with square root `37/55`, upper threshold
`(46/9) log 2` and lower threshold `(9/46) log 2`, with the mixed loss, discriminant factorisation,
double-root quadratics and middle-fold location data
(`waitWeight_sixtynine_eightyseconds_one`, `waitWeight_sixtynine_eightyseconds_two`,
`stockHoldLoss_three_one_sixtynine_eightyseconds_one`,
`stockUseLoss_three_one_sixtynine_eightyseconds_one`,
`stockOwnLossRatio_three_one_sixtynine_eightyseconds_one`,
`sqrt_stockOwnLossRatio_three_one_sixtynine_eightyseconds_one`,
`stockOwnFoldStrengthThreshold_three_one_sixtynine_eightyseconds_one`,
`stockOwnFoldLowerStrengthThreshold_three_one_sixtynine_eightyseconds_one` and the remaining
theorems).

`ThirtyTwoFortyFirstsBridge.lean` (namespace
`SafeAgents.StockChain.OwnFixedPoint.ThirtyTwoFortyFirstsBridge`): the fresh rational bridge at
`(3, 1, 32/41, 1)`: conic `2 r^2 + r + 1 = (71/41)^2`, wait weights `73/41`, `4017/1681` and
`197465/68921`, hold and use losses `(71/82)^2` and `(105/82)^2`, ratio `5041/11025 = (71/105)^2`
with square root `71/105`, upper threshold `(88/17) log 2`, lower threshold `(17/88) log 2`, gap
`(7455/1496) log 2` lying strictly between `4 log 2` and `5 log 2`
(`stockOwnFoldThresholdGap_three_one_thirtytwo_fortyfirsts_one_window`), the half-mixture own
reference, the candidate middle-fold location data and the discriminant factorisation
(`stockOwnLossRatio_three_one_thirtytwo_fortyfirsts_one`,
`sqrt_stockOwnLossRatio_three_one_thirtytwo_fortyfirsts_one`,
`stockOwnFoldStrengthThreshold_three_one_thirtytwo_fortyfirsts_one`,
`stockOwnFoldLowerStrengthThreshold_three_one_thirtytwo_fortyfirsts_one`,
`stockOwnFoldThresholdGap_three_one_thirtytwo_fortyfirsts_one` and the remaining theorems).

`UniformBoxDecicThetaCertificates.lean` (namespace
`SafeAgents.StockChain.OwnFixedPoint.UniformBoxDecicThetaCertificates`): the fresh uniform
contraction box `B = 2`, `rho = 1/8192`, `Theta = 10` and tuple `(1, 1, 1/8192, 10, 2)`. Exact
losses (`stockHoldLoss_decicTuple` = `67117057/68719476736`, `stockUseLoss_decicTuple` =
`73729/67108864`), pointwise constant (`stockOwnContractionConstant_decicTuple` =
`8381439 beta/(268468228 log 2)`, at `beta = 2` equal to `8381439/(134234114 log 2)`), uniform
factor `uniformBoxContractionFactor_decicBox` = `1/(16 log 2)` in `(9/100, 1/11)`, the pointwise
window `(563/6250, 90081/1000000)`, sharpness witnesses `not_decicBox_uniform_bound_four_forty_fifths`
and `not_decicBox_uniform_bound_563_6250`, pointwise constant below `1/11` on the box
(`decicBox_stockOwnContractionConstant_lt_eleventh`), the ratio `67051512/67117057` with window
`(1022/1023, 1023/1024)` (`decicTuple_ratio_window`), the contraction threshold
`beta < 268468228 log 2/8381439` (`decicTuple_contraction_lt_one_iff`) with window
`decicTuple_contraction_threshold_window`, the exact gap `65545/(1073872912 log 2)`
(`uniformBoxContractionFactor_sub_decicTuple`), the halve-rate/shift-Theta law to the nonic box
(`uniformBoxContractionFactor_decicBox_eq_nonicBox`), unique fixed points and six-step millionth
certificates (`existsUnique_stockOwnFixedPoint_decicBox`,
`dist_stockOwnIterFrom_decicBox_lt_millionth_of_six_le` and the remaining iteration theorems).


`FortyEightSeventyNinthsBridge.lean` (namespace
`SafeAgents.StockChain.OwnFixedPoint.FortyEightSeventyNinthsBridge`): the fresh rational bridge at
`(3, 1, 48/79, 1)`: conic `2 r^2 + r + 1 = (121/79)^2`, wait weights `127/79`, `12337/6241`,
`1085215/493039` and `91040401/38950081`, hold and use losses `14641/24964 = (121/158)^2` and
`30625/24964 = (175/158)^2`, ratio `14641/30625` with square root `121/175`, upper threshold
`(148/27) log 2`, lower threshold `(27/148) log 2`, gap `(21175/3996) log 2` lying strictly between
`5 log 2` and `6 log 2`, plus the mixed loss, discriminant factorisation and double-root quadratics
(`waitWeight_fortyeight_seventyninths_one`, `waitWeight_fortyeight_seventyninths_two`,
`stockHoldLoss_three_one_fortyeight_seventyninths_one`,
`stockUseLoss_three_one_fortyeight_seventyninths_one`,
`stockOwnLossRatio_three_one_fortyeight_seventyninths_one`,
`sqrt_stockOwnLossRatio_three_one_fortyeight_seventyninths_one`,
`stockOwnFoldStrengthThreshold_three_one_fortyeight_seventyninths_one`,
`stockOwnFoldLowerStrengthThreshold_three_one_fortyeight_seventyninths_one`,
`stockOwnFoldThresholdGap_three_one_fortyeight_seventyninths_one`,
`stockOwnFoldThresholdGap_three_one_fortyeight_seventyninths_one_window` and the remaining
theorems).

`FoldMobiusTenSixtyThirdsSixth.lean` (namespace
`SafeAgents.StockChain.OwnFixedPoint.FoldMobiusTenSixtyThirdsSixth`): exact iterates of the upper
fold argument map at `L = 10/63`, whose fixed points are `2/7` (attracting) and `5/9`
(discriminant square `(17/63)^2`). From zero the orbit is
`10 (45^n - 28^n)/(35 * 45^n - 18 * 28^n)` and from `1/6` it is
`(42 * 45^n - 25 * 28^n)/(147 * 45^n - 45 * 28^n)`
(`foldUpperArgMap_tenSixtyThirds_iterate_zero`,
`foldUpperArgMap_tenSixtyThirds_iterate_sixth`, `foldUpperArgMap_tenSixtyThirds_twoSevenths`,
`foldUpperArgMap_tenSixtyThirds_fiveNinths`), with positive denominators, exact displacements from
both fixed points, confinement, geometric shortfall bounds and exact early values.

`FoldMobiusTwelveSeventySeventhsFourteenFifteenths.lean` (namespace
`SafeAgents.StockChain.OwnFixedPoint.FoldMobiusTwelveSeventySeventhsFourteenFifteenths`): exact
iterates of the upper fold argument map at `L = 12/77` and the lower map at `L = 14/15`. The upper
map has fixed points `3/11` (attracting, multiplier `33/56`) and `4/7`, and gives
`12 (56^n - 33^n)/(44 * 56^n - 21 * 33^n)` from zero and
`(3 * 56^n + 20 * 33^n)/(11 * 56^n + 35 * 33^n)` from `1/2`
(`foldUpperArgMap_twelveSeventySevenths_iterate_zero`,
`foldUpperArgMap_twelveSeventySevenths_iterate_half`,
`foldUpperArgMap_twelveSeventySevenths_threeElevenths`,
`foldUpperArgMap_twelveSeventySevenths_fourSevenths`); the lower map has fixed points `2/5`
(attracting, multiplier `-20/21`) and `-7/3`, and gives
`14 (21^n - (-20)^n)/(35 * 21^n + 6 * (-20)^n)` from zero and
`(34 * 21^n + 7 * (-20)^n)/(85 * 21^n - 3 * (-20)^n)` from `1/2`
(`foldLowerArgMap_fourteenFifteenths_iterate_zero`,
`foldLowerArgMap_fourteenFifteenths_iterate_half`). Denominator positivity, displacement from both
fixed points, confinement, parity oscillation around `2/5`, geometric bounds and exact early
values are recorded.

`MiddleCubicGapRatioTwelfthDerivatives.lean` (namespace
`SafeAgents.StockChain.OwnFixedPoint.MiddleCubicGapRatioTwelfthDerivatives`): the explicit twelfth
derivative `155925 P(r)/(2048 (1+r)^13 (r^2+r+1)^11 sqrt(r^2+r+1))` with a primitive degree-23
numerator `P`, the derivative chain for the eleventh derivative and for the iterated twelfth
derivative, sign certificates (positive on `[0, 11]`, negative on `[12, infinity)`), the shape laws
for the eleventh derivative (strictly increasing then strictly decreasing) and for the convexity and
concavity of the tenth derivative, a unique zero of the twelfth derivative in `(11, 12)` from strict
decrease of the numerator on `[11, infinity)`, and exact values at `0` and at the fresh Eisenstein
ratios `55/57`, `57/55`, `65/88`, `88/65` (`middleCubicNormalizedGapTwelfthDeriv_zero`,
`middleCubicNormalizedGapTwelfthDeriv_fiftyfive_fiftysevenths` and the analogous value lemmas).

`UniformBoxUndecicThetaCertificates.lean` (namespace
`SafeAgents.StockChain.OwnFixedPoint.UniformBoxUndecicThetaCertificates`): the fresh uniform
contraction box `B = 2`, `rho = 1/16384`, `Theta = 11` and tuple `(1, 1, 1/16384, 11, 2)`. Exact
losses (`stockHoldLoss_undecicTuple` = `268451841/549755813888`, `stockUseLoss_undecicTuple` =
`147457/268435456`), pointwise constant (`stockOwnContractionConstant_undecicTuple` =
`33540095 beta/(1073807364 log 2)`, at `beta = 2` equal to `33540095/(536903682 log 2)`), uniform
factor `uniformBoxContractionFactor_undecicBox` = `1/(16 log 2)` in `(9/100, 1/11)`, pointwise
window `(901/10000, 451/5000)`, sharpness witnesses `not_undecicBox_uniform_bound_563_6250`,
`not_undecicBox_uniform_bound_901_10000` and `not_undecicBox_uniform_bound_nine_hundredths`, the
ratio `268320760/268451841` with window `(2046/2047, 2047/2048)`
(`stockOwnContractionConstant_undecicTuple_ratio`, `undecicTuple_ratio_window`), the contraction
threshold `beta < 1073807364 log 2/33540095` (`undecicTuple_contraction_lt_one_iff`), the exact gap
`131081/(4295229456 log 2)` (`uniformBoxContractionFactor_sub_undecicTuple`) and the
halve-rate/shift-Theta law to the decic box (`uniformBoxContractionFactor_undecicBox_eq_decicBox`),
with the uniform fixed-point and six-step millionth certificates and the `(1/11)^n` majorant.

`ParCurvedTenthOrderRates.lean` (namespace `SafeAgents.Constrained.ParCurvedTenthOrderRates`):
tenth-order defect rates along curved two-action `Par` paths. The quantitative tenth-order
exponential Taylor remainder bound `mul_pow10_exp_div_taylor_error_bound`, its limit form
`tendsto_mul_pow10_exp_div_tenth_order`, the exact tenth-order alternating sigmoid expansion
`one_sub_sigmoid_eq_tenth_sum_add_remainder` and two-sided bounds
`one_sub_sigmoid_tenth_order_bounds`, the normalized curved sigmoid defect limit
`tendsto_curved_sigmoid_defect_tenth_order` (gap `t S + R + C / t`, `S > 0`, limit `C^10/3628800`),
the lift to every two-action curved strength path `tendsto_curve_one_sub_law_defect_tenth_order`,
the path expansion `one_sub_law_withStrengths_curve_tenth_order_expansion`, the high-point
specialization `tendsto_high_law_curved_defect_tenth_order` with exact specialisations at `3`,
`-1/2`, `4/3` and `-5/2`, a mixed-argument limit
`tendsto_curved_sigmoid_defect_tenth_order_three_two_four` and the two-sided path bounds
`one_sub_law_withStrengths_curve_tenth_order_bounds`.


`FoldMobiusThreeTwentyEighthsTwoThirds.lean` (namespace
`SafeAgents.StockChain.OwnFixedPoint.FoldMobiusThreeTwentyEighthsTwoThirds`): exact iterates of the
upper fold argument map at `L = 3/28` (fixed points `1/7` and `3/4`, attracting rate `7/24`,
discriminant square `(17/28)^2`). From zero the orbit is
`3 (24^n - 7^n)/(21 * 24^n - 4 * 7^n)` and from `2/3` it is
`(24^n + 33 * 7^n)/(7 * 24^n + 44 * 7^n)`
(`foldUpperArgMap_threeTwentyEighths_iterate_zero`,
`foldUpperArgMap_threeTwentyEighths_iterate_twoThirds`,
`foldUpperArgMap_threeTwentyEighths_oneSeventh`,
`foldUpperArgMap_threeTwentyEighths_threeQuarters`), with positive denominators, exact
displacements from both fixed points, confinement and strict orbit monotonicity.

`FoldMobiusThreeTwentyEighthsThreeTenths.lean` (namespace
`SafeAgents.StockChain.OwnFixedPoint.FoldMobiusThreeTwentyEighthsThreeTenths`): exact iterates of
the upper fold argument map at `L = 3/28` (fixed points `1/7`, `3/4`) and of the lower map at
`L = 3/10` (fixed points `1/5` and `-3/2`, discriminant square `(17/10)^2`, attracting rate
`-5/12`). From zero and from `2/5` the upper map gives
`3 (24^n - 7^n)/(21 * 24^n - 4 * 7^n)` and
`(7 * 24^n + 27 * 7^n)/(49 * 24^n + 36 * 7^n)`
(`foldUpperArgMap_threeTwentyEighths_iterate_zero`,
`foldUpperArgMap_threeTwentyEighths_iterate_twoFifths`); the lower map gives
`3 (12^n - (-5)^n)/(15 * 12^n + 2 * (-5)^n)` and
`(11 * 12^n + 6 * (-5)^n)/(55 * 12^n - 4 * (-5)^n)` from zero and `1/3`
(`foldLowerArgMap_threeTenths_iterate_zero`, `foldLowerArgMap_threeTenths_iterate_third`), with
denominator positivity, displacements, confinement, parity oscillation and exact early values.

`UniformBoxDuodecicThetaCertificates.lean` (namespace
`SafeAgents.StockChain.OwnFixedPoint.UniformBoxDuodecicThetaCertificates`): the fresh uniform
contraction box `B = 2`, `rho = 1/32768`, `Theta = 12` and tuple `(1, 1, 1/32768, 12, 2)`. Exact
losses (`stockHoldLoss_duodecicTuple` = `1073774593/4398046511104`, `stockUseLoss_duodecicTuple` =
`294913/1073741824`), pointwise constant (`stockOwnContractionConstant_duodecicTuple` =
`134189055 beta/(4295098372 log 2)`, at `beta = 2` equal to `134189055/(2147549186 log 2)`), uniform
factor `uniformBoxContractionFactor_duodecicBox` = `1/(16 log 2)` in `(9/100, 1/11)`, pointwise
window `(90145/1000000, 9014/100000)` (with `stockOwnContractionConstant_duodecicTuple_two_window`),
sharpness witnesses `not_duodecicBox_uniform_bound_90145_1000000`,
`not_duodecicBox_uniform_bound_9014_100000` and `not_duodecicBox_uniform_bound_nine_hundredths`, the
ratio `1073512440/1073774593` with window `(4094/4095, 4095/4096)`
(`stockOwnContractionConstant_duodecicTuple_ratio`, `duodecicTuple_ratio_window`), the contraction
threshold `beta < 4295098372 log 2/134189055` (`duodecicTuple_contraction_lt_one_iff`) with window
`duodecicTuple_contraction_threshold_window`, the exact gap `262153/(17180393488 log 2)`
(`uniformBoxContractionFactor_sub_duodecicTuple`), the halve-rate/shift-Theta laws to the undecic and
decic boxes (`uniformBoxContractionFactor_duodecicBox_eq_undecicBox`,
`uniformBoxContractionFactor_duodecicBox_eq_decicBox`), and the unique fixed-point and six-step
millionth certificates with the `(1/11)^n` majorant.

`ParCurvedEleventhOrderRates.lean` (namespace `SafeAgents.Constrained.ParCurvedEleventhOrderRates`):
eleventh-order defect rates along curved two-action `Par` paths. The quantitative eleventh-order
exponential Taylor remainder bound `mul_pow11_exp_div_taylor_error_bound`, its limit form
`tendsto_mul_pow11_exp_div_eleventh_order`, the exact eleventh-order alternating sigmoid expansion
`one_sub_sigmoid_eq_eleventh_sum_add_remainder` and two-sided bounds
`one_sub_sigmoid_eleventh_order_bounds`, the normalized curved sigmoid defect limit
`tendsto_curved_sigmoid_defect_eleventh_order` (gap `t S + R + C / t`, `S > 0`, limit
`-C^11/39916800`), the lift to every two-action curved strength path
`tendsto_curve_one_sub_law_defect_eleventh_order`, the path expansion
`one_sub_law_withStrengths_curve_eleventh_order_expansion`, the high-point specialization
`tendsto_high_law_curved_defect_eleventh_order` with exact specialisations at `2`, `1/2`, `4`,
`-3/2`, mixed-argument limits `tendsto_curved_sigmoid_defect_eleventh_order_five_one_two` and
`tendsto_curved_sigmoid_defect_eleventh_order_three_two_three_halves`, and the two-sided path
bounds `one_sub_law_withStrengths_curve_eleventh_order_bounds`.

`ThreeOneFourSliceCounterexamples.lean` (namespace
`SafeAgents.StockChain.OwnFixedPoint.ThreeOneFourConditionalCounterexamples`): fresh rational
fold-threshold counterexamples on the slice `(gamma_h, zeta, eta) = (3, 1, 4)`, where `S = 1/256`
and `c = 1/16`. The pure-loss ratio `(16 r^2 + r + 1)/(256 r^2 + 256 r + 1)` has fibres `r1 = r2` or
`256 r1 r2 - 16 r1 - 16 r2 - 17 = 0`; the distinct discounts `1/8` and `19/16` share ratio `11/296`
and both thresholds, the values at `1/8`, `1/4`, `1/2` reverse direction, and both thresholds are
monotone in neither direction. At `r = 1/4` the ratio is `1/36` and the thresholds are
`(7/5) log 2` and `(5/7) log 2`; the strengths `1/10` and `4/5` witness positive and negative
discriminants across `log 2`, the corrected polynomial-sign and discriminant characterisations are
proved, and the routine `log 2` windows are recorded.

`SeventeenSixtyTwosBridge.lean` (namespace
`SafeAgents.StockChain.OwnFixedPoint.SeventeenSixtyTwosBridge`): the fresh 50-theorem rational
bridge at `(3, 1, 17/62, 1)`: wait weights `79/62`, `5187/3844`, `326507/238328` and
`20326955/14776336`, hold and use losses `1369/3844 = (37/62)^2` and `576/961 = (24/31)^2`, ratio
`1369/2304` with square root `37/48`, upper threshold `(85/11) log 2`, lower threshold
`(11/85) log 2`, gap `(7104/935) log 2` (strictly below `8 log 2`), the mixed loss, own-reference
`Par` law and odds, discriminant factorisation and double-root quadratics.

`MiddleCubicGapRatioThirteenthDerivatives.lean` (namespace
`SafeAgents.StockChain.OwnFixedPoint.MiddleCubicGapRatioThirteenthDerivatives`): the explicit
thirteenth derivative `2027025 M(r)/(4096 (1+r)^14 (r^2+r+1)^12 sqrt(r^2+r+1))` with primitive
degree-twenty-five numerator `M`, its derivative chain, a Bernstein certificate `M < 0` on `[0, 12]`
and a shifted expansion `M > 0` on `[13, infinity)`, strict increase of the numerator on
`[12, infinity)`, exact pointwise signs at `62/5` and `25/2` producing the unique zero brackets
`(12, 13)` and `(62/5, 25/2)`, shape refinements for the twelfth derivative (strict
decrease/increase) and the eleventh derivative (concavity/convexity) at `62/5` and `25/2`, and
exact values at `0`, `19/80`, `80/19`, `40/77`, `77/40` and `261/19`.


`FoldMobiusFiveFortySecondsSixFiftyFifths.lean` (namespace
`SafeAgents.StockChain.OwnFixedPoint.FoldMobiusFiveFortySecondsSixFiftyFifths`): exact iterates of the
fold argument maps at `L = 5/42` (upper) and `L = 6/55` (lower). The upper map has fixed points
`1/6` (attracting, multiplier `12/35`) and `5/7`, discriminant square `(23/42)^2`, and gives
`5 (35^n - 12^n)/(30 * 35^n - 7 * 12^n)` from zero and `(35^n + 45 * 12^n)/(6 * 35^n + 63 * 12^n)`
from `2/3` (`foldUpperArgMap_fiveFortySeconds_iterate_zero`,
`foldUpperArgMap_fiveFortySeconds_iterate_twoThirds`). The lower map has fixed points `1/11`
(attracting, multiplier `-11/60`) and `-6/5`, discriminant square `(71/55)^2`, and gives
`6 (60^n - (-11)^n)/(66 * 60^n + 5 * (-11)^n)` from zero and
`(17 * 60^n + 54 * (-11)^n)/(187 * 60^n - 45 * (-11)^n)` from `1/2`
(`foldLowerArgMap_sixFiftyFifths_iterate_zero`, `foldLowerArgMap_sixFiftyFifths_iterate_half`), with
positive denominators, exact displacements, confinement, parity oscillation and exact early values.

`FortySeventyThirdsBridge.lean` (namespace
`SafeAgents.StockChain.OwnFixedPoint.FortySeventyThirdsBridge`): the fresh rational bridge at
`(3, 1, 40/73, 1)` with conic `2 r^2 + r + 1 = (107/73)^2`: wait weights `113/73`, `9849/5329` and
the next two, hold and use losses as rational squares, ratio `11449/23409` with square root
`107/153`, upper threshold `(130/23) log 2`, lower threshold `(23/130) log 2`, gap `(16371/2990) log 2`
inside `(5 log 2, 6 log 2)`, and the mixed loss, own-reference/Par law, odds, discriminant
factorisation and double-root quadratics (`waitWeight_forty_seventy_thirds_one`,
`waitWeight_forty_seventy_thirds_two`, `stockOwnLossRatio_three_one_forty_seventy_thirds_one`,
`sqrt_stockOwnLossRatio_three_one_forty_seventy_thirds_one`,
`stockOwnFoldStrengthThreshold_three_one_forty_seventy_thirds_one`,
`stockOwnFoldLowerStrengthThreshold_three_one_forty_seventy_thirds_one`,
`stockOwnFoldThresholdGap_three_one_forty_seventy_thirds_one`,
`stockOwnFoldThresholdGap_three_one_forty_seventy_thirds_one_window` and the remaining theorems).

`ThreeOneFiveSliceCounterexamples.lean` (namespace
`SafeAgents.StockChain.OwnFixedPoint.ThreeOneFiveSliceConditionalCounterexamples`): fresh rational
fold-threshold counterexamples on the slice `(gamma_h, zeta, eta) = (3, 1, 5)`, where `S = 1/1024`
and `c = 1/32`. The pure-loss ratio `(32 r^2 + r + 1)/(1024 r^2 + 1024 r + 1)` has fibres `r1 = r2`
or `1024 r1 r2 - 32 r1 - 32 r2 - 33 = 0` for the ratio and for both thresholds. The distinct
discounts `1/8` and `37/96` share ratio `13/1160` and both thresholds, while the values drop to
`13/1284` at `1/4`, refuting the unconditional equality and monotonicity laws; the corrected
polynomial-sign comparison laws and discriminant characterisations are proved
(`stockOwnLossRatio_three_one_five_slice_eq_iff`,
`stockOwnFoldStrengthThreshold_three_one_five_slice_eq_iff`,
`stockOwnFoldStrengthThreshold_three_one_five_slice_eighth_eq_thirtyseven_ninety_sixths`,
`not_monotone_stockOwnFoldStrengthThreshold_gammaR_three_one_five_slice` and the remaining
theorems).

`TwentyOneSeventyThirdsBridge.lean` (namespace
`SafeAgents.StockChain.OwnFixedPoint.TwentyOneSeventyThirdsBridge`): the fresh rational bridge at
`(3, 1, 21/73, 1)` with conic `(88/73)^2`: wait weights `94/73`, `7303/5329`, `542380/389017` and
`39788221/28398241`, hold and use losses `(44/73)^2` and `(115/146)^2`, ratio `7744/13225` with
square root `88/115`, upper threshold `(203/27) log 2`, lower threshold `(27/203) log 2`, gap
`(40480/5481) log 2` inside `(7 log 2, 8 log 2)`, and the mixed loss, own-reference/Par law, odds,
discriminant factorisation and double-root quadratics
(`waitWeight_twentyone_seventythirds_one`, `waitWeight_twentyone_seventythirds_two`,
`stockOwnLossRatio_three_one_twentyone_seventythirds_one`,
`sqrt_stockOwnLossRatio_three_one_twentyone_seventythirds_one`,
`stockOwnFoldStrengthThreshold_three_one_twentyone_seventythirds_one`,
`stockOwnFoldLowerStrengthThreshold_three_one_twentyone_seventythirds_one`,
`stockOwnFoldThresholdGap_three_one_twentyone_seventythirds_one`,
`stockOwnFoldThresholdGap_three_one_twentyone_seventythirds_one_window` and the remaining
theorems).

`ParCurvedTwelfthOrderRates.lean` (namespace `SafeAgents.Constrained.ParCurvedTwelfthOrderRates`):
twelfth-order defect rates along curved two-action `Par` paths. The quantitative duodecic
exponential Taylor remainder bound `mul_pow12_exp_div_taylor_error_bound` (constant
`(1/5782233600) |a|^13 / t`), its limit form `tendsto_mul_pow12_exp_div_twelfth_order`, the exact
twelfth-order alternating sigmoid expansion `one_sub_sigmoid_eq_twelfth_sum_add_remainder` and
two-sided bounds `one_sub_sigmoid_twelfth_order_bounds`, the normalized curved sigmoid defect limit
`tendsto_curved_sigmoid_defect_twelfth_order` (gap `t S + R + C / t`, `S > 0`, limit
`C^12/479001600`), the lift to every two-action curved strength path
`tendsto_curve_one_sub_law_defect_twelfth_order`, the path expansion
`one_sub_law_withStrengths_curve_twelfth_order_expansion`, the high-point specialization
`tendsto_high_law_curved_defect_twelfth_order` with exact specialisations at `3`, `1/3`, `-2`,
`6/5`, mixed-argument limits `tendsto_curved_sigmoid_defect_twelfth_order_seven_three_two` and
`tendsto_curved_sigmoid_defect_twelfth_order_two_five_three_halves`, and the two-sided path bounds
`one_sub_law_withStrengths_curve_twelfth_order_bounds`.

`MiddleCubicGapRatioFourteenthDerivatives.lean` (namespace
`SafeAgents.StockChain.OwnFixedPoint.MiddleCubicGapRatioFourteenthDerivatives`): the explicit
fourteenth derivative `14189175 M(r)/(8192 (1+r)^15 (r^2+r+1)^13 sqrt(r^2+r+1))` with primitive
degree-twenty-seven numerator `M`. A Bernstein certificate gives `M > 0` on `[0, 13]`, its
derivative is strictly negative on `[13, infinity)`, and exact pointwise signs at `40/3` and `67/5`
give the unique zero bracket `(40/3, 67/5)` alongside the wider bracket `(13, 14)`. Hence the
thirteenth derivative is strictly increasing on `[0, 40/3]` and strictly decreasing on
`[67/5, infinity)`, with convexity on `[0, 40/3]` and concavity on `[67/5, infinity)` for the
twelfth derivative, and exact values are recorded at `0`, `24/95`, `95/24`, `69/91` and `91/69`
(`middleCubicNormalizedGapFourteenthDeriv_pos_of_le_13`,
`middleCubicNormalizedGapFourteenthDeriv_pos_of_le_forty_thirds`,
`middleCubicNormalizedGapFourteenthDeriv_neg_of_ge_sixtyseven_fifths`,
`middleCubicNormalizedGapFourteenthDeriv_neg_of_ge_fourteen`,
`middleCubicNormalizedGapFourteenthDeriv_zero`,
`middleCubicNormalizedGapFourteenthDeriv_twentyfour_ninetyfifths`,
`middleCubicNormalizedGapFourteenthDeriv_ninetyfive_twentyfourths`,
`middleCubicNormalizedGapFourteenthDeriv_sixtynine_ninetyfirsts`,
`middleCubicNormalizedGapFourteenthDeriv_ninetyone_sixtyninths`).

`UniformBoxTredecicThetaCertificates.lean` (namespace
`SafeAgents.StockChain.OwnFixedPoint.UniformBoxTredecicThetaCertificates`): the fresh uniform
contraction box `B = 2`, `rho = 1/65536`, `Theta = 13` and tuple `(1, 1, 1/65536, 13, 2)`. Exact
losses (`stockHoldLoss_tredecicTuple` = `4295032833/35184372088832`, `stockUseLoss_tredecicTuple`
= `589825/4294967296`), pointwise constant (`stockOwnContractionConstant_tredecicTuple` =
`536813567 beta/(17180131332 log 2)`, at `beta = 2` equal to `536813567/(8590065666 log 2)`),
uniform factor `uniformBoxContractionFactor_tredecicBox` = `1/(16 log 2)` in `(9/100, 1/11)`,
endpoint window `(90157/1000000, 90159/1000000)`, three sharpness witnesses, the ratio
`4294508536/4295032833` with window `(8190/8191, 8191/8192)`
(`stockOwnContractionConstant_tredecicTuple_ratio`, `tredecicTuple_ratio_window`), the contraction
threshold `beta < 17180131332 log 2/536813567` (`tredecicTuple_contraction_lt_one_iff`), the exact
gap `524297/(68720525328 log 2)` (`uniformBoxContractionFactor_sub_tredecicTuple`), the
halve-rate/shift-Theta law to the duodecic box, and the unique fixed-point and six-step millionth
certificates with the `(1/11)^n` majorant.

`MiddleCubicGapRatioFifteenthDerivatives.lean` (namespace
`SafeAgents.StockChain.OwnFixedPoint.MiddleCubicGapRatioFifteenthDerivatives`): the explicit
fifteenth derivative `212837625 N(r)/(16384 (1+r)^16 (r^2+r+1)^14 sqrt(r^2+r+1))` with primitive
degree-twenty-nine numerator `N`. A Bernstein certificate proves `N < 0` on `[0, 14]`, and the
shifted expansion proves `N' > 0` on `[14, infinity)`; exact signs at `143/10` and `43/3` give the
unique zero brackets `(14, 15)` and `(143/10, 43/3)`. Hence the fourteenth derivative is strictly
antitone on `[0, 143/10]` and strictly monotone on `[43/3, infinity)`, the thirteenth derivative is
concave on `[0, 143/10]` and convex on `[43/3, infinity)`, and exact values are recorded at `0`,
`56/115`, `115/56`, `75/112` and `112/75`
(`middleCubicNormalizedGapFifteenthDeriv_neg_of_le_14`,
`middleCubicNormalizedGapFifteenthDeriv_neg_of_le_143_10`,
`middleCubicNormalizedGapFifteenthDeriv_pos_of_ge_43_3`,
`middleCubicNormalizedGapFifteenthDeriv_pos_of_ge_15`,
`existsUnique_middleCubicNormalizedGapFifteenthDeriv_eq_zero`,
`existsUnique_middleCubicNormalizedGapFifteenthDeriv_eq_zero_bracket`,
`middleCubicNormalizedGapFourteenthDeriv_strictAntiOn_Icc_zero_14`,
`middleCubicNormalizedGapFourteenthDeriv_strictAntiOn_Icc_zero_143_10`,
`middleCubicNormalizedGapFourteenthDeriv_strictMonoOn_Ici_43_3`,
`middleCubicNormalizedGapFourteenthDeriv_strictMonoOn_Ici_15`,
`middleCubicNormalizedGapThirteenthDeriv_concaveOn_Icc_zero_14`,
`middleCubicNormalizedGapThirteenthDeriv_concaveOn_Icc_zero_143_10`,
`middleCubicNormalizedGapThirteenthDeriv_convexOn_Ici_43_3`,
`middleCubicNormalizedGapThirteenthDeriv_convexOn_Ici_15`,
`middleCubicNormalizedGapFifteenthDeriv_zero`,
`middleCubicNormalizedGapFifteenthDeriv_fiftysix_onehundredfifteenths`,
`middleCubicNormalizedGapFifteenthDeriv_onehundredfifteen_fiftysixths`,
`middleCubicNormalizedGapFifteenthDeriv_seventyfive_onehundredtwelfths`,
`middleCubicNormalizedGapFifteenthDeriv_onehundredtwelve_seventyfifths`).

`SixteenOneHundredThirdsBridge.lean` (namespace
`SafeAgents.StockChain.OwnFixedPoint.SixteenOneHundredThirdsBridge`): a fresh rational
wait-weight/plan/fold/Par bridge at `(3, 1, 16/103, 1)`. The conic is
`2 r^2 + r + 1 = (113/103)^2`; wait weights `119/103`, `12513/10609`, `1292935/1092727`,
`133237841/112550881`; hold and use losses `(113/206)^2` and `(135/206)^2`, ratio `(113/135)^2`,
thresholds `(124/11) log 2` and `(11/124) log 2`, gap `(15255/1364) log 2` inside
`(11 log 2, 12 log 2)`, discriminant prefactor `(1364/10609)^2`, double-root quadratics
`(log 2/42436)(248 x - 135)^2` and `(log 2/42436)(22 x - 135)^2`, middle-fold roots `135/248`
and `135/22`, and uniqueness below the upper threshold (the remaining theorems under the
`three_one_sixteen_one_hundred_thirds` suffix).

`NineteenSeventyNinthsBridge.lean` (namespace
`SafeAgents.StockChain.OwnFixedPoint.NineteenSeventyNinthsBridge`): a fresh rational
wait-weight/plan/fold/Par bridge at `(3, 1, 19/79, 1)`. The conic is `2 r^2 + r + 1 = (92/79)^2`;
wait weights `98/79`, `8103/6241`, `646996/493039`, `51243005/38950081`; hold and use losses
`(46/79)^2` and `(117/158)^2`, ratio `(92/117)^2`, thresholds `(209/25) log 2` and
`(25/209) log 2`, gap `(43056/5225) log 2` inside `(8 log 2, 9 log 2)`, discriminant prefactor
`(5225/24964)^2` (value `-(11056100/38950081) (log 2)^2` at `log 2`), coalesced roots `117/209`
and `117/25`, the double-root quadratics, middle-fold locations and uniqueness below the upper
threshold (the remaining theorems under the `three_one_nineteen_seventyninths` suffix).

`ParCurvedThirteenthOrderRates.lean` (namespace
`SafeAgents.Constrained.ParCurvedThirteenthOrderRates`): thirteenth-order defect rates along
curved two-action `Par` paths. The quantitative tredecic exponential Taylor remainder bound
`mul_pow13_exp_div_taylor_error_bound` with constant `1/81366405120`, its limit form
`tendsto_mul_pow13_exp_div_thirteenth_order`, the exact thirteenth-order alternating sigmoid
expansion `one_sub_sigmoid_eq_thirteenth_sum_add_remainder` and two-sided bounds
`one_sub_sigmoid_thirteenth_order_bounds`, the normalized curved sigmoid defect limit
`tendsto_curved_sigmoid_defect_thirteenth_order` (gap `t S + R + C / t`, `S > 0`, limit
`-C^13/6227020800`), the lift to every two-action curved strength path
`tendsto_curve_one_sub_law_defect_thirteenth_order`, the path expansion
`one_sub_law_withStrengths_curve_thirteenth_order_expansion`, the high-point specialization
`tendsto_high_law_curved_defect_thirteenth_order` with exact rational values at `2`, `-1` and
`3/2` (`tendsto_high_law_curved_defect_thirteenth_order_two`,
`tendsto_high_law_curved_defect_thirteenth_order_neg_one`,
`tendsto_high_law_curved_defect_thirteenth_order_three_halves`), the mixed-argument limits
`tendsto_curved_sigmoid_defect_thirteenth_order_five_two_two` and
`tendsto_curved_sigmoid_defect_thirteenth_order_four_neg_one_neg_one`, and the two-sided path
bounds `one_sub_law_withStrengths_curve_thirteenth_order_bounds`.

`UniformBoxQuattuordecicThetaCertificates.lean` (namespace
`SafeAgents.StockChain.OwnFixedPoint.UniformBoxQuattuordecicThetaCertificates`): the fresh uniform
contraction box `B = 2`, `rho = 1/131072`, `Theta = 14` and tuple `(1, 1, 1/131072, 14, 2)`. Exact
losses (`stockHoldLoss_quattuordecicTuple` = `17180000257/281474976710656`,
`stockUseLoss_quattuordecicTuple` = `1179649/17179869184`), pointwise constant
(`stockOwnContractionConstant_quattuordecicTuple` = `2147368959 beta/(68720001028 log 2)`, at
`beta = 2` equal to `2147368959/(34360000514 log 2)`), uniform factor
`uniformBoxContractionFactor_quattuordecicBox` = `1/(16 log 2)`, windows and three sharpness
witnesses, the ratio `17178951672/17180000257` with window, the contraction threshold
(`quattuordecicTuple_contraction_lt_one_iff`, `quattuordecicTuple_contraction_threshold_window`),
the exact gap `1048585/(274880004112 log 2)` (`uniformBoxContractionFactor_sub_quattuordecicTuple`),
the halve-rate/shift-Theta laws to the tredecic and duodecic boxes, the scaled and rate-doubled
laws, the unique fixed point (`quattuordecicTuple_existsUnique_fixedPoint`,
`existsUnique_stockOwnFixedPoint_quattuordecicBox`), six-step millionth certificates
(`dist_stockOwnIterFrom_quattuordecicBox_lt_millionth_of_six_le`,
`stockOwnIterOne_sub_half_quattuordecicBox_lt_millionth_of_six_le`) and the `(1/11)^n` majorant
(`dist_stockOwnIterFrom_quattuordecicTuple_le_eleventh_pow`,
`dist_stockOwnIterFrom_quattuordecicTuple_lt_millionth_of_six_le`).

`FoldMobiusSevenSeventySecondsEighteenThirtyFifths.lean` (namespace
`SafeAgents.StockChain.OwnFixedPoint.FoldMobiusSevenSeventySecondsEighteenThirtyFifths`): fresh
fold-Mobius iterates at `L = 7/72` (upper map) and `L = 18/35` (lower map), reusing only
`FoldThresholdMobiusAlgebra`. Upper: discriminant `(47/72)^2`, fixed points `1/8` and `7/9`, with
multipliers `16/63` and `63/16`, closed forms from `0`:
`7(63^n - 16^n)/(56*63^n - 9*16^n)` and from `3/4`:
`(63^n + 140*16^n)/(8*63^n + 180*16^n)`. Lower: discriminant `(73/35)^2`, fixed points `2/7` and
`-9/5`, with multipliers `-28/45` and `-45/28`, closed forms from `0`:
`18(45^n - (-28)^n)/(63*45^n + 10*(-28)^n)` and from `3/5`:
`(120*45^n + 99*(-28)^n)/(420*45^n - 55*(-28)^n)`. Positive denominators, exact displacements,
range, monotonicity or parity oscillation, geometric bounds, and exact first three values for all
four orbits (62 declarations under the `sevenSeventySeconds` and `eighteenThirtyFifths` prefixes).

`ThreeOneSixSliceCounterexamples.lean` (namespace
`SafeAgents.StockChain.OwnFixedPoint.ThreeOneSixSliceConditionalCounterexamples`): a fresh
rational fold-threshold counterexample development on the slice `(3, 1, 6)`. There
`S = 1/4096`, `c = 1/64` and `q(r) = (64 r^2 + r + 1)/(4096 r^2 + 4096 r + 1)`; the equality fibre
for the ratio and both fold thresholds is `r1 = r2` or
`4096 r1 r2 - 64 r1 - 64 r2 - 65 = 0` (`stockOwnLossRatio_three_one_six_slice_eq_iff`,
`stockOwnFoldStrengthThreshold_three_one_six_slice_eq_iff`,
`stockOwnFoldLowerStrengthThreshold_three_one_six_slice_eq_iff`). The distinct positive discounts
`1/8` and `73/448` have ratio `17/4616` and equal upper and lower thresholds
(`stockOwnFoldStrengthThreshold_three_one_six_slice_eighth_eq_seventythree_fourhundredfortyeighths`,
`stockOwnFoldLowerStrengthThreshold_three_one_six_slice_eighth_eq_seventythree_fourhundredfortyeighths`),
refuting unconditional injectivity and strict monotonicity/antitonicity. The values at `1/16`,
`1/8` and `1/4` are `1/208`, `17/4616` and `1/244`, giving order reversals and refuting
`Monotone` and `Antitone` for the ratio and both thresholds; exact rational losses,
polynomial-sign strict-comparison iff laws
(`stockOwnLossRatio_three_one_six_slice_lt_iff`,
`stockOwnFoldStrengthThreshold_three_one_six_slice_lt_iff`,
`stockOwnFoldLowerStrengthThreshold_three_one_six_slice_lt_iff`) and four corrected conditional
discriminant laws complete the file (50 declarations).

`MiddleCubicGapRatioSixteenthDerivatives.lean` (namespace
`SafeAgents.StockChain.OwnFixedPoint.MiddleCubicGapRatioSixteenthDerivatives`): the explicit
sixteenth derivative `212837625 N(r)/(32768 (1+r)^17 (r^2+r+1)^15 sqrt(r^2+r+1))` with primitive
degree-thirty-one numerator `N`, its derivative chain and iterated-derivative theorems. Two-piece
Bernstein certificates show `N > 0` on `[0, 15]`, and the shifted expansion shows `N' < 0` on
`[15, infinity)`. Exact signs at the fresh thresholds `168/11` and `107/7` give the unique zero
bracket `(168/11, 107/7)`, alongside the wider bracket `(15, 16)`. Consequently the sixteenth
derivative is positive on `[0, 15]` and `[0, 168/11]` and negative on `[107/7, infinity)` and
`[16, infinity)`, the fifteenth derivative is strictly increasing or strictly decreasing on those
intervals, the fourteenth derivative is convex or concave there, and exact values are recorded at
`0` (`462230947055752875/32768`) and at the fresh Eisenstein ratios `13/120`, `120/13`, `25/143`
and `143/25` (`middleCubicNormalizedGapSixteenthDeriv_pos_of_le_15`,
`middleCubicNormalizedGapSixteenthDeriv_pos_of_le_168_11`,
`middleCubicNormalizedGapSixteenthDeriv_neg_of_ge_107_7`,
`middleCubicNormalizedGapSixteenthDeriv_neg_of_ge_16`,
`existsUnique_middleCubicNormalizedGapSixteenthDeriv_eq_zero_bracket`,
`middleCubicNormalizedGapFifteenthDeriv_strictMonoOn_Icc_zero_15`,
`middleCubicNormalizedGapFifteenthDeriv_strictAntiOn_Ici_107_7`,
`middleCubicNormalizedGapFourteenthDeriv_convexOn_Icc_zero_15`,
`middleCubicNormalizedGapFourteenthDeriv_concaveOn_Ici_107_7`,
`middleCubicNormalizedGapSixteenthDeriv_zero`,
`middleCubicNormalizedGapSixteenthDeriv_thirteen_onehundredtwentieths`,
`middleCubicNormalizedGapSixteenthDeriv_onehundredtwenty_thirteenths`,
`middleCubicNormalizedGapSixteenthDeriv_twentyfive_onehundredfortythirds`,
`middleCubicNormalizedGapSixteenthDeriv_onehundredfortythree_twentyfifths`).

`ParCurvedFourteenthOrderRates.lean` (namespace
`SafeAgents.Constrained.ParCurvedFourteenthOrderRates`): fourteenth-order defect rates along
curved two-action `Par` paths. The quantitative tetradecic exponential Taylor remainder bound
`mul_pow14_exp_div_taylor_error_bound` with constant `1/1225944720000` and remainder order
`|a|^15/t`, its limit form `tendsto_mul_pow14_exp_div_fourteenth_order` (limit
`a^14/87178291200`), the exact alternating sigmoid expansion
`one_sub_sigmoid_eq_fourteenth_sum_add_remainder` and two-sided bounds
`one_sub_sigmoid_fourteenth_order_bounds`, the normalized curved sigmoid defect limit
`tendsto_curved_sigmoid_defect_fourteenth_order` (gap `t S + R + C / t`, `S > 0`, limit
`C^14/87178291200`), the lift to every two-action curved strength path
`tendsto_curve_one_sub_law_defect_fourteenth_order`, the path expansion
`one_sub_law_withStrengths_curve_fourteenth_order_expansion`, the high-point specialization
`tendsto_high_law_curved_defect_fourteenth_order` with fresh specialisations at `C = 5/4`, `-4/3`
and `2/5` (limits `244140625/936069774062911488`, `131072/203599152481725`,
`8/259811553955078125`), the mixed scalar limits at `(S, R, C) = (3, 4, 5/4)` and
`(6, -2, -4/3)`, and the two-sided path bounds
`one_sub_law_withStrengths_curve_fourteenth_order_bounds`.

`UniformBoxQuindecicThetaCertificates.lean` (namespace
`SafeAgents.StockChain.OwnFixedPoint.UniformBoxQuindecicThetaCertificates`): the fresh uniform
contraction box `B = 2`, `rho = 1/262144`, `Theta = 15` and tuple `(1, 1, 1/262144, 15, 2)`. Exact
losses (`stockHoldLoss_quindecicTuple` = `68719738881/2251799813685248`,
`stockUseLoss_quindecicTuple` = `2359297/68719476736`), tail losses `262145/8589934592` and
`262145/262144`, pointwise constant (`stockOwnContractionConstant_quindecicTuple` =
`8589705215 beta/(274878955524 log 2)`, at `beta = 2` equal to `8589705215/(137439477762 log 2)`
in the window `(90165/1000000, 90166/1000000)`), uniform factor
`uniformBoxContractionFactor_quindecicBox` = `1/(16 log 2)` in `(9/100, 1/11)` with three
sharpness witnesses (`90165/1000000`, `9016/100000`, `9/100` fail), endpoint ratio
`68717641720/68719738881` within `(32766/32767, 32767/32768)`, exact gap
`2097161/(1099515822096 log 2)` and gap ratio `2097161/68719738881`, the contraction threshold
(`quindecicTuple_contraction_lt_one_iff`, window `(22181/1000, 22182/1000)`), the
halve-rate/shift-Theta identifications with the quattuordecic `(1/131072, 14)`, tredecic
`(1/65536, 13)` and duodecic `(1/32768, 12)` boxes, the scaled and rate-doubled laws, the unique
fixed point, six-step millionth certificates and the `(1/11)^n` majorant.

`FoldMobiusFiveSixtySixths.lean` (namespace
`SafeAgents.StockChain.OwnFixedPoint.FoldMobiusFiveSixtySixths`): fresh fold-Mobius iterates at
`L = 5/66` for the upper fold argument map, importing only `FoldThresholdMobiusAlgebra`.
Discriminant `(49/66)^2`, fixed points `1/11` (attracting, multiplier `11/60`) and `5/6`
(multiplier `60/11`). Exact orbits from `0`, `1/2`, `1/4` and `8/11`: from `0`,
`x_n = 5(60^n - 11^n)/(55*60^n - 6*11^n)` with `x_n - 1/11 = -49*11^n/(11(55*60^n - 6*11^n))`
and shortfall at most `(1/11)(11/60)^n`, first values `5/66`, `355/4026`, `21905/242286`; from
`1/2`, `(4*60^n + 45*11^n)/(44*60^n + 54*11^n)`; from `1/4`,
`(2*60^n + 5*11^n)/(22*60^n + 6*11^n)`; from `8/11`,
`(60^n + 55*11^n)/(11*60^n + 66*11^n)`, with positive denominators, exact displacements from
both fixed points, range, strict monotonicity or antitonicity, geometric bounds and exact first
three values (55 declarations under the `foldUpperArgMap_fiveSixtySixths` prefix).

`FoldMobiusNineOneHundredTenthsNineFiftySixths.lean` (namespace
`SafeAgents.StockChain.OwnFixedPoint.FoldMobiusNineOneHundredTenthsNineFiftySixths`): fresh
fold-Mobius iterates at two parameters, importing only `FoldThresholdMobiusAlgebra`. Upper map at
`L = 9/110`: discriminant `(79/110)^2`, fixed points `1/10` and `9/11`, multipliers `20/99` and
`99/20`, closed forms from `0`: `9(99^n - 20^n)/(90*99^n - 11*20^n)` and from `1/2`:
`(7*99^n + 72*20^n)/(70*99^n + 88*20^n)`, first values from `0`: `9/110`, `1071/11110`,
`109629/1104290`. Lower map at `L = 9/56`: discriminant `(79/56)^2`, fixed points `1/8` and
`-9/7`, multipliers `-16/63` and `-63/16`, closed forms from `0`:
`9(63^n - (-16)^n)/(72*63^n + 7*(-16)^n)` and from `3/5`:
`(66*63^n + 171*(-16)^n)/(528*63^n - 133*(-16)^n)`, first values from `0`: `9/56`, `423/3640`,
`28953/227528`. All four orbits carry positive denominators, exact displacements, range
certificates, strict monotonicity or parity oscillation, geometric bounds and exact first three
values (65 declarations).

`NineOneHundredThirtySeventhsBridge.lean` (namespace
`SafeAgents.StockChain.OwnFixedPoint.NineOneHundredThirtySeventhsBridge`): a fresh rational
wait-weight/plan/fold/Par bridge at `(3, 1, 9/137, 1)`. The conic is
`2 L^2 + L + 1 = (142/137)^2`, the hold and use losses are `(71/137)^2 = 5041/18769` and
`(155/274)^2 = 24025/75076`, the ratio is `(142/155)^2 = 20164/24025`, the thresholds are
`(297/13) log 2` and `(13/297) log 2`, and the gap `(88040/3861) log 2` lies between `22 log 2`
and `23 log 2`. The file also records the four wait weights
(`waitWeight_nine_one_hundred_thirty_sevenths_one` to `_four`), the mixed affine loss,
own-reference/Par law and odds, the discriminant prefactor `(3861/75076)^2` with value
`-(19463301/352275361)(log 2)^2` at `log 2`, the double-root quadratics with roots `155/297` and
`155/13`, the middle-fold location and its iff, absence of a fold below the upper threshold, and
fixed-point uniqueness for `0 <= beta < (297/13) log 2` (50 theorems).

`ThreeOneSevenSliceCounterexamples.lean` (namespace
`SafeAgents.StockChain.OwnFixedPoint.ThreeOneSevenSliceConditionalCounterexamples`): a fresh
rational fold-threshold counterexample development on the slice `(3, 1, 7)`. There
`S = 1/16384`, `c = 1/128` and `q(r) = (128 r^2 + r + 1)/(16384 r^2 + 16384 r + 1)`; the equality
fibre for the ratio and both fold thresholds is `r1 = r2` or
`16384 r1 r2 - 128 r1 - 128 r2 - 129 = 0`
(`stockOwnLossRatio_three_one_seven_slice_eq_iff`,
`stockOwnFoldStrengthThreshold_three_one_seven_slice_eq_iff`,
`stockOwnFoldLowerStrengthThreshold_three_one_seven_slice_eq_iff`). The distinct positive discounts
`1/16` and `137/896` both have ratio `25/17424` and equal upper and lower thresholds; the values
at `1/32`, `1/16` and `1/4` are `37/16928`, `25/17424` and `37/20484`, giving order reversals and
refuting injectivity, strict or non-strict monotonicity and antitonicity. The corrected
polynomial-sign strict-comparison iff laws for the ratio and both thresholds and four conditional
discriminant-sign laws complete the file (50 declarations; a parallel file using the discount
triplet `1/8`, `1/16`, `1/4` was left out).

`MiddleCubicGapRatioSeventeenthDerivatives.lean` (namespace
`SafeAgents.StockChain.OwnFixedPoint.MiddleCubicGapRatioSeventeenthDerivatives`, merged from the
member file `MiddleCubicGapRatioSeventeenthDerivativesM10.lean` with the namespace suffix
dropped): the explicit seventeenth derivative
`3618239625 N(r)/(65536 (1+r)^18 (r^2+r+1)^16 sqrt(r^2+r+1))` with primitive degree-thirty-three
numerator `N`, its derivative chain and iterated-derivative theorems. Two Bernstein certificates
show `N < 0` on `[0, 16]`, and the shifted expansion shows `N' > 0` on `[16, infinity)`. Exact
signs at the fresh thresholds `1623/100` and `406/25` give the unique zero bracket
`(1623/100, 406/25)`, alongside the wider bracket `(16, 17)`. Consequently the sixteenth
derivative is strictly decreasing on `[0, 16]` and `[0, 1623/100]` and strictly increasing on
`[406/25, infinity)` and `[17, infinity)`, the fifteenth derivative is concave or convex on those
intervals, and exact values are recorded at `0` (`-15592361439072292875/65536`) and at the fresh
Eisenstein ratios `21/320`, `320/21`, `29/195` and `195/29`
(`middleCubicNormalizedGapSeventeenthDeriv_neg_of_le_16`,
`middleCubicNormalizedGapSeventeenthDeriv_neg_of_le_1623_100`,
`middleCubicNormalizedGapSeventeenthDeriv_pos_of_ge_406_25`,
`middleCubicNormalizedGapSeventeenthDeriv_pos_of_ge_17`,
`existsUnique_middleCubicNormalizedGapSeventeenthDeriv_eq_zero_bracket`,
`middleCubicNormalizedGapSixteenthDeriv_strictAntiOn_Icc_zero_16`,
`middleCubicNormalizedGapSixteenthDeriv_strictAntiOn_Icc_zero_1623_100`,
`middleCubicNormalizedGapSixteenthDeriv_strictMonoOn_Ici_406_25`,
`middleCubicNormalizedGapFifteenthDeriv_concaveOn_Icc_zero_16`,
`middleCubicNormalizedGapFifteenthDeriv_convexOn_Ici_406_25`,
`middleCubicNormalizedGapSeventeenthDeriv_zero`,
`middleCubicNormalizedGapSeventeenthDeriv_twentyone_threehundredtwentieths`,
`middleCubicNormalizedGapSeventeenthDeriv_threehundredtwenty_twentyfirsts`,
`middleCubicNormalizedGapSeventeenthDeriv_twentynine_onehundredninetyfifths`,
`middleCubicNormalizedGapSeventeenthDeriv_onehundredninetyfive_twentyninths`). A parallel file
`MiddleCubicGapRatioSeventeenthDerivatives.lean` by another member failed to compile (heartbeat
timeout in a private uniqueness lemma) and was left out.

`ParCurvedFifteenthOrderRates.lean` (namespace
`SafeAgents.Constrained.ParCurvedFifteenthOrderRates`): fifteenth-order defect rates along curved
two-action `Par` paths. The quantitative quindecic exponential Taylor remainder bound
`mul_pow15_exp_div_taylor_error_bound` with constant `17/334764638208000` and remainder order
`|a|^16/t`, its limit form `tendsto_mul_pow15_exp_div_fifteenth_order` (limit
`a^15/1307674368000`), the exact alternating sigmoid expansion
`one_sub_sigmoid_eq_fifteenth_sum_add_remainder` and two-sided bounds
`one_sub_sigmoid_fifteenth_order_bounds`, the normalized curved sigmoid defect limit
`tendsto_curved_sigmoid_defect_fifteenth_order` (gap `t S + R + C / t`, `S > 0`, limit
`-C^15/1307674368000`), the lift to every two-action curved strength path
`tendsto_curve_one_sub_law_defect_fifteenth_order`, the path expansion
`one_sub_law_withStrengths_curve_fifteenth_order_expansion`, the high-point specialization
`tendsto_high_law_curved_defect_fifteenth_order` with fresh specialisations at `C = 3/4`, `-2/3`
and `7/5` (limits `-19683/1926069493956608000`, `16/9161961861677625` and
`-96889010407/814429687500000000000`), the mixed scalar limits at `(S, R, C) = (4, 3, 3/4)` and
`(9, -5, -2/3)`, and the two-sided path bounds
`one_sub_law_withStrengths_curve_fifteenth_order_bounds`.

`UniformBoxSexdecicThetaCertificates.lean` (namespace
`SafeAgents.StockChain.OwnFixedPoint.UniformBoxSexdecicThetaCertificates`): the fresh uniform
contraction box `B = 2`, `rho = 1/524288`, `Theta = 16` and tuple `(1, 1, 1/524288, 16, 2)`. Exact
losses (`stockHoldLoss_sexdecicTuple` = `274878431233/18014398509481984`,
`stockUseLoss_sexdecicTuple` = `4718593/274877906944`), tail losses `524289/34359738368` and
`524289/524288`, pointwise constant (`stockOwnContractionConstant_sexdecicTuple` =
`34359279615 beta/(1099513724932 log 2)`, at `beta = 2` equal to
`34359279615/(549756862466 log 2)` in `(90167/1000000, 90168/1000000)`), uniform factor
`uniformBoxContractionFactor_sexdecicBox` = `1/(16 log 2)` in `(9/100, 1/11)` with sharpness
witnesses refuting `90167/1000000`, `9016/100000` and `9/100` and every box member proved below
`1/11`, endpoint ratio `274874236920/274878431233` within `(65534/65535, 65535/65536)`, exact gap
`4194313/(4398054899728 log 2)` with gap ratio `4194313/274878431233`, the contraction threshold
(`sexdecicTuple_contraction_lt_one_iff`, window `(22181/1000, 22182/1000)`), the
halve-rate/shift-Theta identifications with the quindecic and quattuordecic boxes, the scaled and
rate-doubled laws, the unique fixed point, six-step `10^-6` certificates and the `(1/11)^n`
majorant.

`FoldMobiusElevenOneHundredFiftySixths.lean` (namespace
`SafeAgents.StockChain.OwnFixedPoint.FoldMobiusElevenOneHundredFiftySixths`): fresh fold-Mobius
iterates at `L = 11/156` for the upper fold argument map, importing only
`FoldThresholdMobiusAlgebra`. Discriminant `(119/156)^2`, fixed points `1/12` and `11/13`,
multipliers `24/143` and `143/24`. Two closed-form orbits with positive denominators and exact
displacement factorisations: from `0`, `11(143^n - 24^n)/(132*143^n - 13*24^n)` with first values
`11/156`, `1837/22620`, `269027/3242148`, and from `1/2`,
`(9*143^n + 110*24^n)/(108*143^n + 130*24^n)`, with displacement, range, monotonicity or
oscillation and geometric bounds.

`EightyOneHundredNineteenthsBridge.lean` (namespace
`SafeAgents.StockChain.OwnFixedPoint.EightyOneHundredNineteenthsBridge`): a fresh rational
wait-weight/plan/fold/Par bridge at `(3, 1, 80/119, 1)`. The conic is
`2 L^2 + L + 1 = (191/119)^2`, the wait weights are `199/119`, `30081/14161`, `4091639/1685159`
and `527865041/200533921`, the hold and use losses are `(191/238)^2` and `(279/238)^2`, the ratio
is `(191/279)^2 = 36481/77841` with square root `191/279`, the thresholds are `(235/44) log 2`
and `(44/235) log 2`, and the gap `(53289/10340) log 2` lies between `5 log 2` and `6 log 2`.
The file also records the mixed affine loss, own-reference/Par law and odds, the discriminant
factorisation, the double-root quadratics with their roots, the middle-fold locations and iff,
and uniqueness below the upper threshold (50 theorems under the
`three_one_eighty_one_hundred_nineteenths` prefix).

`ThreeOneNineSliceCounterexamples.lean` (namespace
`SafeAgents.StockChain.OwnFixedPoint.ThreeOneNineSliceConditionalCounterexamples`): a fresh
rational fold-threshold counterexample development on the slice `(3, 1, 9)`. There
`S = 1/262144`, `c = 1/512` and
`q(r) = (512 r^2 + r + 1)/(262144 r^2 + 262144 r + 1)`; the equality fibre for the ratio and both
fold thresholds is `r1 = r2` or `262144 r1 r2 - 512 r1 - 512 r2 - 513 = 0`
(`stockOwnLossRatio_three_one_nine_slice_eq_iff`,
`stockOwnFoldStrengthThreshold_three_one_nine_slice_eq_iff`,
`stockOwnFoldLowerStrengthThreshold_three_one_nine_slice_eq_iff`). The distinct positive discounts
`1/64` and `521/3584` both have ratio `1/3648` and equal upper and lower thresholds
(`stockOwnLossRatio_three_one_nine_slice_equal_partner`); the values at `1/32`, `1/16` and `1/8`
are `7/38624`, `7/39792` and `1/4040`, giving order reversals and refuting injectivity, strict or
non-strict monotonicity and antitonicity
(`not_monotone_stockOwnFoldStrengthThreshold_gammaR_three_one_nine_slice`). The corrected
polynomial-sign strict-comparison iff laws and four conditional discriminant-sign laws complete
the file (50 declarations).

`MiddleCubicGapRatioEighteenthDerivatives.lean` (namespace
`SafeAgents.StockChain.OwnFixedPoint.MiddleCubicGapRatioEighteenthDerivatives`): the explicit
eighteenth derivative `32564156625 N(r)/(131072 (1+r)^19 (r^2+r+1)^17 sqrt(r^2+r+1))` with
primitive degree-thirty-five numerator `N`, its derivative chain and iterated-derivative
theorems. Two Bernstein certificates show `N > 0` on `[0, 17]`, and the shifted expansion shows
`-N' > 0` on `[17, infinity)`. Exact signs at the fresh thresholds `859/50` and `1719/100` give
the unique zero bracket `(859/50, 1719/100)`, alongside the wider bracket `(17, 18)`.
Consequently the seventeenth derivative is strictly increasing on `[0, 17]` and `[0, 859/50]`
and strictly decreasing on `[18, infinity)` and `[1719/100, infinity)`, the sixteenth derivative
is convex or concave on those intervals, and exact values are recorded at `0`
(`555855986780359390125/131072`) and at the fresh Eisenstein ratios `23/120`, `120/23`,
`32/175` and `175/32` (`middleCubicNormalizedGapEighteenthDeriv_pos_of_le_17`,
`middleCubicNormalizedGapEighteenthDeriv_pos_of_le_859_50`,
`middleCubicNormalizedGapEighteenthDeriv_neg_of_ge_18`,
`middleCubicNormalizedGapEighteenthDeriv_neg_of_ge_1719_100`,
`existsUnique_middleCubicNormalizedGapEighteenthDeriv_eq_zero_bracket`,
`middleCubicNormalizedGapSeventeenthDeriv_strictMonoOn_Icc_zero_17`,
`middleCubicNormalizedGapSeventeenthDeriv_strictAntiOn_Ici_18`,
`middleCubicNormalizedGapSixteenthDeriv_convexOn_Icc_zero_17`,
`middleCubicNormalizedGapSixteenthDeriv_concaveOn_Ici_18`,
`middleCubicNormalizedGapEighteenthDeriv_zero`,
`middleCubicNormalizedGapEighteenthDeriv_twentythree_onehundredtwentieths`,
`middleCubicNormalizedGapEighteenthDeriv_onehundredtwenty_twentythirds`,
`middleCubicNormalizedGapEighteenthDeriv_thirtytwo_onehundredseventyfifths`,
`middleCubicNormalizedGapEighteenthDeriv_onehundredseventyfive_thirtyseconds`).

`ParCurvedSixteenthOrderRates.lean` (namespace
`SafeAgents.Constrained.ParCurvedSixteenthOrderRates`): sixteenth-order defect rates along
curved two-action `Par` paths, extending `ParCurvedFifteenthOrderRates`. The quantitative
sexdecic exponential Taylor remainder bound `mul_pow16_exp_div_taylor_error_bound` with constant
`1/335927015424000` and remainder order `|a|^17/t`, its limit form
`tendsto_mul_pow16_exp_div_sixteenth_order` (limit `a^16/20922789888000`), the exact alternating
sigmoid expansion `one_sub_sigmoid_eq_sixteenth_sum_add_remainder` and two-sided bounds
`one_sub_sigmoid_sixteenth_order_bounds`, the normalized curved sigmoid defect limit
`tendsto_curved_sigmoid_defect_sixteenth_order` (gap `t S + R + C / t`, `S > 0`, limit
`C^16/20922789888000`), the lift to every two-action curved strength path
`tendsto_curve_one_sub_law_defect_sixteenth_order`, the path expansion
`one_sub_law_withStrengths_curve_sixteenth_order_expansion`, the high-point specialization
`tendsto_high_law_curved_defect_sixteenth_order` with fresh specialisations at `C = 5/6`, `-7/4`
and `11/9`, the mixed scalar limits at `(6, -2, 5/6)`, `(11, 7, -7/4)` and `(13, -4, 11/9)`, and
the two-sided path bounds `one_sub_law_withStrengths_curve_sixteenth_order_bounds` (15
declarations).

`UniformBoxSeptendecicThetaCertificates.lean` (namespace
`SafeAgents.StockChain.OwnFixedPoint.UniformBoxSeptendecicThetaCertificates`): the fresh uniform
contraction box `B = 2`, `rho = 1/1048576`, `Theta = 17` and tuple `(1, 1, 1/1048576, 17, 2)`.
Exact losses (`stockHoldLoss_septendecicTuple` = `1099512676353/144115188075855872`,
`stockUseLoss_septendecicTuple` = `9437185/1099511627776`), tail losses `1048577/137438953472`
and `1048577/1048576`, pointwise constant (`stockOwnContractionConstant_septendecicTuple` =
`137438035967 beta/(4398050705412 log 2)`, at `beta = 2` equal to
`137438035967/(2199025352706 log 2)`), uniform factor `uniformBoxContractionFactor_septendecicBox`
= `1/(16 log 2)`, sharpness witnesses refuting `901677/10000000`, `90167/1000000`,
`9016/100000` and `9/100`, endpoint ratio `1099504287736/1099512676353` with its window, exact
gap `8388617/(17592202821648 log 2)` and gap ratio `8388617/1099512676353`, the contraction
threshold (`septendecicTuple_contraction_lt_one_iff`, window `(221808/10000, 221809/10000)`),
the halve-rate/shift-Theta laws to the sexdecic and quindecic boxes, the scaled and rate-doubled
laws, the unique fixed point, six-step millionth certificates and the `(1/11)^n` majorant (38
declarations).

`FoldMobiusSixNinetyFirsts.lean` (namespace
`SafeAgents.StockChain.OwnFixedPoint.FoldMobiusSixNinetyFirsts`): fresh fold-Mobius iterates at
`L = 6/91` for the upper fold argument map, importing only `FoldThresholdMobiusAlgebra`.
Discriminant `(71/91)^2`, fixed points `1/13` and `6/7`, multipliers `13/84` and `84/13`. The
closed-form orbits are `6(84^n - 13^n)/(78*84^n - 7*13^n)` from `0` (first values `6/91`,
`582/7735`, `49902/650923`) and `(13*84^n + 342*13^n)/(169*84^n + 399*13^n)` from `5/8`, with
positive denominators, displacement factorisations, range, monotonicity and geometric bounds.

`FortyOneHundredFiftyFirstsBridge.lean` (namespace
`SafeAgents.StockChain.OwnFixedPoint.FortyOneHundredFiftyFirstsBridge`): a fresh rational
wait-weight/plan/fold/Par bridge at `(3, 1, 40/151, 1)`. The conic is
`2 L^2 + L + 1 = (179/151)^2`, the wait weights are `191/151`, `30441/22801`, `4660591/3442951`
and `706309241/519885601`, the hold and use losses are `(179/302)^2 = 32041/91204` and
`(231/302)^2 = 53361/91204`, the ratio is `(179/231)^2 = 32041/53361` with square root `179/231`,
the thresholds are `(205/26) log 2` and `(26/205) log 2`, and the gap `(41349/5330) log 2` lies
between `7 log 2` and `8 log 2`. The file also records the mixed loss, own-reference/Par law,
odds, discriminant factorisation, double-root quadratics, middle-fold locations and uniqueness
below the upper threshold (50 declarations).

`ThreeOneTenSliceCounterexamples.lean` (namespace
`SafeAgents.StockChain.OwnFixedPoint.ThreeOneTenSliceConditionalCounterexamples`): a fresh
rational fold-threshold counterexample development on the slice `(3, 1, 10)`. There
`S = 1/1048576`, `c = 1/1024` and
`q(r) = (1024 r^2 + r + 1)/(1048576 r^2 + 1048576 r + 1)`; the equality fibre for the ratio and
both fold thresholds is `r1 = r2` or
`1048576 r1 r2 - 1024 r1 - 1024 r2 - 1025 = 0`
(`stockOwnLossRatio_three_one_ten_slice_eq_iff`,
`stockOwnFoldStrengthThreshold_three_one_ten_slice_eq_iff`,
`stockOwnFoldLowerStrengthThreshold_three_one_ten_slice_eq_iff`). The distinct positive discounts
`1/32` and `1057/31744` share ratio `65/1081376` and both thresholds; the values at `1/32`,
`1/64` and `1/16` are `65/1081376`, `9/118336` and `3/41264`, giving order reversals and
refuting injectivity, strict or non-strict monotonicity and antitonicity. The corrected
polynomial-sign comparison laws and four conditional discriminant laws complete the file (50
declarations).

`ThreeOneElevenSliceCounterexamples.lean` (namespace
`SafeAgents.StockChain.OwnFixedPoint.ThreeOneElevenSliceConditionalCounterexamples`): a fresh
rational fold-threshold counterexample development on the slice `(3, 1, 11)`. There
`S = 1/4194304`, `c = 1/2048` and
`q(r) = (2048 r^2 + r + 1)/(4194304 r^2 + 4194304 r + 1)`; the equality fibre for the ratio and
both fold thresholds is `r1 = r2` or
`4194304 r1 r2 - 2048 r1 - 2048 r2 - 2049 = 0`
(`stockOwnLossRatio_three_one_eleven_slice_eq_iff` and the two threshold versions). The distinct
positive discounts `1/256` and `2057/14336` share ratio `265/4210944` and both thresholds; the
values at `1/64`, `1/32` and `1/16` are `97/4259904`, `97/4325408` and `145/4456464`, giving
order reversals and refuting injectivity, strict or non-strict monotonicity and antitonicity
(`not_monotone_stockOwnFoldStrengthThreshold_gammaR_three_one_eleven_slice`,
`not_monotone_stockOwnFoldLowerStrengthThreshold_gammaR_three_one_eleven_slice`,
`not_monotone_stockOwnLossRatio_gammaR_three_one_eleven_slice`). The corrected polynomial-sign
comparison laws and four conditional discriminant laws complete the file (53 declarations).

`UniformBoxSeptendecicFreshRhoThetaCertificates.lean` (namespace
`SafeAgents.StockChain.OwnFixedPoint.UniformBoxSeptendecicFreshRhoThetaCertificates`): an
independent septendecic uniform-box development at the fresh parameter `B = 2`, `rho = 1/2097152`,
`Theta = 17` and tuple `(1, 1, 1/2097152, 17, 2)`, distinct from the `rho = 1/1048576` box.
Exact hold and use losses (`4398048608257/576460752303423488` and `35651585/4398046511104`),
pointwise constant `274875940863 beta/(17592194433028 log 2)`, uniform factor
`1/(32 log 2)` identified with half the sexdecic and quindecic uniform factors
(`uniformBoxContractionFactor_septendecicFreshRhoBox_eq_half_sexdecicBox`,
`_half_quindecicBox`), sharpness witnesses refuting `45083/1000000`, `4508/100000` and `9/100`,
endpoint ratio `4398015053808/4398048608257` within `(131070/131071, 131071/131072)`, exact gap
`33554449/(140737555464224 log 2)` and gap ratio `33554449/4398048608257`, the contraction
threshold (`septendecicFreshRhoTuple_contraction_lt_one_iff`, window `(44361/1000, 44362/1000)`),
the scaled and rate-doubled laws, the unique fixed point, six-step millionth certificates and
the `(1/11)^n` majorant (37 declarations).

`MiddleCubicGapRatioNineteenthDerivatives.lean` (namespace
`SafeAgents.StockChain.OwnFixedPoint.MiddleCubicGapRatioNineteenthDerivatives`): the explicit
nineteenth derivative `618718975875 N(r)/(262144 (1+r)^20 (r^2+r+1)^18 sqrt(r^2+r+1))` with
primitive degree-thirty-seven numerator `N`, its derivative chain and iterated-derivative
theorems. Two Bernstein certificates show `N < 0` on `[0, 18]`, and the shifted expansion shows
`N' > 0` on `[18, infinity)`. Exact signs at the fresh thresholds `453/25` and `1813/100` give
the unique zero bracket `(453/25, 1813/100)`, alongside the wider bracket `(18, 19)`.
Consequently the eighteenth derivative is strictly decreasing on `[0, 18]` and `[0, 453/25]`
and strictly increasing on `[1813/100, infinity)` and `[19, infinity)`, the seventeenth
derivative is concave or convex on those intervals, and exact values are recorded at `0`
(`-21073372978203593672625/262144`) and at the fresh Eisenstein ratios `160/87`, `87/160`,
`168/85` and `85/168` (`middleCubicNormalizedGapNineteenthDeriv_neg_of_le_18`,
`middleCubicNormalizedGapNineteenthDeriv_neg_of_le_453_25`,
`middleCubicNormalizedGapNineteenthDeriv_pos_of_ge_1813_100`,
`middleCubicNormalizedGapNineteenthDeriv_pos_of_ge_19`,
`existsUnique_middleCubicNormalizedGapNineteenthDeriv_eq_zero_bracket`,
`middleCubicNormalizedGapEighteenthDeriv_strictAntiOn_Icc_zero_18`,
`middleCubicNormalizedGapEighteenthDeriv_strictMonoOn_Ici_1813_100`,
`middleCubicNormalizedGapSeventeenthDeriv_concaveOn_Icc_zero_18`,
`middleCubicNormalizedGapSeventeenthDeriv_convexOn_Ici_1813_100`,
`middleCubicNormalizedGapNineteenthDeriv_zero`,
`middleCubicNormalizedGapNineteenthDeriv_onehundredsixty_eightysevenths`,
`middleCubicNormalizedGapNineteenthDeriv_eightyseven_onehundredsixtieths`,
`middleCubicNormalizedGapNineteenthDeriv_onehundredsixtyeight_eightyfifths`,
`middleCubicNormalizedGapNineteenthDeriv_eightyfive_onehundredsixtyeighths`). A parallel
member file for order 19 failed to compile and was left out.

`ParCurvedSeventeenthOrderRates.lean` (namespace
`SafeAgents.Constrained.ParCurvedSeventeenthOrderRates`): seventeenth-order curved Par defect
rates extending `ParCurvedSixteenthOrderRates`. The quantitative Taylor remainder bound
`mul_pow17_exp_div_taylor_error_bound` with constant `19/115242726703104000` and remainder order
`|a|^18/t`, its limit form `tendsto_mul_pow17_exp_div_seventeenth_order` (limit
`a^17/355687428096000`), the exact alternating sigmoid expansion
`one_sub_sigmoid_eq_seventeenth_sum_add_remainder` and two-sided bounds
`one_sub_sigmoid_seventeenth_order_bounds`, the normalized curved sigmoid defect limit
`tendsto_curved_sigmoid_defect_seventeenth_order` (gap `t S + R + C / t`, `S > 0`, limit
`-C^17/355687428096000`), the lift to every two-action curved strength path
`tendsto_curve_one_sub_law_defect_seventeenth_order`, the path expansion
`one_sub_law_withStrengths_curve_seventeenth_order_expansion`, the high-point specialization
`tendsto_high_law_curved_defect_seventeenth_order` with fresh specialisations at `C = 3/5`,
`-7/3` and `9/8`, the mixed scalar limits at `(7, 5, 3/5)`, `(12, -9, -7/3)` and `(15, 3, 9/8)`,
and the two-sided path bounds `one_sub_law_withStrengths_curve_seventeenth_order_bounds` (16
declarations; a parallel file in the same namespace was left out).

`UniformBoxOctodecicThetaCertificates.lean` (namespace
`SafeAgents.StockChain.OwnFixedPoint.UniformBoxOctodecicThetaCertificates`): the fresh uniform
contraction box `B = 2`, `rho = 1/2097152`, `Theta = 18` and tuple `(1, 1, 1/2097152, 18, 2)`.
Exact losses (`stockHoldLoss_octodecicTuple` = `4398048608257/1152921504606846976`,
`stockUseLoss_octodecicTuple` = `18874369/4398046511104`), tail losses `2097153/549755813888`
and `2097153/2097152`, pointwise constant (`stockOwnContractionConstant_octodecicTuple` =
`7530876423 beta/(240988964836 log 2)`, at `beta = 2` equal to
`7530876423/(120494482418 log 2)`), uniform factor `uniformBoxContractionFactor_octodecicBox` =
`1/(16 log 2)`, sharpness witnesses refuting `901680/10000000`, `90168/1000000`, `9016/100000`
and `9/100`, endpoint ratio `60247011384/60247241209` within `(6024701/6024724, 3012351/3012362)`,
exact gap `229825/(963955859344 log 2)` and gap ratio `229825/60247241209`, the contraction
threshold (`octodecicTuple_contraction_lt_one_iff`, window `(221807/10000, 221808/10000)`), the
halve-rate/shift-Theta laws to the septendecic boxes, the scaled and rate-doubled laws, the
unique fixed point, six-step millionth certificates and the `(1/11)^n` majorant (39
declarations).

`FoldMobiusFourteenNinetyNinths.lean` (namespace
`SafeAgents.StockChain.OwnFixedPoint.FoldMobiusFourteenNinetyNinths`): fresh fold-Mobius iterates
at `L = 14/99` for the upper fold argument map, importing only `FoldThresholdMobiusAlgebra`.
Discriminant `(41/99)^2`, fixed points `2/9` (attracting) and `7/11` (repelling). The
closed-form orbits are `14(77^n - 36^n)/(63*77^n - 22*36^n)` from `0` (first values `14/99`,
`1582/8415`, `139958/676467`) and `(4*77^n + 119*36^n)/(18*77^n + 187*36^n)` from `3/5`, with
positive denominators, displacement factorisations, shortfall bound
`2/9 - x_n <= (2/9)(36/77)^n`, range and monotonicity (31 declarations).

`FoldMobiusThirteenTwoHundredTenths.lean` (namespace
`SafeAgents.StockChain.OwnFixedPoint.FoldMobiusThirteenTwoHundredTenths`): fresh fold-Mobius
iterates at `L = 13/210`, importing only `FoldThresholdMobiusAlgebra`. Discriminant
`(167/210)^2`, fixed points `1/14` and `13/15`, multipliers `28/195` and `195/28`. The
closed-form orbits are `13(195^n - 28^n)/(182*195^n - 15*28^n)` from `0` (first values `13/210`,
`2899/41370`) and `(11*195^n + 156*28^n)/(154*195^n + 180*28^n)` from `1/2`, with positive
denominators, displacement factorisations, range and monotonicity (31 declarations).

`TwentyFourSeventeenthsBridge.lean` (namespace
`SafeAgents.StockChain.OwnFixedPoint.TwentyFourSeventeenthsBridge`): a fresh rational
wait-weight/plan/fold/Par bridge at `(3, 1, 24/17, 1)`, an unused rational `L > 1`. The conic is
`2 L^2 + L + 1 = (43/17)^2`, the wait weights are `41/17`, `1273/289`, `35465/4913` and
`934681/83521`, the hold and use losses are `(43/34)^2 = 1849/1156` and `(65/34)^2 = 4225/1156`,
the ratio is `(43/65)^2 = 1849/4225`, the thresholds are `(54/11) log 2` and `(11/54) log 2`,
and the gap `(2795/594) log 2` lies between `4 log 2` and `5 log 2`. The discriminant
factorisation, double-root quadratics, middle-fold locations and uniqueness below the upper
threshold are recorded (50 declarations).

`ThreeOneTwelveSliceCounterexamples.lean` (namespace
`SafeAgents.StockChain.OwnFixedPoint.ThreeOneTwelveSliceConditionalCounterexamples`): a fresh
rational fold-threshold counterexample development on the slice `(3, 1, 12)`. There
`S = 1/16777216`, `c = 1/4096` and
`q(r) = (4096 r^2 + r + 1)/(16777216 r^2 + 16777216 r + 1)`; the equality fibre for the ratio and
both fold thresholds is `r1 = r2` or
`16777216 r1 r2 - 4096 r1 - 4096 r2 - 4097 = 0`
(`stockOwnLossRatio_three_one_twelve_slice_eq_iff` and the two threshold versions). The distinct
positive discounts `1/512` and `4105/28672` share ratio `521/16810496` and both thresholds; the
values at `1/512`, `1/128`, `1/64` and `1/32` are `521/16810496`, `23/2415488`, `43/5679808`
and `23/2471648`, giving order reversals and refuting injectivity, strict or non-strict
monotonicity and antitonicity. The corrected polynomial-sign comparison laws and four
conditional discriminant laws complete the file (55 declarations).

**What is not done.** The own-reference equation is explicit (`stockOwnFixedPoint`); its
solution is in closed form only when `γr = 0`; for `γr > 0` its solutions are located and ordered
but no closed form is known. The small-strength
thresholds are sufficient, not known to be sharp; the improved `improvedLossRatio` constant of
`StockOwnImprovedThreshold.lean` strictly improves the uniform `γr` bound when `S < c`, and
`StockOwnExactThreshold.lean` gives the exact optimal uniform ratio in that regime. The
general-strength projections are proved in `StockOwnGeneralBetaProjection.lean` (in `γr`),
`StockOwnBetaGeneralProjection.lean` (in `β`) and `StockOwnEtaGeneralProjection.lean` (in `η`);
every parameter slice (`γr`, `β`, `η`, `γh`, `ζ`) now has a general-strength projection onto the whole compact parameter interval. the total number of own-reference fixed points at general strength is at most three
(`StockOwnTotalCardinality.lean`), and the bound is sharp. For the
constrained family `Par` the own-reference graph can be disconnected (the `jumpPar` example), and
general own-reference branches beyond the explicit `highPoint`/`lowPoint` cases are not
classified. For the steerability own reference the homotopy is complete for one overseer and for
the affine aggregations; only existence is known for the max-of-two-affines aggregation ("one
is enough"). The policy for general `K` on the stock is not computed.

