# The candidate metric on a hierarchy of models, in Lean

Written 24 December 2026, extended 25 December 2026 (wave 12, rounds 1 and 2). Source: the public
note "A candidate power metric for a hierarchy of models" (21 December 2026), called "the note"
below. This file says how the files `Power/Compound*.lean` in `SafeAgents/` and `Trial/` render the
note's objects, what is proved about them, and what is not yet defined. Nothing here is adopted
(ruling 109): the metric is a candidate, and the note's axioms stand beside it as predicates. Tags:
**[Lean]** proved in Lean with the standard axioms, **[by hand]**, **[open]**.

## 1. The count (`Compound.lean`)

* **A model, as far as the metric reads it**: `WayModel K D H A Ar X`. The terminal states; the
  weights `Ψ` (`stateW`) and `Ψ_h` (`actW`; not acting is `none`, with the weight 1); the waypoints
  `(a, x′)` of each human (`ways`); the law of the duration of a move that ends at the waypoint
  aimed at (`aimLaw`); the menu of the robot (`robotMenu`); the law of duration and landing under
  `π⁰_H` (`moveLaw`, and `moveLawOf` given the robot's action); a rank. `WayModel.Absent M h`: the
  player `h` does not appear in `M` (no action, all landings, and the aim changes nothing).
* **`Ψ_h(y) = Ψ_h(a) Ψ(x′)`**: `WayModel.wayW`. **`q_h(y ∣ x)`**: `WayModel.aimQ disc`, the
  expectation of the discount `disc` of the duration under `aimLaw`.
* **The term of a waypoint**: `WayModel.wayTerm term p₀ disc`, with `term` a parameter:
  `termReal ζ w q = w^(1−ζ) q^ζ` over ℝ, `goalContribution n w q = w (q/w)^n` over a field
  (`SafeAgents/Power/TrajCount.lean`). `Hierarchy.count` is the metric of the note only for a term
  with `term (w r) (q r) = r term(w, q)` (`TermSplits`); both terms have this property [Lean].
* **`V_h` on one model**: `WayModel.count`, the core's `linSolve` with the constant `V̄_h` at the
  terminal states and 1 elsewhere.
* **The hierarchy**: `Hierarchy K D H A Ar ι St`. A model per node; `root`, `parent`, `depth`;
  `enter i x` names the child that refines the stretch starting at `x`, with its entry law;
  `exit c e` is the exit law; `humans` is `ω_h`; a rank on the situations. A situation (`Sit`) is
  the list of the states on the chain, finest first.
* **Hand-overs**: `Hierarchy.hand` (one step), `Hierarchy.settle` (the law `R(s′ ∣ s, x′)`),
  `Hierarchy.atEdge` (the edge).
* **`V_h` on situations**: `Hierarchy.count`. A situation that is not settled has the constant 0
  and the hand-over as its kernel; the edge has `V̄_h`; every other settled situation has 1 and the
  moves of the finest model.

**Scope, and readings that depart from the letter of the note or add to it.**

1. *Acyclic models only.* A rank that every hand-over and every move lowers is a hypothesis
   (`HandLaw`, `WayLaw`, `RankLaw`). The note sums over itineraries of any length, so states may
   recur there. Then the sum is the solution of the linear system only if it is finite: one state
   with two loops of capability 9/10 and `ζ = 2` has an infinite sum, while the system has the
   solution −50/31. (In Lean for a family of models with two exits that both lead back:
   `Loops.isValue_iff`, `Loops.sums_unbounded`, `Trial/Levels/FamilyCountLoops.lean`.)
2. *Laws with finite support.* An exponential duration is no model here; with durations of any law
   (`RandTime`) it is one, `notes/weighted-metric.md`, Section 2. Nothing normalises a law;
   that entry and exit laws are probabilities is part of `Hierarchy.Sound`.
3. *What a waypoint of the compound model is.* The note's equation sums over the landing `x′` of
   the finest model and the settled situation `s′`, its text says `(a, s′)`. Both readings are
   defined and none is chosen: `Hierarchy.count` with the waypoints `(a, x′, s′)` (`count_split`),
   and `Hierarchy.mergedCount` with `(a, s′)`, where the volumes and the probabilities of the
   landings that lead to `s′` add up (`CompoundMerge.lean`). For `ζ ≥ 1` the second is at most the
   first (`mergedCount_le_count`), and they agree if no two landings of a move with one action can
   lead to the same `s′` (`mergedCount_eq_count`). Example (`TwoTab.both_counts`): under `a` the
   exits `e₁` (9/10) and `e₂` (1/10), both to `T`, all weights 1, `ζ = 2`: 91/50 against 3/2.
4. *The starts of stretches.* `IsSit` asks that the coarse state starts the stretch that the next
   model refines; the note says that it lies in it. This matters only for a situation that is
   observed in the middle of a coarse move.
5. *Hand-overs are steps of the linear system*, so the count is defined at every situation; the
   note's equation with `R` is then a theorem (`count_handover`).
6. *One type of actions and one set of player labels for all models*; the edge data are a function
   of the situation, read at the edge only.

## 2. The metric in bits (`CompoundMetric.lean`)

`MetricPar` holds the numbers `ζ, ξ, η, β, p₀, ω_H, ω_r`. Each quantity has the prefactor that
fixes its scale, and a form without logarithms on the level of counts.

| Note | Lean | Form without logarithms [Lean] |
|---|---|---|
| `V_h` | `Hierarchy.metricV` | itself |
| `I_h = (1/ζ) log₂ V_h` | `metricI` (`levelI`) | `2^(ζ I_h) = V_h` |
| `P = −(1/ξ) log₂ ∑ ω_h 2^(−ξ I_h)` | `metricP` (`levelP`) | `2^(−ξ P) = ∑ ω_h V_h^(−ξ/ζ)` (`metricP_eq`) |
| `V_L` | `metricVL` (`lowCount`) | the linear system with `lowConst` (`metricVL_eq`) |
| `L = −(1/η) log₂ V_L` | `metricL` (`levelL`) | `2^(−η L) = V_L` |
| `Q_r` | `metricQ` (`afterLow`) | `2^(−η Q_r) = E[∑ R V_L ∣ a]` |
| `π_r ∝ 2^(β Q_r)` | `metricPi` (`softRule`) | `π_r ∝ E[∑ R V_L ∣ a]^(−β/η)` (`metricPi_eq`) |

* **Two forms of `Q_r`,** side by side (ruling 118). That of the note reads only what comes after
  the choice (`afterLow`, `metricQ`): the rule at `s` depends on `V_L` of later situations, not on
  `P(s)`, and is computed backwards. It counts how long an action takes if the robot chooses at the
  end of the wait and that time passes in the state after the choice. In a coarse model whose moves
  have durations that depend on the robot's action, the running action must be a state of its own;
  otherwise two actions with the same landings are alike, also when one takes ten times as long
  (`afterLow_congr`). The other form counts the move (`actLow`, `metricQMove`, `metricPiMove`);
  `V_L` is the mean of this one over the robot's rule (`lowCount_mix`), not of the first. Here
  `P(s)` depends on the rule at `s`, so the rule is an equation, which can have several solutions in
  an acyclic model (the example of ruling 118, on paper). If all moves have one duration, both order
  the actions alike (`actLow_of_duration`).
* **Scale.** If `P` has the constant value `c`, also beyond the edge (`V̄_L = 2^(−η c)/ω_r`), then
  `L` is `c` minus `(1/η) log₂(1/ω_r)` (`metricL_const`). With `ω_h ≥ 1` the total `P` is at most
  every `I_h` (`levelP_le`), and it is at least their minimum minus `(1/ξ) log₂ ∑ ω_h`
  (`le_levelP`).

## 3. The axioms for a hierarchy, and the verdicts

The predicates of (H1) to (H3) are about any count on hierarchies (`HierCount`), in
`CompoundAxioms.lean`; (H4) is about one decision (`CompoundSame.lean`), (GR) about the candidate
count only (`CompoundGeneric.lean`). That a model is added is a relation between two hierarchies
(`AddsModel`, ruling 107).

| Axiom | Predicate | Verdict for the candidate count |
|---|---|---|
| (H1) no gain from consistent detail, as worded | `AxiomH1` | **false** (`not_axiomH1_real`: every `ζ`, every `p₀ > 0`): coarse `x → T`, fine `z → m → e`, all volumes and capabilities 1; the count is 2 before and 3 after |
| (H1) for stretches of one fine move | `AxiomH1Step` | true, every `ζ` (`axiomH1Step_compoundCount`) |
| (H2) locality, inside and outside the stretch | `AxiomH2In`, `AxiomH2Out` | true for every term (`axiomH2In_compoundCount`, `axiomH2Out_compoundCount`) |
| (H3) monotone refinement | `AxiomH3` | true for `ζ ≥ 1` (`axiomH3_compoundCount`) |
| (H4) one hierarchy for all actions | `SameHierarchy` | a condition on the decision; `metricQ` and `metricPi` meet it by construction; without it two actions with the same consequence can get the values 2 and 3 (`evalOn_differ`) |
| (GR) generic refinement | `AxiomGR` | for `ζ ≠ 1` and one human with one action: true exactly for the yardstick `p₁ = p₀ C^(1/(ζ−1))`, `C > 0` the factor of the random split (`grFactor`; `axiomGR_iff`), so with one yardstick only for `C = 1` (`axiomGR_same_iff`) |

* **Why (H1) fails.** The count after a refinement is the count of the goals that end inside the
  new model plus the contribution of the itineraries through it (`count_eq_within_add`), and under
  consistency and proportionality the second part is exactly what the coarse move contributed
  (`passage_of_proportional`). The goals that end at an intermediate state are new. If only goals
  that end at events of the coarsest model count (`rootCount`, `CompoundEvents.lean`), (H1) holds as
  worded, for every `ζ` (`axiomH1_rootCount`), and (H3) for `ζ ≥ 1` (`axiomH3_rootCount`). A fine
  model then says only how well coarse events can be reached; what a person can do during a coarse
  move does not count.
* **What "consistent" has to say.** (H3) needs only that the volumes of the parts add up to at most
  the volume of the whole, and their capabilities to at least its capability (`SubConsistent`). The
  note asks for equality of the capabilities; that excludes the case in which the human can steer
  between the parts, where the capabilities add up to more.
* **(H3) is about the count, not about long-term power.** A consistent refinement can raise the
  level L and can lower it, also if the coarse and the fine model have the same durations and the
  same default landings (`CompoundExamples.lean`). One coarse move of two units of time, one person:
  * an event in the middle of the move, one landing: L rises, for all parameters
    (`TwoTab.chain_level`);
  * two landings, one of them worth much, and the choice is made in the first half of the move: L
    falls, for all parameters, if that landing is worth enough (`TwoTab.fork_level`). The coarse
    model says for the whole move that the person can have the good landing; the fine model
    shows that this is lost after half of the time if nobody aims at it.
* **(GR) with the refined model as an object** (`RefineRandom*.lean`). Nature splits every landing
  into `n` micro-landings of equal volume, between which nobody can steer, and draws the shares of
  the probability.
  * *Mean count.* If the draws at different states are independent, the mean of the refined counts
    is the count with the expected terms (`WayModel.integral_count_micro`), so the count with the
    yardstick `p₀ C^(1/(ζ−1))`; in a hierarchy the draws have to be new in every situation
    (`integral_splitCount_unit`). With one draw shared by all landings no yardstick gives the mean
    count, unless the factor is constant (`shared_draw`).
  * *Limit of many micro-landings.* Let the shares be independent positive numbers `X` of one law,
    divided by their sum. **For almost every draw** the refined count tends to the coarse count with
    the yardstick `p₀ C^(1/(ζ−1))`, where `C = E X^ζ / (E X)^ζ` (`Hierarchy.tendsto_count_micro`).
    This needs no independence between landings. For the symmetric Dirichlet law
    `C = Γ(α+ζ)/(α^ζ Γ(α))` (`splitFactor_gamma`), for `ζ = 2` this is `1 + 1/α`. For `ζ > 1` it is
    more than 1 unless nature splits evenly (`splitFactor_eq_one_iff`).
  * *Limit for the whole metric* (`RefineRandomMetric.lean`, batch 117). With the same change of the
    yardstick (`MetricPar.forSplit`) the same holds for the powers `P` and `L`, for the values `Q`
    of the robot's actions and for the probabilities of its rule (`tendsto_metricP_micro`,
    `tendsto_metricVL_micro`, `tendsto_metricL_micro`, `tendsto_metricQ_micro`,
    `tendsto_metricPi_micro`). The reason: the micro-landings of a state all have the same count
    (`count_micro_label`), and the higher levels are continuous in finitely many counts.

  So the metric of a coarse model is, with a yardstick fitted to the assumed law, an approximation
  of the metric of almost all fine refinements of this kind, and not only a lower bound; a robot
  that uses the coarse model does nearly what it would do with almost any of the fine ones. The law
  has to be assumed, and the refinement is of one kind only: it adds places between which nobody can
  steer.
* **Detail in time: events that a model does not record** (`RefineTime*.lean`, `StayLength.lean`,
  `EventSpread*.lean`, batches 117 and 118). A finer model can record events during a stay, whose
  moments nobody can steer. Here no other yardstick helps.
  * *What records change.* The count of the refined hierarchy is the coarse one with
    `1 + ∑ₖ e^(−ζ ω_H tₖ)` in place of the 1 of the stay, for events at the times `tₖ` after its
    beginning (`Hierarchy.ticks`, `Hierarchy.count_ticks`): each recorded event is one more goal.
  * *What a stay may add.* Let a stay of the length `d` add `u(d) ≥ 0` in place of 1, and let
    `ρ = ζ ω_H`. What a recorded event adds depends on nothing but its moment exactly if
    `u(d) = α + λ ∫₀^d e^(−ρt) dt` (`stay_event_iff`), and recorded events change nothing exactly if
    also `α = 0` (`stay_cut_iff`). The note has `α = 1`, `λ = 0`; `α = 0` is a count of time
    (`stayCount_ticks_time`).
  * *What `λ` means.* If events come at the rate `λ` during the stays and are independent of what
    people do, the mean of the refined count is the coarse count with `1 + λ ∫₀^ℓ e^(−ρt) dt` for a
    stay of the length `ℓ` (`ComesAtRate`, `Hierarchy.integral_count_ticks`; a Poisson process is a
    case, `comesAtRate_of_indep`). So one number carries what is assumed about missing events, as
    `p₀` carries what is assumed about missing places. The note's count assumes that none is
    missing.
  * *Dense records.* If more and more events are recorded, the count divided by the rate tends to
    the count of time, for almost every draw (`Hierarchy.tendsto_count_ticks`).
  * *It can matter for a decision* (`RefineTimeExample.lean`). A museum closes in an hour and a
    half; one can choose between two rooms now, or between three in an hour. The coarse count
    prefers to wait, for every `ζ` and every `p₀` (`Museum.coarse_order`, 7 against 5). With `λ`
    events an hour it is `7 + 5λ/2` against `5 + 3λ`, so the order changes at `λ = 4`
    (`Museum.rate_order`), and dense records prefer the two rooms now (`Museum.dense_order`).
  * *Long-term power has to follow the power through a stay.* The note gives a whole stay the power
    at its beginning. If events are recorded, the power changes at each of them: after the `k`-th
    one `e^(ρtₖ) (V − ∑_{j<k} e^(−ρtⱼ))` lies ahead, for the count `V` at the beginning
    (`count_ticks_label`), and `V_L` adds up the lack of power part by part (`metricVL_ticks`).
  * *The limit for the whole metric* (batch 118). For ever denser records, whose events are evenly
    spread in the limit (`DenseRecords`), the powers `P` and `L` grow like `(1/ζ) log₂ λ` with the
    rate `λ` of the records, the same for all situations. Less this term they tend to the powers of
    a metric in continuous time (`tendsto_metricP_dense`, `tendsto_metricL_dense`), and the soft
    rule tends to the soft rule of that metric (`tendsto_metricPi_dense`). In it the count of time
    replaces the count, and a stay of the length `ℓ` adds `∫₀^ℓ e^(−ω_r τ) 2^(−η P(τ)) dτ` to `V_L`,
    where `P(τ)` is the power of the counts `e^(ρτ) (V − ∫₀^τ e^(−ρt) dt)` that lie ahead at the
    time `τ`. The only condition is that something lies beyond every stay for everybody
    (`timeCount_pos`). Independent events at random times give such records for almost every draw
    (`denseRecords_random`).
  * *Does it matter?* (`RefineTimeHeld.lean`.) Let a stay add `α + λ ∫₀^ℓ e^(−ρt) dt`. Following the
    power in place of holding it lowers `L` by at most `(1/ζ) log₂ (1/(1 − δ))` bits, if the
    unrecorded events of a stay are at most the share `δ` of what lies ahead, and raises it by at
    most `ω_H ℓ'/ln 2` bits, if no stay is longer than `ℓ'` (`rateL_bounds`). With the note's own
    count (`α = 1`, `λ = 0`) it can only raise `L` (`metricL_bounds`). So for models whose stays are
    short, beside what lies ahead and beside the time scale of the persons' discount, one can hold
    the power. Without a discount of the persons and with `λ > 0` holding it always gives too much
    long-term power (`heldVL_lt`).
  * *Is the mean count enough?* (Batch 123; `LackMean.lean`, `RefineTimeMean.lean`,
    `RefineTimeSpread.lean`.) `rateVL` reads the lack of power of the *mean* counts at every moment.
    The events come at random, and the lack of power is convex in the counts. So the mean of the
    lack is greater (`lowWeight_le_mean`), and the formula gives too much long-term power, never too
    little. How much?
    * Whoever records more events never finds less long-term power, for every record
      (`metricL_le_ticks`). So the mean over all records lies between the coarse model and the
      formula (`levelL_mean_mem`; the mean is taken where the metric takes means, before the
      logarithm).
    * *Few events are missing.* The two ends are at most `(1/ζ) log₂ (1/(1 − δ)) + ω_H ℓ'/ln 2` bits
      from each other, if the coarse count is everywhere at least the share `1 − δ` of the mean
      count and no stay is longer than `ℓ'` (`rateL_le_metricL`).
    * *Many events are missing.* Let every stay have a given number of events, at times that are
      independent in pairs. Let them be at most the share `δ` of what lies ahead, and let every stay
      last at least `ℓ₀`. Then the formula is at most
      `(θ + 1) (1 − δ)^(−(θ+3)) / (ζ λ ℓ₀ ln 2) + 2 ω_H ℓ'/ln 2` bits above the mean, with
      `θ = max(ξ, η)/ζ` (`rateL_le_mean_rate`; `comesAtRate_of_split` gives such times). The first
      part falls like `1/λ`: for `ζ = ξ = η = 1`, `δ = 0.1` and 1000 events in the shortest stay it
      is 0.004 bits. Without a discount of the persons there is no second part.
    * *The number of events is random too, as in a Poisson process* (batch 124; `LackHarmonic.lean`,
      `PoissonEvents.lean`, `RefineTimePoisson.lean`). Let `ξ ≤ ζ` and `η ≤ ζ`. Then the mean lack
      of power is at most the lack of power of the *harmonic* means of the counts
      (`mean_lowWeight_le_harmonic`). So it is enough to know how often few events are still to
      come: for their number `B` at any time of a stay the mean of `1/(1 + B)` is at most one over
      the mean of `B`. This holds for the Poisson process and for a given number of independent
      times (`comesRegularly_poisson`, `comesRegularly_fixed`), and nothing is asked of different
      stays together. The first part of the bound is then
      `(1/ζ) log₂ (1 + (1 + δ)/((1 − δ) λ ℓ₀))` bits, with the share `δ` from above
      (`rateL_le_mean_share`): 0.002 bits in the example. Whatever the share is, it is at most
      `(1/ζ) log₂ (3 + 1/(λ ℓ₀))` bits (`rateL_le_mean_always`).

  So the formula for a coarse model that allows for missing events has one more parameter, the rate
  `λ`, which replaces the 1 of a stay by `1 + λ ∫₀^ℓ e^(−ρt) dt`, and reads the power at every
  moment of a stay (`rateVL`). For `λ = 0` and with the power held it is the note's formula. For
  large `λ` it comes near to the metric in continuous time, which needs no `λ` (batch 125;
  `RefineTimeManyEvents.lean`). Let the counts at the edge be measured in units of `λ`, too. Less
  the summand `(1/ζ) log₂ λ`, which is the same in all situations, the formula is never below the
  metric in continuous time, and above it by at most `(1/ζ) log₂ (1 + 1/((1 − δ) λ d₀))` bits
  (`rateL_mem_time`). Here `d₀ = ∫₀^ℓ₀ e^(−ρt) dt` for the shortest stay `ℓ₀`, and in continuous
  time every stay has at most the share `δ` of what lies ahead.

## 4. Other theorems [Lean]

* `CompoundRec.lean`: the count is the unique solution of its system; `count_hand`, `count_edge`,
  `count_move`, `count_settle`, `count_handover` (the note's equation).
* `CompoundGoals.lean`: on one model the count is the sum over the goals,
  `V_h(x) = ∑_g μ(g)^(1−ζ) C^g_h(x)^ζ`, a goal that ends at a terminal state counting with `V̄_h`
  there (`count_eq_sum_goals`).
* `CompoundCut.lean`: the cut theorem `count_leaf` (a leaf model is evaluated alone, with its exit
  values as continuation counts), `count_enter`, `count_exit`.
* `CompoundSplit.lean`: `handoverNeutral_iff`: for `ζ > 1` a hand-over is neutral exactly if the
  volume of the waypoint is split in proportion to the probabilities of the hand-over.
* `CompoundSplitAct.lean`: the same from the axiom on splitting an action (`AxiomG6ActSplit`): at
  `θ = 1` the axiom is the neutrality of the proportional split into two
  (`actSplit_one_iff_neutral`), for `ζ > 1` and every weight `≥ 0` that meets it and is not 0 at
  volume 1 this split is the only neutral one (`weightNeutral_iff`), and for another `θ` it is not
  neutral (`actSplit_neutral_iff_theta`).
* `CompoundSingle.lean`: a hierarchy of one model has the count of that model; for the reading
  `RoundModel.wayModel` of a Round model this is the weighted count N2-w
  (`RoundModel.single_count_eq_n2Weight`).
* `OneModel.lean` (batch 125, trial): conversely, **every hierarchy is one model** (`asOne`). Its
  states are pairs: the situation in which the last move landed, and the settled one after the
  hand-overs. The first one is needed because the volume of a waypoint `(a, x′, s′)` reads the state
  `x′` in which the finest model landed. The one model has the weight `Ψ_h(a) Ψ(x′) R(s′ | x′)` and
  the discounted chance `q_h(y | x) R(s′ | x′)` for this waypoint (`asOne_wayW`, `asOne_aimQ`). At
  every settled situation it has the same counts, `P`, `V_L`, `L`, values of the robot's actions and
  soft rule, in both forms (`asOne_metric`). So each theorem on the metric of single models holds
  for hierarchies, too. In particular the count of a hierarchy is a sum over its goals,
  `V_h(s) = ∑_g μ(g)^(1−ζ) C(g)^ζ` (`metricV_eq_sum_goals`). A goal is a finite sequence of such
  waypoints, and `μ(g)` and `C(g)` are the products of their volumes and of their discounted
  chances.
* `WideModel.lean`, `WideGridLimit.lean`, `WideGridLow.lean` (batch 126, trial): **a grid on a
  continuum of states is an approximation**, and not a lower bound: on ever finer grids the whole
  metric tends to one with integrals over the next state (`weighted-metric.md`, Section 7.5). This
  is the case of Section 3 in which the parts of a small cell have nearly the same share of the
  chance per volume, because the densities are continuous. `WideLoop.lean`, `WideOwnRule.lean`
  (batch 127, trial): on the continuum exactly one behaviour of the robot follows the soft rule of
  its own metric, and it is the limit of those on ever finer grids. Since batch 129 the place at a
  coarse level can stay the same while a finer model runs, so the continuum can be at any level;
  `WideVisit.lean` is an example with a drive and a walk. `WideFix.lean`: given the metric of finite
  models, no other metric on a continuum is the limit of those on ever finer grids.
* `CompoundLow.lean`, `CompoundAct.lean`: the equations of `V_L` and of the values of actions.
* `CompoundSound.lean`: with sound data and continuation counts at least 1 every count is at least 1
  (`one_le_count`).
* `CompoundRank.lean`: a rank of the situations from numbers of the levels of the models (batch
  116): `Hierarchy.LevelNumbers.lawful` gives `Lawful` and `FlowLaw` for a hierarchy in which every
  event of a model lowers the number of its state.

**What a model knows about the place where it was entered** (batch 120; `Trial/Rules/`).

* *Nothing, in the hierarchies above* (`ClosedSits.lean`, `FinestState.lean`). In a tree of models
  hand-overs and moves lead from proper situations to proper ones (`closed_isSit`). An exit draws
  the state of the model above anew, by a law that reads the exit only. So in proper situations the
  power of each person, long-term power and the soft rule depend only on the state of the finest
  model (`finest_state`). One count per person, one long-term count and one choice of the robot are
  enough for each state of each model: the work to compute the metric grows with the sum of the
  sizes of the models, not with their product.
* *The soft rule is its own forecast.* The note computes the metric from laws under the robot's rule
  `π_r`. The rule depends on the situation, the laws of a model on its state only. By the last point
  this is no obstacle. There is exactly one forecast of what the robot does in each state of each
  model such that the soft rule that one reads off the metric is the forecast, wherever the robot
  chooses in a proper situation (`own_forecast_iff`), and the metric is then that for a robot that
  follows the soft rule (`own_forecast`).
* *If the place is to matter* (`ChainHier.lean`, `ChainHierExample.lean`). The same detailed model
  is often of use in many places. A ride in a lift can be part of a visit or of a day at work, and
  what comes next depends on which of them it is. With one model of the ride the hierarchies above
  cannot say this (`exit_forgets`, `ride_not_open`). In a `ChainHier` every law may read the chain
  above a model: waypoints, volumes, menus, moves and hand-overs, and also to which model an exit
  leads, so one detailed model can serve several coarse ones. The metric obeys the same formulas,
  with these laws (`V_hand`, `V_move`, `VL_hand`, `VL_move`, `Q_eq`), and exactly one behaviour fits
  the soft rule (`ChainHier.consistent_exactly_one`). It is the metric of an ordinary hierarchy that
  has a copy of each model for each chain above it (`copies`). So the results on ordinary
  hierarchies hold here, too. If no law reads the chain, all this is the metric and the rule from
  above (`V_ofOpen`, `VL_ofOpen`, `consistent_ofOpen`).

* **An example with three levels**, two persons and two robots: `example-ramp.md` (batch 116).

## 5. Not yet defined or proved

* Long-term power for events that come as in a Poisson process, if `ξ > ζ` or `η > ζ`: the formula
  with the mean count is above the mean (`levelL_mean_mem`), but for these exponents a bound that
  falls with the rate is proved for given numbers of events only.

## 6. Where another definition is possible

Nothing here waits for a decision (ruling 123): another version can be put beside each of these.
The readings 1 to 6 of Section 1, the reading `RoundModel.wayModel`, and:

1. waypoints `(a, x′, s′)` or `(a, s′)`;
2. `Q_r` with or without the duration of the move: both stay (ruling 118);
3. (H1): drop it, restrict it to stretches of one move, or count goals at coarse events only
   (`rootCount`);
4. "consistent" with equality of the capabilities or with "at most the sum";
5. (GR) as an axiom or as a rule for the yardstick of a coarse model;
6. the discount as a parameter with the durations in the model (as here), or discounted
   probabilities in the model;
7. `ways` as a list of waypoints (as here, so a waypoint of probability 0 is a goal for `ζ = 0`) or
   as the support of a law.
