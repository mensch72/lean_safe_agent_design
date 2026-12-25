# Phase B: the embedding theorem of the paper's setting

Task 3.1 of the plan, a criterion of Checkpoint 3.  State of 25 December 2026 (wave 12, round 4).
Everything listed under "proved" compiles with the standard axioms only; what is by hand is marked
`[by hand]`, what is not done `[open]`.  Definitions in `Trial/` wait for review.

## 1. What is compared

**The paper's side** is a model of the Round domain, `RoundModel`: a stochastic game form with the
paper's data (menus of the robot and of every human, a transition kernel, terminal states), a rank
that every transition lowers, and the data that the metrics read (goals, believed behaviour under
each goal and without one).  The paper's objects read it directly: the trajectory law is
`RoundForm.restLaw`, the step law `RoundForm.stepLaw`.

**The general side** is the image `RoundModel.toWorld`, `RoundModel.toHumanModel`.  One round is one
event: the robot's move, one sub-move per human (each without the others' sub-moves in its
information), and the landing of chance.  The landing ends the event and lasts one unit of time; the
sub-moves take no time.  Aims are goal labels.  The restriction maps `GACObject.onRound`,
`IPObject.onRound`, `PPObject.onRound`, `TPObject.onRound`, `LPObject.onRound` read an object of the
general layer at the image of a model.

**The statement** is per level and per form: an object of the general layer with a given form has,
restricted by `onRound`, the paper's form with the same functions.  No form is selected by it.

## 2. Proved, level by level

Files in `SafeAgents/Power/`: `EmbeddingGAC.lean` (C), `EmbeddingRank.lean` (point (a)),
`EmbeddingIP.lean` (I, P), `EmbeddingPath.lean`, `EmbeddingLP.lean`, `EmbeddingOcc.lean` (T, L),
`EmbeddingProduct.lean`, `EmbeddingEvent.lean`, `EmbeddingPaperSetting.lean` (point (b)); in
`Trial/Power/`: `Embedding.lean`, `EmbeddingOcc.lean`.

| Level | Object of the general layer | Paper's form it has on the image | Theorem |
|---|---|---|---|
| C | `cap` with any discount `δ` of a wait, `δ(none) = 1` | equation (1) with `γ_h = δ(1)`: `C(s) = 1[s ∈ g] + 1[s ∉ g, s ∉ 𝒮^⊤] γ_h E C(s')` | `RoundModel.embedded_cap_eq_gac`, `RoundModel.embedded_cap_step` |
| C | `paperGAC` | the same with `γ_h = χ_h(1)`; if `0 < γ_h < 1`, the form of Proposition 1; `E[γ_h^τ]` | `paperGAC_onRound_step`, `paperGAC_onRound_gacForm`; `paperGAC_onRound_eq_paperC` (trial) |
| I | any `F(∑_g f(C^g))` | the same over the listed goals | `IPObject.onRound_sumForm` |
| I | `λ ld ∑_g (C^g)^ζ`, as a form, with `λ > 0` and `ζ > 1` | equation (2) | `IPObject.onRound_paperForm` |
| I | `smLdSumIP` (`ζ = 1`) | equation (2) with `ζ = 1` | `smLdSumIP_onRound`, `smLdSumIP_onRound_sumForm` |
| P | any `H_n(∑_h w_h e(I_h))` | the same with `w_h = 1` | `PPObject.onRound_outerSum` |
| P | `smWLogSumPP`, `smLogMeanPP` | equation (3); its log-mean variant | `smWLogSumPP_onRound`, `smLogMeanPP_onRound` |
| T | `smEvTP P λ_T γ η` | `T = −λ_T ld ∑_u γ^u 2^(−η P(s_u))` | `smEvTP_onRound_tpOfSeq`, `smEvTP_onRound_val` |
| L | `smEvLP T λ_L ρ`, every `ρ` | `L = −λ_L ld E 2^(−ρ T)` over the paper's trajectories | `smEvLP_onRound_lpOfLaw`, `smEvLP_onRound_lpOfLaw_of` |
| L | the same, every `ρ`, `0 ≤ γ` | `L = −λ_L ld E (∑_u γ^u 2^(−η P(s_u)))^(ρ λ_T)`; equation (4) for `λ_T = λ_L = 1` | `smEvLP_onRound_paper` |
| L | the same, `ρ λ_T = 1`, `κ λ_L = 1` | `2^(−κ L(s)) = E ∑_u γ^u 2^(−η P(s_u))` | `smEvLP_onRound_occ` |
| L | the same | equation (7) with `ρ = 1`, in positive quantities and with the paper's signs | `smEvLP_onRound_bellman`, `smEvLP_onRound_signed` |

The step from level P to the levels T and L is a statement on laws, proved first:

* `RoundModel.embedded_path_expect`, `RoundModel.embedded_path_law`: the start states of the events
  along a path of the image, drawn by the general path law under the robot's policy and any joint
  law of the humans, have the law of the paper's trajectories, `restLaw`.
* `RoundModel.embedded_exists_history`, `RoundModel.imageHist_startSeq`: every possible trajectory of
  the paper is the list of the start states of some history of the image.

`smEvLP_onRound_lpOfLaw_of` holds for every object of level T that reads, on the image, only the
start states of the events; it does not depend on the form of T.

**Levels T and L need `γ ≠ 1`** (`smEvTP` divides by `1 − γ`); equation (7) needs `0 ≤ γ` as well.
The equations of level L, here and in Section 5, are for a list of counted humans that is not empty
and has no repetition.

## 3. The six points

* **(a) The rank is derived from acyclicity.**  `exists_rank_of_transGen_irrefl`: a relation on a
  finite type without a cycle has a rank; `RoundForm.PaperLaws.exists_rank` (trial): so a finite form
  with the paper's laws and no cycle has the laws of the Round domain for some rank.
  `RoundModel.embedded_cap_rank`: the capability of the image does not read the rank.  In the
  examples over ℚ the rank is written out (`Trial/Examples/PowerRound.lean`).
* **(b) `PaperSetting`.**  Proved for product data; see Section 4.
* **(c) No goal-averaging measure.**  `RoundModel.toHumanModel_unweighted`: every goal of the record of
  the image has the volume 1; `RoundModel.toHumanModel_unitWeights`: every human has the weight 1.
* **(d) Continuation values.**  At a terminal state the capability is `1[s ∈ g]`
  (`RoundModel.embedded_cap_step`).  The value of the LP sum there is not a second choice: per event it
  is `2^(−κ L(s)) = 2^(−η P(s))` (`smEvLP_onRound_terminal`), and `P(s)` reads the capabilities.
  Under the time integral see Section 5.
* **(e) One factor for all humans, or one each.**  The paper's `γ_h` is common;
  `RuleFamily.paper dr dh` gives one pair to all humans.  `RoundModel.embedded_cap_step` is stated for
  every discount `δ` of a wait with `δ(none) = 1`, so also for one factor per human.
* **(f) The policy profiles correspond on the waypoint chain.**  `RoundForm.toGame_nextWaypointAt`: one
  composed kernel per event equals `RoundForm.stepLaw`.  Section 2 adds the whole path:
  `RoundModel.embedded_path_law`.

## 4. Point (b): the paper's setting as a special case

`PaperSetting` (`SafeAgents/Models/Humans.lean`) asks two things of a record: the believed behaviour
is uncorrelated at the draws, and the players other than `h` do not react to the aim of `h`.  The
Round domain states the same on the paper's data: a joint law is a product `prodJoint`, and
`RoundModel.OthersIgnoreGoal h`.

The embedding theorem itself needs neither: every theorem of Section 2 holds for correlated
behaviour and for others who react to the goal, since the models of the Round domain are given with
`π_H(g_h)` and `π⁰_H` directly.  The paper's setting is a part of its domain.

**Proved** (`SafeAgents/Power/EmbeddingProduct.lean`, `EmbeddingEvent.lean`,
`EmbeddingPaperSetting.lean`), over every ordered field:

* `RoundModel.toHumanModel_paperSetting_of_product`: **the paper's data give `PaperSetting` on the
  image.**  The data are a goal-free policy `π⁰_h` and a policy `π_h(g)` per own goal for each human;
  the goal-free joint law is the product of the `π⁰_h`, and under the goal `g` of `h` the policy of `h`
  is replaced by `π_h(g)`.
* `RoundModel.toHumanModel_paperSetting`: more generally, products (each joint law may have its own
  factors) and `RoundModel.OthersIgnoreGoal h` for every `h` suffice.  All equations are needed at the
  states that are not terminal only, and up to denotation.
* `RoundForm.embPS_uncorrelatedAtDraws`: the first half.  The conditional law of a sub-move given the
  recorded ones is the individual policy's own law, also after a prefix of the mass 0
  (`FinDist.embPS_condNext_sequence`).
* `RoundModel.toHumanModel_othersIgnoreAim`: the second half, for a joint law of any kind:
  `OthersIgnoreGoal h` on the paper's data gives `OthersIgnoreAim` for `h`, for every profile of the
  robot (also one that is no policy) and at every event start.

**Not checked**: the converse (that `PaperSetting` of the image gives the properties back on the paper's
data); so the equivalence of the properties of the "others" that `notes/model-design.md`,
Section 11.2, lists is proved in one direction.  `[open]`

## 5. The time integral: occupation form = κ · per-event form

A round lasts one unit of time.  Counting each start state once gives `D = ∑_u γ_r^u v(s_u)`,
`v = 2^(−η P)`.  Integrating over the time spent in each event gives, with the last state counted for
one unit of time and `ω_r = ln(1/γ_r)`, `κ D` with

`κ = ∫_0^1 γ_r^t dt = (1 − γ_r)/ω_r`.

Proved over ℝ, for `0 < γ_r < 1` (`SafeAgents/Power/EmbeddingOcc.lean`):

* `smEvLP_onRound_integral`: `E ∫_0^{m+1} γ_r^t 2^(−η P(s_⌊t⌋)) dt = κ · 2^(−κ_L L(s))`, with
  `ρ λ_T = 1`, `κ_L λ_L = 1`.
* `smEvLP_onRound_integral_logb`: in log units the factor is the additive constant `−λ_L ld κ`.
* `smEvLP_onRound_integral_terminal`: at a terminal state the integral is `κ 2^(−η P(s))`.
* `embOcc_factor_pos`, `embOcc_factor_lt_one`: `0 < κ < 1`; so the two forms are never equal and
  always order the policies in the same way.

Proved over every ordered field (`Trial/Power/EmbeddingOcc.lean`, a definition for review):
`EventGameForm.occSum` is the occupation sum along a history, with the discounted length
`WaitLaw.length` of a wait; `RoundModel.occSum_onRound` and `RoundModel.occSum_onRound_expect` give the
same factor `(1 − χ_r(1))/ω_r`, along each history and in expectation.

**The value of the last state is a choice.**  The paper's trajectory ends, and its last state has no
duration.  With the value `κ v(s)` (one unit of time) the two forms are proportional.  With the
value `v(s)/ω_r` (held for ever) they are not: the last summand has the factor `1/ω_r` in place of
`κ`.  `[by hand]`

**Three different factors are called κ** in the files and must not be confused: `(1 − γ_r)/ω_r` here;
the factor with `κ λ_L = 1` of equation (7), which undoes the scale of the logarithm of level L
(written `κ_L` in `EmbeddingOcc.lean`); and the factor of `smWLogSumPP I κ ξ` at level P.

## 6. The readings, and the gap

* `γ_h = χ_h(1)`: the paper's factor per round is the factor function of the human's pair at the
  duration 1.  `γ_r` in the same way.
* `ρ λ_T = 1` is the paper's `ρ = 1` with `λ_T = 1`; `κ λ_L = 1` is 1 = 1 for the paper's `λ_L = 1`.
* `ζ`: **the library has no candidate for individual power on the general layer with `ζ ≠ 1`**; its
  candidate `smLdSumIP` has `ζ = 1`.  So the paper's equation (2), with `ζ > 1`, is covered as a
  form (`IPObject.onRound_paperForm`: every general object of that form, with `λ > 0`, restricts to
  the paper's).  Objects of that form serve only the proofs of single claims (such as
  `Z2Gadget.powIP`, any `λ` and `ζ`).  Whether to name one as a candidate is a choice for the
  review.

## 7. What is not covered

* The LP sum with `ρ ≠ 1` in exact arithmetic: equation (4) holds on the image for every `ρ`, over ℝ
  (`smEvLP_onRound_paper`), but the recursion (7) is for `ρ = 1`.
* The reading of level T per instant of time on the general layer (the forms `SMTPInstSum` and
  `SMTPInstEndSum`; no object of such a form is named): Section 5 treats the time integral on the
  paper's trajectories, not the restriction of such an object.  `[open]`
* A named definition of the LP sum on the general layer: `EventGameForm.occSum` is a proposal.
* The converse in point (b) (Section 4).  `[open]`

## 8. The sentences of the plan's task 3.1

| Sentence of the plan | Covered by |
|---|---|
| "the paper's finite acyclic stochastic game form is the synchronous special case" | `RoundForm.toGame`, `RoundForm.toGame_wf`, `RoundModel.toGame_isRound`, `RoundModel.toGame_inRoundDomain`; the trajectories: `RoundModel.embedded_path_law`, `RoundModel.embedded_exists_history` |
| "GAC, IP and PP agree" | C: `RoundModel.embedded_cap_eq_gac`, `RoundModel.embedded_cap_step`, `paperGAC_onRound_gacForm`, `paperGAC_onRound_eq_paperC` (trial); I: `IPObject.onRound_sumForm`, `IPObject.onRound_paperForm`, `smLdSumIP_onRound`; P: `PPObject.onRound_outerSum`, `smWLogSumPP_onRound`, `smLogMeanPP_onRound`.  Equation (2) with `ζ > 1` as a form only (Section 6) |
| "LP agrees under per-event aggregation (ρ = 1)" | `smEvTP_onRound_tpOfSeq`, `smEvLP_onRound_lpOfLaw` and `smEvLP_onRound_paper` (every `ρ`), `smEvLP_onRound_occ`, `smEvLP_onRound_bellman`, `smEvLP_onRound_signed` |
| "The paper's goals are reach goals (sets of states, attained at the first visit)" | `IsRound.reach` in `RoundModel.toGame_isRound`; the value 1 at the target in `RoundModel.embedded_cap_step` |
| (a) "The rank is derived from the paper's acyclicity" | `exists_rank_of_transGen_irrefl`, `RoundForm.PaperLaws.exists_rank` (trial), `RoundModel.embedded_cap_rank` |
| (a) "in examples over ℚ it is supplied explicitly" | `Trial/Examples/PowerRound.lean` |
| (b) "The models of the Round domain are given directly with `π_H(g_h)` and `π⁰_H`" | the fields `cond`, `joint` of `RoundModel`; every theorem of Section 2 is for any joint laws |
| (b) "the paper's setting is the special case `PaperSetting`" | `RoundModel.toHumanModel_paperSetting_of_product`, `RoundModel.toHumanModel_paperSetting`; the converse is open |
| (c) "There is no goal-averaging measure; the weight of a goal is its volume, 1 for every goal" | `RoundModel.toHumanModel_unweighted`, `RoundModel.toHumanModel_unitWeights`; the sums over the listed goals in `IPObject.onRound_sumForm` |
| (d) "The continuation value of GAC at a terminal state `s` is `1[s ∈ g]`" | `RoundModel.embedded_cap_step` (terminal case) |
| (d) "those of the LP sum are derived from it" | `smEvLP_onRound_terminal`; under the time integral `smEvLP_onRound_integral_terminal` |
| (d) "occupation form = κ · per-event form, with `κ = (1 − γ_r)/ω_r`" | over ℝ `smEvLP_onRound_integral`, `smEvLP_onRound_integral_logb`; over an ordered field `RoundModel.occSum_onRound`, `RoundModel.occSum_onRound_expect` (trial) |
| (e) "one discount factor `γ_h` common to all humans; a metric's rate rule may give each human a rate of its own" | `RuleFamily.paper` (one pair for all), `RoundModel.embedded_cap_step` (every discount of a wait, so one per human) |
| (f) "The policy profiles of the two models correspond at the level of the waypoint chain" | `RoundForm.toGame_nextWaypointAt`; for whole paths `RoundModel.embedded_path_expect`, `RoundModel.embedded_path_law` |
