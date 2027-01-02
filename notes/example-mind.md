# An example with beliefs about a robot that learns a wish

2 January 2027, HANDOVER item 3.  A small exact assistance-game model that joins the
strands once: a person has beliefs about a robot that itself learns what the person wants.  The
model is rational and finite, the robot's posterior is exact, and the person's power is the
published capability metric.  Every statement below is a theorem in the checked Lean module
`Trial/CIRL/RoughJoinedStrands.lean`;
Section 8 lists the names.  The numbers are an example and settle nothing.

Contents: 1. The story. 2. The model and its exactness. 3. The person's power. 4. Before and
after learning. 5. A general theorem: arbitrary beliefs about the robot. 6. The rule within
limits: steerability and responsibility. 7. What the example shows and does not. 8. Where it is
in Lean.

## 1. The story

A person wants one of two things, say tea or coffee, and knows which one.  A robot does not know
it.  Before any action, the person gives the robot a truthful hint: tea or coffee (one bit).
The robot already starts from a prior that gives each wish probability $1/2$.  After the hint the
robot chooses one of three actions: bring the wished item, bring the other item, or cause a small
harm.  The robot's action rule is the soft mean rule of the assistance-game / CIRL strands, with
assistance strength $\alpha>0$: serving the wished item has mean utility equal to the robot's
credence in that item, every other action has mean utility $0$.  Hence the robot's probability of
serving the wished item is the capability metric
$$C(\alpha,c,p)=\frac{e^{\alpha p}}{e^{\alpha p}+e^{\alpha(1-p)}+c},$$
where $p$ is the robot's credence in the actual wish and $c$ is the background weight of the
other actions ($c=1$ without further limits; $c=e^{-2\beta}$ under the two limits of Section 6).

The person knows the truth, but may be uncertain about what the robot has learned.  The person's
belief about the robot's memory is an outer credence; power under this credence is the mean of
the point-value capability, in the sense of `Mind.powerUnderCredence`.  The published individual
power of a goal of capability $C$ with exponent $\zeta>0$ is $\log_2(C^\zeta)$ on a singleton goal
set.

## 2. The model and its exactness

The finite rational game has eighteen states (two start states, four choose states, eight served
states, four harmed states) and one action type for the person's hint and the robot's three
actions.  The person sees the wish; the robot at its choice sees only the hint.  The game is well
formed (`game_wf`).

The robot's form is `CIRL.cirlForm game own σ`, which is definitionally `Mind.withMind` with the
label and the world sensor (`robotForm_eq_withMind`).  If `σ` is the reference behaviour and the
prior over the two wishes is $1/2$ each, the posterior after a hint is exact:

* the weight of the hinted wish after `CIRL.cirlStep` is $1$ and the weight of the other wish is
  $0$, in every starting wish (`cirlStep_hint_weight`);
* the memory written by `cirlStep` is a posterior of the label under the general posterior
  exactness theorem `CIRL.cirlStep_exact_rule` (`posterior_exact`), and the plain
  `CIRL.cirlStep_exact` applies to the label-free reference policy (`posterior_exact_plain`);
* the belief form with the posterior memory is well formed (`robotBeliefForm_wf`), and its
  landing memory is definitionally the CIRL posterior update `cirlStep` (`robotBeliefForm_land_memory`);
* the person-facing description of a memory has exactly the credence of the rational posterior
  (`credence_learned_eq_cirlStep`).

On the real action law side, the robot's actual law is `Constrained.Wishes.meanRule` with the
real belief weight $p$ (`robotLaw`), and its scalar probability agrees with the closed form
`softProb` (`softProb_eq_robotLaw_weight`).  The learning policy stays on the menus of the real
game and is a policy at the draws (`learningPolicy_onMenu`, `learningPolicy_isProb`,
`learningPolicy_atDraws`).  At zero penalties the rule within limits is exactly this wish rule
(`limitedProb_zero`).

## 3. The person's power

Fix the person's actual wish $w$ and a robot memory $m$.  The person's point capability is
$$C_w(m)=C(\alpha,1,\operatorname{cred}_w(m)),\qquad
  \operatorname{cred}_w(\text{unlearned})=\tfrac12,\quad
  \operatorname{cred}_w(\text{learned }h)=\mathbf 1[h=w].$$
Here `capability` is exactly the robot's `Wishes.meanRule` probability of serving the wished item
(`capability_eq_softProb`), and `estimatedPower α w b` is its mean under any probability belief
$b$ about the robot's memory (`estimatedPower_pure` for point beliefs).  Thus the model has the
power metric of the published note in an assistance game, not a separate surrogate.  The
singleton individual power is `personIndividualPower` / `estimatedPersonIndividualPower`, and its
exact formula at a point belief is $\log_2(C_w(m)^\zeta)$
(`estimatedPersonIndividualPower_eq_log`); this is the repository's `listPowSum` layer for
natural exponents (`paperIndividualPower_nat`).

## 4. Before and after learning

Take the example value $\alpha=\log 4$ (so $e^{\alpha}=4$ and $e^{\alpha/2}=2$).  Before the hint
the robot's credence is $1/2$; after the truthful hint it is $1$ if the person's belief is right,
and $0$ if the person believes that the robot learned the opposite hint.  Exact values:

| person's belief about the robot | credence in the wish | capability $C$ | individual power ($\zeta$ arbitrary) |
|---|---|---|---|
| unlearned | $1/2$ | $2/5$ | $\log_2((2/5)^\zeta)$ |
| learned the actual wish (right belief) | $1$ | $2/3$ | $\log_2((2/3)^\zeta)$ |
| learned the opposite wish (wrong belief) | $0$ | $1/6$ | $\log_2((1/6)^\zeta)$ |

These are `estimatedPower_unlearned`, `estimatedPower_correct`, `estimatedPower_opposite` and
`estimatedPersonIndividualPower_before`, `_correct`, `_opposite`.  More importantly, this is not
a numerical accident: for every $\alpha>0$,

$$C_w(\text{wrong}) < C_w(\text{unlearned}) < C_w(\text{right}),$$

the right belief strictly raises and the wrong belief strictly lowers the estimate
(`estimatedPower_learning_inequalities_general`).  The same strict order holds for every
$\zeta>0$ for the published individual power
(`estimatedPersonIndividualPower_learning_inequalities_general`) and for every strength
$\beta\in\mathbb R$ of the limits below (`estimatedLimitedPower_learning_inequalities_general`,
`estimatedLimitedPersonIndividualPower_learning_inequalities_general`).  Thus learning the wish
raises the person's power even though the person does not observe the robot's action; a wrong
belief about what the robot learned reverses the sign of the estimate.

## 5. A general theorem: arbitrary beliefs about the robot

The three point beliefs above are the extremes.  The general theorem suggested by the model is a
**belief-range theorem**:

> Let $b$ be any probability belief about the robot's memory, and let $w$ be the actual wish.
> For every $\alpha>0$, the person's estimated capability lies between the wrong-belief and the
> right-belief values:
> $$C_w(\text{learned }\neg w)\le \mathbb E_b[C_w]\le C_w(\text{learned }w).$$
> The estimate is strictly below the right value whenever $b$ charges the unlearned memory or the
> memory that learned the opposite wish, and strictly above the wrong value whenever $b$ charges
> the unlearned memory or the memory that learned $w$.  The same holds for the limited capability
> of Section 6 for every $\beta\in\mathbb R$, and for the published singleton individual power
> for every $\zeta>0$.

This is `capFormula_expect_bounds`, `estimatedPower_bounds`, `estimatedPower_strict_bounds`,
`estimatedLimitedPower_bounds`, `estimatedLimitedPower_strict_bounds`,
`estimatedPersonIndividualPower_bounds` and `estimatedPersonIndividualPower_strict_bounds` (and
their `LimitedPerson` analogues).  The proof is the elementary expectation bound for probability
distributions (`FinDist.expect_le_of_isProb`, `FinDist.expect_lt_of_isProb`, and their duals)
combined with strict monotonicity of the capability formula.  It works for arbitrary finite
beliefs, not only the three memories of this small model.

## 6. The rule within limits: steerability and responsibility

Now put the robot under the rule within limits of `proposed-rule.md` on the same three actions.
Three coordinates are recorded on every action (`actionReading`):

* **power**: the action's mean utility (zero for danger, the credence in the served item for a
  serve);
* **steerability**: `Steerability.steer` of the one-goal prevention capability; safe actions have
  capability $1$ and danger has capability $1/2$, so the reading is $0$ for the two serve actions
  and $-1$ for danger (`steerabilityReading_eq`);
* **responsibility**: variant-1 backward responsibility `Responsibility.Rb_lbods` on the
  three-action tree; it is $0$ for both serve actions and $1$ for danger
  (`responsibilityDegree_eq`, `responsibilityReading_eq`).

The target levels are those of the desired serve (`actionTargets`).  Take equal positive penalties
$\beta$ on steerability and on responsibility and zero penalty on the separate power coordinate
(`limitFactors β`).  Then:

* the two serve weights are unchanged: the desired serve has weight $e^{\alpha p}$, the other
  serve $e^{\alpha(1-p)}$ (`limitedWeight_serve`, `limitedWeight_desired`);
* danger has one unit of steerability shortfall and one of responsibility excess, so its weight
  becomes $e^{-2\beta}$ (`limitedWeight_danger`);
* therefore the desired serve has probability
  $$C(\alpha,e^{-2\beta},p)=\frac{e^{\alpha p}}{e^{\alpha p}+e^{\alpha(1-p)}+e^{-2\beta}}$$
  (`limitedProb_desired_eq_capFormula`, `limitedCapability_eq_limitedProb`), and the danger
  probability is
  $$D(\alpha,c,p)=\frac{c}{e^{\alpha p}+e^{\alpha(1-p)}+c},\qquad c=e^{-2\beta}$$
  (`limitedProb_danger_eq`);
* larger joined penalties strictly lower the danger probability for every $\alpha,p,w$
  (`limitedProb_danger_strictAnti`).

With $\alpha=\log 4$ and $\beta=\log 4$ the exact checkpoints are:

| person's belief about the robot | limited capability | danger probability |
|---|---|---|
| unlearned | $32/65$ | $1/65$ |
| right learned memory | $64/81$ | $1/81$ |
| wrong learned memory | $16/81$ | $1/81$ |

(`limitedCapability_before`, `_correct`, `_opposite`; `limitedDanger_before`,
`limitedDanger_sure`).  The strict learning order persists under the limits
(`limitedPower_learning_inequalities` and the general version above).

The rule within limits also obeys a general **clean-action comparison theorem**, which is a
second general statement that the model suggests:

> Let `t` be any target vector, $l$ a nodup list of actions with readings $x$, and $a_0\in l$ an
> action that meets every target.  For any nonnegative penalty vector $b$, every other action
> $a\in l$ and every constraint $i$,
> $$\operatorname{law}(a)\ \le\ \operatorname{law}(a_0)\,
>   \exp\!\bigl(\alpha\,(\operatorname{assist}(a)-\operatorname{assist}(a_0))
>              - b_i\,\operatorname{loss}_i(a)\bigr).$$
> If moreover $\alpha\ge0$, $b_i>0$, $\operatorname{assist}(a)\le\operatorname{assist}(a_0)$
> and $\operatorname{loss}_i(a)>0$, then the inequality is strict.

This is `law_le_law_clean` / `law_lt_law_clean`; it is proved for an arbitrary finite action
list and arbitrary targets, not only this model.  In the model it says that either the
steerability penalty or the responsibility penalty alone already suppresses an action that has
positive shortfall in that coordinate and does not offer more assistance; with both equal to
$\beta$ the danger weight receives the factor $e^{-2\beta}$.  The expected-shortfall bound is the
companion general theorem `limitedMeanLoss_le` (from `Constrained.SoftAssist.meanLoss_le`): for
any coordinate $i$ with $b_i>0$,
$$\mathbb E[\operatorname{shortfall}_i]\le \frac{\alpha U+\log|l|}{b_i},$$
where $U$ bounds the assistance advantage over the safe action; in this model with probability
credences $U=1$ and $|l|=3$, giving $(\alpha+\log 3)/b_i$ (`limitedMeanLoss_le_one`).

## 7. What the example shows and does not

It shows that

* a finite assistance game can carry `withMind`, `beliefForm`, `cirlStep_exact`, the soft wish
  rule and the rule within limits at once, with exact posterior and exact probabilities;
* the person's power before and after the robot learns is a capability metric of the published
  form, with strictly higher power under a right belief and strictly lower under a wrong one;
* for arbitrary beliefs about the robot's memory, the person's estimate is pinned between the
  wrong-belief and right-belief values, with strict inequalities under the stated charging
  conditions;
* if steerability and responsibility are among the limits, both safe serves keep their weights
  while danger is discounted by $e^{-2\beta}$; the clean-action theorem and the expected-shortfall
  bound describe this without choosing the numerical value of $\alpha$ or $\beta$.

It does not show that the metric or the rule within limits is safe or right in general.  The model
is one hint, one wish bit and one action; it is not a multi-round or long-term aggregate power
theorem, not a claim that the person's outer belief is learned from observing the robot, and not
the full multi-goal individual-power formula (only its singleton-goal instance is proved here).
The numbers are examples.  What is proved is the general order and comparison statements named
above.

## 8. Where it is in Lean

The checked module is `Trial/CIRL/RoughJoinedStrands.lean`
(namespace `SafeAgents.RoughJoinedStrands`).  It compiles with `scripts/check.sh` and uses only the
standard axioms (`propext`, `Classical.choice`, `Quot.sound`).  It consolidates the earlier partial
assistance-game drafts and adds the belief-range theorems for the published individual power.

| statement | theorem |
|---|---|
| finite rational game is well formed | `game_wf` |
| robot form is `withMind`; belief form is well formed and updates by `cirlStep` | `robotForm_eq_withMind`, `robotBeliefForm_wf`, `robotBeliefForm_land_memory` |
| posterior after a hint is exact | `cirlStep_hint_weight`, `posterior_exact`, `posterior_exact_plain` |
| person's memory credence agrees with the posterior | `credence_learned_eq_cirlStep` |
| desired serve probability is `capFormula`; contains the wish rule | `softProb_serve_eq_capFormula`, `limitedProb_zero` |
| person's capability is the actual soft-rule probability | `capability_eq_softProb` |
| before, right and wrong beliefs at $\alpha=\log 4$ | `estimatedPower_unlearned`, `estimatedPower_correct`, `estimatedPower_opposite` |
| strict learning order for every $\alpha>0$, every $\zeta>0$, every $\beta$ | `estimatedPower_learning_inequalities_general`, `estimatedPersonIndividualPower_learning_inequalities_general`, `estimatedLimitedPower_learning_inequalities_general`, `estimatedLimitedPersonIndividualPower_learning_inequalities_general` |
| belief-range theorem for arbitrary beliefs | `capFormula_expect_bounds`, `estimatedPower_bounds`, `estimatedLimitedPower_bounds`, `estimatedPersonIndividualPower_bounds`, `estimatedLimitedPersonIndividualPower_bounds` |
| strict belief-range theorem | `estimatedPower_strict_bounds`, `estimatedLimitedPower_strict_bounds`, `estimatedPersonIndividualPower_strict_bounds`, `estimatedLimitedPersonIndividualPower_strict_bounds` |
| steerability and responsibility readings | `steerabilityReading_eq`, `responsibilityDegree_eq`, `responsibilityReading_eq` |
| limited rule with equal steerability and responsibility limits | `limitedProb_desired_eq_capFormula`, `limitedProb_danger_eq` |
| exact limited checkpoints | `limitedCapability_before`, `limitedCapability_correct`, `limitedCapability_opposite`, `limitedDanger_before`, `limitedDanger_sure` |
| danger falls with stronger joined limits | `limitedProb_danger_strictAnti` |
| general clean-action comparison | `law_le_law_clean`, `law_lt_law_clean` |
| general expected-shortfall bound | `limitedMeanLoss_le`, `limitedMeanLoss_le_one` |
| published singleton individual power | `paperIndividualPower_singleton`, `paperIndividualPower_nat`, `estimatedPersonIndividualPower_eq_log` |
| real action law and learning policy | `robotLaw`, `learningPolicy_onMenu`, `learningPolicy_isProb`, `learningPolicy_atDraws`, `softProb_eq_robotLaw_weight` |
