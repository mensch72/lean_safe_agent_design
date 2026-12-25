# Power without goals: axioms for the individual power of the published note, and Klyubin's empowerment

Status (25 December 2026): first round, everything in Sections 2 to 8 proved in Lean unless marked
"[by hand]" (`Trial/GoalFree/`, plan task 3.8 (h), ruling 121). The definitions are for review.

## 1. The question and the answer in brief

The individual power `I_h` of the published note
(https://mensch72.github.io/posts/2026-12-power-metric-candidate/) adds up what a person can attain,
goal by goal. Klyubin's empowerment `E` (Klyubin, Polani and Nehaniv 2005) is the channel capacity
from a person's plans to the outcomes; it names no goal. This note compares the two by axioms that
name no goal either.

1. Five axioms without goals hold exactly for `I_h`, with one exponent `ζ ≥ 1` and one rate `r ≥ 0` (Section 5).
2. `E` meets the first four of them and fails the fifth. No increasing rescaling of `E` meets the fifth, and neither does any other metric that puts all situations in the same order as `E` (Section 6).
3. None of the five can be left out (Section 7).
4. A metric that reads the plans and their chances only, neither volumes nor delays, as `E` does, meets the five only if it is `log₂ ∑_y max_a P(y | a)` (Section 5).
5. On eight further axioms the two metrics differ as well, some for `I_h` and some for `E` (Section 8).

## 2. Situations

Both metrics are read as functions of a *situation* (`Situation`): what one person can bring about,
told without a goal. A situation has

* finitely many **outcomes** `y`, each with a **volume** `v_y > 0` (how large a part of the possible
things it stands for) and a **delay** `d_y ≥ 0` (how long after now it comes); * a **menu**:
finitely many **plans** `a`, at least one, each with a probability law `P(y | a)` on the outcomes.

`m_y = max_a P(y | a)` is the greatest chance of the outcome `y` over all plans (`Menu.reach`).

A model with several rounds gives one situation at each state (`courses`, `Rounds.lean`): the plans
are the policies, together with a rule where to stop; the outcomes are the courses of play up to the
stop; volumes multiply along a course, and delays add up.

What an outcome records is a choice of the model and the same for both metrics. If it records the
person's own act as well as the landing, as in the default of the published note, then different
acts count as different outcomes, for `E` too.

Constructions, each of which gives a situation again:

| Name | What happens | Outcomes, volumes, delays |
|---|---|---|
| `S.noise κ d` | the outcome is changed at random, by a channel `κ` that nobody steers | the new outcomes; volumes go through `κ`; delays `d` |
| `S.andThen T` | `T` comes after `S`, whatever has happened; the plan for `T` may depend on the outcome of `S` | pairs; volumes multiply, delays add up |
| `lot γ S` | a lot with the chances `γ` decides which of several situations arises, and the person sees the result before planning | those of all the situations; volumes times the chance of the result |
| `S.choice T` | the person picks one of two separate situations, and a plan in it | those of both |
| `S.coin T` | a fair lot picks one of the two, and the person sees it before planning | those of both, unchanged |

## 3. The two metrics

* `power ζ r S = (1/ζ) log₂ ∑_y v_y^(1−ζ) (e^(−r d_y) m_y)^ζ`. This is `I_h` of the published note:
on the courses of play of a tree with any number of rounds it is the number that the note's
recursion gives (`power_courses`). * `klyubin S = max_p ∑_a p_a ∑_y P(y | a) log₂ (P(y | a) /
P_p(y))`, with `P_p` the law of the outcome if the plan is drawn from `p`: the capacity in bits. It
reads neither volumes nor delays.

## 4. The five axioms

`X` is a metric: it gives a number to each situation.

| | Axiom | In words | As a formula |
|---|---|---|---|
| 1 | `AxiomUnsteered` | A change of the outcome that nobody steers does not raise power, if nothing comes earlier after it. | `X (S.noise κ d) ≤ X S` |
| 2 | `AxiomMorePlans` | A further plan does not lower power, and mixtures of plans add nothing. | `X M ≤ X L` if each plan of `M` is a mixture of plans of `L` |
| 3 | `AxiomOneAfterOther` | Of two unrelated situations, one after the other, the powers add up. | `X (S.andThen T) = X S + X T` |
| 4 | `AxiomSeenLot` | After a lot that is seen, power is the mean, on one strictly increasing scale `φ`, of the powers that the lot may bring. | `φ (X (lot γ S)) = ∑_c γ_c φ (X (S_c))` |
| 5 | `AxiomLotForChoice` | A fair lot in the place of the choice between two separate situations costs exactly one bit, whatever the two situations are. | `X (S.coin T) = X (S.choice T) − 1` |

The scale `φ` of the fourth axiom is not given: the axiom says that one exists, the same for all
situations and lots. The one bit of the fifth axiom is the unit; `AxiomLotLoss` asks only that the
loss is the same for all pairs of situations, and greater than 0.

Three properties follow and are therefore not on the list:

* One sure outcome of volume 1 that comes at once gives the power 0 (`AxiomSureWorld`; from 1 to 3).
* What no plan can bring about does not matter (`AxiomOutOfReach`; from all five). * To be told in
addition which of two cases occurred, with the volumes halved, adds at most one bit
(`AxiomOneBitTold`; from all five). With some fixed bound this follows from 2 and 3 alone
(`told_of`): the plan for a second situation may depend on the outcome of the first, so a free
choice between two sure outcomes that comes afterwards can be used to report the case.

## 5. The theorems

* **`goalFree_iff`.** `X` meets the five axioms if and only if `X S = power ζ r S` for all
situations, for some `ζ ≥ 1` and `r ≥ 0`. The pair `(ζ, r)` is determined by `X`
(`goalFree_existsUnique`). * **`goalFree_strict_iff`.** With two more axioms, `AxiomSmallTarget` (a
sure outcome of smaller volume gives more power) and `AxiomSooner` (one that comes later gives
less), exactly the pairs with `ζ > 1` and `r > 0` remain. * **`goalFree_rounds`.** On the plays of
every tree with any number of rounds, a metric that meets the five axioms is the note's metric for
this tree, `Tree.power ζ r`. * **`lotLoss_iff`.** With `AxiomLotLoss` in the place of the fifth
axiom, exactly the multiples `c · power ζ r` with `c > 0` remain: only the unit is open. *
**`goalFree_menuOnly_iff`.** If volumes and delays do not matter (`AxiomMenuOnly`, which `E` meets),
the five axioms leave one metric, `log₂ ∑_y max_a P(y | a)`, which is `power 1 0`.

## 6. Klyubin's empowerment

**It meets the first four** (`klyubin_shared`), the fourth on the scale of bits itself. **It fails
the fifth.** With `e₁`, `e₂` for the empowerment of the two situations:

* after the fair lot it is `(e₁ + e₂) / 2` (`klyubin_coin`),
* with the free choice it is `log₂ (2^e₁ + 2^e₂)` (`klyubin_choice`),

so the lot costs at least one bit, and exactly one bit only if `e₁ = e₂` (`klyubin_coin_le`,
`klyubin_coin_eq_iff`).

**It cannot be repaired by a rescaling.** Two lots with the same empowerment of 1 bit, and the
choices in whose place they stand (`klyubin_two_lots`):

| The two situations | `E` after the fair lot | The choice gives | `E` |
|---|---|---|---|
| 2 sure outcomes to choose from, and again 2 | 1 | 4 sure outcomes | 2 |
| 1 sure outcome, and 4 to choose from | 1 | 5 sure outcomes | `log₂ 5` |

So if some function `Φ` of `E` had an equal loss in both cases, then `Φ 2 = Φ (log₂ 5)`
(`lotLoss_forces`). Hence no strictly increasing function of `E` meets the fifth axiom, or the
weaker `AxiomLotLoss` (`not_lotLoss_of_strictMonoOn`), and neither does any metric that orders all
situations as `E` does (`not_lotLoss_of_order`).

**The two sides of the fourth and fifth axiom.** To average the bits after a seen lot
(`AxiomSeenLotBits`, which `E` meets) and to lose the same through every lot for a choice exclude
each other, given the first three axioms (`not_lotLoss_of_bits`). In the example, `I_h` with `ζ = 1`
counts the options before the lot and halves their number: 4 becomes 2, 5 becomes 5/2. `E` takes the
mean of the logarithms, which is the logarithm of the geometric mean: 2 and 2 give 2, 1 and 4 give
2.

The same holds for the capacities of order `0 < α < ∞` of Rényi and Sibson, of which `E` is the case
`α = 1`: they meet the first four axioms, with a scale that depends on `α`, and fail the fifth [by
hand].

## 7. None of the five can be left out

For each axiom, a metric that meets the other four and not this one:

| Left out | The metric | Lean |
|---|---|---|
| 1 `AxiomUnsteered` | `power ζ 0` with `0 < ζ < 1` | `unsteered_needed` |
| 2 `AxiomMorePlans` | `meanPower ζ r`: in the place of the greatest chance `m_y`, the mean of the chances of `y` over the plans that can bring it about at all | `morePlans_needed` |
| 3 `AxiomOneAfterOther` | `power ζ r + 1` | `oneAfterOther_needed` |
| 4 `AxiomSeenLot` | `log₂ max_y e^(−r d_y) m_y / v_y`, the limit of `power ζ r` for `ζ → ∞`; after a seen lot it takes the greatest value | `seenLot_needed`, `tendsto_power_greatestRate` |
| 5 `AxiomLotForChoice` | `klyubin` | `lotForChoice_needed` |

## 8. Further axioms on which the two metrics differ

All verdicts are proved (`Differences.lean`), for `ζ > 0`.

| Axiom | In words | `power ζ r` | `klyubin` |
|---|---|---|---|
| `AxiomNowhereBest` | A further plan that is for no outcome the surest way to bring it about changes nothing. | holds | fails: 1/2 rises to `log₂ (3/2)` in the example `twoOfThree` |
| `AxiomNoChoice` | With one plan only, power is 0. | exactly for `ζ = 1`, `r = 0` | holds |
| `AxiomSeenLotBits` | After a lot that is seen, power is the mean of the powers, in bits. | fails | holds |
| `AxiomPlanBound` | Power is at most `log₂` of the number of plans. | exactly for `ζ = 1`, `r ≥ 0` | holds |
| `AxiomPlanBoundLarge` | The same, if every volume is at least 1. | exactly for `ζ ≥ 1`, `r ≥ 0` | holds |
| `AxiomLosesHalf` | If with chance one half nothing comes of the plan, power is halved. | fails | holds |
| `AxiomSmallTarget` | A sure outcome of smaller volume gives more power. | exactly for `ζ > 1` | fails |
| `AxiomSooner` | A sure outcome that comes later gives less power. | exactly for `r > 0` | fails |

What `power ζ r` reads of a menu is the greatest chance of each outcome, and nothing else
(`best_chance`); this is the first row in another form. `E` reads how different the laws of the
plans are from each other. This explains the second row: with one plan only there is no difference,
and `E` is 0; `power ζ r` still reads how sure this one plan is of each outcome. With volumes 1, `r
= 0` and `ζ > 1`, for example, it is 0 if the outcome is sure and negative if it is not.

## 9. The proof in brief

`V = 2^(ζ X)` for the count. The proof shows that the five axioms leave no other `V` than `∑_y
v_y^(1−ζ) (e^(−r d_y) m_y)^ζ`.

1. *The scale of the lot.* A situation that comes afterwards adds the same power to each result of a lot (axiom 3), so the scale `φ` is linear or exponential (`UniqueScale.lean`, `UniqueSteps.lean`).
2. *It is exponential.* A linear scale contradicts the fifth axiom, since a choice among three can be split in two ways (`not_linear`).
3. *The count.* So `V` adds up over a choice, takes the mean over a lot, and multiplies for one after the other; one sure outcome has `V = v^(1−ζ) e^(−r ζ d)`, and merging outcomes gives `ζ ≥ 1` (`UniqueCount.lean`, `UniqueForm.lean`).
4. *Not more.* Draw an outcome `y` in proportion to `m_y` and let the plan accept or reject it, with the chance `P(y | a) / m_y` of accepting. A drawn outcome that is accepted has the law of the plan. This simulates each situation by a lot over sure outcomes, up to an error that disappears if the situation is repeated (`UniqueAbove.lean`).
5. *Not less.* Let the plan aim at one outcome `y`, and report in addition whether the outcome belongs to the part of chance `m` that all outcomes of about the same `m_y` share. The report costs at most a fixed number of bits (`told_of`), which disappears if the situation is repeated (`UniqueBelow.lean`).

## 10. Known quantities

* `log₂ ∑_y max_a P(y | a)` is Sibson's mutual information of order infinity between plan and
outcome, the same for all laws under which every plan can be drawn. It is known as *maximal
leakage*: the greatest factor, as a logarithm, by which seeing the outcome raises the chance to
guess a function of the plan (Issa, Wagner and Kamath 2020, Theorem 1;
https://arxiv.org/abs/1807.07878). `E` is the case of order 1, maximised over the law of the plan. *
Both numbers are costs of imitating a channel by a noiseless one, in bits per use, for many uses and
with shared random numbers: `E` if the imitation may have a small error (the reverse Shannon
theorem, Bennett, Shor, Smolin and Thapliyal 2002; https://arxiv.org/abs/quant-ph/0106052), `log₂
∑_y max_a P(y | a)` if it must be exact (Cubitt, Leung, Matthews and Winter 2011, Theorem 16 and
Section V; https://arxiv.org/abs/1003.3195). * Related lists of axioms: Fullwood (2021;
https://arxiv.org/abs/2108.12647) characterises mutual information, for a given law of the input;
Gour (2021; https://arxiv.org/abs/2006.13340) characterises the relative entropy between two
channels by monotony, additivity and a unit. We have not found a list in the literature that holds
exactly for the capacity of a channel; see Section 11.

## 11. Open

* The mirror image: axioms that hold exactly for `E`. Expected: the first three, `AxiomSeenLotBits`,
`AxiomMenuOnly` and "a free choice between two sure outcomes gives one bit". A proof on paper
exists; the Lean proof is running. * `E` over several rounds, as a recursion, next to the recursion
of `I_h`. * Infinitely many plans or outcomes. * The step from one person to several: the axioms of
the published note on the sum over persons are treated in `notes/weighted-metric.md` and
`notes/axiom-pool.md`, for any individual metric in bits.
