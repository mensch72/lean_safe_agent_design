# Power without goals: axioms for individual power and for two versions of Klyubin's empowerment

Status (27 December 2026): everything is proved in Lean (`SafeAgents/GoalFree/`, `Trial/GoalFree/`;
plan task 3.8 (h), rulings 121 and 122).

## 1. The question and the answer in brief

The individual power `I_h` of the published note
(https://mensch72.github.io/posts/2026-12-power-metric-candidate/) adds up what a person can attain,
goal by goal. Klyubin's empowerment `E` (Klyubin, Polani and Nehaniv 2005) is the channel capacity
from a person's plans to the outcomes; it names no goal. In its entropy-regularised version `E^ζ`,
`ζ − 1` times the uncertainty that is left about the outcome, once the plan is known, is subtracted.
This note compares the three by axioms that name no goal either.

**The lists of axioms that single out one metric each**

| Metric | Free numbers | Holds exactly for the list | Section |
|---|---|---|---|
| `I_h` | `ζ ≥ 1`, `r ≥ 0` | five axioms; the last one: a fair lot in the place of a choice costs one bit | 5 |
| `E` | none | six axioms; among them: after a lot that is seen, the bits are averaged | 7 |
| `ζ I_h` | `ζ ≥ 1`, `r ≥ 0` | five axioms, and: after a lot that is seen, the number of options is the arithmetic mean | 9 |
| `E^ζ` | `ζ ≥ 1`, `r ≥ 0` | the same five axioms, and: after a lot that is seen, it is the geometric mean | 9 |
| the family from `E^ζ` to `ζ I_h` | `0 ≤ β ≤ 1`, `ζ ≥ 1`, `r ≥ 0` | the same five axioms, and: after a lot that is seen, some mean is taken; and to draw such a lot does not raise the metric on average | 9 |
| the metrics of all orders up to 1 | `β ≤ 1`, `ζ ≥ 1`, `r ≥ 0`, `(ζ − 1) β > −1` | the same five axioms; after a lot that is seen, some mean is taken; and the chances of the outcomes matter | 9 |

Here the number of options is `2^X` for a metric `X` in bits.

**How the metrics compare**

* `E^ζ ≤ ζ I_h` for every `ζ > 0`, for every number of rounds, and with a discount for each round
  (Sections 8 and 10). Without chance and without such a discount the two are equal.
* `E^ζ` is bounded from below by `I_h` too: the two are close if every outcome can be brought about
  with a small chance to miss it (Section 11).
* `E` and `E^ζ` fail the axiom on a lot in the place of a choice, and so does every metric that puts
  all situations in the same order as one of them (Sections 6 and 9).
* The family from `E^ζ` to `ζ I_h` has one more number `β` between 0 and 1, the order of the mean
  that is taken after a lot that is seen: `β = 0` gives `E^ζ` and `β = 1` gives `ζ I_h`. No order is
  above 1; for each order below 0 there are metrics too, and to draw a lot that is seen can raise
  these on average (Section 9).
* For `β > 0` each metric of this family is the greatest `E^ζ` over all worlds with other chances,
  if each bit of change costs `ζ − 1 + 1/β` bits. For `ζ I_h` this price is `ζ`, and at a lower
  one the axioms that they share fail (Section 9).
* On the further axioms about volumes, delays and the number of plans, `I_h` and `E^ζ` agree for all
  numbers `ζ` and `r`. They differ where chance is averaged, and on a further plan that is for no
  outcome the surest way (Section 13).
* The capacity in the paper of Ruiz-Serra, Gavenčiak and Heitzig (2026) on how a person's goal shows
  in what they do is `E` of the whole play (Section 11).

**Several persons, and power over time.** Four more axioms on groups and the known ones on power
over time single out the complete metric of the published note with `ζ ≥ 1`, up to the unit `κ` of
long-term power, still without a goal. The step from one person to groups works in the same way
with `E^ζ` or with a metric of the family for one person (Section 14).

**Random times, and plans that may fail.** The same five axioms, asked of prospects in which the
time to an outcome is random and a plan may come to nothing, hold exactly for the published note's
metric with its mean discount. There a mean in bits after a seen lot is no longer possible, so `E^ζ`
has no counterpart. With the axioms on groups and on long-term power they single out the complete
metric of the published note on hierarchies of models, with a free unit `κ` of long-term power, and
with exactly one choice of the six numbers.
For any number of outcomes the metric is an integral. The same five axioms force it where the volume
is finite and the densities are bounded; in general one more axiom does: power is what finite
descriptions show (Section 15).

## 2. Situations

All metrics are read as functions of a *situation* (`Situation`): what one person can bring about,
told without a goal. A situation has

* finitely many **outcomes** `y`, each with a **volume** `v_y > 0` (how large a part of the possible
  things it stands for) and a **delay** `d_y ≥ 0` (how long after now it comes);
* a **menu**: finitely many **plans** `a`, at least one, each with a probability law `P(y | a)` on
  the outcomes.

`m_y = max_a P(y | a)` is the greatest chance of the outcome `y` over all plans (`Menu.reach`).

A model with several rounds gives one situation at each state (`courses`, `Rounds.lean`): the plans
are the policies, together with a rule where to stop; the outcomes are the courses of play up to the
stop; volumes multiply along a course, and delays add up.

What an outcome records is a choice of the model and the same for all metrics. If it records the
person's own act as well as the landing, as in the default of the published note, then different
acts count as different outcomes, for `E` and `E^ζ` too.

Constructions, each of which gives a situation again:

| Name | What happens | Outcomes, volumes, delays |
|---|---|---|
| `S.noise κ d` | the outcome is changed at random, by a channel `κ` that nobody steers | the new outcomes; volumes go through `κ`; delays `d` |
| `S.andThen T` | `T` comes after `S`, whatever has happened; the plan for `T` may depend on the outcome of `S` | pairs; volumes multiply, delays add up |
| `lot γ S` | a lot with the chances `γ` decides which of several situations arises, and the person sees the result before planning | those of all the situations; volumes times the chance of the result |
| `S.choice T` | the person picks one of two separate situations, and a plan in it | those of both |
| `S.coin T` | a fair lot picks one of the two, and the person sees it before planning | those of both, unchanged |

## 3. The metrics

* `power ζ r S = (1/ζ) log₂ ∑_y v_y^(1−ζ) (e^(−r d_y) m_y)^ζ`. This is `I_h` of the published note:
  on the courses of play of a tree with any number of rounds it is the number that the note's
  recursion gives (`power_courses`).
* `klyubin S = max_p ∑_a p_a ∑_y P(y | a) log₂ (P(y | a) / P_p(y))`, with `P_p` the law of the
  outcome if the plan is drawn from `p`: the capacity in bits, `E`. It reads neither volumes nor
  delays. In the paper of Klyubin, Polani and Nehaniv a plan is a fixed sequence of acts, and the
  outcome is what the sensors show after the last act; here plans and outcomes are those of the
  situation.
* `regKlyubin ζ r S`: the entropy-regularised version `E^ζ`, for situations with volumes and delays.
  Section 8 has the definition.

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

*Single plans only.* The second axiom also compares menus in which a plan is a lot among plans of
the other menu. If it is asked only where one menu has every plan of the other (`AxiomSinglePlans`),
it says less (`singlePlans_weaker`). In the lists of this note nothing changes: together with the
other axioms it leaves exactly the same metrics, for this list (`goalFree_single_iff`), for
Klyubin's empowerment and its regularised version (`klyubin_single_iff`, `regAxioms_single_iff`),
for the family of Section 9 (`family_single_iff`), for random times and plans that may fail
(`prospectShared_iff_single`) and for the complete metric on hierarchies (`hier_single_iff_unique`).
A lot among plans can be drawn first and its result then be forgotten, and the first axiom says that
this does not raise power. (`Trial/GoalFree/VersionsSinglePlans*.lean` **[Lean]**.)

Three properties follow and are therefore not on the list:

* One sure outcome of volume 1 that comes at once gives the power 0 (`AxiomSureWorld`; from 1 to 3).
* What no plan can bring about does not matter (`AxiomOutOfReach`; from all five).
* To be told in addition which of two cases occurred, with the volumes halved, adds at most one bit
  (`AxiomOneBitTold`; from all five). With some fixed bound this follows from 2 and 3 alone
  (`told_of`): the plan for a second situation may depend on the outcome of the first, so a free
  choice between two sure outcomes that comes afterwards can be used to report the case.

## 5. The theorems on the five axioms

* **`goalFree_iff`.** `X` meets the five axioms if and only if `X S = power ζ r S` for all
  situations, for some `ζ ≥ 1` and `r ≥ 0`. The pair `(ζ, r)` is determined by `X`
  (`goalFree_existsUnique`).
* **`goalFree_strict_iff`.** With two more axioms, `AxiomSmallTarget` (a sure outcome of smaller
  volume gives more power) and `AxiomSooner` (one that comes later gives less), exactly the pairs
  with `ζ > 1` and `r > 0` remain.
* **`goalFree_rounds`.** On the plays of every tree with any number of rounds, a metric that meets
  the five axioms is the note's metric for this tree, `Tree.power ζ r`.
* **`lotLoss_iff`.** With `AxiomLotLoss` in the place of the fifth axiom, exactly the multiples
  `c · power ζ r` with `c > 0` remain: only the unit is open.
* **`goalFree_menuOnly_iff`.** If volumes and delays do not matter (`AxiomMenuOnly`, which `E`
  meets), the five axioms leave one metric, `log₂ ∑_y max_a P(y | a)`, which is `power 1 0`.

## 6. Klyubin's empowerment and the five axioms

**It meets the first four** (`klyubin_shared`), the fourth on the scale of bits itself. **It fails
the fifth.** With `e₁`, `e₂` for the values of `E` in the two situations:

* after the fair lot it is `(e₁ + e₂) / 2` (`klyubin_coin`),
* with the free choice it is `log₂ (2^e₁ + 2^e₂)` (`klyubin_choice`),

so the lot costs at least one bit, and exactly one bit only if `e₁ = e₂` (`klyubin_coin_le`,
`klyubin_coin_eq_iff`).

**No rescaling changes this.** Two lots with the same value `E = 1`, and the choices in whose place
they stand (`klyubin_two_lots`):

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

## 7. Six axioms that hold exactly for Klyubin's empowerment

`BitsAxioms` (`BitsBasics.lean`): the first three axioms of Section 4, and

| Axiom | In words |
|---|---|
| `AxiomSeenLotBits` | After a lot that is seen, power is the mean of the powers that the lot may bring, in bits. |
| `AxiomMenuOnly` | Volumes and delays do not matter. |
| `AxiomOneBit` | The free choice between two sure outcomes gives one bit. |

* **`klyubin_iff`.** `X` meets the six axioms if and only if `X S = klyubin S` for all situations.
* **`klyubin_multiple_iff`.** Without the last axiom, the unit, exactly the multiples `c · klyubin`
  with `c ≥ 0` remain.

So among the metrics that read the plans and their chances only, each of the two lists leaves one:
`klyubin` if the bits are averaged after a lot that is seen, `log₂ ∑_y max_a P(y | a)` if a fair lot
in the place of a choice always costs one bit.

**Any scale after a seen lot** (`Trial/GoalFree/AllOrders.lean`). Take `AxiomSeenLot` of Section 4,
the mean on *some* increasing scale, in the place of `AxiomSeenLotBits`, and keep the other five.
This list is `MenuAxioms`.

* **`menuAxioms_iff`.** `X` meets it if and only if, for all situations, `X S` is the capacity of
  one order `0 < α < ∞` of Rényi and Sibson (`orderCapacity α`, Section 17), or
  `X S = log₂ ∑_y max_a P(y | a)`, the limit for `α → ∞`.
* **One number.** The scale is that of `2^(β X)`, with `β = 1 − 1/α`: `β = 1` belongs to
  `log₂ ∑_y max_a P(y | a)`, the plain mean of the bits (`β = 0`) to `klyubin`, and `β < 0` to the
  orders below 1. No metric on the list has `β > 1`. Different orders give different metrics, so
  each metric on the list has exactly one `β ≤ 1` (`menuAxioms_iff_menuPower`).
* **Further axioms.** If a fair lot in the place of a choice always costs one bit
  (`AxiomLotForChoice`), only `β = 1` is left (`menuAxioms_lotForChoice_iff`). The five axioms of
  Section 9, that options add up among them, hold for all metrics on the list
  (`MenuAxioms.options`).

## 8. The entropy-regularised version

**For a menu**, all outcomes being treated alike (`regKlyubinEmpowerment ζ`):

`E^ζ = max_p (I(p) − (ζ − 1) ∑_a p_a H(P(· | a)))`,

with `I(p)` the mutual information between plan and outcome and `H` the entropy, in bits. The second
term is the uncertainty about the outcome that is left once the plan is known.

**For a situation** (`regKlyubin ζ r`) the entropy is taken relative to the volumes, and the mean
delay is charged:

`max_p (I(p) + ∑_a p_a c_a)`,
`c_a = (ζ − 1) ∑_y P(y | a) log₂ (P(y | a) / v_y) − ζ r log₂ e · ∑_y P(y | a) d_y`.

With all volumes 1 and all delays 0 this is the first formula (`regKlyubin_unit`), and with `ζ = 1`,
`r = 0` it is `klyubin` (`regKlyubin_one`). Thanks to the volumes the number stays if an outcome is
split into parts that share its volume and its chances in the same proportion. The formula for a
menu does not have this property: for `ζ > 1`, to merge two equally likely outcomes of a single
plan raises it from `−(ζ − 1)` to 0 (`not_unsteered_menuVersion`).

**Compared with `I_h`:**

* **`regKlyubinEmpowerment_le`.** `E^ζ ≤ log₂ ∑_y (max_a P(y | a))^ζ` for every menu and every
  `ζ ≥ 0`. The right side is `ζ I_h` for volumes 1 and `r = 0`. For `ζ ≥ 1` this is the inequality
  of Proposition 3 of Heitzig and Potham (2026; https://arxiv.org/abs/2608.08240), whose goals are
  the single outcomes and whose individual power has no factor `1/ζ`.
* **`regKlyubin_le`.** `regKlyubin ζ r S ≤ ζ · power ζ r S` for every situation, `ζ > 0` and real
  `r`.
* **`regKlyubin_eq_of_certain`.** The two sides are equal if every plan leads to one outcome for
  sure.
* **The range.** For menus with `k` outcomes and `ζ ≥ 1`, both sides of the first inequality lie
  between `−(ζ − 1) log₂ k` and `log₂ k`, and both reach both ends: the lower one with a single plan
  that leaves everything to an even lot, the upper one with a free choice among `k` sure outcomes
  (`regKlyubinEmpowerment_ge`, `logb_sum_reach_le`, `…_even`, `…_pickOne`). For `ζ = 2` this is the
  range `[−log₂ k, log₂ k]` that the appendix of that paper names.

## 9. One axiom apart: `ζ I_h` and `E^ζ`

Read `N = 2^X` as a number of options. Five axioms hold for both metrics, `ζ · power ζ r` and
`regKlyubin ζ r`, for all `ζ ≥ 1` and `r ≥ 0` (`OptionAxioms`; `optionAxioms_regKlyubin`,
`optionsMean_iff`): `AxiomUnsteered`, `AxiomMorePlans`, `AxiomOneAfterOther`, `AxiomOutOfReach`, and

* `AxiomOptionsAdd`: over the choice between two separate situations the numbers of options add up,
  `N (S.choice T) = N S + N T`.

What is left open is how options are counted after a lot that is seen, that is, before the person
knows what they will be able to choose from:

| Axiom | After the lot | With the five axioms, holds exactly for |
|---|---|---|
| `AxiomSeenLotOptions` | the arithmetic mean, `N (lot γ S) = ∑_c γ_c N (S_c)` | `ζ · power ζ r` with `ζ ≥ 1`, `r ≥ 0` (**`optionsMean_iff`**) |
| `AxiomSeenLotBits` | the geometric mean, `X (lot γ S) = ∑_c γ_c X (S_c)` | `regKlyubin ζ r` with `ζ ≥ 1`, `r ≥ 0` (**`regAxioms_iff`**) |

In the second case `AxiomOutOfReach` follows from the others and is not asked for (`RegAxioms`). The
metric fixes the two numbers (`existsUnique_regKlyubin`). No metric that meets the five axioms
takes both means (`not_both_means`).

The factor `ζ` is a matter of the unit: here the free choice between two sure outcomes of volume 1
is worth one bit; in the list of Section 4 it is the loss through a lot in the place of a choice.

**A fair lot in the place of a choice.** It always costs `ζ · power ζ r` the amount `ζ`
(`options_coin`). It costs `regKlyubin ζ r` at least `ζ`, and exactly `ζ` only if both situations
have the same value (`regKlyubin_coin_le`, `regKlyubin_coin_eq_iff`). As for `E`, no metric that
orders the situations as `regKlyubin ζ r` does loses the same through every such lot
(`not_lotLoss_of_regOrder`); the two examples of Section 6 show it, since without chance all these
metrics count sure outcomes.

**Means of the orders between.** For a number `β` with `0 < β < 1`, the axiom `AxiomSeenLotMean β`
asks for the mean of order `β` of the numbers of options after a lot that is seen:

`2^(β X (lot γ S)) = ∑_c γ_c 2^(β X (S_c))`.

Together with the five axioms it holds exactly for `betweenPower β ζ r` with `ζ ≥ 1`, `r ≥ 0`
(`betweenPower_axioms`, **`betweenPower_unique`**). With `u_y = v_y^(1−ζ) e^(−ζ r d_y)` this metric
is

`X = (1/β) log₂ max_p ∑_y u_y^β (∑_a p_a P(y | a)^((1 + (ζ−1) β)/(1 − β)))^(1 − β)`,

the greatest value over the laws `p` on the plans. These metrics lie between the two others:

* **The order.** `betweenPower β ζ r` does not fall if `β` grows (`betweenPower_mono`), and
  `regKlyubin ζ r ≤ betweenPower β ζ r ≤ ζ · power ζ r` (`regKlyubin_le_betweenPower`,
  `betweenPower_le_power`).
* **The ends.** The left side is the limit for `β → 0` and the right side the limit for `β → 1`
  (`betweenPower_zero`, `tendsto_betweenPower_one`).
* **Sure outcomes.** One sure outcome of volume `v` after the delay `d` has the same value for all
  `β`, `−(ζ − 1) log₂ v − ζ r log₂ e · d` (`betweenPower_sure`).
* **Three numbers.** `familyPower β ζ r` joins the family and its two ends, `0 ≤ β ≤ 1`. The metric
  fixes `β`, `ζ` and `r` (`family_numbers`).
* **Which orders are possible.** Every metric that meets the five axioms and takes some mean after a
  lot that is seen (`AxiomSeenLot`) takes it in bits or with an order `β ≤ 1` (`seenLot_form`,
  `order_le_one`). It has at most one positive order, and none if it takes the mean in bits
  (`order_unique`, `not_mean_of_bits`).
  Orders below 0 are excluded by `AxiomLotNoGain`: to draw a lot that is seen does not raise the
  metric on average, `∑_c γ_c X(S_c) ≤ X(lot γ S)` (`bits_or_mean`). The whole family meets it
  (`familyPower_axioms`). For `β > 0` the mean after the draw is even less than the value before,
  unless all results of the lot are worth the same (`familyPower_drawn_lt_iff`, `LotStrict.lean`);
  for `β = 0` the two are always equal.
* **One list for all three numbers** (**`family_iff`**). So the five axioms, `AxiomSeenLot` and
  `AxiomLotNoGain` hold exactly for `familyPower β ζ r` with `0 ≤ β ≤ 1`, `ζ ≥ 1` and `r ≥ 0`.
* **Orders below 0** (`Trial/GoalFree/EveryOrderIff.lean`). Without `AxiomLotNoGain` there are
  further metrics, those with `β < 0`. They have the formula above with the least value over `p` in
  the place of the greatest: `lowPower β ζ r`, with `1 + (ζ − 1) β > 0` (`lowPower_axioms`). Write
  `powerOfOrder β ζ r` for this metric if `β < 0`, and for `familyPower β ζ r` if `0 ≤ β ≤ 1`.
  * **`everyOrder_iff`.** The five axioms and `AxiomSeenLot` hold, and the chances of the outcomes
    matter, exactly for `powerOfOrder β ζ r` with `β ≤ 1`, `ζ ≥ 1`, `r ≥ 0` and `1 + (ζ − 1) β > 0`.
    The metric fixes the three numbers (`everyOrder_numbers`).
  * **When the chances do not matter** (`onlyPossible_iff`). `AxiomOnlyPossible` says that power
    stays the same when the chances change, as long as the same outcomes are possible under each
    plan. Among the metrics that meet the five axioms and `AxiomSeenLot` it holds exactly for those
    with an order `β < 0` for which a sure outcome of volume 2 is worth `1/β` bits, so that
    `1 + (ζ − 1) β = 0`. For the others `1 + (ζ − 1) β > 0` (`SureForm.mul_order_le_one`).
  * **What a lot does** (`seen_lot_raises`, `Trial/GoalFree/LowPowerLots.lean`). With `β < 0` the
    mean after the draw is at least the value before, `X(lot γ S) ≤ ∑_c γ_c X(S_c)`. The two are
    equal only if all results of the lot are worth the same. This is the reverse of
    `AxiomLotNoGain`.
  * **These metrics lie between two** (`Trial/GoalFree/OnlyPossible*.lean`). Fix `β < 0` and
    `r ≥ 0`, and let `ζ = 1 − 1/β`. Two of the metrics are `(1/β) log₂` of a least sum
    `∑_y u_y^β b_y^(1 − β)` over weights `b_y ≥ 0` on the outcomes:
    * for `leastPossible`, a plan is drawn at random, and `b_y` is at least the chance that the
      drawn plan is one of those that can lead to `y`;
    * for `mostPossible`, the weights add up to at least 1 on every set of outcomes that each plan
      can hit.

    Every metric for which only what is possible counts, with this `β` and this `r`, lies between
    these two in every situation (**`onlyPossible_range`**). The two agree on sure outcomes, but not
    everywhere (`two_onlyPossible`). With three outcomes of volume 1 and three plans, each of which
    can reach another pair of them, the first least sum is at least `3 (2/3)^(1 − β)`
    (`plan_threeWays`) and the second at most `3 (1/2)^(1 − β)` (`block_threeWays`). The first
    metric is the limit of `lowPower β ζ' r'` for `ζ' → ζ` from below, with `ζ' r' = ζ r`
    (`leastPossible_limit`).
  * **All values between the two are taken** (`Trial/GoalFree/OnlyPossibleValues.lean`). For each
    number `p ≥ 1` there is a further metric of this kind, `betweenPossible p`. Let each outcome `y`
    have a cost `d_y ≥ 0`, and let a plan cost `(∑_y d_y^p)^(1/p)`, summed over the outcomes that it
    can lead to. Weights are admissible if for all costs some plan costs at most `∑_y b_y d_y`. For
    `p = 1` the metric is `leastPossible` (`betweenPossible_one`). With a greater `p` the power is
    not smaller; it is continuous in `p`, and it tends to `mostPossible`
    (`betweenPossible_tendsto`). So in each situation the powers of all metrics of this kind are
    exactly the numbers between the two bounds (**`onlyPossible_values`**).
  * **But this family does not contain all of them** (**`onlyPossible_others`**,
    `Trial/GoalFree/OnlyPossibleOther.lean`). A second family, `mixedPossible q` for `q ≥ 1`, takes
    the weights that are at least a mean of weights `d` whose powers `d_y^q` add up to at least 1 on
    every set of outcomes that each plan can hit. For `q = 3/2` its metric is not in the first
    family. The metrics of this kind are not even ordered: there are two of them, each of which
    gives more power than the other in some situation (`onlyPossible_incomparable`).
  * **So the metrics are known up to this one gap** (`optionMetrics_cases`): a metric that meets the
    five axioms and `AxiomSeenLot` is `powerOfOrder β ζ r` for three numbers, or it lies between
    `leastPossible` and `mostPossible` for some `β < 0` and `r ≥ 0`. New on main:
    `Trial/GoalFree/OnlyPossibleMixedEndpoint.lean` — the second family collapses at its end
    (`mixedPossible_one`: `mixedPossible 1 = mostPossible`); `OnlyPossibleWeightAxioms.lean` —
    `PlanRealizable` forces `leastPossible` (`WeightRule.eq_leastPossible_of_planRealizable`) and
    `BlockComplete` forces `mostPossible` (`WeightRule.eq_mostPossible_of_blockComplete`);
    `OnlyPossibleDouble.lean` — doubling outcomes changes no `weightPower` metric
    (`WeightRule.weightPower_outcomeDouble`, and the four instances); `OnlyPossibleBoundary.lean`
    — direct substitution of the boundary parameters in `lowPower` is at most `leastPossible`
    and not an `OnlyPossibleMetric` (`lowPowerBoundaryOfOrder_le_leastPossible`,
    `not_onlyPossibleMetric_lowPowerBoundaryOfOrder`); `OnlyPossiblePlanBlock.lean` — drawn plans
    give block weights (`planWeights_block`). Further: `OnlyPossibleUpward.lean` — every weight
    rule has a nonnegative upward-closed representative with the same metric
    (`WeightRule.upWeights`, `WeightRule.exists_upWeights_onlyPossibleMetric`);
    `OnlyPossibleBinary.lean` — with at most two outcomes `PlanWeights ↔ BlockWeights`
    (`planWeights_iff_blockWeights_of_card_le_two`), so least and greatest coincide and every
    metric of the class takes that value (`onlyPossible_binary_unique`); `OnlyPossibleTimeScale.lean`
    — delay scaling normalises the delay rate (`onlyPossibleMetric_normalize_rate_iff`,
    `leastPossible_timeScale` and the three siblings). Further: `OnlyPossibleMono.lean` — the mixed
    family is antitone in its exponent (`rootWeights_block_of_le`, `mixedWeights_block_of_le`,
    `mixedPossible_of_le`, `mixedPossible_le_mostPossible`, with the two-sided comparisons
    `weightPower_plan_le_mixedWeights_block`, `weightPower_mixedWeights_block_le_plan`);
    `OnlyPossibleBlocks.lean` — the blocks of `threeWays` are the sets of at least two outcomes
    (`blocks_threeWays_iff_two_le_card`, `blockWeights_threeWays_iff`, `rootWeights_block_threeWays_iff`).
    `OnlyPossibleComparisons.lean` — on `threeWays` the two families reach opposite endpoints: the
    exact losses are `3·(1/2)^(1+ρ)` for `CostWeights 2` and `3·(2/3)^(1+ρ)` for `MixedWeights
    BlockWeights 2`, so `betweenPossible 2 = mostPossible` (`betweenPossible_two_threeWays`),
    `mixedPossible 2 = leastPossible` (`mixedPossible_two_threeWays`), strictly
    `mixedPossible 2 < betweenPossible 2` (`mixedPossible_two_lt_betweenPossible_two_threeWays`),
    and `betweenPossible 1 < mixedPossible (3/2) ≤ betweenPossible 2`.
* **An inequality is enough for `β = 1`** (`options_noGain_iff`). If in addition the *number of
  options* does not rise on average when a lot is drawn, `∑_c γ_c 2^(X(S_c)) ≤ 2^(X(lot γ S))`
  (`AxiomLotNoGainOptions`), then only `ζ · power ζ r` is left.
* **A coin that costs at least the unit** (`Trial/GoalFree/VersionsCoinAtLeast.lean`). For Klyubin's
  empowerment a fair coin in the place of a choice costs at least one bit, and exactly one only
  between two situations that are equally good (Section 6). Take this as an axiom, with the unit
  `u > 0` left open (`AxiomCoinAtLeast`). In the family it holds exactly for `β < 1`, and then
  `u = ζ` (`familyPower_coinAtLeast_iff`); that a coin always costs the same, `AxiomLotLoss`, holds
  there exactly for `β = 1` (`familyPower_lotLoss_iff`). So the list of `family_iff` with this axiom
  added holds exactly for the metrics with `β < 1` (`coinAtLeast_family_iff`).
* **Another way to join the two ends** (`mixPower`, `Trial/GoalFree/VersionsMix*.lean`):
  `l ζ power ζ r + (1 − l) regKlyubin ζ r` with a fixed weight `0 < l < 1`. For `ζ ≥ 1` and `r ≥ 0`
  it meets the axioms that ask for an inequality or for a sum: unsteered, more plans, out of reach,
  one after the other, and `AxiomLotNoGain` (`mixPower_meets`). But no scale describes what it does
  after a seen lot, options do not add up, and a coin can cost exactly `ζ` also between two
  situations that are not equally good (`not_seenLot_mixPower`, `not_optionsAdd_mixPower`,
  `mixPower_coin_example`).

**Other chances at a price** (`Bent.lean`, `BetweenBent.lean`). Suppose that a person may count
with other chances `Q(y | a)` in the place of the true ones. Nothing impossible may become possible,
and each bit by which `Q` stands out against `P` costs `κ` bits: to `∑_a p_a c_a` in Section 8,
taken with `Q`, comes the term `−κ ∑_a p_a ∑_y Q(y | a) log₂ (Q(y | a) / P(y | a))`.

* **`familyPower_bent`.** For `κ = ζ − 1 + 1/β`, with `0 < β ≤ 1`, `ζ ≥ 1` and any real `r`, the
  greatest value over all `Q` and `p` is the metric of the family with the number `β`. So `β` can be
  read as a price for luck. The price falls to `ζ` when `β` rises to 1, and there the metric is
  `ζ · power ζ r` (`power_bent`, for all `ζ > 0`). For `β → 0` it grows without bound, and the
  metric tends to `regKlyubin ζ r`, for which no change is allowed.
* **`price_iff`.** Let `ζ ≥ 1` and `r ≥ 0`. The least upper bound of the values at the price `κ` is
  a metric that meets the axioms shared by the family (the first four of Section 4) iff `κ ≥ ζ`. At
  a lower price a change of the outcome that nobody steers can raise it (`price_ge`). Take two plans
  with the same sure outcome, which are worth 0 bits, and let a fair coin split the outcome
  afterwards. Each plan can then count with one side of the coin, and this is worth `ζ − κ` bits.

So `ζ I_h` counts as if luck could be had for `ζ` bits per bit, and `E^ζ` as if it could not be had
at any price. An example (`Trial/GoalFree/HitOrMiss.lean`): each of 1024 plans hits a target of its
own with the chance 1/8, and otherwise fails, all failures being the same outcome. Then
`E = 10/8 = 1.25`, and `I_h` for `ζ = 1`, `r = 0` is `log₂ (1024/8 + 7/8) = 7.0`: a free choice
among 1024 targets is worth 10 bits, and to count on a hit costs 3 (`hitOrMiss_numbers`). Both
numbers follow from the axioms alone. So does the one of the metrics between: with the order `β` it
is `(1/β) log₂ (1024^β/8 + 7/8)`, for example 2.65, 4.57 and 6.07 bits for `β = 1/4`, `1/2` and
`3/4` (`hitOrMiss_mean`; the numbers: `Remarks.hitOrMiss_rounded` in
`Trial/GoalFree/RemarksPlans.lean`).

## 10. Several rounds

`courses T` is the situation of a play `T` over several rounds in which the person may stop at every
place, as in the published note. All results are in `RoundsCapacity.lean`.

* **`regKlyubin_courses_le`.** For every play, `E^ζ` is at most `log₂` of the note's count `V`.
* **`regKlyubin_eq_of_sure`.** Without chance the two are equal.
* **Two recursions that differ in one mean** (`regKlyubin_courses`, `count_tells`). If every
  waypoint records the person's own act, then `E^ζ = log₂ N` and `ζ I_h = log₂ V` with

  `N = 1 + ∑_a ∏_y (g_ay N_y)^P(y|a)` and `V = 1 + ∑_a ∑_y P(y | a) g_ay V_y`,

  with the same factor `g_ay = (P(y | a) / v_y)^(ζ−1) e^(−ζ r d_y)`, and with `N_y`, `V_y` for the
  numbers after the waypoint `y`. The 1 is for "stop here". Over the chance move, `N` takes the
  geometric mean and `V` the arithmetic mean.
* Two remarks (`Trial/GoalFree/RemarksPlans.lean`). In a play in which nothing more or three acts
  are open, each with the chance 1/2, `N = 3` and `V = 3.5` (`Remarks.coin_counts`). And `log₂ N`
  obeys the recursion for the greatest value of causal entropy plus reward: each act has the reward
  `∑_y P(y | a) log₂ g_ay`, to which the mean of the later values is added, and the acts are joined
  by a soft maximum (`.bitsCount_soft`).
* **A discount for each round, without "stop here"** (`roundsCapacity ζ r γ`): 0 at the end, and
  before it `max_p (I(p) + ∑_a p_a (c_a + γ ∑_y P(y | a) E_y))`. For volumes 1 and delays 0, `c_a`
  is minus `ζ − 1` times the entropy of the waypoint given the act. **`roundsCapacity_le`**: for
  `0 ≤ γ ≤ 1` and `ζ ≥ 0` this is at most `log₂ V`, whatever the number of rounds. With `γ = 1` it
  is the regularised version of whole courses to the end (`roundsCapacity_one`). This recursion is
  the metric of Conjecture 1 of Heitzig and Potham (2026), which expects such an inequality for a
  suitable set of goals. The theorem gives one for plays that end: the goals are the courses of play
  up to a stop.

The count `V` has one term for each course up to a stop. This matters: with one term for each state
in the place of one for each course, the last inequality fails if courses can merge. With `n` rounds
of two sure options each, where the same two states follow after both, the recursion with `γ = 1`
gives `n` bits, and there are only `2n + 1` states. So for `n ≥ 3` the capacity is greater than
`log₂` of the count of states (`Remarks.states_too_few`). The same can happen if only the chances of
the goals are discounted, and the information about the next state is not: with one such round this
is so exactly for `γ < 1/2` (`.waits_only_for_goals`).

**Acts fixed in advance, and the end alone** **[Lean]** (`Trial/GoalFree/VersionsActsFixed.lean`,
`VersionsEndState*.lean`). A plan is a strategy here, and an outcome is a whole course. Suppose that
every round offers the same acts, and that a person fixes all of them before the play begins
(`actsFixed`). `I_h` then stays the same (`power_actsFixed`). Klyubin's empowerment can only fall
(`actsFixed_le`), and in an example it does, from `(log₂ 3 + 1)/2` to `log₂ (1 + √2)`
(`klyubin_actsFixed_lt`). If only the state at the end is read (`endMenu`), it can only fall, too
(`klyubin_endMenu_le`): where the state is the last act, whole courses of `n` rounds give `n` bits
and the last state one bit (`klyubin_echo`, `klyubin_echo_end`). Both changes together give the
definition of Klyubin, Polani and Nehaniv (2005): the capacity from the sequences of `n` acts to the
state after `n` steps (`openLoop`, `klyubin_openLoop`). In a further example with two rounds this is
0 bits, while strategies give one bit in the last state (`klyubin_lamp_openLoop`,
`klyubin_lamp_end`).

## 11. How well the outcome predicts the goal

Ruiz-Serra, Gavenčiak and Heitzig (2026, https://arxiv.org/abs/2611.07247) compare `E` with what an
observer learns about a person's goal. Their inequalities are proved in Lean in their own
development, a copy of which is in this repository (`RevealingGoals/`, `notes/revealing-goals.md`):
the chain `Game.bridge_chain`, the floor for overlapping goals `Game.sat_floor`, and the two
constructions that refute a converse. `Revelation.lean` and `Floor.lean` state the comparison for
situations, where it meets `I_h` and `E^ζ`.

A person has one of finitely many goals, and draws a plan with chances that depend on the goal.
`goalInfo` is the mutual information between the goal and the outcome: how well the outcome predicts
the goal. In a play over several rounds the plans are whole policies.

* **`floor_le_goalInfo`.** There are `N ≥ 2` equally likely goals, each a set of outcomes, and no
  outcome belongs to two of them. With `c_g` for the chance to attain the goal `g` if it is pursued,
  and for every `ζ ≥ 1`:

  `log₂ N − f(min(1 − (∑_g c_g^ζ) / N, 1 − 1 / N)) ≤ goalInfo`,

  with Fano's function `f(x) = −(1 − x) log₂ (1 − x) − x log₂ (x / (N − 1))`. It grows from 0 at
  `x = 0` to `log₂ N` at `x = 1 − 1 / N`.
* **`goalInfo_le_info`, `goalInfo_le`.** `goalInfo ≤ I(plan; outcome) ≤ E`, whatever the goals are
  and however they are pursued. The first difference is what the outcome tells about the plan once
  the goal is known (`goalInfo_split`).
* **Goals that overlap** (`Trial/GoalFree/VersionsOverlap*.lean`). Let there be `N` equally likely
  goals, and let each outcome lie in at most `k < N` of them. If the mean capability `c` is at least
  `k/N`, then `d(c ‖ k/N) ≤ goalInfo ≤ E`, where
  `d(c ‖ t) = c log₂ (c/t) + (1 − c) log₂ ((1 − c)/(1 − t))` is the relative entropy of two coins
  (`coinBits`; `coinBits_le_goalInfo_even`, `coinBits_le_klyubin`). It is at least `c log₂ (N/k)`
  minus the entropy of a coin with the chance `c` (`le_coinBits`). The bound cannot be improved: it
  is reached for all such numbers (`exists_goalInfo_eq`).
* **`goalInfo_sub_le`, `exists_goalInfo_sub_eq`.** For volumes 1 and no delays, `E^ζ` is the
  greatest value, over all goals and ways to pursue them, of `goalInfo − (ζ − 1) H(outcome | goal)`:
  how well the outcome predicts the goal, minus `ζ − 1` times how badly the goal predicts the
  outcome.

**From both sides.** If every outcome is a goal and is pursued with the plan that is the surest for
it, the same estimate gives a lower bound of `E^ζ`:

* **`regKlyubinEmpowerment_between`.** For a menu with `N ≥ 2` outcomes, `ζ ≥ 1` and
  `V = ∑_y m_y^ζ = 2^(ζ I_h)`:

  `log₂ N − ζ f(min(1 − V / N, 1 − 1 / N)) ≤ E^ζ ≤ log₂ V`.

* **`regKlyubinEmpowerment_aim`.** With the mean chance to miss, `e = 1 − (∑_y m_y) / N`, in the
  place of `1 − V / N` the lower bound is attained: by a menu with a plan for each outcome that hits
  it with the chance `1 − e` and misses it evenly.
* **`sub_regKlyubin_le`.** With volumes and delays, `ζ I_h − E^ζ ≤ ζ f(e) + e Δ`. Here `e` is the
  mean chance to miss, with the outcomes weighted by `v_y^(1−ζ) e^(−ζ r d_y)`, and `Δ` is the
  greatest difference between the logarithms of two weights.

**The play of the paper** (`RevealingPlay.lean`, `RevealingGame.lean`). In the paper a play has `T`
rounds, and each act may depend on all acts and states before it. The capacity there, `empow κ s T`
in `RevealingGoals/`, is the greatest directed information from the acts to the states over all ways
to draw the acts at random. Here a play is one situation, whose plans are policies and whose
outcomes are the courses of the states.

* **`empow_eq_klyubin`.** The two agree: `empow κ s T` is `E` of that situation, for every channel
  `κ`, first state `s` and number of rounds `T`. So it makes no difference whether each act is drawn
  when it is due, or a plan for the whole play at the start.
* **`game_chain`.** The chain of the paper therefore ends in the metrics of this note, for each of
  its games with equally likely, disjoint goals: floor ≤ revelation ≤ directed information ≤ `E` of
  the play ≤ `I_h` of the play for `ζ = 1`, `r = 0`, with every course of the states as a goal.

**Its individual power** (`RevealingPower.lean`). The paper measures the individual power of a
person who pursues the goal `g` with the policy `π_g` by `log₂ ∑_g C_g^ζ`. The capability `C_g` is
the mean of `γ^τ` on the event that the course is in the goal `g`, and `τ` is the first time at
which the course so far makes this certain. For goals of the kind "reach the set `S_g` before the
play stops" it is the time at which the set is reached. Now take as the outcome *which goal is
attained, and when this is certain*, with the volume 1 for each goal, and all policies as plans.
This is a prospect in the sense of Section 15 (`goalOutlook`). With `r = −log γ`, `C_g` is the
discounted chance of its outcome `g` under the plan `π_g` (`capability_eq_meanDisc`). Goals are
disjoint sets of courses, and some goal can be attained.

* **`indPower_le`, `exists_indPower_eq`.** The individual power of the paper is at most `ζ ·
  prospectPower ζ r` of this prospect, whatever way each goal is pursued. For some choice of one
  policy for each goal the two are equal, for every `ζ > 0` at once.
* **`indPower_of_axioms`.** So let `X` be any metric that meets the five axioms on prospects. Then
  there are numbers `ζ ≥ 1` and `r ≥ 0` such that, in every play and for all such goals, `ζ · X` is
  the greatest individual power of the paper over all ways to pursue the goals.
* **`power_chain`.** If `N` equally likely goals are pursued in these best ways, the chain of the
  paper starts from the metric, for `ζ ≥ 1` and `r ≥ 0`. With `x = ζ · prospectPower ζ r` and
  Fano's function `f` from above,
  `log₂ N − f(min(1 − 2^x / N, 1 − 1 / N)) ≤ revelation ≤ directed information ≤ E` of the
  play.

The lower bounds of `E^ζ` above need that every outcome is a goal. A high `E` alone says neither
that the goals of a given person show in the outcome, nor that they are attained: see the
constructions `CapSep.capacity_without_revelation` and `ScrGame.no_converse_game` in
`RevealingGoals/`.

## 12. What cannot be left out

For each axiom of the list of Section 4, a metric that meets the other four and not this one:

| Left out | The metric | Lean |
|---|---|---|
| 1 `AxiomUnsteered` | `power ζ 0` with `0 < ζ < 1` | `unsteered_needed` |
| 2 `AxiomMorePlans` | `meanPower ζ r`: in the place of the greatest chance `m_y`, the mean of the chances of `y` over the plans that can bring it about at all | `morePlans_needed` |
| 3 `AxiomOneAfterOther` | `power ζ r + 1` | `oneAfterOther_needed` |
| 4 `AxiomSeenLot` | `log₂ max_y e^(−r d_y) m_y / v_y`, the limit of `power ζ r` for `ζ → ∞`; after a seen lot it takes the greatest value | `seenLot_needed`, `tendsto_power_greatestRate` |
| 5 `AxiomLotForChoice` | `klyubin` | `lotForChoice_needed` |

For the list of Section 7:

| Left out | The metric | Lean |
|---|---|---|
| `AxiomOneAfterOther` | `planGap`, the greatest distance between two plans | `bits_after_needed` |
| `AxiomSeenLotBits` | `power 1 0` | `bits_seenLot_needed` |
| `AxiomMenuOnly` | `klyubin` minus the least mean delay of a plan | `bits_menuOnly_needed` |
| `AxiomOneBit` | `2 · klyubin` | `bits_oneBit_needed` |
| `AxiomUnsteered` | `entropyMean`, the mean of `E^0` and `E^2`, both with volumes 1 | `bits_unsteered_needed` |
| `AxiomMorePlans` | `evenInfo`, the information between plan and outcome if all plans are equally likely | `bits_morePlans_needed` |

So none of the six can be left out (`bits_all_needed`, `BitsNeededPlans.lean`).

For the two lists of Section 9:

| Left out | The metric | Lean |
|---|---|---|
| `AxiomUnsteered`, geometric mean | `regKlyubin ζ r` with `0 ≤ ζ < 1`; for `ζ = 0`, `r = 0` the greatest entropy of the outcome, relative to the volumes | `regUnsteered_needed` |
| `AxiomOptionsAdd`, geometric mean | `2 · klyubin`; and, if one bit for the free choice between two sure outcomes is asked for too, the mean of two regularised versions with different numbers | `optionsAdd_needed`, `regOptionsAdd_needed` |
| `AxiomOutOfReach`, arithmetic mean | `log₂` of the total volume of all outcomes | `outOfReach_needed` |
| the axiom on the mean, either list | the metric of the other list | `not_seenLotOptions_regKlyubin`, `not_seenLotBits_options` |

Whether the remaining axioms of Section 9 can be left out is not examined.

**Random times.** The theorem `hier_iff` at the end of Section 15 has a list of seventeen axioms
(`HierAxioms`): five on prospects for one human alone, four on groups, and eight on the rule `R` for
one move, whose time `D` may have any law. The last eight are (L1) to (L4), (L5′) and (L6) of
`notes/weighted-metric.md`, Section 6, and one more, here called (L7): only the joint law of the
time `D` and of the later long-term power `L′` counts. With the four clauses of (L2) these are
twenty conditions. Three of them follow from the others, and the remaining seventeen say the same as
the whole list (`hierAxioms_iff_short`):

* *The powers of two unrelated prospects add up* (`AxiomOneAfterOther`). This follows from
  `AxiomPeopleAlike`, as in Section 14.
* *A power that never changes is its own long-term power, up to one constant* (L5′). This follows
  from the other axioms on a move (`LowAxiomsShort.steady`). If all times are sure it does not: a
  sum over time without a discount meets the others (`sumRule_holds`). But a random time can have an
  infinite mean, and then this sum would be infinite. (L5) itself, without the constant, does not
  follow (`rand_steady_needed`).
* *Two chance moves without a wait are one*, the first clause of (L2). This, too, follows from the
  other axioms on a move (`twoChances_of_rest`), and does not if all times are sure
  (`onlyFails_twoChances`). The reason: a lot over random times is a random time. So by (L7) and the
  clause on chance before a wait, a lot over values that waits lead to can be replaced by one wait.
  By (L2) to (L4) and (L7), waits before one and the same later value can lead to any finitely many
  values, up to a common shift.

None of the seventeen can be left out. For each there are a value `Φ` of groups and a rule `R` that
meet the other sixteen and not this one (`hierClause_needed`). They belong to a power metric on
hierarchies whose values they determine. If the robot has an action at all, these are the values of
the published note for no choice of the six numbers with `ζ ≥ 1` (`hier_needed`). In the table, `X`
is the metric for one human alone and `P` the present power.

| Left out | The example | Lean |
|---|---|---|
| `AxiomUnsteered` | `X = prospectPower ζ r` with `0 < ζ < 1` | `Prospect.unsteered_needed` |
| `AxiomMorePlans` | `prospectPower ζ r`, `r > 0`, with another weight of a time: if the outcome comes with the chance `q`, then `q · E[e^(−r D) ∣ it comes]²` in the place of `q · E[e^(−r D) ∣ it comes]` | `Prospect.morePlans_needed` |
| `AxiomSeenLot` | the mean of `prospectPower 1 r` and `prospectPower 2 r` | `Prospect.seenLot_needed` |
| `AxiomLotForChoice` | `2 · prospectPower ζ r` | `Prospect.lotForChoice_needed` |
| `AxiomPeopleSplit` | the form of Section 14 without the numbers `w`: it counts players and not humans | `people_split_needed` |
| `AxiomPeopleSeparable` | that form with the number of humans as its exponent `ξ` | `people_separable_needed` |
| `AxiomPeopleAlike` | that form with sums of `2^(−X) + 4^(−X)` in the place of `2^(−ξ X)` | `people_alike_needed` |
| `AxiomPeopleNoComp` | that form with `ξ = −1` | `people_noComp_needed` |
| (L1) no time, no power | an average centred at the present power: `P + arsinh(E[e^(−D) sinh(L′ − P)])` | `rand_noTime_needed` |
| (L2) cut of a wait | the discount `(E[e^(−D)] + E[e^(−2 D)]) / 2` | `rand_cutWait_needed` |
| (L2) chance before a wait | the mean discount taken apart: `2^(−L) = E[1 − e^(−D)] 2^(−P) + E[e^(−D)] E[2^(−L′)]` | `rand_chanceBefore_needed` |
| (L2) chance after a wait | the rate 1 for a later value above `P`, and the rate 2 for any other one | `rand_chanceAfter_needed` |
| (L3) common shift | averages of `2^(−x) + 4^(−x)` in the place of `2^(−η x)` | `rand_shift_needed` |
| (L4) later power | only what comes at once counts: the discount is the chance of `D = 0` | `rand_monoLater_needed` |
| (L4) present power | only the end counts: the discount is 1 | `rand_monoPower_needed` |
| (L6) no compensation | discounted sums of power: `E[(1 − e^(−D)) P + e^(−D) L′]` | `rand_noComp_needed` |
| (L7) only the joint law | the product of two discounts, `E[e^(−D)] · E[e^(−2 D)]` | `rand_lawOnly_needed` |

## 13. Further axioms

All verdicts are proved, for `ζ > 0` (`Differences.lean`, `RegularisedMore.lean`, and
`power_menuOnly_iff` in `Unique.lean`).

| Axiom | In words | `power ζ r` | `regKlyubin ζ r` | `klyubin` |
|---|---|---|---|---|
| `AxiomSmallTarget` | A sure outcome of smaller volume gives more power. | exactly for `ζ > 1` | exactly for `ζ > 1` | fails |
| `AxiomSooner` | A sure outcome that comes later gives less power. | exactly for `r > 0` | exactly for `r > 0` | fails |
| `AxiomNoChoice` | With one plan only, power is 0. | exactly for `ζ = 1`, `r = 0` | exactly for `ζ = 1`, `r = 0` | holds |
| `AxiomMenuOnly` | Volumes and delays do not matter. | exactly for `ζ = 1`, `r = 0` | exactly for `ζ = 1`, `r = 0` | holds |
| `AxiomPlanBound` | Power is at most `log₂` of the number of plans. | exactly for `ζ = 1`, `r ≥ 0` | exactly for `ζ = 1`, `r ≥ 0` | holds |
| `AxiomPlanBoundLarge` | The same, if every volume is at least 1. | exactly for `ζ ≥ 1`, `r ≥ 0` | exactly for `ζ ≥ 1`, `r ≥ 0` | holds |
| `AxiomNowhereBest` | A further plan that is for no outcome the surest way to bring it about changes nothing. | holds | fails | fails: 1/2 rises to `log₂ (3/2)` in the example `twoOfThree` |
| `AxiomSeenLotBits` | After a lot that is seen, power is the mean of the powers, in bits. | fails | holds | holds |
| `AxiomLosesHalf` | If with chance one half nothing comes of the plan, power is halved. | fails | among `ζ ≥ 1`, `r ≥ 0` exactly for `ζ = 1`, `r = 0` | holds |
| `AxiomRough K`, for some `K` | If every chance is right up to the factor `2^ε`, power is wrong by at most `K ε` bits. | holds, with `K = 1` | fails | fails |

What `power ζ r` reads of a menu is the greatest chance of each outcome, and nothing else
(`best_chance`); this is the row on `AxiomNowhereBest` in another form. `E` reads how different the
laws of the plans are from each other: with one plan only there is no difference, and `E` is 0.
`E^ζ` with `ζ > 1` reads in addition, as `I_h` does, how sure a plan is of its outcome. With volumes
1 and `r = 0`, for example, both are 0 for a single plan with a sure outcome, and negative for a
single plan that leaves the outcome to chance.

**Two axioms in another version** **[Lean]**.

* *Average delays* (`Trial/GoalFree/VersionsMeanTime*.lean`). In `AxiomUnsteered` chance turns
  outcomes into new ones, and a new outcome comes no earlier than any outcome from which it can
  come. Let it come instead after the mean of their delays, weighted by the volumes that they bring
  (`Situation.meanDelay`, `AxiomUnsteeredMean`). Then the five axioms hold exactly for `power ζ 0`
  with `ζ ≥ 1`: no discounting is left (`meanTime_iff`).
* *The better one of two situations* (`Trial/GoalFree/VersionsBetterOne*.lean`). In the list for the
  regularised version (Section 8) let a choice between two separate situations be worth as much as
  the better one, in the place of "options add up" (`AxiomBetterOne`). Then exactly the worth of the
  best plan is left, for `ζ ≥ 1` and `r ≥ 0` (`betterOne_iff`): the greatest `c_a` of Section 8
  (`bestWorth`), without any information between plan and outcome.

**Small errors in the chances** **[Lean]** (`Trial/GoalFree/Rough*.lean`).

*The question.* Two situations have the same outcomes, volumes, delays and plans, and every chance
in the one is right up to the factor `2^ε` in the other: neither is more than `2^ε` times the other.
How far can their powers be apart? The axiom `AxiomRough K` asks for at most `K ε` bits. In the
units in which a free choice between `k` sure outcomes of volume 1 gives `log₂ k` bits:

| metric | least constant `K` | theorem |
|---|---|---|
| of order `β ≠ 0`: `powerOfOrder β ζ r` | `(1 + (ζ − 1)β)/\|β\|`; for `0 < β ≤ 1` this is `ζ − 1 + 1/β` | `errors_isLUB`, `rough_order_iff` |
| `β = 1`: `ζ` times `power ζ r` | `ζ`; for `power ζ r` itself 1 is enough | `rough_power` |
| `β = 0`: Klyubin's empowerment and its regularised versions | none | `errors_not_bdd` |
| those for which only what is possible counts | 0 | `rough_of_onlyPossible` |

* These constants are the least ones for every single `ε > 0`. The test is a situation in which the
  person has, with the chance `c`, a free choice between `k` things, and otherwise one sure outcome
  (`manyCases`). For the mean in bits it is worth `c log₂ k` bits and a part that does not depend on
  `k`. So a small error in `c` costs as much as one likes, if `k` is large. For the other orders an
  error in `c` by a factor changes the number of options by a factor.
* **`roughOrder_iff`.** The five axioms, `AxiomSeenLot` and `AxiomRough K` for some `K` hold, and
  not only what is possible counts, exactly for `powerOfOrder β ζ r` with `β ≤ 1`, `β ≠ 0`, `ζ ≥ 1`,
  `r ≥ 0` and `1 + (ζ − 1) β > 0`. So Klyubin's empowerment and its regularised versions are the
  members of the family that this axiom excludes.
* *Errors in the chances of a seen lot only* (`AxiomLotRough K`). The least constant is `1/|β|`, and
  there is none for `β = 0` (`lotRough_iff`, `not_lotRough_of_bits`). This gives one more list for
  the individual power: the five axioms, `AxiomSeenLot`, `AxiomLotNoGain` and `AxiomLotRough 1` hold
  exactly for `ζ` times `power ζ r`, with `ζ ≥ 1` and `r ≥ 0` (`lotRough_family_iff`).
* *Chance in the wrong place.* If the model puts a little chance on a wrong outcome, no metric with
  the five axioms and `AxiomSeenLot` has a bound that depends only on the amount (`shift_not_bdd`).
  For `β ≥ 0` a little chance of a very rich choice is enough, for `β < 0` a little chance to lose
  one. Bounds for one own action are in `notes/weighted-metric.md`, Section 7.4.

## 14. Several persons, and power over time

So far there was one person. The steps to all persons and to the long run need no goal either
(`People.lean`, `PeopleForm.lean`, `PeopleMetrics.lean`, `Complete.lean`).

**Groups.** A group is a finite list of players whose order does not matter (a multiset). Each
player stands for `w > 0` humans, and each of these humans is in the same situation `S`
(`IsPeople`). A value `Φ` gives a number to each group. Its value for one human alone,
`alone Φ S = Φ {(1, S)}`, is the metric for one person that belongs to it; no other metric is
given beforehand.

| Axiom | In words | As a formula |
|---|---|---|
| `AxiomPeopleSplit` | A player for `w + w'` humans counts as two players in the same situation, for `w` and for `w'` humans. | `Φ (m + {(w + w', S)}) = Φ (m + {(w, S), (w', S)})` |
| `AxiomPeopleSeparable` | One and the same further player does not change the comparison of two groups, whatever their sizes. | `Φ (m + {q}) ≤ Φ (m' + {q})` exactly if `Φ m ≤ Φ m'` |
| `AxiomPeopleAlike` | If afterwards everybody has the same further, unrelated situation `T`, the value rises by the value of `T` for one human alone. | `Φ {(w, S.andThen T)} = Φ {(w, S)} + alone Φ T`, with all players on both sides |
| `AxiomPeopleNoComp` | No compensation: for some group and some further player, no situation of that player makes up for the rest. | `Φ (m + {(w, S)}) ≤ B` for all `S` |

* **`people_form`.** The first three axioms leave exactly the forms
  `Φ(m) = −(1/ξ) log₂ ∑ w 2^(−ξ X(S))` with `X = alone Φ` and a number `ξ ≠ 0`, if `X` takes every
  value from 0 on. The converse holds for every `X` with the third axiom of Section 4
  (`groupPower_axioms`). In particular the situation of a player matters only through the metric
  for one human alone. This is a consequence and not an axiom.
* **`people_iff`.** With the five axioms of Section 4 for one human alone and with "no
  compensation", exactly the power `P` of all of the published note remains, `X = power ζ r` and
  `ξ > 0`. `people_reg_iff` and `people_family_iff` say the same for the lists of `E^ζ` and of the
  family. The numbers are determined (`people_numbers`, `people_family_numbers`).
* **`complete_iff`.** Add the axioms on the rule for one move that gives long-term power from
  present power and later long-term power (`WholeLow.LowAxiomsUnit`; `notes/weighted-metric.md`).
  They name no goal either. Together the axioms hold exactly for the complete metric of the
  published note with `ζ ≥ 1`, one fixed delay for each outcome and a free unit `κ` of long-term
  power (the published note has `κ = 1/ω`). The metric determines the six numbers `ξ`, `ζ`, `r`,
  `η`, `ω`, `κ` (`complete_numbers`). `Future.long_eq` has the note's recursion for a whole play.
* None of the four axioms on groups can be left out (`people_power_needed`), also with the lists of
  `E^ζ` and of the family for one human alone (`people_reg_needed`, `people_family_needed`;
  `PeopleNeededLists.lean`). The third axiom of Section 4 for one human alone follows from
  `AxiomPeopleAlike` (`oneAfterOther_of_alike`).

**Chance for one human, and inequality between humans** (`Veil.lean`). Chances and shares are both
numbers that sum to 1. The axiom `AxiomVeil` treats them alike: a group in which the share `γ_c` of
one human in total has the situation `S_c` is worth as much as one human before a lot with the
chances `γ_c` that they will see. This is the idea of a judge who does not know yet which place in
the group will be theirs.

* **`people_veil_iff`.** The first three axioms on groups, the list of the family (Section 9) for
  one human alone, and the veil axiom hold together exactly for `(1/β) log₂ ∑ w 2^(β X(S))` with
  `0 < β ≤ 1`, where `X` is the metric of the family of the same order `β`. For `β = 1`, that is for
  `X = ζ I_h`, the value is the logarithm of the sum of the counts `2^(ζ I_h)` of all humans.
* **`not_veil_of_noComp`.** So the veil axiom and "no compensation" exclude each other, for each
  metric of the family. The reason is the direction of the mean. A lot that is seen gives a mean of
  the powers of one human of order `β ≥ 0`, at least the mean in bits: before the lot is drawn, one
  can still plan for each of its results. The power of all is a mean over humans of order `−ξ < 0`,
  below the mean in bits: what one person can do does not make up for what another one cannot.
* `not_veil_of_bits`: with the axioms of `E^ζ` for one human alone the veil axiom fails even without
  "no compensation".
* `veil_spread`: with the veil axiom, a group of one human in total, in which the powers of the
  shares may differ, is worth at least the mean of these powers in bits, if for one human to draw a
  lot is no gain on average. `groupPower_times`: for `k` times as many humans in the same
  situations the power of all changes by `−(1/ξ) log₂ k`.

**A lot that everybody sees** (`CommonLot.lean`). Each result `c` of a lot, with the chance `γ_c`,
gives each player `h` a situation `S_{c,h}`.

* **`groupPower_lotNoGain`.** For each metric of the family and each `ξ > 0`, to draw a lot is no
  gain on average for all either: the power of all before the draw is at least the mean of its
  values after the draw. If after a lot one human has the mean of order `β > 0` of the numbers of
  options, then all have at least that mean (`commonLot_mean`).
* `lot_for_the_better`: of two players for equally many humans, one will have the better of two
  situations. As long as the matter is open, a fair lot is worth more than to give the better
  situation to one of them at once. After the draw no difference is left; so in the long run the lot
  is worth more if some time passes before it is drawn (`lot_long_lt`). This is the example by which
  Diamond (1967) argues against a sum of expected utilities (Harsanyi 1955).

## 15. Random times, and plans that may fail

In a situation each outcome comes after one fixed delay, exactly one outcome comes, and there are
finitely many plans. The published note asks for less: the wait until a waypoint is random, and it
takes the mean discount. This section drops all three restrictions (`Prospects.lean`).

**Prospects.** A *prospect* has finitely many outcomes `y` with volumes `v_y > 0` and any set of
plans that is not empty. For each plan `a` and each outcome `y` it has a measure `μ_{a,y}` on the
times from 0 on: `μ_{a,y}(T)` is the chance that under `a` the outcome `y` comes, at a time in `T`.
The chances of all outcomes together are at most 1. With the rest of the chance nothing comes of the
plan. (Some plan brings about some outcome with a positive chance.) A situation is a prospect
(`Situation.toProspect`). The metric of the published note reads

`prospectPower ζ r S = (1/ζ) log₂ ∑_y v_y^(1−ζ) (sup_a ∫ e^(−r t) dμ_{a,y}(t))^ζ`.

**The five axioms, asked of prospects.** They are the axioms of Section 4 with the same operations:

* `AxiomSeenLot` and `AxiomLotForChoice` are the same word for word. In `AxiomUnsteered` the new
  outcome comes at the time of the old one; on situations it may also come later.
* `AxiomMorePlans`: a further plan does not lower power. A mixture of plans adds nothing, and
  neither does a plan under which each outcome comes no sooner and no more surely. In formulas:
  suppose that for each plan of a first prospect some lot over the plans of a second one gives, for
  all `y` and `t`, at least as great a chance that `y` has come by the time `t`. Then the second
  prospect has at least the power of the first.
* `AxiomOneAfterOther`: the second prospect begins when the first outcome has come; so the two waits
  add up, and nothing comes of the pair if one of the two fails.

None of them says how a random time or a chance to fail is to be counted.

* **`prospectAxioms_iff`.** The five axioms hold exactly for `prospectPower ζ r` with `ζ ≥ 1` and
  `r ≥ 0`. The metric determines both numbers (`prospectAxioms_existsUnique`). So the mean discount
  of the published note is a consequence and not a further assumption.
* **What failing costs** (`ProspectsLoss.lean`). If every plan of a prospect is carried out only
  with the chance `p`, then the first four axioms already make the loss the same for all prospects
  (`ProspectShared.thin_eq`). With the fifth it is `log₂ (1/p)` bits, whatever `ζ` and `r` are
  (`HasNumbers.loss`).

**What comes later cannot count less by a fixed factor** (`Trial/GoalFree/VersionsHandOver.lean`).
Replace the third axiom by `X (S.andThen T) = X S + γ X T` with a number `γ ≠ 1`. If names do not
count, which follows from the first two axioms, only constants `X = c` with `γ c = 0` are left
(`laterFactor_iff`): for `γ ≠ 0` only `X = 0` (`laterFactor_zero`). Together with the axioms 1, 2
and 4 the same constants are left (`factorAxioms_iff`), and none of them meets the axiom 5
(`FactorAxioms.not_lotForChoice`). The reason: a sure outcome that comes at once may be put before
every prospect. A factor that depends on what came first is possible: `1 − 2^(−X)` orders all
prospects as `X` does, and in it what comes later counts by the factor `2^(−X S)`
(`flatPower_later`).

**The mean in bits does not survive** (`ProspectsBits.lean`). On situations the axioms of `E^ζ` and
of `ζ I_h` differ in one mean only (Section 9). On prospects the first four axioms decide between
the two. Suppose that the choice between two outcomes of volume 1 is worth more than one outcome of
volume 2, all sure and at once.

* **`ProspectShared.not_bits`.** Then the metric does not take the mean in bits after a seen lot.
* **`ProspectShared.mean_order`.** After a seen lot, `2^(β X)` is the mean of its values, for some
  number `β > 0`.
* **`not_regProspect`.** So no metric on prospects meets the five axioms of `E^ζ`.

The reason: to fail with the chance 1/2 costs at least what the choice between the two outcomes is
worth, compared with the one of volume 2 (`half_loss`). To fail so `n` times in a row costs `n`
times as much, without bound. But a fair lot one of whose two results is a prospect that almost
surely fails keeps what the other result is worth, whatever happens in the first one. So the scale
of the mean is bounded below, and the scale of bits is not.

A remark on the word *fail*. If a failure is itself an outcome that the person sees, then it is an
outcome in the list, with its volume, and all of this is a situation. Here it is not: nothing in the
prospect says what happens then.

**The family on prospects** (`ProspectsFamily*.lean`, `ProspectsAgree.lean`). Ask of prospects what
Section 9 asks of the family on situations: the first four axioms, that what no plan can bring about
does not matter, and that over a choice the numbers of options add up (`ProspectOptionAxioms`).

* **`prospectOptionAxioms_iff`.** They hold exactly for `prospectFamily β ζ r` with `0 < β ≤ 1`,
  `ζ ≥ 1` and `r ≥ 0`, and the metric determines the three numbers
  (`prospectOptionAxioms_existsUnique`). For `β = 1` it is `ζ I_h`. For `β < 1`, with
  `z = 1 + (ζ − 1) β` and `s = β ζ r / z`,

  `2^(β X) = sup_p ∑_y v_y^(1−z) (∑_a p_a q_a(y)^(z/(1−β)))^(1−β)`,
  `q_a(y) = ∫ e^(−s t) dμ_{a,y}(t)`.
* **`ProspectOptionAxioms.exists_iff`.** So a metric on situations has an extension that meets this
  list iff it belongs to the family and `β > 0`; and there is only one. That to draw a lot is no
  gain on average need not be asked; it follows (`ProspectOptionAxioms.lotNoGain`).
* **What failing and waiting cost** (`ProspectsFamilyLoss.lean`). The chance `p` costs
  `κ log₂ (1/p)` with the price `κ = ζ − 1 + 1/β` of Section 9 (`prospectFamily_thin`). One outcome
  of volume 1 after a random wait `D` is worth `κ log₂ E[e^(−(ζ r / κ) D)]` (`prospectFamily_wait`),
  and a fixed wait `d` costs `ζ r d / ln 2`, whatever `β` is.
* **`prospectFamily_mono`, `tendsto_prospectFamily_one`.** The metric does not fall if `β` grows,
  and tends to `ζ I_h` for `β → 1`.
* **`prospect_people_family_iff`, `prospect_complete_family_iff`.** With this list for one human
  alone the axioms on groups and on long-term power hold exactly for the power of all and the
  complete metric with `prospectFamily β ζ r` in the place of the individual power.
* **What cannot be left out** (`ProspectsFamilyNeeded.lean`). For each axiom but `AxiomSeenLot`
  there is a metric that meets the other five and not this one: `ζ I_h` with `0 < ζ < 1`
  (`AxiomUnsteered`), the same for `ζ ≥ 1` with the other weight of times of Section 12
  (`AxiomMorePlans`), a metric of the family plus 1 (`AxiomOneAfterOther`), twice such a metric
  (`AxiomOptionsAdd`), and `log₂` of the total volume of the outcomes (`AxiomOutOfReach`).

**The axiom on seen lots can be left out here** (`NoLots*.lean`, ten files). On prospects
`AxiomSeenLot` follows from the other five axioms of the list; the scale of the mean need not be
asked for.

* **`noLotAxioms_iff`.** A metric meets the five axioms without `AxiomSeenLot` (`NoLotAxioms`) iff
  it meets all six. So the five leave exactly the metrics `prospectFamily β ζ r`, each for exactly
  one choice of the three numbers (`noLotAxioms_existsUnique`). None of the five follows from the
  other four (`noLotAxioms_needed`).

*Proof.* Let `F = 2^X` be the number of options.

1. *One outcome.* Take one outcome that comes with the chance `p` after the time `δ` and has the
   volume `a`. Power is monotone in each of the three and adds up if one such outcome comes after
   another. So `F = p^χ a^(−c) 2^(−ρ δ)` with `c ≥ 0`, `χ ≥ 1 + c` and `ρ ≥ 0`
   (`NoLotAxioms.exists_pointForm`). Over a choice between finitely many such outcomes these
   numbers add up (`PointForm.pool`). Let `β = 1/(χ − c)`, and let `u_y` be the number of options
   of the outcome `y` if it were sure.
2. *Lots that have nothing to do with the prospect.* A lot whose result is seen has power 0 if the
   volumes are in proportion to the chances. So two prospects may be compared separately for each
   result of such a lot (`NoLotAxioms.timed_le_lot`). The proof uses lots in no other way.
3. *From below: a random code book.* A lot draws `M` plans and shows them. The person picks one,
   and the outcome tells which one it was if no other plan in the book fits. So the prospect is at
   least as good as a choice between `M` words that are read rightly with a certain chance
   (`PointForm.book_le`).
4. *From above: random rooms.* A lot puts outcomes, each with its own chance to come about, into
   `N` rooms, and besides the prospect the person has a free choice between the rooms. A plan for a
   room is replaced by a draw among the outcomes in this room. So a choice between these outcomes
   is at least as good as the prospect together with the choice between the rooms, up to a factor
   that does not depend on `N` (`PointForm.rooms_le`).
5. *No factor is left.* For `n` plays both bounds hold up to a factor that grows at most like a
   power of `n`; so for one play they hold without it (`PointForm.le_of_counts`,
   `PointForm.le_of_cert`). With finitely many plans and fixed times they meet
   (`PointForm.timed_eq`): `F^β` is the greatest value of
   `∑_y u_y^β (∑_a p_a q_a(y)^(β χ/(1−β)))^(1−β)` over the laws `p` of the plans, and
   `F = ∑_y u_y max_a q_a(y)^χ` if `β = 1`.
6. *Random times, any number of plans.* Slots of time, finitely many plans and the limits work as
   in the proof below (`PointForm.eq_of_bounded`, `PointForm.eq_family`).

Two remarks. With `AxiomLotForChoice` in place of the last two axioms, that is for the list of
Section 4, the axiom on seen lots cannot be left out on prospects either (`Prospect.seenLot_needed`,
`ProspectsNeeded.lean`). On situations, where no plan fails, the corresponding five axioms
(`OptionAxioms`) do not imply it (`seenLot_not_implied`, `Trial/GoalFree/SeparatePlans.lean`): the
capacity of order 0, `log₂` of the greatest value over the laws `p` of the plans of
`min_y 1/p({a : q_a(y) > 0})`, meets them (`separateBits_axioms`) and takes the least value after a
lot that is seen (`separate_lot`). In Lean this number is the greatest total weight that plans can
have if no outcome is possible under plans with a total weight above 1, which is the same. The same
formula on prospects breaks `AxiomMorePlans`: it gives one bit to the choice between two outcomes
that each come with the chance 1/2 only, and none to the one plan that brings either of them with
the chance 1/2 (`separate_not_better`).

*Why no other metric.* Take a prospect `n` times. Split its outcomes by slots of time
(`ProspectShared.le_slots`, `.slots_le`), keep finitely many plans, which are as good as all of them
up to a factor 2 in the chances (`exists_net`), and make a failure an outcome of its own. This gives
a situation, and it changes the metric by at most a constant and a multiple of `log n`. So two
metrics with this list that agree on situations agree on prospects with bounded times
(`ProspectOptionAxioms.eq_of_bounded`). For all others let what comes late be lost, or come earlier
(`ProspectOptionAxioms.eq_family`).

**Several rounds** (`ProspectsRounds.lean`). In a play over finitely many rounds (`Journey`) each
round is a prospect, whose outcomes are the waypoints that can come next. The count of the play is

`V = 1 + ∑_y v_y^(1−ζ) q_y^ζ V_y`, with `q_y = sup_a ∫ e^(−r t) dμ_{a,y}(t)`,

and this is the recursion of the published note with its random waits. By `prospect_journeys` a
metric that meets the five axioms is on all plays `(1/ζ) log₂ V`. With fixed times it is the count
of Section 10 (`Journey.count_ofTree`).

**Several persons, and the long run** (`Outlook.lean`, `ProspectsPeople.lean`). The axioms of
Section 14 use only two things of a situation: which ones meet their laws, and that an unrelated one
can follow. They are stated for every kind of object that has these two. So the characterisations of
the power of all and of the complete metric have a counterpart for prospects.

* **`prospect_people_iff`.** The axioms on groups with "no compensation", and the five axioms on
  prospects for one human alone, hold exactly for the power of all of the published note, with
  numbers `ξ > 0`, `ζ ≥ 1` and `r ≥ 0`.
* **`prospect_complete_iff`.** With the axioms on long-term power they hold exactly for the complete
  metric with `ζ ≥ 1` and a free unit `κ`, now with random waits both for the outcome of a plan (any
  law) and for the next state (finitely many values here; any law in `hier_iff` below). The six
  numbers are determined (`prospect_complete_numbers`). `prospect_long` has the recursion for a
  whole play.

**Any number of outcomes** (`WideCells.lean`, `Wide.lean`, `WideForm.lean`, `WideNoise.lean`,
`WideExample.lean`). Let the outcomes be any measurable space with a σ-finite measure `v`, the
volume, and let no plan reach a set of volume 0 with a positive chance (`WideProspect`). A *finite
description* names finitely many separate sets of outcomes with positive and finite volumes, at
least one of them in reach, and tells which of them, if any, the outcome falls into, and when. It
is a prospect as above (`WideProspect.seen`).

Let `q_a(B) = ∫_{B×[0,∞)} e^(−r t) dμ_a` be the discounted chance of a set `B` under the plan `a`,
where `μ_a` is the law of the outcome and its time. Let `m` be the density, with respect to `v`, of
the least measure that lies above the `q_a` of all plans (`WideProspect.top`). It is the supremum
of the densities of countably many of the `q_a` (`exists_iSup_withDensity`). The metric is
`widePower ζ r = (1/ζ) log₂ ∫ m^ζ dv`, a real number or `∞`.

* **`WideProspect.Ok.power_eq`.** For `ζ ≥ 1` and `r ≥ 0` it is the supremum of the powers
  `prospectPower ζ r` of all finite descriptions. *At most:* a set `B` adds `v(B)^(1−ζ) (sup_a
  q_a(B))^ζ`, and `sup_a q_a(B) ≤ ∫_B m dv`; now use Jensen's inequality for `x^ζ`. *At least:*
  take a function with finitely many values just below `m^ζ`, and divide the outcomes by its values
  and by the first plan whose density is large enough.
* **`widePower_wide`.** For finitely many outcomes it is `prospectPower ζ r`.
* **`wideAxioms_iff`, `wideAxioms_existsUnique`.** Two demands on a metric with extended reals as
  values: for finitely many outcomes it is a real number and meets the five axioms; and the power
  of a wide prospect is the supremum of the powers of its finite descriptions (`WideAxioms`). They
  hold exactly for `widePower ζ r` with `ζ ≥ 1` and `r ≥ 0`, and only one such pair fits a metric.
* **`WideProspect.Ok.power_noise_le`.** For `ζ ≥ 1` and `r ≥ 0`, a change of the outcome that nobody
  steers does not raise this power, for any number of outcomes, as long as the new volume is
  σ-finite.
* *Example* (`power_marker`, `power_markerAny`). A human puts a marker on a line of length `L`. The
  plan names the place, and the marker lands at once, in an interval of length `ε`, with the same
  density everywhere in it. The power is `log₂ (1/ε) + (1/ζ) log₂ L`: to halve the error gives one
  bit, to double the length of the line gives `1/ζ` bits. Without a bound on the precision the power
  is `∞`.

**The five axioms, asked of wide prospects** (`WideOps.lean`, `WideFive.lean`, `WideBounded.lean`,
`WideFinite.lean`, `WideNow.lean`, `WideWaits.lean`, `WideUpper.lean`, `WideIff.lean`,
`WideBeyond.lean`). The constructions make sense for wide prospects too, so the five axioms can be
asked of all wide prospects of a class (`FiveOn`). One condition goes with them there, since values
may be infinite: with finitely many outcomes the value is a real number. (The constant `∞` meets the
five axioms themselves: `top_meets_five`, `RemarksWide.lean`.) Call a wide prospect *bounded*
(`WideProspect.Bounded`) if the volume `v` of all outcomes together is finite, and if for one number
`C` no plan reaches a set `B` with a chance above `C v(B)`.

* **`widePower_five`.** For `ζ ≥ 1` and `r ≥ 0` the metric meets the five axioms on every class of
  wide prospects.
* **`bounded_iff`, `bounded_existsUnique`.** On the bounded prospects the five axioms with this
  condition hold exactly for the metric, for exactly one pair of numbers `ζ ≥ 1` and `r ≥ 0`. No
  sixth axiom is needed there. *Proof.* Prospects with finitely many outcomes are bounded, so the
  two numbers are settled.
  *At least:* a finite description that leaves no volume out only tells less, and nobody steers
  this. *At most:* take a density `d` with finitely many values, a little above `m`. Let the outcome
  first come by itself, now, with the density `c d`, and let the person then choose among all random
  waits whose mean discount is at most `β`. Compare this with the given prospect `S`, followed by
  one outcome that comes at once with the chance `c β`. For each plan of `S` there is a choice of
  waits that does at least as well: after the outcome `y` take the law of the time given `y`, cut
  off at a late time, with a suitable chance (`pace_law`). Since powers of unrelated prospects add
  up, `X(S) + log₂(c β) ≤ X(c d) + log₂ β`, where `X(c d)` is the power of the outcome that comes by
  itself. It is at most `log₂ c + (1/ζ) log₂ ∫ d^ζ dv`, since this prospect is one with finitely
  many outcomes, followed by a change that nobody steers. So `X(S) ≤ (1/ζ) log₂ ∫ d^ζ dv`; now let
  `d` come down to `m`.
* **`finiteVol_needed`, `dense_needed`, `wide_needs_more`.** Neither condition can be dropped. One
  prospect after another, a lot, a choice and a coin are bounded exactly if their parts are. Only
  noise and further plans can link a bounded prospect with one that is not, and these two axioms
  only ask that the latter has no less power. So the metric on the bounded ones, and `∞` on all
  others, meets the five axioms too (`topElsewhere_five`). It differs from the metric where
  infinitely many outcomes of the volume 1 come by themselves with the chances
  `1/2, 1/4, 1/8, …`, and where the outcome number `n` has the
  volume `4^(−n)` and the chance `n 4^(−n)`. So on all wide prospects the axiom on finite
  descriptions says more than the five.

**Hierarchies of models** (`HierOutlook.lean`, `HierComplete.lean`). The published note reads its
metric off a hierarchy of models (`notes/hierarchy-metric.md`). A situation is a stack of states,
one for each model in use, the finest first. A play can hand over from one model to another, and it
can reach an edge, where the coarsest model stops. What a player has before them in a situation is
a prospect again (`Hierarchy.outlook`), built from the end of the play backwards:

* at an edge it is given;
* at a hand-over it is a lot over the situations that can follow, and the player sees its result;
* at a move the outcomes are "stop", at once and with the volume 1, and the waypoints `y`, with the
  volume `Ψ_h(y)/p₀` and the law of the time that the model gives if the player aims at `y`. After
  `y` comes what the player has before them in the situation that `y` leads to.

* **`Hierarchy.prospectValue_outlook`.** The value of this prospect is the count `V_h` of the
  published note, for every `ζ` and every rate `r ≥ 0`. At the edge the count is that of the given
  prospect.
* **`hier_iff`.** A power metric on hierarchies gives, in every situation, the power of each
  player, the power of all and long-term power. The following two are equivalent. (a) It reads the
  players' prospects with some value `Φ` of groups and follows some rule `R` for one move, and `Φ`
  and `R` meet the axioms (`HierAxioms`): the five axioms on prospects for one human alone, the
  four on groups, and those on a move with a random time. (b) It has the values of the published
  note, but with a free unit `κ` (there `κ = 1/ω_r`), for some numbers `ζ ≥ 1`, `ω_H ≥ 0` and
  `ξ, η, ω_r, κ > 0`.
* **`hier_iff_unique`.** Then there is exactly one choice of these six numbers, if the robot has an
  action at all. Which of the axioms can be left out: end of Section 12.
* **Plays that may never end** (`hierEndless_iff_unique`; `HierEndless.lean`,
  `HierEndlessUnique.lean`). If a situation can recur, one axiom more is asked: the values are the
  limits of those for plays that are cut after more and more steps, as in Section 2 of
  `notes/weighted-metric.md`. At the cut stands the prospect of a player who can only stay, one
  outcome of volume 1 that surely comes at once. At the edge, too, one can stay: some plan surely
  brings at once one of a few outcomes whose volumes add up to 1, each with a chance equal to its
  volume. Then the axioms hold exactly for the metric of the published note, read as this limit,
  with `ζ ≥ 1` and with exactly one choice of the six numbers. Values may be infinite, and long-term
  power is asked only where time runs on and its values at the edge are bounded below.

So the whole metric of the published note with `ζ ≥ 1` has a list of axioms none of which names a
goal, on the domain on which the note defines it, as long as each move and each hand-over has
finitely many results. The list of `notes/weighted-metric.md` holds for the same metrics and for `0
< ζ < 1` too; there the axioms on the count speak of the waypoints of a goal.

## 16. The proofs in brief

**The five axioms leave only `power ζ r`.** `V = 2^(ζ X)` for the count. The proof shows that no
other `V` is left than `∑_y v_y^(1−ζ) (e^(−r d_y) m_y)^ζ`.

1. *The scale of the lot.* A situation that comes afterwards adds the same power to each result of a
   lot (axiom 3), so the scale `φ` is linear or exponential (`UniqueScale.lean`,
   `UniqueSteps.lean`).
2. *It is exponential.* A linear scale contradicts the fifth axiom, since a choice among three can
   be split in two ways (`not_linear`).
3. *The count.* So `V` adds up over a choice, takes the mean over a lot, and multiplies for one
   after the other; one sure outcome has `V = v^(1−ζ) e^(−r ζ d)`, and merging outcomes gives
   `ζ ≥ 1` (`UniqueCount.lean`, `UniqueForm.lean`).
4. *Not more.* Draw an outcome `y` in proportion to `m_y` and let the plan accept or reject it, with
   the chance `P(y | a) / m_y` of accepting. A drawn outcome that is accepted has the law of the
   plan. If it is rejected, forget what was drawn. So one draw gives the situation with the chance
   `1 / ∑_y m_y`, and else one further outcome, and `V` is at most `ζ` plus the sum. The summand `ζ`
   disappears if a free choice among many sure outcomes follows (`UniqueAbove.lean`).
5. *Not less.* Fix a level `m`. Let the plan aim at one of the outcomes with `m_y ≥ m`, and report
   in addition whether the outcome is the part of chance `m` of the outcome aimed at. The report
   costs at most a fixed number of bits (`told_of`), and what is left is a lot between a free choice
   among these outcomes and one other outcome. The levels 1/2, 1/4, 1/8, … together give the sum up
   to a factor that grows with their number. It disappears if the situation is repeated
   (`UniqueBelow.lean`).

**The arithmetic mean leaves only `ζ · power ζ r`** (`OptionsMean.lean`). A fair lot in the place of
a choice is the seen fair lot between the same situations with all volumes doubled. So by the
arithmetic mean it costs a fixed amount, `1 − X(sure outcome of volume 2)`, and Section 5 applies;
the axiom on options fixes the factor.

**The inequality `E^ζ ≤ ζ I_h`** (`PlanCapacity.lean`). Every law `q` on the outcomes gives the
upper bound `max_a (D(P(· | a) ‖ q) + c_a)` for the capacity with the worth `c_a` of the plans. The
law with `q_y` in proportion to `v_y^(1−ζ) (e^(−r d_y) m_y)^ζ` gives `ζ I_h`.

**The family with the mean of order `β`** (`Orders*.lean`, `Between*.lean`). With
`z = 1 + (ζ − 1) β`, the sum under `max_p` is `∑_y u_y^β M_y^z`, where `M_y` is the mean of order
`z / (1 − β)` of the chances `P(y | a)` under `p` (`betweenSum_eq_orderSum`). A best `p` exists.
For two situations one after the other the greatest values multiply, by a recursion over the first
outcome (`orderValue_andThen`). The ends follow from the characterisations: since the family is
monotone in `β` and bounded, both limits exist; the axioms carry over to them, and the mean of order
`β` becomes the one in bits or the arithmetic one; so each limit is a metric of the known form, and
the sure outcomes fix its two numbers.

**The mean of order `β` leaves only `betweenPower β ζ r`** (`Mean*.lean`). Sure outcomes fix `ζ` and
`r`. Both halves hold up to a constant and a power of the number of levels or types; for `n` copies
of a situation the main terms are `n`-th powers and these numbers grow in proportion to `n`, so the
factors disappear.

1. *Not more.* For a measure `g` on the outcomes, each plan sorts them into levels by
   `P(y | a) / g_y`, up to the factor 2. To be told the level first is a lot that is seen; given the
   level, the plan stays below a multiple of `g`, and public random numbers imitate it. The best `g`
   comes from the first-order condition at a best law `p` (`exists_betweenFirst`).
2. *Not less.* Sort the pairs of a plan and an outcome by chance and volume, up to the factor 2, and
   by delay, up to the time 1. Disjoint sets of outcomes, each of which some plan hits evenly, serve
   as the words of a code; the axioms bound how many there can be. Hölder's inequality turns this,
   over the sizes 1, 2, 4, … of the sets, into a bound for the sum that defines the metric
   (`cover_sum_le`).

**The mean of an order below 0 leaves only `lowPower β ζ r`, if the chances matter**
(`LowPower*.lean`, `EveryOrder*.lean` in `Trial/GoalFree/`). It is convenient to speak of the loss
`2^(β X)`, of which the least value is taken: less power is more loss. The exponent of the volumes,
`ζ − 1`, is at most `−1/β`, since merging outcomes that need not be told apart does not raise power
(`SureForm.mul_order_le_one`). Let it be less. Then a part of a situation in which nothing
useful happens adds little to the loss if it is rare, whatever its volume is
(`SureForm.loss_le_of_partial`). Two bounds are needed.

1. *Not less power* (`LowPowerSlots.lean`, `LowPowerBelow.lean`). Give each plan slots in proportion
   to its chance under `p`. Draw a shift for all to see. To say the slot `M`, play the plan of the
   slot `M` plus the shift, and then use a free choice among sufficiently many numbers to tell which
   one of the slots that can have led to this outcome it was. What is left of this choice is a
   second free choice, and its size is decided by a lot that does not depend on `M`. The mean of
   order `β` of these sizes is the sum that defines the metric, up to a power of the number of sizes
   that the chances have.
2. *Not more power* (`LowPowerParts.lean`, `LowPowerTilt.lean`, `LowPowerCore.lean`,
   `LowPowerAbove.lean`). For a function `R` on the outcomes the law of each plan has a part whose
   chances are bounded by means of `R`, except that it is rarer where it is further from `R`. A seen
   lot that follows, over free choices of the sizes 1, 2, 4, …, evens this out: in a part where size
   and ratio go together all chances are bounded by one function, and public random numbers imitate
   all plans at once. The best `R` comes from the first-order condition at the least sum
   (`exists_least`). Again the factors disappear if the situation is repeated.

An order above 1 is impossible: a choice among `n` outcomes that succeeds with the chance `1/n` has
at most one bit, since one outcome can be drawn for all to see, and the plan then only says whether
it is the one it chose. A mean of such an order would let the power of this choice grow with `n`
(`SureForm.order_le_one`).

**When only what is possible counts.** If `(ζ − 1) β = −1`, then a law can be replaced by any part
of it: the chance of the part and the volume that it gets cancel (`SureForm.onlyPossible`).

1. *Two metrics* (`OnlyPossible.lean`, `OnlyPossibleTwo.lean`). Say for each situation which weights
   on its outcomes are admissible. The least sum over them gives a metric with the five axioms if
   the admissible weights fit the ways in which situations are put together (`WeightRule`). For
   instance, admissible weights for two situations one after the other are products, or at least
   they can be split into weights for the first and, after each of its outcomes, weights for the
   second.
2. *Not less power than the first* (`OnlyPossibleBelow.lean`). This is the bound with the slots and
   the shift from above. Here only the number of slots matters that can lead to an outcome, and no
   factor is lost.
3. *Not more power than the second* (`OnlyPossibleAbove.lean`). Let only the volumes vary. The loss
   `2^(β X)` is proportional to them, and for a sum of volumes it is at least the sum of the losses.
   So there are numbers `g_y` such that the loss is at most `∑_y v_y g_y` for all volumes `v`, and
   equal to it for the given ones (`exists_slope`). Take a set of outcomes that each plan can hit. A
   free choice among them can be mixed into the situation, and the same outcomes stay possible under
   each plan. So its loss is at most the sum of its volumes times the numbers `g_y`, whatever its
   volumes are. Written with weights `b_y`, this says that the weights add up to at least 1 on this
   set.
4. *All values between the two* (`OnlyPossibleCosts.lean`, `OnlyPossibleValues.lean`). Sums of
   powers can be formed in steps. So the least cost of a plan for two situations one after the other
   is the least cost of a plan for the first, if each of its outcomes costs what the best plan for
   the second one then costs. This gives the demands of `WeightRule`. For `p = 1` the rule is that
   of `leastPossible`: if no way to draw a plan has at most the given weights, a plane separates two
   convex sets, and its slopes are costs for which every plan costs too much. With `n` outcomes,
   going from `p` to a greater `p'` changes the admissible weights by at most the factor
   `n^(1/p − 1/p')`, and the rule of `mostPossible` differs from that for `p` by at most the factor
   `n^(1/p)`. So the power is continuous in `p` and comes as near to `mostPossible` as one likes,
   and each value between is taken.
5. *A metric outside this family* (`OnlyPossibleMixed.lean`, `OnlyPossibleOther.lean`). If a rule
   for the weights meets the demands, then so does the rule of the means of weights with admissible
   powers (`WeightRule.mixed`). Take three outcomes and three plans, each of which avoids another
   outcome. For equal volumes the new metric with `q = 3/2` is above `leastPossible`. Now let the
   third outcome have a small volume, so that its weight hardly matters. Then the least sum is the
   smallest if the other two have the weight 1/2. The first family with `p > 1` then allows a weight
   below 1 on the third, but the new rule asks for the full weight 1. So there the new metric is
   below all of them.

**Menus alone, with any scale: only the capacities of all orders** (`AllOrders.lean`,
`AllOrdersBasics.lean` in `Trial/GoalFree/`). A free choice among `n` sure outcomes has `log₂ n`
bits, since the powers of `n` lie between powers of 2 (`MenuAxioms.freeChoice_eq`). The scale is
that of the bits or that of `2^(β X)` (`MenuAxioms.bits_or_mean`). For the bits Section 7 applies,
and for the other scales the proofs above: all that they use of choices is the number of options of
a free choice among sure outcomes.

**The price for luck** (`Bent.lean`, `BetweenFirst.lean`, `BetweenBent.lean`). At a best law `p` no
small step towards a single plan raises the sum. With `t = z / (1 − β)`, `B_y = ∑_a p_a P(y | a)^t`
and `F` for the greatest sum this says that `∑_y u_y^β B_y^(−β) P(y | a)^t ≤ F` for every plan `a`,
with equality for the plans that are drawn (`exists_betweenFirst`). So the terms, divided by `F`,
are a law for each plan that is drawn, and this law is its best change. Every other change `Q` loses
at least `(1/β − 1) D(Q(· | a) ‖ best change of a)`, averaged over the plans
(`relEnt_add_bentWorth_between`).

**The bits leave only `klyubin`, and with options that add up only `regKlyubin ζ r`** (`Bits*.lean`,
`Reg*.lean`). Both use many independent copies of a situation. *Not more*: with public random
numbers a free choice among about `2^(n E)` sure outcomes imitates `n` copies, up to a small error.
*Not less*: among the plans for `n` copies there are about `2^(n E)` whose outcomes are nearly never
confused. For the regularised version each of these sure outcomes gets a volume and a delay that
match the law of the plan on the `n` copies.

**The capacity of the goal-revelation paper** (`RevealingPlay.lean`, `RevealingGame.lean`). The
directed information of a policy is the mean of the logarithms of all chances of the channel along
the play, plus the entropy of the course of the states (`dirInfo_roll`). The recursion of Section 10
gives for each state and number of rounds a law `c` on the next state such that, for every act `a`,
`D(P(· | a) ‖ c)` and the mean value of what follows add up to at most the value. Taken together
these laws are a law on the courses. By Gibbs' inequality the entropy of the course is at most its
cross entropy to that law, and then the bounds of all rounds add up to the value of the play. The
policy that draws each act in the best way of the recursion attains this value.

**Prospects** (`ProspectsFixed.lean` to `ProspectsUnique.lean`). On situations the metric is
`power ζ r` for some `ζ` and `r`, by Section 5.

*Failing.* The loss is linear in `log₂ (1/p)`, since the chances that two plans in a row are carried
out multiply. For `p = 1/2` it is at least one bit: the choice between two outcomes, each of which
then comes with the chance 1/2 only, is no more than a fair lot between the two without a choice.
And it is no more than that: two outcomes that come with the chance 1/4 each can be told in two
ways. One is a fair lot after which the plan fails with the chance 1/2; the other one is an uneven
lot after one result of which nothing fails. Only this price makes the two agree
(`HasNumbers.loss`).

*Random times.* For a prospect whose outcomes come by the time `N`, if at all, comparisons from
above and from below fix `2^(ζ X)` up to a factor that grows with `N` like a power of `N`
(`HasNumbers.count_le`, `HasNumbers.le_count`). From above: one plan that spreads the outcomes over
the times `0, …, N` does as well as any plan, up to such a factor. From below: for each outcome some
plan brings it by some full time with a chance that is worth a fair share of its mean discount. Now
let the prospect be repeated `n` times. The counts become `n`-th powers, while the factor only grows
like a power of `n N`; so the two agree (`HasNumbers.eq_of_bounded`). If the times are not bounded,
then to lose the outcomes that come after `N` does not raise power, and to let them come at the time
`N` already does not lower it. For `N → ∞` both counts have the same limit
(`HasNumbers.count_eq`).

## 17. Known quantities

* `log₂ ∑_y max_a P(y | a)` is Sibson's mutual information of order infinity between plan and
  outcome, the same for all laws under which every plan can be drawn. It is known as *maximal
  leakage*: the greatest factor, as a logarithm, by which seeing the outcome raises the chance to
  guess a function of the plan, which may use chance (Issa, Wagner and Kamath 2020, Theorem 1;
  https://arxiv.org/abs/1807.07878). `E` is the case of order 1, maximised over the law of the plan.
* Both numbers are costs of imitating a channel by a noiseless one, in bits per use, for many uses
  and with shared random numbers: `E` if the imitation may have a small error (the reverse Shannon
  theorem, Bennett, Shor, Smolin and Thapliyal 2002; https://arxiv.org/abs/quant-ph/0106052),
  `log₂ ∑_y max_a P(y | a)` if it must be exact (Cubitt, Leung, Matthews and Winter 2011, Theorem 16
  and Section V; https://arxiv.org/abs/1003.3195).
* For `ζ = 1`, `r = 0` the metrics `betweenPower β 1 0` of Section 9 are the capacities of order `α
  = 1/(1 − β)` of Rényi and Sibson (`betweenPower_eq_orderCapacity`, `CapacityOrders.lean`). So `E`
  is the case `α = 1`, and the maximal leakage the case `α = ∞`. In this case the formula with the
  price `κ = 1/β = α/(α − 1)` is known; it goes back to Csiszár (see Nakiboğlu 2019, equation 64;
  https://arxiv.org/abs/1803.07937). For every order `0 < α < ∞`, those below 1 included, the
  capacity meets the first four axioms of Section 4, with a scale of its own
  (`orderCapacity_shared`, `orderCapacity_scale_unique`), and not the fifth
  (`not_lotForChoice_orderCapacity`). Together with the case `α = ∞` these are all metrics that meet
  the first four axioms and depend neither on volumes nor on delays, if a free choice between two
  sure outcomes gives one bit (`menuAxioms_iff`, Section 7).
* Related lists of axioms: Fullwood (2021; https://arxiv.org/abs/2108.12647) characterises mutual
  information, for a given law of the input; Gour (2021; https://arxiv.org/abs/2006.13340) shows
  that the relative entropy of two laws has only one extension to classical channels with monotony,
  additivity and a unit. We have not found a list in the literature that holds exactly for the
  capacity of a channel, as the one of Section 7 does.

### Measures in use, and the five axioms

Many other numbers are in use for what a person or a machine can do, and name no goal either. The
table says which of the five axioms of Section 4 each of them meets (proved in `KnownMeasures.lean`,
`KnownPlans.lean` and `KnownGoals.lean`). A **no** is meant on every scale: the axiom fails for each
strictly increasing function of the measure, and the fifth one also with the unit left open.

| Measure, in one choice | 1 unsteered | 2 more plans | 3 one after other | 4 seen lot | 5 lot for choice |
|---|---|---|---|---|---|
| `I_{ζ,r}` with `ζ ≥ 1`, `r ≥ 0` | yes | yes | yes | yes | yes |
| `orderCapacity α` with `0 < α < ∞`; `α = 1` is Klyubin's empowerment | yes | yes | yes | yes | **no** |
| `outcomeEntropy`: the greatest entropy of the outcome | **no** | yes | yes | **no** | **no** |
| `reachBits`: the number of outcomes in reach, in bits | **no** | yes | yes | **no** | **no** |
| `evenEntropy`: the entropy of the outcome if every plan is equally likely | **no** | **no** | yes | **no** | **no** |
| `evenInfo`: what the outcome tells of a plan that is drawn evenly | yes | **no** | yes | yes | **no** |
| `planBits`: the number of plans, in bits | yes | **no** | **no** | **no** | **no** |
| `meanBest`: the best chance to reach a goal, averaged over all goals | **no** | yes | **no** | yes | **no** |

* **Where they are used.** To count what is in reach is the measure of freedom of choice that
  Pattanaik and Xu (1990; https://doi.org/10.1017/s0770451800043955) characterise for sure outcomes.
  Suppes (1996; https://doi.org/10.1007/BF00183350) measures freedom by entropy, and exploration by
  the greatest entropy of the states that are visited is studied by Hazan, Kakade, Singh and Van
  Soest (2019; https://arxiv.org/abs/1812.02690). The entropy of the futures that start from the
  present state, without anybody who chooses, is the causal path entropy of Wissner-Gross and Freer
  (2013; https://doi.org/10.1103/PhysRevLett.110.168702). The information between skill and state,
  with skills that are drawn evenly, is what the method of Eysenbach, Gupta, Ibarz and Levine (2018;
  https://arxiv.org/abs/1802.06070) maximises to learn skills. The best value, averaged over reward
  functions that are drawn at random, is, up to a factor and a term, the power of a state in Turner,
  Smith, Shah, Critch and Tadepalli (2019; https://arxiv.org/abs/1912.01683). `meanBest` is a simple
  case: one choice, the reward is 1 for a set of outcomes, and each outcome belongs to this set with
  the chance `1/2`, independently of the others.
* **Chance and choice.** The two entropies and the number of outcomes in reach give `log₂ n` to
  every situation whose `n` outcomes are equally likely for a plan that is drawn evenly
  (`TakesSpread`). Such a measure cannot tell a fair coin from a free choice between two sure
  outcomes, and fails the axioms 1, 4 and 5 (`TakesSpread.fails`).
* **How the plans are written down.** `evenEntropy`, `evenInfo` and `planBits` change if the same
  plan is written down twice. So they fail axiom 2.
* **Goals drawn at random.** Without a choice `meanBest` is `1/2`, whether the outcome is sure or a
  coin decides. The choice between two sure outcomes has `3/4`, the choice between two coins, each
  with two outcomes of its own, has `11/16`. So it rises if one forgets how the coin fell, and the
  value of two situations, one after the other, is no function of the two values: a coin alone has
  the value of a sure outcome alone (`meanBest_verdicts`).
* **Another scale does not help with axiom 5** where the other four hold and options add up: if on
  some scale the lot always costs the same, then so it does on the scale of the measure
  (`AxiomLotLoss.of_scale`). So the capacities fail it on every scale
  (`not_lotLoss_scale_orderCapacity`).

## 18. Open

* All metrics between `leastPossible` and `mostPossible`, for a given order `β < 0` and a given
  `r ≥ 0` (Section 9). Two families of them are known, but no list of all, and no further axiom on
  this list that leaves only one. All other metrics that meet the five axioms and `AxiomSeenLot` are
  known (`everyOrder_iff`).
* A goal in `RevealingGoals/` is a set of courses, and its capability is discounted up to the
  moment at which the goal is certain. The published note counts paths of waypoints in several
  rounds, and discounts up to the last waypoint. Section 11 has the goals of the paper as the
  outcomes of one prospect. On the deterministic three-state chain `0 → 1 → 2`
  (`Trial/GoalFree/RevealChain.lean`) the two counts agree: the path count `n2Count γ ζ` is
  `1 + γ^ζ + (γ^2)^ζ` (`chain_n2Count`), the three singleton goals have capabilities
  `1`, `γ`, `γ^2` on both sides (`chainGame_capability`, `chain_paperC`), and `n2Count γ ζ` is
  the sum of the `ζ`-th powers of the capabilities (`chain_n2Count_eq_capabilitySum`); the two
  individual powers agree (`chain_indPower_eq_paperIP`), and `paperIP` is `log₂` of the path count
  (`chain_paperIP_eq_logb_n2Count`). On the one-round stochastic cherry `0 → 1, 2` with
  probabilities `1/2` (`Trial/GoalFree/RevealCherry.lean`) the same holds: path count equals the sum
  of the `ζ`-th powers of the capabilities (`cherry_n2Count_eq_capabilitySum`,
  `cherry_indPower_eq_logb_n2Count`). `Trial/GoalFree/RevealCompare.lean` compares the two counts
  without disjointness of the goals: one policy per goal attains all the best discounted chances
  (`exists_capability_eq_best_unrestricted`), the optimized individual power is `ζ` times the
  prospect power (`exists_indPower_eq_unrestricted`) and `log₂` of the prospect value
  (`exists_indPower_eq_logb_prospectValue`). A comparison on general plays is open, as is a
  comparison with `HumanModel.trajCount`. Towards the latter, on main:
  `Trial/GoalFree/RevealTrajEmbedding.lean` — if the goals of a finite RevealingGoals game inject
  into the trajectory goals of a `HumanModel` with the same capabilities, the power sum is at most
  `HumanModel.trajCount` (`HumanModel.sum_capability_pow_le_trajCount_of_embedding`,
  `HumanModel.indPower_le_logb_trajCount_of_embedding`,
  `HumanModel.revealingIndPower_le_logb_trajCount_of_embedding`);
  `Trial/GoalFree/RevealTrajCherry.lean` — on the stochastic cherry a trajectory count equals the
  sum of the `ζ`-th powers of the capabilities and its `log₂` is the individual power
  (`exists_cherry_trajCount_eq_capabilitySum`, `exists_cherry_indPower_eq_logb_trajCount`);
  `Trial/GoalFree/RevealTrajVariational.lean` — variational comparison of the optimized
  RevealingGoals power with an upper-bounded trajectory count (`exists_indPower_le_logb_of_upper_bounded`).
* Any number of outcomes (Section 15): the axioms on groups and on long-term power there, where the
  power of a person may be `∞`; the axioms for several rounds with infinitely many waypoints (the
  metric itself, as a limit on ever finer grids, is in `notes/weighted-metric.md`, Section 7.5);
  whether a weaker axiom than the one on finite descriptions suffices on prospects that are not
  bounded.
* In Section 15 a plan names for each waypoint one plan of what comes after it, not one for each
  moment at which the waypoint may be reached. The published note's count would be the same [by
  hand], since the best continuation for a given course does not depend on the moment.
* Groups whose members change: births and deaths are compared by axioms in `notes/axiom-pool.md`,
  for any individual metric in bits, and not in the terms of Section 14.
