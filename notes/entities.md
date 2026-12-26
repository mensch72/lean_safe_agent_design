# A player that stands for several humans, or for a group

26 December 2026. *Status: a trial for review (plan task 6.6).* What names a Lean theorem is proved
with the standard axioms and no `sorry`, in `Trial/Levels/Entity*.lean` (namespace
`SafeAgents.Entity`) if no other place is named; **[by hand]** marks what is not. Decimal numbers
are rounded.

A coarse model has one player where a finer one has several *members*, each with a number of humans
`ω_i` and a power `x_i`. The formulas take one power per player. Which value is right for it, how
wrong are the usual substitutes, and what becomes of counts of goals and of degrees of
responsibility? A value is *right* here if the metric has the same value as with the members in the
player's place, whoever else lives. The note does not rate metrics or values (ruling 119).

## 1. At a glance

`N = ∑ ω_i` is the number of the humans, and all powers of the members lie between `a` and `a + Δ`.

| the player gets | against the right value | theorem |
|---|---|---|
| `−(1/ξ) log₂ ∑ (ω_i/N) 2^(−ξ x_i)` | exact, and no other value is | `onePlayer_iff` |
| the mean of the powers | too high by at most `g(Δ)`, Section 3 | `meanPower_sub_le` |
| the smallest power | too low by at most `(1/ξ) log₂ (1/p)` | `oneValue_sub_least_le` |
| the power of the group as one player | too high or right; no bound | `Team.oneValue_le` |
| the least power a member is sure of alone | too low or right | `Team.le_oneValue` |

`p` is the share of the humans who have the smallest power.

## 2. The right value

* At one time the right value is the one in the first row (`oneValue`). The members enter through
  their mean powerlessness `2^(−ξ x_i)`, not through their mean power. For powers that are not
  negative it is the *aggregate power per human* of `Trial/Power/BirthsMomentMean.lean` (`mean_eq`).
* It holds for any number of such players, and humans may be grouped in several steps
  (`overHumans_coarsen`, `oneValue_coarsen`).
* Over whole lives the answer depends on the order in which a metric adds up. `ξ`, `η` and `θ` are
  the exponents over the humans, over time and over chance.

| order | right input | one stream of values suffices |
|---|---|---|
| humans, time, chance (the published note) | the value above in every situation | always |
| time, humans, chance | the value of the powers over each course of events | iff `ξ = η` or (∥) |
| time, chance, humans | the value of the members' own long-term powers | iff `ξ = η = θ` or (∥) |

(∥): the lives are *parallel*: any two members' powers differ by the same amount in all situations.
Theorems: `note_standsFor_iff`; `thc_onePlayer`, `thc_standsFor_iff`; `tch_onePlayer`,
`tch_standsFor_iff`. "Suffices" means: for every prospect and all others. If one stream suffices, it
is the value above in every situation. Related, in `Trial/AxiomPool/`: one value per human at a cut
in time (`note_cut_iff`, `RecursionVerdicts.lean`), and when each human's own long-term power
decides (`AcrossHumans.lean`).

* **Births and deaths in the group** (`EntityBirths.lean`). Which life, with which number `N` of
  humans, can take the place of the group in every course of events (`LivesFor`, `livesFor_iff`)?
  It depends on who is counted (`Trial/Power/BirthsTime.lean`). At `u` there are `n(u)` members
  alive.

| who is counted | right input | is the value for one time right? |
|---|---|---|
| all players (the published note), or all who ever live | that value, over these members | yes |
| those alive where the sum is taken | that of those alive, plus `(1/ξ) log₂ (N/n(u))` | see below |
| those alive at the evaluation | one for each evaluation | not after a birth in the group |

Theorems: `livesFor_all`, `livesFor_ever`; `livesFor_there`, `groupLife_power`, `there_unique`;
`now_none`. In the second row the player is alive as long as some member is. There the value of
those alive is right exactly if `n(u) = N` whenever somebody lives (`value_alive_iff`), and the
value over all members exactly if always all of them live or none does (`value_all_iff`). Example
`birth_example`: two humans with the power 0, one of whom is born, in all three rows.

The value is no datum of the coarse model. It is an input of the metric at a blind spot, computed
from a finer model or estimated, possibly as a bracket (ruling 16; `Trial/Levels/Entity.lean`).

## 3. Another value in its place

* **The mean of the powers** is too high unless all powers are the same. With `u = ξ Δ ln 2` and
  `y = u/(1 − e^(−u))` the error is at most `g(Δ) = (y − 1 − ln y)/(ξ ln 2)`; two members attain
  it (`meanGap_attained`). It is at most `ξ (ln 2) Δ²/8` (`meanPower_sub_le_sq`). No bound holds
  for all spreads (`meanPower_sub_unbounded`).
* **The smallest power** is too low by at most `−(1/ξ) log₂ (p + (1 − p) 2^(−ξΔ))`; this is attained
  if all others have the largest power (`oneValue_sub_least_le`). If there are others, it is less
  than `(1/ξ) log₂ (1/p)`, however large their powers are (`oneValue_sub_least_lt_log`).
* **Long-term power.** In the published note's metric an input that is too high by at most `e` in
  every situation makes long-term power too high by at most `e` (`htc_input_error`). So the bounds
  above hold for whole lives too (`note_mean_error`, `note_least_error`).

Two members with one human each and the powers 0 and `Δ`, with `ξ = 1`:

| `Δ` | right value | mean | largest error `g(Δ)` of a mean | smallest power |
|---|---|---|---|---|
| 1 | 0.415 | 0.5 | 0.086 | 0 |
| 3 | 0.830 | 1.5 | 0.737 | 0 |
| 10 | 0.999 | 5 | 5.77 | 0 |

## 4. The power of the group as one player

Let the player choose one plan for all members, and let the plan read whatever any member sees
(`Team`). For every goal (`Team.chain`):

> what a member can be sure of alone ≤ its chance against the behaviour that it expects of the
> others ≤ the best chance of the members' plans together ≤ the chance of the group as one.

* So the group's power is at least the right value. The two are equal exactly if every member alone
  attains every goal as well as the group does (`Team.oneValue_le`).
* **There is no bound.** One member chooses among `N + 1` outcomes and the other one looks on: the
  group has the power `(1/ζ) log₂ (N + 2)`, the onlooker `1/ζ`, and one weak member keeps the right
  value low (`oneValue_le_member`, `gap_unbounded`).
* It is the same if no member has much power: two acts fix the outcome together, and each act alone
  says nothing about it. For `ζ ≥ 1` the right value is then at most `1/ζ` (`secret_gap`).
* How power changes when players join or are taken over: `Trial/AxiomPool/OthersJoined.lean`.

## 5. Counts of goals and realisability

`Trial/Levels/Entity.lean` compares best values of single goals under two readings: every listed
behaviour of the members is matched by one of the player (`NoUnderstate`), and the converse
(`NoOverstate`). For the count `V = ∑_g v_g^(1−ζ) C_g^ζ` and the power `(1/ζ) log₂ V`, with goals
that are goals of the coarse model:

* with the first reading the members together have at most the count and the power of the player
  (`powerFrom_le_of_noUnderstate`); with both readings the same (`powerFrom_eq_of_both`);
* over several rounds it is enough to compare the options in every round, if what happens in a
  round is then known to all (`RoundsWithin.count_le`, `RoundsWithin.count_eq`).
* *Example* (`coin_counts`, `coin_power_lt`): both members should name the side of a coin that only
  the first one sees. With the goal to stay counted too, the player that sees the coin has the count
  2. The members have `1 + 2^(−ζ)` if the first one cannot tell the other, and 2 if it can.

If the coarse model merges outcomes that are goals of their own in the finer one, there is an effect
in the other direction: for `ζ ≥ 1` the count does not rise when outcomes are merged and their
volumes add up (`Pool.count_channel`, `Trial/AxiomPool/Volumes.lean`). The two effects together have
no fixed sign **[by hand]**. All this is about the members *together*; the metric of the note adds
up the powers of single humans, for which Sections 2 to 4 apply.

## 6. Degrees of responsibility

The degree of the player against the group degree of its members, in three steps from the finer to
the coarser model. Variants 0, 1 and 3 are those of `Trial/Resp/ApplyGroups.lean`; the main measure
of the library is the atom closure `eodpsuw_t`.

| step | variant 0 | variant 1 | variant 3 | main measure |
|---|---|---|---|---|
| the player makes its members' moves | equal | equal | equal | at most |
| it makes one move in place of two | equal | equal | at most | at most |
| it knows more when it moves | equal | either way | either way | either way |

* *First step* (the tree stays): `degree_asOne`, `view_asOne`; `degree_asOne_le`. For an atom
  closure the degrees are equal if no member moves after another one (`degree_asOne_flat`). They can
  differ: 0 for the player and 1 for the members in the hand-over example (`handOver_strict`, for
  the closure of variant 6); for `eodpsuw_t` see the library's `eodpsuw_t_not_IGC_K`.
* *Second step* (two moves in a row, each in full knowledge of what has happened, and the first two
  steps taken together): `degree_oneMove`, `degree_oneMove_le`, from the library's axiom (IND).
  Variant 3 adds up over the moves (`degree_oneMove_odquws_le`): the two are equal exactly if for
  every act one node and one scenario show the greatest risk of each move that carries it out
  (`degree_oneMove_odquws_eq_iff`). Examples: 1 for the player and 2 for the members
  (`oneMove_odquws`); 0 and 1 if two members choose at the same time (`match_odquws`).
* *Third step*: variant 0 does not read the information (`degree_relabel_clbodm`). For the others
  an example. One member decides whether to start; a coin falls; the other one, who does not see
  it, names a side. The player sees the coin. In each pair the player comes first
  (`startCoin_clbodm`, `startCoin_lbods`, `startCoin_odquws`, `startCoin_eodpsuw_t`):

| undesired; what happened | variant 0 | variant 1 | variant 3 | main measure |
|---|---|---|---|---|
| wrong side; right side named | 0, 0 | 0, 1/2 | 0, 3/2 | 0, 1/2 |
| wrong side; wrong side named | 1, 1 | 1, 3/2 | 1, 3/2 | 1, 1/2 |
| not started, or wrong side; not started | 1, 1 | 1, 1/2 | 1, 1/2 | 1, 1/2 |

So a coarse model whose player knows what the member who moves does not know can understate and
overstate the degree of the group, except for variant 0.

* *All steps at once* (`carried`, `EntityRelay.lean`): each act of the player is carried out by any
  number of moves of members, who know some function of what it knows and perhaps what was done
  since. Variant 0 is equal (`degree_carried_clbodm`). If every plan of the player is what some
  plans of the members amount to (`Covers`), variant 1 is equal (`degree_carried_lbods`) and
  variant 3 at most (`degree_carried_le`, `degree_carried_eq_iff`). This is so if each member knows
  at its move what the player knows (`covers_of_separate`); it need not know what the others have
  just done. In the example of the coin it is not so (`not_covers`).
* *From two-level models* (`EntityRounds*.lean`): in each round the entity chooses a pair of options
  and its two members choose one each. The trees of the two forms belong together in this way
  (`Rounds.treeView_fine`), for any number of rounds, so all this holds there (`Rounds.degrees`).

What a group cannot tell apart is a further parameter of the
variants 2 to 4 (`notes/groups.md`, Section 4); here it is the information set of whoever moves.

## 7. Open

The main measure and the forward degrees for all steps at once; two-level models in which other
players move and are opened, a member tells another one something, or there are more than two
members; counts over rounds in which somebody keeps something to itself.
