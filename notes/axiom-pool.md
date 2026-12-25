# The pool of candidate axioms, with numbers of humans

Plan task 3.13, ruling 120. This note lists sentences that one may want a measure of human power to
meet. Each is stated in Lean for a general class of measures, and it is proved whether the metric of the
published note meets it, and what other metrics do. **No axiom is required, and no metric is singled
out**: a characterisation picks a list of axioms, and the reader chooses which (rulings 109, 118, 119).

Section 9 says what is open.

## 1. How to read the tables

- **Numbers of humans.** A player of a model may stand for several humans. So a population is a multiset
  of pairs (number of humans `ω`, life or menu), with positive real numbers; all axioms that add up
  over humans are stated for these. Those on one human beside others (Section 5) compare the power
  of single players.
- **The metric of the note.** The power of one human is `I = (1/ζ) log₂ V` with the count `V` of goals; the
  power of all is `P = −(1/ξ) log₂ ∑_h ω_h 2^(−ξ I_h)`; long-term power adds up `2^(−η P)` over time and
  chance, discounted with the rate `r`. In the note `ζ > 1`; `ξ`, `η`, `r` are positive.
- **Other orders of adding up.** `humansTimeChance` adds up first over the humans, then over time, then
  over chance, with exponents `ξ`, `η`, `θ`; the note's metric is the case `θ = η`. `timeHumansChance`
  and `timeChanceHumans` add up over the time of each life first. In the last column of the Sections 2
  and 3 the entry before a semicolon is for `timeHumansChance`, the one after it for `timeChanceHumans`;
  a single entry is for both.
- **Which reading.** Where a sentence allows several readings, the one that the note's metric is more
  likely to meet comes first, as long as it still excludes some metric (ruling 120). Where a stricter
  reading was examined too, both are listed. "Better" and "worse" only say that the value of the metric
  in question is greater or smaller.
- "iff" means: exactly for these numbers. All verdicts are theorems without `sorry`; the files are in
  `Trial/AxiomPool/` unless another folder is given. The constants in the rows `AxiomReplication`,
  `AxiomSureNumber` and `AxiomToggle` are those of the proofs; the statements say that one exists.

## 2. Several humans: whose power, and when

`Trades*.lean`, `OwnTrade.lean`, `Transfers*.lean`, `AcrossHumans.lean`, `LaterLives.lean`,
`Trial/Power/WeightedLives.lean`. A human's own long-term power is the value of the world with this one
human.

| Axiom | Sentence | The note's metric | The other orders |
|---|---|---|---|
| `AxiomLives` | It does not matter which human lives which life. | holds | hold |
| `AxiomMoments` | In each situation it only matters how many humans have which power. | holds | iff `ξ = η`; iff `ξ = η = θ` |
| `AxiomPareto` | The metric reads lives only through each human's own long-term power, and rises with it. | iff `ξ = η` | iff `ξ = θ`; holds |
| `AxiomUnconcerned` | Which of two versions of some lives has the greater value does not depend on the lives of the others. | iff `ξ = η` | iff `ξ = θ`; holds |
| `AxiomReplication` | With `k` times as many humans of every kind the value changes by `−c log₂ k`. | holds, `c = 1/ξ` | hold |
| `AxiomTransferMoment` | Moving power, in one situation, from humans with more to humans with less raises the value, as long as the first still have at least as much; the sum of the bits over the humans stays. | holds | iff `ξ = η`; iff `ξ = η = θ` |
| `AxiomTransferEvenly` | The same, if the same is moved in every situation. | holds | hold |
| `AxiomTransferLives` | The same for own long-term power, whichever situations are touched. | iff `ξ = η` | hold |
| `AxiomWeakerFirst g` | In one situation, a gain of at least `g` bits for the weaker outweighs every loss of as many stronger, who still have at least as much. | iff `g ≥ 1/ξ` | also `ξ = η`; also `ξ = η = θ` |
| `AxiomWeakerFirst 0` | *Any* gain of the weaker outweighs *any* loss of the stronger. | fails | fail |
| `AxiomOwnTrade` | If humans change their own life and keep their own long-term power, the value stays. | iff `ξ = η` | iff `ξ = θ`; holds |
| `AxiomTellsLosers` | The metric tells whether a later loss falls on the traders or on others, who may have had another later power. | holds | hold |
| `AxiomTellsTrades` | The same, if the others would have had the same later power. | fails | iff `ξ ≠ η`; iff not `ξ = η = θ` |
| `AxiomCrossNotBetter` | From equal lives, to take later power from others is not better than to give up one's own. | holds, with equality | iff `ξ ≥ η` |
| `AxiomCrossWorse` | From equal lives it is worse. | fails | iff `ξ > η` |
| `AxiomCrossNeverBetter` | It is never better, from any lives with the same later powers. | holds, with equality | iff `ξ = η`; iff `ξ = η = θ` |
| `AxiomNeutralNoGain` | If, from equal lives, a trade with oneself leaves one's own long-term power as it is, it leaves the value as it is, and the same trade against others is no gain. | iff `ξ = η` | iff `ξ ≥ η` |
| `AxiomNeutralCostly` | … it is a loss. | fails | iff `ξ > η` |
| `AxiomSmoothing` | Moving power from a later period with more to an earlier one, equally long, with less raises the value, as long as the later one still has at least as much (one group). | holds | hold (`addBits 0 κ`, which counts only the last situation, fails) |
| `AxiomLaterLife r` | A change in `ω` lives counts as much as the same change, later by `t`, in `ω e^(r t)` lives. | iff `ξ = η` | iff `ξ = η` |

`AddBits.lean`: a metric that adds up bits over humans, time and chance fails `AxiomTellsLosers`,
`AxiomTransferMoment`, `AxiomTransferEvenly` and `AxiomReplication`.

Four more readings are in Lean and not in the tables. `AxiomOwnTradeSure`: the own long-term power
stays in every outcome (the note's metric: iff `ξ = η`). `AxiomWeakerFirstLives g`: own long-term
power in the place of the power in one situation, without chance (iff `ξ = η` and `g ≥ 1/ξ`).
`AxiomCommonFateBetter` and `AxiomNoCatastropheBetter`: for a fair coin between two groups, the
common fate is better (iff `η < ξ`), or worse (iff `ξ < η`).

## 3. Chance and time

`Chance*.lean`, `Recursion*.lean`, `OverTime.lean`, `Stretches.lean`, `FutureRates.lean`,
`FutureLives.lean`.

| Axiom | Sentence | The note's metric | The other orders |
|---|---|---|---|
| `AxiomStatewise` | What is at least as good in every outcome, up to who lives which life, is at least as good. | holds | holds; iff `ξ = θ` |
| `AxiomMixing` | A common part of two lotteries does not matter. | holds | holds; iff `ξ = θ` |
| `AxiomFairCoin` | To let a fair coin decide who is worse off is not worse than to fix it. | holds, with equality | holds; iff `θ ≤ ξ` |
| `AxiomFairCoinBetter` | … it is better. | fails | fails; iff `θ < ξ` |
| `AxiomCommonFate` | If every human's chances stay the same, a common fate is not worse than different fates. | iff `η ≤ ξ` | iff `θ ≤ ξ`; holds |
| `AxiomNoCatastrophe` | … it is not better: a chance that all are weak together does not pay. | iff `ξ ≤ η` | iff `ξ ≤ θ`; holds |
| `AxiomEqualWorlds` | Where all humans live the same life, the metric ranks as for one of them alone. | holds | hold |
| `AxiomGroups` | The values of two groups in one world fix the value of the whole. | iff `ξ = η` | iff `ξ = θ`; holds |
| `AxiomTiming` | It does not matter when chance is resolved. | holds | hold |
| `AxiomPast` | Only what can still come counts. | holds | hold |
| `AxiomSameLater` | Two futures compare in the same way before and after a sure move. | holds | iff `ξ = η = θ` |
| `AxiomRecursion` | The value is a function of the power now and of one mean of the next values (sure waits). | holds | iff `ξ = η = θ` |
| `AxiomCutHumans` | What lies beyond a cut matters only through one value per human. | iff `ξ = η` | iff `ξ = η = θ`; iff `θ = η` |
| `AxiomPrefix` | A common first stay does not matter. | holds | iff `ξ = η` |
| `AxiomTimes` | Times at which two worlds agree do not matter. | holds | iff `ξ = η` |
| `AxiomWeakPast` | Who had less before does not count for less now. | holds, with equality | iff `η ≤ ξ` |
| `AxiomWeakPastMore` | Who had less before counts for more now. | fails | iff `η < ξ` |
| `AxiomExchangeTimes` | What happens during two stays may be exchanged if they have the same discounted length. | holds | hold |
| | The same for stays of the same duration. | fails | fail |
| `AxiomStretch` | A stretch of time may be replaced if no human alone sees a difference (sure stretches). | iff `ξ = η` | hold |
| `AxiomFutureEquity` | If the present gives up at most what every later time gains, and stays the stronger, that is not worse. | iff `1/2 ≤ e^(−r D)`, with `D` the longest present stay | both: the same for `ξ = η`, only for `D = 0` if `ξ ≠ η` |
| | The same for any gain of the later times. | fails for `D > 0` | fail |
| `AxiomPrefixRates` | A common first stay does not matter, also if humans discount at different rates. | holds: it uses one rate for all | a metric with own rates iff `ξ = η` and all rates are equal |

## 4. Births and deaths: who is counted

`Trial/Power/Births*.lean`, `Newborn.lean`. The columns are four rules for who counts in the sum over the
humans: all humans of the model (the note), those who are alive at some time, those alive in the
situation in question, and those alive now.

| Axiom | Sentence | all (the note) | ever alive | alive there | alive now |
|---|---|---|---|---|---|
| `AxiomDummy` | A human who is alive in no situation changes nothing. | fails | holds | holds | holds |
| `AxiomAbsent` | A human who is alive in no situation that can still come changes nothing now. | fails | fails | holds | holds |
| `AxiomDead` | The dead do not count. | fails | fails | holds | holds |
| `AxiomUnborn` | The unborn do not count. | fails | fails | fails | holds |
| `AxiomDeath` | An earlier death is no gain. | holds, equal | holds, equal | fails | holds, equal |
| `AxiomDeathPasses` | An earlier death is no gain, also where the dying acted before: the dead have at most the power they would have had alive. | holds | holds | fails | holds |
| `AxiomCutSet` | A model can be cut if the values at the cut are given for the same set of humans. | holds | holds | holds | holds |
| `AxiomCutOwn` | It can be cut if the rule's own values at the cut are given. | holds | holds | holds | fails |
| `AxiomSameOrder` | The robot ranks alike now and later. | holds | holds | holds | fails |
| `AxiomNewborn` | Of two branches that run alike for all others, the one that gives humans who are not yet born more power has the greater value now. | holds | holds | holds | fails |
| `AxiomNewbornNext` | The same from the next situation on, where the newborn already live. | holds | holds | holds | holds |
| `AxiomLaterLoss` | A loss of power of humans who are not yet born is a loss now. | holds | holds | holds | fails |
| `AxiomTradeLater` | A trade that takes later power from humans who are not yet born, and who would then have as much as the traders, is no better than the same trade against the traders' own future. | holds, equal | holds, equal | holds, equal | fails |
| `AxiomOneLevel c` | Births and deaths have one level: a birth into the power `x`, or to live on with `x` instead of dying, changes nothing exactly if `x = c`, where `c` is the power that is entered for the unborn and the dead. | holds | fails | fails | fails |

For one moment, `Trial/Power/BirthsMoment*.lean` has eleven more axioms (mere addition, repugnant and
sadistic conclusion, critical levels and others) for the total, the mean, a critical level, and the
total with the dead and the unborn at a given power.

## 5. What one human or one group can bring about

`Others*.lean`, `Volumes.lean`, `Rewriting.lean`, `KeepOpen.lean`; `uncertain_iff` is in
`ChannelsMixtures.lean`. A round with a second player is read through the human's menu against the
believed behaviour of the other.

| Axiom | Sentence | The note's metric | Another version |
|---|---|---|---|
| `AxiomSameScope` | Which goals are within reach at all follows from the rules of the game, for all beliefs that exclude no act of the other player. | holds | fails for "within reach from the chance 1/2 on" |
| `AxiomRightsOnly` | Power follows from the rules: every goal has the same chance for all beliefs about the other player. | fails | the guaranteed chance meets it |
| `AxiomOthersLose` | If the other player loses options, no goal becomes less attainable. | fails | the guaranteed chance meets it |
| `AxiomUncertain`, `AxiomUncertainPower` | Not to know which of two behaviours the other has does not help: the chance of a goal is at most the average of the two cases, and power at most the greater of the two. | hold, the second iff `ζ ≥ 1` | fails for the worst own act |
| `AxiomAnnex` | To take over the decision of the other player does not lower power. | holds | fails for the worst own act |
| `AxiomCoalition` | A group that decides jointly has at least the power of each member, for the same goals. | holds | fails for the worst own act |
| `AxiomGroupAtMost` | The power of a group is at most the sum of the powers of its members, each times its number of humans. | fails for all numbers of humans (`ζ ≥ 1`) | |
| `AxiomGroupAtLeast` | It is at least this sum. | iff the two members stand for at most one human together | |
| `AxiomNullHuman` | Humans without any choice do not change which of two situations has more power, if the same happens to them in both. | holds | |
| `AxiomNullHumanAny` | The same without the condition. | fails for `ζ > 1` | iff all menus of one option have the same power |
| `AxiomUncontrollable` | A goal that the human cannot influence does not change comparisons, if its chance is the same in both situations. | holds | |
| `AxiomUncontrollableAny` | The same without the condition. | fails | |
| `AxiomLessDemanding` | A less demanding goal is at least as attainable. | holds | fails for one who chooses in proportion to the chances |
| `AxiomMediated` | Power through another agent is bounded by each link. | iff `ζ ≥ 1` | |
| `AxiomDeathLeast` | A dead human has at most the power of the same human alive, who can also do nothing. | holds | fails for the worst own act |
| `AxiomDeathLeastAny` | … at most the power of any living human. | fails for `ζ > 1` | holds for `ζ = 1`, equal volumes, no waiting |
| `AxiomDefer` | To choose after an observation gives at least the power of choosing before it. | holds | fails for the worst own act |
| `AxiomRewrite` | Rewriting a game changes nothing, if the goals and what the plans attain of them stay the same. | holds | fails for the number of options |
| `AxiomAtOnce` | Several choices in a row, written as the one choice of a plan, give the same power. | fails: it also counts what is reached on the way | holds for the count of complete plays |
| `AxiomSymmetric` | Two humans in symmetric positions have equal power. | holds | fails for the chance of one named outcome |
| `AxiomKeepOpen` | Of two actions of the robot, one that keeps at least the same options open for every human at every later time gives at least as much long-term power. | holds | for each order iff the power of a menu grows with the menu; fails for the rise of power over time |

`Volumes.lean`: the note's metric never rises when outcomes pass through a channel and their volumes with
them, for `ζ ≥ 1` and if nothing comes earlier behind it; for `0 < ζ < 1` it can.

## 6. Freedom of choice: the options of one human

`Options*.lean`. A menu is a finite set of options, each a law of the landing. In the note a
waypoint is by default the pair of the own act and the landing; goals that read the landing only are
a variant. The verdicts differ, because with the act a second way to the same landing is a further
waypoint. So the table has both. Where an axiom fails with the act only because it takes two acts
with the same law for one option, there is a second reading in which acts keep their names; it is
given too, and both versions of the metric meet it (`acts_named`). A statement on one round holds
for several rounds too where it follows from `AxiomEveryGoal`, on the menu of plans
(`tree_options`).

(A) stands for: `ζ = 1`, and all landings are equally far in time.

| Axiom | Sentence | Goals on the landing | Goals on act and landing | A metric that fails, or another version |
|---|---|---|---|---|
| `AxiomEveryGoal` | A menu that serves every goal at least as well gives at least as much power. | holds | holds for goals that read the act; for goals on the landing: fails | the number of different options |
| `AxiomMenuOnly` | Power depends only on what the human can bring about: two menus with the same lotteries, mixtures included, give equal power. | holds | fails; with the same acts (`AxiomSameActs`): holds | the number of options |
| `AxiomMoreOptions` | More options do not lower power. | holds | fails; with more acts (`AxiomMoreActs`): holds | one who chooses blindly |
| `AxiomCoins` | To toss a coin between options is no further option. | holds | fails; if the goals read the act that the coin picks (`AxiomCoinPicks`): holds | the number of different options |
| `AxiomNeverBetter` | An option that is never the best one, for no goal that counts, adds nothing. | holds | fails: no further act is without use | the number of different options |
| `AxiomCopy` | A second copy of an option adds nothing. | holds | fails | the number of options |
| `AxiomNewOutcome` | A new option, the same for two menus, that surely leads to an outcome out of reach before does not change which menu has more power. | holds | holds | the chance of a goal that two outcomes attain |
| `AxiomCommonOption` | The same for any new option. | fails | holds | |
| `AxiomFlexibility` | Of two or more different options, some one is missed if it is lost. | up to two outcomes | holds | |
| `AxiomNoHelp` | Options that do not help a menu do not help a larger one either. | holds | holds: every further act helps | the chance of the outcome that is hardest to reach |
| `AxiomOverlap` | The power of the options of two menus together plus that of the options that both have is at most the sum of the two powers. | holds | fails; for sets of acts (`AxiomOverlapActs`): holds | the chance of the outcome that is hardest to reach |
| `AxiomCloseMenus` | Menus that are close have close power. | holds | fails; if the acts correspond (`AxiomCloseActs`): holds | the number of different options |
| `AxiomAttributes` | Where nothing depends on chance, power counts, on one scale `2^(κ I)`, attributes, each with its weight, that some option has. | holds | holds | the number of options, without the logarithm |
| `AxiomTwoOptions` | Two different options give more power than each alone. | holds | holds | the chance of one outcome |
| `AxiomFurther` | To move the second of two options further away from the first does not lower power. | holds | iff (A) | one who chooses blindly |
| `AxiomDrawnApart` | Two options that are drawn apart around the same middle give more power. | holds | iff `ζ > 1` (two landings or more) | one who chooses blindly |
| `AxiomDissimilar` | One number of difference for pairs of options, the same for each option and itself, tells which pair gives more power. | iff (A) | iff (A) | |
| `AxiomChoiceHelps` | To be left with one of one's own options gives at most the power of the menu. | holds | holds | one who chooses blindly |
| `AxiomLeastPower` | No choice is least power, whatever happens. | iff (A) | iff (A) | |
| `AxiomSameFate` | Without a choice it does not matter which sure outcome comes, among outcomes of equal volume and time. | holds | holds | the chance of one outcome |
| `AxiomNoChoice` | Without a choice it does not matter which lottery decides. | iff (A) | iff (A) | |
| `AxiomBestOptionGoal` | For one goal a menu is as good as its best option. | holds | holds | one who chooses blindly |
| `AxiomBestOption` | For power it is as good as one of its options. | only for a single outcome | fails | |
| `AxiomChanceInclusion` | If a larger menu gives more power than a part of it, it still does after the same move of chance. | holds | iff (A); if acts keep their names (`AxiomChanceMoreActs`): holds | the number of outcomes that can be made sure |
| `AxiomChanceFirst` | The same move of chance before two situations does not change which has more power. | holds if the result of the move is a waypoint; else (`AxiomChanceHidden`) iff `ζ = 1` | holds; else fails | the longest play |
| `AxiomChanceAverage` | On some scale the value before a move of chance is the mean of the values after it, up to a fixed amount and a fixed factor; the results of the move share one volume and take no time. | holds if the result of the move is a waypoint; else (`AxiomChanceLinear`) iff `ζ = 1` | holds; else fails | the longest play |
| `AxiomFailure` | The same chance of a failure does not change which of two menus gives more power. | holds if the failure is no waypoint; else iff `ζ = 1` (two outcomes) | holds if the failure is no waypoint | the number of outcomes that can be made sure |
| `AxiomDifference` | Only what the choice changes counts: the greatest minus the least chance of each outcome. | iff there are two outcomes and (A) | fails | holds for `widthPower` |
| `AxiomPrevention` | The power to attain outcomes and the power to prevent them rank menus alike. | two outcomes: holds; more: fails (equal volumes, no time) | only if `ζ = 1` | |
| `AxiomReveals` | The ranking of menus tells the volumes of the goals, up to a common factor. | iff `ζ ≠ 1` | iff `ζ ≠ 1` | `ζ = 1` |
| `AxiomNeutral` | Outcomes of equal volume and time can swap names. | holds | holds | the chance of one outcome |
| `AxiomProduct` | The power over two unrelated situations is the sum of the two powers. | holds, if to stay is a goal of each; with joint waypoints only (`AxiomProductJoint`): fails | holds, if to stay is a goal of each | the count itself |

"iff (A)" is for two landings or more. The version that counts only what the choice changes,
`widthPower`, is the metric itself as soon as there are two acts and the goals read the act
(`acts_width`).

## 7. Channels, chance and information: axioms that name no goal

`Channels*.lean`. These sentences compare what one human can bring about in two situations, on one
round. The outcome may pass a channel that nobody steers: noise, a loss, a coarser description. In
the first reading the volumes of the outcomes go through the channel together with their chances;
with volume 1 on
both sides the verdicts differ.

| Axiom | Sentence | The note's metric, for `ζ > 0` | A metric that fails, or another version |
|---|---|---|---|
| `AxiomChannel` | No power is gained behind a channel, if nothing comes earlier behind it. | iff `ζ ≥ 1`; all volumes 1 (`AxiomChannelOnes`): iff `ζ = 1` | the number of outcomes within reach |
| `AxiomCoarser` | No power is gained by a coarser description; merged outcomes add up their volumes. | iff `ζ ≥ 1`; merged outcomes of volume 1 (`AxiomCoarserOnes`): iff `ζ ≤ 1` | |
| `AxiomSimulated` | What can be simulated from a menu gives no more power than the menu. | iff `ζ ≥ 1` | the number of outcomes within reach |
| `AxiomSplit` | A distinction that nobody controls changes nothing: the parts of an outcome share its volume. | holds | the number of outcomes within reach |
| `AxiomReliable` | Two sure outcomes give more power than two lotteries, each over outcomes of its own, all of the same volume. | iff `ζ > 1` | the number of outcomes within reach |
| `AxiomUnreachable` | An outcome that can never be reached changes nothing. | holds | the metric with all sets of outcomes as goals |
| `AxiomCoordinates` | Other names for the outcomes change nothing, if volumes and times go along; also for a continuum of outcomes. | holds | volumes that are lengths in the coordinates in use, `ζ ≠ 1` |
| `AxiomLoss` | A chance that the outcome is lost does not raise power; to be lost is an outcome with its share of the volume. | iff `ζ ≥ 1`; if to be lost belongs to no goal (`AxiomLossNoGoal`): holds | the number of outcomes within reach |
| `AxiomLossMean` | To lose the outcome with the chance `ε` scales power in a fixed way: on one scale it is the mean of the two extremes. | holds; on the scale of bits: fails | the number of outcomes within reach |
| `AxiomNoise` | Noise from a fixed source does not raise power; it spreads in proportion to the volumes. | iff `ζ ≥ 1`; for every law of the noise (`AxiomNoiseAny`): iff `ζ = 1` | the number of outcomes within reach |
| `AxiomSureNumber` | If nothing is random, power tells the number of outcomes that one can choose. | holds: `(1/ζ) log₂(1 + n)` | the number of options |
| `AxiomReachCeiling` | Power is at most that of a choice among as many sure outcomes as are within reach. | holds | the number of options |
| `AxiomOptionCeiling` | … among as many sure outcomes as there are options. | iff `ζ ≥ 1` | the number of outcomes within reach |
| `AxiomApart` | The powers of two separate sets of options add up, on one scale. | holds: the count above 1 | the chance of the surest outcome |
| `AxiomToggle` | A free choice between two things, beside all else, adds a fixed amount of power. | holds: `1/ζ` bits; with joint waypoints (`AxiomToggleJoint`): fails | the chance of the surest goal |
| `AxiomSeparable`, `AxiomProfile` | Power is an increasing function of a sum of contributions of the single outcomes; so it depends only on how surely each can be reached. | hold | the number of options |
| `AxiomAverage` | If the others draw, unseen, between two behaviours, power is at most the average, on one scale. | iff `ζ ≥ 1`; on the scale of bits: fails | |
| `AxiomChanceSeen` | If chance draws one of several situations, and one sees which, power is the average of the powers there, on one scale. | holds; on the scale of bits: fails | the number of outcomes within reach |
| `AxiomProportion` | A change of the chances by at most `ε` changes power by at most a constant times `ε`. | iff `ζ ≥ 1` | |
| `AxiomInfoFloor` | Power is at least the information that the outcome carries about the option. | iff `ζ ≤ 1` | |
| `AxiomCounts k` | `2^(k I)` is an expected number of goals attained, each in `k` attempts of `k`. | iff `ζ = k` | |
| `AxiomGuess` | Power tells how far the outcome betrays the option. | iff `ζ = 1` | |
| `AxiomRate` | Power is the greatest rate at which one can send messages through the outcome. | fails | |
| `AxiomEndsOnly` | Power depends only on what one can bring about at the end. | fails: stop-overs are goals too; for the whole course (`AxiomRewrite`): holds | |

## 8. Several rounds: axioms that name no goal

`Rounds*.lean`. A person decides in several rounds (`Tree`). In the axioms on two games the goals of
the pair are the pairs of a goal of each game, and to stay is a goal of each; in the stricter
reading the pair is one more game with joint waypoints. Verdicts for `ζ > 0`.

| Axiom | Sentence | The note's metric | A metric that fails, or another version |
|---|---|---|---|
| `AxiomNextPowers` | Power depends only on the next round and on the powers that can come after it. | holds | the same metric with a look-ahead of two rounds |
| `AxiomHorizon` | If the world goes on after some ends, power now does not fall. | holds | the count of complete plays only, `ζ > 1` |
| `AxiomBetween` | If a second game depends on how the first ended, power lies between that with the worst and that with the best second game. | holds; with the sum of two powers in place of the sequence: the upper bound (`AxiomSumAtMost`) holds, the lower one (`AxiomSumAtLeast`) fails | a look-ahead of two rounds; the count of complete plays meets both bounds |
| `AxiomTogether`, `AxiomSameGameTogether` | The power over two independent games played at the same time is the sum of the two powers; so the same game `n` times gives `n` times the power. | hold; as one game with joint waypoints (`AxiomTogetherTree`, `AxiomTwiceTree`): fail | the number of plans |
| `AxiomAfter`, `AxiomAnyOrder` | The same for two games one after the other, each discounted from its own start; so their order does not matter. | hold; as one game with its itineraries (`AxiomAfterTree`, `AxiomAnyOrderTree`): fail | the number of plans; the count of complete plays meets `AxiomAfterTree` and `AxiomAnyOrderTree` |
| `AxiomImpatient` | If everything comes later, there is less power. | iff `r > 0`; if the wait ends at a waypoint of its own: fails | the metric without discounting |
| `AxiomDelayOrder` | A common wait does not change which of two situations has more power. | holds, also if the wait ends at a waypoint; that it takes away the same number of bits everywhere (`AxiomDelayShift`): iff `r = 0` | the discount `1/(1 + d)`, `ζ ≠ 1` |
| `AxiomCutRound` | A stretch in which nothing is decided may be described as an event of its own. | holds if it ends at no waypoint; else fails | a discount for each event in place of each unit of time |
| `AxiomStateCopies` | States that differ only by name count as one: the copies of a state share its volume, and nobody can steer between them. | holds; if one can steer between them (`AxiomMergeStates`): fails | all volumes 1, `ζ ≠ 1` |
| `AxiomWritten` | To write down a choice before its results come changes nothing. | holds; if the record is a waypoint (`AxiomWrittenState`): fails | the number of plans |
| `AxiomSeeing` | If seeing what chance did lets one bring about some end with a greater probability, it gives strictly more power. | one round, goals on the end: holds; several rounds, what chance did is a waypoint (`AxiomSeeingRounds`): fails | the number of outcomes within reach |
| `AxiomOnlyOptions`, `AxiomPairing` | Power depends only on what one could do, not on how one would act for each goal; nor on which behaviour belongs to which goal. | hold: the metric reads no behaviour | the form that counts what the behaviour attains (`aimedPower`) |
| `AxiomGoodAim`, `AxiomRenameGoals` | Any two behaviours that aim well at every goal give the same power; goals can swap names together with all that belongs to them. | hold, also for `aimedPower` | the chance to act twice in the same way; the capability for one named goal |
| `AxiomMoreRational` | If one attains no goal worse, power does not fall. | holds, also for `aimedPower` | the chance to act twice in the same way |

- **One game after another, exactly.** With the count `V` and the count `B` of complete plays, the
  sequence of two games has `V + B (V' − 1)` (`Tree.count_andThen`). So its power is at most the sum
  of the two powers, and equal to it only if one of the games is empty (`power_andThen`).
- **Itineraries and seeing.** An itinerary names every waypoint, also those that chance decides. So
  one who cannot see where one is attains each itinerary with the same probability as one who can,
  and has the same power (`SameActs.power_unseen`). For other goals, seeing gives more power exactly
  if some goal is attained with a greater mean (`goalPower_lt_iff`).
- **Soft choices.** One who chooses softly attains, over several rounds, some goal worse although
  the choice becomes sharper (`softValue_falls`).

## 9. What is open

- The axioms of Section 7 are about one round (`AxiomEndsOnly`: two). A failure holds for whole
  models too; that an axiom holds is proved for one round only. `AxiomSureNumber`,
  `AxiomReachCeiling` and `AxiomOptionCeiling`, read with the ends of a game as outcomes, fail for
  whole models, since stop-overs count too [by hand: one plan that surely passes two waypoints of
  volume 1 has the count 3, a choice among one sure outcome has 2].
- A list of axioms that singles out the formula with `AxiomSeparable` is not made.
- `AxiomPrevention` for unequal volumes or times is not examined; with goals on act and landing it
  is not shown that `ζ = 1` is enough. `AxiomFailure` with a failure that is a waypoint and
  `AxiomProductJoint` are examined for goals on the landing only.
- These axioms of the Sections 2 and 3 are stated for worlds without chance: `AxiomTransferLives`,
  `AxiomCrossNotBetter`, `AxiomCrossWorse`, `AxiomNeutralNoGain`, `AxiomNeutralCostly`,
  `AxiomSmoothing`, `AxiomLaterLife`, `AxiomPrefix`, `AxiomTimes`, `AxiomWeakPast`,
  `AxiomWeakPastMore`, `AxiomExchangeTimes`, `AxiomStretch`, `AxiomFutureEquity`,
  `AxiomPrefixRates`.

## 10. A pattern in the tables

For `ξ = η = θ` the three orders are one metric (`Agree.lean`), and it meets every axiom of the
Sections 2 and 3 whose condition is one on these exponents alone, except those that ask for a strict
difference: `AxiomTellsTrades`, `AxiomCrossWorse`, `AxiomNeutralCostly`, `AxiomFairCoinBetter` and
`AxiomWeakPastMore`.
For `ξ ≠ η` the axioms divide the orders: those that look at each situation (`AxiomMoments`,
`AxiomPrefix`, `AxiomTimes`, `AxiomSameLater`, `AxiomRecursion`) hold for the note's metric and fail for
the orders through lives; those that look at each life (`AxiomPareto`, `AxiomUnconcerned`,
`AxiomOwnTrade`, `AxiomTransferLives`, `AxiomGroups`) do the opposite for `timeChanceHumans`.

**Which order gives more** (`OrdersCompared.lean`). The note's metric never exceeds
`timeHumansChance` if and only if `η ≤ ξ`, and never falls below it if and only if `ξ ≤ η`; the same
holds for `timeHumansChance` against `timeChanceHumans` with `θ` in the place of `η`. For
`humansTimeChance` with any three exponents, `AxiomCommonFate` holds iff `θ ≤ ξ` and `η ≤ ξ`, and
`AxiomNoCatastrophe` iff `ξ ≤ θ` and `ξ ≤ η`: the condition on `η` comes from two humans who are
weak at different times.
