# Population ethics: which axioms are here, and what follows from them

*28 December 2026. Written by a second session at the user's request; the main session has since put
its calculations into Lean and corrected one of them (batch 133, files `Trial/Power/Births…`). The
note compares versions and recommends none (ruling 119). **[Lean]** marks what is proved in the
repository, **[by hand]** a calculation on paper.*

## 1. The question and a short answer

Population ethics asks how to compare outcomes in which different people live, or different numbers
of people. After an overview of its literature the user asked on 28 December: "From those surveys,
do we have all the relevant axioms imported into our framework? Or could we do that to make a better
decision regarding the question who counts and so on?"

* *The core was here already* (Section 2): the total, the mean, a critical level, divisors of any
  kind, and three rules over time, with verdicts and with complete lists of axioms.
* *The general conflicts are new* (Section 3, **[Lean]**). The tables showed version by version
  which axiom fails. Three conflicts hold for *every* ranking that meets the axioms on groups of
  equal number.
* *Some conditions, families and rules are new* (Sections 4 to 6, **[Lean]**). One condition changes
  a verdict: beside others who are the same in both options, the mean does not avoid the repugnant
  conclusion.
* *For the decision* (Section 7) this shows what each answer costs. It does not give the answer.
* Section 8 says what is still missing.

## 2. What is here

| In the literature | In the repository |
|---|---|
| total, average and critical level (Blackorby, Bossert and Donaldson 2005) | versions with verdicts (`Trial/Power/BirthsMomentVerdicts.lean`) and complete lists of axioms (`Births.total_iff`, `Births.mean_iff`, `Births.critical_iff`) |
| variable value (Hurka 1983; Ng 1989) | any divisor `u(N)`, and which `u` an axiom leaves (`Births.numbers_iff`) |
| repugnant conclusion (Parfit 1984), sadistic conclusion (Arrhenius 2000) | `AxiomNoRepugnant b`, `AxiomNoSadistic b`, `AxiomNoSadisticTime c b`, each with a level `b` |
| mere addition (Parfit 1984) | `AxiomAddition`, `AxiomAdditionTime c`: from *some* power on |
| births are neutral (Narveson 1973; Broome 2004) | `AxiomNeutralBirths`, `AxiomNeutralBirthsTime c` |
| existence independence, independence of the dead | `AxiomExistence`, `AxiomDead` |
| presentism: only those who live now count | rule (C), `Births.now_iff`, `AxiomUnborn` |
| copies of a population | `AxiomReplication`; with a level over time `AxiomLossCopies` |

## 3. Three conflicts that hold for every ranking

Let a ranking of groups meet the axioms on groups of equal number, `Births.RankEqual`. Then every
group is as good as equally many humans who all have its mean power, and of two such groups of
equals with the same number the one with more power is better (`Births.rankEqual_iff`). The total,
the mean, a level and every divisor are of this kind.

Let `b` be the level just above which a power is called small, `(n, x)` a group of `n` humans with
the power `x`, and let `<` say "is worse than". One step is common to the three proofs, which are in
`BirthsConflicts.lean` **[Lean]**. Let `y < x'`. If enough humans with the power `y` join a group,
its mean power is below `x'`; so the group is then worse than equally many humans with the power
`x'`, also if these have some others beside them (`RankEqual.many_lt`).

1. **Mere addition from `b` on leads to the repugnant conclusion above `b`**
   (`RankEqual.repugnant_of_addition`; the mere addition paradox, Parfit 1984). Let it never be
   worse to add humans who have more than `b` (`AxiomAdditionFrom b`). For any `(n, x)` and any
   `x' > b` take `y` between `b` and `x'`. Then, for large `K`,

   `(n, x) ≤ (n, x) + (K, y) < (n + K, x')`.

2. **No sadistic conclusion for `b > 0` leads to the repugnant conclusion above `b`**
   (`RankEqual.repugnant_of_noSadistic`). So `AxiomNoSadistic b` and `AxiomNoRepugnant b` exclude
   each other. Let a few of the `n` humans, `ε` of them, be powerless, and let the others have the
   power `w ≥ x` with which the group is as good as before. Then, for large `K`,

   `(n, x) = (n − ε, w) + (ε, 0) ≤ (n − ε, w) + (K, y) < (n − ε + K, x')`.

3. **Arrhenius's two weak conditions exclude each other** (`RankEqual.not_nonSadism_quality`; 2011).
   As far as the proof needs them, they say:
   * *weak non-sadism* (`AxiomWeakNonSadism b`): there are a power `a < b` and a number `n₀` such
     that it is never better to add `(n₀, a)` than to add any number of humans with any power above
     `b`, whatever group they join;
   * *weak quality addition* (`AxiomWeakQuality b h`): for every group `X` there are groups
     `(n₁, u)`, with `u` at least `h`, and `(m, a')`, with `a' < b`, and a power `y₀ > b`, such that
     it is at least as good to add `(n₁, u)` to `X` as to add `(m, a')` together with any number of
     humans with any power above `b` and up to `y₀`.

   Take `(n₀, a)` from the first condition, and `X = (n₀, a)`. The second condition gives `(n₁, u)`,
   `(m, a')` and `y₀`. Read `(n₀, a) + (n₁, u)` in both ways. Let `b < y < y₀`. For large `K`, and
   with `k` such that the numbers agree in the last step,

   `(n₁, u) + (n₀, a) ≤ (n₁, u) + (K, y) < (n₀, a) + (m, a') + (k, y₀) ≤ (n₀, a) + (n₁, u)`.

   This needs no large group `X`, since the first condition is asked for every group beside.

The other three conditions of Arrhenius's theorem compare groups of equal number. *Egalitarian
dominance* and *non-elitism* hold for every ranking with `Births.RankEqual`
(`RankEqual.dominance`, `RankEqual.nonElitism`). *General non-extreme priority* holds exactly if the
order of the mean is not negative (`nonExtreme_iff`): with a negative order the most powerful count
most, and a gain for one human can outweigh any number of others. (An earlier version of this note
said that every ranking with `Births.RankEqual` meets it.) If no gain of one human compensates
everything (`AxiomNoCompRank`), the order is positive. So his impossibility theorem holds here with
`Births.RankEqual` and `AxiomNoCompRank` in the place of the three conditions
(`RankEqual.arrhenius`).

**The same without numbers** (batch 141, `BirthsEvery.lean`, **[Lean]**). A real number for each
group is much to ask. Let a group now be given person by person, and let groups be compared by any
relation "is at least as good as" that is reflexive and transitive. It need not come from a number,
and it may leave some groups incomparable. Then dominance of equality, no elitism, no extreme
priority, weak non-sadism and weak quality addition still exclude each other (`arrhenius_every`). So
neither lexical orders nor incomplete ones are a way out of Arrhenius's theorem. Arrhenius asks two
of the conditions, no elitism and no extreme priority, for slight differences only. This is enough
here, too (batch 143, `BirthsSlight.lean`, `arrhenius_slight`): call a difference slight if it is at
most `δ`, for any `δ > 0`. Then finitely many slight steps lead from each power to each other one.
Arrhenius assumes this for levels of welfare; views that deny it are discussed by Thomas and by
Carlson.

*Neighbouring powers.* Say that a power `x` outranks a power `x' < x` if some number of persons with
`x` is at least as good as any larger number of persons with `x'`. If groups can always be compared
and dominance of equality holds, then there is no repugnant conclusion above `b` only if, for every
`ε > 0`, there are two powers above `b`, at most `ε` apart, of which the higher one outranks the
lower one (`PersonNoRepugnant.neighbours_outrank`). This can have two reasons. Under the total, or a
level `c > b`, more persons with a power below `c` are a loss. Or more persons are a gain, but no
number of them makes up for the small difference. Then there is a jump, as under a threshold
(Section 5).

## 4. Further conditions, with their verdicts

One moment, `ξ > 0`, `b ≥ 0`, and `b > 0` in the lines 5 and 6. "Holds" says that the version meets
the condition. The last column is the divisor `u(N) = N^θ` with `0 < θ < 1`, and
`c_θ = log₂(1/θ)/ξ` (Section 5). The total of all humans, with a power `z` for those who do not
live, ranks like the level `z`. All lines are **[Lean]**: for the total and a level
`RanksBy.demands` and `RanksBy.weakDemands` (`BirthsDemands.lean`), for the mean and `N^θ`
`RanksPower.demands` and `RanksPower.weakDemands` (`BirthsDemandsPower.lean`), and for any divisor
in the first line `Births.noRepugnant_iff`.

| | Condition | total | mean | level `c` | `N^θ` |
|---|---|---|---|---|---|
| | no repugnant conclusion above `b`, both groups alone: `AxiomNoRepugnant b` | holds | holds | iff `b < c` | holds |
| 1 | the same beside others: `AxiomNoRepugnantBeside b` | holds | **fails** | iff `b < c` | iff `b < c_θ` |
| 2 | no *very* repugnant conclusion, beside others: `AxiomNoVeryRepugnant b` | holds | fails | iff `b < c` | iff `b < c_θ` |
| 3 | no *strong* sadistic conclusion for `b`: `AxiomNoStrongSadistic b` | fails | holds | iff `b ≥ c` | fails |
| 4 | mere addition from `b` on: `AxiomAdditionFrom b` | fails | fails | iff `b ≥ c` | fails |
| 5 | weak non-sadism for `b`: `AxiomWeakNonSadism b` | fails | fails | iff `b ≥ c` | fails |
| 6 | weak quality addition above `b`: `AxiomWeakQuality b h`, for every `h` | holds | holds | iff `b < c` | holds |

1. *Beside others* (Spears and Budolfson 2021). `AxiomNoRepugnant b` compares `n` humans with the
   power `x`, alone, and `k ≥ n` humans with the power `x' > b`, alone. Now the same group stands
   beside both, and it may be chosen last. Beside a large powerless group, `n` humans hardly change
   the mean, however much power they have, but enough humans with `x'` bring it close to `x'`. (The
   paper does not ask for `k ≥ n`; this is taken over from `AxiomNoRepugnant b`.) If `θ` is below
   the powerlessness at `b`, no group beside has this effect (`RanksPower.no_crowd`).
2. *Very repugnant* (Arrhenius 2003): any given number of powerless humans joins the `k` humans.
3. *Strong sadistic*, the mirror image of the repugnant one: for every group of powerless humans
   some group, at least as large, of humans who all have more than `b` is worse. If a ranking has
   existence independence, then at every level `b` exactly one of the two conclusions arises
   (`one_conclusion`): the repugnant one if `b ≥ c`, the strong sadistic one if `b < c`.
4. `AxiomAddition` asks for some power from which on a birth is no loss. This condition names the
   power, as conflict 1 needs it.

## 5. How many numbers are left

*A level.* Let a ranking meet `Births.RankEqual`, no compensation (`AxiomNoCompRank`), and existence
independence (`AxiomSeparable`). With a condition of regularity on the numbers of humans exactly the
rankings by

`∑_h ω_h 2^(−ξ I_h) − k N`, where less ranks higher,

are left, with `ξ > 0` and one real `k` (`level_family`, `BirthsFamilies.lean`, **[Lean]**). The
total is `k = 0`. For `0 < k ≤ 1` it is the critical level `c = log₂(1/k)/ξ`; that case was proved
before for a given `c` (`Births.critical_iff`). For `k > 1` every birth is a gain, and for `k < 0`
every birth is a loss that is larger than under the total. So the total and the levels are one
family with one number `c` between 0 and ∞: the power with which one more human is neither a gain
nor a loss. The mean is outside.

*A level relative to the group.* Let a ranking of the same kind meet, instead of existence
independence, a *common shift* (`AxiomShiftAll`: if everybody gains the same, no comparison changes)
and *copies* (`AxiomCopies`: if every human is replaced by the same number of humans with the same
power, no comparison changes). With the same regularity the rankings by

`(∑_h ω_h 2^(−ξ I_h)) / N^θ`, where less ranks higher,

are left, with one real `θ` (`power_family`, **[Lean]**): `θ = 0` is the total and `θ = 1` the mean.
If the mean power of a group is `P̄`, then a human with the power `P̄ + log₂(1/θ)/ξ` who joins is
neither a gain nor a loss, to first order in the number of those who join (`birth_rate`). So again
one number is left, now a distance from the group: ∞ for the total, 0 for the mean. A level meets
copies, too (`copies_of_level`), but only the total is in both families (`both_families`).

*The condition of regularity* (`AxiomFewMore`): there is some group of equals such that a few more
humans can be compensated by some change of the common power. It says no more about how numbers and
powers weigh against each other. Each axiom of the two lists is needed, this one too
(`level_needed`, `power_needed`, `BirthsFamiliesNot.lean`).

*A range of levels.* A group counts as better only if it is better for every level in `[c₁, c₂]`.
Then some groups cannot be compared (Rabinowicz 2009; Gustafsson 2020). `BirthsRange.lean`,
**[Lean]**, with the two ends deciding (`atLeast_iff_ends`, `better_iff_ends`):

* There is no repugnant conclusion above `b` iff `b < c₂` (`range_repugnant`), and no sadistic one
  for `b > 0` iff `c₁ ≤ b ≤ c₂` (`range_sadistic`). So both are avoided for `c₁ ≤ b < c₂`, and the
  strong sadistic one, too (iff `c₁ ≤ b`, `range_strongSadistic`). This does not contradict
  conflict 2, since "is not better than" is not transitive here.
* With "at least as good as", weak non-sadism holds iff `b ≥ c₂` and weak quality addition iff
  `b < c₁`, so never both. With "is not worse than" it is `b ≥ c₁` and `b < c₂`
  (`range_weakNonSadism`, `range_weakQuality`).
* The price: exactly if `b < c₂`, every group of powerless humans is not worse than some group of
  humans who all have more than `b` (`range_price`).

A range is not a `Births.Version`, since versions are real numbers; it is stated as a relation.
*What can a robot do with options that cannot be compared?* Three answers (batch 141,
`BirthsRangeRule.lean`, `Trial/Rules/HierRange.lean`, **[Lean]**):

* *Only avoid what is worse for every level.* This excludes nothing in the long run: from any group
  the robot gets to any other one in two steps. First enough persons are born who have a power
  inside the range, and from there everything is allowed (`range_anywhere`).
* *Choose by odds* that read how much worse an option is for the two ends of the range. If only
  differences matter, and what is at least as good for both ends is at least as likely, then the
  odds are exponential with one weight for each end (`rangeOdds_iff`), and the robot follows the
  soft rule for one single level of the range (`rangeOdds_level`). So nothing is left of the range.
* *Have a limit for each end*, measured from a default plan (Section 9.9 of
  `notes/proposed-rule.md`). A birth is charged for what the person lacks to the upper end `c₂`, and
  to prevent a birth is charged for what the person has beyond the lower end `c₁`
  (`rangeExcess_birth`). So the robot leaves births with a power inside the range as they are in its
  default. If it keeps one account for each end, it has a promise for every level of the range:
  along the play the powerlessness that goes with this level is on average at most the one under the
  plan plus what the larger of the two accounts allows (`range_promise`), and such a behaviour
  always exists (`exists_range_rule`).

*Views with a threshold* (batch 141, `BirthsThreshold.lean`, **[Lean]**). Some views say that enough
persons with at least the power `T` outrank any number of persons with less. The simplest one counts
the persons above `T` first, and only if this number is the same it looks at the loss against a
level. It can be given by a real number (`threshold_number`).

* With the level `b > 0` and a threshold `T > b` it has neither the repugnant conclusion above `b`
  nor the sadistic one for `b`, and it meets dominance of equality, weak non-sadism and weak quality
  addition (`threshold_holds`).
* It pays with no elitism, no extreme priority and the common shift (`threshold_fails`): any number
  of persons below `T` may lose any part of their power for one person who crosses `T`
  (`threshold_sacrifice`).
* No version of it can do better: a reflexive and transitive way to compare groups that puts some
  number of equals, beside every group, above any number of persons below `T > b` fails one of
  dominance of equality, no elitism, no extreme priority and weak non-sadism (`threshold_price`).

## 6. Who counts over time

The rules (A), (B) and (C) see of each human whether it lives now and whether it lives there, where
the sum is taken (`Births.SeenKind`). The literature has views that see more, or see it differently.

* *The asymmetry* (Narveson 1973; Frick 2020): a birth with the power `b` or more changes nothing,
  and a birth with less is a loss. At one moment its first half contradicts `AxiomMorePower`. Over
  time it gives a fourth rule (`asymTerm`, `BirthsTimeViews.lean`, **[Lean]**): who lives now adds
  `2^(−ξ x)`, and who does not live now but lives there adds `max(2^(−ξ x) − 2^(−ξ b), 0)`.
  * Births to come are never a gain, and they change nothing if all who are born have at least `b`
    wherever they live (`asym_births`). If the robot chooses whether somebody with the power `x` is
    born, it never does better by the birth, and the birth is as good as none exactly if `x ≥ b`
    (`asym_choice`).
  * *Absent* holds. *Death* holds exactly for `b = 0`, where the rule is (C): the earlier death of
    somebody who is not born yet can remove what this human lacks to `b`. The newborn count in full
    later, so *own values* and the same order now and later fail as under (C) (`asym_verdicts`).
* *Necessitarian* (Singer 1993): somebody who is not born yet counts exactly if the birth does not
  depend on the robot. Rule (C) counts nobody who is not born yet. In Lean the mark says: under
  every policy of the robot the human lives at some time in every play (`Must`, `must_iff`), and the
  rule is (C) with this mark in the place of "lives now" (`necessary`, `necAt`).
  * If all who are sure to live already do, the two rules agree (`necAt_now`). They differ where the
    robot can take power from people who will live in any case: for (C) this is no loss now, for the
    necessitarian rule it is one (`crossing_choice`, an example with one choice).
  * The mark stays until the birth, and as long as nobody's mark changes the present value reads the
    same marks as the later ones (`Must.step`, `necAt_settled`).
  * The mark also exists in degrees: a human counts with the least chance, over all behaviours of
    the robot, that it lives at some time (`OpenHier.surelyLives`, `Trial/Rules/HierViews.lean`,
    **[Lean]**). So a birth with the same chance `c` under every policy counts with the weight `c`.
  * Who is born may depend on small things (the non-identity problem, Parfit 1984); so what counts
    as the same player in a model has a say in this rule, and in (C).
* *Actualist*: those count who will in fact live. This mark depends on the present choice of the
  robot itself. A behaviour that fits its own consequences exists all the same, as long as somebody
  lives whenever the robot decides (`OpenHier.fitsActual_exists`, `Trial/Rules/HierActual.lean`,
  **[Lean]**). It need not be the only one: if the robot decides which of two persons is born, a
  decided robot can settle on either of them, whatever power they would have (`actual_either`). If
  the robot chooses softly enough, exactly one behaviour fits (batch 144,
  `OpenHier.fitsActual_exactly_one`, `Trial/Rules/HierActualWeak.lean`, **[Lean]**). It is enough
  that in each situation `β` times the weight of those who do not live yet is less than `4·ξ` times
  what those who live lack at least, that is their weight times `2^(−ξ m)`, if nobody ever has more
  than `m` bits (`.fitsActual_few_unborn`). Only those need to be counted whose life the next action
  can make more or less likely, and only by how much it can. The number 4 is the best possible
  (`.weak_sharp`). For a more decided robot a further sentence can pick one of the behaviours that
  fit: go backwards from the end, compare the choices that fit by any standard, for example by the
  long-term power in which everybody counts, and break the last ties by the chance that each person
  will live. Then exactly one behaviour is left (batch 143, `OpenHier.actual_picked`,
  `.actual_picked_power`, `Trial/Rules/HierActualPick.lean`, **[Lean]**). Which standard to take is
  a normative question of its own.

*Lists of axioms that leave exactly one view* (batch 141, `BirthsViewLists.lean`,
`Trial/Rules/HierViewLists.lean`, **[Lean]**). All lists begin alike: among those who live now and
there the metric is the published one, and one more player of any kind changes no comparison. That
leaves one term for each kind of player, which is not negative (`kindBase_iff`).

* *The asymmetry* (`asymAxioms_iff`): who lives now counts whether or not they live there; who lives
  neither now nor there changes nothing; the birth of somebody with at least `b` changes nothing;
  and below `b` it does not matter which of two powers somebody has who is to be born, and which one
  somebody who lives now. Each of the four is needed (`asym_each_needed`). The last one says that
  below `b` a power counts as much for those to be born as for the living.
* *Players who count with a weight* (`chanceAxioms_iff`): the weight 0 changes nothing, and a
  positive weight `w` counts like `w` times as many players who live now and there. On a hierarchy
  of models this leaves exactly the metric in which everybody counts with their chance
  (`chance_low`).
* *Which weight?* Who lives counts fully. Who does not live yet counts as after what comes next. If
  this is the mean over what the robot will really do, only the actualist weight is left
  (`lives_unique`; without degrees `sure_unique`). If it is the least value over the robot's
  actions, only the necessitarian weight is left (`surelyLives_unique`; without degrees
  `must_unique`). So the two views differ in one word: what the robot *will* do, or what it *can*
  do.

*What a robot does under these views* is in a table in Section 6.1 of `notes/weighted-metric.md`
(batch 136, **[Lean]**), beside (A), (B) and (C): a death, a birth, more or less power for a person
who is born in any case, and the choice between two persons one of whom will be born. In short:

* The death of somebody with power is more likely than its survival under (B); under (B) with a
  level if the person has less power than the level; and under the mean over those who live there if
  it has less than the others. Under all other rules it is less likely.
* A birth is more likely than no birth under (A) and the actualist view as soon as the person has
  some power; under (B) with a level, and under the mean, if it has enough. Under the asymmetry, the
  necessitarian view and (C) it is never the more likely option.
* Under (C) nothing that happens to the unborn makes a difference. Under the necessitarian view this
  is so for those whose birth depends on the robot.

## 7. What this does for the decision who counts

* *At one moment* two questions are left. First, may others who are the same in both options matter
  (then a common shift can be kept), or may they not (then existence independence is kept)? Only the
  total keeps both (`both_families`). Second, one number: the level `c`, or, if copies change
  nothing, the distance from the group. The table of Section 4 says which conclusions come with it
  at a level `b`; `b` itself is the parameter N21 of `notes/normative-parameters.md`.
* *Over time* the question is which two of *absent*, *death* and *own values* are kept, and whether
  births that do not depend on the robot are treated like the others, and good births like bad ones.
* *Rule (C) stands outside the conflicts* for births that are still to come: it does not count them,
  so it meets `AxiomNeutralBirthsTime` and `AxiomNoSadisticTime`. What it gives up instead is that
  the robot ranks alike now and later (`AxiomSameOrder`), and that a loss of power of the unborn is
  a loss now (`AxiomLaterLoss`); the verdicts are in Section 4 of `notes/axiom-pool.md` **[Lean]**.
* *What the conditions for one moment ask over time* (batch 141, `BirthsAhead.lean`, **[Lean]**).
  They matter to a robot when it chooses who will be born. If it chooses between two groups who
  would be born, its metric compares what the births add, summed over the persons
  (`births_compare`). Let it rank living groups by a level, let who never lives change nothing, and
  let it rank groups alike before and after they are born. Then births to come are ranked by a
  level, too (`bornLoss_level`). So all conflicts of Section 3 hold for them (`ahead_conflict`), and
  whoever avoids the repugnant and the sadistic conclusion for births to come ranks some groups in
  another way before than after they are born (`ahead_price`). The asymmetry and rule (C) do so.
  Their second price: more power for all who will be born is not always better (`asym_ahead`,
  `now_ahead`).
* *Births to come in whole plays* (batch 143, `Trial/Rules/HierBirthParts.lean`, **[Lean]**). If
  persons and times are put together with the same exponent, `η = ξ`, the lack of power over a whole
  play is a sum over persons, for every behaviour, on every hierarchy of models, with chance
  (`OpenHier.long_parts`, `.after_parts`). As long as a person does not count, for example before
  the birth, his or her part is the mean of the later part, discounted by the time until then
  (`.part_waits`). So a robot compares births to come by their mean discounted parts. For `η ≠ ξ`
  the parts of persons who live at the same time depend on each other.
* *The rule that assists within limits* (`notes/proposed-rule.md`, Section 9.9; batch 143,
  `Trial/Rules/HierOwed.lean`, `HierBirthsReal.lean`, **[Lean]**). A robot can have an account for
  each person and pay from it for what its lotteries take from this person. Nothing can be taken
  from somebody who is not born yet (`OpenHier.personLoss_unborn`). So these accounts never speak
  for or against a birth. From the birth on the person has the same promise as everybody else, at
  least the share `1 - A` of the number `V` under the default plan
  (`OpenHier.KeepsLot.person_ge_living`). A lottery that makes each goal of a person less likely by
  the factor `1 - r`, for example because he or she dies with the chance `r`, costs at least `(1 -
  (1 - r)^ζ)(1 - 1/V)` (`OpenHier.personLoss_death`). What the robot does about births is left to
  its limit for long-term power, and there the question who counts comes back. The limit keeps its
  promise for every way to count persons by weights that are not negative and depend on the
  situation only (`OpenHier.KeepsLot.births_le`).
* *With a critical level* the same limit keeps its promise (batch 144,
  `Trial/Rules/HierBirthsLevel.lean`; `Trial/Rules/HierBirthsSigned.lean`, **[Lean]**). The lack of
  all in a situation less the credit for those who live there can then be negative. If persons and
  times are put together with the same exponent, `η = ξ`, the loss that the accounts of the persons
  allow is not a share of this net lack but a number: at most
  `((1 − δ)^(−η/ζ) − 1)·W/ω`, where `δ` is the greatest allowance of a person, `W` the greatest lack
  of all in one situation and `ω` the rate of the discount (`OpenHier.KeepsLot.net_le`,
  `.planned_level`). For `η ≠ ξ` the loss of a situation has either sign and is raised to the power
  `η/ξ` on both sides of zero. The promise holds with the share `(1 − δ)^(−η/ζ)` and an added
  number: at most `(1 − δ)^(−η/ζ)·(1 + b)·((η/ξ)(γ − 1) + (γ − 1)^(η/ξ))·M^(η/ξ)/ω`, where `b` is
  how much a surplus counts against a shortfall, `γ = (1 − δ)^(−ξ/ζ)`, and `M` bounds the sum of the
  weights in one situation (`OpenHier.KeepsLot.critical_le`, `.critical_long_le`,
  `.planned_critical`).
* *Births that cost others something* (batch 144, `Trial/Rules/HierBirthsCost.lean`, **[Lean]**).
  The robot decides whether somebody is born, and after the birth somebody who lives now will have
  less power, for example because the robot will care for the new person, too. The cost is how much
  more this person will lack, and the gain how much less the new person will lack than somebody
  without power, both weighted. If everybody counts, those who are never born included, the birth is
  the more likely choice exactly if the gain is more than the cost. Under (B), (C), the asymmetry
  and the necessitarian view the birth is the less likely choice, whatever the gain
  (`OpenHier.care_seen`, `.care_will`). With a critical level it is the more likely one exactly if
  the new person has so much more than this level that it makes up for the cost (`.care_level`).
  Under the actualist view it is the more likely one exactly if the cost is less than the gain times
  the chance of this birth itself (`.care_will`). So a robot of this kind can settle on the birth or
  against it.
* The axioms show what each answer costs. By conflict 2 every ranking of Section 3 has the repugnant
  or the sadistic conclusion at every level `b > 0`. The axioms do not say which answer is right; a
  recommendation belongs in a paper (ruling 119).

What to keep in mind:

* Power is not welfare. The literature speaks of lives that are worth living or not. Here no power
  is negative, so the level that separates the two has to be named: `b`. For `b = 0` nobody has
  less.
* The order of "for every" and "there is" matters. The mean meets weak quality addition, where the
  group beside is given first, and it fails condition 1, where that group is chosen last.
* Numbers of humans are real numbers here. Conflict 2 uses this for the small number `ε`.

## 8. What is still missing

The first version of this section listed lists of axioms for the views of Section 6, a rule for a
range of levels, views with a threshold, and a theorem on what the conditions for one moment ask
over time. Batch 141 has them. Batch 143 has a sentence that picks one of several behaviours that
fit the actualist view, Arrhenius's theorem for slight differences, births to come in whole plays
with chance, and births under the rule that assists within limits. Batch 144 says when exactly one
behaviour fits the actualist view anyway, and has the promise of the accounts with a critical level.
That promise now holds for all positive `η` and `ξ`, with powers on both sides of zero
(`Trial/Rules/HierBirthsSigned.lean`). Left is:

* *Thresholds over time.* A view with a threshold is not continuous in the powers, and no metric for
  whole plays is built on it here.

Variants may be added without asking (ruling 112).

## 9. Sources

The wording of the conditions in Section 3 is checked against Arrhenius (2011), and that of
condition 1 against the working paper of Spears and Budolfson. The other works are cited for their
idea, after the surveys by Arrhenius, Ryberg and Tännsjö and by Chappell, Meissner and MacAskill;
their wording is not checked.

* Arrhenius, G. (2000) 'An impossibility theorem for welfarist axiologies', *Economics and
  Philosophy*, 16(2), pp. 247–266. doi:10.1017/S0266267100000249.
* Arrhenius, G. (2003) 'The very repugnant conclusion', in *Logic, Law, Morality*. Uppsala.
* Arrhenius, G. (2011) 'The impossibility of a satisfactory population ethics', in *Descriptive and
  Normative Approaches to Human Behavior*, pp. 1–26. doi:10.1142/9789814368018_0001.
* Arrhenius, G., Ryberg, J. and Tännsjö, T. (2017) 'The repugnant conclusion', in *Stanford
  Encyclopedia of Philosophy*.
* Blackorby, C., Bossert, W. and Donaldson, D. (2005) *Population Issues in Social Choice Theory,
  Welfare Economics, and Ethics*. Cambridge University Press.
* Broome, J. (2004) *Weighing Lives*. Oxford University Press.
* Carlson, E. (2015) 'On some impossibility theorems in population ethics'. Draft, University of
  Uppsala.
* Chappell, R.Y., Meissner, D. and MacAskill, W. (2023) 'Population ethics', in *An Introduction to
  Utilitarianism*. https://www.utilitarianism.net/population-ethics.
* Frick, J. (2020) 'Conditional reasons and the procreation asymmetry', *Philosophical
  Perspectives*, 34(1), pp. 53–87. doi:10.1111/phpe.12139.
* Gustafsson, J.E. (2020) 'Population axiology and the possibility of a fourth category of absolute
  value', *Economics and Philosophy*, 36, pp. 81–110.
* Hurka, T. (1983) 'Value and population size', *Ethics*, 93(3), pp. 496–507. doi:10.1086/292462.
* Narveson, J. (1973) 'Moral problems of population', *The Monist*, 57(1), pp. 62–86.
* Ng, Y.-K. (1989) 'What should we do about future generations? Impossibility of Parfit's Theory X',
  *Economics and Philosophy*, 5, pp. 235–253.
* Parfit, D. (1984) *Reasons and Persons*. Oxford University Press.
* Rabinowicz, W. (2009) 'Broome and the intuition of neutrality', *Philosophical Issues*, 19(1),
  pp. 389–411. doi:10.1111/j.1533-6077.2009.00174.x.
* Singer, P. (1993) *Practical Ethics*, 2nd edn. Cambridge University Press.
* Spears, D. and Budolfson, M. (2021) 'Repugnant conclusions', *Social Choice and Welfare*, 57,
  pp. 567–588. doi:10.1007/s00355-021-01321-2. Working paper: IZA Discussion Paper 12668.
* Thomas, T. 'Reconstructing Arrhenius's impossibility theorems'. Manuscript, University of Oxford.
