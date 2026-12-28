# Population ethics: which axioms are here, and which are missing

*28 December 2026. Written by a second session at the user's request, for the session that works on
`main`. **[Lean]** marks what is proved in the repository. **[by hand]** marks calculations on
paper; they were also tried out with numbers, but they are not in Lean. The note compares versions
and recommends none (ruling 119). New conditions are described in words and have no names yet.*

## 1. The question and a short answer

Population ethics asks how to compare outcomes in which different people live, or different numbers
of people. After an overview of its literature the user asked on 28 December: "From those surveys,
do we have all the relevant axioms imported into our framework? Or could we do that to make a better
decision regarding the question who counts and so on?"

* *The core is here* (Section 2): the total, the mean, a critical level, divisors of any kind, and
  three rules over time, with verdicts and with complete lists of axioms.
* *The general conflicts are missing* (Section 3). The tables show version by version which axiom
  fails. Three conflicts hold for *every* ranking that meets the axioms on groups of equal number,
  and the proofs are short.
* *Some conditions, families and rules are missing* (Sections 4 to 6). One condition changes a
  verdict: beside others who are the same in both options, the mean does not avoid the repugnant
  conclusion.
* *For the decision* (Section 7) this shows what each answer costs. It does not give the answer.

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
equals with the same number the one with more power is better (`Births.rankEqual_iff`, **[Lean]**).
The total, the mean, a level and every divisor are of this kind.

Let `b` be the level just above which a power is called small, `(n, x)` a group of `n` humans with
the power `x`, and let `<` say "is worse than". One step is common to the three proofs, which are
**[by hand]**. Let `y < x'`. If enough humans with the power `y` join a group, its mean power is
below `x'`; so the group is then worse than equally many humans with the power `x'`.

1. **Mere addition from `b` on leads to the repugnant conclusion above `b`** (the mere addition
   paradox, Parfit 1984). Let it never be worse to add humans who have more than `b`. For any
   `(n, x)` and any `x' > b` take `y` between `b` and `x'`. Then, for large `K`,

   `(n, x) ≤ (n, x) + (K, y) < (n + K, x')`.

2. **No sadistic conclusion for `b > 0` leads to the repugnant conclusion above `b`.** So
   `AxiomNoSadistic b` and `AxiomNoRepugnant b` exclude each other. Let a few of the `n` humans,
   `ε` of them, be powerless, and let the others have the power `w ≥ x` with which the group is as
   good as before. Then, for large `K`,

   `(n, x) = (n − ε, w) + (ε, 0) ≤ (n − ε, w) + (K, y) < (n − ε + K, x')`.

3. **Arrhenius's two weak conditions exclude each other** (2011). For `b > 0`, and as far as the
   proof needs them, they say:
   * *weak non-sadism*: there are a power `a < b` and a number `n₀` such that it is never better to
     add `(n₀, a)` than to add any number of humans with any power above `b`, whatever group they
     join;
   * *weak quality addition*: for every group `X` there are groups `(n₁, u)` and `(m, a')` with
     `a' < b`, and a power `y₀ > b`, such that it is at least as good to add `(n₁, u)` to `X` as to
     add `(m, a')` together with any number of humans with any power between `b` and `y₀`.

   Take `(n₀, a)` from the first condition, and for `X` a large group with one power above 0. The
   second condition gives `(n₁, u)`, `(m, a')` and `y₀`. Since `X` is large, there is a group `D`
   such that `X + (n₁, u)` and `D + (n₀, a)` have the same number and are equally good. Let
   `b < y < y₀`. Let `k` be large, and choose `K` so that the numbers agree in the last step:

   `X + (n₁, u) = D + (n₀, a) ≤ D + (K, y) < X + (m, a') + (k, y₀)`,

   against the second condition.

The other three conditions of Arrhenius's theorem (egalitarian dominance, general non-extreme
priority, non-elitism) compare groups of equal number, and every ranking with `Births.RankEqual`
meets them **[by hand]**. So his impossibility theorem holds here with `Births.RankEqual` in their
place.

## 4. Conditions that are missing, with the verdicts to expect

One moment, `ξ > 0`, `b ≥ 0`, and `b > 0` in the lines 5 and 6. "Holds" says that the version meets
the condition. The last column is the divisor `u(N) = N^θ` with `0 < θ < 1`, and
`c_θ = log₂(1/θ)/ξ` (Section 5). The total of all humans, with a power `z` for those who do not
live, ranks like the level `z`. The first line is **[Lean]** (for divisors
`Births.noRepugnant_iff`), the others are **[by hand]**.

| | Condition | total | mean | level `c` | `N^θ` |
|---|---|---|---|---|---|
| | no repugnant conclusion above `b`, as it is here | holds | holds | iff `b < c` | holds |
| 1 | the same beside others | holds | **fails** | iff `b < c` | iff `b < c_θ` |
| 2 | no *very* repugnant conclusion, beside others | holds | fails | iff `b < c` | iff `b < c_θ` |
| 3 | no *strong* sadistic conclusion for `b` | fails | holds | iff `b ≥ c` | fails |
| 4 | mere addition from `b` on | fails | fails | iff `b ≥ c` | fails |
| 5 | weak non-sadism for `b` | fails | fails | iff `b ≥ c` | fails |
| 6 | weak quality addition above `b` | holds | holds | iff `b < c` | holds |

1. *Beside others* (Spears and Budolfson 2021). `AxiomNoRepugnant b` compares `n` humans with the
   power `x`, alone, and `k ≥ n` humans with the power `x' > b`, alone. Now the same group stands
   beside both, and it may be chosen last. Beside a large powerless group, `n` humans hardly change
   the mean, however much power they have, but enough humans with `x'` bring it close to `x'`. (The
   paper does not ask for `k ≥ n`; this is taken over from `AxiomNoRepugnant b`.)
2. *Very repugnant* (Arrhenius 2003): any given number of powerless humans joins the `k` humans.
3. *Strong sadistic*, the mirror image of the repugnant one: for every group of powerless humans
   some group, at least as large, of humans who all have more than `b` is worse. If a ranking has
   existence independence, then at every level `b` exactly one of the two conclusions arises: the
   repugnant one if `b ≥ c`, the strong sadistic one if `b < c`.
4. `AxiomAddition` asks for some power from which on a birth is no loss. This condition names the
   power, as conflict 1 needs it.

## 5. How many numbers are left

*A level.* Let a ranking meet `Births.RankEqual`, with a mean of an order `ξ > 0`, and existence
independence. With a condition of regularity on the numbers of humans, exactly the rankings by

`∑_h ω_h 2^(−ξ I_h) − k N`, where less ranks higher,

are left, with one real `k` **[by hand]**. The total is `k = 0`. For `0 < k ≤ 1` it is the critical
level `c = log₂(1/k)/ξ`, which is **[Lean]** where `c` is given (`Births.critical_iff`). For `k > 1`
every birth is a gain, and for `k < 0` every birth is a loss that is larger than under the total. So
the total and the levels are one family with one number `c` between 0 and ∞: the power with which
one more human is neither a gain nor a loss. The mean is outside.

*A level relative to the group.* Let a ranking of the same kind meet a common shift
(`AxiomCommonShift`) and *copies*: if every human is replaced by the same number of humans with the
same power, no comparison changes. With a condition of regularity the divisor `N^θ` is left, with
one real `θ` **[by hand]**: `θ = 0` is the total and `θ = 1` the mean. If the mean power of a group
is `P̄`, then a human with the power `P̄ + log₂(1/θ)/ξ` who joins is neither a gain nor a loss, to
first order in the number of those who join. So again one number is left, now a distance from the
group: ∞ for the total, 0 for the mean. Only the total is in both families.

*A range of levels.* A group counts as better only if it is better for every level in `[c₁, c₂]`.
Then some groups cannot be compared (Rabinowicz 2009; Gustafsson 2020). **[by hand]**:

* There is no repugnant conclusion above `b` iff `b < c₂`, and no sadistic one for `b > 0` iff
  `c₁ ≤ b ≤ c₂`. So both are avoided for `c₁ ≤ b < c₂`. This does not contradict conflict 2, since
  "is not better than" is not transitive here.
* With "at least as good as", weak non-sadism holds iff `b ≥ c₂` and weak quality addition iff
  `b < c₁`, so never both. With "is not worse than" it is `b ≥ c₁` and `b < c₂`.
* The price: exactly if `b < c₂`, every group of powerless humans is not worse than some group of
  humans who all have more than `b`.

A range is not a `Births.Version`, since versions are real numbers. The conditions would have to be
stated for relations, and the robot would need a rule for options that cannot be compared. Views on
which enough humans above some power outrank any number below it are not real numbers either.

## 6. Who counts over time

The rules here see of each human whether it lives now and whether it lives there, where the sum is
taken (`Births.SeenKind`). The literature has views that see more.

* *Necessitarian* (Singer 1993): somebody who is not born yet counts exactly if the birth does not
  depend on the robot. Rule (C) counts nobody who is not born yet. The two differ where the robot
  can take power from people who will live in any case: for (C) this is no loss now, for the
  necessitarian rule it is one. The rule needs a third mark, and there are two ways to define it: a
  birth in every play under every policy of the robot, or a birth with the same chance under every
  policy. Who is born may depend on small things (the non-identity problem, Parfit 1984); so what
  counts as the same player in a model has a say in this rule, and in (C).
* *Actualist*: those count who will in fact live. This mark depends on the present choice of the
  robot itself, and the theorem on exactly one behaviour (`Trial/Rules/HierLack.lean`) lets the
  present lack of power read only what the robot does later. Whether a consistent behaviour exists,
  and how many there are, is open.
* *The asymmetry* (Narveson 1973; Frick 2020): a birth with the power `b` or more changes nothing,
  and a birth with less is a loss. At one moment its first half contradicts `AxiomMorePower`. Over
  time it gives a fourth rule: who lives now adds `2^(−ξ x)`, and who does not live now but lives
  there adds `max(2^(−ξ x) − 2^(−ξ b), 0)`. This is a `Births.PersonTerm`. As under (C) the newborn
  count in full later, so the axiom *own values* fails **[by hand]**.

## 7. What this does for the decision who counts

* *At one moment* two questions are left. First, may others who are the same in both options matter
  (then a common shift can be kept), or may they not (then existence independence is kept)? Only the
  total keeps both. Second, one number: the level `c`, or, if copies change nothing, the distance
  from the group. The table of Section 4 says which conclusions come with it at a level `b`; `b`
  itself is the parameter N21 of `notes/normative-parameters.md`.
* *Over time* the question is which two of *absent*, *death* and *own values* are kept, and whether
  births that do not depend on the robot are treated like the others.
* *Rule (C) stands outside the conflicts* for births that are still to come: it does not count them,
  so it meets `AxiomNeutralBirthsTime` and `AxiomNoSadisticTime`. What it gives up instead is that
  the robot ranks alike now and later (`AxiomSameOrder`), and that a loss of power of the unborn is
  a loss now (`AxiomLaterLoss`); the verdicts are in Section 4 of `notes/axiom-pool.md` **[Lean]**.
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

## 8. A possible order

By how much each step shows for its length, not by importance: (1) the three conflicts for any
ranking with `Births.RankEqual`; (2) the conditions 1 to 4, as new lines of the table at one moment;
(3) the two families of Section 5; (4) the range, as a relation; (5) the necessitarian rule and the
asymmetry over time, with new lines in the table on what the robot does about a birth and a death
(batch 122).

The user has asked the question of Section 1 and wanted this note; there is no order to do the work,
and no place in the list of `HANDOVER.md`. Variants may be added without asking (ruling 112).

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
